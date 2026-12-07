module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rama Cont, Alain Rossier, RenYuan Xu,
   "Convergence and Implicit Regularization Properties of Gradient Descent for Deep Residual
   Networks", arXiv:2204.07261 (v4), https://arxiv.org/abs/2204.07261. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07261.ForwardBackward

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Hessian Spectral Norm Bound for the MSE Objective

Second directional derivative recurrence along parameter lines `t ↦ α + t • U` and operator-norm
bounds on the Hessian `fderiv ℝ (∇ (mseLoss σ (deltaScale L) x y)) α`.

## Main declarations

- `Papers.arxiv_2204_07261.hessian_mseLoss_opNorm_le_general`:
  general Hessian spectral norm bound for arbitrary `C > 0` and `L > 0` (without `L ≥ 5 C`).
- `Papers.arxiv_2204_07261.hessian_mseLoss_opNorm_le_sharp`:
  sharp dimension-free bound `‖∇² J_L(α)‖₂ ≤ 5 exp (4.3 c_α)` for `L ≥ 5 c_α`.
- `Papers.arxiv_2204_07261.hessian_mseLoss_opNorm_le`:
  Appendix Lemma `app:hessian` (with unit-norm data): `‖∇² J_L(α)‖₂ ≤ 5 d exp (4.3 c_α)`.

## Source correspondence

Corresponds to `arXiv:2204.07261v4`:
- `sec/appendix.tex`: Lemma `\ref{app:hessian}`.

## Formalization Notes

- Lemma `\ref{app:hessian}` states only Assumption `\ref{3_4_assumptions_1}` `(i)`--`(ii)`,
  omitting the unit-norm data bounds `‖x_i‖ ≤ 1`, `‖y_i‖ ≤ 1` from Assumption
  `\ref{3_4_assumptions_1}` `(iii)` used when invoking Corollary `\ref{app:bound_loss_fct}` in its
  proof; we make these hypotheses explicit.
-/

public section

noncomputable section

open Matrix
open scoped Gradient Matrix.Norms.Frobenius NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2204_07261

private lemma opNorm_le_of_isSymmetric_quad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric)
    {M : ℝ} (hM : 0 ≤ M) (hquad : ∀ v : E, |@inner ℝ E _ (T v) v| ≤ M * ‖v‖ ^ 2) :
    ‖T‖ ≤ M := by
  have hbilin : ∀ u w : E, 4 * |@inner ℝ E _ (T u) w| ≤ 2 * M * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
    intro u w
    have hpol : 4 * @inner ℝ E _ (T u) w =
        @inner ℝ E _ (T (u + w)) (u + w) - @inner ℝ E _ (T (u - w)) (u - w) := by
      have hsym : @inner ℝ E _ (T w) u = @inner ℝ E _ (T u) w :=
        (hT w u).trans (real_inner_comm (T u) w)
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, hsym]
      ring
    calc
      4 * |@inner ℝ E _ (T u) w| = |4 * @inner ℝ E _ (T u) w| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ = |@inner ℝ E _ (T (u + w)) (u + w) - @inner ℝ E _ (T (u - w)) (u - w)| := by rw [hpol]
      _ ≤ |@inner ℝ E _ (T (u + w)) (u + w)| + |@inner ℝ E _ (T (u - w)) (u - w)| :=
        (abs_add_le _ _).trans_eq (by rw [abs_neg])
      _ ≤ M * ‖u + w‖ ^ 2 + M * ‖u - w‖ ^ 2 := add_le_add (hquad (u + w)) (hquad (u - w))
      _ = M * (‖u + w‖ ^ 2 + ‖u - w‖ ^ 2) := by ring
      _ = M * (2 * (‖u‖ ^ 2 + ‖w‖ ^ 2)) := by rw [parallelogram_law_with_norm ℝ u w]
      _ = 2 * M * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by ring
  refine ContinuousLinearMap.opNorm_le_bound T hM fun u ↦ ?_
  by_cases hTu : T u = 0
  · rw [hTu, norm_zero]
    exact mul_nonneg hM (norm_nonneg u)
  · have hTu_pos : 0 < ‖T u‖ := norm_pos_iff.mpr hTu
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun hu ↦ hTu (by rw [hu, map_zero])
    let w : E := (‖u‖ / ‖T u‖) • T u
    have hw_norm : ‖w‖ = ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg u) (norm_nonneg (T u))),
        div_mul_cancel₀ _ hTu_pos.ne']
    have hinner : @inner ℝ E _ (T u) w = ‖u‖ * ‖T u‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ _ hTu_pos.ne']
    have h4 : 4 * (‖u‖ * ‖T u‖) ≤ 4 * (M * ‖u‖ ^ 2) := by
      calc
        4 * (‖u‖ * ‖T u‖) = 4 * |@inner ℝ E _ (T u) w| := by
          rw [hinner, abs_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg (T u)))]
        _ ≤ 2 * M * (‖u‖ ^ 2 + ‖w‖ ^ 2) := hbilin u w
        _ = 4 * (M * ‖u‖ ^ 2) := by rw [hw_norm]; ring
    have hmul : ‖u‖ * ‖T u‖ ≤ ‖u‖ * (M * ‖u‖) := by linarith
    exact le_of_mul_le_mul_left hmul hu_pos

private lemma inner_fderiv_gradient_eq_iteratedDeriv_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) (α U : E) :
    @inner ℝ E _ (fderiv ℝ (∇ f) α U) U = iteratedDeriv 2 (fun t : ℝ ↦ f (α + t • U)) 0 := by
  let γ : ℝ → E := fun t ↦ α + t • U
  have hγ : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hcomp := TauCeti.iteratedDeriv_two_comp (hf.contDiffAt.of_le le_rfl)
    (hγ.contDiffAt.of_le le_rfl) (t := (0 : ℝ))
  simp only [γ, zero_smul, add_zero, TauCeti.deriv_const_add_smul,
    TauCeti.iteratedDeriv_two_const_add_smul, Pi.zero_apply, map_zero] at hcomp
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ f) α :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) α
  let Lsymm : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad_eq : ∇ f = Lsymm ∘ fderiv ℝ f := by
    ext z; simp [gradient, Lsymm]
  have hfderiv_grad : fderiv ℝ (∇ f) α = Lsymm.comp (fderiv ℝ (fderiv ℝ f) α) := by
    rw [hgrad_eq]; exact (Lsymm.hasFDerivAt.comp α hfderiv_diff.hasFDerivAt).fderiv
  rw [hfderiv_grad, ContinuousLinearMap.comp_apply]
  change @inner ℝ E _ ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) α U)) U = _
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := E),
    (InnerProductSpace.toDual ℝ E).apply_symm_apply]
  exact hcomp.symm

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ihs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; nlinarith

private lemma two_mul_sum_range_mul_sum_range_eq (u : ℕ → ℝ) (n : ℕ) :
    2 * ∑ j ∈ Finset.range n, u j * ∑ r ∈ Finset.range j, u r =
      (∑ j ∈ Finset.range n, u j) ^ 2 - ∑ j ∈ Finset.range n, u j ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]; linarith

private lemma hasDerivAt_euclideanSpace_apply {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {f' : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hf : HasDerivAt f f' t) (m : Fin d) :
    HasDerivAt (fun s ↦ f s m) (f' m) t :=
  (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hf

private lemma iteratedDeriv_two_euclideanSpace_apply {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ 2 f) (t : ℝ) (m : Fin d) :
    iteratedDeriv 2 (fun s ↦ f s m) t = (iteratedDeriv 2 f t) m := by
  have h1 : deriv (fun s ↦ f s m) = fun s ↦ (deriv f s) m := funext fun s ↦
    (hasDerivAt_euclideanSpace_apply ((hf.differentiable (by norm_num)) s).hasDerivAt m).deriv
  rw [iteratedDeriv_succ', iteratedDeriv_one, iteratedDeriv_succ', iteratedDeriv_one, h1]
  exact (hasDerivAt_euclideanSpace_apply (hf.differentiable_deriv_two t).hasDerivAt m).deriv

private lemma hCurve_deriv_and_iteratedDeriv_two_step {L d : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 2 σ) (δ : ℝ) (α U : ParamSpace L d) (x₀ : EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : k < L) :
    let h : ℝ → ℕ → EuclideanSpace ℝ (Fin d) := fun t r ↦ hiddenState σ δ (α + t • U) x₀ r
    let j : Fin L := ⟨k, hk⟩
    let h0 := h 0 k
    let v0 := deriv (fun t ↦ h t k) 0
    let a0 := iteratedDeriv 2 (fun t ↦ h t k) 0
    let z0 : Fin d → ℝ := fun m ↦ (weightLayer α j *ᵥ h0.ofLp) m
    let z' : Fin d → ℝ := fun m ↦
      (weightLayer α j *ᵥ v0.ofLp) m + (weightLayer U j *ᵥ h0.ofLp) m
    deriv (fun t ↦ h t (k + 1)) 0 =
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (layerJac σ δ α x₀ j) v0 +
        δ • WithLp.toLp 2 (fun m ↦ deriv σ (z0 m) * (weightLayer U j *ᵥ h0.ofLp) m) ∧
    iteratedDeriv 2 (fun t ↦ h t (k + 1)) 0 =
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (layerJac σ δ α x₀ j) a0 +
        δ • WithLp.toLp 2 (fun m ↦
          2 * deriv σ (z0 m) * (weightLayer U j *ᵥ v0.ofLp) m +
            iteratedDeriv 2 σ (z0 m) * (z' m) ^ 2) := by
  intro h j h0 v0 a0 z0 z'
  have hγ : ContDiff ℝ 2 (fun t : ℝ ↦ α + t • U) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hhk : ContDiff ℝ 2 (fun t : ℝ ↦ h t k) :=
    (contDiff_hiddenState hσ δ k).comp (hγ.prodMk contDiff_const)
  have hhk1 : ContDiff ℝ 2 (fun t : ℝ ↦ h t (k + 1)) :=
    (contDiff_hiddenState hσ δ (k + 1)).comp (hγ.prodMk contDiff_const)
  have hhk_diff : ∀ t, DifferentiableAt ℝ (fun s ↦ h s k) t := fun t ↦
    (hhk.differentiable (by norm_num)) t
  have hhk_d2 : DifferentiableAt ℝ (deriv (fun s ↦ h s k)) 0 := hhk.differentiable_deriv_two 0
  let w : ℝ → Fin d → ℝ := fun t m ↦ (weightLayer (α + t • U) j *ᵥ (h t k).ofLp) m
  let w' : ℝ → Fin d → ℝ := fun t m ↦
    ∑ n : Fin d, ((α (j, m, n) + t * U (j, m, n)) * (deriv (fun s ↦ h s k) t) n +
      U (j, m, n) * h t k n)
  have hw_deriv : ∀ t m, HasDerivAt (fun s ↦ w s m) (w' t m) t := fun t m ↦ by
    have hw_eq : (fun s : ℝ ↦ w s m) =
        ∑ n : Fin d, fun s : ℝ ↦ (α (j, m, n) + s * U (j, m, n)) * h s k n := by
      ext s; simp [w, Matrix.mulVec, dotProduct, Finset.sum_apply, weightLayer_apply]
    rw [hw_eq]
    refine HasDerivAt.sum fun n _ ↦ ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ α (j, m, n) + s * U (j, m, n)) (U (j, m, n)) t := by
      simpa using ((hasDerivAt_id t).mul_const (U (j, m, n))).const_add (α (j, m, n))
    have h2 := hasDerivAt_euclideanSpace_apply (hhk_diff t).hasDerivAt n
    convert h1.mul h2 using 1
    ring
  have hw'_deriv : ∀ m, HasDerivAt (fun t ↦ w' t m)
      (∑ n : Fin d, (α (j, m, n) * a0 n + 2 * U (j, m, n) * v0 n)) 0 := fun m ↦ by
    have hw'_eq : (fun t : ℝ ↦ w' t m) =
        ∑ n : Fin d, fun t : ℝ ↦
          (α (j, m, n) + t * U (j, m, n)) * (deriv (fun s ↦ h s k) t) n +
            U (j, m, n) * h t k n := by
      ext t; simp [w', Finset.sum_apply]
    rw [hw'_eq]
    have hsum : HasDerivAt
        (∑ n : Fin d, fun t : ℝ ↦
          (α (j, m, n) + t * U (j, m, n)) * (deriv (fun s ↦ h s k) t) n +
            U (j, m, n) * h t k n)
        (∑ n : Fin d,
          ((U (j, m, n) * (deriv (fun s ↦ h s k) 0) n +
              (α (j, m, n) + 0 * U (j, m, n)) * a0 n) +
            U (j, m, n) * (deriv (fun s ↦ h s k) 0) n)) 0 := by
      refine HasDerivAt.sum fun n _ ↦ ?_
      have h1 : HasDerivAt (fun t : ℝ ↦ α (j, m, n) + t * U (j, m, n)) (U (j, m, n)) 0 := by
        simpa using ((hasDerivAt_id 0).mul_const (U (j, m, n))).const_add (α (j, m, n))
      have h2 : HasDerivAt (fun t : ℝ ↦ (deriv (fun s ↦ h s k) t) n) (a0 n) 0 := by
        dsimp [a0]; rw [iteratedDeriv_succ', iteratedDeriv_one]
        exact hasDerivAt_euclideanSpace_apply hhk_d2.hasDerivAt n
      have hprod : HasDerivAt
          (fun t : ℝ ↦ (α (j, m, n) + t * U (j, m, n)) * (deriv (fun s ↦ h s k) t) n)
          (U (j, m, n) * (deriv (fun s ↦ h s k) 0) n +
            (α (j, m, n) + 0 * U (j, m, n)) * a0 n) 0 := by
        convert h1.mul h2 using 1
      exact hprod.add
        ((hasDerivAt_euclideanSpace_apply (hhk_diff 0).hasDerivAt n).const_mul (U (j, m, n)))
    convert hsum using 1
    exact Finset.sum_congr rfl fun n _ ↦ by dsimp [v0]; ring
  have hz0 : ∀ m, w 0 m = z0 m := fun m ↦ by simp [w, z0, h0, h]
  have hz' : ∀ m, w' 0 m = z' m := fun m ↦ by
    simp only [w', z', zero_mul, add_zero, Matrix.mulVec, dotProduct, weightLayer_apply,
      Finset.sum_add_distrib]
    rfl
  have hσw_deriv : ∀ t m,
      HasDerivAt (fun s ↦ σ (w s m)) (deriv σ (w t m) * w' t m) t := fun t m ↦
    ((hσ.differentiable (by norm_num)) (w t m)).hasDerivAt.comp t (hw_deriv t m)
  have hσw_deriv2 : ∀ m,
      HasDerivAt (fun t ↦ deriv σ (w t m) * w' t m)
        (iteratedDeriv 2 σ (z0 m) * (z' m) ^ 2 +
          deriv σ (z0 m) * ∑ n : Fin d, (α (j, m, n) * a0 n + 2 * U (j, m, n) * v0 n)) 0 :=
    fun m ↦ by
      have h1 : HasDerivAt (fun t ↦ deriv σ (w t m))
          (iteratedDeriv 2 σ (z0 m) * w' 0 m) 0 := by
        have hcomp := (hσ.differentiable_deriv_two (w 0 m)).hasDerivAt.comp 0 (hw_deriv 0 m)
        rwa [hz0 m, show deriv (deriv σ) (z0 m) = iteratedDeriv 2 σ (z0 m) by
          rw [iteratedDeriv_succ', iteratedDeriv_one]] at hcomp
      have hprod := h1.mul (hw'_deriv m)
      rw [hz0 m, hz' m] at hprod
      convert hprod using 1; ring
  have hcoord : ∀ t m, h t (k + 1) m = h t k m + δ * σ (w t m) := fun t m ↦ by
    dsimp only [h]; rw [hiddenState_succ _ _ _ _ hk]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sigmaCoordwise_apply]; rfl
  have hcoord_deriv : ∀ t m,
      deriv (fun s ↦ h s (k + 1) m) t =
        (deriv (fun s ↦ h s k) t) m + δ * (deriv σ (w t m) * w' t m) := fun t m ↦ by
    have hfn : (fun s ↦ h s (k + 1) m) = fun s ↦ h s k m + δ * σ (w s m) :=
      funext fun s ↦ hcoord s m
    rw [hfn]
    exact ((hasDerivAt_euclideanSpace_apply (hhk_diff t).hasDerivAt m).add
      ((hσw_deriv t m).const_mul δ)).deriv
  have hjac_eval : ∀ (vec : EuclideanSpace ℝ (Fin d)) (m : Fin d),
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (layerJac σ δ α x₀ j) vec m =
        vec m + δ * deriv σ (z0 m) * ∑ n : Fin d, α (j, m, n) * vec n := fun vec m ↦ by
    rw [Matrix.toEuclideanCLM_apply_apply]
    have hz0_eq : (weightLayer α j *ᵥ (hiddenState σ δ α x₀ j.1).ofLp) m = z0 m := by
      dsimp [z0, h0, h, j]; simp
    have hterm : ∀ n : Fin d, layerJac σ δ α x₀ j m n * vec n =
        (if m = n then vec n else 0) + δ * deriv σ (z0 m) * (α (j, m, n) * vec n) := fun n ↦ by
      rw [layerJac_apply, weightLayer_apply, hz0_eq]
      split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum]
  constructor
  · ext m
    rw [← (hasDerivAt_euclideanSpace_apply
        ((hhk1.differentiable (by norm_num)) 0).hasDerivAt m).deriv,
      hcoord_deriv 0 m, hz0 m, hz' m]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hjac_eval v0 m]
    simp only [z', Matrix.mulVec, dotProduct, weightLayer_apply]
    ring
  · ext m
    rw [← iteratedDeriv_two_euclideanSpace_apply hhk1 0 m, iteratedDeriv_succ', iteratedDeriv_one]
    have ha_m : HasDerivAt (fun t ↦ (deriv (fun s ↦ h s k) t) m) (a0 m) 0 := by
      dsimp [a0]; rw [iteratedDeriv_succ', iteratedDeriv_one]
      exact hasDerivAt_euclideanSpace_apply hhk_d2.hasDerivAt m
    have hd_all : HasDerivAt
        (fun t ↦ (deriv (fun s ↦ h s k) t) m + δ * (deriv σ (w t m) * w' t m))
        (a0 m + δ * (iteratedDeriv 2 σ (z0 m) * (z' m) ^ 2 +
          deriv σ (z0 m) * ∑ n : Fin d, (α (j, m, n) * a0 n + 2 * U (j, m, n) * v0 n))) 0 :=
      ha_m.add ((hσw_deriv2 m).const_mul δ)
    have hfn : deriv (fun s ↦ h s (k + 1) m) =
        fun t ↦ (deriv (fun s ↦ h s k) t) m + δ * (deriv σ (w t m) * w' t m) :=
      funext fun t ↦ hcoord_deriv t m
    rw [hfn, hd_all.deriv]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hjac_eval a0 m,
      Matrix.mulVec, dotProduct, weightLayer_apply, Finset.sum_add_distrib]
    have htwo :
        ∑ n : Fin d, 2 * U (j, m, n) * v0 n = 2 * ∑ n : Fin d, U (j, m, n) * v0 n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [htwo]
    ring

private lemma hessian_sample_vel_bound {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {C : ℝ} (hC : 0 < C) (hL : 0 < L) {α : ParamSpace L d}
    (hα : weightMaxFrobNorm α ≤ C * deltaScale L)
    (U : ParamSpace L d) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : ‖x₀‖ ≤ 1) :
    let δ := deltaScale L
    let p : ℝ := 1 + C / L
    let h : ℝ → ℕ → EuclideanSpace ℝ (Fin d) := fun t r ↦ hiddenState σ δ (α + t • U) x₀ r
    let v : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ deriv (fun t ↦ h t k) 0
    let uNorm : ℕ → ℝ := fun j ↦ if hj : j < L then ‖weightLayer U ⟨j, hj⟩‖ else 0
    (∀ k ≤ L, ‖v k‖ ≤ p ^ k * δ * ∑ j ∈ Finset.range k, uNorm j) ∧
    (∀ k ≤ L, ‖v k‖ ≤ p ^ k * ‖U‖) := by
  intro δ p h v uNorm
  have hp1 : 1 ≤ p := le_add_of_nonneg_right (div_nonneg hC.le (Nat.cast_nonneg L))
  have hp0 : 0 ≤ p := zero_le_one.trans hp1
  have hu0 : ∀ r, 0 ≤ uNorm r := fun r ↦ by dsimp [uNorm]; split_ifs <;> positivity
  have huNorm_sq : ∑ j ∈ Finset.range L, uNorm j ^ 2 = ‖U‖ ^ 2 := by
    rw [norm_paramSpace_sq, ← Fin.sum_univ_eq_sum_range (n := L) (f := fun j ↦ uNorm j ^ 2)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [uNorm, j.isLt]
  have huNorm_sum_le : ∀ k ≤ L, δ * ∑ j ∈ Finset.range k, uNorm j ≤ ‖U‖ := fun k hk ↦ by
    refine (sq_le_sq₀ (mul_nonneg (deltaScale_nonneg L)
      (Finset.sum_nonneg fun r _ ↦ hu0 r)) (norm_nonneg _)).mp ?_
    rw [mul_pow, deltaScale_sq hL]
    have hcs :
        (∑ j ∈ Finset.range k, uNorm j) ^ 2 ≤ (k : ℝ) * ∑ j ∈ Finset.range k, uNorm j ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range k) (f := uNorm)
    have hsum_le : ∑ j ∈ Finset.range k, uNorm j ^ 2 ≤ ‖U‖ ^ 2 := by
      rw [← huNorm_sq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun _ _ _ ↦ sq_nonneg _
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    calc
      (L : ℝ)⁻¹ * (∑ j ∈ Finset.range k, uNorm j) ^ 2
          ≤ (L : ℝ)⁻¹ * ((L : ℝ) * ‖U‖ ^ 2) := mul_le_mul_of_nonneg_left
            (hcs.trans (mul_le_mul (Nat.cast_le.mpr hk) hsum_le
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg L))) (by positivity)
      _ = ‖U‖ ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul]
  have hv_bound : ∀ k ≤ L, ‖v k‖ ≤ p ^ k * δ * ∑ j ∈ Finset.range k, uNorm j := by
    intro k hk
    induction k with
    | zero =>
      have hv0 : v 0 = 0 := by simp [v, h, hiddenState_zero]
      simp [hv0]
    | succ k ih =>
      have hlt : k < L := hk
      obtain ⟨hv_step, _⟩ := hCurve_deriv_and_iteratedDeriv_two_step hσ.contDiff δ α U x₀ hlt
      have hjac := (norm_toEuclideanCLM_le _ _).trans
        (mul_le_mul_of_nonneg_right (l2OpNorm_layerJac_le hσ hα x₀ ⟨k, hlt⟩) (norm_nonneg (v k)))
      have hUh : ‖WithLp.toLp 2 (weightLayer U ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp)‖ ≤ uNorm k * p ^ k := by
        refine (norm_toLp_mulVec_le _ _).trans ?_
        have hhk : ‖h 0 k‖ ≤ p ^ k := by
          simpa [h] using (norm_hiddenState_le_pow hσ hα x₀ hlt.le).trans
            (mul_le_mul_of_nonneg_left hx₀ (pow_nonneg hp0 k))
        have hu_op : l2OpNorm (weightLayer U ⟨k, hlt⟩) ≤ uNorm k := by
          simpa [uNorm, hlt] using l2OpNorm_le_frobenius (weightLayer U ⟨k, hlt⟩)
        exact mul_le_mul hu_op hhk (norm_nonneg _) (hu0 k)
      have hsig := norm_pointwise_mul_le_of_abs_le_one
        (fun m ↦ deriv σ ((weightLayer α ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m))
        (fun m ↦ (weightLayer U ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m) (fun m ↦ hσ.abs_deriv_le _)
      have hrem : ‖δ • WithLp.toLp 2 (fun m ↦
          deriv σ ((weightLayer α ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m) *
            (weightLayer U ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m)‖ ≤ p ^ (k + 1) * δ * uNorm k := by
        rw [norm_smul, Real.norm_of_nonneg (deltaScale_nonneg L)]
        have hp_le : p ^ k ≤ p ^ (k + 1) := pow_le_pow_right₀ hp1 (Nat.le_succ k)
        calc
          δ * ‖WithLp.toLp 2 _‖ ≤ δ * (uNorm k * p ^ k) :=
            mul_le_mul_of_nonneg_left (hsig.trans hUh) (deltaScale_nonneg L)
          _ = p ^ k * (δ * uNorm k) := by ring
          _ ≤ p ^ (k + 1) * (δ * uNorm k) :=
              mul_le_mul_of_nonneg_right hp_le (mul_nonneg (deltaScale_nonneg L) (hu0 k))
          _ = p ^ (k + 1) * δ * uNorm k := by ring
      have hv_eq : v (k + 1) =
          Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (layerJac σ δ α x₀ ⟨k, hlt⟩) (v k) +
            δ • WithLp.toLp 2 (fun m ↦
              deriv σ ((weightLayer α ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m) *
                (weightLayer U ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m) := hv_step
      rw [hv_eq]
      exact ((norm_add_le _ _).trans
        (add_le_add (hjac.trans (mul_le_mul_of_nonneg_left (ih hlt.le) hp0)) hrem)).trans_eq
        (by rw [Finset.sum_range_succ, pow_succ']; ring)
  refine ⟨hv_bound, fun k hk ↦ ?_⟩
  refine (hv_bound k hk).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (huNorm_sum_le k hk) (pow_nonneg hp0 k)

private lemma hessian_sample_quad_bound {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {C : ℝ} (hC : 0 < C) (hL : 0 < L) {α : ParamSpace L d}
    (hα : weightMaxFrobNorm α ≤ C * deltaScale L)
    (U : ParamSpace L d) {x₀ y₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : ‖x₀‖ ≤ 1) (hy₀ : ‖y₀‖ ≤ 1) :
    |iteratedDeriv 2 (fun t : ℝ ↦
        sampleLoss y₀ (resnetOutput σ (deltaScale L) (α + t • U) x₀)) 0| ≤
      (if L = 1 then 3 * Real.exp (2 * C)
       else 3 * Real.exp (2 * C) + Real.sqrt 2 * Real.exp (4 * C) +
         ((C ^ 2 + C) / Real.sqrt L) * (1 + Real.exp C) * Real.exp (2 * C)) * ‖U‖ ^ 2 := by
  let δ := deltaScale L
  let p : ℝ := 1 + C / L
  have hp1 : 1 ≤ p := le_add_of_nonneg_right (div_nonneg hC.le (Nat.cast_nonneg L))
  have hp0 : 0 ≤ p := zero_le_one.trans hp1
  have hpL : p ^ L ≤ Real.exp C := pow_one_add_div_le_exp hC.le le_rfl
  let h : ℝ → ℕ → EuclideanSpace ℝ (Fin d) := fun t r ↦ hiddenState σ δ (α + t • U) x₀ r
  let v : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ deriv (fun t ↦ h t k) 0
  let a : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ iteratedDeriv 2 (fun t ↦ h t k) 0
  let uNorm : ℕ → ℝ := fun j ↦ if hj : j < L then ‖weightLayer U ⟨j, hj⟩‖ else 0
  have hu0 : ∀ r, 0 ≤ uNorm r := fun r ↦ by dsimp [uNorm]; split_ifs <;> positivity
  have huNorm_sq : ∑ j ∈ Finset.range L, uNorm j ^ 2 = ‖U‖ ^ 2 := by
    rw [norm_paramSpace_sq, ← Fin.sum_univ_eq_sum_range (n := L) (f := fun j ↦ uNorm j ^ 2)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [uNorm, j.isLt]
  obtain ⟨hv_bound, hv_norm_le⟩ := hessian_sample_vel_bound hσ hC hL hα U hx₀
  have hvL_sq : ‖v L‖ ^ 2 ≤ Real.exp (2 * C) * ‖U‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      ((hv_norm_le L le_rfl).trans (mul_le_mul_of_nonneg_right hpL (norm_nonneg U))) 2
    rwa [mul_pow, ← Real.exp_nat_mul] at h1
  let B : ℕ → ℝ := fun j ↦
    if hj : j < L then
      2 * δ ^ 2 * uNorm j * (∑ r ∈ Finset.range j, uNorm r) +
        if L = 1 then ‖U‖ ^ 2
        else (1 + C) * δ * Real.exp C * uNorm j ^ 2 +
          (1 + C⁻¹) * δ * Real.exp C * C ^ 2 * (L : ℝ)⁻¹ * ‖U‖ ^ 2
    else 0
  have hB_nonneg : ∀ j, 0 ≤ B j := fun j ↦ by
    dsimp [B]
    have hδ0 : 0 ≤ δ := deltaScale_nonneg L
    have huj : 0 ≤ uNorm j := hu0 j
    have hs0 : 0 ≤ ∑ r ∈ Finset.range j, uNorm r := Finset.sum_nonneg fun r _ ↦ hu0 r
    split_ifs <;> positivity
  have ha_bound : ∀ k ≤ L, ‖a k‖ ≤ p ^ k * ∑ j ∈ Finset.range k, B j := by
    intro k hk
    induction k with
    | zero =>
      have ha0 : a 0 = 0 := by simp [a, h, hiddenState_zero, iteratedDeriv_const]
      simp [ha0]
    | succ k ih =>
      have hlt : k < L := hk
      obtain ⟨_, ha_step⟩ := hCurve_deriv_and_iteratedDeriv_two_step hσ.contDiff δ α U x₀ hlt
      have hjac := (norm_toEuclideanCLM_le _ _).trans
        (mul_le_mul_of_nonneg_right (l2OpNorm_layerJac_le hσ hα x₀ ⟨k, hlt⟩) (norm_nonneg (a k)))
      let z' : Fin d → ℝ := fun m ↦
        (weightLayer α ⟨k, hlt⟩ *ᵥ (v k).ofLp) m + (weightLayer U ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m
      have hUh : ‖WithLp.toLp 2 (weightLayer U ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp)‖ ≤ uNorm k * p ^ k := by
        refine (norm_toLp_mulVec_le _ _).trans ?_
        have hu_op : l2OpNorm (weightLayer U ⟨k, hlt⟩) ≤ uNorm k := by
          simpa [uNorm, hlt] using l2OpNorm_le_frobenius (weightLayer U ⟨k, hlt⟩)
        have hhk : ‖h 0 k‖ ≤ p ^ k := by
          simpa [h] using (norm_hiddenState_le_pow hσ hα x₀ hlt.le).trans
            (mul_le_mul_of_nonneg_left hx₀ (pow_nonneg hp0 k))
        exact mul_le_mul hu_op hhk (norm_nonneg _) (hu0 k)
      have hterm1 :
          ‖WithLp.toLp 2 (fun m ↦
            2 * deriv σ ((weightLayer α ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m) *
              (weightLayer U ⟨k, hlt⟩ *ᵥ (v k).ofLp) m)‖ ≤ 2 * uNorm k * ‖v k‖ := by
        have h1 := norm_pointwise_mul_le_of_abs_le_one
          (fun m ↦ deriv σ ((weightLayer α ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m))
          (fun m ↦ 2 * (weightLayer U ⟨k, hlt⟩ *ᵥ (v k).ofLp) m) (fun m ↦ hσ.abs_deriv_le _)
        have h2 : WithLp.toLp 2 (fun m ↦ 2 * deriv σ ((weightLayer α ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m) *
            (weightLayer U ⟨k, hlt⟩ *ᵥ (v k).ofLp) m) =
            WithLp.toLp 2 (fun m ↦ deriv σ ((weightLayer α ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m) *
              (2 * (weightLayer U ⟨k, hlt⟩ *ᵥ (v k).ofLp) m)) := by ext m; ring
        have h3 : ‖WithLp.toLp 2 (fun m ↦ 2 * (weightLayer U ⟨k, hlt⟩ *ᵥ (v k).ofLp) m)‖ =
            2 * ‖WithLp.toLp 2 (weightLayer U ⟨k, hlt⟩ *ᵥ (v k).ofLp)‖ := by
          rw [show WithLp.toLp 2 (fun m ↦ 2 * (weightLayer U ⟨k, hlt⟩ *ᵥ (v k).ofLp) m) =
            (2 : ℝ) • WithLp.toLp 2 (weightLayer U ⟨k, hlt⟩ *ᵥ (v k).ofLp) by ext m; simp,
            norm_smul, Real.norm_of_nonneg zero_le_two]
        have h4 : ‖WithLp.toLp 2 (weightLayer U ⟨k, hlt⟩ *ᵥ (v k).ofLp)‖ ≤ uNorm k * ‖v k‖ :=
          (norm_toLp_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right
            (by simpa [uNorm, hlt] using l2OpNorm_le_frobenius (weightLayer U ⟨k, hlt⟩))
            (norm_nonneg _))
        rw [h2]; exact (h1.trans h3.le).trans (by linarith)
      have hterm2 :
          ‖WithLp.toLp 2 (fun m ↦
            iteratedDeriv 2 σ ((weightLayer α ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m) * (z' m) ^ 2)‖ ≤
            ‖WithLp.toLp 2 z'‖ ^ 2 := by
        refine (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mp ?_
        simp only [EuclideanSpace.real_norm_sq_eq]
        refine (Finset.sum_le_sum fun m _ ↦ ?_).trans
          (sum_sq_le_sq_sum_of_nonneg Finset.univ fun m _ ↦ sq_nonneg _)
        have hd2 : (iteratedDeriv 2 σ ((weightLayer α ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m)) ^ 2 ≤ 1 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hσ.abs_secondDeriv_le _) 2
        nlinarith [sq_nonneg ((z' m) ^ 2)]
      have hz'_le : δ * ‖WithLp.toLp 2 z'‖ ^ 2 ≤ p ^ k *
          (if L = 1 then ‖U‖ ^ 2
           else (1 + C) * δ * Real.exp C * uNorm k ^ 2 +
             (1 + C⁻¹) * δ * Real.exp C * C ^ 2 * (L : ℝ)⁻¹ * ‖U‖ ^ 2) := by
        have hz'_split : WithLp.toLp 2 z' =
            WithLp.toLp 2 (weightLayer α ⟨k, hlt⟩ *ᵥ (v k).ofLp) +
              WithLp.toLp 2 (weightLayer U ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) := by ext m; simp [z']
        split_ifs with hL1
        · subst hL1
          obtain rfl : k = 0 := Nat.lt_one_iff.mp hlt
          have hv0 : v 0 = 0 := by simp [v, h, hiddenState_zero]
          have hαv0 : WithLp.toLp 2 (weightLayer α ⟨0, hlt⟩ *ᵥ (v 0).ofLp) = 0 := by
            ext m; simp [hv0]
          rw [hz'_split, hαv0, zero_add, show δ = 1 by simp [δ, deltaScale_of_pos],
            one_mul, pow_zero, one_mul]
          have hU0 : uNorm 0 ≤ ‖U‖ :=
            (sq_le_sq₀ (hu0 0) (norm_nonneg _)).mp (by rw [← huNorm_sq]; simp)
          exact pow_le_pow_left₀ (norm_nonneg _) (hUh.trans (by simpa using hU0)) 2
        · have hB : ‖WithLp.toLp 2 (weightLayer α ⟨k, hlt⟩ *ᵥ (v k).ofLp)‖ ≤
              (C * δ) * (p ^ k * ‖U‖) :=
            (norm_toLp_mulVec_le _ _).trans (mul_le_mul
              ((l2OpNorm_le_frobenius _).trans
                ((norm_weightLayer_le_weightMaxFrobNorm α ⟨k, hlt⟩).trans hα))
              (hv_norm_le k hlt.le) (norm_nonneg _) (mul_nonneg hC.le (deltaScale_nonneg L)))
          set X := uNorm k * p ^ k
          set Y := (C * δ) * (p ^ k * ‖U‖)
          have htri : ‖WithLp.toLp 2 z'‖ ≤ X + Y := by
            rw [hz'_split]
            exact (norm_add_le _ _).trans (add_le_add hB hUh) |>.trans_eq (add_comm _ _)
          have hsq_z : ‖WithLp.toLp 2 z'‖ ^ 2 ≤ (1 + C) * X ^ 2 + (1 + C⁻¹) * Y ^ 2 := by
            have h2 : (X + Y) ^ 2 = (1 + C) * X ^ 2 + (1 + C⁻¹) * Y ^ 2 - C⁻¹ * (C * X - Y) ^ 2 :=
              by field_simp [hC.ne']; ring
            exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
              (h2 ▸ sub_le_self _ (mul_nonneg (inv_nonneg.mpr hC.le) (sq_nonneg _)))
          have hpk_exp : p ^ k ≤ Real.exp C := pow_one_add_div_le_exp hC.le hlt.le
          have hδ0 : 0 ≤ δ := deltaScale_nonneg L
          have htermA : δ * ((1 + C) * X ^ 2) ≤
              p ^ k * ((1 + C) * δ * Real.exp C * uNorm k ^ 2) :=
            (show δ * ((1 + C) * X ^ 2) = p ^ k * ((1 + C) * δ * p ^ k * uNorm k ^ 2) by
              dsimp [X]; ring).le.trans (by gcongr)
          have htermB : δ * ((1 + C⁻¹) * Y ^ 2) ≤
              p ^ k * ((1 + C⁻¹) * δ * Real.exp C * C ^ 2 * (L : ℝ)⁻¹ * ‖U‖ ^ 2) :=
            (show δ * ((1 + C⁻¹) * Y ^ 2) =
              p ^ k * ((1 + C⁻¹) * δ * p ^ k * C ^ 2 * (L : ℝ)⁻¹ * ‖U‖ ^ 2) by
              dsimp [Y]; rw [← deltaScale_sq hL]; ring).le.trans (by gcongr)
          rw [mul_add]
          exact ((mul_le_mul_of_nonneg_left hsq_z hδ0).trans_eq (mul_add _ _ _)).trans
            (add_le_add htermA htermB)
      have hb_le :
          ‖δ • WithLp.toLp 2 (fun m ↦
            2 * deriv σ ((weightLayer α ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m) *
                (weightLayer U ⟨k, hlt⟩ *ᵥ (v k).ofLp) m +
              iteratedDeriv 2 σ ((weightLayer α ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m) * (z' m) ^ 2)‖ ≤
            p ^ k * B k := by
        rw [norm_smul, Real.norm_of_nonneg (deltaScale_nonneg L)]
        have hsplit : WithLp.toLp 2 (fun m ↦
            2 * deriv σ ((weightLayer α ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m) *
                (weightLayer U ⟨k, hlt⟩ *ᵥ (v k).ofLp) m +
              iteratedDeriv 2 σ ((weightLayer α ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m) * (z' m) ^ 2) =
            WithLp.toLp 2 (fun m ↦
              2 * deriv σ ((weightLayer α ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m) *
                (weightLayer U ⟨k, hlt⟩ *ᵥ (v k).ofLp) m) +
            WithLp.toLp 2 (fun m ↦
              iteratedDeriv 2 σ ((weightLayer α ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m) * (z' m) ^ 2) := by
          ext m; rfl
        have hvk_term : δ * (2 * uNorm k * ‖v k‖) ≤
            p ^ k * (2 * δ ^ 2 * uNorm k * ∑ r ∈ Finset.range k, uNorm r) := by
          have huk : 0 ≤ uNorm k := hu0 k
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv_bound k hlt.le)
            (by positivity)) (deltaScale_nonneg L)).trans_eq (by ring)
        calc
          δ * ‖WithLp.toLp 2 _‖
              ≤ δ * (2 * uNorm k * ‖v k‖) + δ * ‖WithLp.toLp 2 z'‖ ^ 2 := by
                rw [hsplit, ← mul_add]
                exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hterm1 hterm2))
                  (deltaScale_nonneg L)
          _ ≤ p ^ k * B k := by
                simp only [B, hlt, dite_true, mul_add]; exact add_le_add hvk_term hz'_le
      have ha_eq : a (k + 1) =
          Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (layerJac σ δ α x₀ ⟨k, hlt⟩) (a k) +
            δ • WithLp.toLp 2 (fun m ↦
              2 * deriv σ ((weightLayer α ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m) *
                  (weightLayer U ⟨k, hlt⟩ *ᵥ (v k).ofLp) m +
                iteratedDeriv 2 σ ((weightLayer α ⟨k, hlt⟩ *ᵥ (h 0 k).ofLp) m) * (z' m) ^ 2) :=
        ha_step
      rw [ha_eq]
      have hp_le : p ^ k ≤ p ^ (k + 1) := pow_le_pow_right₀ hp1 (Nat.le_succ k)
      calc
        ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (layerJac σ δ α x₀ ⟨k, hlt⟩) (a k) +
            δ • WithLp.toLp 2 _‖
            ≤ p * (p ^ k * ∑ j ∈ Finset.range k, B j) + p ^ k * B k :=
              (norm_add_le _ _).trans
                (add_le_add (hjac.trans (mul_le_mul_of_nonneg_left (ih hlt.le) hp0)) hb_le)
        _ ≤ p ^ (k + 1) * ∑ j ∈ Finset.range k, B j + p ^ (k + 1) * B k := by
              rw [← mul_assoc, ← pow_succ']
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hp_le (hB_nonneg k))
        _ = p ^ (k + 1) * ∑ j ∈ Finset.range (k + 1), B j := by rw [Finset.sum_range_succ, mul_add]
  have haL := ha_bound L le_rfl
  have hsum_piece1 :
      ∑ j ∈ Finset.range L, 2 * δ ^ 2 * uNorm j * ∑ r ∈ Finset.range j, uNorm r ≤ ‖U‖ ^ 2 := by
    have hle_sq : 2 * ∑ j ∈ Finset.range L, uNorm j * ∑ r ∈ Finset.range j, uNorm r ≤
        (∑ j ∈ Finset.range L, uNorm j) ^ 2 := by
      rw [two_mul_sum_range_mul_sum_range_eq]
      exact sub_le_self _ (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    have hcsL : (∑ j ∈ Finset.range L, uNorm j) ^ 2 ≤ (L : ℝ) * ‖U‖ ^ 2 := by
      rw [← huNorm_sq]; simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range L) (f := uNorm)
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have hfact : ∑ j ∈ Finset.range L, 2 * δ ^ 2 * uNorm j * ∑ r ∈ Finset.range j, uNorm r =
        δ ^ 2 * (2 * ∑ j ∈ Finset.range L, uNorm j * ∑ r ∈ Finset.range j, uNorm r) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfact]
    calc
      δ ^ 2 * (2 * ∑ j ∈ Finset.range L, uNorm j * ∑ r ∈ Finset.range j, uNorm r)
          ≤ δ ^ 2 * ((L : ℝ) * ‖U‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hle_sq.trans hcsL) (sq_nonneg δ)
      _ = ‖U‖ ^ 2 := by rw [deltaScale_sq hL, ← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul]
  have hyhat_y0 : ‖h 0 L - y₀‖ ≤ 1 + Real.exp C := by
    have hhL : ‖h 0 L‖ ≤ Real.exp C := by
      simpa [h] using (norm_hiddenState_le_exp hσ hC.le hα x₀ L).trans
        (mul_le_mul_of_nonneg_right hx₀ (Real.exp_pos _).le)
    exact (norm_sub_le _ _).trans (add_le_add hhL hy₀) |>.trans_eq (add_comm _ _)
  have h1_exp : 1 + Real.exp C ≤ 2 * Real.exp C := by linarith [Real.one_le_exp hC.le]
  have hφ_cont : ContDiff ℝ 2 (fun t : ℝ ↦ h t L) :=
    (contDiff_hiddenState hσ.contDiff δ L).comp
      ((contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk contDiff_const)
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ sampleLoss y₀ (h s L))
        (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ (h t L - y₀) (deriv (fun s ↦ h s L) t)) t :=
    fun t ↦ by
      have hfn : (fun s : ℝ ↦ sampleLoss y₀ (h s L)) = fun s ↦ (1 / 2 : ℝ) * ‖h s L - y₀‖ ^ 2 := by
        ext s; rw [sampleLoss_def, norm_sub_rev]
      rw [hfn]
      convert (((hφ_cont.differentiable (by norm_num) t).hasDerivAt).sub_const
        y₀).norm_sq.const_smul (1 / 2 : ℝ) using 1
      ring
  have hg_deriv2 :
      HasDerivAt (fun t : ℝ ↦
          @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (h t L - y₀) (deriv (fun s ↦ h s L) t))
        (@inner ℝ (EuclideanSpace ℝ (Fin d)) _ (h 0 L - y₀) (a L) + ‖v L‖ ^ 2) 0 := by
    have h1 := ((hφ_cont.differentiable (by norm_num) 0).hasDerivAt).sub_const y₀
    have h2 : HasDerivAt (fun t ↦ deriv (fun s ↦ h s L) t) (a L) 0 := by
      dsimp [a]; rw [iteratedDeriv_succ', iteratedDeriv_one]
      exact (hφ_cont.differentiable_deriv_two 0).hasDerivAt
    simpa [v, real_inner_self_eq_norm_sq] using h1.inner ℝ h2
  have habs_sample :
      |iteratedDeriv 2 (fun t : ℝ ↦
          sampleLoss y₀ (resnetOutput σ (deltaScale L) (α + t • U) x₀)) 0| ≤
        ‖v L‖ ^ 2 + ‖h 0 L - y₀‖ * ‖a L‖ := by
    rw [show (fun t : ℝ ↦ sampleLoss y₀ (resnetOutput σ (deltaScale L) (α + t • U) x₀)) =
        fun t ↦ sampleLoss y₀ (h t L) by ext t; simp [h, δ, resnetOutput_def]]
    rw [iteratedDeriv_succ', iteratedDeriv_one,
      show deriv (fun t ↦ sampleLoss y₀ (h t L)) =
        fun t ↦ @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (h t L - y₀) (deriv (fun s ↦ h s L) t) from
        funext fun t ↦ (hg_deriv t).deriv, hg_deriv2.deriv, add_comm]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact add_le_add le_rfl (abs_real_inner_le_norm _ _)
  refine habs_sample.trans ?_
  split_ifs with hL1
  · have hsum_B : ∑ j ∈ Finset.range L, B j ≤ ‖U‖ ^ 2 := by
      have hcard : Finset.range L = {0} := by rw [hL1]; rfl
      rw [hcard, Finset.sum_singleton]
      simp [B, hL1]
    have haL_le : ‖a L‖ ≤ Real.exp C * ‖U‖ ^ 2 :=
      haL.trans (mul_le_mul hpL hsum_B (Finset.sum_nonneg fun _ _ ↦ hB_nonneg _) (by positivity))
    have hprod_le : ‖h 0 L - y₀‖ * ‖a L‖ ≤ 2 * Real.exp (2 * C) * ‖U‖ ^ 2 :=
      (mul_le_mul (hyhat_y0.trans h1_exp) haL_le (norm_nonneg _) (by positivity)).trans_eq (by
        rw [show (2 * Real.exp C) * (Real.exp C * ‖U‖ ^ 2) = 2 * (Real.exp C) ^ 2 * ‖U‖ ^ 2 by ring,
          ← Real.exp_nat_mul]; ring_nf)
    linarith
  · have hL2 : 2 ≤ L := by omega
    have hsum_B : ∑ j ∈ Finset.range L, B j ≤
        (1 + (1 + C) * δ * Real.exp C + (1 + C⁻¹) * δ * Real.exp C * C ^ 2) * ‖U‖ ^ 2 := by
      have hB_eq : ∀ j ∈ Finset.range L, B j =
          (2 * δ ^ 2 * uNorm j * ∑ r ∈ Finset.range j, uNorm r) +
            ((1 + C) * δ * Real.exp C * uNorm j ^ 2 +
              (1 + C⁻¹) * δ * Real.exp C * C ^ 2 * (L : ℝ)⁻¹ * ‖U‖ ^ 2) := fun j hj ↦ by
        simp [B, Finset.mem_range.mp hj, hL1]
      rw [Finset.sum_congr rfl hB_eq, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
      have hpart2 : ∑ j ∈ Finset.range L, (1 + C) * δ * Real.exp C * uNorm j ^ 2 =
          (1 + C) * δ * Real.exp C * ‖U‖ ^ 2 := by rw [← Finset.mul_sum, huNorm_sq]
      have hpart3 : ∑ j ∈ Finset.range L,
          (1 + C⁻¹) * δ * Real.exp C * C ^ 2 * (L : ℝ)⁻¹ * ‖U‖ ^ 2 =
          (1 + C⁻¹) * δ * Real.exp C * C ^ 2 * ‖U‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hLpos.ne']
      linarith
    have haL_le : ‖a L‖ ≤
        Real.exp C * (1 + (1 + C) * δ * Real.exp C + (1 + C⁻¹) * δ * Real.exp C * C ^ 2) *
          ‖U‖ ^ 2 := by
      refine haL.trans ?_
      rw [mul_assoc]
      exact mul_le_mul hpL hsum_B (Finset.sum_nonneg fun _ _ ↦ hB_nonneg _) (by positivity)
    have h1C_exp : 1 + C ≤ Real.exp C := by simpa [add_comm] using Real.add_one_le_exp C
    have hδ_sqrt2 : 2 * δ ≤ Real.sqrt 2 := by
      have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      have hsq : Real.sqrt 2 ≤ Real.sqrt L := Real.sqrt_le_sqrt (Nat.cast_le.mpr hL2)
      calc
        2 * δ = 2 * (Real.sqrt L)⁻¹ := by simp [δ, deltaScale_of_pos hL]
        _ ≤ 2 * (Real.sqrt 2)⁻¹ := by gcongr
        _ = Real.sqrt 2 := by field_simp [hs2pos.ne']; rw [Real.sq_sqrt zero_le_two]
    have hpiece1 : ‖h 0 L - y₀‖ * (Real.exp C * 1 * ‖U‖ ^ 2) ≤ 2 * Real.exp (2 * C) * ‖U‖ ^ 2 :=
      (mul_le_mul (hyhat_y0.trans h1_exp) (le_refl _) (by positivity) (by positivity)).trans_eq (by
        rw [show (2 * Real.exp C) * (Real.exp C * 1 * ‖U‖ ^ 2) = 2 * (Real.exp C) ^ 2 * ‖U‖ ^ 2 by
          ring, ← Real.exp_nat_mul]; ring_nf)
    have hpiece2 : ‖h 0 L - y₀‖ * (Real.exp C * ((1 + C) * δ * Real.exp C) * ‖U‖ ^ 2) ≤
        Real.sqrt 2 * Real.exp (4 * C) * ‖U‖ ^ 2 := by
      have hhy := hyhat_y0.trans h1_exp
      have hδ0 := deltaScale_nonneg L
      calc
        ‖h 0 L - y₀‖ * (Real.exp C * ((1 + C) * δ * Real.exp C) * ‖U‖ ^ 2)
            ≤ (2 * Real.exp C) * (Real.exp C * (Real.exp C * δ * Real.exp C) * ‖U‖ ^ 2) := by gcongr
        _ = (2 * δ) * (Real.exp C) ^ 4 * ‖U‖ ^ 2 := by ring
        _ ≤ Real.sqrt 2 * (Real.exp C) ^ 4 * ‖U‖ ^ 2 := by gcongr
        _ = Real.sqrt 2 * Real.exp (4 * C) * ‖U‖ ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    have hpiece3 : ‖h 0 L - y₀‖ * (Real.exp C * ((1 + C⁻¹) * δ * Real.exp C * C ^ 2) * ‖U‖ ^ 2) ≤
        ((C ^ 2 + C) / Real.sqrt L) * (1 + Real.exp C) * Real.exp (2 * C) * ‖U‖ ^ 2 := by
      have hterm_eq : Real.exp C * ((1 + C⁻¹) * δ * Real.exp C * C ^ 2) =
          ((C ^ 2 + C) / Real.sqrt L) * Real.exp (2 * C) := by
        rw [show δ = (Real.sqrt L)⁻¹ by simp [δ, deltaScale_of_pos hL]]
        have he2 : Real.exp C * Real.exp C = Real.exp (2 * C) := by rw [← Real.exp_add]; ring_nf
        calc
          Real.exp C * ((1 + C⁻¹) * (Real.sqrt L)⁻¹ * Real.exp C * C ^ 2)
              = ((C ^ 2 + C ^ 2 * C⁻¹) * (Real.sqrt L)⁻¹) * (Real.exp C * Real.exp C) := by ring
          _ = ((C ^ 2 + C) / Real.sqrt L) * Real.exp (2 * C) := by
              rw [he2, div_eq_mul_inv]; congr 2; field_simp [hC.ne']
      rw [hterm_eq]
      exact (mul_le_mul_of_nonneg_right hyhat_y0 (by positivity)).trans_eq (by ring)
    have hprod_le : ‖h 0 L - y₀‖ * ‖a L‖ ≤
        (2 * Real.exp (2 * C) + Real.sqrt 2 * Real.exp (4 * C) +
          ((C ^ 2 + C) / Real.sqrt L) * (1 + Real.exp C) * Real.exp (2 * C)) * ‖U‖ ^ 2 := by
      calc
        ‖h 0 L - y₀‖ * ‖a L‖
            ≤ ‖h 0 L - y₀‖ * (Real.exp C *
                (1 + (1 + C) * δ * Real.exp C + (1 + C⁻¹) * δ * Real.exp C * C ^ 2) * ‖U‖ ^ 2) :=
              mul_le_mul_of_nonneg_left haL_le (norm_nonneg _)
        _ = ‖h 0 L - y₀‖ * (Real.exp C * 1 * ‖U‖ ^ 2) +
              ‖h 0 L - y₀‖ * (Real.exp C * ((1 + C) * δ * Real.exp C) * ‖U‖ ^ 2) +
              ‖h 0 L - y₀‖ * (Real.exp C * ((1 + C⁻¹) * δ * Real.exp C * C ^ 2) * ‖U‖ ^ 2) := by
            ring
        _ ≤ _ := by have h123 := add_le_add (add_le_add hpiece1 hpiece2) hpiece3; linarith
    linarith

/-- General Hessian spectral norm bound parameterized by arbitrary `C > 0` and `L > 0`
(without requiring `L ≥ 5 C`). -/
theorem hessian_mseLoss_opNorm_le_general {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {C : ℝ} (hC : 0 < C) (hL : 0 < L) {x y : Fin N → EuclideanSpace ℝ (Fin d)}
    {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ C * deltaScale L)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) :
    ‖fderiv ℝ (∇ (mseLoss σ (deltaScale L) x y)) α‖ ≤
      if L = 1 then 3 * Real.exp (2 * C)
      else 3 * Real.exp (2 * C) + Real.sqrt 2 * Real.exp (4 * C) +
        ((C ^ 2 + C) / Real.sqrt L) * (1 + Real.exp C) * Real.exp (2 * C) := by
  let J : ParamSpace L d → ℝ := mseLoss σ (deltaScale L) x y
  have hJ : ContDiff ℝ 2 J := contDiff_mseLoss hσ.contDiff (deltaScale L) x y
  have hJ_diff : ∀ᶠ z in 𝓝 α, DifferentiableAt ℝ J z :=
    Filter.Eventually.of_forall fun z ↦ (hJ.differentiable (by norm_num)) z
  have hgrad_diff : HasFDerivAt (∇ J) (fderiv ℝ (∇ J) α) α :=
    ((hJ.gradient_right (m := 1) le_rfl).differentiable one_ne_zero α).hasFDerivAt
  have hsym := TauCeti.isSymmetric_of_hasFDerivAt_gradient hJ_diff hgrad_diff
  let M : ℝ := if L = 1 then 3 * Real.exp (2 * C)
    else 3 * Real.exp (2 * C) + Real.sqrt 2 * Real.exp (4 * C) +
      ((C ^ 2 + C) / Real.sqrt L) * (1 + Real.exp C) * Real.exp (2 * C)
  have hM : 0 ≤ M := by dsimp [M]; split_ifs <;> positivity
  refine opNorm_le_of_isSymmetric_quad hsym hM fun U ↦ ?_
  rw [inner_fderiv_gradient_eq_iteratedDeriv_two hJ α U]
  by_cases hN : N = 0
  · subst hN
    have hzero : (fun t : ℝ ↦ J (α + t • U)) = fun _ ↦ 0 := by ext t; simp [J, mseLoss_def]
    simpa only [hzero, iteratedDeriv_const, OfNat.ofNat_ne_zero, ↓reduceIte, abs_zero] using
      mul_nonneg hM (sq_nonneg ‖U‖)
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    let g : Fin N → ℝ → ℝ := fun i t ↦
      sampleLoss (y i) (resnetOutput σ (deltaScale L) (α + t • U) (x i))
    have hg_cd : ∀ i : Fin N, ContDiff ℝ 2 (g i) := fun i ↦
      (contDiff_sampleLoss hσ.contDiff (deltaScale L) (x i) (y i)).comp
        (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hJ_eq : (fun t : ℝ ↦ J (α + t • U)) =
        fun t ↦ (N : ℝ)⁻¹ * (∑ i : Fin N, g i) t := by
      ext t; simp [J, mseLoss_def, g, Finset.sum_apply]
    have hderiv1 : deriv (fun t : ℝ ↦ J (α + t • U)) =
        fun t ↦ (N : ℝ)⁻¹ * (∑ i : Fin N, deriv (g i)) t := by
      ext t
      rw [hJ_eq]
      have h1 := ((HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
        ((hg_cd i).differentiable (by norm_num) t).hasDerivAt).const_mul (N : ℝ)⁻¹).deriv
      simpa [Finset.sum_apply] using h1
    have hiter_eq : iteratedDeriv 2 (fun t : ℝ ↦ J (α + t • U)) 0 =
        (N : ℝ)⁻¹ * ∑ i : Fin N, iteratedDeriv 2 (g i) 0 := by
      rw [iteratedDeriv_succ', iteratedDeriv_one, hderiv1]
      have h2 := ((HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
        ((hg_cd i).differentiable_deriv_two 0).hasDerivAt).const_mul (N : ℝ)⁻¹).deriv
      rw [h2]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [iteratedDeriv_succ', iteratedDeriv_one]
    rw [hiter_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (inv_nonneg.mpr hNpos.le)).trans ?_
    have hsum : ∑ i : Fin N, |iteratedDeriv 2 (g i) 0| ≤ ∑ _i : Fin N, (M * ‖U‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ hessian_sample_quad_bound hσ hC hL hα U (hx i) (hy i)
    calc
      (N : ℝ)⁻¹ * ∑ i : Fin N, |iteratedDeriv 2 (g i) 0|
          ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (M * ‖U‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
      _ = M * ‖U‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hNpos.ne', one_mul]

/-- Sharp dimension-free Lemma `app:hessian` (with unit-norm data):
`‖∇² J_L(α)‖₂ ≤ 5 exp (4.3 c_α)`. -/
theorem hessian_mseLoss_opNorm_le_sharp {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 < c_α) (hL : 5 * c_α ≤ L) {x y : Fin N → EuclideanSpace ℝ (Fin d)}
    {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) :
    ‖fderiv ℝ (∇ (mseLoss σ (deltaScale L) x y)) α‖ ≤ 5 * Real.exp (4.3 * c_α) := by
  have hLr : (0 : ℝ) < L := by linarith
  have hLpos : 0 < L := Nat.cast_pos.mp hLr
  refine (hessian_mseLoss_opNorm_le_general hσ hc hLpos hα hx hy).trans ?_
  split_ifs with hL1
  · have hexp : Real.exp (2 * c_α) ≤ Real.exp (4.3 * c_α) := Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_pos (4.3 * c_α)]
  · have ht1 : 3 * Real.exp (2 * c_α) ≤ 3 * Real.exp (4.3 * c_α) := by gcongr; linarith
    have ht2 : Real.sqrt 2 * Real.exp (4 * c_α) ≤ 1.415 * Real.exp (4.3 * c_α) :=
      mul_le_mul ((Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩)
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by norm_num)
    have ht3 : ((c_α ^ 2 + c_α) / Real.sqrt L) * (1 + Real.exp c_α) * Real.exp (2 * c_α) ≤
        0.585 * Real.exp (4.3 * c_α) := by
      set s := Real.sqrt c_α
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hc
      have hs_sq : s ^ 2 = c_α := Real.sq_sqrt hc.le
      have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      have hsqrtL : Real.sqrt 5 * s ≤ Real.sqrt L := by
        rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hL
      have h1exp : 1 + Real.exp c_α ≤ 2 * Real.exp c_α := by linarith [Real.one_le_exp hc.le]
      have h2sqrt5 : 2 / Real.sqrt 5 ≤ (9 / 10 : ℝ) := by
        rw [div_le_iff₀ hs5_pos]
        refine (sq_le_sq₀ (by norm_num) (by positivity)).mp ?_
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hpoly : (9 / 10 : ℝ) * (s + s ^ 3) ≤
          (585 / 1000 : ℝ) * (1 + (13 / 10 : ℝ) * s ^ 2 + (169 / 200 : ℝ) * s ^ 4) := by
        nlinarith [sq_nonneg (s ^ 2 - (45 / 49 : ℝ) * s), sq_nonneg (s - (450 / 347 : ℝ))]
      have hexp13 : 1 + (13 / 10 : ℝ) * s ^ 2 + (169 / 200 : ℝ) * s ^ 4 ≤
          Real.exp (1.3 * c_α) := by
        have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 1.3 * c_α by positivity) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial,
          Nat.cast_one, div_one, pow_one] at hsum
        have hs4 : s ^ 4 = c_α ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs_sq]
        rw [hs_sq, hs4]; norm_num at hsum; linarith
      have hsc : (c_α ^ 2 + c_α) / (Real.sqrt 5 * s) = (s + s ^ 3) / Real.sqrt 5 := by
        rw [← hs_sq]; field_simp [hs_pos.ne', hs5_pos.ne']; ring
      have hdiv : (c_α ^ 2 + c_α) / Real.sqrt L ≤ (c_α ^ 2 + c_α) / (Real.sqrt 5 * s) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hs5_pos hs_pos) hsqrtL
      calc
        ((c_α ^ 2 + c_α) / Real.sqrt L) * (1 + Real.exp c_α) * Real.exp (2 * c_α)
            ≤ ((c_α ^ 2 + c_α) / (Real.sqrt 5 * s)) * (2 * Real.exp c_α) * Real.exp (2 * c_α) := by
              gcongr
        _ = (2 / Real.sqrt 5) * (s + s ^ 3) * Real.exp (3 * c_α) := by
              rw [hsc]
              have he3 : Real.exp c_α * Real.exp (2 * c_α) = Real.exp (3 * c_α) := by
                rw [← Real.exp_add]; congr 1; ring
              calc
                (s + s ^ 3) / Real.sqrt 5 * (2 * Real.exp c_α) * Real.exp (2 * c_α)
                    = (2 / Real.sqrt 5) * (s + s ^ 3) * (Real.exp c_α * Real.exp (2 * c_α)) := by
                      ring
                _ = (2 / Real.sqrt 5) * (s + s ^ 3) * Real.exp (3 * c_α) := by rw [he3]
        _ ≤ (9 / 10 : ℝ) * (s + s ^ 3) * Real.exp (3 * c_α) := by gcongr
        _ ≤ (585 / 1000 : ℝ) * (1 + (13 / 10 : ℝ) * s ^ 2 + (169 / 200 : ℝ) * s ^ 4) *
              Real.exp (3 * c_α) := by gcongr
        _ ≤ (585 / 1000 : ℝ) * Real.exp (1.3 * c_α) * Real.exp (3 * c_α) := by gcongr
        _ = 0.585 * Real.exp (4.3 * c_α) := by
              rw [mul_assoc, ← Real.exp_add]; norm_num; ring
    linarith

/-- Lemma `app:hessian` (with unit-norm data): `‖∇² J_L(α)‖₂ ≤ 5 d exp (4.3 c_α)`. -/
theorem hessian_mseLoss_opNorm_le {N L d : ℕ} {σ : ℝ → ℝ} (hσ : IsSmoothActivation σ)
    {c_α : ℝ} (hc : 0 < c_α) (hL : 5 * c_α ≤ L) {x y : Fin N → EuclideanSpace ℝ (Fin d)}
    {α : ParamSpace L d} (hα : weightMaxFrobNorm α ≤ c_α * deltaScale L)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) :
    ‖fderiv ℝ (∇ (mseLoss σ (deltaScale L) x y)) α‖ ≤ 5 * (d : ℝ) * Real.exp (4.3 * c_α) := by
  by_cases hd : d = 0
  · subst hd
    have hsub : Subsingleton (ParamSpace L 0) :=
      ⟨fun a b ↦ by ext p; exact Fin.elim0 p.2.1⟩
    have hzero : fderiv ℝ (∇ (mseLoss σ (deltaScale L) x y)) α = 0 := by
      ext v; have hv : v = 0 := Subsingleton.elim v 0; simp [hv]
    simp [hzero]
  · have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd)
    refine (hessian_mseLoss_opNorm_le_sharp hσ hc hL hα hx hy).trans ?_
    calc
      5 * Real.exp (4.3 * c_α) = 5 * 1 * Real.exp (4.3 * c_α) := by ring
      _ ≤ 5 * (d : ℝ) * Real.exp (4.3 * c_α) := by gcongr

end Papers.arxiv_2204_07261
