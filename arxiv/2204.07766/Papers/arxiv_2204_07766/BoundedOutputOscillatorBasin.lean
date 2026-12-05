module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Venus Pasandi, Hamid Sadeghian, Mehdi Keshmiri, and Daniele Pucci, "An Integrated Programmable
CPG with Bounded Output", arXiv:2204.07766 (v1), https://arxiv.org/abs/2204.07766 (DOI:
10.1109/TAC.2022.3166715). Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2204_07766.BoundedOutputOscillatorGlobalAOS

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Bounded Output Oscillator Phase Derivatives & Regular Basin (`arXiv:2204.07766v1`, App. C.3)

This module formalizes the second phase derivative `bmdvoDistPhiPhi`, the $\gamma$-independent
residual `bmdvoDistPhiResidual`, the exact phase and trajectory derivative identities for
`bmdvoDist` and `bmdvoDistPhi`, and the uniform regular-projection basin constants under standard
Lean axioms.

## Main declarations

* `bmdvoDistPhiPhi`, `bmdvoDistPhiPhi_def`: second phase derivative $\mathrm{d}_{\varphi\varphi}$
  of `bmdvoDist`.
* `bmdvoDistPhiResidual`, `bmdvoDistPhiResidual_def`: $\gamma$-independent residual in the ODE for
  $\mathrm{d}_\varphi$.
* `bmdvoDist_hasDerivAt_phase`, `bmdvoDistPhi_hasDerivAt_phase`, `hasDerivWithinAt_bmdvoDistPhi`:
  phase and trajectory derivative identities for `bmdvoDist` and `bmdvoDistPhi`.
* `bmdvo_exists_regular_basin_constants`: uniform strong convexity and residual bounds on a
  Lyapunov sublevel neighborhood of a regular curve.

## Source correspondence

* Section 6, Theorem 3
  ( Part 3) & Appendix C.3.

## Formalization Notes

See `README.md#formalization-notes` (Erratum 1 for BMDVO).
-/

public section

namespace Papers.arxiv_2204_07766

open Filter MeasureTheory Set Topology
open scoped Matrix NNReal RealInnerProductSpace

section BoundedOutputBasinHelpers

private lemma one_sub_tanh_sq_pos_basin (x : ℝ) : 0 < 1 - Real.tanh x ^ 2 := by
  have h1 := Real.neg_one_lt_tanh x
  have h2 := Real.tanh_lt_one x
  nlinarith

private lemma shapeFst_sub_basin {n : ℕ} (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    shapeFst (x - y) = shapeFst x - shapeFst y :=
  shapeFstCLM.map_sub x y

private lemma shapeSnd_sub_basin {n : ℕ} (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    shapeSnd (x - y) = shapeSnd x - shapeSnd y :=
  shapeSndCLM.map_sub x y

private lemma norm_matMulVec_le_basin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖matMulVec A x‖ ≤ ‖matMulVecCLM A‖ * ‖x‖ :=
  (matMulVecCLM A).le_opNorm x

private lemma norm_shapeFst_le_basin {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) :
    ‖shapeFst x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  conv_rhs => rw [← mkShape_shapeFst_shapeSnd x, norm_sq_mkShape]
  exact le_add_of_nonneg_right (sq_nonneg ‖shapeSnd x‖)

private lemma norm_shapeSnd_le_basin {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) :
    ‖shapeSnd x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  conv_rhs => rw [← mkShape_shapeFst_shapeSnd x, norm_sq_mkShape]
  exact le_add_of_nonneg_left (sq_nonneg ‖shapeFst x‖)

private lemma norm_mkShape_le_basin {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ‖mkShape u v‖ ≤ ‖u‖ + ‖v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_mkShape]
  nlinarith [norm_nonneg u, norm_nonneg v]

private lemma sub_matMulVec_basin {m n : ℕ} (A C : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec (A - C) x = matMulVec A x - matMulVec C x := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [matMulVec_apply, Matrix.sub_mulVec]

private lemma matMulVec_neg_basin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matMulVec A (-x) = -matMulVec A x :=
  (matMulVecCLM A).map_neg x

private lemma diag_pos_of_posDef_basin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (i : Fin n) : 0 < A i i := by
  let e : Fin n → ℝ := Pi.single i 1
  have he : e ≠ 0 := by
    intro h0
    have h1 : e i = 0 := congrFun h0 i
    simp [e] at h1
  have hpos := hA.dotProduct_mulVec_pos he
  have hval : star e ⬝ᵥ A.mulVec e = A i i := by
    simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
  rwa [hval] at hpos

private lemma inv_eq_diagonal_of_isDiag_basin {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hB_diag : B.IsDiag) :
    B⁻¹ = Matrix.diagonal (fun i ↦ (B i i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  have hB_eq : B = Matrix.diagonal (fun i ↦ B i i) := hB_diag.diagonal_diag.symm
  conv_lhs => rw [hB_eq]
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [(diag_pos_of_posDef_basin hB i).ne']
  · simp [hij]

private lemma mul_inv_eq_one_of_isDiag_basin {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hB_diag : B.IsDiag) : B * B⁻¹ = 1 := by
  rw [inv_eq_diagonal_of_isDiag_basin hB hB_diag]
  conv_lhs => rw [hB_diag.diagonal_diag.symm]
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [(diag_pos_of_posDef_basin hB i).ne']
  · simp [hij]

private lemma periodic_bmdvoPsi_basin {n : ℕ}
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hf_per : Function.Periodic f T)
    (s₁ : EuclideanSpace ℝ (Fin n)) :
    Function.Periodic (bmdvoPsi yMin yMax dyMax f s₁) T := fun φ ↦ by
  have hd1 := periodic_deriv_of_periodic hf_per
  ext i
  simp [bmdvoPsi_apply, bmdvoPsiArg_apply, hf_per φ, hd1 φ]

private lemma periodic_bmdvoPsiPhi_basin {n : ℕ}
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hf_per : Function.Periodic f T)
    (s₁ : EuclideanSpace ℝ (Fin n)) :
    Function.Periodic (bmdvoPsiPhi yMin yMax dyMax f s₁) T := fun φ ↦ by
  have hd1 := periodic_deriv_of_periodic hf_per
  have hd2 := periodic_deriv_of_periodic hd1
  have hgp : bmdvoDesiredPos yMin yMax f (φ + T) = bmdvoDesiredPos yMin yMax f φ := by
    ext i; simp [bmdvoDesiredPos_apply, hf_per φ]
  have hgv : bmdvoDesiredVel dyMax f (φ + T) = bmdvoDesiredVel dyMax f φ := by
    ext i; simp [bmdvoDesiredVel_apply, hd1 φ]
  have hga : bmdvoGa dyMax f (φ + T) = bmdvoGa dyMax f φ := by
    ext i; simp [bmdvoGa_apply, hgv, hd2 φ]
  have hpsi := periodic_bmdvoPsi_basin yMin yMax dyMax hf_per s₁ φ
  ext i
  simp [bmdvoPsiPhi_apply, hpsi, hgp, hgv, hga]

end BoundedOutputBasinHelpers

section PhaseDerivativesAndRegularBasin

/-- Second phase derivative $\mathrm{d}_{\varphi\varphi}$ of `bmdvoDist B K D yMin yMax dyMax f`. -/
noncomputable def bmdvoDistPhiPhi {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) : ℝ :=
  let s₁ := shapeFst (stateShape z)
  let φ := statePhase z
  let e₁ := bmdvoErr1 yMin yMax f z
  let e₂ := bmdvoErr2 yMin yMax dyMax f z
  let gp := bmdvoDesiredPos yMin yMax f φ
  let gv := bmdvoDesiredVel dyMax f φ
  let gp' := matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) gp)
    (matMulVec (diagVec dyMax) (vecTanh gv))
  let gp'' := deriv (fun r ↦
    matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f r))
      (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f r)))) φ
  let psiPhi := bmdvoPsiPhi yMin yMax dyMax f s₁ φ
  let psiPhiPhi := deriv (fun r ↦ bmdvoPsiPhi yMin yMax dyMax f s₁ r) φ
  (⟪matMulVec Dᵀ gp' + matMulVec Bᵀ psiPhi, gp'⟫ +
      ⟪matMulVec Bᵀ gp' + matMulVec Kᵀ psiPhi, psiPhi⟫) -
    (⟪matMulVec Dᵀ e₁ + matMulVec Bᵀ e₂, gp''⟫ +
      ⟪matMulVec Bᵀ e₁ + matMulVec Kᵀ e₂, psiPhiPhi⟫)

/-- Definitional equation for `bmdvoDistPhiPhi`. -/
theorem bmdvoDistPhiPhi_def {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    bmdvoDistPhiPhi B K D yMin yMax dyMax f z =
      let s₁ := shapeFst (stateShape z)
      let φ := statePhase z
      let e₁ := bmdvoErr1 yMin yMax f z
      let e₂ := bmdvoErr2 yMin yMax dyMax f z
      let gp := bmdvoDesiredPos yMin yMax f φ
      let gv := bmdvoDesiredVel dyMax f φ
      let gp' := matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) gp)
        (matMulVec (diagVec dyMax) (vecTanh gv))
      let gp'' := deriv (fun r ↦
        matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f r))
          (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f r)))) φ
      let psiPhi := bmdvoPsiPhi yMin yMax dyMax f s₁ φ
      let psiPhiPhi := deriv (fun r ↦ bmdvoPsiPhi yMin yMax dyMax f s₁ r) φ
      (⟪matMulVec Dᵀ gp' + matMulVec Bᵀ psiPhi, gp'⟫ +
          ⟪matMulVec Bᵀ gp' + matMulVec Kᵀ psiPhi, psiPhi⟫) -
        (⟪matMulVec Dᵀ e₁ + matMulVec Bᵀ e₂, gp''⟫ +
          ⟪matMulVec Bᵀ e₁ + matMulVec Kᵀ e₂, psiPhiPhi⟫) := by rfl

/-- $\gamma$-independent residual in $\frac{d}{dt}\mathrm{d}_\varphi =
-\gamma \mathrm{d}_{\varphi\varphi}\mathrm{d}_\varphi - \mathrm{residual}$. -/
noncomputable def bmdvoDistPhiResidual {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) : ℝ :=
  let s₁ := shapeFst (stateShape z)
  let s₂ := shapeSnd (stateShape z)
  let φ := statePhase z
  let e₁ := bmdvoErr1 yMin yMax f z
  let e₂ := bmdvoErr2 yMin yMax dyMax f z
  let gp := bmdvoDesiredPos yMin yMax f φ
  let gv := bmdvoDesiredVel dyMax f φ
  let gp' := matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) gp)
    (matMulVec (diagVec dyMax) (vecTanh gv))
  let gp'' := deriv (fun r ↦
    matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f r))
      (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f r)))) φ
  let psiPhi := bmdvoPsiPhi yMin yMax dyMax f s₁ φ
  let psiPhiPhi := deriv (fun r ↦ bmdvoPsiPhi yMin yMax dyMax f s₁ r) φ
  let ds₁ := matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) s₁)
    (matMulVec (diagVec dyMax) (vecTanh s₂))
  let d_s₁_psiPhi := fderiv ℝ
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ bmdvoPsiPhi yMin yMax dyMax f p.1 p.2)
    (s₁, φ) (ds₁, 0)
  let flux := matMulVec ((B - K * B⁻¹ * D) * bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) s₁ *
    diagVec dyMax) (vecTanh s₂ - vecTanh (bmdvoPsi yMin yMax dyMax f s₁ φ))
  ⟪matMulVec Dᵀ e₁ + matMulVec Bᵀ e₂, gp''⟫ +
    ⟪matMulVec Bᵀ e₁ + matMulVec Kᵀ e₂, psiPhiPhi + d_s₁_psiPhi⟫ -
    ⟪matMulVec B (matMulVec B e₁ + matMulVec K e₂), gp'⟫ -
    ⟪matMulVec K (matMulVec B e₁ + matMulVec K e₂) - flux, psiPhi⟫

/-- Definitional equation for `bmdvoDistPhiResidual`. -/
theorem bmdvoDistPhiResidual_def {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    bmdvoDistPhiResidual B K D yMin yMax dyMax f z =
      let s₁ := shapeFst (stateShape z)
      let s₂ := shapeSnd (stateShape z)
      let φ := statePhase z
      let e₁ := bmdvoErr1 yMin yMax f z
      let e₂ := bmdvoErr2 yMin yMax dyMax f z
      let gp := bmdvoDesiredPos yMin yMax f φ
      let gv := bmdvoDesiredVel dyMax f φ
      let gp' := matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) gp)
        (matMulVec (diagVec dyMax) (vecTanh gv))
      let gp'' := deriv (fun r ↦
        matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f r))
          (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f r)))) φ
      let psiPhi := bmdvoPsiPhi yMin yMax dyMax f s₁ φ
      let psiPhiPhi := deriv (fun r ↦ bmdvoPsiPhi yMin yMax dyMax f s₁ r) φ
      let ds₁ := matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) s₁)
        (matMulVec (diagVec dyMax) (vecTanh s₂))
      let d_s₁_psiPhi := fderiv ℝ
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ bmdvoPsiPhi yMin yMax dyMax f p.1 p.2)
        (s₁, φ) (ds₁, 0)
      let flux := matMulVec ((B - K * B⁻¹ * D) * bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) s₁ *
        diagVec dyMax) (vecTanh s₂ - vecTanh (bmdvoPsi yMin yMax dyMax f s₁ φ))
      ⟪matMulVec Dᵀ e₁ + matMulVec Bᵀ e₂, gp''⟫ +
        ⟪matMulVec Bᵀ e₁ + matMulVec Kᵀ e₂, psiPhiPhi + d_s₁_psiPhi⟫ -
        ⟪matMulVec B (matMulVec B e₁ + matMulVec K e₂), gp'⟫ -
        ⟪matMulVec K (matMulVec B e₁ + matMulVec K e₂) - flux, psiPhi⟫ := by rfl

private lemma contDiff_toLp_of_coord_basin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {k : WithTop ℕ∞} {g : E → Fin m → ℝ}
    (hg : ∀ i : Fin m, ContDiff ℝ k (fun x ↦ g x i)) :
    ContDiff ℝ k (fun x ↦ WithLp.toLp 2 (g x)) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm
  change ContDiff ℝ k (fun x ↦ e (g x))
  exact e.contDiff.comp (contDiff_pi.mpr hg)

private lemma contDiff_coord_basin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {k : WithTop ℕ∞} {g : E → EuclideanSpace ℝ (Fin m)}
    (hg : ContDiff ℝ k g) (i : Fin m) :
    ContDiff ℝ k (fun x ↦ (g x i : ℝ)) :=
  ((coordCLM i).contDiff.of_le le_top).comp hg

private lemma contDiff_gpDeriv_basin {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i) :
    ContDiff ℝ 1 (fun r ↦
      matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f r))
        (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f r)))) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  obtain ⟨hfQ, _⟩ := psiDefinable_strict hy hdy hf2 hT hf_per hf_pos_bd hstrict
  have hgp := contDiff_bmdvoDesiredPos hy (hf.of_le (by decide)) hfQ
  have hgv := contDiff_bmdvoDesiredVel hdy hf2 hfQ
  have heq : (fun r ↦
        matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f r))
          (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f r)))) =
      fun r ↦ WithLp.toLp 2 fun i ↦
        (bmdvoDeltaY yMin yMax i *
          (1 - Real.tanh (bmdvoDesiredPos yMin yMax f r i) ^ 2))⁻¹ *
          (dyMax i * Real.tanh (bmdvoDesiredVel dyMax f r i)) := by
    ext r i
    simp only [matMulVec_apply, bmdvoJacInvDiag_def, diagVec_def, Matrix.mulVec_diagonal,
      vecTanh_apply]
  rw [heq]
  refine contDiff_toLp_of_coord_basin fun i ↦ ?_
  have hgpi : ContDiff ℝ 1 (fun r ↦ Real.tanh (bmdvoDesiredPos yMin yMax f r i)) :=
    (Real.contDiff_tanh.of_le le_top).comp (contDiff_coord_basin hgp i)
  have hgvi : ContDiff ℝ 1 (fun r ↦ Real.tanh (bmdvoDesiredVel dyMax f r i)) :=
    (Real.contDiff_tanh.of_le le_top).comp (contDiff_coord_basin hgv i)
  have hjGpInv : ContDiff ℝ 1 (fun r ↦
      (bmdvoDeltaY yMin yMax i * (1 - Real.tanh (bmdvoDesiredPos yMin yMax f r i) ^ 2))⁻¹) :=
    (contDiff_const.mul (contDiff_const.sub (hgpi.pow 2))).inv fun _ ↦
      (mul_pos (bmdvoDeltaY_pos hy i) (one_sub_tanh_sq_pos_basin _)).ne'
  exact hjGpInv.mul (contDiff_const.mul hgvi)

private lemma hasDerivAt_bmdvoPsi_phase_basin {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    (s₁ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    HasDerivAt (fun r ↦ bmdvoPsi yMin yMax dyMax f s₁ r)
      (bmdvoPsiPhi yMin yMax dyMax f s₁ τ) τ := by
  have hs1 : HasDerivAt (fun _ : ℝ ↦ s₁)
      (matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) s₁)
        (matMulVec (diagVec dyMax) (vecTanh (0 : EuclideanSpace ℝ (Fin n))))) τ := by
    rw [vecTanh_zero, matMulVec_zero, matMulVec_zero]
    exact hasDerivAt_const τ s₁
  have h := hasDerivAt_bmdvoPsi (s₁ := fun _ ↦ s₁) (s₂ := fun _ ↦ 0) (φ := id) (φ' := fun _ ↦ 1)
    hy hdy hf hT hf_per hf_pos_bd hstrict hs1 (hasDerivAt_id τ)
  have hpsiT0 : bmdvoPsiT yMin yMax dyMax f s₁ 0 τ = 0 := by
    ext i; simp [bmdvoPsiT_apply]
  simpa [one_smul, hpsiT0] using h

private lemma psiPhiPhi_eq_fderiv_basin {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    (s₁ : EuclideanSpace ℝ (Fin n)) (τ : ℝ) :
    deriv (fun r ↦ bmdvoPsiPhi yMin yMax dyMax f s₁ r) τ =
      fderiv ℝ (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ bmdvoPsiPhi yMin yMax dyMax f p.1 p.2)
        (s₁, τ) (0, 1) := by
  let G : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ bmdvoPsiPhi yMin yMax dyMax f p.1 p.2
  have hG_diff : Differentiable ℝ G :=
    (contDiff_bmdvoPsiPhi hy hdy hf hT hf_per hf_pos_bd hstrict).differentiable one_ne_zero
  have hline : HasDerivAt (fun r : ℝ ↦ (s₁, r)) (0, (1 : ℝ)) τ :=
    (hasDerivAt_const τ s₁).prodMk (hasDerivAt_id τ)
  have hcomp : HasDerivAt (fun r ↦ G (s₁, r)) (fderiv ℝ G (s₁, τ) (0, 1)) τ :=
    (hG_diff (s₁, τ)).hasFDerivAt.comp_hasDerivAt τ hline
  exact hcomp.deriv

/-- Phase derivative of `bmdvoDist B K D yMin yMax dyMax f x τ` with respect to `τ`. -/
theorem bmdvoDist_hasDerivAt_phase {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (hB_diag : B.IsDiag) (hK_diag : K.IsDiag) (hD_diag : D.IsDiag)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    (x : EuclideanSpace ℝ (Fin (2 * n))) (τ : ℝ) :
    HasDerivAt (fun r ↦ bmdvoDist B K D yMin yMax dyMax f x r)
      (bmdvoDistPhi B K D yMin yMax dyMax f (mkState x τ)) τ := by
  obtain ⟨hfQ, _⟩ := psiDefinable_strict hy hdy hf hT hf_per hf_pos_bd hstrict
  let gp' := matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f τ))
    (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f τ)))
  let psiPhi := bmdvoPsiPhi yMin yMax dyMax f (shapeFst x) τ
  have he1_d : HasDerivAt (fun r ↦ bmdvoErr1 yMin yMax f (mkState x r)) (-gp') τ := by
    have hgp := hasDerivAt_bmdvoDesiredPos (φ := id) (φ' := fun _ ↦ 1) hy hdy hf hfQ
      (hasDerivAt_id τ)
    simpa only [bmdvoErr1_mkState, id_eq, one_smul] using hgp.const_sub (shapeFst x)
  have he2_d : HasDerivAt (fun r ↦ bmdvoErr2 yMin yMax dyMax f (mkState x r)) (-psiPhi) τ := by
    have hpsi := hasDerivAt_bmdvoPsi_phase_basin hy hdy hf hT hf_per hf_pos_bd hstrict
      (shapeFst x) τ
    simpa only [bmdvoErr2_mkState] using hpsi.const_sub (shapeSnd x)
  have herr_d : HasDerivAt
      (fun r ↦ mkShape (bmdvoErr1 yMin yMax f (mkState x r))
        (bmdvoErr2 yMin yMax dyMax f (mkState x r)))
      (mkShape (-gp') (-psiPhi)) τ :=
    hasDerivAt_mkShape (s₁' := fun _ ↦ -gp') (s₂' := fun _ ↦ -psiPhi) he1_d he2_d
  let P := bmdvoBlockP B K D
  have hP_symm : P.IsSymm := bmdvoBlockP_isSymm hD_diag.isSymm hK_diag.isSymm
  have hP_d : HasDerivAt
      (fun r ↦ matMulVec P (mkShape (bmdvoErr1 yMin yMax f (mkState x r))
        (bmdvoErr2 yMin yMax dyMax f (mkState x r))))
      (matMulVec P (mkShape (-gp') (-psiPhi))) τ := by
    have h := (matMulVecCLM P).hasFDerivAt.comp_hasDerivAt τ herr_d
    simpa only [Function.comp_def, matMulVecCLM_apply] using h
  have hV_eq : (fun r ↦ bmdvoDist B K D yMin yMax dyMax f x r) = fun r ↦
      (1 / 2 : ℝ) * ⟪mkShape (bmdvoErr1 yMin yMax f (mkState x r))
        (bmdvoErr2 yMin yMax dyMax f (mkState x r)),
        matMulVec P (mkShape (bmdvoErr1 yMin yMax f (mkState x r))
          (bmdvoErr2 yMin yMax dyMax f (mkState x r)))⟫ := by
    ext r; rw [bmdvoDist_def, lyapunovV3_def]
  rw [hV_eq]
  refine ((herr_d.inner ℝ hP_d).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  let errτ := mkShape (bmdvoErr1 yMin yMax f (mkState x τ))
    (bmdvoErr2 yMin yMax dyMax f (mkState x τ))
  have hsymm :
      (1 / 2 : ℝ) * (⟪errτ, matMulVec P (mkShape (-gp') (-psiPhi))⟫ +
        ⟪mkShape (-gp') (-psiPhi), matMulVec P errτ⟫) =
        ⟪errτ, matMulVec P (mkShape (-gp') (-psiPhi))⟫ := by
    rw [← inner_matMulVec_symm hP_symm (mkShape (-gp') (-psiPhi)) errτ,
      real_inner_comm (matMulVec P (mkShape (-gp') (-psiPhi))) errτ]
    ring
  rw [hsymm]
  dsimp only [errτ, P]
  rw [inner_mkShape_bmdvoBlockP, hB_diag.isSymm.eq, bmdvoDistPhi_def, bmdvoPhaseFeedback_def,
    stateShape_mkState, statePhase_mkState, hD_diag.isSymm.eq, hB_diag.isSymm.eq,
    hK_diag.isSymm.eq]
  simp only [matMulVec_neg_basin, inner_neg_right, inner_add_left]
  rw [(inner_matMulVec_symm hD_diag.isSymm _ _).symm,
    (inner_matMulVec_symm hB_diag.isSymm _ _).symm,
    (inner_matMulVec_symm hB_diag.isSymm _ _).symm,
    (inner_matMulVec_symm hK_diag.isSymm _ _).symm]
  ring

/-- Phase derivative of `bmdvoDistPhi B K D yMin yMax dyMax f (mkState x τ)` with respect to `τ`. -/
theorem bmdvoDistPhi_hasDerivAt_phase {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    (x : EuclideanSpace ℝ (Fin (2 * n))) (τ : ℝ) :
    HasDerivAt (fun r ↦ bmdvoDistPhi B K D yMin yMax dyMax f (mkState x r))
      (bmdvoDistPhiPhi B K D yMin yMax dyMax f (mkState x τ)) τ := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  obtain ⟨hfQ, _⟩ := psiDefinable_strict hy hdy hf2 hT hf_per hf_pos_bd hstrict
  let gp' := fun r ↦
    matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f r))
      (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f r)))
  let gp'' := deriv gp' τ
  let psiPhi := fun r ↦ bmdvoPsiPhi yMin yMax dyMax f (shapeFst x) r
  let psiPhiPhi := deriv psiPhi τ
  have he1_d : HasDerivAt (fun r ↦ bmdvoErr1 yMin yMax f (mkState x r)) (-gp' τ) τ := by
    have hgp := hasDerivAt_bmdvoDesiredPos (φ := id) (φ' := fun _ ↦ 1) hy hdy hf2 hfQ
      (hasDerivAt_id τ)
    simpa only [bmdvoErr1_mkState, id_eq, one_smul] using hgp.const_sub (shapeFst x)
  have he2_d : HasDerivAt (fun r ↦ bmdvoErr2 yMin yMax dyMax f (mkState x r)) (-psiPhi τ) τ := by
    have hpsi := hasDerivAt_bmdvoPsi_phase_basin hy hdy hf2 hT hf_per hf_pos_bd hstrict
      (shapeFst x) τ
    simpa only [bmdvoErr2_mkState] using hpsi.const_sub (shapeSnd x)
  have hw1_d : HasDerivAt
      (fun r ↦ matMulVec Dᵀ (bmdvoErr1 yMin yMax f (mkState x r)) +
        matMulVec Bᵀ (bmdvoErr2 yMin yMax dyMax f (mkState x r)))
      (matMulVec Dᵀ (-gp' τ) + matMulVec Bᵀ (-psiPhi τ)) τ :=
    ((matMulVecCLM Dᵀ).hasFDerivAt.comp_hasDerivAt τ he1_d).add
      ((matMulVecCLM Bᵀ).hasFDerivAt.comp_hasDerivAt τ he2_d)
  have hw2_d : HasDerivAt
      (fun r ↦ matMulVec Bᵀ (bmdvoErr1 yMin yMax f (mkState x r)) +
        matMulVec Kᵀ (bmdvoErr2 yMin yMax dyMax f (mkState x r)))
      (matMulVec Bᵀ (-gp' τ) + matMulVec Kᵀ (-psiPhi τ)) τ :=
    ((matMulVecCLM Bᵀ).hasFDerivAt.comp_hasDerivAt τ he1_d).add
      ((matMulVecCLM Kᵀ).hasFDerivAt.comp_hasDerivAt τ he2_d)
  have hgp'_d : HasDerivAt gp' gp'' τ :=
    ((contDiff_gpDeriv_basin hy hdy hf hT hf_per hf_pos_bd hstrict).differentiable
      one_ne_zero τ).hasDerivAt
  have hpsiPhi_d : HasDerivAt psiPhi psiPhiPhi τ := by
    have hG :=
      (contDiff_bmdvoPsiPhi hy hdy hf hT hf_per hf_pos_bd hstrict).differentiable one_ne_zero
    have hline : Differentiable ℝ (fun r : ℝ ↦ (shapeFst x, r)) :=
      (differentiable_const (shapeFst x)).prodMk differentiable_id
    exact (hG.comp hline τ).hasDerivAt
  have heq : (fun r ↦ bmdvoDistPhi B K D yMin yMax dyMax f (mkState x r)) = fun r ↦
      -(⟪matMulVec Dᵀ (bmdvoErr1 yMin yMax f (mkState x r)) +
          matMulVec Bᵀ (bmdvoErr2 yMin yMax dyMax f (mkState x r)), gp' r⟫ +
        ⟪matMulVec Bᵀ (bmdvoErr1 yMin yMax f (mkState x r)) +
          matMulVec Kᵀ (bmdvoErr2 yMin yMax dyMax f (mkState x r)), psiPhi r⟫) := by
    ext r
    rw [bmdvoDistPhi_def, bmdvoPhaseFeedback_def, stateShape_mkState, statePhase_mkState]
  rw [heq]
  refine ((hw1_d.inner ℝ hgp'_d).add (hw2_d.inner ℝ hpsiPhi_d)).neg.congr_deriv ?_
  rw [bmdvoDistPhiPhi_def, stateShape_mkState, statePhase_mkState]
  simp only [matMulVec_neg_basin, inner_neg_left, inner_add_left]
  ring

/-- Time derivative of `bmdvoDistPhi B K D yMin yMax dyMax f (z u)` along forward trajectories of
`bmdvoVectorField`. -/
theorem hasDerivWithinAt_bmdvoDistPhi {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.PosDef) (hB_diag : B.IsDiag) (hK_diag : K.IsDiag) (hD_diag : D.IsDiag)
    (γ : ℝ) {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    {z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))} {s : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z (bmdvoVectorField B K D γ yMin yMax dyMax f (z t)) s t) :
    HasDerivWithinAt (fun u ↦ bmdvoDistPhi B K D yMin yMax dyMax f (z u))
      (-(γ * bmdvoDistPhiPhi B K D yMin yMax dyMax f (z t)) *
        bmdvoDistPhi B K D yMin yMax dyMax f (z t) -
        bmdvoDistPhiResidual B K D yMin yMax dyMax f (z t)) s t := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  obtain ⟨he1, he2⟩ :=
    hasDerivWithinAt_bmdvo_errors B K D γ hy hdy hf2 hT hf_per hf_pos_bd hstrict hz
  let s₁ := shapeFst (stateShape (z t))
  let s₂ := shapeSnd (stateShape (z t))
  let φ := statePhase (z t)
  let e₁ := bmdvoErr1 yMin yMax f (z t)
  let e₂ := bmdvoErr2 yMin yMax dyMax f (z t)
  let ψ := bmdvoPsi yMin yMax dyMax f s₁ φ
  let jS1Inv := bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) s₁
  let gp' := fun r ↦
    matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f r))
      (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f r)))
  let gp'' := deriv gp' φ
  let psiPhi := bmdvoPsiPhi yMin yMax dyMax f s₁ φ
  let psiPhiPhi := deriv (fun r ↦ bmdvoPsiPhi yMin yMax dyMax f s₁ r) φ
  let ds₁ := matMulVec jS1Inv (matMulVec (diagVec dyMax) (vecTanh s₂))
  let G : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ bmdvoPsiPhi yMin yMax dyMax f p.1 p.2
  let d_s₁_psiPhi := fderiv ℝ G (s₁, φ) (ds₁, 0)
  let W := bmdvoPhaseFeedback B K D yMin yMax dyMax f (z t)
  have hs1_d : HasDerivWithinAt (fun u ↦ shapeFst (stateShape (z u))) ds₁ s t := by
    have h := shapeFstCLM.hasFDerivAt.comp_hasDerivWithinAt t
      (stateShapeCLM.hasFDerivAt.comp_hasDerivWithinAt t hz)
    simpa only [Function.comp_def, stateShapeCLM_apply, shapeFstCLM_apply,
      stateShape_bmdvoVectorField, shapeFst_mkShape] using h
  have hph_d : HasDerivWithinAt (fun u ↦ statePhase (z u)) (1 + γ * W) s t := by
    have h := statePhaseCLM.hasFDerivAt.comp_hasDerivWithinAt t hz
    simpa only [Function.comp_def, statePhaseCLM_apply, statePhase_bmdvoVectorField] using h
  have hw1_d : HasDerivWithinAt
      (fun u ↦ matMulVec Dᵀ (bmdvoErr1 yMin yMax f (z u)) +
        matMulVec Bᵀ (bmdvoErr2 yMin yMax dyMax f (z u)))
      (matMulVec Dᵀ (matMulVec (jS1Inv * diagVec dyMax) (vecTanh s₂ - vecTanh ψ) -
          (γ * W) • gp' φ) +
        matMulVec Bᵀ (-matMulVec B e₁ - matMulVec K e₂ -
          matMulVec (B⁻¹ * D * jS1Inv * diagVec dyMax) (vecTanh s₂ - vecTanh ψ) -
          (γ * W) • psiPhi)) s t :=
    ((matMulVecCLM Dᵀ).hasFDerivAt.comp_hasDerivWithinAt t he1).add
      ((matMulVecCLM Bᵀ).hasFDerivAt.comp_hasDerivWithinAt t he2)
  have hw2_d : HasDerivWithinAt
      (fun u ↦ matMulVec Bᵀ (bmdvoErr1 yMin yMax f (z u)) +
        matMulVec Kᵀ (bmdvoErr2 yMin yMax dyMax f (z u)))
      (matMulVec Bᵀ (matMulVec (jS1Inv * diagVec dyMax) (vecTanh s₂ - vecTanh ψ) -
          (γ * W) • gp' φ) +
        matMulVec Kᵀ (-matMulVec B e₁ - matMulVec K e₂ -
          matMulVec (B⁻¹ * D * jS1Inv * diagVec dyMax) (vecTanh s₂ - vecTanh ψ) -
          (γ * W) • psiPhi)) s t :=
    ((matMulVecCLM Bᵀ).hasFDerivAt.comp_hasDerivWithinAt t he1).add
      ((matMulVecCLM Kᵀ).hasFDerivAt.comp_hasDerivWithinAt t he2)
  have hgp'_d : HasDerivWithinAt (fun u ↦ gp' (statePhase (z u))) ((1 + γ * W) • gp'') s t := by
    have h0 : HasDerivAt gp' gp'' (statePhase (z t)) :=
      ((contDiff_gpDeriv_basin hy hdy hf hT hf_per hf_pos_bd hstrict).differentiable
        one_ne_zero (statePhase (z t))).hasDerivAt
    exact h0.scomp_hasDerivWithinAt t hph_d
  have hpsiPhi_d : HasDerivWithinAt
      (fun u ↦ bmdvoPsiPhi yMin yMax dyMax f (shapeFst (stateShape (z u))) (statePhase (z u)))
      (d_s₁_psiPhi + (1 + γ * W) • psiPhiPhi) s t := by
    have hG_diff := (contDiff_bmdvoPsiPhi hy hdy hf hT hf_per hf_pos_bd hstrict).differentiable
      one_ne_zero
    have hpair : HasDerivWithinAt (fun u ↦ (shapeFst (stateShape (z u)), statePhase (z u)))
        (ds₁, 1 + γ * W) s t := hs1_d.prodMk hph_d
    have hcomp := (hG_diff (s₁, φ)).hasFDerivAt.comp_hasDerivWithinAt t hpair
    refine hcomp.congr_deriv ?_
    have hsplit : (ds₁, 1 + γ * W) =
        (ds₁, (0 : ℝ)) + (1 + γ * W) • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul,
      ← psiPhiPhi_eq_fderiv_basin hy hdy hf hT hf_per hf_pos_bd hstrict s₁ φ]
  have heq : (fun u ↦ bmdvoDistPhi B K D yMin yMax dyMax f (z u)) = fun u ↦
      -(⟪matMulVec Dᵀ (bmdvoErr1 yMin yMax f (z u)) +
          matMulVec Bᵀ (bmdvoErr2 yMin yMax dyMax f (z u)), gp' (statePhase (z u))⟫ +
        ⟪matMulVec Bᵀ (bmdvoErr1 yMin yMax f (z u)) +
          matMulVec Kᵀ (bmdvoErr2 yMin yMax dyMax f (z u)),
          bmdvoPsiPhi yMin yMax dyMax f (shapeFst (stateShape (z u))) (statePhase (z u))⟫) := by
    ext u; rw [bmdvoDistPhi_def, bmdvoPhaseFeedback_def]
  rw [heq]
  refine ((hw1_d.inner ℝ hgp'_d).add (hw2_d.inner ℝ hpsiPhi_d)).neg.congr_deriv ?_
  have hBBinv : B * B⁻¹ = 1 := mul_inv_eq_one_of_isDiag_basin hB hB_diag
  have hw1_simp :
      matMulVec Dᵀ (matMulVec (jS1Inv * diagVec dyMax) (vecTanh s₂ - vecTanh ψ) -
          (γ * W) • gp' φ) +
        matMulVec Bᵀ (-matMulVec B e₁ - matMulVec K e₂ -
          matMulVec (B⁻¹ * D * jS1Inv * diagVec dyMax) (vecTanh s₂ - vecTanh ψ) -
          (γ * W) • psiPhi) =
      -matMulVec B (matMulVec B e₁ + matMulVec K e₂) -
        (γ * W) • (matMulVec Dᵀ (gp' φ) + matMulVec Bᵀ psiPhi) := by
    rw [hD_diag.isSymm.eq, hB_diag.isSymm.eq]
    simp only [matMulVec_sub, matMulVec_add, matMulVec_smul, matMulVec_neg_basin,
      smul_add, ← matMulVec_mul, ← Matrix.mul_assoc, hBBinv, Matrix.one_mul]
    abel
  have hw2_simp :
      matMulVec Bᵀ (matMulVec (jS1Inv * diagVec dyMax) (vecTanh s₂ - vecTanh ψ) -
          (γ * W) • gp' φ) +
        matMulVec Kᵀ (-matMulVec B e₁ - matMulVec K e₂ -
          matMulVec (B⁻¹ * D * jS1Inv * diagVec dyMax) (vecTanh s₂ - vecTanh ψ) -
          (γ * W) • psiPhi) =
      -matMulVec K (matMulVec B e₁ + matMulVec K e₂) +
        matMulVec ((B - K * B⁻¹ * D) * jS1Inv * diagVec dyMax) (vecTanh s₂ - vecTanh ψ) -
        (γ * W) • (matMulVec Bᵀ (gp' φ) + matMulVec Kᵀ psiPhi) := by
    rw [hB_diag.isSymm.eq, hK_diag.isSymm.eq]
    simp only [Matrix.sub_mul, sub_matMulVec_basin, matMulVec_sub, matMulVec_add, matMulVec_smul,
      matMulVec_neg_basin, smul_add, ← matMulVec_mul, Matrix.mul_assoc]
    abel
  rw [hw1_simp, hw2_simp, bmdvoDistPhi_def, bmdvoDistPhiPhi_def, bmdvoDistPhiResidual_def]
  dsimp only [s₁, s₂, φ, e₁, e₂, ψ, jS1Inv, gp', gp'', psiPhi, psiPhiPhi, ds₁, G, d_s₁_psiPhi, W]
  simp only [inner_sub_left, inner_add_left, inner_neg_left, inner_smul_left, inner_add_right,
    inner_smul_right, starRingEnd_apply, star_trivial, add_smul, one_smul]
  ring

private lemma fderiv_bmdvoPsiPhi_periodic_basin {n : ℕ}
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hf_per : Function.Periodic f T)
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    (hf : ContDiff ℝ 3 f) (hT : 0 < T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    (s₁ : EuclideanSpace ℝ (Fin n)) :
    Function.Periodic (fun φ ↦ fderiv ℝ
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ bmdvoPsiPhi yMin yMax dyMax f p.1 p.2)
      (s₁, φ)) T := fun φ ↦ by
  let G : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ bmdvoPsiPhi yMin yMax dyMax f p.1 p.2
  let shift : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) × ℝ :=
    fun p ↦ (p.1, p.2 + T)
  have hG_diff : Differentiable ℝ G :=
    (contDiff_bmdvoPsiPhi hy hdy hf hT hf_per hf_pos_bd hstrict).differentiable one_ne_zero
  have hsh_eq : shift = fun p ↦ p + ((0 : EuclideanSpace ℝ (Fin n)), T) := by
    ext p <;> simp [shift]
  have hsh_fderiv : HasFDerivAt shift (ContinuousLinearMap.id ℝ _) (s₁, φ) := by
    rw [hsh_eq]
    exact (hasFDerivAt_id (s₁, φ)).add_const (0, T)
  have hcomp : HasFDerivAt (G ∘ shift)
      ((fderiv ℝ G (s₁, φ + T)).comp (ContinuousLinearMap.id ℝ _)) (s₁, φ) :=
    (hG_diff (s₁, φ + T)).hasFDerivAt.comp (s₁, φ) hsh_fderiv
  have hG_comp : G ∘ shift = G := by
    ext p i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
      (periodic_bmdvoPsiPhi_basin yMin yMax dyMax hf_per p.1 p.2)
  rw [hG_comp, ContinuousLinearMap.comp_id] at hcomp
  exact hcomp.fderiv.symm

private noncomputable def ds1Basin {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) q.1)
    (matMulVec (diagVec dyMax) (vecTanh q.2))

private noncomputable def fluxBasin {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    (f : ℝ → EuclideanSpace ℝ (Fin n))
    (q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  matMulVec ((B - K * B⁻¹ * D) * bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) q.1 * diagVec dyMax)
    (vecTanh q.2.1 - vecTanh (bmdvoPsi yMin yMax dyMax f q.1 q.2.2))

private lemma continuous_psiPhiPhi_basin {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      deriv (fun r ↦ bmdvoPsiPhi yMin yMax dyMax f p.1 r) p.2) := by
  let G : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ bmdvoPsiPhi yMin yMax dyMax f p.1 p.2
  have hG_cd : ContDiff ℝ 1 G := contDiff_bmdvoPsiPhi hy hdy hf hT hf_per hf_pos_bd hstrict
  have hG_fderiv_cont : Continuous (fderiv ℝ G) := (contDiff_one_iff_fderiv.mp hG_cd).2
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        deriv (fun r ↦ bmdvoPsiPhi yMin yMax dyMax f p.1 r) p.2) =
      fun p ↦ fderiv ℝ G p (0, 1) := by
    funext p
    exact psiPhiPhi_eq_fderiv_basin hy hdy hf hT hf_per hf_pos_bd hstrict p.1 p.2
  rw [heq]
  exact isBoundedBilinearMap_apply.continuous.comp (hG_fderiv_cont.prodMk continuous_const)

private lemma continuous_ds1_basin {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) :
    Continuous (ds1Basin yMin yMax dyMax) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  have heq : ds1Basin yMin yMax dyMax = fun q ↦ e fun i ↦
      (bmdvoDeltaY yMin yMax i * (1 - Real.tanh (q.1 i) ^ 2))⁻¹ *
        (dyMax i * Real.tanh (q.2 i)) := by
    funext q
    apply WithLp.ofLp_injective 2
    ext i
    simp only [ds1Basin, matMulVec_apply, bmdvoJacInvDiag_def, diagVec_def,
      Matrix.mulVec_diagonal, vecTanh_apply, e]
    rfl
  rw [heq]
  refine e.continuous.comp (continuous_pi fun i ↦ ?_)
  have h1 : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Real.tanh (q.1 i)) :=
    Real.continuous_tanh.comp ((coordCLM i).continuous.comp continuous_fst)
  have h2 : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Real.tanh (q.2 i)) :=
    Real.continuous_tanh.comp ((coordCLM i).continuous.comp continuous_snd)
  have hj := (continuous_const.mul (continuous_const.sub (h1.pow 2))).inv₀ fun _ ↦
    (mul_pos (bmdvoDeltaY_pos hy i) (one_sub_tanh_sq_pos_basin _)).ne'
  exact hj.mul (continuous_const.mul h2)

private lemma continuous_d_s1_psiPhi_basin {n : ℕ}
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      fderiv ℝ (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ bmdvoPsiPhi yMin yMax dyMax f p.1 p.2)
        (q.1, q.2.2) (ds1Basin yMin yMax dyMax (q.1, q.2.1), 0)) := by
  have hG_fderiv_cont : Continuous (fderiv ℝ
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ bmdvoPsiPhi yMin yMax dyMax f p.1 p.2)) :=
    (contDiff_one_iff_fderiv.mp
      (contDiff_bmdvoPsiPhi hy hdy hf hT hf_per hf_pos_bd hstrict)).2
  have hproj : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      (q.1, q.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hG_f := hG_fderiv_cont.comp hproj
  have hds₁_cont := continuous_ds1_basin (dyMax := dyMax) hy
  have hproj12 : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      (q.1, q.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hdir : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      (ds1Basin yMin yMax dyMax (q.1, q.2.1), (0 : ℝ))) :=
    (hds₁_cont.comp hproj12).prodMk continuous_const
  exact isBoundedBilinearMap_apply.continuous.comp (hG_f.prodMk hdir)

private lemma continuous_flux_basin {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i) :
    Continuous (fluxBasin B K D yMin yMax dyMax f) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  have hproj : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      (q.1, q.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hpsi0 : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      bmdvoPsi yMin yMax dyMax f p.1 p.2) :=
    (contDiff_bmdvoPsi hy hdy hf hT hf_per hf_pos_bd hstrict).continuous
  have hpsi_c := hpsi0.comp hproj
  have hs2_c : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      q.2.1) :=
    continuous_fst.comp continuous_snd
  have hdiff_c : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      matMulVec (diagVec dyMax)
        (vecTanh q.2.1 - vecTanh (bmdvoPsi yMin yMax dyMax f q.1 q.2.2))) :=
    (matMulVecCLM (diagVec dyMax)).continuous.comp
      ((lipschitzWith_vecTanh.continuous.comp hs2_c).sub
        (lipschitzWith_vecTanh.continuous.comp hpsi_c))
  have hj_c : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) q.1)
        (matMulVec (diagVec dyMax)
          (vecTanh q.2.1 - vecTanh (bmdvoPsi yMin yMax dyMax f q.1 q.2.2)))) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
          matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) q.1)
            (matMulVec (diagVec dyMax)
              (vecTanh q.2.1 - vecTanh (bmdvoPsi yMin yMax dyMax f q.1 q.2.2)))) =
        fun q ↦ e fun i ↦
          (bmdvoDeltaY yMin yMax i * (1 - Real.tanh (q.1 i) ^ 2))⁻¹ *
            (matMulVec (diagVec dyMax)
              (vecTanh q.2.1 - vecTanh (bmdvoPsi yMin yMax dyMax f q.1 q.2.2))) i := by
      funext q
      apply WithLp.ofLp_injective 2
      ext i
      simp only [matMulVec_apply, bmdvoJacInvDiag_def, diagVec_def, Matrix.mulVec_diagonal, e]
      rfl
    rw [heq]
    refine e.continuous.comp (continuous_pi fun i ↦ ?_)
    have h1 : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
        Real.tanh (q.1 i)) :=
      Real.continuous_tanh.comp ((coordCLM i).continuous.comp continuous_fst)
    have hj := (continuous_const.mul (continuous_const.sub (h1.pow 2))).inv₀ fun _ ↦
      (mul_pos (bmdvoDeltaY_pos hy i) (one_sub_tanh_sq_pos_basin _)).ne'
    exact hj.mul ((coordCLM i).continuous.comp hdiff_c)
  have heq2 : fluxBasin B K D yMin yMax dyMax f = fun q ↦ matMulVec (B - K * B⁻¹ * D)
      (matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) q.1)
        (matMulVec (diagVec dyMax)
          (vecTanh q.2.1 - vecTanh (bmdvoPsi yMin yMax dyMax f q.1 q.2.2)))) := by
    funext q; simp only [fluxBasin, matMulVec_mul]
  rw [heq2]
  exact (matMulVecCLM (B - K * B⁻¹ * D)).continuous.comp hj_c

private lemma quad_target_pos_basin {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (hP : (bmdvoBlockP B K D).PosDef)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    (hreg : ∀ φ : ℝ, deriv f φ ≠ 0 ∨ deriv (deriv f) φ ≠ 0) (φ : ℝ) :
    0 < ⟪mkShape (matMulVec
        (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f φ))
        (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f φ))))
        (bmdvoPsiPhi yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f φ) φ),
      matMulVec (bmdvoBlockP B K D)
        (mkShape (matMulVec
          (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f φ))
          (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f φ))))
          (bmdvoPsiPhi yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f φ) φ))⟫ := by
  obtain ⟨hfQ, _⟩ := psiDefinable_strict hy hdy hf hT hf_per hf_pos_bd hstrict
  let gp' : EuclideanSpace ℝ (Fin n) :=
    matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f φ))
      (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f φ)))
  let psiPhi : EuclideanSpace ℝ (Fin n) :=
    bmdvoPsiPhi yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f φ) φ
  refine inner_matMulVec_pos hP ?_
  intro hzero
  have hgp'0 : gp' = 0 := by
    have h : shapeFst (mkShape gp' psiPhi) = shapeFst 0 := congrArg shapeFst hzero
    rwa [shapeFst_mkShape, ← shapeFstCLM_apply, map_zero] at h
  have hpsi0 : psiPhi = 0 := by
    have h : shapeSnd (mkShape gp' psiPhi) = shapeSnd 0 := congrArg shapeSnd hzero
    rwa [shapeSnd_mkShape, ← shapeSndCLM_apply, map_zero] at h
  rcases hreg φ with hdf_ne | hd2f_ne
  · have hex : ∃ i : Fin n, deriv f φ i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hdf_ne (by ext i; exact hall i)
    obtain ⟨i, hi⟩ := hex
    have hcoord : gp' i = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hgp'0
    have hgp_ne : (bmdvoDeltaY yMin yMax i *
        (1 - Real.tanh (bmdvoDesiredPos yMin yMax f φ i) ^ 2))⁻¹ ≠ 0 :=
      (inv_pos.mpr (mul_pos (bmdvoDeltaY_pos hy i) (one_sub_tanh_sq_pos_basin _))).ne'
    have hgv_tanh : Real.tanh (bmdvoDesiredVel dyMax f φ i) = deriv f φ i / dyMax i :=
      tanh_bmdvoDesiredVel hdy hfQ φ i
    dsimp [gp'] at hcoord
    simp only [matMulVec_apply, bmdvoJacInvDiag_def, diagVec_def, Matrix.mulVec_diagonal,
      vecTanh_apply, hgv_tanh] at hcoord
    rcases mul_eq_zero.mp hcoord with hbad | hprod
    · exact hgp_ne hbad
    · rw [mul_div_cancel₀ _ (hdy i).ne'] at hprod
      exact hi hprod
  · have hex : ∃ i : Fin n, deriv (deriv f) φ i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hd2f_ne (by ext i; exact hall i)
    obtain ⟨i, hi⟩ := hex
    have hgv0 : bmdvoDesiredVel dyMax f φ = 0 := by
      ext j
      have hcoord : gp' j = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hgp'0
      have hgp_ne : (bmdvoDeltaY yMin yMax j *
          (1 - Real.tanh (bmdvoDesiredPos yMin yMax f φ j) ^ 2))⁻¹ ≠ 0 :=
        (inv_pos.mpr (mul_pos (bmdvoDeltaY_pos hy j) (one_sub_tanh_sq_pos_basin _))).ne'
      have hgv_tanh : Real.tanh (bmdvoDesiredVel dyMax f φ j) = deriv f φ j / dyMax j :=
        tanh_bmdvoDesiredVel hdy hfQ φ j
      dsimp [gp'] at hcoord
      simp only [matMulVec_apply, bmdvoJacInvDiag_def, diagVec_def, Matrix.mulVec_diagonal,
        vecTanh_apply, hgv_tanh] at hcoord
      rcases mul_eq_zero.mp hcoord with hbad | hprod
      · exact absurd hbad hgp_ne
      · rw [mul_div_cancel₀ _ (hdy j).ne'] at hprod
        simp [bmdvoDesiredVel_apply, hprod]
    have hpsiT0 : bmdvoPsiT yMin yMax dyMax f
        (bmdvoDesiredPos yMin yMax f φ) (bmdvoDesiredVel dyMax f φ) φ = 0 := by
      ext j
      simp [bmdvoPsiT_apply, hgv0]
    have hsum := bmdvoPsiPhi_add_bmdvoPsiT_on_target hy hdy hf hT hf_per hf_pos_bd hstrict φ
    have hga0 : bmdvoGa dyMax f φ = 0 := by
      dsimp [psiPhi] at hpsi0
      rw [hpsi0, hpsiT0, zero_add] at hsum
      exact hsum.symm
    have hga_i : bmdvoGa dyMax f φ i = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hga0
    rw [bmdvoGa_apply] at hga_i
    have hj_ne : (dyMax i * (1 - Real.tanh (bmdvoDesiredVel dyMax f φ i) ^ 2))⁻¹ ≠ 0 :=
      (inv_pos.mpr (mul_pos (hdy i) (one_sub_tanh_sq_pos_basin _))).ne'
    rcases mul_eq_zero.mp hga_i with hbad | hd2_0
    · exact hj_ne hbad
    · exact hi hd2_0

private noncomputable def gpSecondDerivBasin {n : ℕ}
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n)) (f : ℝ → EuclideanSpace ℝ (Fin n))
    (φ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  deriv (fun r ↦
    matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f r))
      (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f r)))) φ

private lemma bmdvoDistPhiResidual_bound_basin {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n)) (f : ℝ → EuclideanSpace ℝ (Fin n))
    {R_err Mgp' Mgp'' M_psiPhi' M_psiPhiPhi' M_ds₁' M_flux' : ℝ}
    (hR_nn : 0 ≤ R_err) (hMf_nn : 0 ≤ M_flux')
    (z : EuclideanSpace ℝ (Fin (2 * n + 1)))
    (he1_R : ‖bmdvoErr1 yMin yMax f z‖ ≤ R_err)
    (he2_R : ‖bmdvoErr2 yMin yMax dyMax f z‖ ≤ R_err)
    (hgp'_bd : ‖matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax)
        (bmdvoDesiredPos yMin yMax f (statePhase z)))
      (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f (statePhase z))))‖ ≤ Mgp')
    (hgp''_bd : ‖gpSecondDerivBasin yMin yMax dyMax f (statePhase z)‖ ≤ Mgp'')
    (hpsiPhi_bd : ‖bmdvoPsiPhi yMin yMax dyMax f (shapeFst (stateShape z)) (statePhase z)‖ ≤
      M_psiPhi')
    (hpsiPhiPhi_bd : ‖deriv (fun r ↦
      bmdvoPsiPhi yMin yMax dyMax f (shapeFst (stateShape z)) r) (statePhase z)‖ ≤ M_psiPhiPhi')
    (hds1_bd : ‖fderiv ℝ
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ bmdvoPsiPhi yMin yMax dyMax f p.1 p.2)
        (shapeFst (stateShape z), statePhase z)
        (ds1Basin yMin yMax dyMax (shapeFst (stateShape z), shapeSnd (stateShape z)), 0)‖ ≤
      M_ds₁')
    (hflux_bd : ‖fluxBasin B K D yMin yMax dyMax f
      (shapeFst (stateShape z), shapeSnd (stateShape z), statePhase z)‖ ≤ M_flux') :
    |bmdvoDistPhiResidual B K D yMin yMax dyMax f z| ≤
      (‖matMulVecCLM B‖ * (‖matMulVecCLM B‖ + ‖matMulVecCLM K‖) * R_err * Mgp') +
      ((‖matMulVecCLM K‖ * (‖matMulVecCLM B‖ + ‖matMulVecCLM K‖) * R_err + M_flux') *
        M_psiPhi') +
      ((‖matMulVecCLM Dᵀ‖ + ‖matMulVecCLM Bᵀ‖) * R_err * Mgp'') +
      ((‖matMulVecCLM Bᵀ‖ + ‖matMulVecCLM Kᵀ‖) * R_err * (M_psiPhiPhi' + M_ds₁')) := by
  let s₁ := shapeFst (stateShape z)
  let s₂ := shapeSnd (stateShape z)
  let φ := statePhase z
  let e₁ := bmdvoErr1 yMin yMax f z
  let e₂ := bmdvoErr2 yMin yMax dyMax f z
  let gp' := matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f φ))
    (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f φ)))
  let gp'' := gpSecondDerivBasin yMin yMax dyMax f φ
  let psiPhi := bmdvoPsiPhi yMin yMax dyMax f s₁ φ
  let psiPhiPhi := deriv (fun r ↦ bmdvoPsiPhi yMin yMax dyMax f s₁ r) φ
  let d_s₁_psiPhi := fderiv ℝ
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ bmdvoPsiPhi yMin yMax dyMax f p.1 p.2)
    (s₁, φ) (ds1Basin yMin yMax dyMax (s₁, s₂), 0)
  let t1 := ⟪matMulVec Dᵀ e₁ + matMulVec Bᵀ e₂, gp''⟫
  let t2 := ⟪matMulVec Bᵀ e₁ + matMulVec Kᵀ e₂, psiPhiPhi + d_s₁_psiPhi⟫
  let t3 := ⟪matMulVec B (matMulVec B e₁ + matMulVec K e₂), gp'⟫
  let t4 := ⟪matMulVec K (matMulVec B e₁ + matMulVec K e₂) -
    fluxBasin B K D yMin yMax dyMax f (s₁, s₂, φ), psiPhi⟫
  have hBe_sum : ‖matMulVec B e₁ + matMulVec K e₂‖ ≤
      (‖matMulVecCLM B‖ + ‖matMulVecCLM K‖) * R_err := by
    calc ‖matMulVec B e₁ + matMulVec K e₂‖
        ≤ ‖matMulVec B e₁‖ + ‖matMulVec K e₂‖ := norm_add_le _ _
      _ ≤ ‖matMulVecCLM B‖ * R_err + ‖matMulVecCLM K‖ * R_err :=
          add_le_add
            ((norm_matMulVec_le_basin B e₁).trans (mul_le_mul_of_nonneg_left he1_R (norm_nonneg _)))
            ((norm_matMulVec_le_basin K e₂).trans (mul_le_mul_of_nonneg_left he2_R (norm_nonneg _)))
      _ = (‖matMulVecCLM B‖ + ‖matMulVecCLM K‖) * R_err := by ring
  have hBe_nn : 0 ≤ (‖matMulVecCLM B‖ + ‖matMulVecCLM K‖) * R_err :=
    mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hR_nn
  have h1 : |t3| ≤
      ‖matMulVecCLM B‖ * (‖matMulVecCLM B‖ + ‖matMulVecCLM K‖) * R_err * Mgp' := by
    dsimp [t3]
    have hB_norm : ‖matMulVec B (matMulVec B e₁ + matMulVec K e₂)‖ ≤
        ‖matMulVecCLM B‖ * ((‖matMulVecCLM B‖ + ‖matMulVecCLM K‖) * R_err) :=
      (norm_matMulVec_le_basin B _).trans (mul_le_mul_of_nonneg_left hBe_sum (norm_nonneg _))
    calc |⟪matMulVec B (matMulVec B e₁ + matMulVec K e₂), gp'⟫|
        ≤ ‖matMulVec B (matMulVec B e₁ + matMulVec K e₂)‖ * ‖gp'‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖matMulVecCLM B‖ * ((‖matMulVecCLM B‖ + ‖matMulVecCLM K‖) * R_err)) * Mgp' :=
          mul_le_mul hB_norm hgp'_bd (norm_nonneg _) (mul_nonneg (norm_nonneg _) hBe_nn)
      _ = ‖matMulVecCLM B‖ * (‖matMulVecCLM B‖ + ‖matMulVecCLM K‖) * R_err * Mgp' := by ring
  have h2 : |t4| ≤
      (‖matMulVecCLM K‖ * (‖matMulVecCLM B‖ + ‖matMulVecCLM K‖) * R_err + M_flux') *
        M_psiPhi' := by
    dsimp [t4]
    have hK_norm : ‖matMulVec K (matMulVec B e₁ + matMulVec K e₂) -
          fluxBasin B K D yMin yMax dyMax f (s₁, s₂, φ)‖ ≤
        ‖matMulVecCLM K‖ * ((‖matMulVecCLM B‖ + ‖matMulVecCLM K‖) * R_err) + M_flux' :=
      (norm_sub_le _ _).trans (add_le_add
        ((norm_matMulVec_le_basin K _).trans (mul_le_mul_of_nonneg_left hBe_sum (norm_nonneg _)))
        hflux_bd)
    have hK_nn :
        0 ≤ ‖matMulVecCLM K‖ * ((‖matMulVecCLM B‖ + ‖matMulVecCLM K‖) * R_err) + M_flux' :=
      add_nonneg (mul_nonneg (norm_nonneg _) hBe_nn) hMf_nn
    calc |⟪matMulVec K (matMulVec B e₁ + matMulVec K e₂) -
          fluxBasin B K D yMin yMax dyMax f (s₁, s₂, φ), psiPhi⟫|
        ≤ ‖matMulVec K (matMulVec B e₁ + matMulVec K e₂) -
            fluxBasin B K D yMin yMax dyMax f (s₁, s₂, φ)‖ * ‖psiPhi‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (‖matMulVecCLM K‖ * ((‖matMulVecCLM B‖ + ‖matMulVecCLM K‖) * R_err) + M_flux') *
            M_psiPhi' :=
          mul_le_mul hK_norm hpsiPhi_bd (norm_nonneg _) hK_nn
      _ = (‖matMulVecCLM K‖ * (‖matMulVecCLM B‖ + ‖matMulVecCLM K‖) * R_err + M_flux') *
            M_psiPhi' := by ring
  have h3 : |t1| ≤ (‖matMulVecCLM Dᵀ‖ + ‖matMulVecCLM Bᵀ‖) * R_err * Mgp'' := by
    dsimp [t1]
    have hDB : ‖matMulVec Dᵀ e₁ + matMulVec Bᵀ e₂‖ ≤
        (‖matMulVecCLM Dᵀ‖ + ‖matMulVecCLM Bᵀ‖) * R_err := by
      calc ‖matMulVec Dᵀ e₁ + matMulVec Bᵀ e₂‖
          ≤ ‖matMulVec Dᵀ e₁‖ + ‖matMulVec Bᵀ e₂‖ := norm_add_le _ _
        _ ≤ ‖matMulVecCLM Dᵀ‖ * R_err + ‖matMulVecCLM Bᵀ‖ * R_err :=
            add_le_add
              ((norm_matMulVec_le_basin Dᵀ e₁).trans
                (mul_le_mul_of_nonneg_left he1_R (norm_nonneg _)))
              ((norm_matMulVec_le_basin Bᵀ e₂).trans
                (mul_le_mul_of_nonneg_left he2_R (norm_nonneg _)))
        _ = (‖matMulVecCLM Dᵀ‖ + ‖matMulVecCLM Bᵀ‖) * R_err := by ring
    have hDB_nn : 0 ≤ (‖matMulVecCLM Dᵀ‖ + ‖matMulVecCLM Bᵀ‖) * R_err :=
      mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hR_nn
    calc |⟪matMulVec Dᵀ e₁ + matMulVec Bᵀ e₂, gp''⟫|
        ≤ ‖matMulVec Dᵀ e₁ + matMulVec Bᵀ e₂‖ * ‖gp''‖ := abs_real_inner_le_norm _ _
      _ ≤ ((‖matMulVecCLM Dᵀ‖ + ‖matMulVecCLM Bᵀ‖) * R_err) * Mgp'' :=
          mul_le_mul hDB hgp''_bd (norm_nonneg _) hDB_nn
      _ = (‖matMulVecCLM Dᵀ‖ + ‖matMulVecCLM Bᵀ‖) * R_err * Mgp'' := by ring
  have h4 : |t2| ≤ (‖matMulVecCLM Bᵀ‖ + ‖matMulVecCLM Kᵀ‖) * R_err * (M_psiPhiPhi' + M_ds₁') := by
    dsimp [t2]
    have hBK : ‖matMulVec Bᵀ e₁ + matMulVec Kᵀ e₂‖ ≤
        (‖matMulVecCLM Bᵀ‖ + ‖matMulVecCLM Kᵀ‖) * R_err := by
      calc ‖matMulVec Bᵀ e₁ + matMulVec Kᵀ e₂‖
          ≤ ‖matMulVec Bᵀ e₁‖ + ‖matMulVec Kᵀ e₂‖ := norm_add_le _ _
        _ ≤ ‖matMulVecCLM Bᵀ‖ * R_err + ‖matMulVecCLM Kᵀ‖ * R_err :=
            add_le_add
              ((norm_matMulVec_le_basin Bᵀ e₁).trans
                (mul_le_mul_of_nonneg_left he1_R (norm_nonneg _)))
              ((norm_matMulVec_le_basin Kᵀ e₂).trans
                (mul_le_mul_of_nonneg_left he2_R (norm_nonneg _)))
        _ = (‖matMulVecCLM Bᵀ‖ + ‖matMulVecCLM Kᵀ‖) * R_err := by ring
    have hBK_nn : 0 ≤ (‖matMulVecCLM Bᵀ‖ + ‖matMulVecCLM Kᵀ‖) * R_err :=
      mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hR_nn
    have hderiv_sum : ‖psiPhiPhi + d_s₁_psiPhi‖ ≤ M_psiPhiPhi' + M_ds₁' :=
      (norm_add_le _ _).trans (add_le_add hpsiPhiPhi_bd hds1_bd)
    calc |⟪matMulVec Bᵀ e₁ + matMulVec Kᵀ e₂, psiPhiPhi + d_s₁_psiPhi⟫|
        ≤ ‖matMulVec Bᵀ e₁ + matMulVec Kᵀ e₂‖ * ‖psiPhiPhi + d_s₁_psiPhi‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ((‖matMulVecCLM Bᵀ‖ + ‖matMulVecCLM Kᵀ‖) * R_err) * (M_psiPhiPhi' + M_ds₁') :=
          mul_le_mul hBK hderiv_sum (norm_nonneg _) hBK_nn
      _ = (‖matMulVecCLM Bᵀ‖ + ‖matMulVecCLM Kᵀ‖) * R_err * (M_psiPhiPhi' + M_ds₁') := by ring
  have htri : |t1 + t2 - t3 - t4| ≤ |t1| + |t2| + |t3| + |t4| := by
    have ha := abs_sub (t1 + t2 - t3) t4
    have hb := abs_sub (t1 + t2) t3
    have hc := abs_add_le t1 t2
    linarith
  rw [bmdvoDistPhiResidual_def]
  change |t1 + t2 - t3 - t4| ≤ _
  linarith

/-- Uniform strong phase-convexity and residual bounds on a Lyapunov sublevel neighborhood of a
regular curve (`deriv f φ ≠ 0 ∨ deriv (deriv f) φ ≠ 0`) for the bounded output oscillator. -/
theorem bmdvo_exists_regular_basin_constants {n : ℕ}
    (B K D : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.PosDef) (hK : K.PosDef) (hD : D.PosDef)
    (hB_diag : B.IsDiag) (hK_diag : K.IsDiag) (hD_diag : D.IsDiag)
    (hSchur : (K * B⁻¹ * D - B).PosDef)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    (hreg : ∀ φ : ℝ, deriv f φ ≠ 0 ∨ deriv (deriv f) φ ≠ 0) :
    ∃ (d₀ μ C_err : ℝ), 0 < d₀ ∧ 0 < μ ∧ 0 ≤ C_err ∧
      ∀ z : EuclideanSpace ℝ (Fin (2 * n + 1)), lyapunovV3 B K D yMin yMax dyMax f z ≤ d₀ →
        μ ≤ bmdvoDistPhiPhi B K D yMin yMax dyMax f z ∧
          |bmdvoDistPhiResidual B K D yMin yMax dyMax f z| ≤ C_err := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  obtain ⟨hfQ, _⟩ := psiDefinable_strict hy hdy hf2 hT hf_per hf_pos_bd hstrict
  have hP := bmdvoBlockP_posDef hB hK hD hB_diag hK_diag hD_diag hSchur
  have hP_symm : (bmdvoBlockP B K D).IsSymm := bmdvoBlockP_isSymm hD_diag.isSymm hK_diag.isSymm
  have hd1_per := periodic_deriv_of_periodic hf_per
  have hd2_per := periodic_deriv_of_periodic hd1_per
  have hgp_per : Function.Periodic (bmdvoDesiredPos yMin yMax f) T := fun φ ↦ by
    ext i; simp [bmdvoDesiredPos_apply, hf_per φ]
  have hgv_per : Function.Periodic (bmdvoDesiredVel dyMax f) T := fun φ ↦ by
    ext i; simp [bmdvoDesiredVel_apply, hd1_per φ]
  let gp' : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦
    matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f r))
      (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f r)))
  have hgp'_cd : ContDiff ℝ 1 gp' :=
    contDiff_gpDeriv_basin hy hdy hf hT hf_per hf_pos_bd hstrict
  have hgp'_per : Function.Periodic gp' T := fun r ↦ by
    dsimp [gp']; rw [hgp_per r, hgv_per r]
  have hgp''_cont : Continuous (deriv gp') := (contDiff_one_iff_deriv.mp hgp'_cd).2
  have hgp''_per : Function.Periodic (deriv gp') T := periodic_deriv_of_periodic hgp'_per
  have hgp_cont := (contDiff_bmdvoDesiredPos hy (hf.of_le (by decide)) hfQ).continuous
  have hgv_cont := (contDiff_bmdvoDesiredVel hdy hf2 hfQ).continuous
  obtain ⟨Mgp, _, hMgp⟩ := periodic_bounded_norm hgp_cont hT hgp_per
  obtain ⟨Mgv, _, hMgv⟩ := periodic_bounded_norm hgv_cont hT hgv_per
  obtain ⟨Mgp', _, hMgp'⟩ := periodic_bounded_norm hgp'_cd.continuous hT hgp'_per
  obtain ⟨Mgp'', _, hMgp''⟩ := periodic_bounded_norm hgp''_cont hT hgp''_per
  let G : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ bmdvoPsiPhi yMin yMax dyMax f p.1 p.2
  have hG_cd : ContDiff ℝ 1 G := contDiff_bmdvoPsiPhi hy hdy hf hT hf_per hf_pos_bd hstrict
  let α : ℝ → ℝ := fun φ ↦
    ⟪mkShape (gp' φ) (G (bmdvoDesiredPos yMin yMax f φ, φ)),
      matMulVec (bmdvoBlockP B K D) (mkShape (gp' φ) (G (bmdvoDesiredPos yMin yMax f φ, φ)))⟫
  have hα_cont : Continuous α := by
    have hu0 : Continuous (fun φ ↦
        mkShape (gp' φ) (G (bmdvoDesiredPos yMin yMax f φ, φ))) :=
      mkShapeCLM.continuous.comp (hgp'_cd.continuous.prodMk
        (hG_cd.continuous.comp (hgp_cont.prodMk continuous_id)))
    exact hu0.inner ((matMulVecCLM (bmdvoBlockP B K D)).continuous.comp hu0)
  have hα_pos : ∀ φ : ℝ, 0 < α φ := fun φ ↦
    quad_target_pos_basin B K D hP hy hdy hf2 hT hf_per hf_pos_bd hstrict hreg φ
  have hα_per : Function.Periodic α T := fun φ ↦ by
    dsimp [α, G]
    rw [hgp'_per φ, hgp_per φ, periodic_bmdvoPsiPhi_basin yMin yMax dyMax hf_per _ φ]
  obtain ⟨α_min, hα_min_pos, hα_all⟩ : ∃ α_min : ℝ, 0 < α_min ∧ ∀ φ : ℝ, α_min ≤ α φ := by
    obtain ⟨φ_min, _, hφ_min⟩ := (isCompact_Icc.exists_isMinOn
      ⟨0, left_mem_Icc.mpr hT.le⟩ hα_cont.continuousOn :
      ∃ x ∈ Icc (0 : ℝ) T, IsMinOn α (Icc (0 : ℝ) T) x)
    refine ⟨α φ_min, hα_pos φ_min, fun φ ↦ ?_⟩
    obtain ⟨τ, hτ, k, hk_eq⟩ := exists_shift_mem_Ico hT φ
    rw [← periodic_add_int_mul hα_per φ k, hk_eq]
    exact hφ_min (Ico_subset_Icc_self hτ)
  obtain ⟨m₁, _, hm₁, _, hbdV⟩ := lyapunovV3_quadratic_bounds hB hK hD hB_diag hK_diag hD_diag
    hSchur hy hdy hf2 hT hf_per hf_pos_bd hstrict
  obtain ⟨c₁, _, hc₁, _, hbdErr⟩ :=
    lyapunovV3_err_quadratic_bounds hB hK hD hB_diag hK_diag hD_diag hSchur yMin yMax dyMax f
  let R₁ : ℝ := Real.sqrt (1 / m₁) + Mgp
  let R₂ : ℝ := Real.sqrt (1 / m₁) + Mgv
  let K₁ : Set (EuclideanSpace ℝ (Fin n) × ℝ) := Metric.closedBall 0 R₁ ×ˢ Icc 0 T
  let K₂ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) :=
    Metric.closedBall 0 R₁ ×ˢ Metric.closedBall 0 R₂ ×ˢ Icc 0 T
  have hK₁_compact : IsCompact K₁ := (isCompact_closedBall 0 R₁).prod isCompact_Icc
  have hK₂_compact : IsCompact K₂ :=
    (isCompact_closedBall 0 R₁).prod ((isCompact_closedBall 0 R₂).prod isCompact_Icc)
  obtain ⟨M_psiPhi', hM_psiPhi'_nn, hM_psiPhi⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K₁, ‖G p‖ ≤ M := by
    obtain ⟨M, hM⟩ := (hK₁_compact.image_of_continuousOn
      hG_cd.continuous.continuousOn).exists_bound_of_continuousOn continuousOn_id
    exact ⟨max M 0, le_max_right _ _,
      fun p hp ↦ (le_trans (by simpa using hM (G p) ⟨p, hp, rfl⟩) (le_max_left _ _))⟩
  obtain ⟨M_psiPhiPhi', hM_psiPhiPhi'_nn, hM_psiPhiPhi⟩ :
      ∃ M : ℝ, 0 ≤ M ∧
        ∀ p ∈ K₁, ‖deriv (fun r ↦ bmdvoPsiPhi yMin yMax dyMax f p.1 r) p.2‖ ≤ M := by
    have hcont := continuous_psiPhiPhi_basin hy hdy hf hT hf_per hf_pos_bd hstrict
    obtain ⟨M, hM⟩ :=
      (hK₁_compact.image_of_continuousOn hcont.continuousOn).exists_bound_of_continuousOn
        continuousOn_id
    exact ⟨max M 0, le_max_right _ _,
      fun p hp ↦ le_trans (by simpa using hM _ ⟨p, hp, rfl⟩) (le_max_left _ _)⟩
  obtain ⟨M_ds₁', hM_ds₁'_nn, hM_ds₁⟩ :
      ∃ M : ℝ, 0 ≤ M ∧
        ∀ q ∈ K₂, ‖fderiv ℝ G (q.1, q.2.2) (ds1Basin yMin yMax dyMax (q.1, q.2.1), 0)‖ ≤ M := by
    have hcont := continuous_d_s1_psiPhi_basin hy hdy hf hT hf_per hf_pos_bd hstrict
    obtain ⟨M, hM⟩ :=
      (hK₂_compact.image_of_continuousOn hcont.continuousOn).exists_bound_of_continuousOn
        continuousOn_id
    exact ⟨max M 0, le_max_right _ _,
      fun q hq ↦ le_trans (by simpa using hM _ ⟨q, hq, rfl⟩) (le_max_left _ _)⟩
  obtain ⟨M_flux', hM_flux'_nn, hM_flux⟩ :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ K₂, ‖fluxBasin B K D yMin yMax dyMax f q‖ ≤ M := by
    have hcont := continuous_flux_basin B K D hy hdy hf2 hT hf_per hf_pos_bd hstrict
    obtain ⟨M, hM⟩ :=
      (hK₂_compact.image_of_continuousOn hcont.continuousOn).exists_bound_of_continuousOn
        continuousOn_id
    exact ⟨max M 0, le_max_right _ _,
      fun q hq ↦ le_trans (by simpa using hM _ ⟨q, hq, rfl⟩) (le_max_left _ _)⟩
  let η : ℝ := α_min / (4 * (‖matMulVecCLM (bmdvoBlockP B K D)‖ * (2 * (Mgp' + M_psiPhi')) + 1))
  have hη_pos : 0 < η := by positivity
  have hG_uc := hK₁_compact.uniformContinuousOn_of_continuous hG_cd.continuous.continuousOn
  obtain ⟨δ_uc, hδ_uc_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp hG_uc η hη_pos
  let K_err : ℝ :=
    ((‖matMulVecCLM Dᵀ‖ + ‖matMulVecCLM Bᵀ‖) * Mgp'' +
      (‖matMulVecCLM Bᵀ‖ + ‖matMulVecCLM Kᵀ‖) * M_psiPhiPhi') * Real.sqrt (1 / c₁)
  let d₀ : ℝ := min 1 (min ((δ_uc ^ 2 * c₁) / 2) ((α_min / (4 * (K_err + 1))) ^ 2))
  have hd₀_pos : 0 < d₀ := by positivity
  have hd₀_le1 : d₀ ≤ 1 := min_le_left _ _
  let μ : ℝ := α_min / 2
  have hμ_pos : 0 < μ := by positivity
  let R_err : ℝ := Real.sqrt (1 / c₁)
  let C_err : ℝ :=
    (‖matMulVecCLM B‖ * (‖matMulVecCLM B‖ + ‖matMulVecCLM K‖) * R_err * Mgp') +
    ((‖matMulVecCLM K‖ * (‖matMulVecCLM B‖ + ‖matMulVecCLM K‖) * R_err + M_flux') * M_psiPhi') +
    ((‖matMulVecCLM Dᵀ‖ + ‖matMulVecCLM Bᵀ‖) * R_err * Mgp'') +
    ((‖matMulVecCLM Bᵀ‖ + ‖matMulVecCLM Kᵀ‖) * R_err * (M_psiPhiPhi' + M_ds₁'))
  refine ⟨d₀, μ, C_err, hd₀_pos, hμ_pos, by positivity, fun z hz ↦ ?_⟩
  let s₁ := shapeFst (stateShape z)
  let s₂ := shapeSnd (stateShape z)
  let φ := statePhase z
  let e₁ := bmdvoErr1 yMin yMax f z
  let e₂ := bmdvoErr2 yMin yMax dyMax f z
  have he1_bd : ‖e₁‖ ≤ Real.sqrt (d₀ / c₁) := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (div_pos hd₀_pos hc₁).le]
    have h1 : c₁ * (‖e₁‖ ^ 2 + ‖e₂‖ ^ 2) ≤ lyapunovV3 B K D yMin yMax dyMax f z := (hbdErr z).1
    rw [le_div_iff₀ hc₁]
    calc ‖e₁‖ ^ 2 * c₁ = c₁ * ‖e₁‖ ^ 2 := mul_comm _ _
      _ ≤ c₁ * (‖e₁‖ ^ 2 + ‖e₂‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hc₁.le
      _ ≤ d₀ := h1.trans hz
  have he2_bd : ‖e₂‖ ≤ Real.sqrt (d₀ / c₁) := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (div_pos hd₀_pos hc₁).le]
    have h1 : c₁ * (‖e₁‖ ^ 2 + ‖e₂‖ ^ 2) ≤ lyapunovV3 B K D yMin yMax dyMax f z := (hbdErr z).1
    rw [le_div_iff₀ hc₁]
    calc ‖e₂‖ ^ 2 * c₁ = c₁ * ‖e₂‖ ^ 2 := mul_comm _ _
      _ ≤ c₁ * (‖e₁‖ ^ 2 + ‖e₂‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hc₁.le
      _ ≤ d₀ := h1.trans hz
  have he1_R : ‖e₁‖ ≤ R_err :=
    he1_bd.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hd₀_le1 hc₁.le))
  have he2_R : ‖e₂‖ ≤ R_err :=
    he2_bd.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hd₀_le1 hc₁.le))
  have hdiff_bd : ‖stateShape z - bmdvoTarget yMin yMax dyMax f φ‖ ≤ Real.sqrt (1 / m₁) := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (div_pos zero_lt_one hm₁).le]
    have h1 : m₁ * ‖stateShape z - bmdvoTarget yMin yMax dyMax f φ‖ ^ 2 ≤
        lyapunovV3 B K D yMin yMax dyMax f z := (hbdV z).1
    rw [le_div_iff₀ hm₁]
    linarith [hz.trans hd₀_le1]
  have hs1_norm : ‖s₁‖ ≤ R₁ := by
    have hsub : ‖s₁ - bmdvoDesiredPos yMin yMax f φ‖ ≤ Real.sqrt (1 / m₁) := by
      have heq : s₁ - bmdvoDesiredPos yMin yMax f φ =
          shapeFst (stateShape z - bmdvoTarget yMin yMax dyMax f φ) := by
        rw [shapeFst_sub_basin, shapeFst_bmdvoTarget]
      rw [heq]
      exact (norm_shapeFst_le_basin _).trans hdiff_bd
    have htri := norm_add_le (s₁ - bmdvoDesiredPos yMin yMax f φ) (bmdvoDesiredPos yMin yMax f φ)
    rw [sub_add_cancel] at htri
    exact htri.trans (add_le_add hsub (hMgp φ))
  have hs2_norm : ‖s₂‖ ≤ R₂ := by
    have hsub : ‖s₂ - bmdvoDesiredVel dyMax f φ‖ ≤ Real.sqrt (1 / m₁) := by
      have heq : s₂ - bmdvoDesiredVel dyMax f φ =
          shapeSnd (stateShape z - bmdvoTarget yMin yMax dyMax f φ) := by
        rw [shapeSnd_sub_basin, shapeSnd_bmdvoTarget]
      rw [heq]
      exact (norm_shapeSnd_le_basin _).trans hdiff_bd
    have htri := norm_add_le (s₂ - bmdvoDesiredVel dyMax f φ) (bmdvoDesiredVel dyMax f φ)
    rw [sub_add_cancel] at htri
    exact htri.trans (add_le_add hsub (hMgv φ))
  obtain ⟨τ, hτ, k, hk_eq⟩ := exists_shift_mem_Ico hT φ
  have hp_mem : (s₁, τ) ∈ K₁ :=
    ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hs1_norm), Ico_subset_Icc_self hτ⟩
  have hgp_mem : (bmdvoDesiredPos yMin yMax f τ, τ) ∈ K₁ :=
    ⟨Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact (hMgp τ).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))),
      Ico_subset_Icc_self hτ⟩
  have hq_mem : (s₁, s₂, τ) ∈ K₂ :=
    ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hs1_norm),
      Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hs2_norm),
      Ico_subset_Icc_self hτ⟩
  have hG_sh : G (s₁, φ) = G (s₁, τ) := by
    dsimp [G]
    rw [← hk_eq, periodic_add_int_mul (periodic_bmdvoPsiPhi_basin yMin yMax dyMax hf_per s₁) φ k]
  have hG0_sh : G (bmdvoDesiredPos yMin yMax f φ, φ) = G (bmdvoDesiredPos yMin yMax f τ, τ) := by
    dsimp [G]
    rw [← hk_eq, periodic_add_int_mul hgp_per φ k,
      periodic_add_int_mul (periodic_bmdvoPsiPhi_basin yMin yMax dyMax hf_per _) φ k]
  have hpsiPhi_bd : ‖G (s₁, φ)‖ ≤ M_psiPhi' := by
    rw [hG_sh]; exact hM_psiPhi (s₁, τ) hp_mem
  have hpsiPhi0_bd : ‖G (bmdvoDesiredPos yMin yMax f φ, φ)‖ ≤ M_psiPhi' := by
    rw [hG0_sh]; exact hM_psiPhi (bmdvoDesiredPos yMin yMax f τ, τ) hgp_mem
  have hpsiPhiPhi_bd : ‖deriv (fun r ↦ bmdvoPsiPhi yMin yMax dyMax f s₁ r) φ‖ ≤ M_psiPhiPhi' := by
    have hper : Function.Periodic (fun t ↦ deriv (fun r ↦ bmdvoPsiPhi yMin yMax dyMax f s₁ r) t)
        T :=
      periodic_deriv_of_periodic (periodic_bmdvoPsiPhi_basin yMin yMax dyMax hf_per s₁)
    rw [← periodic_add_int_mul hper φ k, hk_eq]
    exact hM_psiPhiPhi (s₁, τ) hp_mem
  have hds1_bd : ‖fderiv ℝ G (s₁, φ) (ds1Basin yMin yMax dyMax (s₁, s₂), 0)‖ ≤ M_ds₁' := by
    have hper_f : Function.Periodic (fun r ↦ fderiv ℝ G (s₁, r)) T :=
      fderiv_bmdvoPsiPhi_periodic_basin yMin yMax dyMax hf_per hy hdy hf hT hf_pos_bd hstrict s₁
    have heq_f : fderiv ℝ G (s₁, φ) = fderiv ℝ G (s₁, τ) := by
      rw [← hk_eq]; exact (periodic_add_int_mul hper_f φ k).symm
    rw [heq_f]
    exact hM_ds₁ (s₁, s₂, τ) hq_mem
  have hflux_bd : ‖fluxBasin B K D yMin yMax dyMax f (s₁, s₂, φ)‖ ≤ M_flux' := by
    have heq_psi : bmdvoPsi yMin yMax dyMax f s₁ φ = bmdvoPsi yMin yMax dyMax f s₁ τ := by
      rw [← hk_eq]
      exact (periodic_add_int_mul (periodic_bmdvoPsi_basin yMin yMax dyMax hf_per s₁) φ k).symm
    have heq_fl : fluxBasin B K D yMin yMax dyMax f (s₁, s₂, φ) =
        fluxBasin B K D yMin yMax dyMax f (s₁, s₂, τ) := by
      dsimp [fluxBasin]; rw [heq_psi]
    rw [heq_fl]
    exact hM_flux (s₁, s₂, τ) hq_mem
  constructor
  · have huc_dist : dist (s₁, τ) (bmdvoDesiredPos yMin yMax f τ, τ) < δ_uc := by
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      refine ⟨?_, hδ_uc_pos⟩
      have hgp_sh : bmdvoDesiredPos yMin yMax f τ = bmdvoDesiredPos yMin yMax f φ := by
        rw [← hk_eq]; exact periodic_add_int_mul hgp_per φ k
      rw [dist_eq_norm, hgp_sh]
      have hlt_sq : d₀ / c₁ < δ_uc ^ 2 := by
        have h1 : d₀ ≤ (δ_uc ^ 2 * c₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
        rw [div_lt_iff₀ hc₁]
        nlinarith [sq_pos_of_pos hδ_uc_pos]
      exact he1_bd.trans_lt ((Real.sqrt_lt' hδ_uc_pos).mpr hlt_sq)
    have hG_close : ‖G (s₁, φ) - G (bmdvoDesiredPos yMin yMax f φ, φ)‖ ≤ η := by
      rw [hG_sh, hG0_sh, ← dist_eq_norm]
      exact (huc (s₁, τ) hp_mem (bmdvoDesiredPos yMin yMax f τ, τ) hgp_mem huc_dist).le
    let u := mkShape (gp' φ) (G (s₁, φ))
    let u₀ := mkShape (gp' φ) (G (bmdvoDesiredPos yMin yMax f φ, φ))
    have hu_diff : ‖u - u₀‖ = ‖G (s₁, φ) - G (bmdvoDesiredPos yMin yMax f φ, φ)‖ := by
      have heq : u - u₀ = mkShape 0 (G (s₁, φ) - G (bmdvoDesiredPos yMin yMax f φ, φ)) := by
        apply shape_ext <;> simp [u, u₀, shapeFst_sub_basin, shapeSnd_sub_basin]
      rw [heq]
      refine le_antisymm (le_of_sq_le_sq ?_ (norm_nonneg _))
        (le_of_sq_le_sq ?_ (norm_nonneg _)) <;> simp [norm_sq_mkShape]
    have hu_sum : ‖u + u₀‖ ≤ 2 * (Mgp' + M_psiPhi') := by
      have h1 : ‖u‖ ≤ Mgp' + M_psiPhi' :=
        (norm_mkShape_le_basin _ _).trans (add_le_add (hMgp' φ) hpsiPhi_bd)
      have h2 : ‖u₀‖ ≤ Mgp' + M_psiPhi' :=
        (norm_mkShape_le_basin _ _).trans (add_le_add (hMgp' φ) hpsiPhi0_bd)
      exact (norm_add_le u u₀).trans (by linarith)
    have hquad_diff :
        |⟪u, matMulVec (bmdvoBlockP B K D) u⟫ - ⟪u₀, matMulVec (bmdvoBlockP B K D) u₀⟫| ≤
          α_min / 4 := by
      have hid : ⟪u, matMulVec (bmdvoBlockP B K D) u⟫ -
            ⟪u₀, matMulVec (bmdvoBlockP B K D) u₀⟫ =
          ⟪u - u₀, matMulVec (bmdvoBlockP B K D) (u + u₀)⟫ := by
        rw [matMulVec_add, inner_sub_left, inner_add_right, inner_add_right,
          ← inner_matMulVec_symm hP_symm u₀ u, real_inner_comm (matMulVec (bmdvoBlockP B K D) u₀) u]
        ring
      rw [hid]
      calc |⟪u - u₀, matMulVec (bmdvoBlockP B K D) (u + u₀)⟫|
          ≤ ‖u - u₀‖ * ‖matMulVec (bmdvoBlockP B K D) (u + u₀)‖ := abs_real_inner_le_norm _ _
        _ ≤ η * (‖matMulVecCLM (bmdvoBlockP B K D)‖ * (2 * (Mgp' + M_psiPhi'))) := by
            gcongr
            · exact hu_diff.symm ▸ hG_close
            · exact (norm_matMulVec_le_basin _ _).trans
                (mul_le_mul_of_nonneg_left hu_sum (norm_nonneg _))
        _ ≤ α_min / 4 := by
            dsimp [η]
            have h4 : (0 : ℝ) <
                4 * (‖matMulVecCLM (bmdvoBlockP B K D)‖ * (2 * (Mgp' + M_psiPhi')) + 1) := by
              positivity
            rw [div_mul_eq_mul_div, div_le_div_iff₀ h4 (by norm_num : (0 : ℝ) < 4)]
            nlinarith [norm_nonneg (matMulVecCLM (bmdvoBlockP B K D)), hα_min_pos]
    have herr_term :
        |⟪matMulVec Dᵀ e₁ + matMulVec Bᵀ e₂, deriv gp' φ⟫ +
          ⟪matMulVec Bᵀ e₁ + matMulVec Kᵀ e₂,
            deriv (fun r ↦ bmdvoPsiPhi yMin yMax dyMax f s₁ r) φ⟫| ≤ α_min / 4 := by
      have h1 : |⟪matMulVec Dᵀ e₁ + matMulVec Bᵀ e₂, deriv gp' φ⟫| ≤
          (‖matMulVecCLM Dᵀ‖ + ‖matMulVecCLM Bᵀ‖) * Real.sqrt (d₀ / c₁) * Mgp'' := by
        calc |⟪matMulVec Dᵀ e₁ + matMulVec Bᵀ e₂, deriv gp' φ⟫|
            ≤ ‖matMulVec Dᵀ e₁ + matMulVec Bᵀ e₂‖ * ‖deriv gp' φ‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖matMulVecCLM Dᵀ‖ * ‖e₁‖ + ‖matMulVecCLM Bᵀ‖ * ‖e₂‖) * Mgp'' := by
              gcongr
              · exact (norm_add_le _ _).trans
                  (add_le_add (norm_matMulVec_le_basin Dᵀ e₁) (norm_matMulVec_le_basin Bᵀ e₂))
              · exact hMgp'' φ
          _ ≤ (‖matMulVecCLM Dᵀ‖ * Real.sqrt (d₀ / c₁) +
                ‖matMulVecCLM Bᵀ‖ * Real.sqrt (d₀ / c₁)) * Mgp'' := by gcongr
          _ = (‖matMulVecCLM Dᵀ‖ + ‖matMulVecCLM Bᵀ‖) * Real.sqrt (d₀ / c₁) * Mgp'' := by ring
      have h2 : |⟪matMulVec Bᵀ e₁ + matMulVec Kᵀ e₂,
            deriv (fun r ↦ bmdvoPsiPhi yMin yMax dyMax f s₁ r) φ⟫| ≤
          (‖matMulVecCLM Bᵀ‖ + ‖matMulVecCLM Kᵀ‖) * Real.sqrt (d₀ / c₁) * M_psiPhiPhi' := by
        calc |⟪matMulVec Bᵀ e₁ + matMulVec Kᵀ e₂,
              deriv (fun r ↦ bmdvoPsiPhi yMin yMax dyMax f s₁ r) φ⟫|
            ≤ ‖matMulVec Bᵀ e₁ + matMulVec Kᵀ e₂‖ *
                ‖deriv (fun r ↦ bmdvoPsiPhi yMin yMax dyMax f s₁ r) φ‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (‖matMulVecCLM Bᵀ‖ * ‖e₁‖ + ‖matMulVecCLM Kᵀ‖ * ‖e₂‖) * M_psiPhiPhi' := by
              gcongr
              exact (norm_add_le _ _).trans
                (add_le_add (norm_matMulVec_le_basin Bᵀ e₁) (norm_matMulVec_le_basin Kᵀ e₂))
          _ ≤ (‖matMulVecCLM Bᵀ‖ * Real.sqrt (d₀ / c₁) +
                ‖matMulVecCLM Kᵀ‖ * Real.sqrt (d₀ / c₁)) * M_psiPhiPhi' := by gcongr
          _ = (‖matMulVecCLM Bᵀ‖ + ‖matMulVecCLM Kᵀ‖) * Real.sqrt (d₀ / c₁) *
                M_psiPhiPhi' := by ring
      have hsqrt_d0 : Real.sqrt (d₀ / c₁) = Real.sqrt d₀ * Real.sqrt (1 / c₁) := by
        rw [div_eq_mul_one_div, Real.sqrt_mul hd₀_pos.le]
      have hsqrt_le : Real.sqrt d₀ ≤ α_min / (4 * (K_err + 1)) := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [Real.sq_sqrt hd₀_pos.le]
        exact (min_le_right _ _).trans (min_le_right _ _)
      have hsum : |⟪matMulVec Dᵀ e₁ + matMulVec Bᵀ e₂, deriv gp' φ⟫ +
            ⟪matMulVec Bᵀ e₁ + matMulVec Kᵀ e₂,
              deriv (fun r ↦ bmdvoPsiPhi yMin yMax dyMax f s₁ r) φ⟫| ≤ K_err * Real.sqrt d₀ := by
        calc |⟪matMulVec Dᵀ e₁ + matMulVec Bᵀ e₂, deriv gp' φ⟫ +
              ⟪matMulVec Bᵀ e₁ + matMulVec Kᵀ e₂,
                deriv (fun r ↦ bmdvoPsiPhi yMin yMax dyMax f s₁ r) φ⟫|
            ≤ |⟪matMulVec Dᵀ e₁ + matMulVec Bᵀ e₂, deriv gp' φ⟫| +
                |⟪matMulVec Bᵀ e₁ + matMulVec Kᵀ e₂,
                  deriv (fun r ↦ bmdvoPsiPhi yMin yMax dyMax f s₁ r) φ⟫| := abs_add_le _ _
          _ ≤ K_err * Real.sqrt d₀ := by
              dsimp [K_err]
              rw [hsqrt_d0] at h1 h2
              linarith
      have hKerr_nn : 0 ≤ K_err := by dsimp [K_err]; positivity
      calc _ ≤ K_err * Real.sqrt d₀ := hsum
        _ ≤ K_err * (α_min / (4 * (K_err + 1))) := mul_le_mul_of_nonneg_left hsqrt_le hKerr_nn
        _ ≤ (K_err + 1) * (α_min / (4 * (K_err + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = α_min / 4 := by
            have hne : K_err + 1 ≠ 0 := by positivity
            field_simp [hne]
    have hquad_u : ⟪u, matMulVec (bmdvoBlockP B K D) u⟫ =
        ⟪matMulVec Dᵀ (gp' φ) + matMulVec Bᵀ (G (s₁, φ)), gp' φ⟫ +
          ⟪matMulVec Bᵀ (gp' φ) + matMulVec Kᵀ (G (s₁, φ)), G (s₁, φ)⟫ := by
      dsimp [u]
      rw [inner_mkShape_bmdvoBlockP, hD_diag.isSymm.eq, hB_diag.isSymm.eq, hK_diag.isSymm.eq]
      simp only [inner_add_left]
      rw [inner_matMulVec_symm hD_diag.isSymm, inner_matMulVec_symm hB_diag.isSymm,
        inner_matMulVec_symm hB_diag.isSymm, inner_matMulVec_symm hK_diag.isSymm]
      ring
    rw [bmdvoDistPhiPhi_def]
    dsimp only [s₁, φ, e₁, e₂]
    change (⟪matMulVec Dᵀ (gp' φ) + matMulVec Bᵀ (G (s₁, φ)), gp' φ⟫ +
          ⟪matMulVec Bᵀ (gp' φ) + matMulVec Kᵀ (G (s₁, φ)), G (s₁, φ)⟫) -
        (⟪matMulVec Dᵀ e₁ + matMulVec Bᵀ e₂, deriv gp' φ⟫ +
          ⟪matMulVec Bᵀ e₁ + matMulVec Kᵀ e₂,
            deriv (fun r ↦ bmdvoPsiPhi yMin yMax dyMax f s₁ r) φ⟫) ≥ μ
    rw [← hquad_u]
    have hα_φ : α_min ≤ ⟪u₀, matMulVec (bmdvoBlockP B K D) u₀⟫ := hα_all φ
    dsimp only [μ]
    linarith [(abs_le.mp hquad_diff).1, (abs_le.mp herr_term).2]
  · exact bmdvoDistPhiResidual_bound_basin B K D yMin yMax dyMax f
      (Real.sqrt_nonneg _) hM_flux'_nn z he1_R he2_R (hMgp' φ) (hMgp'' φ)
      hpsiPhi_bd hpsiPhiPhi_bd hds1_bd hflux_bd

end PhaseDerivativesAndRegularBasin

end Papers.arxiv_2204_07766

end
