module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Venus Pasandi, Hamid Sadeghian, Mehdi Keshmiri, and Daniele Pucci, "An Integrated Programmable
CPG with Bounded Output", arXiv:2204.07766 (v1), https://arxiv.org/abs/2204.07766 (DOI:
10.1109/TAC.2022.3166715). Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2204_07766.BoundedOutputOscillatorWellPosedness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Bounded Output Oscillator Counterexample & Global Convergence (`arXiv:2204.07766v1`, Sec. 6)

This module formalizes the counterexample to the printed $\boldsymbol{\psi}_t$ formula in Eq. (15)
(Erratum 3), together with Theorem 3 Parts 1, 2, and 4 on global shape-state
boundedness, convergence to $\boldsymbol{x}^*(\varphi(t))$, global trajectory asymptotic stability
for $\gamma = 0$, and global output tracking inside $\mathcal{Q}$ under standard Lean axioms.

## Main declarations

* `bmdvo_printed_psiT_counterexample`: explicit $\mathcal{C}^\infty$ periodic counterexample
  satisfying A3.1–A3.3 where $\boldsymbol{x}^*(t)$ fails to satisfy the printed Eq. (15) ODE and
  no forward solution with $\gamma = 0, \varphi(0) = 0$ converges to $\boldsymbol{x}^*(t)$.
* `bmdvo_bounded_and_converges`: global shape-state boundedness and Barbalat convergence
  $\boldsymbol{x}(t) - \boldsymbol{x}^*(\varphi(t)) \to \mathbf{0}$ for all $\gamma \ge 0$.
* `bmdvo_as_of_gamma_zero`: global trajectory Lyapunov stability and asymptotic convergence for
  $\gamma = 0$.
* `bmdvo_output_in_constraint_and_converges`: strict invariance $(\boldsymbol{y}(t),
  \dot{\boldsymbol{y}}(t)) \in \mathcal{Q}$ and convergence to $(\boldsymbol{f}(\varphi(t)),
  \boldsymbol{f}^\prime(\varphi(t)))$ for all $\gamma \ge 0$.
* `bmdvo_output_converges_of_gamma_zero`: output and output-rate convergence to
  $(\boldsymbol{f}(t + \varphi_0), \boldsymbol{f}^\prime(t + \varphi_0))$ for $\gamma = 0$.

## Source correspondence

* Section 6, Eq. (15), Theorem 3 ( Parts 1, 2, 4), and
  Appendix C.1–C.2, C.4.

## Formalization Notes

See `README.md#formalization-notes` (Erratum 3) for `bmdvo_printed_psiT_counterexample`.
-/

public section

namespace Papers.arxiv_2204_07766

open Filter MeasureTheory Set Topology
open scoped Matrix NNReal RealInnerProductSpace

section BoundedOutputConvergenceHelpers

private lemma one_sub_tanh_sq_pos_conv (x : ℝ) : 0 < 1 - Real.tanh x ^ 2 := by
  have h1 := Real.neg_one_lt_tanh x
  have h2 := Real.tanh_lt_one x
  nlinarith

private lemma shapeFst_sub_conv {n : ℕ} (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    shapeFst (x - y) = shapeFst x - shapeFst y :=
  shapeFstCLM.map_sub x y

private lemma shapeSnd_sub_conv {n : ℕ} (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    shapeSnd (x - y) = shapeSnd x - shapeSnd y :=
  shapeSndCLM.map_sub x y

private lemma stateShape_sub_conv {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    stateShape (z₁ - z₂) = stateShape z₁ - stateShape z₂ :=
  stateShapeCLM.map_sub z₁ z₂

private lemma statePhase_sub_conv {n : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    statePhase (z₁ - z₂) = statePhase z₁ - statePhase z₂ :=
  statePhaseCLM.map_sub z₁ z₂

private lemma diag_pos_of_posDef_conv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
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

private lemma inv_eq_diagonal_of_isDiag_conv {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (hB_diag : B.IsDiag) :
    B⁻¹ = Matrix.diagonal (fun i ↦ (B i i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  have hB_eq : B = Matrix.diagonal (fun i ↦ B i i) := hB_diag.diagonal_diag.symm
  conv_lhs => rw [hB_eq]
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [(diag_pos_of_posDef_conv hB i).ne']
  · simp [hij]

private lemma norm_shapeFst_le {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) :
    ‖shapeFst x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  conv_rhs => rw [← mkShape_shapeFst_shapeSnd x, norm_sq_mkShape]
  nlinarith [sq_nonneg ‖shapeSnd x‖]

private lemma norm_shapeSnd_le {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) :
    ‖shapeSnd x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  conv_rhs => rw [← mkShape_shapeFst_shapeSnd x, norm_sq_mkShape]
  nlinarith [sq_nonneg ‖shapeFst x‖]

private lemma abs_coord_le_norm {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    |x i| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le x i

private lemma abs_artanh_le_artanh_of_abs_le {x θ : ℝ} (hx : |x| ≤ θ) (hθ : θ < 1) :
    |Real.artanh x| ≤ Real.artanh θ := by
  have hx1 : |x| < 1 := hx.trans_lt hθ
  have hmem_x : |x| ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (by simpa [abs_abs] using hx1)
  have hmem_θ : θ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [abs_nonneg x, hx], hθ⟩
  rw [← Real.artanh_abs, ← Real.tanh_strictMono.le_iff_le,
    Real.tanh_artanh hmem_x, Real.tanh_artanh hmem_θ]
  exact hx

private lemma sub_mul_tanh_sub_ge_of_abs_le {M a b : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    (1 - Real.tanh M ^ 2) * (a - b) ^ 2 ≤ (a - b) * (Real.tanh a - Real.tanh b) := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · have hM_nn : 0 ≤ M := (abs_nonneg a).trans ha
    wlog hlt : b < a generalizing a b
    · have hba : a < b := lt_of_le_of_ne (not_lt.mp hlt) hab
      have hres := this hb ha hab.symm hba
      nlinarith
    obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_hasDerivAt_eq_slope Real.tanh
      (fun x ↦ 1 / Real.cosh x ^ 2) hlt Real.continuous_tanh.continuousOn
      fun x _ ↦ Real.hasDerivAt_tanh x
    rw [← Real.one_sub_tanh_sq] at hξ_slope
    have hξ_abs : |ξ| ≤ M := abs_le.mpr
      ⟨by linarith [(abs_le.mp hb).1, hξ_mem.1], by linarith [(abs_le.mp ha).2, hξ_mem.2]⟩
    have htanh_ξ : |Real.tanh ξ| ≤ Real.tanh M := by
      have h1 : Real.tanh (-M) ≤ Real.tanh ξ :=
        Real.tanh_strictMono.monotone (abs_le.mp hξ_abs).1
      rw [Real.tanh_neg] at h1
      exact abs_le.mpr ⟨h1, Real.tanh_strictMono.monotone (abs_le.mp hξ_abs).2⟩
    have hsq_ξ : Real.tanh ξ ^ 2 ≤ Real.tanh M ^ 2 := by
      rw [← sq_abs (Real.tanh ξ), ← sq_abs (Real.tanh M), abs_of_nonneg (Real.tanh_nonneg hM_nn)]
      exact pow_le_pow_left₀ (abs_nonneg _) htanh_ξ 2
    have hslope_eq : Real.tanh a - Real.tanh b = (1 - Real.tanh ξ ^ 2) * (a - b) := by
      rw [hξ_slope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    have hcoeff : 1 - Real.tanh M ^ 2 ≤ 1 - Real.tanh ξ ^ 2 := by linarith
    rw [hslope_eq, ← mul_assoc, mul_comm (a - b) _, mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)

private lemma periodic_bmdvoDesiredPos {n : ℕ} (yMin yMax : EuclideanSpace ℝ (Fin n))
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hf_per : Function.Periodic f T) :
    Function.Periodic (bmdvoDesiredPos yMin yMax f) T := fun φ ↦ by
  ext i; simp [bmdvoDesiredPos_apply, hf_per φ]

private lemma periodic_bmdvoDesiredVel {n : ℕ} (dyMax : EuclideanSpace ℝ (Fin n))
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hf_per : Function.Periodic f T) :
    Function.Periodic (bmdvoDesiredVel dyMax f) T := fun φ ↦ by
  have hd1 := periodic_deriv_of_periodic hf_per
  ext i; simp [bmdvoDesiredVel_apply, hd1 φ]

private lemma periodic_bmdvoGa {n : ℕ} (dyMax : EuclideanSpace ℝ (Fin n))
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hf_per : Function.Periodic f T) :
    Function.Periodic (bmdvoGa dyMax f) T := fun φ ↦ by
  have hd1 := periodic_deriv_of_periodic hf_per
  have hd2 := periodic_deriv_of_periodic hd1
  ext i; simp [bmdvoGa_apply, bmdvoDesiredVel_apply, hd1 φ, hd2 φ]

private lemma periodic_bmdvoPsi {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hf_per : Function.Periodic f T)
    (s₁ : EuclideanSpace ℝ (Fin n)) :
    Function.Periodic (bmdvoPsi yMin yMax dyMax f s₁) T := fun φ ↦ by
  have hd1 := periodic_deriv_of_periodic hf_per
  ext i; simp [bmdvoPsi_apply, bmdvoPsiArg_apply, hf_per φ, hd1 φ]

private lemma periodic_bmdvoPsiPhi {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hf_per : Function.Periodic f T)
    (s₁ : EuclideanSpace ℝ (Fin n)) :
    Function.Periodic (bmdvoPsiPhi yMin yMax dyMax f s₁) T := fun φ ↦ by
  ext i
  simp [bmdvoPsiPhi_apply, periodic_bmdvoPsi yMin yMax dyMax hf_per s₁ φ,
    periodic_bmdvoDesiredPos yMin yMax hf_per φ,
    periodic_bmdvoDesiredVel dyMax hf_per φ,
    periodic_bmdvoGa dyMax hf_per φ]

private lemma periodic_bmdvoPrintedPsiT {n : ℕ} (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hf_per : Function.Periodic f T)
    (s₁ s₂ : EuclideanSpace ℝ (Fin n)) :
    Function.Periodic (bmdvoPrintedPsiT yMin yMax dyMax f s₁ s₂) T := fun φ ↦ by
  ext i
  simp [bmdvoPrintedPsiT_apply, periodic_bmdvoPsi yMin yMax dyMax hf_per s₁ φ]

private lemma phase_eq_of_hasDerivWithinAt_one {n : ℕ}
    {h : EuclideanSpace ℝ (Fin (2 * n + 1)) → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hh_ph : ∀ z', statePhase (h z') = 1)
    {t₀ : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hz : IsForwardSolutionOn h z t₀) {t : ℝ} (ht : t₀ ≤ t) :
    statePhase (z t) = statePhase (z t₀) + (t - t₀) := by
  have hph : ∀ s ∈ Ico t₀ t,
      HasDerivWithinAt (fun r ↦ statePhase (z r) - (statePhase (z t₀) + (r - t₀)))
        (0 : ℝ) (Ici s) s := fun s hs ↦ by
    have h1 : HasDerivWithinAt (fun r ↦ statePhase (z r)) (1 : ℝ) (Ici t₀) s := by
      have hd := statePhaseCLM.hasFDerivAt.comp_hasDerivWithinAt s (hz.2 s hs.1)
      simpa only [Function.comp_def, statePhaseCLM_apply, hh_ph] using hd
    have h2 : HasDerivWithinAt (fun r : ℝ ↦ statePhase (z t₀) + (r - t₀))
        (1 : ℝ) (Ici t₀) s := by
      simpa using
        ((hasDerivAt_id s).sub_const t₀).const_add (statePhase (z t₀)) |>.hasDerivWithinAt
    exact ((h1.sub h2).congr_deriv (sub_self 1)).mono (Ici_subset_Ici.mpr hs.1)
  have hcont : ContinuousOn
      (fun r ↦ statePhase (z r) - (statePhase (z t₀) + (r - t₀))) (Icc t₀ t) :=
    ((statePhaseCLM.continuous.comp_continuousOn hz.1).sub
      (continuous_const.add (continuous_id.sub continuous_const)).continuousOn).mono
      Icc_subset_Ici_self
  have hc := constant_of_has_deriv_right_zero hcont hph t (right_mem_Icc.mpr ht)
  simp only [sub_self, add_zero, sub_eq_zero] at hc
  exact hc

private lemma phase_eq_of_gamma_zero_bmdvo {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n)) (f : ℝ → EuclideanSpace ℝ (Fin n))
    {t₀ : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hz : IsForwardSolutionOn (bmdvoVectorField B K D 0 yMin yMax dyMax f) z t₀)
    {t : ℝ} (ht : t₀ ≤ t) :
    statePhase (z t) = statePhase (z t₀) + (t - t₀) :=
  phase_eq_of_hasDerivWithinAt_one (fun z' ↦ by simp [statePhase_bmdvoVectorField]) hz ht

private lemma phase_eq_of_gamma_zero_printed {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n)) (f : ℝ → EuclideanSpace ℝ (Fin n))
    {t₀ : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hz : IsForwardSolutionOn (bmdvoPrintedVectorField B K D 0 yMin yMax dyMax f) z t₀)
    {t : ℝ} (ht : t₀ ≤ t) :
    statePhase (z t) = statePhase (z t₀) + (t - t₀) :=
  phase_eq_of_hasDerivWithinAt_one
    (fun z' ↦ by simp [bmdvoPrintedVectorField_def, statePhase_mkState]) hz ht

private lemma continuous_jacInvDiag_mulVec {α : Type*} [TopologicalSpace α] {n : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} (hc : ∀ i, 0 < c i)
    {a b : α → EuclideanSpace ℝ (Fin n)} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x ↦ matMulVec (bmdvoJacInvDiag c (a x)) (b x)) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  have heq : (fun x ↦ matMulVec (bmdvoJacInvDiag c (a x)) (b x)) =
      fun x ↦ e fun i ↦ (c i * (1 - Real.tanh (a x i) ^ 2))⁻¹ * b x i := by
    ext x i; simp [matMulVec_apply, bmdvoJacInvDiag_def, e]
  rw [heq]
  refine e.continuous.comp (continuous_pi fun i ↦ ?_)
  have hai := Real.continuous_tanh.comp ((coordCLM i).continuous.comp ha)
  have hj := (continuous_const.mul (continuous_const.sub (hai.pow 2))).inv₀ fun _ ↦
    (mul_pos (hc i) (one_sub_tanh_sq_pos_conv _)).ne'
  exact hj.mul ((coordCLM i).continuous.comp hb)

private lemma continuous_bmdvoFluxDiff {α : Type*} [TopologicalSpace α] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {s₁ s₂ : α → EuclideanSpace ℝ (Fin n)} {ph : α → ℝ}
    (hs₁ : Continuous s₁) (hs₂ : Continuous s₂)
    (hpsi : Continuous (fun x ↦ bmdvoPsi yMin yMax dyMax f (s₁ x) (ph x))) :
    Continuous (fun x ↦
      matMulVec (M * bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (s₁ x) * diagVec dyMax)
        (vecTanh (s₂ x) - vecTanh (bmdvoPsi yMin yMax dyMax f (s₁ x) (ph x)))) := by
  have heq : (fun x ↦
        matMulVec (M * bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (s₁ x) * diagVec dyMax)
          (vecTanh (s₂ x) - vecTanh (bmdvoPsi yMin yMax dyMax f (s₁ x) (ph x)))) =
      fun x ↦ matMulVec M
        (matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (s₁ x))
          (matMulVec (diagVec dyMax)
            (vecTanh (s₂ x) - vecTanh (bmdvoPsi yMin yMax dyMax f (s₁ x) (ph x))))) := by
    ext x; simp only [matMulVec_mul]
  rw [heq]
  have hdiff : Continuous (fun x ↦
      vecTanh (s₂ x) - vecTanh (bmdvoPsi yMin yMax dyMax f (s₁ x) (ph x))) :=
    (lipschitzWith_vecTanh.continuous.comp hs₂).sub
      (lipschitzWith_vecTanh.continuous.comp hpsi)
  exact (matMulVecCLM M).continuous.comp
    (continuous_jacInvDiag_mulVec (bmdvoDeltaY_pos hy) hs₁
      ((matMulVecCLM (diagVec dyMax)).continuous.comp hdiff))

private lemma norm_diagVec_vecTanh_sub_le {n : ℕ} (d x y : EuclideanSpace ℝ (Fin n)) :
    ‖matMulVec (diagVec d) (vecTanh x - vecTanh y)‖ ≤
      ‖matMulVecCLM (diagVec d)‖ * ‖x - y‖ := by
  have h1 : ‖matMulVec (diagVec d) (vecTanh x - vecTanh y)‖ ≤
      ‖matMulVecCLM (diagVec d)‖ * ‖vecTanh x - vecTanh y‖ := by
    rw [← matMulVecCLM_apply]
    exact (matMulVecCLM (diagVec d)).le_opNorm (vecTanh x - vecTanh y)
  exact h1.trans (mul_le_mul_of_nonneg_left
    (by simpa [dist_eq_norm] using lipschitzWith_vecTanh.dist_le_mul x y) (norm_nonneg _))

end BoundedOutputConvergenceHelpers

section Erratum3Counterexample

private lemma continuous_bmdvoPrintedPsiT {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      bmdvoPrintedPsiT yMin yMax dyMax f q.1 q.2.1 q.2.2) := by
  have hq1 : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦ q.1) :=
    continuous_fst
  have hq2 : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      q.2.1) := continuous_fst.comp continuous_snd
  have hq3 : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      q.2.2) := continuous_snd.comp continuous_snd
  have hpsi := (contDiff_bmdvoPsi hy hdy hf hT hf_per hf_pos_bd hstrict).continuous.comp
    (hq1.prodMk hq3)
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  let g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ e fun i ↦ dyMax i ^ 2 * Real.tanh (q.1 i) * Real.tanh (q.2.1 i)
  have hg : Continuous g := by
    refine e.continuous.comp (continuous_pi fun i ↦ ?_)
    have h1 := Real.continuous_tanh.comp ((coordCLM i).continuous.comp hq1)
    have h2 := Real.continuous_tanh.comp ((coordCLM i).continuous.comp hq2)
    exact (continuous_const.mul h1).mul h2
  have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
        bmdvoPrintedPsiT yMin yMax dyMax f q.1 q.2.1 q.2.2) =
      fun q ↦ (-2 : ℝ) • matMulVec (bmdvoJacInvDiag dyMax
        (bmdvoPsi yMin yMax dyMax f q.1 q.2.2)) (g q) := by
    ext q i
    simp only [bmdvoPrintedPsiT_apply, PiLp.smul_apply, smul_eq_mul, bmdvoJacInvDiag_def,
      matMulVec_diagVec, g, e, PiLp.continuousLinearEquiv_symm_apply]
    ring
  rw [heq]
  exact (continuous_jacInvDiag_mulVec hdy hpsi hg).const_smul (-2 : ℝ)

private lemma printed_psiT_gap_aux {θ : ℝ} (hθ : θ ∈ Icc (Real.pi / 6) (Real.pi / 3)) :
    let p : ℝ := (1 / 2 : ℝ) * Real.sin θ
    let v : ℝ := (1 / 2 : ℝ) * Real.cos θ
    (-2 : ℝ) * (1 * (1 - v ^ 2))⁻¹ * 1 ^ 2 * p * v -
      (-2 : ℝ) * (1 * (1 - v ^ 2))⁻¹ * 1 ^ 2 * (1 * (1 - p ^ 2))⁻¹ * v * p * v ≤
      -(1 / 32 : ℝ) := by
  have hpi := Real.pi_pos
  have hsin_lo : 1 / 2 ≤ Real.sin θ := by
    have h := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ hθ.1
    rwa [Real.sin_pi_div_six] at h
  have hsin_hi : Real.sin θ ≤ Real.sqrt 3 / 2 := by
    have h := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ ⟨by linarith, by linarith⟩ hθ.2
    rwa [Real.sin_pi_div_three] at h
  have hcos_lo : 1 / 2 ≤ Real.cos θ := by
    have h := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ ⟨by linarith, by linarith⟩ hθ.2
    rwa [Real.cos_pi_div_three] at h
  have hcos_hi : Real.cos θ ≤ Real.sqrt 3 / 2 := by
    have h := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ hθ.1
    rwa [Real.cos_pi_div_six] at h
  dsimp only
  set p : ℝ := (1 / 2 : ℝ) * Real.sin θ
  set v : ℝ := (1 / 2 : ℝ) * Real.cos θ
  have hp_lo : (1 / 4 : ℝ) ≤ p := by dsimp [p]; linarith
  have hp_hi : p ≤ Real.sqrt 3 / 4 := by dsimp [p]; linarith
  have hv_lo : (1 / 4 : ℝ) ≤ v := by dsimp [v]; linarith
  have hv_hi : v ≤ Real.sqrt 3 / 4 := by dsimp [v]; linarith
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp_sq_le : p ^ 2 ≤ 3 / 16 := by
    have h1 := pow_le_pow_left₀ (by linarith : 0 ≤ p) hp_hi 2
    rw [div_pow, hsqrt3_sq] at h1; linarith
  have hv_sq_le : v ^ 2 ≤ 3 / 16 := by
    have h1 := pow_le_pow_left₀ (by linarith : 0 ≤ v) hv_hi 2
    rw [div_pow, hsqrt3_sq] at h1; linarith
  have hjPsi_ge : 1 ≤ (1 * (1 - v ^ 2))⁻¹ := by
    rw [one_mul]; exact (one_le_inv₀ (by linarith)).mpr (by nlinarith [sq_nonneg v])
  have hjGp_le : (1 * (1 - p ^ 2))⁻¹ ≤ 16 / 13 := by
    rw [one_mul, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hprod_le : (1 * (1 - p ^ 2))⁻¹ * v ≤ 7 / 13 := by
    calc (1 * (1 - p ^ 2))⁻¹ * v ≤ (16 / 13) * (7 / 16) :=
          mul_le_mul hjGp_le (by linarith) (by linarith) (by norm_num)
      _ = 7 / 13 := by norm_num
  have h1 : (1 / 8 : ℝ) ≤ 2 * (1 * (1 - v ^ 2))⁻¹ * p * v := by
    have h2 : 2 * (1 : ℝ) * (1 / 4) * (1 / 4) ≤ 2 * (1 * (1 - v ^ 2))⁻¹ * p * v := by gcongr
    linarith
  have h3 : (1 / 8 : ℝ) * (6 / 13) ≤
      (2 * (1 * (1 - v ^ 2))⁻¹ * p * v) * (1 - (1 * (1 - p ^ 2))⁻¹ * v) := by
    gcongr; linarith
  have hdiff_id :
      (-2 : ℝ) * (1 * (1 - v ^ 2))⁻¹ * 1 ^ 2 * p * v -
        (-2 : ℝ) * (1 * (1 - v ^ 2))⁻¹ * 1 ^ 2 * (1 * (1 - p ^ 2))⁻¹ * v * p * v =
      -(2 * (1 * (1 - v ^ 2))⁻¹ * p * v * (1 - (1 * (1 - p ^ 2))⁻¹ * v)) := by ring
  rw [hdiff_id]; linarith

/-- Counterexample to printed Eq. (15) $\boldsymbol{\psi}_t$ (Erratum 3): for $n = 1$,
$y_{\min} = -1$, $y_{\max} = 1$, $\delta_{\dot{y}} = 1$, $B = K = 1$, $D = 2$, $\gamma = 0$, and
$f(\varphi) = \frac{1}{2}\sin\varphi$ (satisfying A3.1–A3.3 including strict Eq. (17)),
(a) $\boldsymbol{x}^*(t)$ fails to solve the printed Eq. (15) ODE at $t = \pi/4$, and
(b) no forward solution with $\gamma = 0$ and $\varphi(0) = 0$ converges to $\boldsymbol{x}^*(t)$
as $t \to \infty$. -/
theorem bmdvo_printed_psiT_counterexample :
    ∃ (B K D : Matrix (Fin 1) (Fin 1) ℝ) (yMin yMax dyMax : EuclideanSpace ℝ (Fin 1))
      (f : ℝ → EuclideanSpace ℝ (Fin 1)) (T : ℝ),
      B.PosDef ∧ K.PosDef ∧ D.PosDef ∧
        B.IsDiag ∧ K.IsDiag ∧ D.IsDiag ∧
        (K * B⁻¹ * D - B).PosDef ∧
        (∀ i, yMin i < yMax i) ∧ (∀ i, 0 < dyMax i) ∧
        ContDiff ℝ 3 f ∧ IsSmallestPeriod f T ∧
        (∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i) ∧
        (∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
          bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
            |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i) ∧
        ¬ HasDerivAt (fun t ↦ mkState (bmdvoTarget yMin yMax dyMax f t) t)
          (bmdvoPrintedVectorField B K D 0 yMin yMax dyMax f
            (mkState (bmdvoTarget yMin yMax dyMax f (Real.pi / 4)) (Real.pi / 4)))
          (Real.pi / 4) ∧
        ∀ z : ℝ → EuclideanSpace ℝ (Fin (2 * 1 + 1)),
          IsForwardSolutionOn (bmdvoPrintedVectorField B K D 0 yMin yMax dyMax f) z 0 →
          statePhase (z 0) = 0 →
          ¬ Tendsto (fun t ↦
            ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖)
            atTop (𝓝 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let K : Matrix (Fin 1) (Fin 1) ℝ := 1
  let D : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let yMin : EuclideanSpace ℝ (Fin 1) := -e₀
  let yMax : EuclideanSpace ℝ (Fin 1) := e₀
  let dyMax : EuclideanSpace ℝ (Fin 1) := e₀
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun φ ↦ ((1 / 2 : ℝ) * Real.sin φ) • e₀
  let T : ℝ := 2 * Real.pi
  have hB : B.PosDef := by
    rw [show B = diagVec e₀ from by ext i j; fin_cases i; fin_cases j; simp [B, e₀]]
    exact diagVec_posDef fun _ ↦ zero_lt_one
  have hK : K.PosDef := hB
  have hD : D.PosDef := by
    rw [show D = diagVec ((2 : ℝ) • e₀) from by ext i j; fin_cases i; fin_cases j; simp [D, e₀]]
    exact diagVec_posDef fun _ ↦ by simp [e₀]
  have hB_diag : B.IsDiag := Matrix.isDiag_one
  have hK_diag : K.IsDiag := Matrix.isDiag_one
  have hD_diag : D.IsDiag := fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij
  have hSchur_eq : K * B⁻¹ * D - B = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp [B, K, D, two_smul]
  have hSchur : (K * B⁻¹ * D - B).PosDef := by rw [hSchur_eq]; exact hB
  have hy : ∀ i, yMin i < yMax i := fun i ↦ by fin_cases i; simp [yMin, yMax, e₀]
  have hdy : ∀ i, 0 < dyMax i := fun i ↦ by fin_cases i; simp [dyMax, e₀]
  have hf_cd : ContDiff ℝ 3 f :=
    (contDiff_const.mul (Real.contDiff_sin.of_le le_top)).smul contDiff_const
  have hf_per : Function.Periodic f T := fun φ ↦ by
    ext i; simp [f, T, Real.sin_add_two_pi]
  have hderiv1 : ∀ φ : ℝ, deriv f φ = ((1 / 2 : ℝ) * Real.cos φ) • e₀ := fun φ ↦ by
    have hd : HasDerivAt f (((1 / 2 : ℝ) * Real.cos φ) • e₀) φ := by
      change HasDerivAt (fun x ↦ ((1 / 2 : ℝ) * Real.sin x) • e₀) _ φ
      simpa using ((Real.hasDerivAt_sin φ).const_mul (1 / 2 : ℝ)).smul_const e₀
    exact hd.deriv
  have hf_sm_per : IsSmallestPeriod f T := by
    refine ⟨Real.two_pi_pos, hf_per, fun p hp hper ↦ ?_⟩
    have hsin_eq : Real.sin (Real.pi / 2 + p) = 1 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hper (Real.pi / 2))
      simp only [f, e₀, PiLp.smul_apply, smul_eq_mul, mul_one, Real.sin_pi_div_two] at h0
      linarith
    by_contra hlt
    rw [not_le] at hlt
    rw [add_comm (Real.pi / 2) p, Real.sin_add_pi_div_two] at hsin_eq
    rcases le_total p Real.pi with hp_le | hp_ge
    · have h1 := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) ⟨hp.le, hp_le⟩ hp
      rw [Real.cos_zero, hsin_eq] at h1; exact lt_irrefl 1 h1
    · have h1 := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
        ⟨by linarith, by linarith⟩ (by linarith : 0 < 2 * Real.pi - p)
      rw [Real.cos_zero, Real.cos_two_pi_sub, hsin_eq] at h1; exact lt_irrefl 1 h1
  have hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i := fun φ _ i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hs := abs_le.mp (Real.abs_sin_le_one φ)
    simp only [yMin, yMax, f, e₀, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, mul_one]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i := by
    intro φ _ i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hδ0 : bmdvoDeltaY yMin yMax 0 = 1 := by
      simp [bmdvoDeltaY_apply, yMin, yMax, e₀]; norm_num
    have havg0 : bmdvoYAvg yMin yMax 0 = 0 := by simp [bmdvoYAvg_apply, yMin, yMax, e₀]
    have hdy0 : dyMax 0 = 1 := by simp [dyMax, e₀]
    have hf0 : f φ 0 = (1 / 2 : ℝ) * Real.sin φ := by simp [f, e₀]
    have hd0 : deriv f φ 0 = (1 / 2 : ℝ) * Real.cos φ := by rw [hderiv1]; simp [e₀]
    rw [hδ0, havg0, hdy0, hf0, hd0]
    have hpos_inner : 0 < 1 ^ 2 - ((1 / 2 : ℝ) * Real.sin φ - 0) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq φ]
    rw [abs_of_pos hpos_inner]
    have h1 : Real.sin φ ^ 2 = 1 - |Real.cos φ| ^ 2 := by
      rw [sq_abs]; linarith [Real.sin_sq_add_cos_sq φ]
    have h2 : |(1 / 2 : ℝ) * Real.cos φ| = (1 / 2 : ℝ) * |Real.cos φ| := by
      rw [abs_mul, abs_of_pos (by positivity)]
    have hdiff_id : (1 ^ 2 - ((1 / 2 : ℝ) * Real.sin φ - 0) ^ 2) * 1 -
        1 ^ 2 * |(1 / 2 : ℝ) * Real.cos φ| = (|Real.cos φ| - 1) ^ 2 / 4 + 1 / 2 := by
      rw [h2, sub_zero, mul_pow, h1]; ring
    nlinarith [sq_nonneg (|Real.cos φ| - 1)]
  have hf2 : ContDiff ℝ 2 f := hf_cd.of_le (by decide)
  obtain ⟨hfQ, _, _, _, _, _, h_target, _⟩ :=
    psiDefinable_strict hy hdy hf2 Real.two_pi_pos hf_per hf_pos_bd hstrict
  refine ⟨B, K, D, yMin, yMax, dyMax, f, T,
    hB, hK, hD, hB_diag, hK_diag, hD_diag, hSchur, hy, hdy, hf_cd, hf_sm_per,
    hf_pos_bd, hstrict, ?_, ?_⟩
  · intro hderiv
    let t₀ : ℝ := Real.pi / 4
    let zstar := mkState (bmdvoTarget yMin yMax dyMax f t₀) t₀
    have hv_d1 : HasDerivAt (fun t ↦ bmdvoDesiredVel dyMax f t)
        (shapeSnd (stateShape (bmdvoPrintedVectorField B K D 0 yMin yMax dyMax f zstar))) t₀ := by
      have hd := (shapeSndCLM.comp stateShapeCLM).hasFDerivAt.comp_hasDerivAt t₀ hderiv
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, stateShapeCLM_apply,
        shapeSndCLM_apply, stateShape_mkState, shapeSnd_bmdvoTarget, zstar, t₀] using hd
    have hv_d2 : HasDerivAt (fun t ↦ bmdvoDesiredVel dyMax f t) (bmdvoGa dyMax f t₀) t₀ := by
      simpa using hasDerivAt_bmdvoDesiredVel (φ := fun u ↦ u) (φ' := fun _ ↦ 1)
        hdy hf2 hfQ (hasDerivAt_id t₀)
    have heq_ga := hv_d2.unique hv_d1
    have hprinted_rhs :
        shapeSnd (stateShape (bmdvoPrintedVectorField B K D 0 yMin yMax dyMax f zstar)) =
        bmdvoPsiPhi yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f t₀) t₀ +
          bmdvoPrintedPsiT yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f t₀)
            (bmdvoDesiredVel dyMax f t₀) t₀ := by
      simp only [bmdvoPrintedVectorField_def, stateShape_mkState, shapeSnd_mkShape, zstar,
        statePhase_mkState, shapeFst_bmdvoTarget, shapeSnd_bmdvoTarget,
        bmdvoErr1_mkState, bmdvoErr2_mkState, sub_self, h_target t₀, matMulVec_zero]
      abel
    have heq_true := bmdvoPsiPhi_add_bmdvoPsiT_on_target hy hdy hf2 Real.two_pi_pos hf_per
      hf_pos_bd hstrict t₀
    have hdiff0 :
        bmdvoPrintedPsiT yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f t₀)
          (bmdvoDesiredVel dyMax f t₀) t₀ 0 =
        bmdvoPsiT yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f t₀)
          (bmdvoDesiredVel dyMax f t₀) t₀ 0 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
        ((heq_ga.trans hprinted_rhs).symm.trans heq_true.symm)
      simpa [PiLp.add_apply] using h0
    have hgp_val : Real.tanh (bmdvoDesiredPos yMin yMax f t₀ 0) = Real.sqrt 2 / 4 := by
      rw [tanh_bmdvoDesiredPos hy hfQ t₀ 0]
      simp [f, e₀, bmdvoYAvg_apply, bmdvoDeltaY_apply, yMin, yMax, t₀, Real.sin_pi_div_four]
      ring
    have hgv_val : Real.tanh (bmdvoDesiredVel dyMax f t₀ 0) = Real.sqrt 2 / 4 := by
      rw [tanh_bmdvoDesiredVel hdy hfQ t₀ 0, hderiv1]
      simp [dyMax, e₀, t₀, Real.cos_pi_div_four]
      ring
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2_lt : Real.sqrt 2 < 7 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hδ0 : bmdvoDeltaY yMin yMax 0 = 1 := by
      simp [bmdvoDeltaY_apply, yMin, yMax, e₀]; norm_num
    have hdy0 : dyMax 0 = 1 := by simp [dyMax, e₀]
    rw [bmdvoPrintedPsiT_apply, bmdvoPsiT_apply, h_target t₀, hgp_val, hgv_val, hδ0, hdy0]
      at hdiff0
    have hinv_pos : 0 < (1 * (1 - (Real.sqrt 2 / 4) ^ 2))⁻¹ := by
      rw [one_mul, inv_pos]; nlinarith [hsqrt2_sq]
    have h1 : (-2 : ℝ) * (1 * (1 - (Real.sqrt 2 / 4) ^ 2))⁻¹ * 1 ^ 2 *
        (Real.sqrt 2 / 4) * (Real.sqrt 2 / 4) ≠ 0 := by
      have hsq_pos : 0 < Real.sqrt 2 / 4 := div_pos hsqrt2_pos (by norm_num)
      nlinarith
    have h2 : (1 * (1 - (Real.sqrt 2 / 4) ^ 2))⁻¹ * (Real.sqrt 2 / 4) < 1 := by
      rw [one_mul, inv_mul_eq_div, div_lt_one (by nlinarith [hsqrt2_sq])]
      nlinarith [hsqrt2_sq, hsqrt2_lt]
    have h4 : ((-2 : ℝ) * (1 * (1 - (Real.sqrt 2 / 4) ^ 2))⁻¹ * 1 ^ 2 *
        (Real.sqrt 2 / 4) * (Real.sqrt 2 / 4)) *
        (1 - (1 * (1 - (Real.sqrt 2 / 4) ^ 2))⁻¹ * (Real.sqrt 2 / 4)) = 0 := by linarith
    exact mul_ne_zero h1 (by linarith) h4
  · intro z hz hph0 hconv
    have hph_eq : ∀ t ≥ (0 : ℝ), statePhase (z t) = t := fun t ht ↦ by
      rw [phase_eq_of_gamma_zero_printed B K D yMin yMax dyMax f hz ht, hph0, zero_add, sub_zero]
    let H : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ → ℝ := fun q ↦
      (bmdvoPsiPhi yMin yMax dyMax f q.1 q.2.2 +
        bmdvoPrintedPsiT yMin yMax dyMax f q.1 q.2.1 q.2.2 -
        matMulVec B (q.1 - bmdvoDesiredPos yMin yMax f q.2.2) -
        matMulVec K (q.2.1 - bmdvoPsi yMin yMax dyMax f q.1 q.2.2) -
        matMulVec (B⁻¹ * D * bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) q.1 * diagVec dyMax)
          (vecTanh q.2.1 - vecTanh (bmdvoPsi yMin yMax dyMax f q.1 q.2.2))) 0
    have hH_per : ∀ s₁ s₂, Function.Periodic (fun φ ↦ H (s₁, s₂, φ)) T := fun s₁ s₂ φ ↦ by
      dsimp [H]
      rw [periodic_bmdvoPsiPhi yMin yMax dyMax hf_per,
        periodic_bmdvoPrintedPsiT yMin yMax dyMax hf_per,
        periodic_bmdvoDesiredPos yMin yMax hf_per,
        periodic_bmdvoPsi yMin yMax dyMax hf_per]
    have hH_cont : Continuous H := by
      have hq1 : Continuous (fun q : EuclideanSpace ℝ (Fin 1) ×
          EuclideanSpace ℝ (Fin 1) × ℝ ↦ q.1) := continuous_fst
      have hq2 : Continuous (fun q : EuclideanSpace ℝ (Fin 1) ×
          EuclideanSpace ℝ (Fin 1) × ℝ ↦ q.2.1) := continuous_fst.comp continuous_snd
      have hq3 : Continuous (fun q : EuclideanSpace ℝ (Fin 1) ×
          EuclideanSpace ℝ (Fin 1) × ℝ ↦ q.2.2) := continuous_snd.comp continuous_snd
      have hpsi_c :=
        (contDiff_bmdvoPsi hy hdy hf2 Real.two_pi_pos hf_per hf_pos_bd hstrict).continuous.comp
          (hq1.prodMk hq3)
      have hpsiPhi_c :=
        (contDiff_bmdvoPsiPhi hy hdy hf_cd Real.two_pi_pos hf_per hf_pos_bd hstrict).continuous.comp
          (hq1.prodMk hq3)
      have hpsiTP_c :=
        continuous_bmdvoPrintedPsiT hy hdy hf2 Real.two_pi_pos hf_per hf_pos_bd hstrict
      have hgp_c := (contDiff_bmdvoDesiredPos hy (hf_cd.of_le (by decide)) hfQ).continuous.comp hq3
      have hBD_c := continuous_bmdvoFluxDiff (B⁻¹ * D) hy hq1 hq2 hpsi_c
      exact (coordCLM 0).continuous.comp ((((hpsiPhi_c.add hpsiTP_c).sub
        ((matMulVecCLM B).continuous.comp (hq1.sub hgp_c))).sub
        ((matMulVecCLM K).continuous.comp (hq2.sub hpsi_c))).sub hBD_c)
    have hgp_cont := (contDiff_bmdvoDesiredPos hy (hf_cd.of_le (by decide)) hfQ).continuous
    have hgv_cont := (contDiff_bmdvoDesiredVel hdy hf2 hfQ).continuous
    obtain ⟨Mgp, _, hMgp⟩ := periodic_bounded_norm hgp_cont Real.two_pi_pos
      (periodic_bmdvoDesiredPos yMin yMax hf_per)
    obtain ⟨Mgv, _, hMgv⟩ := periodic_bounded_norm hgv_cont Real.two_pi_pos
      (periodic_bmdvoDesiredVel dyMax hf_per)
    let Kbox : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) × ℝ) :=
      Metric.closedBall 0 (Mgp + 1) ×ˢ Metric.closedBall 0 (Mgv + 1) ×ˢ Icc 0 T
    have hKbox_compact : IsCompact Kbox :=
      (isCompact_closedBall 0 (Mgp + 1)).prod
        ((isCompact_closedBall 0 (Mgv + 1)).prod isCompact_Icc)
    have hH_uc := hKbox_compact.uniformContinuousOn_of_continuous hH_cont.continuousOn
    obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp hH_uc (1 / 64 : ℝ) (by norm_num)
    let ε₀ : ℝ := min 1 (min δ (Real.pi / (64 * 24)))
    have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hconv ε₀ hε₀_pos
    have herr_small : ∀ t ≥ max T₀ 0,
        |H (shapeFst (stateShape (z t)), shapeSnd (stateShape (z t)), t) -
          H (bmdvoDesiredPos yMin yMax f t, bmdvoDesiredVel dyMax f t, t)| < 1 / 64 := by
      intro t ht
      have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans ht
      have htT₀ : T₀ ≤ t := (le_max_left T₀ 0).trans ht
      have hdist_sh : ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f t‖ < ε₀ := by
        have h1 := hT₀ t htT₀
        rwa [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), hph_eq t ht0] at h1
      have hs1_diff : ‖shapeFst (stateShape (z t)) - bmdvoDesiredPos yMin yMax f t‖ < ε₀ := by
        rw [← shapeFst_bmdvoTarget yMin yMax dyMax f t, ← shapeFst_sub_conv]
        exact (norm_shapeFst_le _).trans_lt hdist_sh
      have hs2_diff : ‖shapeSnd (stateShape (z t)) - bmdvoDesiredVel dyMax f t‖ < ε₀ := by
        rw [← shapeSnd_bmdvoTarget yMin yMax dyMax f t, ← shapeSnd_sub_conv]
        exact (norm_shapeSnd_le _).trans_lt hdist_sh
      obtain ⟨τ, hτ, k, hk_eq⟩ := exists_shift_mem_Ico Real.two_pi_pos t
      have hgp_sh : bmdvoDesiredPos yMin yMax f τ = bmdvoDesiredPos yMin yMax f t :=
        hk_eq ▸ periodic_add_int_mul (periodic_bmdvoDesiredPos yMin yMax hf_per) t k
      have hgv_sh : bmdvoDesiredVel dyMax f τ = bmdvoDesiredVel dyMax f t :=
        hk_eq ▸ periodic_add_int_mul (periodic_bmdvoDesiredVel dyMax hf_per) t k
      have hp_mem : (shapeFst (stateShape (z t)), shapeSnd (stateShape (z t)), τ) ∈ Kbox := by
        refine ⟨Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_,
          Ico_subset_Icc_self hτ⟩
        · rw [dist_zero_right]
          have htri := norm_add_le (shapeFst (stateShape (z t)) - bmdvoDesiredPos yMin yMax f t)
            (bmdvoDesiredPos yMin yMax f t)
          rw [sub_add_cancel] at htri
          linarith [hs1_diff.le.trans (min_le_left _ _), hMgp t]
        · rw [dist_zero_right]
          have htri := norm_add_le (shapeSnd (stateShape (z t)) - bmdvoDesiredVel dyMax f t)
            (bmdvoDesiredVel dyMax f t)
          rw [sub_add_cancel] at htri
          linarith [hs2_diff.le.trans (min_le_left _ _), hMgv t]
      have hq_mem : (bmdvoDesiredPos yMin yMax f τ, bmdvoDesiredVel dyMax f τ, τ) ∈ Kbox :=
        ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith [hMgp τ]),
          Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith [hMgv τ]),
          Ico_subset_Icc_self hτ⟩
      have hdist_pq :
          dist (shapeFst (stateShape (z t)), shapeSnd (stateShape (z t)), τ)
            (bmdvoDesiredPos yMin yMax f τ, bmdvoDesiredVel dyMax f τ, τ) < δ := by
        rw [Prod.dist_eq, Prod.dist_eq, hgp_sh, hgv_sh, dist_self]
        have hε_le_δ : ε₀ ≤ δ := (min_le_right 1 _).trans (min_le_left δ _)
        exact max_lt (hs1_diff.trans_le hε_le_δ) (max_lt (hs2_diff.trans_le hε_le_δ) hδ_pos)
      have huc_pq := huc _ hp_mem _ hq_mem hdist_pq
      rw [hgp_sh, hgv_sh, ← hk_eq, periodic_add_int_mul (hH_per _ _),
        periodic_add_int_mul (hH_per _ _)] at huc_pq
      simpa [Real.dist_eq] using huc_pq
    obtain ⟨k : ℕ, hk⟩ := exists_nat_gt (max T₀ 1 / (2 * Real.pi))
    let a_k : ℝ := (k : ℝ) * (2 * Real.pi) + Real.pi / 6
    let b_k : ℝ := (k : ℝ) * (2 * Real.pi) + Real.pi / 3
    have ha_gt : max T₀ 1 < a_k := by
      have h1 : max T₀ 1 < (k : ℝ) * (2 * Real.pi) := (div_lt_iff₀ Real.two_pi_pos).mp hk
      dsimp [a_k]; linarith [Real.pi_pos]
    have hab : a_k < b_k := by dsimp [a_k, b_k]; linarith [Real.pi_pos]
    let g_err : ℝ → ℝ := fun t ↦ shapeSnd (stateShape (z t)) 0 - bmdvoDesiredVel dyMax f t 0
    have hg_cont : ContinuousOn g_err (Icc a_k b_k) := by
      have ha_pos : 0 ≤ a_k := by dsimp [a_k]; positivity
      have hsub : Icc a_k b_k ⊆ Ici (0 : ℝ) := fun t ht ↦ ha_pos.trans ht.1
      exact (((coordCLM 0).continuous.comp
        (shapeSndCLM.continuous.comp stateShapeCLM.continuous)).comp_continuousOn
        (hz.1.mono hsub)).sub ((coordCLM 0).continuous.comp hgv_cont).continuousOn
    have hg_deriv : ∀ t ∈ Ioo a_k b_k, HasDerivAt g_err
        ((H (shapeFst (stateShape (z t)), shapeSnd (stateShape (z t)), t) -
          H (bmdvoDesiredPos yMin yMax f t, bmdvoDesiredVel dyMax f t, t)) +
          (bmdvoPrintedPsiT yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f t)
            (bmdvoDesiredVel dyMax f t) t 0 -
          bmdvoPsiT yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f t)
            (bmdvoDesiredVel dyMax f t) t 0)) t := fun t ht ↦ by
      have ht_pos : 0 < t := by
        have ha_pos : 0 < a_k := by dsimp [a_k]; positivity
        exact ha_pos.trans ht.1
      have hz_t : HasDerivAt z (bmdvoPrintedVectorField B K D 0 yMin yMax dyMax f (z t)) t :=
        (hz.2 t ht_pos.le).hasDerivAt (Ici_mem_nhds ht_pos)
      have hs2_t : HasDerivAt (fun u ↦ shapeSnd (stateShape (z u)) 0)
          (shapeSnd (stateShape
            (bmdvoPrintedVectorField B K D 0 yMin yMax dyMax f (z t))) 0) t :=
        (coordCLM 0).hasFDerivAt.comp_hasDerivAt t
          ((shapeSndCLM.comp stateShapeCLM).hasFDerivAt.comp_hasDerivAt t hz_t)
      have hgv_vec : HasDerivAt (bmdvoDesiredVel dyMax f) (bmdvoGa dyMax f t) t := by
        simpa using hasDerivAt_bmdvoDesiredVel (φ := fun u ↦ u) (φ' := fun _ ↦ 1)
          hdy hf2 hfQ (hasDerivAt_id t)
      have hgv_t : HasDerivAt (fun u ↦ bmdvoDesiredVel dyMax f u 0) (bmdvoGa dyMax f t 0) t := by
        simpa only [Function.comp_def, coordCLM_apply] using
          (coordCLM 0).hasFDerivAt.comp_hasDerivAt t hgv_vec
      refine (hs2_t.sub hgv_t).congr_deriv ?_
      have h1 : shapeSnd (stateShape
          (bmdvoPrintedVectorField B K D 0 yMin yMax dyMax f (z t))) 0 =
          H (shapeFst (stateShape (z t)), shapeSnd (stateShape (z t)), t) := by
        dsimp only [H]
        rw [bmdvoPrintedVectorField_def, stateShape_mkState, shapeSnd_mkShape,
          bmdvoErr1_def, bmdvoErr2_def, hph_eq t ht_pos.le]
      have h2 : bmdvoGa dyMax f t 0 =
          H (bmdvoDesiredPos yMin yMax f t, bmdvoDesiredVel dyMax f t, t) -
            (bmdvoPrintedPsiT yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f t)
              (bmdvoDesiredVel dyMax f t) t 0 -
            bmdvoPsiT yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f t)
              (bmdvoDesiredVel dyMax f t) t 0) := by
        have hsum := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
          (bmdvoPsiPhi_add_bmdvoPsiT_on_target hy hdy hf2 Real.two_pi_pos hf_per
            hf_pos_bd hstrict t)
        dsimp only [H]
        simp only [sub_self, h_target t, matMulVec_zero, PiLp.sub_apply, PiLp.add_apply,
          PiLp.zero_apply] at hsum ⊢
        linarith
      rw [h1, h2]; ring
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g_err _ hab hg_cont hg_deriv
    have hc_ge : max T₀ 0 ≤ c :=
      (max_le_max_left T₀ zero_le_one).trans (ha_gt.le.trans hc_mem.1.le)
    have herr_c := herr_small c hc_ge
    let θ : ℝ := c - (k : ℝ) * (2 * Real.pi)
    have hc_shift : c = θ + (k : ℝ) * (2 * Real.pi) := by dsimp [θ]; ring
    have hθ_mem : θ ∈ Icc (Real.pi / 6) (Real.pi / 3) := by
      dsimp [θ, a_k, b_k] at hc_mem ⊢
      exact ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
    have hgap_c :
        bmdvoPrintedPsiT yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f c)
          (bmdvoDesiredVel dyMax f c) c 0 -
        bmdvoPsiT yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f c)
          (bmdvoDesiredVel dyMax f c) c 0 ≤ -(1 / 32 : ℝ) := by
      have hsh_gp : bmdvoDesiredPos yMin yMax f c = bmdvoDesiredPos yMin yMax f θ := by
        rw [hc_shift]; exact periodic_add_int_mul (periodic_bmdvoDesiredPos yMin yMax hf_per) θ k
      have hsh_gv : bmdvoDesiredVel dyMax f c = bmdvoDesiredVel dyMax f θ := by
        rw [hc_shift]; exact periodic_add_int_mul (periodic_bmdvoDesiredVel dyMax hf_per) θ k
      have hsh_p : bmdvoPrintedPsiT yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f c)
          (bmdvoDesiredVel dyMax f c) c 0 =
          bmdvoPrintedPsiT yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f θ)
            (bmdvoDesiredVel dyMax f θ) θ 0 := by
        rw [hsh_gp, hsh_gv]; nth_rw 1 [hc_shift]
        exact congrArg (fun u ↦ u 0)
          (periodic_add_int_mul (periodic_bmdvoPrintedPsiT yMin yMax dyMax hf_per _ _) θ k)
      have hsh_t : bmdvoPsiT yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f c)
          (bmdvoDesiredVel dyMax f c) c 0 =
          bmdvoPsiT yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f θ)
            (bmdvoDesiredVel dyMax f θ) θ 0 := by
        have hsh_psi : bmdvoPsi yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f θ) c =
            bmdvoPsi yMin yMax dyMax f (bmdvoDesiredPos yMin yMax f θ) θ := by
          rw [hc_shift]
          exact periodic_add_int_mul (periodic_bmdvoPsi yMin yMax dyMax hf_per _) θ k
        rw [bmdvoPsiT_apply, bmdvoPsiT_apply, hsh_gp, hsh_gv, hsh_psi]
      have hgp0 : Real.tanh (bmdvoDesiredPos yMin yMax f θ 0) = (1 / 2 : ℝ) * Real.sin θ := by
        rw [tanh_bmdvoDesiredPos hy hfQ θ 0]
        simp [f, e₀, bmdvoYAvg_apply, bmdvoDeltaY_apply, yMin, yMax]; ring
      have hgv0 : Real.tanh (bmdvoDesiredVel dyMax f θ 0) = (1 / 2 : ℝ) * Real.cos θ := by
        rw [tanh_bmdvoDesiredVel hdy hfQ θ 0, hderiv1]; simp [dyMax, e₀]
      have hδ0 : bmdvoDeltaY yMin yMax 0 = 1 := by
        simp [bmdvoDeltaY_apply, yMin, yMax, e₀]; norm_num
      have hdy0 : dyMax 0 = 1 := by simp [dyMax, e₀]
      rw [hsh_p, hsh_t, bmdvoPrintedPsiT_apply, bmdvoPsiT_apply, h_target θ, hδ0, hdy0, hgp0, hgv0]
      exact printed_psiT_gap_aux hθ_mem
    have hslope_le : (g_err b_k - g_err a_k) / (b_k - a_k) ≤ -(1 / 64 : ℝ) := by
      rw [← hc_eq]; linarith [(abs_lt.mp herr_c).2]
    have hba_pos : 0 < b_k - a_k := sub_pos.mpr hab
    have hba_val : b_k - a_k = Real.pi / 6 := by dsimp [a_k, b_k]; ring
    have hg_diff_le : g_err b_k - g_err a_k ≤ -(Real.pi / (64 * 6)) := by
      have h1 : g_err b_k - g_err a_k ≤ -(1 / 64 : ℝ) * (b_k - a_k) :=
        (div_le_iff₀ hba_pos).mp hslope_le
      rw [hba_val] at h1; linarith
    have hbd_end : ∀ t, T₀ ≤ t → 0 ≤ t → |g_err t| < ε₀ := fun t htT ht0 ↦ by
      have h1 := hT₀ t htT
      rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), hph_eq t ht0] at h1
      have h2 : |g_err t| ≤ ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f t‖ := by
        have hge : g_err t = shapeSnd (stateShape (z t) - bmdvoTarget yMin yMax dyMax f t) 0 := by
          dsimp only [g_err]
          rw [← shapeSnd_bmdvoTarget yMin yMax dyMax f t, ← PiLp.sub_apply, ← shapeSnd_sub_conv]
        rw [hge]
        exact (abs_coord_le_norm _ 0).trans (norm_shapeSnd_le _)
      exact h2.trans_lt h1
    have ha0 : 0 ≤ a_k := by dsimp [a_k]; positivity
    have hbd_a := hbd_end a_k ((le_max_left T₀ 1).trans ha_gt.le) ha0
    have hbd_b := hbd_end b_k ((le_max_left T₀ 1).trans (ha_gt.le.trans hab.le)) (ha0.trans hab.le)
    have hε₀_le : ε₀ ≤ Real.pi / (64 * 24) := (min_le_right _ _).trans (min_le_right _ _)
    linarith [(abs_lt.mp hbd_a).2, (abs_lt.mp hbd_b).1]

end Erratum3Counterexample

section GlobalConvergenceAndOutput

/-- Theorem 3, Part 1: under Assumptions A3.1–A3.3 (with strict Eq. (17)),
every forward solution $\boldsymbol{z}(t) = [\boldsymbol{x}^\top(t), \varphi(t)]^\top$ of
`bmdvoVectorField` has uniformly bounded shape state $\boldsymbol{x}(t)$ on $[t_0, \infty)$ and
converges globally to the target graph $\boldsymbol{x}^*(\varphi(t))$ as $t \to \infty$. -/
theorem bmdvo_bounded_and_converges {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.PosDef) (hK : K.PosDef) (hD : D.PosDef)
    (hB_diag : B.IsDiag) (hK_diag : K.IsDiag) (hD_diag : D.IsDiag)
    (hSchur : (K * B⁻¹ * D - B).PosDef)
    (γ : ℝ) (hγ : 0 ≤ γ)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    {t₀ : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hz : IsForwardSolutionOn (bmdvoVectorField B K D γ yMin yMax dyMax f) z t₀) :
    (∃ R : ℝ, ∀ t ≥ t₀, ‖stateShape (z t)‖ ≤ R) ∧
      Tendsto (fun t ↦ ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖)
        atTop (𝓝 0) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  obtain ⟨hfQ, θ, _, hθ_lt, hpsi_bd, _, _, _⟩ :=
    psiDefinable_strict hy hdy hf2 hT hf_per hf_pos_bd hstrict
  have hgp_cont := (contDiff_bmdvoDesiredPos hy (hf.of_le (by decide)) hfQ).continuous
  have hgv_cont := (contDiff_bmdvoDesiredVel hdy hf2 hfQ).continuous
  have htarg_cont : Continuous (bmdvoTarget yMin yMax dyMax f) :=
    mkShapeCLM.continuous.comp (hgp_cont.prodMk hgv_cont)
  obtain ⟨Mt, hMt_nn, hMt⟩ := periodic_bounded_norm htarg_cont hT
    (periodic_bmdvoTarget yMin yMax dyMax hf_per)
  obtain ⟨m₁, _, hm₁, _, hbdV⟩ := lyapunovV3_quadratic_bounds hB hK hD hB_diag hK_diag hD_diag
    hSchur hy hdy hf2 hT hf_per hf_pos_bd hstrict
  obtain ⟨c₁, c₂, hc₁, hc₂, hbdErr⟩ :=
    lyapunovV3_err_quadratic_bounds hB hK hD hB_diag hK_diag hD_diag hSchur yMin yMax dyMax f
  have hanti := lyapunovV3_antitone_of_forward hB hB_diag hK_diag hD_diag hSchur hy hdy hγ
    hf2 hT hf_per hf_pos_bd hstrict hz
  have hV_le : ∀ t ≥ t₀,
      lyapunovV3 B K D yMin yMax dyMax f (z t) ≤
        lyapunovV3 B K D yMin yMax dyMax f (z t₀) :=
    fun t ht ↦ hanti le_rfl ht ht
  let M_diff : ℝ := Real.sqrt (max (lyapunovV3 B K D yMin yMax dyMax f (z t₀)) 0 / m₁)
  let R : ℝ := M_diff + Mt
  have hR_nn : 0 ≤ R := add_nonneg (Real.sqrt_nonneg _) hMt_nn
  have hshape_bd : ∀ t ≥ t₀, ‖stateShape (z t)‖ ≤ R := fun t ht ↦ by
    have hdiff_sq : ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ ^ 2 ≤
        max (lyapunovV3 B K D yMin yMax dyMax f (z t₀)) 0 / m₁ := by
      have h1 := (hbdV (z t)).1
      have h2 := (hV_le t ht).trans (le_max_left _ 0)
      rw [le_div_iff₀ hm₁]; linarith
    have hdiff : ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ ≤
        M_diff := by
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      exact hdiff_sq.trans_eq (Real.sq_sqrt (div_nonneg (le_max_right _ 0) hm₁.le)).symm
    calc ‖stateShape (z t)‖
        = ‖(stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))) +
            bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ := by abel_nf
      _ ≤ ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ +
            ‖bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ := norm_add_le _ _
      _ ≤ M_diff + Mt := add_le_add hdiff (hMt _)
  refine ⟨⟨R, hshape_bd⟩, ?_⟩
  by_cases hn : Nonempty (Fin n)
  · let M_u : ℝ := max R (Real.artanh θ)
    have hMu_bd : ∀ t ≥ t₀, ∀ i : Fin n,
        |shapeSnd (stateShape (z t)) i| ≤ M_u ∧
          |bmdvoPsi yMin yMax dyMax f (shapeFst (stateShape (z t))) (statePhase (z t)) i| ≤ M_u :=
      fun t ht i ↦ ⟨(abs_coord_le_norm _ i).trans ((norm_shapeSnd_le _).trans
          ((hshape_bd t ht).trans (le_max_left _ _))),
        (abs_artanh_le_artanh_of_abs_le (hpsi_bd _ _ i) hθ_lt).trans (le_max_right _ _)⟩
    let S_schur : Finset ℝ := Finset.univ.image (fun i : Fin n ↦ (K * B⁻¹ * D - B) i i)
    let S_dy : Finset ℝ := Finset.univ.image (fun i : Fin n ↦ dyMax i)
    let S_del : Finset ℝ := Finset.univ.image (fun i : Fin n ↦ bmdvoDeltaY yMin yMax i)
    have hS_ne : Finset.univ.Nonempty (α := Fin n) := Finset.univ_nonempty
    let α_schur : ℝ := S_schur.min' (Finset.image_nonempty.mpr hS_ne)
    let dyMin : ℝ := S_dy.min' (Finset.image_nonempty.mpr hS_ne)
    let δMax : ℝ := S_del.max' (Finset.image_nonempty.mpr hS_ne)
    obtain ⟨i₁, _, hi₁⟩ := Finset.mem_image.mp (Finset.min'_mem S_schur _)
    obtain ⟨i₂, _, hi₂⟩ := Finset.mem_image.mp (Finset.min'_mem S_dy _)
    obtain ⟨i₃, _, hi₃⟩ := Finset.mem_image.mp (Finset.max'_mem S_del _)
    have hα_pos : 0 < α_schur := by
      dsimp [α_schur]; rw [← hi₁]; exact diag_pos_of_posDef_conv hSchur i₁
    have hdyMin_pos : 0 < dyMin := by dsimp [dyMin]; rw [← hi₂]; exact hdy i₂
    have hδMax_pos : 0 < δMax := by dsimp [δMax]; rw [← hi₃]; exact bmdvoDeltaY_pos hy i₃
    let c_th : ℝ := α_schur * δMax⁻¹ * dyMin * (1 - Real.tanh M_u ^ 2)
    have hc_th_pos : 0 < c_th :=
      mul_pos (mul_pos (mul_pos hα_pos (inv_pos.mpr hδMax_pos)) hdyMin_pos)
        (one_sub_tanh_sq_pos_conv M_u)
    let c_diss : ℝ := min 1 c_th
    have hc_diss_pos : 0 < c_diss := lt_min zero_lt_one hc_th_pos
    have hKBD_isDiag : (K * B⁻¹ * D).IsDiag := by
      rw [hK_diag.diagonal_diag.symm, inv_eq_diagonal_of_isDiag_conv hB hB_diag,
        hD_diag.diagonal_diag.symm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      exact Matrix.isDiag_diagonal _
    have hV'_le : ∀ t ≥ t₀, lyapunovV3Deriv B K D γ yMin yMax dyMax f (z t) ≤
        -c_diss * ‖mkShape (matMulVec B (bmdvoErr1 yMin yMax f (z t)) +
          matMulVec K (bmdvoErr2 yMin yMax dyMax f (z t)))
          (bmdvoErr2 yMin yMax dyMax f (z t))‖ ^ 2 := fun t ht ↦ by
      rw [lyapunovV3Deriv_def, norm_sq_mkShape]
      dsimp only
      let s₁ := shapeFst (stateShape (z t))
      let s₂ := shapeSnd (stateShape (z t))
      let φ := statePhase (z t)
      let e₁ := bmdvoErr1 yMin yMax f (z t)
      let e₂ := bmdvoErr2 yMin yMax dyMax f (z t)
      let ψ := bmdvoPsi yMin yMax dyMax f s₁ φ
      let jS1Inv := bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) s₁
      have hj_isDiag : jS1Inv.IsDiag := bmdvoJacInvDiag_isDiag _ _
      have hdiag_mat : (B - K * B⁻¹ * D) * jS1Inv * diagVec dyMax =
          Matrix.diagonal (fun k ↦ (B - K * B⁻¹ * D) k k * jS1Inv k k * dyMax k) := by
        conv_lhs =>
          rw [(hB_diag.sub hKBD_isDiag).diagonal_diag.symm,
            hj_isDiag.diagonal_diag.symm, diagVec_def]
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        rfl
      have hterm1 :
          ⟪e₂, matMulVec ((B - K * B⁻¹ * D) * jS1Inv * diagVec dyMax)
            (vecTanh s₂ - vecTanh ψ)⟫ ≤ -c_th * ‖e₂‖ ^ 2 := by
        rw [inner_matMulVec_eq_dotProduct, dotProduct, PiLp.norm_sq_eq_of_L2,
          ← neg_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hmul_val : (((B - K * B⁻¹ * D) * jS1Inv * diagVec dyMax) *ᵥ
            (vecTanh s₂ - vecTanh ψ).ofLp) i =
            ((B - K * B⁻¹ * D) i i * jS1Inv i i * dyMax i) *
              (Real.tanh (s₂ i) - Real.tanh (ψ i)) := by
          rw [hdiag_mat, Matrix.mulVec_diagonal]; rfl
        rw [hmul_val]
        have hsub_eq : (B - K * B⁻¹ * D) i i = -((K * B⁻¹ * D - B) i i) := by simp
        have hα_le : α_schur ≤ (K * B⁻¹ * D - B) i i :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have hdy_le : dyMin ≤ dyMax i :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have hδ_le : bmdvoDeltaY yMin yMax i ≤ δMax :=
          Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have hj_ge : δMax⁻¹ ≤ jS1Inv i i := by
          dsimp [jS1Inv]
          rw [bmdvoJacInvDiag_apply, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
          have h1 : bmdvoDeltaY yMin yMax i * (1 - Real.tanh (s₁ i) ^ 2) ≤ δMax := by
            have hle1 : 1 - Real.tanh (s₁ i) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.tanh (s₁ i))]
            exact (mul_le_mul_of_nonneg_left hle1 (bmdvoDeltaY_pos hy i).le).trans
              (by simpa only [mul_one] using hδ_le)
          exact inv_anti₀ (mul_pos (bmdvoDeltaY_pos hy i) (one_sub_tanh_sq_pos_conv (s₁ i))) h1
        have hcoeff_ge : α_schur * δMax⁻¹ * dyMin ≤
            (K * B⁻¹ * D - B) i i * jS1Inv i i * dyMax i :=
          mul_le_mul (mul_le_mul hα_le hj_ge (inv_pos.mpr hδMax_pos).le
            (diag_pos_of_posDef_conv hSchur i).le) hdy_le hdyMin_pos.le
            (mul_nonneg (diag_pos_of_posDef_conv hSchur i).le
              ((inv_pos.mpr hδMax_pos).le.trans hj_ge))
        have htanh_ge := sub_mul_tanh_sub_ge_of_abs_le (hMu_bd t ht i).1 (hMu_bd t ht i).2
        have hprod_ge : c_th * (s₂ i - ψ i) ^ 2 ≤
            ((K * B⁻¹ * D - B) i i * jS1Inv i i * dyMax i) *
              ((s₂ i - ψ i) * (Real.tanh (s₂ i) - Real.tanh (ψ i))) := by
          dsimp [c_th]
          rw [mul_assoc (α_schur * δMax⁻¹ * dyMin) (1 - Real.tanh M_u ^ 2) _]
          exact mul_le_mul hcoeff_ge htanh_ge
            (mul_nonneg (one_sub_tanh_sq_pos_conv M_u).le (sq_nonneg _))
            ((mul_pos (mul_pos hα_pos (inv_pos.mpr hδMax_pos)) hdyMin_pos).le.trans hcoeff_ge)
        have he2_eq : e₂ i = s₂ i - ψ i := rfl
        have hnorm_sq : ‖e₂ i‖ ^ 2 = (s₂ i - ψ i) ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs, he2_eq]
        rw [hnorm_sq, hsub_eq, ← mul_assoc, he2_eq, mul_comm (s₂ i - ψ i) _, mul_assoc,
          neg_mul, neg_mul, neg_mul, neg_mul, neg_mul, neg_le_neg_iff]
        exact hprod_ge
      have hterm3 : 0 ≤ γ * bmdvoPhaseFeedback B K D yMin yMax dyMax f (z t) ^ 2 :=
        mul_nonneg hγ (sq_nonneg _)
      have hc1 : c_diss ≤ 1 := min_le_left _ _
      have hc2 : c_diss ≤ c_th := min_le_right _ _
      nlinarith [sq_nonneg ‖matMulVec B e₁ + matMulVec K e₂‖, sq_nonneg ‖e₂‖]
    let w : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)) := fun u ↦ z (t₀ + 1 + u)
    have hw_deriv : ∀ u ≥ (0 : ℝ),
        HasDerivAt w (bmdvoVectorField B K D γ yMin yMax dyMax f (w u)) u := fun u hu ↦ by
      have hzd : HasDerivAt z (bmdvoVectorField B K D γ yMin yMax dyMax f (w u))
          (t₀ + 1 + u) := (hz.2 (t₀ + 1 + u) (by linarith)).hasDerivAt (Ici_mem_nhds (by linarith))
      have hshift : HasDerivAt (fun r : ℝ ↦ t₀ + 1 + r) (1 : ℝ) u := by
        simpa using (hasDerivAt_id u).const_add (t₀ + 1)
      exact (hzd.scomp u hshift).congr_deriv (one_smul ℝ _)
    let err1Rate : EuclideanSpace ℝ (Fin (2 * n + 1)) → EuclideanSpace ℝ (Fin n) := fun z' ↦
      matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (shapeFst (stateShape z')) * diagVec dyMax)
        (vecTanh (shapeSnd (stateShape z')) -
          vecTanh (bmdvoPsi yMin yMax dyMax f (shapeFst (stateShape z')) (statePhase z'))) -
        (γ * bmdvoPhaseFeedback B K D yMin yMax dyMax f z') •
          matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax)
            (bmdvoDesiredPos yMin yMax f (statePhase z')))
            (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f (statePhase z'))))
    let err2Rate : EuclideanSpace ℝ (Fin (2 * n + 1)) → EuclideanSpace ℝ (Fin n) := fun z' ↦
      -matMulVec B (bmdvoErr1 yMin yMax f z') -
        matMulVec K (bmdvoErr2 yMin yMax dyMax f z') -
        matMulVec (B⁻¹ * D *
          bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (shapeFst (stateShape z')) * diagVec dyMax)
          (vecTanh (shapeSnd (stateShape z')) -
            vecTanh (bmdvoPsi yMin yMax dyMax f (shapeFst (stateShape z')) (statePhase z'))) -
        (γ * bmdvoPhaseFeedback B K D yMin yMax dyMax f z') •
          bmdvoPsiPhi yMin yMax dyMax f (shapeFst (stateShape z')) (statePhase z')
    let u_bar : ℝ → EuclideanSpace ℝ (Fin (2 * n)) := fun r ↦
      mkShape (matMulVec B (bmdvoErr1 yMin yMax f (w r)) +
        matMulVec K (bmdvoErr2 yMin yMax dyMax f (w r)))
        (bmdvoErr2 yMin yMax dyMax f (w r))
    let u_bar' : EuclideanSpace ℝ (Fin (2 * n + 1)) → EuclideanSpace ℝ (Fin (2 * n)) := fun z' ↦
      mkShape (matMulVec B (err1Rate z') + matMulVec K (err2Rate z')) (err2Rate z')
    have hu_deriv : ∀ r ≥ (0 : ℝ), HasDerivAt u_bar (u_bar' (w r)) r := fun r hr ↦ by
      obtain ⟨he1, he2⟩ := hasDerivWithinAt_bmdvo_errors B K D γ hy hdy hf2 hT hf_per
        hf_pos_bd hstrict (s := univ) (hw_deriv r hr).hasDerivWithinAt
      have he1' : HasDerivAt (fun u ↦ bmdvoErr1 yMin yMax f (w u)) (err1Rate (w r)) r :=
        hasDerivWithinAt_univ.mp he1
      have he2' : HasDerivAt (fun u ↦ bmdvoErr2 yMin yMax dyMax f (w u)) (err2Rate (w r)) r :=
        hasDerivWithinAt_univ.mp he2
      have hB_d : HasDerivAt (fun u ↦ matMulVec B (bmdvoErr1 yMin yMax f (w u)))
          (matMulVec B (err1Rate (w r))) r :=
        (matMulVecCLM B).hasFDerivAt.comp_hasDerivAt r he1'
      have hK_d : HasDerivAt (fun u ↦ matMulVec K (bmdvoErr2 yMin yMax dyMax f (w u)))
          (matMulVec K (err2Rate (w r))) r :=
        (matMulVecCLM K).hasFDerivAt.comp_hasDerivAt r he2'
      exact hasDerivAt_mkShape
        (s₁' := fun u ↦ matMulVec B (err1Rate (w u)) + matMulVec K (err2Rate (w u)))
        (s₂' := fun u ↦ err2Rate (w u)) (hB_d.add hK_d) he2'
    have hs1_c : Continuous (fun z' : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        shapeFst (stateShape z')) := shapeFstCLM.continuous.comp stateShapeCLM.continuous
    have hs2_c : Continuous (fun z' : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        shapeSnd (stateShape z')) := shapeSndCLM.continuous.comp stateShapeCLM.continuous
    have hph_c : Continuous (statePhase (n := n)) := statePhaseCLM.continuous
    have hgp_c := hgp_cont.comp hph_c
    have hgv_c := hgv_cont.comp hph_c
    have hpsi_c := (contDiff_bmdvoPsi hy hdy hf2 hT hf_per hf_pos_bd hstrict).continuous.comp
      (hs1_c.prodMk hph_c)
    have hpsiPhi_c :=
      (contDiff_bmdvoPsiPhi hy hdy hf hT hf_per hf_pos_bd hstrict).continuous.comp
        (hs1_c.prodMk hph_c)
    have hfb_c :=
      (contDiff_bmdvoPhaseFeedback B K D hy hdy hf hT hf_per hf_pos_bd hstrict).continuous
    have he1_c : Continuous (bmdvoErr1 yMin yMax f) := hs1_c.sub hgp_c
    have he2_c : Continuous (bmdvoErr2 yMin yMax dyMax f) := hs2_c.sub hpsi_c
    have hu'_cont : Continuous u_bar' := by
      have hflux1_c : Continuous (fun z' : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
          matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (shapeFst (stateShape z')) *
            diagVec dyMax)
            (vecTanh (shapeSnd (stateShape z')) -
              vecTanh (bmdvoPsi yMin yMax dyMax f
                (shapeFst (stateShape z')) (statePhase z')))) := by
        simpa only [Matrix.one_mul] using
          continuous_bmdvoFluxDiff (1 : Matrix (Fin n) (Fin n) ℝ) hy hs1_c hs2_c hpsi_c
      have hgp'_c : Continuous (fun z' : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
          matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax)
            (bmdvoDesiredPos yMin yMax f (statePhase z')))
            (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f (statePhase z'))))) :=
        continuous_jacInvDiag_mulVec (bmdvoDeltaY_pos hy) hgp_c
          ((matMulVecCLM (diagVec dyMax)).continuous.comp
            (lipschitzWith_vecTanh.continuous.comp hgv_c))
      have hBD_c := continuous_bmdvoFluxDiff (B⁻¹ * D) hy hs1_c hs2_c hpsi_c
      have herr1_c : Continuous err1Rate :=
        hflux1_c.sub ((continuous_const.mul hfb_c).smul hgp'_c)
      have herr2_c : Continuous err2Rate :=
        (((((matMulVecCLM B).continuous.comp he1_c).neg.sub
          ((matMulVecCLM K).continuous.comp he2_c)).sub hBD_c).sub
          ((continuous_const.mul hfb_c).smul hpsiPhi_c))
      exact mkShapeCLM.continuous.comp
        ((((matMulVecCLM B).continuous.comp herr1_c).add
          ((matMulVecCLM K).continuous.comp herr2_c)).prodMk herr2_c)
    have hu'_per : ∀ (x : EuclideanSpace ℝ (Fin (2 * n))),
        Function.Periodic (fun φ ↦ u_bar' (mkState x φ)) T := fun x φ ↦ by
      have hgp_p := periodic_bmdvoDesiredPos yMin yMax hf_per φ
      have hgv_p := periodic_bmdvoDesiredVel dyMax hf_per φ
      have hpsi_p := periodic_bmdvoPsi yMin yMax dyMax hf_per (shapeFst x) φ
      have hpsiPhi_p := periodic_bmdvoPsiPhi yMin yMax dyMax hf_per (shapeFst x) φ
      have he1_p : bmdvoErr1 yMin yMax f (mkState x (φ + T)) =
          bmdvoErr1 yMin yMax f (mkState x φ) := by simp [bmdvoErr1_mkState, hgp_p]
      have he2_p : bmdvoErr2 yMin yMax dyMax f (mkState x (φ + T)) =
          bmdvoErr2 yMin yMax dyMax f (mkState x φ) := by simp [bmdvoErr2_mkState, hpsi_p]
      have hfb_p : bmdvoPhaseFeedback B K D yMin yMax dyMax f (mkState x (φ + T)) =
          bmdvoPhaseFeedback B K D yMin yMax dyMax f (mkState x φ) := by
        simp only [bmdvoPhaseFeedback_def, stateShape_mkState, statePhase_mkState,
          he1_p, he2_p, hgp_p, hgv_p, hpsiPhi_p]
      have herr1_p : err1Rate (mkState x (φ + T)) = err1Rate (mkState x φ) := by
        dsimp [err1Rate]
        simp only [stateShape_mkState, statePhase_mkState, hpsi_p, hfb_p, hgp_p, hgv_p]
      have herr2_p : err2Rate (mkState x (φ + T)) = err2Rate (mkState x φ) := by
        dsimp [err2Rate]
        simp only [stateShape_mkState, statePhase_mkState, he1_p, he2_p, hpsi_p, hfb_p, hpsiPhi_p]
      dsimp [u_bar']; rw [herr1_p, herr2_p]
    let K_comp : Set (EuclideanSpace ℝ (Fin (2 * n + 1))) :=
      (fun p : EuclideanSpace ℝ (Fin (2 * n)) × ℝ ↦ mkState p.1 p.2) ''
        (Metric.closedBall 0 R ×ˢ Icc 0 T)
    have hK_comp : IsCompact K_comp :=
      ((isCompact_closedBall 0 R).prod isCompact_Icc).image mkStateCLM.continuous
    obtain ⟨M_u', hM_u'⟩ := hK_comp.exists_bound_of_continuousOn hu'_cont.continuousOn
    have hu'_bd : ∀ r ≥ (0 : ℝ), ‖u_bar' (w r)‖ ≤ M_u' := fun r hr ↦ by
      obtain ⟨τ, hτ, k, hk_eq⟩ := exists_shift_mem_Ico hT (statePhase (w r))
      have heq_u : u_bar' (w r) = u_bar' (mkState (stateShape (w r)) τ) := by
        rw [← hk_eq]; nth_rw 1 [← mkState_stateShape_statePhase (w r)]
        exact (periodic_add_int_mul (hu'_per (stateShape (w r))) _ k).symm
      rw [heq_u]
      refine hM_u' _ ⟨(stateShape (w r), τ), ⟨Metric.mem_closedBall.mpr ?_, Ico_subset_Icc_self hτ⟩,
        rfl⟩
      rw [dist_zero_right]
      exact hshape_bd (t₀ + 1 + r) (by linarith)
    have hu_uc : UniformContinuousOn u_bar (Ici (0 : ℝ)) :=
      uniformContinuousOn_of_norm_hasDerivAt_le hu_deriv hu'_bd
    have hV_deriv_u : ∀ r ≥ (0 : ℝ),
        HasDerivAt (fun s ↦ lyapunovV3 B K D yMin yMax dyMax f (w s))
          (lyapunovV3Deriv B K D γ yMin yMax dyMax f (w r)) r := fun r hr ↦
      hasDerivWithinAt_univ.mp (hasDerivWithinAt_lyapunovV3 B K D hB hB_diag hK_diag hD_diag
        γ hy hdy hf2 hT hf_per hf_pos_bd hstrict (hw_deriv r hr).hasDerivWithinAt)
    have hV'_cont : ContinuousOn (fun r ↦ lyapunovV3Deriv B K D γ yMin yMax dyMax f (w r))
        (Ici (0 : ℝ)) := by
      have hw_cont : ContinuousOn w (Ici (0 : ℝ)) :=
        fun r hr ↦ (hw_deriv r hr).continuousAt.continuousWithinAt
      have hmat_c := continuous_bmdvoFluxDiff (B - K * B⁻¹ * D) hy hs1_c hs2_c hpsi_c
      have hV'z_cont : Continuous (lyapunovV3Deriv B K D γ yMin yMax dyMax f) := by
        have heq : lyapunovV3Deriv B K D γ yMin yMax dyMax f = fun z' ↦
            ⟪bmdvoErr2 yMin yMax dyMax f z',
              matMulVec ((B - K * B⁻¹ * D) *
                bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (shapeFst (stateShape z')) *
                diagVec dyMax)
                (vecTanh (shapeSnd (stateShape z')) -
                  vecTanh (bmdvoPsi yMin yMax dyMax f
                    (shapeFst (stateShape z')) (statePhase z')))⟫ -
              ‖matMulVec B (bmdvoErr1 yMin yMax f z') +
                matMulVec K (bmdvoErr2 yMin yMax dyMax f z')‖ ^ 2 -
              γ * bmdvoPhaseFeedback B K D yMin yMax dyMax f z' ^ 2 := by
          ext z'; exact lyapunovV3Deriv_def B K D γ yMin yMax dyMax f z'
        rw [heq]
        exact ((he2_c.inner hmat_c).sub
          ((((matMulVecCLM B).continuous.comp he1_c).add
            ((matMulVecCLM K).continuous.comp he2_c)).norm.pow 2)).sub
          (continuous_const.mul (hfb_c.pow 2))
      exact hV'z_cont.comp_continuousOn hw_cont
    have hu_lim : Tendsto u_bar atTop (𝓝 0) :=
      tendsto_zero_of_hasDerivAt_le_neg_sq hc_diss_pos
        (fun r _ ↦ lyapunovV3_nonneg hB hK hD hB_diag hK_diag hD_diag hSchur
          yMin yMax dyMax f (w r))
        hV_deriv_u hV'_cont (fun r hr ↦ hV'_le (t₀ + 1 + r) (by linarith)) hu_uc
    have he2_lim : Tendsto (fun r ↦ bmdvoErr2 yMin yMax dyMax f (w r)) atTop (𝓝 0) := by
      have h := (shapeSndCLM.continuous.tendsto 0).comp hu_lim
      rw [map_zero] at h
      simpa [u_bar, Function.comp_def] using h
    have hBe1_lim : Tendsto (fun r ↦ matMulVec B (bmdvoErr1 yMin yMax f (w r))) atTop (𝓝 0) := by
      have hsum : Tendsto (fun r ↦ matMulVec B (bmdvoErr1 yMin yMax f (w r)) +
          matMulVec K (bmdvoErr2 yMin yMax dyMax f (w r))) atTop (𝓝 0) := by
        have h := (shapeFstCLM.continuous.tendsto 0).comp hu_lim
        rw [map_zero] at h
        simpa [u_bar, Function.comp_def] using h
      have hK_lim : Tendsto (fun r ↦ matMulVec K (bmdvoErr2 yMin yMax dyMax f (w r)))
          atTop (𝓝 0) := by
        have h := (matMulVecCLM K).continuous.tendsto 0 |>.comp he2_lim
        rw [map_zero] at h
        simpa [Function.comp_def] using h
      simpa using hsum.sub hK_lim
    obtain ⟨cB₁, _, hcB₁, _, hbdB⟩ := exists_pos_quadratic_bounds hB
    have he1_lim : Tendsto (fun r ↦ bmdvoErr1 yMin yMax f (w r)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm_lim : Tendsto (fun r ↦ ‖matMulVec B (bmdvoErr1 yMin yMax f (w r))‖)
          atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp hBe1_lim
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
        (by simpa using hnorm_lim.const_mul cB₁⁻¹)
      have hlo := (hbdB (bmdvoErr1 yMin yMax f (w r))).1
      have hcs := real_inner_le_norm (bmdvoErr1 yMin yMax f (w r))
        (matMulVec B (bmdvoErr1 yMin yMax f (w r)))
      have hle : cB₁ * ‖bmdvoErr1 yMin yMax f (w r)‖ ≤
          ‖matMulVec B (bmdvoErr1 yMin yMax f (w r))‖ := by
        by_cases h0 : ‖bmdvoErr1 yMin yMax f (w r)‖ = 0
        · simp [h0]
        · have hpos : 0 < ‖bmdvoErr1 yMin yMax f (w r)‖ :=
            lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          nlinarith
      rw [← div_eq_inv_mul, le_div_iff₀ hcB₁]; nlinarith
    have hw_diff_lim :
        Tendsto (fun r ↦ ‖stateShape (w r) - bmdvoTarget yMin yMax dyMax f (statePhase (w r))‖)
          atTop (𝓝 0) := by
      have hsq_lim : Tendsto (fun r ↦
          ‖stateShape (w r) - bmdvoTarget yMin yMax dyMax f (statePhase (w r))‖ ^ 2)
          atTop (𝓝 0) := by
        have h1 := (tendsto_zero_iff_norm_tendsto_zero.mp he1_lim).pow 2
        have h2 := (tendsto_zero_iff_norm_tendsto_zero.mp he2_lim).pow 2
        have herr_lim : Tendsto (fun r ↦ c₂ * (‖bmdvoErr1 yMin yMax f (w r)‖ ^ 2 +
            ‖bmdvoErr2 yMin yMax dyMax f (w r)‖ ^ 2)) atTop (𝓝 0) := by
          simpa using (h1.add h2).const_mul c₂
        refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun r ↦ ?_)
          (by simpa using herr_lim.const_mul m₁⁻¹)
        have hlo := (hbdV (w r)).1
        have hhi := (hbdErr (w r)).2
        rw [← div_eq_inv_mul, le_div_iff₀ hm₁]
        linarith
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
        (by simpa only [Real.sqrt_zero] using hsq_lim.sqrt)
      rw [Real.sqrt_sq (norm_nonneg _)]
    have hshift_back :
        (fun t ↦ ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖) =
        (fun r ↦ ‖stateShape (w r) - bmdvoTarget yMin yMax dyMax f (statePhase (w r))‖) ∘
          (fun t ↦ t - (t₀ + 1)) := by
      ext t; simp [w, add_sub_cancel]
    rw [hshift_back]
    exact hw_diff_lim.comp (tendsto_atTop_add_const_right atTop (-(t₀ + 1)) tendsto_id)
  · rw [not_nonempty_iff] at hn
    have hzero : ∀ t,
        ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ = 0 := fun t ↦ by
      have heq : stateShape (z t) = bmdvoTarget yMin yMax dyMax f (statePhase (z t)) := by
        apply shape_ext <;> ext i <;> exact (hn.false i).elim
      simp [heq]
    simp_rw [hzero]
    exact tendsto_const_nhds

/-- Theorem 3, Part 2: when $\gamma = 0$, the reference trajectory
$[\boldsymbol{x}^{*\top}(t + \varphi_0), t + \varphi_0]^\top$ is Lyapunov stable in full state
space $\mathbb{R}^{2n+1}$, and every forward solution converges globally to its phase-matched
reference trajectory. -/
theorem bmdvo_as_of_gamma_zero {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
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
    (φ₀ : ℝ) :
    IsTrajStable (bmdvoVectorField B K D 0 yMin yMax dyMax f)
      (fun t ↦ mkState (bmdvoTarget yMin yMax dyMax f (t + φ₀)) (t + φ₀)) ∧
      (∀ t₀ ≥ (0 : ℝ), ∀ z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)),
        IsForwardSolutionOn (bmdvoVectorField B K D 0 yMin yMax dyMax f) z t₀ →
          statePhase (z t₀) = t₀ + φ₀ →
          Tendsto (fun t ↦ ‖z t - mkState (bmdvoTarget yMin yMax dyMax f (t + φ₀)) (t + φ₀)‖)
            atTop (𝓝 0)) ∧
      (∀ t₀ ≥ (0 : ℝ), ∀ z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)),
        IsForwardSolutionOn (bmdvoVectorField B K D 0 yMin yMax dyMax f) z t₀ →
          Tendsto (fun t ↦
            ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (t + (statePhase (z t₀) - t₀))‖)
            atTop (𝓝 0)) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  obtain ⟨hfQ, _⟩ := psiDefinable_strict hy hdy hf2 hT hf_per hf_pos_bd hstrict
  obtain ⟨L_q, hL_q_nn, hq_lip⟩ := norm_bmdvoTarget_sub_le hy hdy hf hT hf_per hfQ
  obtain ⟨m₁, m₂, hm₁, hm₂, hbdV⟩ := lyapunovV3_quadratic_bounds hB hK hD hB_diag hK_diag hD_diag
    hSchur hy hdy hf2 hT hf_per hf_pos_bd hstrict
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε t₀ _
    let C : ℝ := Real.sqrt (m₂ / m₁) * (1 + L_q) + L_q + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨ε / C, div_pos hε hC_pos, fun z hz hinit t ht ↦ ?_⟩
    have hanti := lyapunovV3_antitone_of_forward hB hB_diag hK_diag hD_diag hSchur hy hdy le_rfl
      hf2 hT hf_per hf_pos_bd hstrict hz
    have hph_eq : statePhase (z t) - (t + φ₀) = statePhase (z t₀) - (t₀ + φ₀) := by
      rw [phase_eq_of_gamma_zero_bmdvo B K D yMin yMax dyMax f hz ht]; ring
    have hph_lt : |statePhase (z t₀) - (t₀ + φ₀)| < ε / C := by
      have hsub : statePhase (z t₀) - (t₀ + φ₀) =
          (z t₀ - mkState (bmdvoTarget yMin yMax dyMax f (t₀ + φ₀)) (t₀ + φ₀)) ⟨2 * n, by omega⟩ :=
        by simp [statePhase_def, mkState_def]
      rw [← Real.norm_eq_abs, hsub]
      exact (PiLp.norm_apply_le _ _).trans_lt hinit
    have hsh0_lt : ‖stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f (t₀ + φ₀)‖ < ε / C := by
      have hdecomp : z t₀ - mkState (bmdvoTarget yMin yMax dyMax f (t₀ + φ₀)) (t₀ + φ₀) =
          mkState (stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f (t₀ + φ₀))
            (statePhase (z t₀) - (t₀ + φ₀)) := by
        apply state_ext <;> simp [stateShape_sub_conv, statePhase_sub_conv]
      refine (le_of_sq_le_sq ?_ (norm_nonneg _)).trans_lt hinit
      rw [hdecomp, norm_sq_mkState]; nlinarith [sq_nonneg (statePhase (z t₀) - (t₀ + φ₀))]
    have hmatch0 : ‖stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f (statePhase (z t₀))‖ ≤
        (1 + L_q) * (ε / C) := by
      have htri := norm_add_le (stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f (t₀ + φ₀))
        (bmdvoTarget yMin yMax dyMax f (t₀ + φ₀) -
          bmdvoTarget yMin yMax dyMax f (statePhase (z t₀)))
      rw [sub_add_sub_cancel] at htri
      have hlip := hq_lip (t₀ + φ₀) (statePhase (z t₀))
      rw [abs_sub_comm] at hlip
      nlinarith [hsh0_lt.le, hph_lt.le, hL_q_nn]
    have hmatch_t : ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ ≤
        Real.sqrt (m₂ / m₁) * (1 + L_q) * (ε / C) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have hVt : lyapunovV3 B K D yMin yMax dyMax f (z t) ≤
          lyapunovV3 B K D yMin yMax dyMax f (z t₀) := hanti le_rfl ht ht
      have h1 := (hbdV (z t)).1; have h2 := (hbdV (z t₀)).2
      have hsq : ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ ^ 2 ≤
          (m₂ / m₁) * ‖stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f (statePhase (z t₀))‖ ^ 2 :=
        by rw [div_mul_eq_mul_div, le_div_iff₀ hm₁]; linarith
      have hsq0 := pow_le_pow_left₀ (norm_nonneg _) hmatch0 2
      calc ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ ^ 2
          ≤ (m₂ / m₁) * ((1 + L_q) * (ε / C)) ^ 2 :=
            hsq.trans (mul_le_mul_of_nonneg_left hsq0 (div_pos hm₂ hm₁).le)
        _ = (Real.sqrt (m₂ / m₁) * (1 + L_q) * (ε / C)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_pos hm₂ hm₁).le, mul_assoc]
    have hsh_t : ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (t + φ₀)‖ ≤
        (Real.sqrt (m₂ / m₁) * (1 + L_q) + L_q) * (ε / C) := by
      have htri := norm_add_le (stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t)))
        (bmdvoTarget yMin yMax dyMax f (statePhase (z t)) -
          bmdvoTarget yMin yMax dyMax f (t + φ₀))
      rw [sub_add_sub_cancel] at htri
      have hlip := hq_lip (statePhase (z t)) (t + φ₀)
      rw [hph_eq] at hlip
      nlinarith [hmatch_t, hph_lt.le, hL_q_nn]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    have hdecomp : z t - mkState (bmdvoTarget yMin yMax dyMax f (t + φ₀)) (t + φ₀) =
        mkState (stateShape (z t) - bmdvoTarget yMin yMax dyMax f (t + φ₀))
          (statePhase (z t) - (t + φ₀)) := by
      apply state_ext <;> simp [stateShape_sub_conv, statePhase_sub_conv]
    rw [hdecomp, norm_sq_mkState]
    have hA : ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (t + φ₀)‖ ≤ (C - 1) * (ε / C) := by
      dsimp [C]; linarith
    have hsqA := pow_le_pow_left₀ (norm_nonneg _) hA 2
    have hsqB : (statePhase (z t) - (t + φ₀)) ^ 2 ≤ (ε / C) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hph_eq ▸ hph_lt.le) 2
    have hC_gt : 1 < C := by
      have hpos : 0 < Real.sqrt (m₂ / m₁) * (1 + L_q) + L_q := by positivity
      dsimp [C]; linarith
    have hnum : ((C - 1) ^ 2 + 1) * (ε / C) ^ 2 < C ^ 2 * (ε / C) ^ 2 :=
      mul_lt_mul_of_pos_right (by nlinarith) (sq_pos_of_pos (div_pos hε hC_pos))
    have hEq : C ^ 2 * (ε / C) ^ 2 = ε ^ 2 := by field_simp [hC_pos.ne']
    nlinarith
  · intro t₀ _ z hz hph₀
    have hconv := (bmdvo_bounded_and_converges B K D hB hK hD hB_diag hK_diag hD_diag hSchur
      0 le_rfl hy hdy hf hT hf_per hf_pos_bd hstrict hz).2
    refine hconv.congr' (eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩)
    have hph : statePhase (z t) = t + φ₀ := by
      rw [phase_eq_of_gamma_zero_bmdvo B K D yMin yMax dyMax f hz ht, hph₀]; ring
    have heq : z t - mkState (bmdvoTarget yMin yMax dyMax f (t + φ₀)) (t + φ₀) =
        mkState (stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))) 0 := by
      apply state_ext <;> simp [stateShape_sub_conv, statePhase_sub_conv, hph]
    dsimp only; rw [heq]
    apply le_antisymm <;> refine le_of_sq_le_sq ?_ (norm_nonneg _) <;> simp [norm_sq_mkState]
  · intro t₀ _ z hz
    have hconv := (bmdvo_bounded_and_converges B K D hB hK hD hB_diag hK_diag hD_diag hSchur
      0 le_rfl hy hdy hf hT hf_per hf_pos_bd hstrict hz).2
    refine hconv.congr' (eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩)
    have hph : statePhase (z t) = t + (statePhase (z t₀) - t₀) := by
      rw [phase_eq_of_gamma_zero_bmdvo B K D yMin yMax dyMax f hz ht]; ring
    rw [hph]

/-- Theorem 3, Part 4: for all $\gamma \ge 0$ and all forward solutions of
`bmdvoVectorField`, the output pair $(\boldsymbol{y}(t), \dot{\boldsymbol{y}}(t))$ remains
strictly inside the constraint set $\mathcal{Q}$ for all $t \ge t_0$ and converges globally to
$(\boldsymbol{f}(\varphi(t)), \boldsymbol{f}^\prime(\varphi(t)))$. -/
theorem bmdvo_output_in_constraint_and_converges {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.PosDef) (hK : K.PosDef) (hD : D.PosDef)
    (hB_diag : B.IsDiag) (hK_diag : K.IsDiag) (hD_diag : D.IsDiag)
    (hSchur : (K * B⁻¹ * D - B).PosDef)
    (γ : ℝ) (hγ : 0 ≤ γ)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    {t₀ : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hz : IsForwardSolutionOn (bmdvoVectorField B K D γ yMin yMax dyMax f) z t₀) :
    let y : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun t ↦ bmdvoOutput yMin yMax (shapeFst (stateShape (z t)))
    let dy : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun t ↦ bmdvoOutputRate dyMax (shapeSnd (stateShape (z t)))
    IsForwardOutputInQ yMin yMax dyMax y dy t₀ ∧
      Tendsto (fun t ↦ ‖y t - f (statePhase (z t))‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ‖dy t - deriv f (statePhase (z t))‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦
        ‖mkShape (y t) (dy t) - mkShape (f (statePhase (z t))) (deriv f (statePhase (z t)))‖)
        atTop (𝓝 0) := by
  let y : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ bmdvoOutput yMin yMax (shapeFst (stateShape (z t)))
  let dy : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ bmdvoOutputRate dyMax (shapeSnd (stateShape (z t)))
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  obtain ⟨hfQ, _⟩ := psiDefinable_strict hy hdy hf2 hT hf_per hf_pos_bd hstrict
  have hconv := (bmdvo_bounded_and_converges B K D hB hK hD hB_diag hK_diag hD_diag hSchur
    γ hγ hy hdy hf hT hf_per hf_pos_bd hstrict hz).2
  have hinQ : IsForwardOutputInQ yMin yMax dyMax y dy t₀ := by
    refine ⟨fun t ht ↦ ?_, fun t ht ↦
      bmdvo_output_always_in_Q hy hdy (shapeFst (stateShape (z t))) (shapeSnd (stateShape (z t)))⟩
    have h := shapeFstCLM.hasFDerivAt.comp_hasDerivWithinAt t
      (stateShapeCLM.hasFDerivAt.comp_hasDerivWithinAt t (hz.2 t ht))
    have hs1 : HasDerivWithinAt (fun u ↦ shapeFst (stateShape (z u)))
        (matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (shapeFst (stateShape (z t))))
          (matMulVec (diagVec dyMax) (vecTanh (shapeSnd (stateShape (z t))))))
        (Ici t₀) t := by
      refine h.congr_deriv ?_
      simp only [stateShapeCLM_apply, shapeFstCLM_apply,
        stateShape_bmdvoVectorField, shapeFst_mkShape]
    exact hasDerivWithinAt_bmdvoOutput hy dyMax (s₂ := fun u ↦ shapeSnd (stateShape (z u))) hs1
  have hy_lim : Tendsto (fun t ↦ ‖y t - f (statePhase (z t))‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (by simpa using hconv.const_mul ‖matMulVecCLM (diagVec (bmdvoDeltaY yMin yMax))‖)
    dsimp only [y]
    rw [← bmdvoOutput_bmdvoDesiredPos hy hfQ (statePhase (z t))]
    have hsub : bmdvoOutput yMin yMax (shapeFst (stateShape (z t))) -
        bmdvoOutput yMin yMax (bmdvoDesiredPos yMin yMax f (statePhase (z t))) =
        matMulVec (diagVec (bmdvoDeltaY yMin yMax))
          (vecTanh (shapeFst (stateShape (z t))) -
            vecTanh (bmdvoDesiredPos yMin yMax f (statePhase (z t)))) := by
      rw [bmdvoOutput_def, bmdvoOutput_def, matMulVec_sub]; abel
    rw [hsub]
    refine (norm_diagVec_vecTanh_sub_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← shapeFst_bmdvoTarget yMin yMax dyMax f (statePhase (z t)), ← shapeFst_sub_conv]
    exact norm_shapeFst_le _
  have hdy_lim : Tendsto (fun t ↦ ‖dy t - deriv f (statePhase (z t))‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (by simpa using hconv.const_mul ‖matMulVecCLM (diagVec dyMax)‖)
    dsimp only [dy]
    rw [← bmdvoOutputRate_bmdvoDesiredVel hdy hfQ (statePhase (z t))]
    have hsub : bmdvoOutputRate dyMax (shapeSnd (stateShape (z t))) -
        bmdvoOutputRate dyMax (bmdvoDesiredVel dyMax f (statePhase (z t))) =
        matMulVec (diagVec dyMax)
          (vecTanh (shapeSnd (stateShape (z t))) -
            vecTanh (bmdvoDesiredVel dyMax f (statePhase (z t)))) := by
      rw [bmdvoOutputRate_def, bmdvoOutputRate_def, matMulVec_sub]
    rw [hsub]
    refine (norm_diagVec_vecTanh_sub_le _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← shapeSnd_bmdvoTarget yMin yMax dyMax f (statePhase (z t)), ← shapeSnd_sub_conv]
    exact norm_shapeSnd_le _
  have hcomb_lim : Tendsto (fun t ↦
      ‖mkShape (y t) (dy t) - mkShape (f (statePhase (z t))) (deriv f (statePhase (z t)))‖)
      atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun t ↦
        ‖mkShape (y t) (dy t) - mkShape (f (statePhase (z t))) (deriv f (statePhase (z t)))‖ ^ 2)
        atTop (𝓝 0) := by
      have heq : (fun t ↦
            ‖mkShape (y t) (dy t) -
              mkShape (f (statePhase (z t))) (deriv f (statePhase (z t)))‖ ^ 2) =
          fun t ↦ ‖y t - f (statePhase (z t))‖ ^ 2 +
            ‖dy t - deriv f (statePhase (z t))‖ ^ 2 := by
        ext t
        have hsh : mkShape (y t) (dy t) -
            mkShape (f (statePhase (z t))) (deriv f (statePhase (z t))) =
            mkShape (y t - f (statePhase (z t))) (dy t - deriv f (statePhase (z t))) := by
          apply shape_ext <;> simp [shapeFst_sub_conv, shapeSnd_sub_conv]
        rw [hsh, norm_sq_mkShape]
      rw [heq]
      simpa using (hy_lim.pow 2).add (hdy_lim.pow 2)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (by simpa only [Real.sqrt_zero] using hsq_lim.sqrt)
    rw [Real.sqrt_sq (norm_nonneg _)]
  exact ⟨hinQ, hy_lim, hdy_lim, hcomb_lim⟩

/-- Theorem 3, Part 4 ($\gamma = 0$): when $\gamma = 0$, the output pair
$(\boldsymbol{y}(t), \dot{\boldsymbol{y}}(t))$ remains strictly inside $\mathcal{Q}$ and converges
globally to $(\boldsymbol{f}(t + (\varphi(t_0) - t_0)), \boldsymbol{f}^\prime(t +
(\varphi(t_0) - t_0)))$ (in particular, to $(\boldsymbol{f}(t + \varphi_0),
\boldsymbol{f}^\prime(t + \varphi_0))$ when $\varphi(t_0) = t_0 + \varphi_0$). -/
theorem bmdvo_output_converges_of_gamma_zero {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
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
    {t₀ : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hz : IsForwardSolutionOn (bmdvoVectorField B K D 0 yMin yMax dyMax f) z t₀) :
    let y : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun t ↦ bmdvoOutput yMin yMax (shapeFst (stateShape (z t)))
    let dy : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun t ↦ bmdvoOutputRate dyMax (shapeSnd (stateShape (z t)))
    IsForwardOutputInQ yMin yMax dyMax y dy t₀ ∧
      Tendsto (fun t ↦ ‖y t - f (t + (statePhase (z t₀) - t₀))‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ‖dy t - deriv f (t + (statePhase (z t₀) - t₀))‖) atTop (𝓝 0) ∧
      ∀ φ₀ : ℝ, statePhase (z t₀) = t₀ + φ₀ →
        Tendsto (fun t ↦ ‖y t - f (t + φ₀)‖) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ ‖dy t - deriv f (t + φ₀)‖) atTop (𝓝 0) := by
  obtain ⟨hinQ, hy_lim, hdy_lim, _⟩ := bmdvo_output_in_constraint_and_converges
    B K D hB hK hD hB_diag hK_diag hD_diag hSchur 0 le_rfl hy hdy hf hT hf_per
    hf_pos_bd hstrict hz
  have hph_shift : ∀ t ≥ t₀, statePhase (z t) = t + (statePhase (z t₀) - t₀) := fun t ht ↦ by
    rw [phase_eq_of_gamma_zero_bmdvo B K D yMin yMax dyMax f hz ht]; ring
  have hy_sh : Tendsto (fun t ↦
      ‖bmdvoOutput yMin yMax (shapeFst (stateShape (z t))) -
        f (t + (statePhase (z t₀) - t₀))‖) atTop (𝓝 0) :=
    hy_lim.congr' (eventually_atTop.mpr ⟨t₀, fun t ht ↦ by dsimp only; rw [hph_shift t ht]⟩)
  have hdy_sh : Tendsto (fun t ↦
      ‖bmdvoOutputRate dyMax (shapeSnd (stateShape (z t))) -
        deriv f (t + (statePhase (z t₀) - t₀))‖) atTop (𝓝 0) :=
    hdy_lim.congr' (eventually_atTop.mpr ⟨t₀, fun t ht ↦ by dsimp only; rw [hph_shift t ht]⟩)
  refine ⟨hinQ, hy_sh, hdy_sh, fun φ₀ hph₀ ↦ ?_⟩
  have hdiff : statePhase (z t₀) - t₀ = φ₀ := by linarith
  dsimp only
  rw [hdiff] at hy_sh hdy_sh
  exact ⟨hy_sh, hdy_sh⟩

end GlobalConvergenceAndOutput

end Papers.arxiv_2204_07766

end
