module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Venus Pasandi, Hamid Sadeghian, Mehdi Keshmiri, and Daniele Pucci, "An Integrated Programmable
CPG with Bounded Output", arXiv:2204.07766 (v1), https://arxiv.org/abs/2204.07766 (DOI:
10.1109/TAC.2022.3166715). Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2204_07766.ProgrammableOscillatorBasin

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Programmable Oscillator High-Gain Limit Cycle (`arXiv:2204.07766v1`, Section 5 & Appendix A.3)

This module completes the sharp repair of `thm:stabilityOfProgrammableOscillator` Part 3 by proving
exponential $O(\gamma)$ phase-error contraction and uniform high-gain shape-space orbital stability
on the regular projection basin.

## Main declarations

* `programmableOscillator_highGain_phaseLocking_and_os`: exponential phase-error contraction at rate
  $O(\gamma)$ and uniform high-gain orbital stability on the regular projection basin.

## Source correspondence

* Section 5 ( Part 3) & Appendix A.3:
  `programmableOscillator_highGain_phaseLocking_and_os`.

## Formalization Notes

See `README.md#formalization-notes` (Erratum 1).
-/

@[expose] public section

namespace Papers.arxiv_2204_07766

open Filter MeasureTheory Set Topology
open scoped Matrix NNReal RealInnerProductSpace

private lemma shapeFst_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    shapeFst (x - y) = shapeFst x - shapeFst y :=
  shapeFstCLM.map_sub x y

private lemma shapeSnd_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    shapeSnd (x - y) = shapeSnd x - shapeSnd y :=
  shapeSndCLM.map_sub x y

private lemma norm_matMulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖matMulVec A x‖ ≤ ‖matMulVecCLM A‖ * ‖x‖ :=
  (matMulVecCLM A).le_opNorm x

private lemma norm_shapeFst_le {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) :
    ‖shapeFst x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  conv_rhs => rw [← mkShape_shapeFst_shapeSnd x, norm_sq_mkShape]
  exact le_add_of_nonneg_right (sq_nonneg ‖shapeSnd x‖)

private lemma norm_shapeSnd_le {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 * n))) :
    ‖shapeSnd x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  conv_rhs => rw [← mkShape_shapeFst_shapeSnd x, norm_sq_mkShape]
  exact le_add_of_nonneg_left (sq_nonneg ‖shapeFst x‖)

private lemma contDiff_deriv1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) : ContDiff ℝ 2 (deriv f) :=
  ((contDiff_succ_iff_deriv (n := 2)).mp hf).2.2

private lemma contDiff_deriv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) : ContDiff ℝ 1 (deriv (deriv f)) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp (contDiff_deriv1 hf)).2.2

private lemma continuous_deriv3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) : Continuous (deriv (deriv (deriv f))) :=
  contDiff_zero.mp ((contDiff_succ_iff_deriv (n := 0)).mp (contDiff_deriv2 hf)).2.2

private lemma hasDerivAt_f {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) (φ : ℝ) : HasDerivAt f (deriv f φ) φ :=
  ((hf.differentiable (by decide)) φ).hasDerivAt

private lemma hasDerivAt_deriv1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) (φ : ℝ) :
    HasDerivAt (deriv f) (deriv (deriv f) φ) φ :=
  (((contDiff_deriv1 hf).differentiable (by decide)) φ).hasDerivAt

private lemma hasDerivAt_deriv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) (φ : ℝ) :
    HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) φ) φ :=
  (((contDiff_deriv2 hf).differentiable (by decide)) φ).hasDerivAt

private lemma mul_le_div_of_le_div_mul_add_one (A B K x : ℝ)
    (hx : x ≤ B / (K * (A + 1))) (hA : 0 ≤ A) (hK : 0 < K) (hx0 : 0 ≤ x) :
    A * x ≤ B / K := by
  have hpos : 0 < K * (A + 1) := by positivity
  rw [le_div_iff₀ hpos] at hx
  rw [le_div_iff₀ hK]
  nlinarith only [hx, hA, hK, hx0]

private lemma mul_add_div_eq {a b c d e μ γ : ℝ} (hμ : μ ≠ 0) (hγ : γ ≠ 0) :
    μ * ((a / μ) * b + (c / μ) * d + e / (γ * μ)) = a * b + c * d + e / γ := by
  field_simp [hμ, hγ]

section ProgrammableOscillatorLimitCycle

private lemma mdvoDistPhi_sq_decay {n : ℕ}
    (B K : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosDef) (hK : K.PosDef)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {d₀ μ C_err : ℝ} (hμ : 0 < μ)
    (hbasin : ∀ z : EuclideanSpace ℝ (Fin (2 * n + 1)), lyapunovV1 K f z ≤ d₀ →
      μ ≤ mdvoDistPhiPhi K f z ∧
        |⟪mdvoVelErr f z, matMulVec K (deriv f (statePhase z)) -
          matMulVec Bᵀ (deriv (deriv f) (statePhase z)) +
          deriv (deriv (deriv f)) (statePhase z)⟫| ≤ C_err)
    {γ : ℝ} (hγ : 0 < γ) {t₀ : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hz : IsForwardSolutionOn (mdvoVectorField B K γ f) z t₀)
    (hVt₀ : lyapunovV1 K f (z t₀) ≤ d₀) {t : ℝ} (ht : t₀ ≤ t) :
    mdvoDistPhi K f (z t) ^ 2 ≤
      mdvoDistPhi K f (z t₀) ^ 2 * Real.exp (-γ * μ * (t - t₀)) + (C_err / μ) ^ 2 / γ ^ 2 := by
  have hanti := lyapunovV1_antitone_of_forward hB hK hγ.le hf hz
  have hV_le : ∀ s ≥ t₀, lyapunovV1 K f (z s) ≤ d₀ := fun s hs ↦
    (hanti le_rfl hs hs).trans hVt₀
  let V₂ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * mdvoDistPhi K f (z s) ^ 2
  let V₂' : ℝ → ℝ := fun s ↦
    mdvoDistPhi K f (z s) *
      (-(γ * mdvoDistPhiPhi K f (z s)) * mdvoDistPhi K f (z s) -
        ⟪mdvoVelErr f (z s), matMulVec K (deriv f (statePhase (z s))) -
          matMulVec Bᵀ (deriv (deriv f) (statePhase (z s))) +
          deriv (deriv (deriv f)) (statePhase (z s))⟫)
  have hV₂_cont : ContinuousOn V₂ (Ici t₀) := by
    have hph := statePhaseCLM.continuous.comp_continuousOn hz.1
    have hsh := stateShapeCLM.continuous.comp_continuousOn hz.1
    have hes :=
      (shapeFstCLM.continuous.comp_continuousOn hsh).sub (hf.continuous.comp_continuousOn hph)
    have heds :=
      (shapeSndCLM.continuous.comp_continuousOn hsh).sub
        ((contDiff_deriv1 hf).continuous.comp_continuousOn hph)
    have hfb := (ContinuousOn.inner (𝕜 := ℝ) hes ((matMulVecCLM K).continuous.comp_continuousOn
      ((contDiff_deriv1 hf).continuous.comp_continuousOn hph))).add
      (ContinuousOn.inner (𝕜 := ℝ) heds ((contDiff_deriv2 hf).continuous.comp_continuousOn hph))
    exact continuousOn_const.mul (hfb.neg.pow 2)
  have hV₂_deriv : ∀ s ∈ Ici t₀, HasDerivWithinAt V₂ (V₂' s) (Ici s) s := fun s hs ↦ by
    have hd := hasDerivWithinAt_mdvoDistPhi B K hK γ hf
      ((hz.2 s hs).mono (Ici_subset_Ici.mpr hs))
    have hsq : (fun u ↦ (1 / 2 : ℝ) * mdvoDistPhi K f (z u) ^ 2) =
        fun u ↦ (1 / 2 : ℝ) * (mdvoDistPhi K f (z u) * mdvoDistPhi K f (z u)) := by
      ext u; ring
    rw [show V₂ = fun u ↦ (1 / 2 : ℝ) * (mdvoDistPhi K f (z u) * mdvoDistPhi K f (z u)) from hsq]
    exact ((hd.mul hd).const_mul (1 / 2 : ℝ)).congr_deriv (by dsimp [V₂']; ring)
  have hV₂_le : ∀ s ∈ Ici t₀,
      V₂' s ≤ -(γ * μ) * V₂ s + C_err ^ 2 / (2 * γ * μ) := fun s hs ↦ by
    obtain ⟨hφφ, herr⟩ := hbasin (z s) (hV_le s hs)
    have h1 : -(γ * mdvoDistPhiPhi K f (z s)) * mdvoDistPhi K f (z s) ^ 2 ≤
        -(γ * μ) * mdvoDistPhi K f (z s) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hφφ hγ.le, sq_nonneg (mdvoDistPhi K f (z s))]
    have h2 : -(mdvoDistPhi K f (z s) *
        ⟪mdvoVelErr f (z s), matMulVec K (deriv f (statePhase (z s))) -
          matMulVec Bᵀ (deriv (deriv f) (statePhase (z s))) +
          deriv (deriv (deriv f)) (statePhase (z s))⟫) ≤
        (γ * μ / 2) * mdvoDistPhi K f (z s) ^ 2 + C_err ^ 2 / (2 * γ * μ) := by
      have habs : -(mdvoDistPhi K f (z s) *
          ⟪mdvoVelErr f (z s), matMulVec K (deriv f (statePhase (z s))) -
            matMulVec Bᵀ (deriv (deriv f) (statePhase (z s))) +
            deriv (deriv (deriv f)) (statePhase (z s))⟫) ≤
          |mdvoDistPhi K f (z s)| * C_err := by
        calc -(mdvoDistPhi K f (z s) * _) ≤ |mdvoDistPhi K f (z s) * _| := neg_le_abs _
          _ = |mdvoDistPhi K f (z s)| * |_| := abs_mul _ _
          _ ≤ |mdvoDistPhi K f (z s)| * C_err :=
              mul_le_mul_of_nonneg_left herr (abs_nonneg _)
      have hyoung : (Real.sqrt (γ * μ / 2) * |mdvoDistPhi K f (z s)| -
          C_err / (2 * Real.sqrt (γ * μ / 2))) ^ 2 ≥ 0 := sq_nonneg _
      have hsq_g : Real.sqrt (γ * μ / 2) ^ 2 = γ * μ / 2 := Real.sq_sqrt (by positivity)
      have hne_g : Real.sqrt (γ * μ / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hyoung2 : |mdvoDistPhi K f (z s)| * C_err ≤
          (γ * μ / 2) * mdvoDistPhi K f (z s) ^ 2 + C_err ^ 2 / (2 * γ * μ) := by
        have hexp : (Real.sqrt (γ * μ / 2) * |mdvoDistPhi K f (z s)| -
            C_err / (2 * Real.sqrt (γ * μ / 2))) ^ 2 =
            (γ * μ / 2) * mdvoDistPhi K f (z s) ^ 2 - |mdvoDistPhi K f (z s)| * C_err +
            C_err ^ 2 / (2 * γ * μ) := by
          rw [sub_sq, mul_pow, hsq_g, sq_abs, div_pow, mul_pow, hsq_g]
          field_simp [hne_g]
        linarith
      linarith
    dsimp [V₂', V₂]
    nlinarith
  have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le (by positivity : 0 < γ * μ)
    hV₂_cont hV₂_deriv hV₂_le ht
  dsimp [V₂] at haff
  have hexp_le : 1 - Real.exp (-(γ * μ) * (t - t₀)) ≤ 1 := by
    linarith [Real.exp_pos (-(γ * μ) * (t - t₀))]
  have h3 : (C_err ^ 2 / (2 * γ * μ)) / (γ * μ) * (1 - Real.exp (-(γ * μ) * (t - t₀))) ≤
      (C_err ^ 2 / (2 * γ * μ)) / (γ * μ) := by
    simpa using mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have haff_le : (1 / 2 : ℝ) * mdvoDistPhi K f (z t) ^ 2 ≤
      (1 / 2 : ℝ) * mdvoDistPhi K f (z t₀) ^ 2 * Real.exp (-(γ * μ) * (t - t₀)) +
        (C_err ^ 2 / (2 * γ * μ)) / (γ * μ) := by
    linarith
  have h4 : 2 * ((C_err ^ 2 / (2 * γ * μ)) / (γ * μ)) = (C_err / μ) ^ 2 / γ ^ 2 := by
    field_simp [hγ.ne', hμ.ne']
  rw [show -(γ * μ) * (t - t₀) = -γ * μ * (t - t₀) by ring] at haff_le
  linarith

private lemma mdvoDistPhi_hasDerivAt_phase {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    (x : EuclideanSpace ℝ (Fin (2 * n))) (τ : ℝ) :
    HasDerivAt (fun r ↦ mdvoDistPhi K f (mkState x r))
      (mdvoDistPhiPhi K f (mkState x τ)) τ := by
  have hs_d : HasDerivAt (fun r ↦ mdvoShapeErr f (mkState x r)) (-deriv f τ) τ := by
    simpa [mdvoShapeErr_mkState] using (hasDerivAt_f hf τ).const_sub (shapeFst x)
  have hds_d : HasDerivAt (fun r ↦ mdvoVelErr f (mkState x r)) (-deriv (deriv f) τ) τ := by
    simpa [mdvoVelErr_mkState] using (hasDerivAt_deriv1 hf τ).const_sub (shapeSnd x)
  have hdf_d : HasDerivAt (fun r ↦ matMulVec K (deriv f r))
      (matMulVec K (deriv (deriv f) τ)) τ := by
    have h := (matMulVecCLM K).hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_deriv1 hf τ)
    simpa only [Function.comp_def, matMulVecCLM_apply] using h
  have hd2f_d : HasDerivAt (fun r ↦ deriv (deriv f) r) (deriv (deriv (deriv f)) τ) τ :=
    hasDerivAt_deriv2 hf τ
  have heq : (fun r ↦ mdvoDistPhi K f (mkState x r)) = fun r ↦
      -(⟪mdvoShapeErr f (mkState x r), matMulVec K (deriv f r)⟫ +
        ⟪mdvoVelErr f (mkState x r), deriv (deriv f) r⟫) := by
    ext r; rw [mdvoDistPhi_def, mdvoPhaseFeedback_def, statePhase_mkState]
  rw [heq]
  refine ((hs_d.inner ℝ hdf_d).add (hds_d.inner ℝ hd2f_d)).neg.congr_deriv ?_
  rw [inner_neg_left, inner_neg_left, real_inner_self_eq_norm_sq, mdvoDistPhiPhi_def,
    statePhase_mkState]
  ring

private lemma mdvoDistPhi_lipschitz_in_shape {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {Mdf Md2f : ℝ} (hMdf : ∀ r, ‖deriv f r‖ ≤ Mdf) (hMd2f : ∀ r, ‖deriv (deriv f) r‖ ≤ Md2f)
    (x₁ x₂ : EuclideanSpace ℝ (Fin (2 * n))) (φ : ℝ) :
    |mdvoDistPhi K f (mkState x₁ φ) - mdvoDistPhi K f (mkState x₂ φ)| ≤
      (‖matMulVecCLM K‖ * Mdf + Md2f) * ‖x₁ - x₂‖ := by
  rw [mdvoDistPhi_def, mdvoDistPhi_def, mdvoPhaseFeedback_def, mdvoPhaseFeedback_def,
    statePhase_mkState, statePhase_mkState, mdvoShapeErr_mkState, mdvoShapeErr_mkState,
    mdvoVelErr_mkState, mdvoVelErr_mkState]
  have hs1 : shapeFst x₁ - f φ - (shapeFst x₂ - f φ) = shapeFst (x₁ - x₂) := by
    rw [shapeFst_sub]; abel
  have hs2 : shapeSnd x₁ - deriv f φ - (shapeSnd x₂ - deriv f φ) = shapeSnd (x₁ - x₂) := by
    rw [shapeSnd_sub]; abel
  have hi1 := (inner_sub_left (𝕜 := ℝ) (shapeFst x₁ - f φ) (shapeFst x₂ - f φ)
    (matMulVec K (deriv f φ))).symm
  have hi2 := (inner_sub_left (𝕜 := ℝ) (shapeSnd x₁ - deriv f φ) (shapeSnd x₂ - deriv f φ)
    (deriv (deriv f) φ)).symm
  rw [hs1] at hi1
  rw [hs2] at hi2
  have heq : -(⟪shapeFst x₁ - f φ, matMulVec K (deriv f φ)⟫ +
        ⟪shapeSnd x₁ - deriv f φ, deriv (deriv f) φ⟫) -
      -(⟪shapeFst x₂ - f φ, matMulVec K (deriv f φ)⟫ +
        ⟪shapeSnd x₂ - deriv f φ, deriv (deriv f) φ⟫) =
      -(⟪shapeFst (x₁ - x₂), matMulVec K (deriv f φ)⟫ +
        ⟪shapeSnd (x₁ - x₂), deriv (deriv f) φ⟫) := by
    linarith only [hi1, hi2]
  rw [heq, abs_neg]
  have hs1_bd : ‖shapeFst (x₁ - x₂)‖ ≤ ‖x₁ - x₂‖ := norm_shapeFst_le (x₁ - x₂)
  have hs2_bd : ‖shapeSnd (x₁ - x₂)‖ ≤ ‖x₁ - x₂‖ := norm_shapeSnd_le (x₁ - x₂)
  calc |⟪shapeFst (x₁ - x₂), matMulVec K (deriv f φ)⟫ +
        ⟪shapeSnd (x₁ - x₂), deriv (deriv f) φ⟫|
      ≤ |⟪shapeFst (x₁ - x₂), matMulVec K (deriv f φ)⟫| +
          |⟪shapeSnd (x₁ - x₂), deriv (deriv f) φ⟫| := abs_add_le _ _
    _ ≤ ‖shapeFst (x₁ - x₂)‖ * ‖matMulVec K (deriv f φ)‖ +
          ‖shapeSnd (x₁ - x₂)‖ * ‖deriv (deriv f) φ‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖x₁ - x₂‖ * (‖matMulVecCLM K‖ * Mdf) + ‖x₁ - x₂‖ * Md2f := by
        gcongr
        · exact (norm_matMulVec_le K _).trans
            (mul_le_mul_of_nonneg_left (hMdf φ) (norm_nonneg _))
        · exact hMd2f φ
    _ = (‖matMulVecCLM K‖ * Mdf + Md2f) * ‖x₁ - x₂‖ := by ring

private lemma mdvoDist_lipschitz_in_phase {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosDef)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {Mf Mdf Md2f Md3f M_x0 : ℝ}
    (hMf : ∀ r, ‖f r‖ ≤ Mf) (hMdf : ∀ r, ‖deriv f r‖ ≤ Mdf)
    (hMd2f : ∀ r, ‖deriv (deriv f) r‖ ≤ Md2f) (hMd3f : ∀ r, ‖deriv (deriv (deriv f)) r‖ ≤ Md3f)
    {x : EuclideanSpace ℝ (Fin (2 * n))} (hx0 : ‖x‖ ≤ M_x0) (τ τ' : ℝ) :
    |mdvoDist K f x τ - mdvoDist K f x τ'| ≤
      ((M_x0 + (Mf + Mdf)) * (‖matMulVecCLM K‖ * Mdf + Md2f) +
        (M_x0 + (Mf + Mdf)) * (Md2f + Md3f)) * |τ - τ'| := by
  have hderiv_τ : ∀ r : ℝ,
      HasDerivAt (fun s ↦ mdvoDist K f x s) (mdvoDistPhi K f (mkState x r)) r := fun r ↦ by
    have hs_d : HasDerivAt (fun s ↦ mdvoShapeErr f (mkState x s)) (-deriv f r) r := by
      simpa [mdvoShapeErr_mkState] using (hasDerivAt_f hf r).const_sub (shapeFst x)
    have hds_d : HasDerivAt (fun s ↦ mdvoVelErr f (mkState x s)) (-deriv (deriv f) r) r := by
      simpa [mdvoVelErr_mkState] using (hasDerivAt_deriv1 hf r).const_sub (shapeSnd x)
    have hKs_d : HasDerivAt (fun s ↦ matMulVec K (mdvoShapeErr f (mkState x s)))
        (matMulVec K (-deriv f r)) r := by
      have h := (matMulVecCLM K).hasFDerivAt.comp_hasDerivAt r hs_d
      simpa only [Function.comp_def, matMulVecCLM_apply] using h
    have ht1 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) *
        ⟪mdvoShapeErr f (mkState x s), matMulVec K (mdvoShapeErr f (mkState x s))⟫)
        (-⟪mdvoShapeErr f (mkState x r), matMulVec K (deriv f r)⟫) r := by
      have h := (hs_d.inner ℝ hKs_d).const_mul (1 / 2 : ℝ)
      refine h.congr_deriv ?_
      have hneg : matMulVec K (-deriv f r) = -matMulVec K (deriv f r) :=
        (matMulVecCLM K).map_neg (deriv f r)
      have hsym : ⟪deriv f r, matMulVec K (mdvoShapeErr f (mkState x r))⟫ =
          ⟪mdvoShapeErr f (mkState x r), matMulVec K (deriv f r)⟫ :=
        (real_inner_comm _ _).trans
          (inner_matMulVec_symm hK.1.isSymm (mdvoShapeErr f (mkState x r)) (deriv f r))
      rw [hneg, inner_neg_right, inner_neg_left, hsym]
      ring
    have ht2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖mdvoVelErr f (mkState x s)‖ ^ 2)
        (-⟪mdvoVelErr f (mkState x r), deriv (deriv f) r⟫) r := by
      have hsq : (fun s ↦ (1 / 2 : ℝ) * ‖mdvoVelErr f (mkState x s)‖ ^ 2) =
          fun s ↦ (1 / 2 : ℝ) *
            ⟪mdvoVelErr f (mkState x s), mdvoVelErr f (mkState x s)⟫ := by
        ext s; rw [real_inner_self_eq_norm_sq]
      rw [hsq]
      have h := (hds_d.inner ℝ hds_d).const_mul (1 / 2 : ℝ)
      refine h.congr_deriv ?_
      rw [inner_neg_left, inner_neg_right, real_inner_comm (deriv (deriv f) r) _]
      ring
    refine (ht1.add ht2).congr_deriv ?_
    rw [mdvoDistPhi_def, mdvoPhaseFeedback_def, statePhase_mkState]
    ring
  have hx0_nn : 0 ≤ M_x0 := (norm_nonneg x).trans hx0
  have hMdf_nn : 0 ≤ Mdf := (norm_nonneg _).trans (hMdf 0)
  have hMf_nn : 0 ≤ Mf := (norm_nonneg _).trans (hMf 0)
  have hMd2f_nn : 0 ≤ Md2f := (norm_nonneg _).trans (hMd2f 0)
  have hMd3f_nn : 0 ≤ Md3f := (norm_nonneg _).trans (hMd3f 0)
  have hbd_τ : ∀ r : ℝ, ‖mdvoDistPhi K f (mkState x r)‖ ≤
      (M_x0 + (Mf + Mdf)) * (‖matMulVecCLM K‖ * Mdf + Md2f) +
        (M_x0 + (Mf + Mdf)) * (Md2f + Md3f) := fun r ↦ by
    rw [Real.norm_eq_abs, mdvoDistPhi_def, mdvoPhaseFeedback_def, statePhase_mkState, abs_neg]
    have hes_r : ‖mdvoShapeErr f (mkState x r)‖ ≤ M_x0 + (Mf + Mdf) := by
      rw [mdvoShapeErr_mkState]
      have h1 : ‖shapeFst x‖ ≤ M_x0 := (norm_shapeFst_le x).trans hx0
      have h2 : ‖f r‖ ≤ Mf + Mdf := by linarith only [hMf r, hMdf_nn]
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    have heds_r : ‖mdvoVelErr f (mkState x r)‖ ≤ M_x0 + (Mf + Mdf) := by
      rw [mdvoVelErr_mkState]
      have h1 : ‖shapeSnd x‖ ≤ M_x0 := (norm_shapeSnd_le x).trans hx0
      have h2 : ‖deriv f r‖ ≤ Mf + Mdf := by linarith only [hMdf r, hMf_nn]
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    calc |⟪mdvoShapeErr f (mkState x r), matMulVec K (deriv f r)⟫ +
          ⟪mdvoVelErr f (mkState x r), deriv (deriv f) r⟫|
        ≤ |⟪mdvoShapeErr f (mkState x r), matMulVec K (deriv f r)⟫| +
            |⟪mdvoVelErr f (mkState x r), deriv (deriv f) r⟫| := abs_add_le _ _
      _ ≤ ‖mdvoShapeErr f (mkState x r)‖ * ‖matMulVec K (deriv f r)‖ +
            ‖mdvoVelErr f (mkState x r)‖ * ‖deriv (deriv f) r‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ (M_x0 + (Mf + Mdf)) * (‖matMulVecCLM K‖ * Mdf + Md2f) +
            (M_x0 + (Mf + Mdf)) * (Md2f + Md3f) := by
          have h1 : ‖matMulVec K (deriv f r)‖ ≤ ‖matMulVecCLM K‖ * Mdf + Md2f := by
            have := (norm_matMulVec_le K _).trans
              (mul_le_mul_of_nonneg_left (hMdf r) (norm_nonneg _))
            linarith only [this, hMd2f_nn]
          have h2 : ‖deriv (deriv f) r‖ ≤ Md2f + Md3f := by
            linarith only [hMd2f r, hMd3f_nn]
          exact add_le_add
            (mul_le_mul hes_r h1 (norm_nonneg _) (by positivity))
            (mul_le_mul heds_r h2 (norm_nonneg _) (by positivity))
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ ↦ (hderiv_τ r).hasDerivWithinAt) (fun r _ ↦ hbd_τ r) trivial trivial

private lemma mdvoDistPhi_mono_on_Icc {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    (x : EuclideanSpace ℝ (Fin (2 * n))) {a b μ : ℝ}
    (hderiv_ge : ∀ r ∈ Icc a b, μ ≤ mdvoDistPhiPhi K f (mkState x r))
    {τ₁ τ₂ : ℝ} (hτ₁ : a ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ b) :
    μ * (τ₂ - τ₁) ≤ mdvoDistPhi K f (mkState x τ₂) - mdvoDistPhi K f (mkState x τ₁) := by
  let g : ℝ → ℝ := fun r ↦ μ * r - mdvoDistPhi K f (mkState x r)
  have hg_cont : ContinuousOn g (Icc τ₁ τ₂) :=
    ((continuous_const.mul continuous_id).sub
      (continuous_iff_continuousAt.mpr fun r ↦
        (mdvoDistPhi_hasDerivAt_phase K hf x r).continuousAt)).continuousOn
  have hg_deriv : ∀ r ∈ Ico τ₁ τ₂,
      HasDerivWithinAt g (μ - mdvoDistPhiPhi K f (mkState x r)) (Ici r) r := fun r _ ↦
    (((hasDerivAt_id r).const_mul μ).sub (mdvoDistPhi_hasDerivAt_phase K hf x r)).congr_deriv
      (by simp) |>.hasDerivWithinAt
  have hg_nonpos : ∀ r ∈ Ico τ₁ τ₂,
      μ - mdvoDistPhiPhi K f (mkState x r) ≤ -(0 : ℝ) * g r := fun r hr ↦ by
    have h1 := hderiv_ge r ⟨hτ₁.trans hr.1, hr.2.le.trans hτ₂⟩
    rw [neg_zero, zero_mul]
    linarith only [h1]
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    hg_cont hg_deriv hg_nonpos ⟨hτ₁₂, le_rfl⟩
  dsimp [g] at hle
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hle
  linarith only [hle]

private lemma mdvoPhase_stay_in_basin {n : ℕ}
    (B K : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {t₀ Δt τStar μ r_ext C_0 δ L_xphi M_x : ℝ}
    (hμ : 0 < μ) (hr_ext : 0 < r_ext) (hγ_pos : 0 < γ) (hγ_bar : 8 / (μ * r_ext) ≤ γ)
    (hΔt_bar : L_xphi * M_x * Δt ≤ μ * r_ext / 8) (hC0δ_le : C_0 * δ ≤ μ * r_ext / 8)
    (hL_xphi : 0 ≤ L_xphi) (hM_x : 0 ≤ M_x)
    {z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hz : IsForwardSolutionOn (mdvoVectorField B K γ f) z t₀)
    (hx_step : ∀ s₁ s₂ : ℝ, t₀ ≤ s₁ → s₁ ≤ s₂ →
      ‖stateShape (z s₂) - stateShape (z s₁)‖ ≤ M_x * (s₂ - s₁))
    (hphi_star : |mdvoDistPhi K f (mkState (stateShape (z t₀)) τStar)| ≤ C_0 * δ)
    (hphi_lip_x : ∀ (x₁ x₂ : EuclideanSpace ℝ (Fin (2 * n))) (φ : ℝ),
      |mdvoDistPhi K f (mkState x₁ φ) - mdvoDistPhi K f (mkState x₂ φ)| ≤ L_xphi * ‖x₁ - x₂‖)
    (hpsi_mono : ∀ τ₁ τ₂ : ℝ,
      min τStar (statePhase (z t₀)) - r_ext ≤ τ₁ → τ₁ ≤ τ₂ →
      τ₂ ≤ max τStar (statePhase (z t₀)) + r_ext →
      μ * (τ₂ - τ₁) ≤
        mdvoDistPhi K f (mkState (stateShape (z t₀)) τ₂) -
          mdvoDistPhi K f (mkState (stateShape (z t₀)) τ₁)) :
    ∀ s ∈ Icc t₀ (t₀ + Δt),
      statePhase (z s) ∈
        Ioo (min τStar (statePhase (z t₀)) - r_ext / 2)
            (max τStar (statePhase (z t₀)) + r_ext / 2) := by
  let a : ℝ := min τStar (statePhase (z t₀)) - r_ext
  let b : ℝ := max τStar (statePhase (z t₀)) + r_ext
  let a' : ℝ := min τStar (statePhase (z t₀)) - r_ext / 2
  let b' : ℝ := max τStar (statePhase (z t₀)) + r_ext / 2
  have hIcc_sub : Icc a' b' ⊆ Icc a b := fun τ hτ ↦
    ⟨by dsimp [a, a'] at *; linarith only [hτ.1, hr_ext],
     by dsimp [b, b'] at *; linarith only [hτ.2, hr_ext]⟩
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {s ∈ Icc t₀ (t₀ + Δt) | statePhase (z s) ∉ Ioo a' b'}
  obtain ⟨s_bad, hs_bad_mem, hs_bad_not⟩ := hnot
  have hS_ne : S.Nonempty := ⟨s_bad, hs_bad_mem, hs_bad_not⟩
  have hS_bdd : BddBelow S := ⟨t₀, fun s hs ↦ hs.1.1⟩
  have hS_closed : IsClosed S := by
    have hcont : ContinuousOn (fun s ↦ statePhase (z s)) (Icc t₀ (t₀ + Δt)) :=
      (statePhaseCLM.continuous.comp_continuousOn hz.1).mono Icc_subset_Ici_self
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isOpen_Ioo.isClosed_compl
  obtain ⟨hs_star_icc, hs_star_not⟩ := hS_closed.csInf_mem hS_ne hS_bdd
  let tStar : ℝ := sInf S
  have htStar_not : statePhase (z tStar) ∉ Ioo a' b' := hs_star_not
  have ht₀_mem_Ioo : statePhase (z t₀) ∈ Ioo a' b' := by
    dsimp [a', b']
    exact ⟨by linarith only [min_le_right τStar (statePhase (z t₀)), hr_ext],
      by linarith only [le_max_right τStar (statePhase (z t₀)), hr_ext]⟩
  have htStar_ne : tStar ≠ t₀ := fun heq ↦ htStar_not (heq ▸ ht₀_mem_Ioo)
  have ht₀_lt : t₀ < tStar := lt_of_le_of_ne hs_star_icc.1 htStar_ne.symm
  have hIco_mem : ∀ s ∈ Ico t₀ tStar, statePhase (z s) ∈ Ioo a' b' := by
    intro s hs
    by_contra hs_not
    have hs_S : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hs_star_icc.2⟩, hs_not⟩
    exact absurd (csInf_le hS_bdd hs_S) (not_le.mpr hs.2)
  have htStar_Icc : statePhase (z tStar) ∈ Icc a' b' := by
    have : (𝓝[<] tStar).NeBot := inferInstance
    have hev : ∀ᶠ s in 𝓝[<] tStar, statePhase (z s) ∈ Icc a' b' := by
      filter_upwards [Ioo_mem_nhdsLT ht₀_lt] with s hs
      exact Ioo_subset_Icc_self (hIco_mem s ⟨hs.1.le, hs.2⟩)
    have htend : Tendsto (fun s ↦ statePhase (z s)) (𝓝[<] tStar)
        (𝓝 (statePhase (z tStar))) := by
      have hc : ContinuousWithinAt (fun s ↦ statePhase (z s)) (Ici t₀) tStar :=
        (statePhaseCLM.continuous.comp_continuousOn hz.1) tStar hs_star_icc.1
      exact hc.tendsto.mono_left (nhdsWithin_le_iff.mpr
        (mem_of_superset (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds ht₀_lt))
          fun _ h ↦ h.le))
    exact isClosed_Icc.mem_of_tendsto htend hev
  have hderiv_tStar : HasDerivAt (fun s ↦ statePhase (z s))
      (1 - γ * mdvoDistPhi K f (z tStar)) tStar := by
    have hzd : HasDerivAt z (mdvoVectorField B K γ f (z tStar)) tStar :=
      (hz.2 tStar hs_star_icc.1).hasDerivAt (Ici_mem_nhds ht₀_lt)
    have h := statePhaseCLM.hasFDerivAt.comp_hasDerivAt tStar hzd
    refine h.congr_deriv ?_
    simp only [statePhaseCLM_apply, statePhase_mdvoVectorField, mdvoDistPhi_def]
    ring
  have hlip_tStar : |mdvoDistPhi K f (z tStar) -
      mdvoDistPhi K f (mkState (stateShape (z t₀)) (statePhase (z tStar)))| ≤
      μ * r_ext / 8 := by
    calc |mdvoDistPhi K f (z tStar) -
          mdvoDistPhi K f (mkState (stateShape (z t₀)) (statePhase (z tStar)))|
        = |mdvoDistPhi K f (mkState (stateShape (z tStar)) (statePhase (z tStar))) -
            mdvoDistPhi K f (mkState (stateShape (z t₀)) (statePhase (z tStar)))| := by
          conv_lhs => rw [← mkState_stateShape_statePhase (z tStar)]; simp only [statePhase_mkState]
      _ ≤ L_xphi * ‖stateShape (z tStar) - stateShape (z t₀)‖ := hphi_lip_x _ _ _
      _ ≤ L_xphi * (M_x * (tStar - t₀)) := by
          gcongr
          exact hx_step t₀ tStar le_rfl hs_star_icc.1
      _ ≤ L_xphi * (M_x * Δt) := by
          gcongr
          linarith only [hs_star_icc.2]
      _ = L_xphi * M_x * Δt := by ring
      _ ≤ μ * r_ext / 8 := hΔt_bar
  rcases lt_or_ge a' (statePhase (z tStar)) with ha_lt | ha_ge
  · have hb_eq : statePhase (z tStar) = b' := by
      have h1 : statePhase (z tStar) ≤ b' := htStar_Icc.2
      by_contra hne
      exact htStar_not ⟨ha_lt, lt_of_le_of_ne h1 hne⟩
    have hb_ab : b' ∈ Icc a b := hIcc_sub (hb_eq ▸ htStar_Icc)
    have hτ_ab : τStar ∈ Icc a b := hIcc_sub
      ⟨by dsimp [a']; linarith only [min_le_left τStar (statePhase (z t₀)), hr_ext],
       by dsimp [b']; linarith only [le_max_left τStar (statePhase (z t₀)), hr_ext]⟩
    have hτ_le_b : τStar ≤ b' := by
      dsimp [b']; linarith only [le_max_left τStar (statePhase (z t₀)), hr_ext]
    have hmono := hpsi_mono τStar b' hτ_ab.1 hτ_le_b hb_ab.2
    have hgap : r_ext / 2 ≤ b' - τStar := by
      dsimp [b']; linarith only [le_max_left τStar (statePhase (z t₀))]
    have hpsi_b : 3 * μ * r_ext / 8 ≤
        mdvoDistPhi K f (mkState (stateShape (z t₀)) (statePhase (z tStar))) := by
      rw [hb_eq]
      have h1 : μ * (r_ext / 2) ≤ μ * (b' - τStar) := mul_le_mul_of_nonneg_left hgap hμ.le
      have h2 := (abs_le.mp hphi_star).1
      linarith only [hmono, h1, h2, hC0δ_le]
    have hphi_pos : μ * r_ext / 4 ≤ mdvoDistPhi K f (z tStar) := by
      have h1 := (abs_le.mp hlip_tStar).1
      linarith only [hpsi_b, h1]
    have hderiv_neg : 1 - γ * mdvoDistPhi K f (z tStar) ≤ -1 := by
      have hprod : 2 ≤ γ * mdvoDistPhi K f (z tStar) := by
        calc (2 : ℝ) = (8 / (μ * r_ext)) * (μ * r_ext / 4) := by
              field_simp [hμ.ne', hr_ext.ne']
              norm_num
          _ ≤ γ * mdvoDistPhi K f (z tStar) := by gcongr
      linarith only [hprod]
    have : (𝓝[<] tStar).NeBot := inferInstance
    have hslope_nn : ∀ᶠ s in 𝓝[<] tStar,
        0 ≤ (statePhase (z s) - statePhase (z tStar)) / (s - tStar) := by
      filter_upwards [Ioo_mem_nhdsLT ht₀_lt] with s hs
      have hs_lt : statePhase (z s) < b' := (hIco_mem s ⟨hs.1.le, hs.2⟩).2
      rw [hb_eq]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr hs_lt.le) (sub_neg.mpr hs.2).le
    have htend_slope : Tendsto (fun s ↦ (statePhase (z s) - statePhase (z tStar)) / (s - tStar))
        (𝓝[<] tStar) (𝓝 (1 - γ * mdvoDistPhi K f (z tStar))) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hderiv_tStar).mono_left
        (nhdsWithin_mono tStar (fun s (hs : s ∈ Iio tStar) ↦ ne_of_lt hs))
      refine h1.congr' (eventually_nhdsWithin_of_forall fun s (hs : s < tStar) ↦ ?_)
      rw [slope_def_field]
    have h0_le : 0 ≤ 1 - γ * mdvoDistPhi K f (z tStar) :=
      ge_of_tendsto htend_slope hslope_nn
    linarith only [hderiv_neg, h0_le]
  · have ha_eq : statePhase (z tStar) = a' := le_antisymm ha_ge htStar_Icc.1
    have ha_ab : a' ∈ Icc a b := hIcc_sub (ha_eq ▸ htStar_Icc)
    have hτ_ab : τStar ∈ Icc a b := hIcc_sub
      ⟨by dsimp [a']; linarith only [min_le_left τStar (statePhase (z t₀)), hr_ext],
       by dsimp [b']; linarith only [le_max_left τStar (statePhase (z t₀)), hr_ext]⟩
    have ha_le_τ : a' ≤ τStar := by
      dsimp [a']; linarith only [min_le_left τStar (statePhase (z t₀)), hr_ext]
    have hmono := hpsi_mono a' τStar ha_ab.1 ha_le_τ hτ_ab.2
    have hgap : r_ext / 2 ≤ τStar - a' := by
      dsimp [a']; linarith only [min_le_left τStar (statePhase (z t₀))]
    have hpsi_a : mdvoDistPhi K f (mkState (stateShape (z t₀)) (statePhase (z tStar))) ≤
        -(3 * μ * r_ext / 8) := by
      rw [ha_eq]
      have h1 : μ * (r_ext / 2) ≤ μ * (τStar - a') := mul_le_mul_of_nonneg_left hgap hμ.le
      have h2 := (abs_le.mp hphi_star).2
      linarith only [hmono, h1, h2, hC0δ_le]
    have hphi_neg : mdvoDistPhi K f (z tStar) ≤ -(μ * r_ext / 4) := by
      have h1 := (abs_le.mp hlip_tStar).2
      linarith only [hpsi_a, h1]
    have hderiv_pos : 1 ≤ 1 - γ * mdvoDistPhi K f (z tStar) := by
      have hneg : mdvoDistPhi K f (z tStar) ≤ 0 :=
        hphi_neg.trans (neg_nonpos.mpr (by positivity))
      have hprod : γ * mdvoDistPhi K f (z tStar) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hγ_pos.le hneg
      linarith only [hprod]
    have : (𝓝[<] tStar).NeBot := inferInstance
    have hslope_np : ∀ᶠ s in 𝓝[<] tStar,
        (statePhase (z s) - statePhase (z tStar)) / (s - tStar) ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsLT ht₀_lt] with s hs
      have hs_gt : a' < statePhase (z s) := (hIco_mem s ⟨hs.1.le, hs.2⟩).1
      rw [ha_eq]
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs_gt.le) (sub_neg.mpr hs.2).le
    have htend_slope : Tendsto (fun s ↦ (statePhase (z s) - statePhase (z tStar)) / (s - tStar))
        (𝓝[<] tStar) (𝓝 (1 - γ * mdvoDistPhi K f (z tStar))) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hderiv_tStar).mono_left
        (nhdsWithin_mono tStar (fun s (hs : s ∈ Iio tStar) ↦ ne_of_lt hs))
      refine h1.congr' (eventually_nhdsWithin_of_forall fun s (hs : s < tStar) ↦ ?_)
      rw [slope_def_field]
    have hle_0 : 1 - γ * mdvoDistPhi K f (z tStar) ≤ 0 :=
      le_of_tendsto htend_slope hslope_np
    linarith only [hderiv_pos, hle_0]

private lemma tendsto_log_dwell_zero {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun γ : ℝ ↦ (2 / (γ * μ)) * Real.log (γ + 2)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun γ : ℝ ↦ Real.log (γ + 2) / (γ + 2)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_id)
  have hrat : Tendsto (fun γ : ℝ ↦ (2 / μ) * ((γ + 2) / γ)) atTop (𝓝 (2 / μ)) := by
    have h1 : Tendsto (fun γ : ℝ ↦ 1 + 2 / γ) atTop (𝓝 1) := by
      simpa using
        (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop tendsto_id)
    refine (by simpa using h1.const_mul (2 / μ) :
      Tendsto (fun γ : ℝ ↦ (2 / μ) * (1 + 2 / γ)) atTop (𝓝 (2 / μ))).congr'
      (eventually_atTop.mpr ⟨1, fun γ hγ ↦ ?_⟩)
    field_simp [show γ ≠ 0 by linarith only [hγ]]
  have hprod : Tendsto (fun γ : ℝ ↦
      ((2 / μ) * ((γ + 2) / γ)) * (Real.log (γ + 2) / (γ + 2))) atTop (𝓝 ((2 / μ) * 0)) :=
    hrat.mul hlog
  rw [mul_zero] at hprod
  refine hprod.congr' (eventually_atTop.mpr ⟨1, fun γ hγ ↦ ?_⟩)
  field_simp [show γ ≠ 0 by linarith only [hγ], show γ + 2 ≠ 0 by linarith only [hγ], hμ.ne']

/-- Repair 3 for Part 3 of Theorem 1:
for any regular $T$-periodic $\mathcal{C}^3$ curve ($\boldsymbol{f}^\prime(\varphi) \neq \mathbf{0}$
or $\boldsymbol{f}^{\prime\prime}(\varphi) \neq \mathbf{0}$ everywhere), there exist $d_0 > 0$ and
$\mu > 0$
such that on $\{z : V_1(z) \le d_0\}$:
1. $\mathrm{d}_{\varphi}(z(t))^2$ contracts exponentially at rate $\gamma \mu$ to an $O(1/\gamma^2)$
   steady-state residual, and
2. for every $\varepsilon > 0$, there exist $\gamma_0 > 0$ and $\delta > 0$ such that for all
   $\gamma \ge \gamma_0$, trajectories initialized within $\delta$ of
   $\mathcal{P}_{\boldsymbol{f}}$ with initial phase in the convex projection basin around a
   closest point remain within $\varepsilon$ of
   $\mathcal{P}_{\boldsymbol{f}}$ for all $t \ge t_0$. -/
theorem programmableOscillator_highGain_phaseLocking_and_os {n : ℕ}
    (B K : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosDef) (hK : K.PosDef)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hreg : ∀ φ : ℝ, deriv f φ ≠ 0 ∨ deriv (deriv f) φ ≠ 0) :
    ∃ (d₀ μ C_res : ℝ), 0 < d₀ ∧ 0 < μ ∧ 0 ≤ C_res ∧
      (∀ (γ : ℝ), 0 < γ → ∀ (t₀ : ℝ) (z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))),
        IsForwardSolutionOn (mdvoVectorField B K γ f) z t₀ →
          lyapunovV1 K f (z t₀) ≤ d₀ →
            ∀ t ≥ t₀, mdvoDistPhi K f (z t) ^ 2 ≤
              mdvoDistPhi K f (z t₀) ^ 2 * Real.exp (-γ * μ * (t - t₀)) + C_res / γ ^ 2) ∧
      (∀ ε > 0, ∃ γ₀ > 0, ∃ δ > 0, ∀ γ ≥ γ₀, ∀ t₀ ≥ (0 : ℝ),
        ∀ z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)),
          IsForwardSolutionOn (mdvoVectorField B K γ f) z t₀ →
            (∃ τStar : ℝ,
              orbitDist (stateShape (z t₀)) (mdvoTarget f) =
                dist (stateShape (z t₀)) (mdvoTarget f τStar) ∧
              orbitDist (stateShape (z t₀)) (mdvoTarget f) < δ ∧
              ∀ τ ∈ uIcc τStar (statePhase (z t₀)),
                mdvoDist K f (stateShape (z t₀)) τ ≤ d₀ / 2) →
            ∀ t ≥ t₀, orbitDist (stateShape (z t)) (mdvoTarget f) < ε) := by
  obtain ⟨d₀, μ, C_err, hd₀, hμ, hC_err, hbasin⟩ :=
    exists_regular_basin_constants B K hK hf hT hf_per hreg
  refine ⟨d₀, μ, (C_err / μ) ^ 2, hd₀, hμ, by positivity, ?_, ?_⟩
  · exact fun γ hγ t₀ z hz hVt₀ t ht ↦
      mdvoDistPhi_sq_decay B K hB hK hf hμ hbasin hγ hz hVt₀ ht
  · intro ε hε
    have hd1_per := periodic_deriv_of_periodic hf_per
    have hd2_per := periodic_deriv_of_periodic hd1_per
    have hd3_per := periodic_deriv_of_periodic hd2_per
    obtain ⟨Mf, hMf_nn, hMf⟩ := periodic_bounded_norm hf.continuous hT hf_per
    obtain ⟨Mdf, hMdf_nn, hMdf⟩ := periodic_bounded_norm (contDiff_deriv1 hf).continuous hT hd1_per
    obtain ⟨Md2f, hMd2f_nn, hMd2f⟩ :=
      periodic_bounded_norm (contDiff_deriv2 hf).continuous hT hd2_per
    obtain ⟨Md3f, hMd3f_nn, hMd3f⟩ := periodic_bounded_norm (continuous_deriv3 hf) hT hd3_per
    obtain ⟨L_q, hLq_nn, _, hq_lip⟩ := norm_mdvoTarget_sub_le hf hT hf_per
    obtain ⟨m₁, m₂, hm₁, hm₂, hbdV⟩ := lyapunovV1_quadratic_bounds hK f
    let M_err0 : ℝ := Real.sqrt (d₀ / m₁)
    let M_x : ℝ := (M_err0 + Mdf) +
      (Md2f + ‖matMulVecCLM B‖ * M_err0 + ‖matMulVecCLM K‖ * M_err0)
    let C_0 : ℝ := ‖matMulVecCLM K‖ * Mdf + Md2f
    let L_xphi : ℝ := ‖matMulVecCLM K‖ * Mdf + Md2f
    let M_q : ℝ := Mf + Mdf
    let M_x0 : ℝ := M_q + 1
    let L_dist : ℝ := (M_x0 + M_q) * (‖matMulVecCLM K‖ * Mdf + Md2f) +
      (M_x0 + M_q) * (Md2f + Md3f)
    let r_ext : ℝ := d₀ / (2 * (L_dist + 1))
    let C_1 : ℝ := Real.sqrt (m₂ / m₁)
    let M_phi_max : ℝ := M_err0 * (‖matMulVecCLM K‖ * Mdf + Md2f)
    let δ : ℝ := min (min 1 (ε / 4))
      (min (μ * r_ext / (8 * (C_0 + 1)))
        (ε / (4 * (C_1 + 1) * (1 + L_q * (C_0 / μ + 1)))))
    let η_dt : ℝ := min (min (μ * r_ext / (8 * (L_xphi * M_x + 1))) (ε / (4 * (M_x + 1))))
      (ε / (4 * (C_1 + 1) * (M_x + L_q * (L_xphi * M_x / μ) + 1)))
    have hMerr0_nn : 0 ≤ M_err0 := Real.sqrt_nonneg _
    have hMx_nn : 0 ≤ M_x := by dsimp [M_x]; positivity
    have hC0_nn : 0 ≤ C_0 := by dsimp [C_0]; positivity
    have hLxphi_nn : 0 ≤ L_xphi := by dsimp [L_xphi]; positivity
    have hLdist_nn : 0 ≤ L_dist := by dsimp [L_dist, M_x0, M_q]; positivity
    have hr_ext_pos : 0 < r_ext := by dsimp [r_ext]; positivity
    have hC1_nn : 0 ≤ C_1 := Real.sqrt_nonneg _
    have hMphi_nn : 0 ≤ M_phi_max := by dsimp [M_phi_max]; positivity
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hη_dt_pos : 0 < η_dt := by dsimp [η_dt]; positivity
    have hδ_le_one : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le_eps4 : δ ≤ ε / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_le_bar : δ ≤ μ * r_ext / (8 * (C_0 + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hδ_le_t1 : δ ≤ ε / (4 * (C_1 + 1) * (1 + L_q * (C_0 / μ + 1))) :=
      (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨γ₁, hγ₁⟩ := Metric.tendsto_atTop.mp (tendsto_log_dwell_zero hμ) η_dt hη_dt_pos
    let γ₀ : ℝ := max (max γ₁ 1)
      (max (8 / (μ * r_ext))
        (4 * (C_1 + 1) * (L_q * (M_phi_max + C_err / μ) / μ + 1) / ε))
    have hγ₀_pos : 0 < γ₀ := by
      have : 1 ≤ γ₀ := (le_max_right γ₁ 1).trans (le_max_left _ _)
      linarith only [this]
    refine ⟨γ₀, hγ₀_pos, δ, hδ_pos,
      fun γ hγ t₀ _ z hz ⟨τStar, hτStar_eq, hτStar_lt, hbasin0⟩ t ht ↦ ?_⟩
    have hγ_ge1 : 1 ≤ γ := ((le_max_right γ₁ 1).trans (le_max_left _ _)).trans hγ
    have hγ_pos : 0 < γ := by linarith only [hγ_ge1]
    have hanti := lyapunovV1_antitone_of_forward hB hK hγ_pos.le hf hz
    have hVt₀_le : lyapunovV1 K f (z t₀) ≤ d₀ / 2 := by
      rw [← mkState_stateShape_statePhase (z t₀), ← mdvoDist_def]
      exact hbasin0 (statePhase (z t₀)) (@right_mem_uIcc ℝ _ τStar (statePhase (z t₀)))
    have hV_le_d₀ : ∀ s ≥ t₀, lyapunovV1 K f (z s) ≤ d₀ := fun s hs ↦
      (hanti le_rfl hs hs).trans (by linarith only [hVt₀_le, hd₀])
    have herr_s : ∀ s ≥ t₀, ‖mdvoShapeErr f (z s)‖ ≤ M_err0 ∧ ‖mdvoVelErr f (z s)‖ ≤ M_err0 := by
      intro s hs
      have h1 := (hbdV (z s)).1
      have h2 := hV_le_d₀ s hs
      have hsq : ‖stateShape (z s) - mdvoTarget f (statePhase (z s))‖ ^ 2 ≤ d₀ / m₁ := by
        rw [le_div_iff₀ hm₁]
        linarith only [h1, h2]
      have hsplit : ‖stateShape (z s) - mdvoTarget f (statePhase (z s))‖ ^ 2 =
          ‖mdvoShapeErr f (z s)‖ ^ 2 + ‖mdvoVelErr f (z s)‖ ^ 2 := by
        have heq : stateShape (z s) - mdvoTarget f (statePhase (z s)) =
            mkShape (mdvoShapeErr f (z s)) (mdvoVelErr f (z s)) := by
          apply shape_ext <;> simp [shapeFst_sub, shapeSnd_sub, mdvoShapeErr_def, mdvoVelErr_def]
        rw [heq, norm_sq_mkShape]
      refine ⟨le_of_sq_le_sq ?_ hMerr0_nn, le_of_sq_le_sq ?_ hMerr0_nn⟩
      · rw [Real.sq_sqrt (div_pos hd₀ hm₁).le]
        exact le_trans (le_add_of_nonneg_right (sq_nonneg ‖mdvoVelErr f (z s)‖)) (hsplit ▸ hsq)
      · rw [Real.sq_sqrt (div_pos hd₀ hm₁).le]
        exact le_trans (le_add_of_nonneg_left (sq_nonneg ‖mdvoShapeErr f (z s)‖)) (hsplit ▸ hsq)
    have hx_step : ∀ s₁ s₂ : ℝ, t₀ ≤ s₁ → s₁ ≤ s₂ →
        ‖stateShape (z s₂) - stateShape (z s₁)‖ ≤ M_x * (s₂ - s₁) := by
      intro s₁ s₂ hs₁ hs₁₂
      have hsh_deriv : ∀ r ∈ Ici t₀, HasDerivWithinAt (fun u ↦ stateShape (z u))
          (stateShape (mdvoVectorField B K γ f (z r))) (Ici t₀) r := fun r hr ↦ by
        have h := stateShapeCLM.hasFDerivAt.comp_hasDerivWithinAt r (hz.2 r hr)
        simpa only [Function.comp_def, stateShapeCLM_apply] using h
      have hbd_r : ∀ r ∈ Ici t₀, ‖stateShape (mdvoVectorField B K γ f (z r))‖ ≤ M_x := by
        intro r hr
        rw [stateShape_mdvoVectorField]
        have hs2_bd : ‖shapeSnd (stateShape (z r))‖ ≤ M_err0 + Mdf := by
          have heq :
              shapeSnd (stateShape (z r)) = mdvoVelErr f (z r) + deriv f (statePhase (z r)) := by
            rw [mdvoVelErr_def]; abel
          rw [heq]
          exact (norm_add_le _ _).trans (add_le_add (herr_s r hr).2 (hMdf _))
        have hacc_bd : ‖deriv (deriv f) (statePhase (z r)) - matMulVec B (mdvoVelErr f (z r)) -
            matMulVec K (mdvoShapeErr f (z r))‖ ≤
            Md2f + ‖matMulVecCLM B‖ * M_err0 + ‖matMulVecCLM K‖ * M_err0 := by
          calc ‖deriv (deriv f) (statePhase (z r)) - matMulVec B (mdvoVelErr f (z r)) -
                matMulVec K (mdvoShapeErr f (z r))‖
              ≤ (‖deriv (deriv f) (statePhase (z r))‖ + ‖matMulVec B (mdvoVelErr f (z r))‖) +
                  ‖matMulVec K (mdvoShapeErr f (z r))‖ :=
                (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
            _ ≤ Md2f + ‖matMulVecCLM B‖ * M_err0 + ‖matMulVecCLM K‖ * M_err0 := by
                gcongr
                · exact hMd2f _
                · exact (norm_matMulVec_le B _).trans
                    (mul_le_mul_of_nonneg_left (herr_s r hr).2 (norm_nonneg _))
                · exact (norm_matMulVec_le K _).trans
                    (mul_le_mul_of_nonneg_left (herr_s r hr).1 (norm_nonneg _))
        refine le_of_sq_le_sq ?_ hMx_nn
        rw [norm_sq_mkShape]
        have ha_nn : 0 ≤ M_err0 + Mdf := by positivity
        have hb_nn : 0 ≤ Md2f + ‖matMulVecCLM B‖ * M_err0 + ‖matMulVecCLM K‖ * M_err0 := by
          positivity
        have hsq1 : ‖shapeSnd (stateShape (z r))‖ ^ 2 ≤ (M_err0 + Mdf) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hs2_bd 2
        have hsq2 : ‖deriv (deriv f) (statePhase (z r)) - matMulVec B (mdvoVelErr f (z r)) -
            matMulVec K (mdvoShapeErr f (z r))‖ ^ 2 ≤
            (Md2f + ‖matMulVecCLM B‖ * M_err0 + ‖matMulVecCLM K‖ * M_err0) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hacc_bd 2
        change _ ≤ ((M_err0 + Mdf) +
          (Md2f + ‖matMulVecCLM B‖ * M_err0 + ‖matMulVecCLM K‖ * M_err0)) ^ 2
        nlinarith only [ha_nn, hb_nn, hsq1, hsq2]
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs₁₂)] using
        (convex_Ici t₀).norm_image_sub_le_of_norm_hasDerivWithin_le hsh_deriv hbd_r hs₁
          (hs₁.trans hs₁₂)
    let Δt : ℝ := (2 / (γ * μ)) * Real.log (γ + 2)
    have hΔt_pos : 0 < Δt := mul_pos (by positivity) (Real.log_pos (by linarith only [hγ_ge1]))
    have hΔt_bd : Δt ≤ η_dt := by
      have h1 := hγ₁ γ (((le_max_left γ₁ 1).trans (le_max_left _ _)).trans hγ)
      rw [Real.dist_eq, sub_zero, abs_of_pos hΔt_pos] at h1
      exact h1.le
    have hΔt_bar : L_xphi * M_x * Δt ≤ μ * r_ext / 8 := by
      have h1 : Δt ≤ μ * r_ext / (8 * (L_xphi * M_x + 1)) :=
        (hΔt_bd.trans (min_le_left _ _)).trans (min_le_left _ _)
      exact mul_le_div_of_le_div_mul_add_one (L_xphi * M_x) (μ * r_ext) 8 Δt h1
        (mul_nonneg hLxphi_nn hMx_nn) (by norm_num) hΔt_pos.le
    have hΔt_eps4 : M_x * Δt ≤ ε / 4 := by
      have h1 : Δt ≤ ε / (4 * (M_x + 1)) :=
        (hΔt_bd.trans (min_le_left _ _)).trans (min_le_right _ _)
      exact mul_le_div_of_le_div_mul_add_one M_x ε 4 Δt h1 hMx_nn (by norm_num) hΔt_pos.le
    have hΔt_t1 : (M_x + L_q * (L_xphi * M_x / μ)) * Δt ≤ ε / (4 * (C_1 + 1)) := by
      have h1 : Δt ≤ ε / (4 * (C_1 + 1) * (M_x + L_q * (L_xphi * M_x / μ) + 1)) :=
        hΔt_bd.trans (min_le_right _ _)
      exact mul_le_div_of_le_div_mul_add_one (M_x + L_q * (L_xphi * M_x / μ)) ε (4 * (C_1 + 1))
        Δt h1 (by positivity) (by positivity) hΔt_pos.le
    have hdist0 : ‖stateShape (z t₀) - mdvoTarget f τStar‖ < δ := by
      rwa [← dist_eq_norm, ← hτStar_eq]
    have hx0_bd : ‖stateShape (z t₀)‖ ≤ M_x0 := by
      have htarg : ‖mdvoTarget f τStar‖ ≤ M_q := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mdvoTarget_def, norm_sq_mkShape]
        have h1 : ‖f τStar‖ ^ 2 ≤ Mf ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hMf τStar) 2
        have h2 : ‖deriv f τStar‖ ^ 2 ≤ Mdf ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hMdf τStar) 2
        change _ ≤ (Mf + Mdf) ^ 2
        nlinarith only [hMf_nn, hMdf_nn, h1, h2]
      calc ‖stateShape (z t₀)‖
          = ‖(stateShape (z t₀) - mdvoTarget f τStar) + mdvoTarget f τStar‖ := by
            abel_nf
        _ ≤ ‖stateShape (z t₀) - mdvoTarget f τStar‖ + ‖mdvoTarget f τStar‖ := norm_add_le _ _
        _ ≤ δ + M_q := add_le_add hdist0.le htarg
        _ ≤ 1 + M_q := add_le_add hδ_le_one le_rfl
        _ = M_x0 := by dsimp [M_x0]; ring
    have hdist_ext : ∀ τ : ℝ,
        (∃ τ' ∈ uIcc τStar (statePhase (z t₀)), |τ - τ'| ≤ r_ext) →
        mdvoDist K f (stateShape (z t₀)) τ ≤ d₀ := by
      rintro τ ⟨τ', hτ', hττ'⟩
      have hlip_dist := mdvoDist_lipschitz_in_phase K hK hf hMf hMdf hMd2f hMd3f hx0_bd τ τ'
      have h1 := hbasin0 τ' hτ'
      have h2 := (abs_le.mp hlip_dist).2
      have h3 : L_dist * |τ - τ'| ≤ d₀ / 2 :=
        mul_le_div_of_le_div_mul_add_one L_dist d₀ 2 |τ - τ'| hττ' hLdist_nn (by norm_num)
          (abs_nonneg _)
      change mdvoDist K f (stateShape (z t₀)) τ - mdvoDist K f (stateShape (z t₀)) τ' ≤
        L_dist * |τ - τ'| at h2
      linarith only [h1, h2, h3]
    have hphi_star : |mdvoDistPhi K f (mkState (stateShape (z t₀)) τStar)| ≤ C_0 * δ := by
      rw [mdvoDistPhi_def, mdvoPhaseFeedback_def, statePhase_mkState, abs_neg]
      have hs1_lt : ‖mdvoShapeErr f (mkState (stateShape (z t₀)) τStar)‖ ≤ δ := by
        rw [mdvoShapeErr_mkState]
        have hsub : shapeFst (stateShape (z t₀)) - f τStar =
            shapeFst (stateShape (z t₀) - mdvoTarget f τStar) := by
          rw [shapeFst_sub, shapeFst_mdvoTarget]
        exact (hsub ▸ norm_shapeFst_le _).trans hdist0.le
      have hs2_lt : ‖mdvoVelErr f (mkState (stateShape (z t₀)) τStar)‖ ≤ δ := by
        rw [mdvoVelErr_mkState]
        have hsub : shapeSnd (stateShape (z t₀)) - deriv f τStar =
            shapeSnd (stateShape (z t₀) - mdvoTarget f τStar) := by
          rw [shapeSnd_sub, shapeSnd_mdvoTarget]
        exact (hsub ▸ norm_shapeSnd_le _).trans hdist0.le
      calc |⟪mdvoShapeErr f (mkState (stateShape (z t₀)) τStar), matMulVec K (deriv f τStar)⟫ +
            ⟪mdvoVelErr f (mkState (stateShape (z t₀)) τStar), deriv (deriv f) τStar⟫|
          ≤ |⟪mdvoShapeErr f (mkState (stateShape (z t₀)) τStar), matMulVec K (deriv f τStar)⟫| +
              |⟪mdvoVelErr f (mkState (stateShape (z t₀)) τStar), deriv (deriv f) τStar⟫| :=
            abs_add_le _ _
        _ ≤ ‖mdvoShapeErr f (mkState (stateShape (z t₀)) τStar)‖ * ‖matMulVec K (deriv f τStar)‖ +
              ‖mdvoVelErr f (mkState (stateShape (z t₀)) τStar)‖ * ‖deriv (deriv f) τStar‖ :=
            add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ ≤ δ * (‖matMulVecCLM K‖ * Mdf) + δ * Md2f := by
            gcongr
            · exact (norm_matMulVec_le K _).trans
                (mul_le_mul_of_nonneg_left (hMdf τStar) (norm_nonneg _))
            · exact hMd2f τStar
        _ = C_0 * δ := by dsimp [C_0]; ring
    have hphi_lip_x : ∀ (x₁ x₂ : EuclideanSpace ℝ (Fin (2 * n))) (φ : ℝ),
        |mdvoDistPhi K f (mkState x₁ φ) - mdvoDistPhi K f (mkState x₂ φ)| ≤
          L_xphi * ‖x₁ - x₂‖ :=
      mdvoDistPhi_lipschitz_in_shape K hMdf hMd2f
    have hpsi_mono : ∀ τ₁ τ₂ : ℝ,
        min τStar (statePhase (z t₀)) - r_ext ≤ τ₁ → τ₁ ≤ τ₂ →
        τ₂ ≤ max τStar (statePhase (z t₀)) + r_ext →
        μ * (τ₂ - τ₁) ≤
          mdvoDistPhi K f (mkState (stateShape (z t₀)) τ₂) -
            mdvoDistPhi K f (mkState (stateShape (z t₀)) τ₁) := by
      intro τ₁ τ₂ hτ₁ hτ₁₂ hτ₂
      refine mdvoDistPhi_mono_on_Icc K hf (stateShape (z t₀)) (fun r hr ↦ ?_) hτ₁ hτ₁₂ hτ₂
      have hr_mem : ∃ τ' ∈ uIcc τStar (statePhase (z t₀)), |r - τ'| ≤ r_ext := by
        rcases lt_or_ge r (min τStar (statePhase (z t₀))) with hlo | hlo
        · refine ⟨min τStar (statePhase (z t₀)), ⟨le_rfl, min_le_max⟩, ?_⟩
          rw [abs_of_neg (by linarith only [hlo])]
          linarith only [hr.1]
        · rcases le_or_gt r (max τStar (statePhase (z t₀))) with hmid | hhi
          · refine ⟨r, ⟨hlo, hmid⟩, by simp [hr_ext_pos.le]⟩
          · refine ⟨max τStar (statePhase (z t₀)), ⟨min_le_max, le_rfl⟩, ?_⟩
            rw [abs_of_pos (by linarith only [hhi])]
            linarith only [hr.2]
      have hV_le : lyapunovV1 K f (mkState (stateShape (z t₀)) r) ≤ d₀ := by
        rw [← mdvoDist_def]
        exact hdist_ext r hr_mem
      exact (hbasin (mkState (stateShape (z t₀)) r) hV_le).1
    have hC0δ_le : C_0 * δ ≤ μ * r_ext / 8 :=
      mul_le_div_of_le_div_mul_add_one C_0 (μ * r_ext) 8 δ hδ_le_bar hC0_nn (by norm_num)
        hδ_pos.le
    have hγ_bar : 8 / (μ * r_ext) ≤ γ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hγ
    have hphase_stay := mdvoPhase_stay_in_basin B K γ hμ hr_ext_pos hγ_pos hγ_bar hΔt_bar
      hC0δ_le hLxphi_nn hMx_nn hz hx_step hphi_star hphi_lip_x hpsi_mono
    let t₁ : ℝ := t₀ + Δt
    have ht₁_ge : t₀ ≤ t₁ := by dsimp [t₁]; linarith only [hΔt_pos]
    have ht₁_ab : statePhase (z t₁) ∈
        Icc (min τStar (statePhase (z t₀)) - r_ext) (max τStar (statePhase (z t₀)) + r_ext) := by
      have hm := Ioo_subset_Icc_self (hphase_stay t₁ ⟨ht₁_ge, le_rfl⟩)
      exact ⟨by linarith only [hm.1, hr_ext_pos], by linarith only [hm.2, hr_ext_pos]⟩
    have hτ_ab : τStar ∈
        Icc (min τStar (statePhase (z t₀)) - r_ext) (max τStar (statePhase (z t₀)) + r_ext) :=
      ⟨by linarith only [min_le_left τStar (statePhase (z t₀)), hr_ext_pos],
       by linarith only [le_max_left τStar (statePhase (z t₀)), hr_ext_pos]⟩
    have hphi_t₁_bd : |mdvoDistPhi K f (z t₁)| ≤ (M_phi_max + C_err / μ) / γ := by
      have hdecay : mdvoDistPhi K f (z t₁) ^ 2 ≤
          mdvoDistPhi K f (z t₀) ^ 2 * Real.exp (-γ * μ * (t₁ - t₀)) + (C_err / μ) ^ 2 / γ ^ 2 :=
        mdvoDistPhi_sq_decay B K hB hK hf hμ hbasin hγ_pos hz (by linarith only [hVt₀_le, hd₀])
          ht₁_ge
      have hphi0_bd : |mdvoDistPhi K f (z t₀)| ≤ M_phi_max := by
        rw [mdvoDistPhi_def, mdvoPhaseFeedback_def, abs_neg]
        calc |⟪mdvoShapeErr f (z t₀), matMulVec K (deriv f (statePhase (z t₀)))⟫ +
              ⟪mdvoVelErr f (z t₀), deriv (deriv f) (statePhase (z t₀))⟫|
            ≤ |⟪mdvoShapeErr f (z t₀), matMulVec K (deriv f (statePhase (z t₀)))⟫| +
                |⟪mdvoVelErr f (z t₀), deriv (deriv f) (statePhase (z t₀))⟫| := abs_add_le _ _
          _ ≤ ‖mdvoShapeErr f (z t₀)‖ * ‖matMulVec K (deriv f (statePhase (z t₀)))‖ +
                ‖mdvoVelErr f (z t₀)‖ * ‖deriv (deriv f) (statePhase (z t₀))‖ :=
              add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          _ ≤ M_err0 * (‖matMulVecCLM K‖ * Mdf) + M_err0 * Md2f := by
              gcongr
              · exact (herr_s t₀ le_rfl).1
              · exact (norm_matMulVec_le K _).trans
                  (mul_le_mul_of_nonneg_left (hMdf _) (norm_nonneg _))
              · exact (herr_s t₀ le_rfl).2
              · exact hMd2f _
          _ = M_phi_max := by dsimp [M_phi_max]; ring
      have hexp_eq : Real.exp (-γ * μ * (t₁ - t₀)) ≤ 1 / γ ^ 2 := by
        have harg : -γ * μ * (t₁ - t₀) = (-Real.log (γ + 2)) * 2 := by
          have ht1_sub : t₁ - t₀ = Δt := by dsimp [t₁]; ring
          rw [ht1_sub]
          dsimp [Δt]
          field_simp [hγ_pos.ne', hμ.ne']
        rw [harg, Real.exp_mul, Real.exp_neg, Real.exp_log (by linarith only [hγ_ge1])]
        have hinv : (γ + 2)⁻¹ ≤ γ⁻¹ := inv_anti₀ hγ_pos (by linarith only [hγ_ge1])
        calc ((γ + 2)⁻¹) ^ (2 : ℝ) ≤ (γ⁻¹) ^ (2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hinv (by norm_num)
          _ = 1 / γ ^ 2 := by norm_num
      have hCerr_nn : 0 ≤ C_err / μ := by positivity
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [sq_abs]
      calc mdvoDistPhi K f (z t₁) ^ 2
          ≤ mdvoDistPhi K f (z t₀) ^ 2 * Real.exp (-γ * μ * (t₁ - t₀)) + (C_err / μ) ^ 2 / γ ^ 2 :=
            hdecay
        _ ≤ M_phi_max ^ 2 * (1 / γ ^ 2) + (C_err / μ) ^ 2 / γ ^ 2 := by
            have hsq0 : mdvoDistPhi K f (z t₀) ^ 2 ≤ M_phi_max ^ 2 := by
              rw [← sq_abs (mdvoDistPhi K f (z t₀))]
              exact pow_le_pow_left₀ (abs_nonneg _) hphi0_bd 2
            exact add_le_add
              (mul_le_mul hsq0 hexp_eq (Real.exp_pos _).le (sq_nonneg M_phi_max)) le_rfl
        _ ≤ ((M_phi_max + C_err / μ) / γ) ^ 2 := by
            have hnum : M_phi_max ^ 2 + (C_err / μ) ^ 2 ≤ (M_phi_max + C_err / μ) ^ 2 := by
              have h2 : 0 ≤ 2 * M_phi_max * (C_err / μ) := by positivity
              linarith
            calc M_phi_max ^ 2 * (1 / γ ^ 2) + (C_err / μ) ^ 2 / γ ^ 2
                = (M_phi_max ^ 2 + (C_err / μ) ^ 2) / γ ^ 2 := by ring
              _ ≤ (M_phi_max + C_err / μ) ^ 2 / γ ^ 2 :=
                  div_le_div_of_nonneg_right hnum (sq_nonneg γ)
              _ = ((M_phi_max + C_err / μ) / γ) ^ 2 := by rw [div_pow]
    have hphase_t₁ : |statePhase (z t₁) - τStar| ≤
        (C_0 / μ) * δ + (L_xphi * M_x / μ) * Δt + (M_phi_max + C_err / μ) / (γ * μ) := by
      have hdiff_psi : μ * |statePhase (z t₁) - τStar| ≤
          |mdvoDistPhi K f (mkState (stateShape (z t₀)) (statePhase (z t₁))) -
            mdvoDistPhi K f (mkState (stateShape (z t₀)) τStar)| := by
        rcases le_total τStar (statePhase (z t₁)) with hle | hle
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          exact (hpsi_mono τStar (statePhase (z t₁)) hτ_ab.1 hle ht₁_ab.2).trans (le_abs_self _)
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
          exact (hpsi_mono (statePhase (z t₁)) τStar ht₁_ab.1 hle hτ_ab.2).trans (le_abs_self _)
      have hlip_t₁ : |mdvoDistPhi K f (mkState (stateShape (z t₀)) (statePhase (z t₁))) -
          mdvoDistPhi K f (z t₁)| ≤ L_xphi * M_x * Δt := by
        calc |mdvoDistPhi K f (mkState (stateShape (z t₀)) (statePhase (z t₁))) -
              mdvoDistPhi K f (z t₁)|
            = |mdvoDistPhi K f (mkState (stateShape (z t₀)) (statePhase (z t₁))) -
                mdvoDistPhi K f (mkState (stateShape (z t₁)) (statePhase (z t₁)))| := by
              conv_lhs =>
                rw [← mkState_stateShape_statePhase (z t₁)]
                simp only [statePhase_mkState]
          _ ≤ L_xphi * ‖stateShape (z t₀) - stateShape (z t₁)‖ := hphi_lip_x _ _ _
          _ = L_xphi * ‖stateShape (z t₁) - stateShape (z t₀)‖ := by rw [norm_sub_rev]
          _ ≤ L_xphi * (M_x * (t₁ - t₀)) := by
              gcongr
              exact hx_step t₀ t₁ le_rfl ht₁_ge
          _ = L_xphi * M_x * Δt := by dsimp [t₁]; ring
      have htri : |mdvoDistPhi K f (mkState (stateShape (z t₀)) (statePhase (z t₁))) -
          mdvoDistPhi K f (mkState (stateShape (z t₀)) τStar)| ≤
          L_xphi * M_x * Δt + (M_phi_max + C_err / μ) / γ + C_0 * δ := by
        calc |mdvoDistPhi K f (mkState (stateShape (z t₀)) (statePhase (z t₁))) -
              mdvoDistPhi K f (mkState (stateShape (z t₀)) τStar)|
            = |(mdvoDistPhi K f (mkState (stateShape (z t₀)) (statePhase (z t₁))) -
                mdvoDistPhi K f (z t₁)) +
                (mdvoDistPhi K f (z t₁) -
                mdvoDistPhi K f (mkState (stateShape (z t₀)) τStar))| := by ring_nf
          _ ≤ |mdvoDistPhi K f (mkState (stateShape (z t₀)) (statePhase (z t₁))) -
                mdvoDistPhi K f (z t₁)| +
                |mdvoDistPhi K f (z t₁) -
                mdvoDistPhi K f (mkState (stateShape (z t₀)) τStar)| := abs_add_le _ _
          _ ≤ |mdvoDistPhi K f (mkState (stateShape (z t₀)) (statePhase (z t₁))) -
                mdvoDistPhi K f (z t₁)| +
                (|mdvoDistPhi K f (z t₁)| +
                |mdvoDistPhi K f (mkState (stateShape (z t₀)) τStar)|) :=
              add_le_add le_rfl (abs_sub _ _)
          _ ≤ L_xphi * M_x * Δt + (M_phi_max + C_err / μ) / γ + C_0 * δ := by
              linarith only [hlip_t₁, hphi_t₁_bd, hphi_star]
      refine le_of_mul_le_mul_left ?_ hμ
      calc μ * |statePhase (z t₁) - τStar|
          ≤ L_xphi * M_x * Δt + (M_phi_max + C_err / μ) / γ + C_0 * δ := hdiff_psi.trans htri
        _ = C_0 * δ + L_xphi * M_x * Δt + (M_phi_max + C_err / μ) / γ := by ring
        _ = μ * ((C_0 / μ) * δ + (L_xphi * M_x / μ) * Δt + (M_phi_max + C_err / μ) / (γ * μ)) :=
            (mul_add_div_eq hμ.ne' hγ_pos.ne').symm
    have herr_t₁ : ‖stateShape (z t₁) - mdvoTarget f (statePhase (z t₁))‖ ≤
        3 * ε / (4 * (C_1 + 1)) := by
      have hterm1 : (1 + L_q * (C_0 / μ)) * δ ≤ ε / (4 * (C_1 + 1)) := by
        have hpos : 0 < 1 + L_q * (C_0 / μ + 1) := by positivity
        have h1 : 1 + L_q * (C_0 / μ) ≤ 1 + L_q * (C_0 / μ + 1) := by
          gcongr; linarith only
        have h2 : (1 + L_q * (C_0 / μ)) * δ ≤
            (1 + L_q * (C_0 / μ + 1)) * (ε / (4 * (C_1 + 1) * (1 + L_q * (C_0 / μ + 1)))) :=
          mul_le_mul h1 hδ_le_t1 hδ_pos.le (by positivity)
        have h3 : (1 + L_q * (C_0 / μ + 1)) *
            (ε / (4 * (C_1 + 1) * (1 + L_q * (C_0 / μ + 1)))) = ε / (4 * (C_1 + 1)) := by
          have hpos2 : 0 < 4 * (C_1 + 1) := by positivity
          field_simp [hpos.ne', hpos2.ne']
        exact h2.trans_eq h3
      have hterm3 : L_q * ((M_phi_max + C_err / μ) / (γ * μ)) ≤ ε / (4 * (C_1 + 1)) := by
        have hγ_res : 4 * (C_1 + 1) * (L_q * (M_phi_max + C_err / μ) / μ + 1) / ε ≤ γ :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hγ
        have hpos : 0 < L_q * (M_phi_max + C_err / μ) / μ + 1 := by positivity
        have hinv : 1 / γ ≤ ε / (4 * (C_1 + 1) * (L_q * (M_phi_max + C_err / μ) / μ + 1)) := by
          rw [div_le_div_iff₀ hγ_pos (by positivity)]
          rw [div_le_iff₀ hε] at hγ_res
          nlinarith only [hγ_res]
        have heq : L_q * ((M_phi_max + C_err / μ) / (γ * μ)) =
            (L_q * (M_phi_max + C_err / μ) / μ) * (1 / γ) := by
          field_simp [hγ_pos.ne', hμ.ne']
        rw [heq]
        exact mul_le_div_of_le_div_mul_add_one (L_q * (M_phi_max + C_err / μ) / μ) ε
          (4 * (C_1 + 1)) (1 / γ) hinv (by positivity) (by positivity) (by positivity)
      calc ‖stateShape (z t₁) - mdvoTarget f (statePhase (z t₁))‖
          = ‖(stateShape (z t₁) - stateShape (z t₀)) +
              ((stateShape (z t₀) - mdvoTarget f τStar) +
              (mdvoTarget f τStar - mdvoTarget f (statePhase (z t₁))))‖ := by abel_nf
        _ ≤ ‖stateShape (z t₁) - stateShape (z t₀)‖ +
              (‖stateShape (z t₀) - mdvoTarget f τStar‖ +
              ‖mdvoTarget f τStar - mdvoTarget f (statePhase (z t₁))‖) :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        _ ≤ M_x * Δt + (δ + L_q * |τStar - statePhase (z t₁)|) := by
            exact add_le_add
              (by simpa [t₁] using hx_step t₀ t₁ le_rfl ht₁_ge)
              (add_le_add hdist0.le (hq_lip _ _))
        _ ≤ M_x * Δt + (δ + L_q *
              ((C_0 / μ) * δ + (L_xphi * M_x / μ) * Δt + (M_phi_max + C_err / μ) / (γ * μ))) := by
            rw [abs_sub_comm]
            gcongr
        _ = (1 + L_q * (C_0 / μ)) * δ + (M_x + L_q * (L_xphi * M_x / μ)) * Δt +
              L_q * ((M_phi_max + C_err / μ) / (γ * μ)) := by ring
        _ ≤ ε / (4 * (C_1 + 1)) + ε / (4 * (C_1 + 1)) + ε / (4 * (C_1 + 1)) := by
            linarith only [hterm1, hΔt_t1, hterm3]
        _ = 3 * ε / (4 * (C_1 + 1)) := by ring
    rcases le_total t t₁ with ht_le | ht_ge
    · have horb : orbitDist (stateShape (z t)) (mdvoTarget f) ≤
          dist (stateShape (z t)) (mdvoTarget f τStar) :=
        orbitDist_le_dist _ _ _
      have hx_t : ‖stateShape (z t) - stateShape (z t₀)‖ ≤ M_x * Δt := by
        calc ‖stateShape (z t) - stateShape (z t₀)‖
            ≤ M_x * (t - t₀) := hx_step t₀ t le_rfl ht
          _ ≤ M_x * Δt := by
              gcongr
              dsimp [t₁] at ht_le; linarith only [ht_le]
      calc orbitDist (stateShape (z t)) (mdvoTarget f)
          ≤ ‖stateShape (z t) - mdvoTarget f τStar‖ := by simpa [dist_eq_norm] using horb
        _ = ‖(stateShape (z t) - stateShape (z t₀)) +
              (stateShape (z t₀) - mdvoTarget f τStar)‖ := by
            abel_nf
        _ ≤ ‖stateShape (z t) - stateShape (z t₀)‖ + ‖stateShape (z t₀) - mdvoTarget f τStar‖ :=
            norm_add_le _ _
        _ < M_x * Δt + δ := add_lt_add_of_le_of_lt hx_t hdist0
        _ ≤ ε / 4 + ε / 4 := add_le_add hΔt_eps4 hδ_le_eps4
        _ < ε := by linarith only [hε]
    · have horb : orbitDist (stateShape (z t)) (mdvoTarget f) ≤
          dist (stateShape (z t)) (mdvoTarget f (statePhase (z t))) :=
        orbitDist_le_dist _ _ _
      have hVt : lyapunovV1 K f (z t) ≤ lyapunovV1 K f (z t₁) :=
        hanti ht₁_ge ht ht_ge
      have h1 := (hbdV (z t)).1
      have h2 := (hbdV (z t₁)).2
      have hmatch_t : ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ ≤
          C_1 * ‖stateShape (z t₁) - mdvoTarget f (statePhase (z t₁))‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        have hsq : ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ ^ 2 ≤
            (m₂ / m₁) * ‖stateShape (z t₁) - mdvoTarget f (statePhase (z t₁))‖ ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hm₁]
          linarith only [hVt, h1, h2]
        calc ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ ^ 2
            ≤ (m₂ / m₁) * ‖stateShape (z t₁) - mdvoTarget f (statePhase (z t₁))‖ ^ 2 := hsq
          _ = (C_1 * ‖stateShape (z t₁) - mdvoTarget f (statePhase (z t₁))‖) ^ 2 := by
              dsimp [C_1]
              rw [mul_pow, Real.sq_sqrt (div_pos hm₂ hm₁).le]
      have hC1_lt : C_1 * (3 * ε / (4 * (C_1 + 1))) < ε := by
        have hpos : 0 < 4 * (C_1 + 1) := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith only [hε, hC1_nn]
      calc orbitDist (stateShape (z t)) (mdvoTarget f)
          ≤ ‖stateShape (z t) - mdvoTarget f (statePhase (z t))‖ := by
            simpa [dist_eq_norm] using horb
        _ ≤ C_1 * ‖stateShape (z t₁) - mdvoTarget f (statePhase (z t₁))‖ := hmatch_t
        _ ≤ C_1 * (3 * ε / (4 * (C_1 + 1))) := by gcongr
        _ < ε := hC1_lt

end ProgrammableOscillatorLimitCycle

end Papers.arxiv_2204_07766

end
