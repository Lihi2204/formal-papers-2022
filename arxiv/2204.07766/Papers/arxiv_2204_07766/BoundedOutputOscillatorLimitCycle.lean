module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Venus Pasandi, Hamid Sadeghian, Mehdi Keshmiri, and Daniele Pucci, "An Integrated Programmable
CPG with Bounded Output", arXiv:2204.07766 (v1), https://arxiv.org/abs/2204.07766 (DOI:
10.1109/TAC.2022.3166715). Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2204_07766.BoundedOutputOscillatorBasin

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Bounded Output Oscillator High-Gain Limit Cycle (`arXiv:2204.07766v1`, Sec. 6 & App. C.3)

This module completes the sharp repair of `thm:BMDVO` Part 3 for the bounded-output programmable
oscillator by proving exponential $O(\gamma)$ phase-error contraction and uniform high-gain
shape-space orbital stability on the regular projection basin under standard Lean axioms.

## Main declarations

* `bmdvo_highGain_phaseLocking_and_os`: exponential phase-error contraction at rate $O(\gamma)$ and
  uniform high-gain shape-space orbital stability on the regular projection basin.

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

section BoundedOutputLimitCycleHelpers

private lemma mul_le_div_of_le_div_mul_add_one_lc (A B K x : ℝ)
    (hx : x ≤ B / (K * (A + 1))) (hA : 0 ≤ A) (hK : 0 < K) (hx0 : 0 ≤ x) :
    A * x ≤ B / K := by
  have hpos : 0 < K * (A + 1) := by positivity
  rw [le_div_iff₀ hpos] at hx
  rw [le_div_iff₀ hK]
  nlinarith only [hx, hA, hK, hx0]

private lemma mul_add_div_eq_lc {a b c d e μ γ : ℝ} (hμ : μ ≠ 0) (hγ : γ ≠ 0) :
    μ * ((a / μ) * b + (c / μ) * d + e / (γ * μ)) = a * b + c * d + e / γ := by
  field_simp [hμ, hγ]

private lemma bmdvoDistPhi_sq_decay {n : ℕ}
    (B K D : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.PosDef) (hB_diag : B.IsDiag) (hK_diag : K.IsDiag) (hD_diag : D.IsDiag)
    (hSchur : (K * B⁻¹ * D - B).PosDef)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    {d₀ μ C_err : ℝ} (hμ : 0 < μ)
    (hbasin : ∀ z : EuclideanSpace ℝ (Fin (2 * n + 1)),
      lyapunovV3 B K D yMin yMax dyMax f z ≤ d₀ →
      μ ≤ bmdvoDistPhiPhi B K D yMin yMax dyMax f z ∧
        |bmdvoDistPhiResidual B K D yMin yMax dyMax f z| ≤ C_err)
    {γ : ℝ} (hγ : 0 < γ) {t₀ : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hz : IsForwardSolutionOn (bmdvoVectorField B K D γ yMin yMax dyMax f) z t₀)
    (hVt₀ : lyapunovV3 B K D yMin yMax dyMax f (z t₀) ≤ d₀) {t : ℝ} (ht : t₀ ≤ t) :
    bmdvoDistPhi B K D yMin yMax dyMax f (z t) ^ 2 ≤
      bmdvoDistPhi B K D yMin yMax dyMax f (z t₀) ^ 2 * Real.exp (-γ * μ * (t - t₀)) +
        (C_err / μ) ^ 2 / γ ^ 2 := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  have hanti := lyapunovV3_antitone_of_forward hB hB_diag hK_diag hD_diag hSchur hy hdy hγ.le
    hf2 hT hf_per hf_pos_bd hstrict hz
  have hV_le : ∀ s ≥ t₀, lyapunovV3 B K D yMin yMax dyMax f (z s) ≤ d₀ := fun s hs ↦
    (hanti le_rfl hs hs).trans hVt₀
  let V₂ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * bmdvoDistPhi B K D yMin yMax dyMax f (z s) ^ 2
  let V₂' : ℝ → ℝ := fun s ↦
    bmdvoDistPhi B K D yMin yMax dyMax f (z s) *
      (-(γ * bmdvoDistPhiPhi B K D yMin yMax dyMax f (z s)) *
          bmdvoDistPhi B K D yMin yMax dyMax f (z s) -
        bmdvoDistPhiResidual B K D yMin yMax dyMax f (z s))
  have hV₂_cont : ContinuousOn V₂ (Ici t₀) := by
    have hfb_cont : Continuous (bmdvoPhaseFeedback B K D yMin yMax dyMax f) :=
      (contDiff_bmdvoPhaseFeedback B K D hy hdy hf hT hf_per hf_pos_bd hstrict).continuous
    have hphi_eq : (fun s ↦ bmdvoDistPhi B K D yMin yMax dyMax f (z s)) =
        fun s ↦ -bmdvoPhaseFeedback B K D yMin yMax dyMax f (z s) := by
      ext s; exact bmdvoDistPhi_def B K D yMin yMax dyMax f (z s)
    have hphi_cont :
        ContinuousOn (fun s ↦ bmdvoDistPhi B K D yMin yMax dyMax f (z s)) (Ici t₀) := by
      rw [hphi_eq]
      exact hfb_cont.neg.comp_continuousOn hz.1
    exact continuousOn_const.mul (hphi_cont.pow 2)
  have hV₂_deriv : ∀ s ∈ Ici t₀, HasDerivWithinAt V₂ (V₂' s) (Ici s) s := fun s hs ↦ by
    have hd := hasDerivWithinAt_bmdvoDistPhi B K D hB hB_diag hK_diag hD_diag γ hy hdy hf hT
      hf_per hf_pos_bd hstrict ((hz.2 s hs).mono (Ici_subset_Ici.mpr hs))
    have hsq : (fun u ↦ (1 / 2 : ℝ) * bmdvoDistPhi B K D yMin yMax dyMax f (z u) ^ 2) =
        fun u ↦ (1 / 2 : ℝ) *
          (bmdvoDistPhi B K D yMin yMax dyMax f (z u) *
            bmdvoDistPhi B K D yMin yMax dyMax f (z u)) := by
      ext u; ring
    rw [show V₂ = fun u ↦ (1 / 2 : ℝ) *
      (bmdvoDistPhi B K D yMin yMax dyMax f (z u) *
        bmdvoDistPhi B K D yMin yMax dyMax f (z u)) from hsq]
    exact ((hd.mul hd).const_mul (1 / 2 : ℝ)).congr_deriv (by dsimp [V₂']; ring)
  have hV₂_le : ∀ s ∈ Ici t₀, V₂' s ≤ -(γ * μ) * V₂ s + C_err ^ 2 / (2 * γ * μ) := fun s hs ↦ by
    obtain ⟨hφφ, herr⟩ := hbasin (z s) (hV_le s hs)
    have h1 : -(γ * bmdvoDistPhiPhi B K D yMin yMax dyMax f (z s)) *
          bmdvoDistPhi B K D yMin yMax dyMax f (z s) ^ 2 ≤
        -(γ * μ) * bmdvoDistPhi B K D yMin yMax dyMax f (z s) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hφφ hγ.le,
        sq_nonneg (bmdvoDistPhi B K D yMin yMax dyMax f (z s))]
    have h2 : -(bmdvoDistPhi B K D yMin yMax dyMax f (z s) *
          bmdvoDistPhiResidual B K D yMin yMax dyMax f (z s)) ≤
        (γ * μ / 2) * bmdvoDistPhi B K D yMin yMax dyMax f (z s) ^ 2 +
          C_err ^ 2 / (2 * γ * μ) := by
      have habs : -(bmdvoDistPhi B K D yMin yMax dyMax f (z s) *
            bmdvoDistPhiResidual B K D yMin yMax dyMax f (z s)) ≤
          |bmdvoDistPhi B K D yMin yMax dyMax f (z s)| * C_err := by
        calc -(bmdvoDistPhi B K D yMin yMax dyMax f (z s) *
              bmdvoDistPhiResidual B K D yMin yMax dyMax f (z s))
            ≤ |bmdvoDistPhi B K D yMin yMax dyMax f (z s) *
                bmdvoDistPhiResidual B K D yMin yMax dyMax f (z s)| := neg_le_abs _
          _ = |bmdvoDistPhi B K D yMin yMax dyMax f (z s)| *
                |bmdvoDistPhiResidual B K D yMin yMax dyMax f (z s)| := abs_mul _ _
          _ ≤ |bmdvoDistPhi B K D yMin yMax dyMax f (z s)| * C_err :=
              mul_le_mul_of_nonneg_left herr (abs_nonneg _)
      have hyoung : (Real.sqrt (γ * μ / 2) * |bmdvoDistPhi B K D yMin yMax dyMax f (z s)| -
          C_err / (2 * Real.sqrt (γ * μ / 2))) ^ 2 ≥ 0 := sq_nonneg _
      have hsq_g : Real.sqrt (γ * μ / 2) ^ 2 = γ * μ / 2 := Real.sq_sqrt (by positivity)
      have hne_g : Real.sqrt (γ * μ / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hyoung2 : |bmdvoDistPhi B K D yMin yMax dyMax f (z s)| * C_err ≤
          (γ * μ / 2) * bmdvoDistPhi B K D yMin yMax dyMax f (z s) ^ 2 +
            C_err ^ 2 / (2 * γ * μ) := by
        have hexp : (Real.sqrt (γ * μ / 2) * |bmdvoDistPhi B K D yMin yMax dyMax f (z s)| -
            C_err / (2 * Real.sqrt (γ * μ / 2))) ^ 2 =
            (γ * μ / 2) * bmdvoDistPhi B K D yMin yMax dyMax f (z s) ^ 2 -
              |bmdvoDistPhi B K D yMin yMax dyMax f (z s)| * C_err +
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
  have haff_le : (1 / 2 : ℝ) * bmdvoDistPhi B K D yMin yMax dyMax f (z t) ^ 2 ≤
      (1 / 2 : ℝ) * bmdvoDistPhi B K D yMin yMax dyMax f (z t₀) ^ 2 *
          Real.exp (-(γ * μ) * (t - t₀)) +
        (C_err ^ 2 / (2 * γ * μ)) / (γ * μ) := by
    linarith
  have h4 : 2 * ((C_err ^ 2 / (2 * γ * μ)) / (γ * μ)) = (C_err / μ) ^ 2 / γ ^ 2 := by
    field_simp [hγ.ne', hμ.ne']
  rw [show -(γ * μ) * (t - t₀) = -γ * μ * (t - t₀) by ring] at haff_le
  linarith

private lemma periodic_bmdvoDistPhi {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hf_per : Function.Periodic f T)
    (x : EuclideanSpace ℝ (Fin (2 * n))) :
    Function.Periodic (fun φ ↦ bmdvoDistPhi B K D yMin yMax dyMax f (mkState x φ)) T := fun φ ↦ by
  have hvf := congrArg statePhase
    (periodic_phase_bmdvoVectorField B K D 1 yMin yMax dyMax hf_per (mkState x φ))
  simp only [stateShape_mkState, statePhase_mkState, statePhase_bmdvoVectorField, one_mul] at hvf
  dsimp only
  rw [bmdvoDistPhi_def, bmdvoDistPhi_def]
  linarith

private lemma bmdvoDistPhi_lipschitz_in_shape_on {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    (M_x0 : ℝ) :
    ∃ L_xphi : ℝ, 0 ≤ L_xphi ∧
      ∀ x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) M_x0,
        ∀ x₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) M_x0, ∀ φ : ℝ,
          |bmdvoDistPhi B K D yMin yMax dyMax f (mkState x₁ φ) -
            bmdvoDistPhi B K D yMin yMax dyMax f (mkState x₂ φ)| ≤ L_xphi * ‖x₁ - x₂‖ := by
  let G : EuclideanSpace ℝ (Fin (2 * n)) × ℝ → ℝ :=
    fun p ↦ -bmdvoPhaseFeedback B K D yMin yMax dyMax f (mkStateCLM p)
  have hfb_cd : ContDiff ℝ 1 (bmdvoPhaseFeedback B K D yMin yMax dyMax f) :=
    contDiff_bmdvoPhaseFeedback B K D hy hdy hf hT hf_per hf_pos_bd hstrict
  have hmk_cd : ContDiff ℝ 1 (mkStateCLM (n := n)) := mkStateCLM.contDiff.of_le le_top
  have hG_cd : ContDiff ℝ 1 G := hfb_cd.neg.comp hmk_cd
  have hG_fderiv_cont : Continuous (fderiv ℝ G) := (contDiff_one_iff_fderiv.mp hG_cd).2
  have hG_diff : Differentiable ℝ G := hG_cd.differentiable one_ne_zero
  have hG_per : ∀ x φ, G (x, φ + T) = G (x, φ) := fun x φ ↦ by
    simpa only [G, mkStateCLM_apply, ← bmdvoDistPhi_def] using
      periodic_bmdvoDistPhi B K D yMin yMax dyMax hf_per x φ
  have hper_f : ∀ x : EuclideanSpace ℝ (Fin (2 * n)),
      Function.Periodic (fun φ ↦ fderiv ℝ G (x, φ)) T := fun x φ ↦ by
    let shift : EuclideanSpace ℝ (Fin (2 * n)) × ℝ → EuclideanSpace ℝ (Fin (2 * n)) × ℝ :=
      fun p ↦ (p.1, p.2 + T)
    have hsh_eq : shift = fun p ↦ p + ((0 : EuclideanSpace ℝ (Fin (2 * n))), T) := by
      ext p <;> simp [shift]
    have hsh_fderiv : HasFDerivAt shift (ContinuousLinearMap.id ℝ _) (x, φ) := by
      rw [hsh_eq]
      exact (hasFDerivAt_id (x, φ)).add_const (0, T)
    have hcomp : HasFDerivAt (G ∘ shift)
        ((fderiv ℝ G (x, φ + T)).comp (ContinuousLinearMap.id ℝ _)) (x, φ) :=
      (hG_diff (x, φ + T)).hasFDerivAt.comp (x, φ) hsh_fderiv
    have hG_comp : G ∘ shift = G := funext fun p ↦ hG_per p.1 p.2
    rw [hG_comp, ContinuousLinearMap.comp_id] at hcomp
    exact hcomp.fderiv.symm
  let K₀ : Set (EuclideanSpace ℝ (Fin (2 * n)) × ℝ) := Metric.closedBall 0 M_x0 ×ˢ Icc 0 T
  have hK₀_compact : IsCompact K₀ := (isCompact_closedBall 0 M_x0).prod isCompact_Icc
  obtain ⟨M, hM⟩ :=
    (hK₀_compact.image_of_continuousOn hG_fderiv_cont.continuousOn).exists_bound_of_continuousOn
      continuousOn_id
  let L_xphi : ℝ := max M 0
  have hL_nn : 0 ≤ L_xphi := le_max_right _ _
  have hderiv_bd : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) M_x0,
      ∀ φ : ℝ, ‖fderiv ℝ G (x, φ)‖ ≤ L_xphi := by
    intro x hx φ
    obtain ⟨τ, hτ, k, hk_eq⟩ := exists_shift_mem_Ico hT φ
    have hp_mem : (x, τ) ∈ K₀ := ⟨hx, Ico_subset_Icc_self hτ⟩
    have heq : fderiv ℝ G (x, φ) = fderiv ℝ G (x, τ) := by
      rw [← hk_eq]; exact (periodic_add_int_mul (hper_f x) φ k).symm
    rw [heq]
    exact le_trans (by simpa using hM (fderiv ℝ G (x, τ)) ⟨(x, τ), hp_mem, rfl⟩) (le_max_left _ _)
  let inlCLM : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) × ℝ :=
    ContinuousLinearMap.inl ℝ _ _
  have hinl_norm : ‖inlCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [inlCLM]
  refine ⟨L_xphi, hL_nn, fun x₁ hx₁ x₂ hx₂ φ ↦ ?_⟩
  have hg_deriv : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) M_x0,
      HasFDerivWithinAt (fun w ↦ G (w, φ)) ((fderiv ℝ G (u, φ)).comp inlCLM)
        (Metric.closedBall 0 M_x0) u := fun u _ ↦ by
    have hline : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (2 * n)) ↦ (w, φ)) inlCLM u := by
      simpa [inlCLM] using
        inlCLM.hasFDerivAt.add_const ((0 : EuclideanSpace ℝ (Fin (2 * n))), φ)
    exact ((hG_diff (u, φ)).hasFDerivAt.comp u hline).hasFDerivWithinAt
  have hg_bd : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) M_x0,
      ‖(fderiv ℝ G (u, φ)).comp inlCLM‖ ≤ L_xphi := fun u hu ↦
    ((fderiv ℝ G (u, φ)).opNorm_comp_le inlCLM).trans
      (by
        simpa only [mul_one] using
          mul_le_mul (hderiv_bd u hu φ) hinl_norm (norm_nonneg _) hL_nn)
  have hmvt := (convex_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n)))
    M_x0).norm_image_sub_le_of_norm_hasFDerivWithin_le hg_deriv hg_bd hx₁ hx₂
  rw [Real.norm_eq_abs, abs_sub_comm, norm_sub_rev] at hmvt
  simpa only [G, mkStateCLM_apply, ← bmdvoDistPhi_def] using hmvt

private lemma bmdvoDistPhi_bound_on {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    (M_x0 : ℝ) :
    ∃ M_phi : ℝ, 0 ≤ M_phi ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) M_x0, ∀ φ : ℝ,
        |bmdvoDistPhi B K D yMin yMax dyMax f (mkState x φ)| ≤ M_phi := by
  let G : EuclideanSpace ℝ (Fin (2 * n)) × ℝ → ℝ :=
    fun p ↦ -bmdvoPhaseFeedback B K D yMin yMax dyMax f (mkStateCLM p)
  have hfb_cont : Continuous (bmdvoPhaseFeedback B K D yMin yMax dyMax f) :=
    (contDiff_bmdvoPhaseFeedback B K D hy hdy hf hT hf_per hf_pos_bd hstrict).continuous
  have hG_cont : Continuous G := hfb_cont.neg.comp mkStateCLM.continuous
  let K₀ : Set (EuclideanSpace ℝ (Fin (2 * n)) × ℝ) := Metric.closedBall 0 M_x0 ×ˢ Icc 0 T
  have hK₀_compact : IsCompact K₀ := (isCompact_closedBall 0 M_x0).prod isCompact_Icc
  obtain ⟨M, hM⟩ :=
    (hK₀_compact.image_of_continuousOn hG_cont.continuousOn).exists_bound_of_continuousOn
      continuousOn_id
  refine ⟨max M 0, le_max_right _ _, fun x hx φ ↦ ?_⟩
  obtain ⟨τ, hτ, k, hk_eq⟩ := exists_shift_mem_Ico hT φ
  have heq : bmdvoDistPhi B K D yMin yMax dyMax f (mkState x φ) =
      bmdvoDistPhi B K D yMin yMax dyMax f (mkState x τ) := by
    rw [← hk_eq]
    exact (periodic_add_int_mul (periodic_bmdvoDistPhi B K D yMin yMax dyMax hf_per x) φ k).symm
  rw [heq, bmdvoDistPhi_def]
  have hG_bd : ‖G (x, τ)‖ ≤ max M 0 :=
    le_trans (by simpa using hM (G (x, τ)) ⟨(x, τ), ⟨hx, Ico_subset_Icc_self hτ⟩, rfl⟩)
      (le_max_left _ _)
  simpa [G, mkStateCLM_apply, Real.norm_eq_abs] using hG_bd

private lemma bmdvoDist_lipschitz_in_phase_on {n : ℕ}
    (B K D : Matrix (Fin n) (Fin n) ℝ)
    (hB_diag : B.IsDiag) (hK_diag : K.IsDiag) (hD_diag : D.IsDiag)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    {M_phi : ℝ} {x : EuclideanSpace ℝ (Fin (2 * n))}
    (hphi_bd : ∀ r : ℝ, |bmdvoDistPhi B K D yMin yMax dyMax f (mkState x r)| ≤ M_phi)
    (τ τ' : ℝ) :
    |bmdvoDist B K D yMin yMax dyMax f x τ - bmdvoDist B K D yMin yMax dyMax f x τ'| ≤
      M_phi * |τ - τ'| := by
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ ↦ (bmdvoDist_hasDerivAt_phase B K D hB_diag hK_diag hD_diag hy hdy hf hT hf_per
        hf_pos_bd hstrict x r).hasDerivWithinAt)
      (fun r _ ↦ by simpa only [Real.norm_eq_abs] using hphi_bd r)
      trivial trivial

private lemma vfShape_bound_on {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    (M_x0 : ℝ) :
    ∃ M_x : ℝ, 0 ≤ M_x ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) M_x0, ∀ γ φ : ℝ,
        ‖stateShape (bmdvoVectorField B K D γ yMin yMax dyMax f (mkState x φ))‖ ≤ M_x := by
  let vfShape : EuclideanSpace ℝ (Fin (2 * n)) × ℝ → EuclideanSpace ℝ (Fin (2 * n)) :=
    fun p ↦ stateShape (bmdvoVectorField B K D 0 yMin yMax dyMax f (mkStateCLM p))
  have hvf_cont : Continuous (bmdvoVectorField B K D 0 yMin yMax dyMax f) :=
    (contDiff_bmdvoVectorField B K D 0 hy hdy hf hT hf_per hf_pos_bd hstrict).continuous
  have hvs_cont : Continuous vfShape :=
    (stateShapeCLM.continuous.comp hvf_cont).comp mkStateCLM.continuous
  have hvs_per : ∀ x : EuclideanSpace ℝ (Fin (2 * n)),
      Function.Periodic (fun φ ↦ vfShape (x, φ)) T := fun x φ ↦ by
    have hvf := congrArg stateShape
      (periodic_phase_bmdvoVectorField B K D 0 yMin yMax dyMax hf_per (mkState x φ))
    simpa only [vfShape, mkStateCLM_apply, stateShape_mkState, statePhase_mkState] using hvf
  let K₀ : Set (EuclideanSpace ℝ (Fin (2 * n)) × ℝ) := Metric.closedBall 0 M_x0 ×ˢ Icc 0 T
  have hK₀_compact : IsCompact K₀ := (isCompact_closedBall 0 M_x0).prod isCompact_Icc
  obtain ⟨M, hM⟩ :=
    (hK₀_compact.image_of_continuousOn hvs_cont.continuousOn).exists_bound_of_continuousOn
      continuousOn_id
  refine ⟨max M 0, le_max_right _ _, fun x hx γ φ ↦ ?_⟩
  have hγ0 : stateShape (bmdvoVectorField B K D γ yMin yMax dyMax f (mkState x φ)) =
      vfShape (x, φ) := by
    dsimp [vfShape]
    rw [stateShape_bmdvoVectorField, stateShape_bmdvoVectorField]
  obtain ⟨τ, hτ, k, hk_eq⟩ := exists_shift_mem_Ico hT φ
  have hsh : vfShape (x, φ) = vfShape (x, τ) := by
    rw [← hk_eq]; exact (periodic_add_int_mul (hvs_per x) φ k).symm
  rw [hγ0, hsh]
  exact le_trans (by simpa using hM (vfShape (x, τ)) ⟨(x, τ), ⟨hx, Ico_subset_Icc_self hτ⟩, rfl⟩)
    (le_max_left _ _)

private lemma bmdvoDistPhi_target_eq_zero {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    (τ : ℝ) :
    bmdvoDistPhi B K D yMin yMax dyMax f (mkState (bmdvoTarget yMin yMax dyMax f τ) τ) = 0 := by
  obtain ⟨_, _, _, _, _, _, h_target, _⟩ :=
    psiDefinable_strict hy hdy hf hT hf_per hf_pos_bd hstrict
  have he1 : bmdvoErr1 yMin yMax f (mkState (bmdvoTarget yMin yMax dyMax f τ) τ) = 0 := by
    simp
  have he2 : bmdvoErr2 yMin yMax dyMax f (mkState (bmdvoTarget yMin yMax dyMax f τ) τ) = 0 := by
    simp [h_target τ]
  rw [bmdvoDistPhi_def, bmdvoPhaseFeedback_def, he1, he2]
  simp

private lemma bmdvoDistPhi_mono_on_Icc {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    (x : EuclideanSpace ℝ (Fin (2 * n))) {a b μ : ℝ}
    (hderiv_ge : ∀ r ∈ Icc a b, μ ≤ bmdvoDistPhiPhi B K D yMin yMax dyMax f (mkState x r))
    {τ₁ τ₂ : ℝ} (hτ₁ : a ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (hτ₂ : τ₂ ≤ b) :
    μ * (τ₂ - τ₁) ≤
      bmdvoDistPhi B K D yMin yMax dyMax f (mkState x τ₂) -
        bmdvoDistPhi B K D yMin yMax dyMax f (mkState x τ₁) := by
  let g : ℝ → ℝ := fun r ↦ μ * r - bmdvoDistPhi B K D yMin yMax dyMax f (mkState x r)
  have hphi_deriv : ∀ r : ℝ,
      HasDerivAt (fun s ↦ bmdvoDistPhi B K D yMin yMax dyMax f (mkState x s))
        (bmdvoDistPhiPhi B K D yMin yMax dyMax f (mkState x r)) r := fun r ↦
    bmdvoDistPhi_hasDerivAt_phase B K D hy hdy hf hT hf_per hf_pos_bd hstrict x r
  have hg_cont : ContinuousOn g (Icc τ₁ τ₂) :=
    ((continuous_const.mul continuous_id).sub
      (continuous_iff_continuousAt.mpr fun r ↦ (hphi_deriv r).continuousAt)).continuousOn
  have hg_deriv : ∀ r ∈ Ico τ₁ τ₂,
      HasDerivWithinAt g (μ - bmdvoDistPhiPhi B K D yMin yMax dyMax f (mkState x r))
        (Ici r) r := fun r _ ↦
    (((hasDerivAt_id r).const_mul μ).sub (hphi_deriv r)).congr_deriv (by simp)
      |>.hasDerivWithinAt
  have hg_nonpos : ∀ r ∈ Ico τ₁ τ₂,
      μ - bmdvoDistPhiPhi B K D yMin yMax dyMax f (mkState x r) ≤ -(0 : ℝ) * g r := fun r hr ↦ by
    have h1 := hderiv_ge r ⟨hτ₁.trans hr.1, hr.2.le.trans hτ₂⟩
    rw [neg_zero, zero_mul]
    linarith only [h1]
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    hg_cont hg_deriv hg_nonpos ⟨hτ₁₂, le_rfl⟩
  dsimp [g] at hle
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hle
  linarith only [hle]

private lemma bmdvoPhase_stay_in_basin {n : ℕ}
    (B K D : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n)) (f : ℝ → EuclideanSpace ℝ (Fin n))
    {t₀ Δt τStar μ r_ext C_0 δ L_xphi M_x M_x0 : ℝ}
    (hμ : 0 < μ) (hr_ext : 0 < r_ext) (hγ_pos : 0 < γ) (hγ_bar : 8 / (μ * r_ext) ≤ γ)
    (hΔt_bar : L_xphi * M_x * Δt ≤ μ * r_ext / 8) (hC0δ_le : C_0 * δ ≤ μ * r_ext / 8)
    (hL_xphi : 0 ≤ L_xphi) (hM_x : 0 ≤ M_x)
    {z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))}
    (hz : IsForwardSolutionOn (bmdvoVectorField B K D γ yMin yMax dyMax f) z t₀)
    (hx_ball : ∀ s ≥ t₀,
      stateShape (z s) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) M_x0)
    (hx_step : ∀ s₁ s₂ : ℝ, t₀ ≤ s₁ → s₁ ≤ s₂ →
      ‖stateShape (z s₂) - stateShape (z s₁)‖ ≤ M_x * (s₂ - s₁))
    (hphi_star : |bmdvoDistPhi B K D yMin yMax dyMax f (mkState (stateShape (z t₀)) τStar)| ≤
      C_0 * δ)
    (hphi_lip_x : ∀ x₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) M_x0,
      ∀ x₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) M_x0, ∀ φ : ℝ,
        |bmdvoDistPhi B K D yMin yMax dyMax f (mkState x₁ φ) -
          bmdvoDistPhi B K D yMin yMax dyMax f (mkState x₂ φ)| ≤ L_xphi * ‖x₁ - x₂‖)
    (hpsi_mono : ∀ τ₁ τ₂ : ℝ,
      min τStar (statePhase (z t₀)) - r_ext ≤ τ₁ → τ₁ ≤ τ₂ →
      τ₂ ≤ max τStar (statePhase (z t₀)) + r_ext →
      μ * (τ₂ - τ₁) ≤
        bmdvoDistPhi B K D yMin yMax dyMax f (mkState (stateShape (z t₀)) τ₂) -
          bmdvoDistPhi B K D yMin yMax dyMax f (mkState (stateShape (z t₀)) τ₁)) :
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
      (1 - γ * bmdvoDistPhi B K D yMin yMax dyMax f (z tStar)) tStar := by
    have hzd : HasDerivAt z (bmdvoVectorField B K D γ yMin yMax dyMax f (z tStar)) tStar :=
      (hz.2 tStar hs_star_icc.1).hasDerivAt (Ici_mem_nhds ht₀_lt)
    have h := statePhaseCLM.hasFDerivAt.comp_hasDerivAt tStar hzd
    refine h.congr_deriv ?_
    simp only [statePhaseCLM_apply, statePhase_bmdvoVectorField, bmdvoDistPhi_def]
    ring
  have hlip_tStar : |bmdvoDistPhi B K D yMin yMax dyMax f (z tStar) -
      bmdvoDistPhi B K D yMin yMax dyMax f (mkState (stateShape (z t₀)) (statePhase (z tStar)))| ≤
      μ * r_ext / 8 := by
    calc |bmdvoDistPhi B K D yMin yMax dyMax f (z tStar) -
          bmdvoDistPhi B K D yMin yMax dyMax f (mkState (stateShape (z t₀)) (statePhase (z tStar)))|
        = |bmdvoDistPhi B K D yMin yMax dyMax f
              (mkState (stateShape (z tStar)) (statePhase (z tStar))) -
            bmdvoDistPhi B K D yMin yMax dyMax f
              (mkState (stateShape (z t₀)) (statePhase (z tStar)))| := by
          conv_lhs =>
            rw [← mkState_stateShape_statePhase (z tStar)]
            simp only [statePhase_mkState]
      _ ≤ L_xphi * ‖stateShape (z tStar) - stateShape (z t₀)‖ :=
          hphi_lip_x _ (hx_ball tStar hs_star_icc.1) _ (hx_ball t₀ le_rfl) _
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
        bmdvoDistPhi B K D yMin yMax dyMax f
          (mkState (stateShape (z t₀)) (statePhase (z tStar))) := by
      rw [hb_eq]
      have h1 : μ * (r_ext / 2) ≤ μ * (b' - τStar) := mul_le_mul_of_nonneg_left hgap hμ.le
      have h2 := (abs_le.mp hphi_star).1
      linarith only [hmono, h1, h2, hC0δ_le]
    have hphi_pos : μ * r_ext / 4 ≤ bmdvoDistPhi B K D yMin yMax dyMax f (z tStar) := by
      have h1 := (abs_le.mp hlip_tStar).1
      linarith only [hpsi_b, h1]
    have hderiv_neg : 1 - γ * bmdvoDistPhi B K D yMin yMax dyMax f (z tStar) ≤ -1 := by
      have hprod : 2 ≤ γ * bmdvoDistPhi B K D yMin yMax dyMax f (z tStar) := by
        calc (2 : ℝ) = (8 / (μ * r_ext)) * (μ * r_ext / 4) := by
              field_simp [hμ.ne', hr_ext.ne']
              norm_num
          _ ≤ γ * bmdvoDistPhi B K D yMin yMax dyMax f (z tStar) := by gcongr
      linarith only [hprod]
    have : (𝓝[<] tStar).NeBot := inferInstance
    have hslope_nn : ∀ᶠ s in 𝓝[<] tStar,
        0 ≤ (statePhase (z s) - statePhase (z tStar)) / (s - tStar) := by
      filter_upwards [Ioo_mem_nhdsLT ht₀_lt] with s hs
      have hs_lt : statePhase (z s) < b' := (hIco_mem s ⟨hs.1.le, hs.2⟩).2
      rw [hb_eq]
      exact div_nonneg_of_nonpos (sub_nonpos.mpr hs_lt.le) (sub_neg.mpr hs.2).le
    have htend_slope : Tendsto (fun s ↦ (statePhase (z s) - statePhase (z tStar)) / (s - tStar))
        (𝓝[<] tStar) (𝓝 (1 - γ * bmdvoDistPhi B K D yMin yMax dyMax f (z tStar))) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hderiv_tStar).mono_left
        (nhdsWithin_mono tStar (fun s (hs : s ∈ Iio tStar) ↦ ne_of_lt hs))
      refine h1.congr' (eventually_nhdsWithin_of_forall fun s (hs : s < tStar) ↦ ?_)
      rw [slope_def_field]
    have h0_le : 0 ≤ 1 - γ * bmdvoDistPhi B K D yMin yMax dyMax f (z tStar) :=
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
    have hpsi_a : bmdvoDistPhi B K D yMin yMax dyMax f
        (mkState (stateShape (z t₀)) (statePhase (z tStar))) ≤ -(3 * μ * r_ext / 8) := by
      rw [ha_eq]
      have h1 : μ * (r_ext / 2) ≤ μ * (τStar - a') := mul_le_mul_of_nonneg_left hgap hμ.le
      have h2 := (abs_le.mp hphi_star).2
      linarith only [hmono, h1, h2, hC0δ_le]
    have hphi_neg : bmdvoDistPhi B K D yMin yMax dyMax f (z tStar) ≤ -(μ * r_ext / 4) := by
      have h1 := (abs_le.mp hlip_tStar).2
      linarith only [hpsi_a, h1]
    have hderiv_pos : 1 ≤ 1 - γ * bmdvoDistPhi B K D yMin yMax dyMax f (z tStar) := by
      have hneg : bmdvoDistPhi B K D yMin yMax dyMax f (z tStar) ≤ 0 :=
        hphi_neg.trans (neg_nonpos.mpr (by positivity))
      have hprod : γ * bmdvoDistPhi B K D yMin yMax dyMax f (z tStar) ≤ 0 :=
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
        (𝓝[<] tStar) (𝓝 (1 - γ * bmdvoDistPhi B K D yMin yMax dyMax f (z tStar))) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hderiv_tStar).mono_left
        (nhdsWithin_mono tStar (fun s (hs : s ∈ Iio tStar) ↦ ne_of_lt hs))
      refine h1.congr' (eventually_nhdsWithin_of_forall fun s (hs : s < tStar) ↦ ?_)
      rw [slope_def_field]
    have hle_0 : 1 - γ * bmdvoDistPhi B K D yMin yMax dyMax f (z tStar) ≤ 0 :=
      le_of_tendsto htend_slope hslope_np
    linarith only [hderiv_pos, hle_0]

private lemma tendsto_log_dwell_zero_lc {μ : ℝ} (hμ : 0 < μ) :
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

end BoundedOutputLimitCycleHelpers

section BoundedOutputLimitCycle

/-- Repair 3 for Part 3 of Theorem 3:
for any regular $T$-periodic $\mathcal{C}^3$ curve $\boldsymbol{f} \in \mathcal{Q}$ satisfying
strict Eq. (17) ($\boldsymbol{f}^\prime(\varphi) \neq \mathbf{0}$ or
$\boldsymbol{f}^{\prime\prime}(\varphi) \neq \mathbf{0}$ everywhere), there exist $d_0 > 0$ and
$\mu > 0$ such that on $\{z : V_3(z) \le d_0\}$:
1. $\mathrm{d}_\varphi(z(t))^2$ contracts exponentially at rate $\gamma \mu$ to an $O(1/\gamma^2)$
   steady-state residual, and
2. for every $\varepsilon > 0$, there exist $\gamma_0 > 0$ and $\delta > 0$ such that for all
   $\gamma \ge \gamma_0$, trajectories initialized within $\delta$ of
   $\mathcal{P}_{\boldsymbol{f}}$ with initial phase in the convex projection basin around a
   closest point remain within $\varepsilon$ of $\mathcal{P}_{\boldsymbol{f}}$ for all
   $t \ge t_0$. -/
theorem bmdvo_highGain_phaseLocking_and_os {n : ℕ}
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
    ∃ (d₀ μ C_res : ℝ), 0 < d₀ ∧ 0 < μ ∧ 0 ≤ C_res ∧
      (∀ (γ : ℝ), 0 < γ → ∀ (t₀ : ℝ) (z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1))),
        IsForwardSolutionOn (bmdvoVectorField B K D γ yMin yMax dyMax f) z t₀ →
          lyapunovV3 B K D yMin yMax dyMax f (z t₀) ≤ d₀ →
            ∀ t ≥ t₀, bmdvoDistPhi B K D yMin yMax dyMax f (z t) ^ 2 ≤
              bmdvoDistPhi B K D yMin yMax dyMax f (z t₀) ^ 2 * Real.exp (-γ * μ * (t - t₀)) +
                C_res / γ ^ 2) ∧
      (∀ ε > 0, ∃ γ₀ > 0, ∃ δ > 0, ∀ γ ≥ γ₀, ∀ t₀ ≥ (0 : ℝ),
        ∀ z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)),
          IsForwardSolutionOn (bmdvoVectorField B K D γ yMin yMax dyMax f) z t₀ →
            (∃ τStar : ℝ,
              orbitDist (stateShape (z t₀)) (bmdvoTarget yMin yMax dyMax f) =
                dist (stateShape (z t₀)) (bmdvoTarget yMin yMax dyMax f τStar) ∧
              orbitDist (stateShape (z t₀)) (bmdvoTarget yMin yMax dyMax f) < δ ∧
              ∀ τ ∈ uIcc τStar (statePhase (z t₀)),
                bmdvoDist B K D yMin yMax dyMax f (stateShape (z t₀)) τ ≤ d₀ / 2) →
            ∀ t ≥ t₀,
              orbitDist (stateShape (z t)) (bmdvoTarget yMin yMax dyMax f) < ε) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  obtain ⟨hfQ, _⟩ := psiDefinable_strict hy hdy hf2 hT hf_per hf_pos_bd hstrict
  obtain ⟨d₀, μ, C_err, hd₀, hμ, _, hbasin⟩ :=
    bmdvo_exists_regular_basin_constants B K D hB hK hD hB_diag hK_diag hD_diag hSchur hy hdy hf
      hT hf_per hf_pos_bd hstrict hreg
  refine ⟨d₀, μ, (C_err / μ) ^ 2, hd₀, hμ, by positivity, ?_, ?_⟩
  · exact fun γ hγ t₀ z hz hVt₀ t ht ↦
      bmdvoDistPhi_sq_decay B K D hB hB_diag hK_diag hD_diag hSchur hy hdy hf hT hf_per hf_pos_bd
        hstrict hμ hbasin hγ hz hVt₀ ht
  · intro ε hε
    obtain ⟨L_q, hLq_nn, hq_lip⟩ := norm_bmdvoTarget_sub_le hy hdy hf hT hf_per hfQ
    obtain ⟨m₁, m₂, hm₁, hm₂, hbdV⟩ :=
      lyapunovV3_quadratic_bounds hB hK hD hB_diag hK_diag hD_diag hSchur hy hdy hf2 hT hf_per
        hf_pos_bd hstrict
    have hgp_cont := (contDiff_bmdvoDesiredPos hy (hf.of_le (by decide)) hfQ).continuous
    have hgv_cont := (contDiff_bmdvoDesiredVel hdy hf2 hfQ).continuous
    have htarg_cont : Continuous (bmdvoTarget yMin yMax dyMax f) :=
      mkShapeCLM.continuous.comp (hgp_cont.prodMk hgv_cont)
    obtain ⟨M_q, hMq_nn, hMq⟩ :=
      periodic_bounded_norm htarg_cont hT (periodic_bmdvoTarget yMin yMax dyMax hf_per)
    let M_x0 : ℝ := max (1 + M_q) (Real.sqrt (d₀ / m₁) + M_q) + 1
    obtain ⟨L_xphi, hLxphi_nn, hphi_lip_x⟩ :=
      bmdvoDistPhi_lipschitz_in_shape_on B K D hy hdy hf hT hf_per hf_pos_bd hstrict M_x0
    obtain ⟨M_phi_max, hMphi_nn, hphi_bd_on⟩ :=
      bmdvoDistPhi_bound_on B K D hy hdy hf hT hf_per hf_pos_bd hstrict M_x0
    obtain ⟨M_x, hMx_nn, hvf_bd_on⟩ :=
      vfShape_bound_on B K D hy hdy hf hT hf_per hf_pos_bd hstrict M_x0
    let C_0 : ℝ := L_xphi
    let L_dist : ℝ := M_phi_max
    let r_ext : ℝ := d₀ / (2 * (L_dist + 1))
    let C_1 : ℝ := Real.sqrt (m₂ / m₁)
    let δ : ℝ := min (min 1 (ε / 4))
      (min (μ * r_ext / (8 * (C_0 + 1)))
        (ε / (4 * (C_1 + 1) * (1 + L_q * (C_0 / μ + 1)))))
    let η_dt : ℝ := min (min (μ * r_ext / (8 * (L_xphi * M_x + 1))) (ε / (4 * (M_x + 1))))
      (ε / (4 * (C_1 + 1) * (M_x + L_q * (L_xphi * M_x / μ) + 1)))
    have hC0_nn : 0 ≤ C_0 := hLxphi_nn
    have hLdist_nn : 0 ≤ L_dist := hMphi_nn
    have hr_ext_pos : 0 < r_ext := by dsimp [r_ext]; positivity
    have hC1_nn : 0 ≤ C_1 := Real.sqrt_nonneg _
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hη_dt_pos : 0 < η_dt := by dsimp [η_dt]; positivity
    have hδ_le_one : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le_eps4 : δ ≤ ε / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_le_bar : δ ≤ μ * r_ext / (8 * (C_0 + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hδ_le_t1 : δ ≤ ε / (4 * (C_1 + 1) * (1 + L_q * (C_0 / μ + 1))) :=
      (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨γ₁, hγ₁⟩ := Metric.tendsto_atTop.mp (tendsto_log_dwell_zero_lc hμ) η_dt hη_dt_pos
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
    have hanti := lyapunovV3_antitone_of_forward hB hB_diag hK_diag hD_diag hSchur hy hdy hγ_pos.le
      hf2 hT hf_per hf_pos_bd hstrict hz
    have hVt₀_le : lyapunovV3 B K D yMin yMax dyMax f (z t₀) ≤ d₀ / 2 := by
      rw [← mkState_stateShape_statePhase (z t₀), ← bmdvoDist_def]
      exact hbasin0 (statePhase (z t₀)) (@right_mem_uIcc ℝ _ τStar (statePhase (z t₀)))
    have hV_le_d₀ : ∀ s ≥ t₀, lyapunovV3 B K D yMin yMax dyMax f (z s) ≤ d₀ := fun s hs ↦
      (hanti le_rfl hs hs).trans (by linarith only [hVt₀_le, hd₀])
    have hx_ball : ∀ s ≥ t₀,
        stateShape (z s) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) M_x0 := by
      intro s hs
      have h1 := (hbdV (z s)).1
      have h2 := hV_le_d₀ s hs
      have hsq : ‖stateShape (z s) - bmdvoTarget yMin yMax dyMax f (statePhase (z s))‖ ^ 2 ≤
          d₀ / m₁ := by
        rw [le_div_iff₀ hm₁]
        linarith only [h1, h2]
      have hdiff : ‖stateShape (z s) - bmdvoTarget yMin yMax dyMax f (statePhase (z s))‖ ≤
          Real.sqrt (d₀ / m₁) := by
        refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt (div_pos hd₀ hm₁).le]
        exact hsq
      have hnorm : ‖stateShape (z s)‖ ≤ M_x0 := by
        calc ‖stateShape (z s)‖
            = ‖(stateShape (z s) - bmdvoTarget yMin yMax dyMax f (statePhase (z s))) +
                bmdvoTarget yMin yMax dyMax f (statePhase (z s))‖ := by abel_nf
          _ ≤ ‖stateShape (z s) - bmdvoTarget yMin yMax dyMax f (statePhase (z s))‖ +
                ‖bmdvoTarget yMin yMax dyMax f (statePhase (z s))‖ := norm_add_le _ _
          _ ≤ Real.sqrt (d₀ / m₁) + M_q := add_le_add hdiff (hMq _)
          _ ≤ M_x0 := by
              dsimp [M_x0]
              linarith only [le_max_right (1 + M_q) (Real.sqrt (d₀ / m₁) + M_q)]
      simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
    have hq_ball : ∀ τ : ℝ,
        bmdvoTarget yMin yMax dyMax f τ ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) M_x0 := fun τ ↦ by
      have hnorm : ‖bmdvoTarget yMin yMax dyMax f τ‖ ≤ M_x0 := by
        calc ‖bmdvoTarget yMin yMax dyMax f τ‖ ≤ M_q := hMq τ
          _ ≤ 1 + M_q := by linarith only
          _ ≤ M_x0 := by
              dsimp [M_x0]
              linarith only [le_max_left (1 + M_q) (Real.sqrt (d₀ / m₁) + M_q)]
      simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
    have hx_step : ∀ s₁ s₂ : ℝ, t₀ ≤ s₁ → s₁ ≤ s₂ →
        ‖stateShape (z s₂) - stateShape (z s₁)‖ ≤ M_x * (s₂ - s₁) := by
      intro s₁ s₂ hs₁ hs₁₂
      have hsh_deriv : ∀ r ∈ Ici t₀, HasDerivWithinAt (fun u ↦ stateShape (z u))
          (stateShape (bmdvoVectorField B K D γ yMin yMax dyMax f (z r))) (Ici t₀) r :=
        fun r hr ↦ by
          have h := stateShapeCLM.hasFDerivAt.comp_hasDerivWithinAt r (hz.2 r hr)
          simpa only [Function.comp_def, stateShapeCLM_apply] using h
      have hbd_r : ∀ r ∈ Ici t₀,
          ‖stateShape (bmdvoVectorField B K D γ yMin yMax dyMax f (z r))‖ ≤ M_x := fun r hr ↦ by
        have h := hvf_bd_on (stateShape (z r)) (hx_ball r hr) γ (statePhase (z r))
        simpa only [mkState_stateShape_statePhase] using h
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
      exact mul_le_div_of_le_div_mul_add_one_lc (L_xphi * M_x) (μ * r_ext) 8 Δt h1
        (mul_nonneg hLxphi_nn hMx_nn) (by norm_num) hΔt_pos.le
    have hΔt_eps4 : M_x * Δt ≤ ε / 4 := by
      have h1 : Δt ≤ ε / (4 * (M_x + 1)) :=
        (hΔt_bd.trans (min_le_left _ _)).trans (min_le_right _ _)
      exact mul_le_div_of_le_div_mul_add_one_lc M_x ε 4 Δt h1 hMx_nn (by norm_num) hΔt_pos.le
    have hΔt_t1 : (M_x + L_q * (L_xphi * M_x / μ)) * Δt ≤ ε / (4 * (C_1 + 1)) := by
      have h1 : Δt ≤ ε / (4 * (C_1 + 1) * (M_x + L_q * (L_xphi * M_x / μ) + 1)) :=
        hΔt_bd.trans (min_le_right _ _)
      exact mul_le_div_of_le_div_mul_add_one_lc (M_x + L_q * (L_xphi * M_x / μ)) ε
        (4 * (C_1 + 1)) Δt h1 (by positivity) (by positivity) hΔt_pos.le
    have hdist0 : ‖stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f τStar‖ < δ := by
      rwa [← dist_eq_norm, ← hτStar_eq]
    have hdist_ext : ∀ τ : ℝ,
        (∃ τ' ∈ uIcc τStar (statePhase (z t₀)), |τ - τ'| ≤ r_ext) →
        bmdvoDist B K D yMin yMax dyMax f (stateShape (z t₀)) τ ≤ d₀ := by
      rintro τ ⟨τ', hτ', hττ'⟩
      have hlip_dist := bmdvoDist_lipschitz_in_phase_on B K D hB_diag hK_diag hD_diag hy hdy hf2 hT
        hf_per hf_pos_bd hstrict (hphi_bd_on (stateShape (z t₀)) (hx_ball t₀ le_rfl)) τ τ'
      have h1 := hbasin0 τ' hτ'
      have h2 := (abs_le.mp hlip_dist).2
      have h3 : L_dist * |τ - τ'| ≤ d₀ / 2 :=
        mul_le_div_of_le_div_mul_add_one_lc L_dist d₀ 2 |τ - τ'| hττ' hLdist_nn (by norm_num)
          (abs_nonneg _)
      change bmdvoDist B K D yMin yMax dyMax f (stateShape (z t₀)) τ -
          bmdvoDist B K D yMin yMax dyMax f (stateShape (z t₀)) τ' ≤
        L_dist * |τ - τ'| at h2
      linarith only [h1, h2, h3]
    have hphi_star :
        |bmdvoDistPhi B K D yMin yMax dyMax f (mkState (stateShape (z t₀)) τStar)| ≤ C_0 * δ := by
      have hzero := bmdvoDistPhi_target_eq_zero B K D hy hdy hf2 hT hf_per hf_pos_bd hstrict τStar
      calc |bmdvoDistPhi B K D yMin yMax dyMax f (mkState (stateShape (z t₀)) τStar)|
          = |bmdvoDistPhi B K D yMin yMax dyMax f (mkState (stateShape (z t₀)) τStar) -
              bmdvoDistPhi B K D yMin yMax dyMax f
                (mkState (bmdvoTarget yMin yMax dyMax f τStar) τStar)| := by
            rw [hzero, sub_zero]
        _ ≤ L_xphi * ‖stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f τStar‖ :=
            hphi_lip_x _ (hx_ball t₀ le_rfl) _ (hq_ball τStar) τStar
        _ ≤ C_0 * δ := mul_le_mul_of_nonneg_left hdist0.le hC0_nn
    have hpsi_mono : ∀ τ₁ τ₂ : ℝ,
        min τStar (statePhase (z t₀)) - r_ext ≤ τ₁ → τ₁ ≤ τ₂ →
        τ₂ ≤ max τStar (statePhase (z t₀)) + r_ext →
        μ * (τ₂ - τ₁) ≤
          bmdvoDistPhi B K D yMin yMax dyMax f (mkState (stateShape (z t₀)) τ₂) -
            bmdvoDistPhi B K D yMin yMax dyMax f (mkState (stateShape (z t₀)) τ₁) := by
      intro τ₁ τ₂ hτ₁ hτ₁₂ hτ₂
      refine bmdvoDistPhi_mono_on_Icc B K D hy hdy hf hT hf_per hf_pos_bd hstrict
        (stateShape (z t₀)) (fun r hr ↦ ?_) hτ₁ hτ₁₂ hτ₂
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
      have hV_le : lyapunovV3 B K D yMin yMax dyMax f (mkState (stateShape (z t₀)) r) ≤ d₀ := by
        rw [← bmdvoDist_def]
        exact hdist_ext r hr_mem
      exact (hbasin (mkState (stateShape (z t₀)) r) hV_le).1
    have hC0δ_le : C_0 * δ ≤ μ * r_ext / 8 :=
      mul_le_div_of_le_div_mul_add_one_lc C_0 (μ * r_ext) 8 δ hδ_le_bar hC0_nn (by norm_num)
        hδ_pos.le
    have hγ_bar : 8 / (μ * r_ext) ≤ γ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hγ
    have hphase_stay := bmdvoPhase_stay_in_basin B K D γ yMin yMax dyMax f hμ hr_ext_pos hγ_pos
      hγ_bar hΔt_bar hC0δ_le hLxphi_nn hMx_nn hz hx_ball hx_step hphi_star hphi_lip_x hpsi_mono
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
    have hphi_t₁_bd :
        |bmdvoDistPhi B K D yMin yMax dyMax f (z t₁)| ≤ (M_phi_max + C_err / μ) / γ := by
      have hdecay := bmdvoDistPhi_sq_decay B K D hB hB_diag hK_diag hD_diag hSchur hy hdy hf hT
        hf_per hf_pos_bd hstrict hμ hbasin hγ_pos hz (by linarith only [hVt₀_le, hd₀]) ht₁_ge
      have hphi0_bd : |bmdvoDistPhi B K D yMin yMax dyMax f (z t₀)| ≤ M_phi_max := by
        simpa only [mkState_stateShape_statePhase] using
          hphi_bd_on (stateShape (z t₀)) (hx_ball t₀ le_rfl) (statePhase (z t₀))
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
      calc bmdvoDistPhi B K D yMin yMax dyMax f (z t₁) ^ 2
          ≤ bmdvoDistPhi B K D yMin yMax dyMax f (z t₀) ^ 2 * Real.exp (-γ * μ * (t₁ - t₀)) +
              (C_err / μ) ^ 2 / γ ^ 2 := hdecay
        _ ≤ M_phi_max ^ 2 * (1 / γ ^ 2) + (C_err / μ) ^ 2 / γ ^ 2 := by
            have hsq0 : bmdvoDistPhi B K D yMin yMax dyMax f (z t₀) ^ 2 ≤ M_phi_max ^ 2 := by
              rw [← sq_abs (bmdvoDistPhi B K D yMin yMax dyMax f (z t₀))]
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
          |bmdvoDistPhi B K D yMin yMax dyMax f (mkState (stateShape (z t₀)) (statePhase (z t₁))) -
            bmdvoDistPhi B K D yMin yMax dyMax f (mkState (stateShape (z t₀)) τStar)| := by
        rcases le_total τStar (statePhase (z t₁)) with hle | hle
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          exact (hpsi_mono τStar (statePhase (z t₁)) hτ_ab.1 hle ht₁_ab.2).trans (le_abs_self _)
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]
          exact (hpsi_mono (statePhase (z t₁)) τStar ht₁_ab.1 hle hτ_ab.2).trans (le_abs_self _)
      have hlip_t₁ : |bmdvoDistPhi B K D yMin yMax dyMax f
            (mkState (stateShape (z t₀)) (statePhase (z t₁))) -
          bmdvoDistPhi B K D yMin yMax dyMax f (z t₁)| ≤ L_xphi * M_x * Δt := by
        calc |bmdvoDistPhi B K D yMin yMax dyMax f
                (mkState (stateShape (z t₀)) (statePhase (z t₁))) -
              bmdvoDistPhi B K D yMin yMax dyMax f (z t₁)|
            = |bmdvoDistPhi B K D yMin yMax dyMax f
                  (mkState (stateShape (z t₀)) (statePhase (z t₁))) -
                bmdvoDistPhi B K D yMin yMax dyMax f
                  (mkState (stateShape (z t₁)) (statePhase (z t₁)))| := by
              conv_lhs =>
                rw [← mkState_stateShape_statePhase (z t₁)]
                simp only [statePhase_mkState]
          _ ≤ L_xphi * ‖stateShape (z t₀) - stateShape (z t₁)‖ :=
              hphi_lip_x _ (hx_ball t₀ le_rfl) _ (hx_ball t₁ ht₁_ge) _
          _ = L_xphi * ‖stateShape (z t₁) - stateShape (z t₀)‖ := by rw [norm_sub_rev]
          _ ≤ L_xphi * (M_x * (t₁ - t₀)) := by
              gcongr
              exact hx_step t₀ t₁ le_rfl ht₁_ge
          _ = L_xphi * M_x * Δt := by dsimp [t₁]; ring
      have htri : |bmdvoDistPhi B K D yMin yMax dyMax f
            (mkState (stateShape (z t₀)) (statePhase (z t₁))) -
          bmdvoDistPhi B K D yMin yMax dyMax f (mkState (stateShape (z t₀)) τStar)| ≤
          L_xphi * M_x * Δt + (M_phi_max + C_err / μ) / γ + C_0 * δ := by
        calc |bmdvoDistPhi B K D yMin yMax dyMax f
                (mkState (stateShape (z t₀)) (statePhase (z t₁))) -
              bmdvoDistPhi B K D yMin yMax dyMax f (mkState (stateShape (z t₀)) τStar)|
            = |(bmdvoDistPhi B K D yMin yMax dyMax f
                  (mkState (stateShape (z t₀)) (statePhase (z t₁))) -
                bmdvoDistPhi B K D yMin yMax dyMax f (z t₁)) +
                (bmdvoDistPhi B K D yMin yMax dyMax f (z t₁) -
                bmdvoDistPhi B K D yMin yMax dyMax f (mkState (stateShape (z t₀)) τStar))| := by
              ring_nf
          _ ≤ |bmdvoDistPhi B K D yMin yMax dyMax f
                  (mkState (stateShape (z t₀)) (statePhase (z t₁))) -
                bmdvoDistPhi B K D yMin yMax dyMax f (z t₁)| +
                |bmdvoDistPhi B K D yMin yMax dyMax f (z t₁) -
                bmdvoDistPhi B K D yMin yMax dyMax f (mkState (stateShape (z t₀)) τStar)| :=
              abs_add_le _ _
          _ ≤ |bmdvoDistPhi B K D yMin yMax dyMax f
                  (mkState (stateShape (z t₀)) (statePhase (z t₁))) -
                bmdvoDistPhi B K D yMin yMax dyMax f (z t₁)| +
                (|bmdvoDistPhi B K D yMin yMax dyMax f (z t₁)| +
                |bmdvoDistPhi B K D yMin yMax dyMax f (mkState (stateShape (z t₀)) τStar)|) :=
              add_le_add le_rfl (abs_sub _ _)
          _ ≤ L_xphi * M_x * Δt + (M_phi_max + C_err / μ) / γ + C_0 * δ := by
              linarith only [hlip_t₁, hphi_t₁_bd, hphi_star]
      refine le_of_mul_le_mul_left ?_ hμ
      calc μ * |statePhase (z t₁) - τStar|
          ≤ L_xphi * M_x * Δt + (M_phi_max + C_err / μ) / γ + C_0 * δ := hdiff_psi.trans htri
        _ = C_0 * δ + L_xphi * M_x * Δt + (M_phi_max + C_err / μ) / γ := by ring
        _ = μ * ((C_0 / μ) * δ + (L_xphi * M_x / μ) * Δt +
              (M_phi_max + C_err / μ) / (γ * μ)) := (mul_add_div_eq_lc hμ.ne' hγ_pos.ne').symm
    have herr_t₁ : ‖stateShape (z t₁) - bmdvoTarget yMin yMax dyMax f (statePhase (z t₁))‖ ≤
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
        exact mul_le_div_of_le_div_mul_add_one_lc (L_q * (M_phi_max + C_err / μ) / μ) ε
          (4 * (C_1 + 1)) (1 / γ) hinv (by positivity) (by positivity) (by positivity)
      calc ‖stateShape (z t₁) - bmdvoTarget yMin yMax dyMax f (statePhase (z t₁))‖
          = ‖(stateShape (z t₁) - stateShape (z t₀)) +
              ((stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f τStar) +
              (bmdvoTarget yMin yMax dyMax f τStar -
                bmdvoTarget yMin yMax dyMax f (statePhase (z t₁))))‖ := by abel_nf
        _ ≤ ‖stateShape (z t₁) - stateShape (z t₀)‖ +
              (‖stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f τStar‖ +
              ‖bmdvoTarget yMin yMax dyMax f τStar -
                bmdvoTarget yMin yMax dyMax f (statePhase (z t₁))‖) :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        _ ≤ M_x * Δt + (δ + L_q * |τStar - statePhase (z t₁)|) :=
            add_le_add (by simpa [t₁] using hx_step t₀ t₁ le_rfl ht₁_ge)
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
    · have horb : orbitDist (stateShape (z t)) (bmdvoTarget yMin yMax dyMax f) ≤
          dist (stateShape (z t)) (bmdvoTarget yMin yMax dyMax f τStar) :=
        orbitDist_le_dist _ _ _
      have hx_t : ‖stateShape (z t) - stateShape (z t₀)‖ ≤ M_x * Δt := by
        calc ‖stateShape (z t) - stateShape (z t₀)‖
            ≤ M_x * (t - t₀) := hx_step t₀ t le_rfl ht
          _ ≤ M_x * Δt := by
              gcongr
              dsimp [t₁] at ht_le; linarith only [ht_le]
      calc orbitDist (stateShape (z t)) (bmdvoTarget yMin yMax dyMax f)
          ≤ ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f τStar‖ := by
            simpa [dist_eq_norm] using horb
        _ = ‖(stateShape (z t) - stateShape (z t₀)) +
              (stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f τStar)‖ := by abel_nf
        _ ≤ ‖stateShape (z t) - stateShape (z t₀)‖ +
              ‖stateShape (z t₀) - bmdvoTarget yMin yMax dyMax f τStar‖ := norm_add_le _ _
        _ < M_x * Δt + δ := add_lt_add_of_le_of_lt hx_t hdist0
        _ ≤ ε / 4 + ε / 4 := add_le_add hΔt_eps4 hδ_le_eps4
        _ < ε := by linarith only [hε]
    · have horb : orbitDist (stateShape (z t)) (bmdvoTarget yMin yMax dyMax f) ≤
          dist (stateShape (z t)) (bmdvoTarget yMin yMax dyMax f (statePhase (z t))) :=
        orbitDist_le_dist _ _ _
      have hVt : lyapunovV3 B K D yMin yMax dyMax f (z t) ≤
          lyapunovV3 B K D yMin yMax dyMax f (z t₁) := hanti ht₁_ge ht ht_ge
      have h1 := (hbdV (z t)).1
      have h2 := (hbdV (z t₁)).2
      have hmatch_t : ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ ≤
          C_1 * ‖stateShape (z t₁) - bmdvoTarget yMin yMax dyMax f (statePhase (z t₁))‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        have hsq : ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ ^ 2 ≤
            (m₂ / m₁) *
              ‖stateShape (z t₁) - bmdvoTarget yMin yMax dyMax f (statePhase (z t₁))‖ ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hm₁]
          linarith only [hVt, h1, h2]
        calc ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ ^ 2
            ≤ (m₂ / m₁) *
                ‖stateShape (z t₁) - bmdvoTarget yMin yMax dyMax f (statePhase (z t₁))‖ ^ 2 := hsq
          _ = (C_1 *
                ‖stateShape (z t₁) - bmdvoTarget yMin yMax dyMax f (statePhase (z t₁))‖) ^ 2 := by
              dsimp [C_1]
              rw [mul_pow, Real.sq_sqrt (div_pos hm₂ hm₁).le]
      have hC1_lt : C_1 * (3 * ε / (4 * (C_1 + 1))) < ε := by
        have hpos : 0 < 4 * (C_1 + 1) := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith only [hε, hC1_nn]
      calc orbitDist (stateShape (z t)) (bmdvoTarget yMin yMax dyMax f)
          ≤ ‖stateShape (z t) - bmdvoTarget yMin yMax dyMax f (statePhase (z t))‖ := by
            simpa [dist_eq_norm] using horb
        _ ≤ C_1 * ‖stateShape (z t₁) - bmdvoTarget yMin yMax dyMax f (statePhase (z t₁))‖ :=
            hmatch_t
        _ ≤ C_1 * (3 * ε / (4 * (C_1 + 1))) := by gcongr
        _ < ε := hC1_lt

end BoundedOutputLimitCycle

end Papers.arxiv_2204_07766

end
