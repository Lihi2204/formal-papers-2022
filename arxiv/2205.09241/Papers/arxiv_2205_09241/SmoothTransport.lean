module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, Bahman Gharesifard,
   Andrea Bertozzi, Stanley Osher, "Neural ODE Control for Trajectory Approximation of
   Continuity Equation", arXiv:2205.09241 (v1), https://arxiv.org/abs/2205.09241. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09241.CubeKnotheRosenblatt

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Support
import PaperLib.Analysis.ODE.NonautonomousFlow
import PaperLib.MeasureTheory.OptimalTransport.ContinuityEquationSource
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Smooth-Transport Controllability via Knothe–Rosenblatt Diffeomorphism Flows

Proves the smooth-transport controllability theorem (Duprez–Morancey–Rossi 2019, Prop. 3.1,
invoked in Corollary 4.2 `\label{cor:appctr}` of `arXiv:2205.09241v1`): on
`EuclideanSpace ℝ (Fin d)`, any two compactly supported Lebesgue-absolutely-continuous probability
measures `μ₀, μf` can be steered within arbitrary `W₂`-tolerance `η > 0` on `[0, T]` (`T > 0`) by a
uniformly spatially Lipschitz, uniformly bounded vector field `V`.

Main theorem: `Papers.«arxiv-2205.09241».exists_smooth_vectorField_transport_wasserstein_le`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set Topology
open scoped BoundedContinuousFunction CompactlySupported ContDiff ENNReal NNReal

namespace Papers.arxiv_2205_09241

/-! ### 4. Pushforward, smooth Eulerian transport, and `W₂`-controllability -/

private theorem bij_cube_diffeo {d : ℕ} {M : ℝ} {S : FinR d → FinR d}
    (hS : IsCubeTriangularDiff d M S) (hout : ∀ x ∉ Q_pi d M, S x = x)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Bijective (fun x : FinR d ↦ (1 - s) • x + s • S x) := by
  have hbij := hS.bijOn_combo hs
  have h_out : ∀ x ∉ Q_pi d M, (1 - s) • x + s • S x = x := fun x hx ↦ by
    rw [hout x hx, ← add_smul, sub_add_cancel, one_smul]
  refine ⟨fun x₁ x₂ heq ↦ ?_, fun y ↦ ?_⟩
  · dsimp only at heq
    by_cases h₁ : x₁ ∈ Q_pi d M <;> by_cases h₂ : x₂ ∈ Q_pi d M
    · exact hbij.injOn h₁ h₂ heq
    · have h1 : (1 - s) • x₁ + s • S x₁ ∈ Q_pi d M := hbij.mapsTo h₁
      rw [heq, h_out x₂ h₂] at h1; exact absurd h1 h₂
    · have h2 : (1 - s) • x₂ + s • S x₂ ∈ Q_pi d M := hbij.mapsTo h₂
      rw [← heq, h_out x₁ h₁] at h2; exact absurd h2 h₁
    · rwa [h_out x₁ h₁, h_out x₂ h₂] at heq
  · by_cases hy : y ∈ Q_pi d M
    · obtain ⟨x, _, hxy⟩ := hbij.surjOn hy; exact ⟨x, hxy⟩
    · exact ⟨y, h_out y hy⟩

private theorem withDensity_map_of_cube_diffeo {d : ℕ} {M : ℝ}
    (p q : CubeDensity d M) {S : FinR d → FinR d} (hS : IsCubeTriangularDiff d M S)
    (hS_out : ∀ x ∉ Q_pi d M, S x = x)
    (hS_jac : ∀ x ∈ Q_pi d M, q.ρ (S x) * ∏ i : Fin d, (fderiv ℝ S x (Pi.single i 1)) i = p.ρ x)
    (hS_meas : Measurable S) :
    (wdReal volume (p.ρ ∘ eLpD d)).map (fun z : Eucl d ↦ (eLpD d).symm (S (eLpD d z))) =
      wdReal volume (q.ρ ∘ eLpD d) := by
  let e := eLpD d
  let S_E : Eucl d → Eucl d := fun z ↦ e.symm (S (e z))
  let Q_E : Set (Eucl d) := e ⁻¹' Q_pi d M
  have hQ_open : IsOpen Q_E := (isOpen_Q_pi M).preimage e.continuous
  have h1S : (fun x : FinR d ↦ (1 - (1 : ℝ)) • x + (1 : ℝ) • S x) = S := by ext x; simp
  have hS_bij : Bijective S := by
    have hb := bij_cube_diffeo hS hS_out (right_mem_Icc.2 zero_le_one)
    rwa [h1S] at hb
  have hS_E_bij : Bijective S_E := e.symm.bijective.comp (hS_bij.comp e.bijective)
  have hS_E_meas : Measurable S_E :=
    e.symm.continuous.measurable.comp (hS_meas.comp e.continuous.measurable)
  have hS_bijOn := hS.bijOn_combo (right_mem_Icc.2 zero_le_one)
  rw [h1S] at hS_bijOn
  have hS_E_img : S_E '' Q_E = Q_E := by
    ext w; refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨z, hz, rfl⟩; change S (e z) ∈ Q_pi d M; exact hS_bijOn.mapsTo hz
    · obtain ⟨x, hx, hxw⟩ := hS_bijOn.surjOn hw
      exact ⟨e.symm x, by simpa [Q_E] using hx, by simp [S_E, hxw]⟩
  obtain ⟨hf_equiv, _⟩ := hS.fderiv_equiv_and_det
  have hSE_deriv : ∀ z ∈ Q_E, HasFDerivWithinAt S_E (fderiv ℝ S_E z) Q_E z ∧
      |(fderiv ℝ S_E z).det| = ∏ i : Fin d, (fderiv ℝ S (e z) (Pi.single i 1)) i ∧
      ∀ i : Fin d, 0 < (fderiv ℝ S (e z) (Pi.single i 1)) i := by
    intro z hz
    have hS_at : DifferentiableAt ℝ S (e z) :=
      (hS.contDiffOn.contDiffAt ((isOpen_Q_pi M).mem_nhds hz)).differentiableAt (by simp)
    have hS_E_at : DifferentiableAt ℝ S_E z :=
      e.symm.differentiableAt.comp z (hS_at.comp z e.differentiableAt)
    have hfd_eq := fderiv_conj_equiv e hS_at
    obtain ⟨_, _, hdet_eq, hdiag, hdet_pos⟩ := hf_equiv (e z) hz
    have hdet_conj : (fderiv ℝ S_E z).det = (fderiv ℝ S (e z)).det := by
      change LinearMap.det (fderiv ℝ S_E z : Eucl d →ₗ[ℝ] Eucl d) =
        LinearMap.det (fderiv ℝ S (e z) : FinR d →ₗ[ℝ] FinR d)
      rw [hfd_eq]
      exact LinearMap.det_conj (fderiv ℝ S (e z) : FinR d →ₗ[ℝ] FinR d) e.symm.toLinearEquiv
    exact ⟨hS_E_at.hasFDerivAt.hasFDerivWithinAt,
      by rw [hdet_conj, abs_of_pos hdet_pos, hdet_eq], hdiag⟩
  have hp_meas : Measurable (fun z : Eucl d ↦ ENNReal.ofReal (p.ρ (e z))) :=
    ENNReal.measurable_ofReal.comp (p.ρ_smooth.continuous.comp e.continuous).measurable
  have hq_meas : Measurable (fun z : Eucl d ↦ ENNReal.ofReal (q.ρ (e z))) :=
    ENNReal.measurable_ofReal.comp (q.ρ_smooth.continuous.comp e.continuous).measurable
  ext A hA
  rw [Measure.map_apply hS_E_meas hA, withDensity_apply _ (hS_E_meas hA), withDensity_apply _ hA]
  have hp_out : ∀ z ∉ Q_E, ENNReal.ofReal (p.ρ (e z)) = 0 := fun z hz ↦ by
    simp [p.ρ_supp (e z) hz]
  have hq_out : ∀ z ∉ Q_E, ENNReal.ofReal (q.ρ (e z)) = 0 := fun z hz ↦ by
    simp [q.ρ_supp (e z) hz]
  have hS_inj : InjOn S_E Q_E := hS_E_bij.injective.injOn
  have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    hQ_open.measurableSet (fun z hz ↦ (hSE_deriv z hz).1) hS_inj
    (A.indicator fun w ↦ ENNReal.ofReal (q.ρ (e w)))
  rw [hS_E_img] at hchg
  have hL : ∫⁻ z in S_E ⁻¹' A, ENNReal.ofReal ((p.ρ ∘ e) z) ∂volume =
      ∫⁻ z in Q_E, (S_E ⁻¹' A).indicator (fun w ↦ ENNReal.ofReal (p.ρ (e w))) z ∂volume := by
    change ∫⁻ z in S_E ⁻¹' A, ENNReal.ofReal (p.ρ (e z)) ∂volume = _
    rw [← lintegral_indicator (hS_E_meas hA)]
    have hsplit := lintegral_add_compl (s := Q_E) (μ := volume)
      ((S_E ⁻¹' A).indicator fun w ↦ ENNReal.ofReal (p.ρ (e w))) hQ_open.measurableSet
    rw [setLIntegral_eq_zero hQ_open.measurableSet.compl (fun z hz ↦ by
      by_cases hza : z ∈ S_E ⁻¹' A
      · simp [hza, hp_out z hz]
      · simp [hza]), add_zero] at hsplit
    exact hsplit.symm
  have hR : ∫⁻ z in A, ENNReal.ofReal ((q.ρ ∘ e) z) ∂volume =
      ∫⁻ z in Q_E, (A.indicator fun w ↦ ENNReal.ofReal (q.ρ (e w))) z ∂volume := by
    change ∫⁻ z in A, ENNReal.ofReal (q.ρ (e z)) ∂volume = _
    rw [← lintegral_indicator hA]
    have hsplit := lintegral_add_compl (s := Q_E) (μ := volume)
      (A.indicator fun w ↦ ENNReal.ofReal (q.ρ (e w))) hQ_open.measurableSet
    rw [setLIntegral_eq_zero hQ_open.measurableSet.compl (fun z hz ↦ by
      by_cases hza : z ∈ A
      · simp [hza, hq_out z hz]
      · simp [hza]), add_zero] at hsplit
    exact hsplit.symm
  change (∫⁻ z in S_E ⁻¹' A, ENNReal.ofReal ((p.ρ ∘ e) z) ∂volume) =
    ∫⁻ z in A, ENNReal.ofReal ((q.ρ ∘ e) z) ∂volume
  rw [hL, hR, hchg]
  refine setLIntegral_congr_fun hQ_open.measurableSet fun z hz ↦ ?_
  by_cases hza : z ∈ S_E ⁻¹' A
  · have hza' : S_E z ∈ A := hza
    rw [indicator_of_mem hza, indicator_of_mem hza', (hSE_deriv z hz).2.1]
    have hj := hS_jac (e z) hz
    change q.ρ (S (e z)) * ∏ i : Fin d, (fderiv ℝ S (e z) (Pi.single i 1)) i = p.ρ (e z) at hj
    rw [show e (S_E z) = S (e z) from by simp [S_E],
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ ((hSE_deriv z hz).2.2 i).le),
      mul_comm _ (q.ρ _), hj]
  · have hza' : S_E z ∉ A := hza
    rw [indicator_of_notMem hza, indicator_of_notMem hza', mul_zero]

private noncomputable def cubeCutoff (d : ℕ) (M : ℝ) (hM : 0 < M) (z : Eucl d) : ℝ :=
  let χ : ContDiffBump (0 : ℝ) := ⟨M / 2, 3 * M / 4, by positivity, by linarith⟩
  ∏ i : Fin d, χ ((eLpD d z) i)

private theorem cubeCutoff_props {d : ℕ} {M : ℝ} (hM : 0 < M) :
    ContDiff ℝ CInf (cubeCutoff d M hM) ∧ (∀ z, cubeCutoff d M hM z ∈ Icc (0 : ℝ) 1) ∧
    (∀ z, eLpD d z ∈ Set.pi univ (fun _ : Fin d ↦ Icc (-M / 2) (M / 2)) → cubeCutoff d M hM z = 1) ∧
    (∀ z, eLpD d z ∉ Set.pi univ (fun _ : Fin d ↦ Icc (-3 * M / 4) (3 * M / 4)) →
      cubeCutoff d M hM z = 0) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨M / 2, 3 * M / 4, by positivity, by linarith⟩
  have hχ_0 : ∀ t, t ∉ Icc (-3 * M / 4) (3 * M / 4) → χ t = 0 := fun t ht ↦ by
    by_contra hne; apply ht
    have hm := ball_subset_closedBall (χ.support_eq ▸ Function.mem_support.mpr hne)
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hm
    have hlo : -(3 * M / 4) ≤ t := by linarith [hm.1, show χ.rOut = 3 * M / 4 from rfl]
    have hhi : t ≤ 3 * M / 4 := by linarith [hm.2, show χ.rOut = 3 * M / 4 from rfl]
    exact ⟨by linarith, hhi⟩
  refine ⟨contDiff_prod fun i _ ↦ χ.contDiff.comp ((contDiff_pi.mp (eLpD d).contDiff) i),
    fun z ↦ ⟨Finset.prod_nonneg fun _ _ ↦ χ.nonneg,
      Finset.prod_le_one₀ (fun _ _ ↦ χ.nonneg) fun _ _ ↦ χ.le_one⟩,
    fun z hz ↦ Finset.prod_eq_one fun i _ ↦ χ.one_of_mem_closedBall (by
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      have hi := hz i (mem_univ i)
      exact ⟨by linarith [hi.1, show χ.rIn = M / 2 from rfl],
        by linarith [hi.2, show χ.rIn = M / 2 from rfl]⟩),
    fun z hz ↦ by
      simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hz
      obtain ⟨i, hi⟩ := hz; exact Finset.prod_eq_zero (Finset.mem_univ i) (hχ_0 _ hi)⟩

private theorem eulerian_velocity_flow_of_cube_diffeo {d : ℕ} {M T : ℝ} (hM : 0 < M) (hT : 0 < T)
    {S : FinR d → FinR d} (hS : IsCubeTriangularDiff d M S) (hS_out : ∀ x ∉ Q_pi d M, S x = x) :
    ∃ V : ℝ → Eucl d → Eucl d,
      Continuous (uncurry V) ∧ IsCaratheodoryUniformLip V T ∧ IsUniformlyBoundedOn V T ∧
      (∀ t : ℝ, ∀ z, eLpD d z ∉ Set.pi univ (fun _ : Fin d ↦ Icc (-3 * M / 4) (3 * M / 4)) →
        V t z = 0) ∧
      (∃ L : ℝ≥0, ∀ t : ℝ, LipschitzWith L (V t)) ∧
      (∀ z : Eucl d, eLpD d z ∈ Set.pi univ (fun _ : Fin d ↦ Icc (-M / 2) (M / 2)) →
        S (eLpD d z) ∈ Set.pi univ (fun _ : Fin d ↦ Icc (-M / 2) (M / 2)) →
        ODE.nonautFlowGlobal V 0 z T = (eLpD d).symm (S (eLpD d z))) := by
  classical
  let e := eLpD d
  let Q_E : Set (Eucl d) := e ⁻¹' Q_pi d M
  let K₀ : Set (Eucl d) := e ⁻¹' Set.pi univ (fun _ : Fin d ↦ Icc (-M / 2) (M / 2))
  let K₁ : Set (Eucl d) := e ⁻¹' Set.pi univ (fun _ : Fin d ↦ Icc (-3 * M / 4) (3 * M / 4))
  let Φ (s : ℝ) (x : FinR d) : FinR d := (1 - s) • x + s • S x
  let clamp (s : ℝ) : ℝ := max 0 (min 1 s)
  have hclamp (s : ℝ) : clamp s ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let Φ_inv (s : ℝ) (y : FinR d) : FinR d := Function.invFun (Φ (clamp s)) y
  have hΦ_bij (s : ℝ) : Bijective (Φ (clamp s)) := bij_cube_diffeo hS hS_out (hclamp s)
  have hΦ_inv_R (s : ℝ) (y : FinR d) : Φ (clamp s) (Φ_inv s y) = y :=
    Function.rightInverse_invFun (hΦ_bij s).2 y
  have hΦ_inv_L (s : ℝ) (x : FinR d) : Φ_inv s (Φ (clamp s) x) = x :=
    Function.leftInverse_invFun (hΦ_bij s).1 x
  have hΦ_inv_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {y : FinR d} (hy : y ∈ Q_pi d M) :
      Φ_inv s y ∈ Q_pi d M := by
    obtain ⟨x, hx, hxy⟩ := (hS.bijOn_combo hs).surjOn hy
    have hcl : clamp s = s := by simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
    have h1 : Φ (clamp s) x = y := by simpa [hcl] using hxy
    simpa [← h1, hΦ_inv_L s x] using hx
  let V_pi (s : ℝ) (y : FinR d) : FinR d := if y ∈ Q_pi d M then S (Φ_inv s y) - Φ_inv s y else 0
  let G (p : ℝ × FinR d) : ℝ × FinR d := (p.1, Φ p.1 p.2)
  have hG_cd : ContDiffOn ℝ CInf G (univ ×ˢ Q_pi d M) :=
    contDiff_fst.contDiffOn.prodMk
      (((contDiff_const.sub contDiff_fst).smul contDiff_snd).contDiffOn.add
        (contDiff_fst.contDiffOn.smul (hS.contDiffOn.comp contDiffOn_snd fun _ h ↦ h.2)))
  have hG_loc : ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ y₀ ∈ Q_pi d M,
      ∃ (W : Set (ℝ × FinR d)) (H_loc : ℝ × FinR d → FinR d),
        IsOpen W ∧ (s₀, y₀) ∈ W ∧ ContDiffAt ℝ CInf H_loc (s₀, y₀) ∧
        ∀ p ∈ W, p.1 ∈ Icc (0 : ℝ) 1 → p.2 ∈ Q_pi d M → V_pi p.1 p.2 = H_loc p := by
    intro s₀ hs₀ y₀ hy₀
    let x₀ := Φ_inv s₀ y₀
    have hx₀ : x₀ ∈ Q_pi d M := hΦ_inv_mem hs₀ hy₀
    have hcl₀ : clamp s₀ = s₀ := by simp [clamp, min_eq_right hs₀.2, max_eq_right hs₀.1]
    have hGx₀ : G (s₀, x₀) = (s₀, y₀) := by
      have h1 := hΦ_inv_R s₀ y₀
      dsimp only [Φ] at h1; rw [hcl₀] at h1
      exact Prod.ext rfl h1
    obtain ⟨e_x, he_x⟩ := hS.fderiv_equiv_and_det.2 s₀ hs₀ x₀ hx₀
    have hS_at : DifferentiableAt ℝ S x₀ :=
      (hS.contDiffOn.contDiffAt ((isOpen_Q_pi M).mem_nhds hx₀)).differentiableAt (by simp)
    let g_s : FinR d := S x₀ - x₀
    let dfG : (ℝ × FinR d) →L[ℝ] (ℝ × FinR d) := (ContinuousLinearMap.fst ℝ ℝ (FinR d)).prod
      ((ContinuousLinearMap.fst ℝ ℝ (FinR d)).smulRight g_s +
        (e_x : FinR d →L[ℝ] FinR d).comp (ContinuousLinearMap.snd ℝ ℝ (FinR d)))
    let invG : (ℝ × FinR d) →L[ℝ] (ℝ × FinR d) := (ContinuousLinearMap.fst ℝ ℝ (FinR d)).prod
      (e_x.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ ℝ (FinR d) -
          (ContinuousLinearMap.fst ℝ ℝ (FinR d)).smulRight g_s))
    have hBA (q : ℝ × FinR d) : invG (dfG q) = q := Prod.ext rfl (by
      change e_x.symm ((q.1 • g_s + e_x q.2) - q.1 • g_s) = q.2; simp)
    have hAB (q : ℝ × FinR d) : dfG (invG q) = q := Prod.ext rfl (by
      change q.1 • g_s + e_x (e_x.symm (q.2 - q.1 • g_s)) = q.2; simp)
    let E₀ : (ℝ × FinR d) ≃L[ℝ] (ℝ × FinR d) :=
      { toLinearEquiv := LinearEquiv.ofLinearMap dfG.toLinearMap invG.toLinearMap
          (LinearMap.ext hAB) (LinearMap.ext hBA)
        continuous_toFun := dfG.cont, continuous_invFun := invG.cont }
    have hG_at : ContDiffAt ℝ CInf G (s₀, x₀) :=
      hG_cd.contDiffAt ((isOpen_univ.prod (isOpen_Q_pi M)).mem_nhds ⟨mem_univ _, hx₀⟩)
    have hG_fd : HasFDerivAt G (E₀ : (ℝ × FinR d) →L[ℝ] (ℝ × FinR d)) (s₀, x₀) := by
      have h1 : HasFDerivAt (fun p : ℝ × FinR d ↦ (1 - p.1) • p.2)
          ((1 - s₀) • ContinuousLinearMap.snd ℝ ℝ (FinR d) +
            (0 - ContinuousLinearMap.fst ℝ ℝ (FinR d)).smulRight x₀) (s₀, x₀) := by
        simpa using ((hasFDerivAt_const (1 : ℝ) (s₀, x₀)).sub (hasFDerivAt_fst (𝕜 := ℝ))).smul
          hasFDerivAt_snd
      have h2 : HasFDerivAt (fun p : ℝ × FinR d ↦ p.1 • S p.2)
          (s₀ • (fderiv ℝ S x₀).comp (ContinuousLinearMap.snd ℝ ℝ (FinR d)) +
            (ContinuousLinearMap.fst ℝ ℝ (FinR d)).smulRight (S x₀)) (s₀, x₀) :=
        (hasFDerivAt_fst (𝕜 := ℝ)).smul (hS_at.hasFDerivAt.comp (s₀, x₀) hasFDerivAt_snd)
      refine (hasFDerivAt_fst (𝕜 := ℝ)).prodMk
        ((h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun ⟨ds, dx⟩ ↦ ?_))
      have he_apply : (e_x : FinR d →L[ℝ] FinR d) dx = (1 - s₀) • dx + s₀ • fderiv ℝ S x₀ dx := by
        have hfd_Φ : HasFDerivAt (fun z ↦ Φ s₀ z)
            ((1 - s₀) • ContinuousLinearMap.id ℝ (FinR d) + s₀ • fderiv ℝ S x₀) x₀ :=
          ((hasFDerivAt_id x₀).const_smul (1 - s₀)).add (hS_at.hasFDerivAt.const_smul s₀)
        rw [he_x, hfd_Φ.fderiv]; simp
      ext i
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        neg_apply, he_apply, g_s, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, zero_sub]
      ring
    let φ := hG_at.toOpenPartialHomeomorph G hG_fd (by simp)
    let g_loc := hG_at.localInverse hG_fd (by simp)
    have hg_loc_0 : g_loc (s₀, y₀) = (s₀, x₀) := by
      rw [← hGx₀]; exact hG_at.localInverse_apply_image hG_fd (by simp)
    have hW_mem1 : (s₀, y₀) ∈ φ.target :=
      hGx₀ ▸ hG_at.image_mem_toOpenPartialHomeomorph_target hG_fd (by simp)
    have hg_cd : ContDiffAt ℝ CInf g_loc (s₀, y₀) := by
      simpa only [hGx₀] using hG_at.to_localInverse hG_fd (by simp)
    have hH_cd : ContDiffAt ℝ CInf (fun p ↦ S (g_loc p).2 - (g_loc p).2) (s₀, y₀) :=
      ((hS.contDiffOn.contDiffAt ((isOpen_Q_pi M).mem_nhds (by
        change (g_loc (s₀, y₀)).2 ∈ Q_pi d M; rw [hg_loc_0]; exact hx₀))).comp _
        (contDiffAt_snd.comp _ hg_cd)).sub (contDiffAt_snd.comp _ hg_cd)
    obtain ⟨W, hW_sub, hW_open, hW_in⟩ :=
      _root_.mem_nhds_iff.mp ((OpenPartialHomeomorph.open_target φ).mem_nhds hW_mem1)
    refine ⟨W, fun q ↦ S (g_loc q).2 - (g_loc q).2, hW_open, hW_in, hH_cd, fun p hp hp1 hp2 ↦ ?_⟩
    have hrinv : φ (g_loc p) = p := OpenPartialHomeomorph.right_inv φ (hW_sub hp)
    have hfst : (g_loc p).1 = p.1 := by simpa [φ, G] using congrArg Prod.fst hrinv
    have hsnd : Φ p.1 (g_loc p).2 = p.2 := by simpa [φ, G, hfst] using congrArg Prod.snd hrinv
    have hcl_p : clamp p.1 = p.1 := by simp [clamp, min_eq_right hp1.2, max_eq_right hp1.1]
    have hinv_eq : Φ_inv p.1 p.2 = (g_loc p).2 :=
      (hΦ_bij p.1).1 (by rw [hΦ_inv_R p.1 p.2, hcl_p, hsnd])
    simp only [V_pi, hp2, ↓reduceIte, hinv_eq]
  obtain ⟨hζ_cd, _, hζ_one, hζ_zero⟩ := cubeCutoff_props (d := d) hM
  let V : ℝ → Eucl d → Eucl d := fun t z ↦
    (cubeCutoff d M hM z / T) • (e.symm (V_pi (clamp (t / T)) (e z)))
  have hQ_open : IsOpen Q_E := (isOpen_Q_pi M).preimage e.continuous
  have hK₁_closed : IsClosed K₁ := (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage e.continuous
  have hK₁_compact : IsCompact K₁ := e.toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hK₁_sub : K₁ ⊆ Q_E := fun z hz i _ ↦ by
    have hi := hz i (mem_univ i); change -3 * M / 4 ≤ _ ∧ _ ≤ 3 * M / 4 at hi
    exact ⟨by change -M < _; linarith [hi.1], by change _ < M; linarith [hi.2]⟩
  have hV_pi_cont : ContinuousOn (uncurry V_pi) (Icc (0 : ℝ) 1 ×ˢ Q_pi d M) := by
    intro ⟨s₀, y₀⟩ ⟨hs₀, hy₀⟩
    obtain ⟨W, H_loc, hW_open, hW_in, hH_cd, hH_eq⟩ := hG_loc s₀ hs₀ y₀ hy₀
    refine hH_cd.continuousAt.continuousWithinAt.congr_of_eventuallyEq
      ?_ (hH_eq (s₀, y₀) hW_in hs₀ hy₀)
    filter_upwards [nhdsWithin_le_nhds (hW_open.mem_nhds hW_in), self_mem_nhdsWithin] with p hpW hpI
    exact hH_eq p hpW hpI.1 hpI.2
  have hV_cont : Continuous (uncurry V) := by
    have hV_Q : ContinuousOn (uncurry V) (univ ×ˢ Q_E) :=
      (((hζ_cd.continuous.comp continuous_snd).div_const T).continuousOn.smul
        (e.symm.continuous.comp_continuousOn (hV_pi_cont.comp
          ((continuous_const.max (continuous_const.min (continuous_fst.div_const T))).prodMk
            (e.continuous.comp continuous_snd)).continuousOn
          fun p hp ↦ ⟨hclamp (p.1 / T), hp.2⟩)))
    have hV_out : ContinuousOn (uncurry V) (univ ×ˢ K₁ᶜ) :=
      (continuousOn_const (c := (0 : Eucl d))).congr fun p hp ↦ by
        simp only [uncurry, V, hζ_zero p.2 hp.2, zero_div, zero_smul]
    refine continuousOn_univ.mp ((hV_Q.union_of_isOpen hV_out (isOpen_univ.prod hQ_open)
      (isOpen_univ.prod hK₁_closed.isOpen_compl)).mono fun ⟨t, z⟩ _ ↦ by
        by_cases hz : z ∈ K₁
        · exact Or.inl ⟨mem_univ _, hK₁_sub hz⟩
        · exact Or.inr ⟨mem_univ _, hz⟩)
  have hV_fderiv_cont : ContinuousOn (fun p : ℝ × Eucl d ↦ fderiv ℝ (V p.1) p.2)
      (Icc 0 T ×ˢ K₁) := by
    intro ⟨t₀, z₀⟩ ⟨ht₀, hz₀⟩
    have hs₀ : t₀ / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht₀.1 hT.le, (div_le_one hT).2 ht₀.2⟩
    obtain ⟨W, H_loc, hW_open, hW_in, hH_cd, hH_eq⟩ :=
      hG_loc (t₀ / T) hs₀ (e z₀) (hK₁_sub hz₀)
    let F_loc (p : ℝ × Eucl d) : Eucl d := (cubeCutoff d M hM p.2 / T) • e.symm (H_loc (p.1, e p.2))
    have hF_loc_cd : ContDiffAt ℝ CInf F_loc (t₀ / T, z₀) :=
      ((hζ_cd.contDiffAt.comp _ contDiffAt_snd).div_const T).smul
        (e.symm.contDiff.contDiffAt.comp _
          (hH_cd.comp (t₀ / T, z₀)
            (contDiffAt_fst.prodMk (e.contDiff.contDiffAt.comp _ contDiffAt_snd))))
    have hDF_cont : ContinuousAt
        (fun p : ℝ × Eucl d ↦ fderiv ℝ (fun z ↦ F_loc (p.1 / T, z)) p.2) (t₀, z₀) := by
      have hfd_slice : ContinuousAt (fun q : ℝ × Eucl d ↦
          (fderiv ℝ F_loc q).comp (ContinuousLinearMap.inr ℝ ℝ (Eucl d)))
          ((fun p : ℝ × Eucl d ↦ (p.1 / T, p.2)) (t₀, z₀)) :=
        (hF_loc_cd.continuousAt_fderiv (by decide)).clm_comp continuousAt_const
      have hmap_cont : ContinuousAt (fun p : ℝ × Eucl d ↦ (p.1 / T, p.2)) (t₀, z₀) :=
        ((continuous_fst.div_const T).prodMk continuous_snd).continuousAt
      refine (hfd_slice.comp_of_eq hmap_cont rfl).congr ?_
      filter_upwards [hmap_cont.preimage_mem_nhds
        ((hF_loc_cd.of_le (show (2 : WithTop ℕ∞) ≤ CInf by
          change (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)
          decide)).eventually (by decide))]
        with ⟨t, z⟩ hcd
      have hcd' : ContDiffAt ℝ 2 F_loc (t / T, z) := hcd
      exact ((hcd'.differentiableAt (by decide)).hasFDerivAt.comp z
        ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).fderiv.symm
    have hev_fd : ∀ {t : ℝ} {z : Eucl d}, t ∈ Icc (0 : ℝ) T → (t / T, e z) ∈ W → z ∈ Q_E →
        fderiv ℝ (V t) z = fderiv ℝ (fun w ↦ F_loc (t / T, w)) z := fun {t z} ht hW hzQ ↦ by
      have hst : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
      have hcl : clamp (t / T) = t / T := by simp [clamp, min_eq_right hst.2, max_eq_right hst.1]
      have hev : (fun w ↦ V t w) =ᶠ[𝓝 z] (fun w ↦ F_loc (t / T, w)) := by
        filter_upwards [(continuous_const.prodMk e.continuous).continuousAt.preimage_mem_nhds
          (hW_open.mem_nhds hW), hQ_open.mem_nhds hzQ] with w hwW hwQ
        simp only [V, F_loc]; rw [hcl, hH_eq (t / T, e w) hwW hst hwQ]
      exact hev.fderiv_eq
    refine hDF_cont.continuousWithinAt.congr_of_eventuallyEq ?_ (hev_fd ht₀ hW_in (hK₁_sub hz₀))
    have hmap_e : ContinuousAt (fun p : ℝ × Eucl d ↦ (p.1 / T, e p.2)) (t₀, z₀) :=
      ((continuous_fst.div_const T).prodMk (e.continuous.comp continuous_snd)).continuousAt
    filter_upwards [nhdsWithin_le_nhds (hmap_e.preimage_mem_nhds (hW_open.mem_nhds hW_in)),
      nhdsWithin_le_nhds ((isOpen_univ.prod hQ_open).mem_nhds ⟨mem_univ _, hK₁_sub hz₀⟩),
      self_mem_nhdsWithin] with ⟨t, z⟩ hpW hpQ hpI
    exact hev_fd hpI.1 hpW hpQ.2
  have hK_prod : IsCompact (Icc (0 : ℝ) T ×ˢ K₁) := isCompact_Icc.prod hK₁_compact
  obtain ⟨L₀, hL₀⟩ := hK_prod.exists_bound_of_continuousOn hV_fderiv_cont
  let L : ℝ≥0 := ⟨max L₀ 0, le_max_right _ _⟩
  have hV_lip_Icc : ∀ t ∈ Icc (0 : ℝ) T, ∀ z : Eucl d, ‖fderiv ℝ (V t) z‖ ≤ L := fun t ht z ↦ by
    by_cases hz : z ∈ K₁
    · exact (hL₀ (t, z) ⟨ht, hz⟩).trans (le_max_left _ _)
    · have h0 : (fun w ↦ V t w) =ᶠ[𝓝 z] 0 :=
        Filter.eventually_of_mem (hK₁_closed.isOpen_compl.mem_nhds hz)
          fun w hw ↦ by simp [V, hζ_zero w hw]
      rw [h0.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]; exact L.coe_nonneg
  have hV_diff_Icc : ∀ t ∈ Icc (0 : ℝ) T, Differentiable ℝ (V t) := fun t ht z₀ ↦ by
    by_cases hz₀ : z₀ ∈ K₁
    · have hs₀ : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).2 ht.2⟩
      have hcl : clamp (t / T) = t / T := by simp [clamp, min_eq_right hs₀.2, max_eq_right hs₀.1]
      obtain ⟨W, H_loc, hW_open, hW_in, hH_cd, hH_eq⟩ := hG_loc (t / T) hs₀ (e z₀) (hK₁_sub hz₀)
      have hloc_diff : DifferentiableAt ℝ (fun z : Eucl d ↦
          (cubeCutoff d M hM z / T) • e.symm (H_loc (t / T, e z))) z₀ :=
        (((hζ_cd.contDiffAt.div_const T).smul (e.symm.contDiff.contDiffAt.comp z₀
          (hH_cd.comp z₀ (contDiffAt_const.prodMk e.contDiff.contDiffAt)))).differentiableAt
            (by decide))
      refine hloc_diff.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_const.prodMk e.continuous).continuousAt.preimage_mem_nhds
        (hW_open.mem_nhds hW_in), hQ_open.mem_nhds (hK₁_sub hz₀)] with z hzW hzQ
      dsimp only [V]; rw [hcl, hH_eq (t / T, e z) hzW hs₀ hzQ]
    · have h0 : V t =ᶠ[𝓝 z₀] 0 := Filter.eventually_of_mem (hK₁_closed.isOpen_compl.mem_nhds hz₀)
        fun w hw ↦ by simp [V, hζ_zero w hw]
      exact (differentiableAt_const (0 : Eucl d)).congr_of_eventuallyEq h0
  have hV_lip_all : ∀ t : ℝ, LipschitzWith L (V t) := fun t ↦ by
    have hV_eq_clamp : V t = V (max 0 (min T t)) := by
      ext z; simp only [V]
      have h1 : clamp (t / T) = clamp (max 0 (min T t) / T) := by
        dsimp only [clamp]; rcases le_total t 0 with ht0 | ht0
        · rw [min_eq_right (ht0.trans hT.le), max_eq_left ht0, zero_div,
            min_eq_right zero_le_one, max_eq_left le_rfl,
            min_eq_right ((div_nonpos_of_nonpos_of_nonneg ht0 hT.le).trans zero_le_one),
            max_eq_left (div_nonpos_of_nonpos_of_nonneg ht0 hT.le)]
        · rcases le_total t T with htT | htT
          · rw [min_eq_right htT, max_eq_right ht0]
          · rw [min_eq_left htT, max_eq_right hT.le, div_self hT.ne', min_eq_left le_rfl,
              max_eq_right zero_le_one, min_eq_left ((one_le_div hT).2 htT),
              max_eq_right zero_le_one]
      rw [h1]
    rw [hV_eq_clamp]
    have hcm : max 0 (min T t) ∈ Icc (0 : ℝ) T := ⟨le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
    exact lipschitzWith_of_nnNorm_fderiv_le (hV_diff_Icc _ hcm) fun z ↦
      Subtype.mk_le_mk.mpr (hV_lip_Icc _ hcm z)
  obtain ⟨C₀, hC₀⟩ := hK_prod.exists_bound_of_continuousOn
    (f := fun p : ℝ × Eucl d ↦ V p.1 p.2) hV_cont.continuousOn
  have hV_bdd : IsUniformlyBoundedOn V T := by
    refine ⟨max C₀ 0, le_max_right _ _, fun t ht z ↦ ?_⟩
    by_cases hz : z ∈ K₁
    · exact (hC₀ (t, z) ⟨ht, hz⟩).trans (le_max_left _ _)
    · simp only [V, hζ_zero z hz, zero_div, zero_smul, norm_zero, le_max_right]
  refine ⟨V, hV_cont,
    ⟨fun x ↦ (hV_cont.comp (continuous_id.prodMk continuous_const)).measurable,
      ⟨L, fun t _ ↦ hV_lip_all t⟩⟩, hV_bdd, fun t z hz ↦ by simp [V, hζ_zero z hz],
    ⟨L, hV_lip_all⟩, fun z hzK₀ hzSK₀ ↦ ?_⟩
  let S_E : Eucl d → Eucl d := fun w ↦ e.symm (S (e w))
  let γ : ℝ → Eucl d := fun t ↦ (1 - t / T) • z + (t / T) • S_E z
  have hK₀_conv : Convex ℝ K₀ :=
    (convex_pi fun _ _ ↦ convex_Icc _ _).linear_preimage e.toLinearMap
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) T, γ t ∈ K₀ := fun t ht ↦
    hK₀_conv hzK₀ hzSK₀ (sub_nonneg.mpr ((div_le_one hT).2 ht.2)) (div_nonneg ht.1 hT.le)
      (sub_add_cancel 1 (t / T))
  have hγ_deriv : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt γ (V t (γ t)) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ s / T) (1 / T) t := (hasDerivAt_id t).div_const T
    refine ((((hasDerivAt_const t (1 : ℝ)).sub hlin).smul_const z).add
      (hlin.smul_const (S_E z))).congr_deriv ?_
    have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
    have ht1 : t / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1.le hT.le, (div_le_one hT).2 ht.2.le⟩
    have hζ1 : cubeCutoff d M hM (γ t) = 1 := hζ_one (γ t) (hγ_mem t htIcc)
    have hγQ : e (γ t) ∈ Q_pi d M := fun i _ ↦ by
      have hi := hγ_mem t htIcc i (mem_univ i); change -M / 2 ≤ _ ∧ _ ≤ M / 2 at hi
      exact ⟨by change -M < _; linarith [hi.1], by change _ < M; linarith [hi.2]⟩
    have hcl : clamp (t / T) = t / T := by simp [clamp, min_eq_right ht1.2, max_eq_right ht1.1]
    have hΦ_val : Φ (clamp (t / T)) (e z) = e (γ t) := by rw [hcl]; ext i; simp [Φ, γ, S_E]
    have hinv_γ : Φ_inv (t / T) (e (γ t)) = e z := by rw [← hΦ_val, hΦ_inv_L]
    simp only [V, hζ1, one_div, V_pi, hγQ, ↓reduceIte, hcl, hinv_γ, map_sub, e.symm_apply_apply]
    change (0 - T⁻¹) • z + T⁻¹ • S_E z = T⁻¹ • (S_E z - z)
    module
  have hflow_eq := ODE.eq_nonautFlow_of_hasDerivAt (x₀ := z) (left_mem_Icc.mpr hT.le)
    hV_cont.continuousOn (fun t _ x y ↦ (hV_lip_all t).norm_sub_le x y)
    (by fun_prop : Continuous γ).continuousOn (by simp [γ]) hγ_deriv (right_mem_Icc.mpr hT.le)
  have hg_eq := ODE.nonautFlowGlobal_eq_nonautFlow (left_mem_Icc.mpr hT.le)
    (right_mem_Icc.mpr hT.le) hV_cont.continuousOn (fun t _ x y ↦ (hV_lip_all t).norm_sub_le x y) z
  rw [hg_eq, ← hflow_eq]; simp [γ, div_self hT.ne', S_E, e]

private noncomputable def mkWassersteinOfBall {d : ℕ} (m : Measure (Eucl d))
    (hm_univ : m univ = 1) {R : ℝ} (hm_ball : m (closedBall (0 : Eucl d) R)ᶜ = 0) :
    TauCeti.WassersteinSpace 2 (Eucl d) :=
  have : IsFiniteMeasure m := ⟨by rw [hm_univ]; exact ENNReal.one_lt_top⟩
  let p : ProbabilityMeasure (Eucl d) := ⟨m, ⟨hm_univ⟩⟩
  TauCeti.WassersteinSpace.mk p
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : Eucl d)
      (isBounded_closedBall (x := (0 : Eucl d)) (r := R))
      (by
        change ∀ᵐ y ∂m, y ∈ closedBall (0 : Eucl d) R
        rw [ae_iff]; exact hm_ball))

private lemma mkWassersteinOfBall_coe {d : ℕ} {R : ℝ} (m : Measure (Eucl d))
    (hm_univ : m univ = 1) (hm_ball : m (closedBall (0 : Eucl d) R)ᶜ = 0) :
    ((mkWassersteinOfBall m hm_univ hm_ball : ProbabilityMeasure (Eucl d)) : Measure (Eucl d)) =
      m :=
  have : IsFiniteMeasure m := ⟨by rw [hm_univ]; exact ENNReal.one_lt_top⟩
  congrArg Subtype.val
    (TauCeti.WassersteinSpace.coe_mk (p := 2) (⟨m, ⟨hm_univ⟩⟩ : ProbabilityMeasure (Eucl d)) _)

private theorem exists_cubeDensity_of_l1_approx {d : ℕ} {M R θ : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hRM : R < M / 2) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {g : Eucl d → ℝ} (hg_cd : ContDiff ℝ CInf g) (hg_nn : ∀ z, 0 ≤ g z)
    (hg_supp : ∀ z, z ∉ closedBall (0 : Eucl d) R → g z = 0) (hg_mass : ∫ z, g z ∂volume = 1) :
    ∃ p : CubeDensity d M,
      (∫ z : Eucl d, |g z - p.ρ (eLpD d z)| ∂volume ≤ 2 * θ) ∧
      ((wdReal volume (p.ρ ∘ eLpD d))
        (eLpD d ⁻¹' Set.pi univ (fun _ : Fin d ↦ Icc (-M / 2) (M / 2)))ᶜ ≤ ENNReal.ofReal θ) := by
  let e := eLpD d
  let ψ := cubeBumpPi d M hM
  obtain ⟨hψ_cd, hψ_nn, hψ_pos, hψ_supp, hψ_int, hψ_mass⟩ := cubeBumpPi_properties d hM
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin d)
  have hmp_symm : MeasurePreserving e.symm volume volume := PiLp.volume_preserving_toLp (Fin d)
  have he_emb : MeasurableEmbedding e := (eLpD d).toHomeomorph.measurableEmbedding
  have he_symm_emb : MeasurableEmbedding e.symm := (eLpD d).symm.toHomeomorph.measurableEmbedding
  have hball_coord : ∀ {z : Eucl d}, z ∈ closedBall (0 : Eucl d) R →
      ∀ i : Fin d, |(e z) i| ≤ R := fun {z} hz i ↦ by
    rw [mem_closedBall, dist_zero_right] at hz
    have hsq : ((e z) i) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have habs : |(e z) i| ≤ ‖z‖ := by
      nlinarith [norm_nonneg z, abs_nonneg ((e z) i), sq_abs ((e z) i)]
    exact habs.trans hz
  let ρ : FinR d → ℝ := fun x ↦ (1 - θ) * g (e.symm x) + θ * ψ x
  have hρ_cd : ContDiff ℝ CInf ρ :=
    (contDiff_const.mul (hg_cd.comp e.symm.contDiff)).add (contDiff_const.mul hψ_cd)
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x ↦
    add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2.le) (hg_nn _)) (mul_nonneg hθ.1.le (hψ_nn x))
  have hρ_pos : ∀ x ∈ Q_pi d M, 0 < ρ x := fun x hx ↦
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hθ.2.le) (hg_nn _))
      (mul_pos hθ.1 (hψ_pos x hx))
  have hρ_supp : ∀ x, x ∉ Q_pi d M → ρ x = 0 := fun x hx ↦ by
    have hg0 : g (e.symm x) = 0 := hg_supp _ fun hb ↦ hx fun i _ ↦ by
      have hi : |x i| ≤ R := by simpa [e] using hball_coord hb i
      rw [abs_le] at hi; exact ⟨by linarith, by linarith⟩
    have hψ0 : ψ x = 0 := hψ_supp x hx
    simp [ρ, hg0, hψ0]
  have hg_int : Integrable g volume := hg_cd.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Eucl d) R) hg_supp)
  have hρ_int : Integrable ρ volume :=
    ((hmp_symm.integrable_comp_emb he_symm_emb).2 hg_int |>.const_mul (1 - θ)).add
      (hψ_int.const_mul θ)
  have hg_symm_int : Integrable (fun x : FinR d ↦ (1 - θ) * g (e.symm x)) volume :=
    ((hmp_symm.integrable_comp_emb he_symm_emb).2 hg_int).const_mul (1 - θ)
  have hψ_mul_int : Integrable (fun x : FinR d ↦ θ * ψ x) volume := hψ_int.const_mul θ
  have hρ_mass : ∫ x : FinR d, ρ x ∂volume = 1 := by
    dsimp only [ρ]
    rw [integral_add hg_symm_int hψ_mul_int,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      hmp_symm.integral_comp he_symm_emb g, hg_mass, hψ_mass]; ring
  refine ⟨⟨ρ, hρ_cd, hρ_pos, hρ_nn, hρ_supp, hρ_int, hρ_mass⟩, ?_, ?_⟩
  · have hψE_int : Integrable (fun z : Eucl d ↦ ψ (e z)) volume :=
      (hmp.integrable_comp_emb he_emb).2 hψ_int
    have h1 : ∫ z : Eucl d, |g z - ρ (e z)| ∂volume ≤
        ∫ z : Eucl d, (θ * g z + θ * ψ (e z)) ∂volume := by
      refine integral_mono ((hg_int.sub ((hmp.integrable_comp_emb he_emb).2 hρ_int)).norm)
        ((hg_int.const_mul θ).add (hψE_int.const_mul θ)) fun z ↦ ?_
      change |g z - ρ (e z)| ≤ θ * g z + θ * ψ (e z)
      simp only [ρ, e.symm_apply_apply]
      have hdiff : g z - ((1 - θ) * g z + θ * ψ (e z)) = θ * g z - θ * ψ (e z) := by ring
      rw [hdiff]
      exact (abs_sub _ _).trans_eq (by
        rw [abs_of_nonneg (mul_nonneg hθ.1.le (hg_nn z)),
          abs_of_nonneg (mul_nonneg hθ.1.le (hψ_nn (e z)))])
    dsimp only [ψ] at h1
    rw [integral_add (hg_int.const_mul θ) (hψE_int.const_mul θ),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hg_mass,
      hmp.integral_comp he_emb (cubeBumpPi d M hM), hψ_mass] at h1
    exact h1.trans (by linarith)
  · let K₀ : Set (Eucl d) := e ⁻¹' Set.pi univ (fun _ : Fin d ↦ Icc (-M / 2) (M / 2))
    rw [withDensity_apply _
      ((isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage e.continuous).measurableSet.compl]
    have hψE_int : Integrable (fun z : Eucl d ↦ θ * ψ (e z)) volume :=
      ((hmp.integrable_comp_emb he_emb).2 hψ_int).const_mul θ
    calc ∫⁻ z in K₀ᶜ, ENNReal.ofReal ((ρ ∘ e) z) ∂volume
        ≤ ∫⁻ z in K₀ᶜ, ENNReal.ofReal (θ * ψ (e z)) ∂volume := by
          refine setLIntegral_mono'
            ((isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage e.continuous).measurableSet.compl
            fun z hz ↦ ?_
          have hg0 : g z = 0 := hg_supp z fun hb ↦ hz fun i _ ↦ by
            have hi := abs_le.mp (hball_coord hb i); exact ⟨by linarith, by linarith⟩
          simp [ρ, hg0]
      _ ≤ ∫⁻ z : Eucl d, ENNReal.ofReal (θ * ψ (e z)) ∂volume := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ z : Eucl d, θ * ψ (e z) ∂volume) :=
          (ofReal_integral_eq_lintegral_ofReal hψE_int
            (Eventually.of_forall fun z ↦ mul_nonneg hθ.1.le (hψ_nn (e z)))).symm
      _ = ENNReal.ofReal θ := by
          rw [MeasureTheory.integral_const_mul]; dsimp only [ψ]
          rw [hmp.integral_comp he_emb (cubeBumpPi d M hM), hψ_mass, mul_one]

/-- **Smooth-transport controllability** (Duprez–Morancey–Rossi 2019, Prop. 3.1; invoked in
Corollary 4.2 of `arXiv:2205.09241`): for any `T > 0`, any two compactly supported
Lebesgue-absolutely-continuous probability measures `μ₀, μf` on `EuclideanSpace ℝ (Fin d)`, and any
tolerance `η > 0`, there exists a Carathéodory uniformly spatially Lipschitz and uniformly bounded
vector field `V` whose weak continuity equation solutions starting at `μ₀` satisfy
`dist (μ T) μf ≤ η`. -/
theorem exists_smooth_vectorField_transport_wasserstein_le {d : ℕ} {T η : ℝ}
    (hT : 0 < T) (hη : 0 < η)
    (μ₀ μf : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
    (hμ₀_supp : HasCompactSupportMeasure μ₀) (hμf_supp : HasCompactSupportMeasure μf)
    (hμ₀_ac : (((μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) ≪ volume))
    (hμf_ac : (((μf : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))) ≪ volume)) :
    ∃ V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Continuous (Function.uncurry V) ∧
      IsCaratheodoryUniformLip V T ∧ IsUniformlyBoundedOn V T ∧
      ∀ μ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
        IsWeakContinuitySolution V T μ₀ μ → dist (μ T) μf ≤ η := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, continuous_const, ⟨fun _ ↦ measurable_const, ⟨0, fun _ _ x y ↦ by simp⟩⟩,
      ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩, fun μ _ ↦ ?_⟩
    have heq : ((μ T : ProbabilityMeasure (Eucl 0)) : Measure (Eucl 0)) =
        ((μf : ProbabilityMeasure (Eucl 0)) : Measure (Eucl 0)) := by
      ext A _
      rcases Set.eq_empty_or_nonempty A with rfl | ⟨x₀, hx₀⟩
      · simp
      · have hA : A = univ := eq_univ_of_forall fun y ↦ (Subsingleton.elim y x₀).symm ▸ hx₀
        rw [hA, measure_univ, measure_univ]
    rw [TauCeti.WassersteinSpace.dist_def, heq, TauCeti.wassersteinEDist_self, ENNReal.toReal_zero]
    exact hη.le
  · let e := eLpD d
    let m₀ : Measure (Eucl d) := (μ₀ : ProbabilityMeasure (Eucl d))
    let mf : Measure (Eucl d) := (μf : ProbabilityMeasure (Eucl d))
    obtain ⟨R₀, hR₀, happrox₀⟩ := exists_smooth_density_l1_approx μ₀ hμ₀_supp hμ₀_ac
    obtain ⟨Rf, hRf, happroxf⟩ := exists_smooth_density_l1_approx μf hμf_supp hμf_ac
    obtain ⟨R₀', hR₀'⟩ := hμ₀_supp.isBounded.subset_closedBall (0 : Eucl d)
    obtain ⟨Rf', hRf'⟩ := hμf_supp.isBounded.subset_closedBall (0 : Eucl d)
    let R : ℝ := max (max R₀ Rf) (max R₀' Rf') + 1
    have hR : 0 < R := by positivity
    let M : ℝ := 2 * (R + 1)
    have hM : 0 < M := by positivity
    have hRM : R < M / 2 := by dsimp [M]; linarith
    let R₁ : ℝ := Real.sqrt d * M + 1
    have hR₁ : 0 < R₁ := by positivity
    let K₀ : Set (Eucl d) := e ⁻¹' Set.pi univ (fun _ : Fin d ↦ Icc (-M / 2) (M / 2))
    let K₁ : Set (Eucl d) := e ⁻¹' Set.pi univ (fun _ : Fin d ↦ Icc (-3 * M / 4) (3 * M / 4))
    have hK₁_ball : K₁ ⊆ closedBall (0 : Eucl d) R₁ := fun z hz ↦ by
      rw [mem_closedBall, dist_zero_right]
      have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt d * M) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ M ^ 2) fun i _ ↦ ?_).trans_eq ?_
        · have hi := hz i (mem_univ i); change -3 * M / 4 ≤ (e z) i ∧ (e z) i ≤ 3 * M / 4 at hi
          have habs : |(e z) i| ≤ M := abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
          have hsq_i : z.ofLp i ^ 2 ≤ M ^ 2 := by
            have hez : (e z) i = z.ofLp i := rfl
            rw [← hez, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          exact hsq_i
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hle : ‖z‖ ≤ Real.sqrt d * M := by
        nlinarith [norm_nonneg z, mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hM.le]
      linarith
    have hK₀_K₁ : K₀ ⊆ K₁ := fun z hz i _ ↦ by
      have hi := hz i (mem_univ i); change -M / 2 ≤ _ ∧ _ ≤ M / 2 at hi
      exact ⟨by change -3 * M / 4 ≤ _; linarith [hi.1], by change _ ≤ 3 * M / 4; linarith [hi.2]⟩
    have hR_le_R₁ : R ≤ R₁ := by
      have hd1 : (1 : ℝ) ≤ Real.sqrt d := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hd)
      dsimp [R₁]; nlinarith
    have hQ_ball : ∀ z : Eucl d, e z ∈ Q_pi d M → z ∈ closedBall (0 : Eucl d) R₁ := fun z hQ ↦ by
      rw [mem_closedBall, dist_zero_right]
      have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt d * M) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ M ^ 2) fun i _ ↦ ?_).trans_eq ?_
        · have hi := hQ i (mem_univ i); change -M < (e z) i ∧ (e z) i < M at hi
          have habs : |(e z) i| ≤ M := abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
          have hsq_i : z.ofLp i ^ 2 ≤ M ^ 2 := by
            have hez : (e z) i = z.ofLp i := rfl
            rw [← hez, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          exact hsq_i
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hle : ‖z‖ ≤ Real.sqrt d * M := by
        nlinarith [norm_nonneg z, mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hM.le]
      linarith
    let C_l1 : ℝ := Real.sqrt (3 * (4 * (2 * R₁) ^ 2 + 2 * R₁ ^ 2))
    let C_diag : ℝ := Real.sqrt (3 * (4 * (0 : ℝ) ^ 2 + R₁ ^ 2 + R₁ ^ 2))
    have hCl1_pos : 0 < C_l1 := Real.sqrt_pos.2 (by positivity)
    have hCdiag_pos : 0 < C_diag := Real.sqrt_pos.2 (by positivity)
    let θ : ℝ := min (1 / 2)
      (min ((η / 3) ^ 2 / (4 * C_l1 ^ 2 + 1)) ((η / 3) ^ 2 / (4 * C_diag ^ 2 + 1)))
    have hθ_mem : θ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (min_le_left _ _).trans_lt (by norm_num)⟩
    let ε₁ : ℝ := (η / 3) ^ 2 / (2 * C_l1 ^ 2 + 1)
    have hε₁_pos : 0 < ε₁ := by positivity
    have hθ_diag_le : 2 * θ * C_diag ≤ η / 3 := by
      have h1 : θ ≤ (η / 3) ^ 2 / (4 * C_diag ^ 2 + 1) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h2 : θ * (4 * C_diag ^ 2 + 1) ≤ (η / 3) ^ 2 := (le_div_iff₀ (by positivity)).mp h1
      have h3 : (2 * θ * C_diag) ^ 2 ≤ θ * (4 * C_diag ^ 2) := by
        nlinarith [sq_nonneg C_diag, hθ_mem.1, hθ_mem.2]
      have h4 : θ * (4 * C_diag ^ 2) ≤ θ * (4 * C_diag ^ 2 + 1) := by nlinarith [hθ_mem.1]
      nlinarith [show 0 ≤ 2 * θ * C_diag by positivity, show 0 ≤ η / 3 by positivity]
    have hεθ_l1_le : C_l1 * Real.sqrt (ε₁ + 2 * θ) ≤ η / 3 := by
      have hθ1 : θ ≤ (η / 3) ^ 2 / (4 * C_l1 ^ 2 + 1) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hθ2 : θ * (4 * C_l1 ^ 2 + 1) ≤ (η / 3) ^ 2 := (le_div_iff₀ (by positivity)).mp hθ1
      have hε2 : ε₁ * (2 * C_l1 ^ 2 + 1) ≤ (η / 3) ^ 2 :=
        (le_div_iff₀ (by positivity)).mp le_rfl
      have hsq : C_l1 ^ 2 * (ε₁ + 2 * θ) ≤ (η / 3) ^ 2 := by
        nlinarith [sq_nonneg C_l1, hθ_mem.1, hε₁_pos]
      rw [← Real.sqrt_sq hCl1_pos.le, ← Real.sqrt_mul (sq_nonneg C_l1),
        ← Real.sqrt_sq (by positivity : 0 ≤ η / 3)]
      exact Real.sqrt_le_sqrt hsq
    obtain ⟨g₀, hg₀_cd, hg₀_nn, hg₀_supp₀, hg₀_mass, hg₀_l1⟩ := happrox₀ hε₁_pos
    obtain ⟨gf, hgf_cd, hgf_nn, hgf_suppf, hgf_mass, hgf_l1⟩ := happroxf hε₁_pos
    have hg₀_supp : ∀ z, z ∉ closedBall (0 : Eucl d) R → g₀ z = 0 := fun z hz ↦
      hg₀_supp₀ z fun hb ↦ hz (closedBall_subset_closedBall
        ((le_max_left R₀ Rf).trans ((le_max_left _ _).trans (by linarith))) hb)
    have hgf_supp : ∀ z, z ∉ closedBall (0 : Eucl d) R → gf z = 0 := fun z hz ↦
      hgf_suppf z fun hb ↦ hz (closedBall_subset_closedBall
        ((le_max_right R₀ Rf).trans ((le_max_left _ _).trans (by linarith))) hb)
    obtain ⟨p, hp_l1, hp_K₀c⟩ := exists_cubeDensity_of_l1_approx hM hR hRM hθ_mem
      hg₀_cd hg₀_nn hg₀_supp hg₀_mass
    obtain ⟨q, hq_l1, hq_K₀c⟩ := exists_cubeDensity_of_l1_approx hM hR hRM hθ_mem
      hgf_cd hgf_nn hgf_supp hgf_mass
    obtain ⟨S, hS, hS_out, hS_jac⟩ := exists_cube_knotheRosenblatt d hM p q
    let S_E : Eucl d → Eucl d := fun z ↦ e.symm (S (e z))
    have hS_meas : Measurable S := by
      refine measurable_of_isOpen fun U hU ↦ ?_
      have hpre : S ⁻¹' U = (Q_pi d M ∩ S ⁻¹' U) ∪ ((Q_pi d M)ᶜ ∩ U) := by
        ext x
        by_cases hx : x ∈ Q_pi d M <;> simp [hx, hS_out]
      rw [hpre]
      exact (hS.contDiffOn.continuousOn.isOpen_inter_preimage
        (isOpen_Q_pi M) hU).measurableSet.union
        ((isOpen_Q_pi M).measurableSet.compl.inter hU.measurableSet)
    have hSE_meas : Measurable S_E :=
      (eLpD d).symm.continuous.measurable.comp (hS_meas.comp (eLpD d).continuous.measurable)
    have hmap_pq : (wdReal volume (p.ρ ∘ e)).map S_E = wdReal volume (q.ρ ∘ e) :=
      withDensity_map_of_cube_diffeo p q hS hS_out hS_jac hS_meas
    obtain ⟨V, hV_cont, hV_lip, hV_bdd, hV_zero, ⟨L, hV_lip_all⟩, hV_flow⟩ :=
      eulerian_velocity_flow_of_cube_diffeo hM hT hS hS_out
    let Φ_T : Eucl d → Eucl d := fun z ↦ ODE.nonautFlowGlobal V 0 z T
    have hΦ_T_lip : LipschitzWith (Real.exp (L * |T - 0|)).toNNReal Φ_T :=
      LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
        dsimp only [Φ_T]
        rw [ODE.nonautFlowGlobal_eq_nonautFlow (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le)
            hV_cont.continuousOn (fun t _ x y ↦ (hV_lip_all t).norm_sub_le x y) z₁,
          ODE.nonautFlowGlobal_eq_nonautFlow (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le)
            hV_cont.continuousOn (fun t _ x y ↦ (hV_lip_all t).norm_sub_le x y) z₂,
          Real.coe_toNNReal _ (Real.exp_nonneg _)]
        simpa [mul_comm] using ODE.dist_nonautFlow_self_le (left_mem_Icc.2 hT.le)
          (right_mem_Icc.2 hT.le) hV_cont.continuousOn
          (fun t _ x y ↦ (hV_lip_all t).norm_sub_le x y) z₁ z₂
    have hΦ_T_mem_K₁ : ∀ z ∈ K₁, Φ_T z ∈ K₁ := fun z hz ↦ by
      dsimp only [Φ_T]
      rw [ODE.nonautFlowGlobal_eq_nonautFlow (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le)
        hV_cont.continuousOn (fun t _ x y ↦ (hV_lip_all t).norm_sub_le x y) z]
      exact ODE.nonautFlow_mem_of_mem (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le)
        hV_cont.continuousOn (fun t _ x y ↦ (hV_lip_all t).norm_sub_le x y)
        (fun t _ w hw ↦ hV_zero t w hw) hz
    have hΦ_T_disp : ∀ z : Eucl d, ‖Φ_T z - z‖ ≤ 2 * R₁ := fun z ↦ by
      by_cases hz : z ∈ K₁
      · have h1 := mem_closedBall.mp (hK₁_ball (hΦ_T_mem_K₁ z hz))
        have h2 := mem_closedBall.mp (hK₁_ball hz)
        rw [dist_zero_right] at h1 h2; linarith [norm_sub_le (Φ_T z) z]
      · have hzT : Φ_T z = z := by
          dsimp only [Φ_T]
          rw [ODE.nonautFlowGlobal_eq_nonautFlow (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le)
            hV_cont.continuousOn (fun t _ x y ↦ (hV_lip_all t).norm_sub_le x y) z]
          exact ODE.nonautFlow_eq_const_of_notMem (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le)
            hV_cont.continuousOn (fun t _ x y ↦ (hV_lip_all t).norm_sub_le x y)
            (fun t _ w hw ↦ hV_zero t w hw) hz
        rw [hzT, sub_self, norm_zero]; positivity
    have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin d)
    have he_emb : MeasurableEmbedding e := (eLpD d).toHomeomorph.measurableEmbedding
    let Q_E : Set (Eucl d) := e ⁻¹' Q_pi d M
    have hcube_props (r : CubeDensity d M) :
        Integrable (r.ρ ∘ e) volume ∧ (wdReal volume (r.ρ ∘ e)) univ = 1 ∧
        (wdReal volume (r.ρ ∘ e)) Q_Eᶜ = 0 := by
      have hint : Integrable (r.ρ ∘ e) volume := (hmp.integrable_comp_emb he_emb).2 r.ρ_int
      refine ⟨hint, ?_, ?_⟩
      · rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
          ← ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun z ↦ r.ρ_nonneg (e z))]
        change ENNReal.ofReal (∫ z, r.ρ (e z)) = 1
        rw [hmp.integral_comp he_emb r.ρ, r.ρ_mass, ENNReal.ofReal_one]
      · rw [withDensity_apply _ ((isOpen_Q_pi M).preimage e.continuous).measurableSet.compl]
        refine (setLIntegral_eq_zero_iff'
          ((isOpen_Q_pi M).preimage e.continuous).measurableSet.compl
          (ENNReal.measurable_ofReal.comp_aemeasurable hint.aemeasurable).restrict).mpr
          (Eventually.of_forall fun z hz ↦ ?_)
        simp [r.ρ_supp (e z) hz]
    obtain ⟨hp_int, hp_univ, hp_QE_null⟩ := hcube_props p
    obtain ⟨hq_int, hq_univ, hq_QE_null⟩ := hcube_props q
    let μ_p := mkWassersteinOfBall (wdReal volume (p.ρ ∘ e)) hp_univ
      (measure_mono_null (compl_subset_compl.mpr fun z hz ↦ hQ_ball z hz) hp_QE_null)
    let μ_q := mkWassersteinOfBall (wdReal volume (q.ρ ∘ e)) hq_univ
      (measure_mono_null (compl_subset_compl.mpr fun z hz ↦ hQ_ball z hz) hq_QE_null)
    let ν_pT := TauCeti.WassersteinSpace.map Φ_T (fun _ ↦ measurable_edist_right)
      hΦ_T_lip.continuous.measurable hΦ_T_lip μ_p
    let G : Set (Eucl d) := K₀ ∩ S_E ⁻¹' K₀
    have hK₀_closed : IsClosed K₀ := (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage e.continuous
    have hG_meas : MeasurableSet G :=
      hK₀_closed.measurableSet.inter (hSE_meas hK₀_closed.measurableSet)
    have hG_compl_le : (wdReal volume (p.ρ ∘ e)) Gᶜ ≤ ENNReal.ofReal (2 * θ) := by
      rw [show Gᶜ = K₀ᶜ ∪ S_E ⁻¹' K₀ᶜ from compl_inter _ _]
      refine (measure_union_le _ _).trans ?_
      rw [← Measure.map_apply hSE_meas hK₀_closed.measurableSet.compl, hmap_pq,
        show (2 : ℝ) * θ = θ + θ by ring, ENNReal.ofReal_add hθ_mem.1.le hθ_mem.1.le]
      exact add_le_add hp_K₀c hq_K₀c
    let f₀ : Eucl d → ℝ :=
      (closedBall (0 : Eucl d) R).indicator (fun z ↦ (m₀.rnDeriv volume z).toReal)
    let ff : Eucl d → ℝ :=
      (closedBall (0 : Eucl d) R).indicator (fun z ↦ (mf.rnDeriv volume z).toReal)
    have hrnd_props (m : Measure (Eucl d)) [IsProbabilityMeasure m] (hm_ac : m ≪ volume)
        {R' : ℝ} (hm_supp : m.support ⊆ closedBall (0 : Eucl d) R') (hR'R : R' ≤ R)
        {g : Eucl d → ℝ} (hg_int : Integrable g volume)
        (hg_l1 : ∫ z, |((m.rnDeriv volume z).toReal) - g z| ∂volume ≤ ε₁) :
        let f : Eucl d → ℝ :=
          (closedBall (0 : Eucl d) R).indicator (fun z ↦ (m.rnDeriv volume z).toReal)
        Integrable f volume ∧ (∀ z, 0 ≤ f z) ∧ (∫ z, f z ∂volume = 1) ∧
        (∀ z, z ∉ closedBall (0 : Eucl d) R → f z = 0) ∧
        wdReal volume f = m ∧ (∫ z, |f z - g z| ∂volume ≤ ε₁) := by
      intro f
      have hf_int : Integrable f volume :=
        Measure.integrable_toReal_rnDeriv.indicator isClosed_closedBall.measurableSet
      have hf_nn : ∀ z, 0 ≤ f z := fun z ↦
        indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) z
      have hm_null : m (closedBall (0 : Eucl d) R)ᶜ = 0 :=
        measure_mono_null (compl_subset_compl.mpr
          (hm_supp.trans (closedBall_subset_closedBall hR'R))) m.measure_compl_support
      have hwd_rn : wdReal volume (fun z ↦ (m.rnDeriv volume z).toReal) = m := by
        change volume.withDensity (fun z ↦ ENNReal.ofReal (m.rnDeriv volume z).toReal) = m
        rw [withDensity_congr_ae
          ((m.rnDeriv_ne_top volume).mono fun _ hx ↦ ENNReal.ofReal_toReal hx),
          m.withDensity_rnDeriv_eq volume hm_ac]
      have hf_ae : f =ᵐ[volume] fun z ↦ (m.rnDeriv volume z).toReal := by
        rw [← hwd_rn, withDensity_apply _ isClosed_closedBall.measurableSet.compl] at hm_null
        exact ((setLIntegral_eq_zero_iff' isClosed_closedBall.measurableSet.compl
          (ENNReal.measurable_ofReal.comp_aemeasurable
            Measure.integrable_toReal_rnDeriv.aemeasurable).restrict).mp hm_null).mono
          fun z hz ↦ by
            by_cases hzR : z ∈ closedBall (0 : Eucl d) R
            · simp [f, hzR]
            · have h0 : (m.rnDeriv volume z).toReal = 0 :=
                (ENNReal.ofReal_eq_zero.mp (hz hzR)).antisymm ENNReal.toReal_nonneg
              simp [f, hzR, h0]
      have hf_mass : ∫ z, f z ∂volume = 1 := by
        rw [integral_congr_ae hf_ae, Measure.integral_toReal_rnDeriv hm_ac]; simp [measureReal_def]
      have hwd_f : wdReal volume f = m :=
        (withDensity_congr_ae (hf_ae.mono fun z hz ↦ by dsimp only; rw [hz])).trans hwd_rn
      have hf_gl1 : ∫ z, |f z - g z| ∂volume ≤ ε₁ := by
        calc ∫ z, |f z - g z| ∂volume
            = ∫ z, |(m.rnDeriv volume z).toReal - g z| ∂volume :=
              integral_congr_ae (hf_ae.mono fun z hz ↦ by dsimp only; rw [hz])
          _ ≤ ε₁ := hg_l1
      exact ⟨hf_int, hf_nn, hf_mass, fun z hz ↦ indicator_of_notMem hz _, hwd_f, hf_gl1⟩
    have hg₀_int : Integrable g₀ volume := hg₀_cd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : Eucl d) R) hg₀_supp)
    have hgf_int : Integrable gf volume := hgf_cd.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : Eucl d) R) hgf_supp)
    obtain ⟨hf₀_int, hf₀_nn, hf₀_mass, hf₀_supp, hwd_f₀, hf₀_gl1⟩ :=
      hrnd_props m₀ hμ₀_ac hR₀' ((le_max_left _ _).trans ((le_max_right _ _).trans (by linarith)))
        hg₀_int hg₀_l1
    obtain ⟨hff_int, hff_nn, hff_mass, hff_supp, hwd_ff, hff_gl1⟩ :=
      hrnd_props mf hμf_ac hRf' ((le_max_right _ _).trans ((le_max_right _ _).trans (by linarith)))
        hgf_int hgf_l1
    have hf₀_pl1 : ∫ z, |f₀ z - (p.ρ ∘ e) z| ∂volume ≤ ε₁ + 2 * θ := by
      have h1 := integral_mono (hf₀_int.sub hp_int).norm
        ((hf₀_int.sub hg₀_int).norm.add (hg₀_int.sub hp_int).norm)
        fun z ↦ abs_sub_le (f₀ z) (g₀ z) ((p.ρ ∘ e) z)
      have h2 := integral_add (hf₀_int.sub hg₀_int).norm (hg₀_int.sub hp_int).norm
      simp only [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs, e, Function.comp_def] at h1 h2
      dsimp only [f₀, e, Function.comp_def]; linarith
    have hqp_fl1 : ∫ z, |(q.ρ ∘ e) z - ff z| ∂volume ≤ ε₁ + 2 * θ := by
      have h1 := integral_mono (hq_int.sub hff_int).norm
        ((hq_int.sub hgf_int).norm.add (hgf_int.sub hff_int).norm)
        fun z ↦ abs_sub_le ((q.ρ ∘ e) z) (gf z) (ff z)
      have h2 := integral_add (hq_int.sub hgf_int).norm (hgf_int.sub hff_int).norm
      simp only [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs, abs_sub_comm (gf _)] at h1 h2
      calc ∫ z, |(q.ρ ∘ e) z - ff z| ∂volume
          ≤ (∫ z, |gf z - q.ρ ((eLpD d) z)|) + ∫ z, |ff z - gf z| ∂volume := by
            simpa only [abs_sub_comm (gf _), e, Function.comp_def] using h1.trans_eq h2
        _ ≤ 2 * θ + ε₁ := add_le_add hq_l1 hff_gl1
        _ = ε₁ + 2 * θ := add_comm _ _
    refine ⟨V, hV_cont, hV_lip, hV_bdd, fun μ hμ ↦ ?_⟩
    let ν : ℝ → FiniteMeasure (Eucl d) :=
      fun t ↦ (μ t : ProbabilityMeasure (Eucl d)).toFiniteMeasure
    have hcont1 : Continuous (ProbabilityMeasure.toFiniteMeasure (Ω := Eucl d)) :=
      continuous_induced_dom (f := ProbabilityMeasure.toFiniteMeasure)
    have hν_cont : ContinuousOn ν (Icc 0 T) :=
      (hcont1.comp TauCeti.WassersteinSpace.continuous_toProbabilityMeasure).comp_continuousOn hμ.1
    have hce_ν : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure (Eucl d))) V 0 T := by
      have hce0 : TauCeti.IsContinuityEquation (fun t ↦ (ν t : Measure (Eucl d)))
          (fun t x ↦ if t ∈ Icc (0 : ℝ) T then V t x else 0) 0 T := by
        simpa [ν] using hμ.2.1
      refine hce0.congr hV_cont.measurable (Eventually.of_forall fun t ht ↦
        Eventually.of_forall fun x ↦ ?_)
      simp only [Ioo_subset_Icc_self ht, ↓reduceIte]
    have hT_eq := MeasureTheory.eq_map_flow_of_isContinuityEquation
      (Φ := fun s t x ↦ ODE.nonautFlowGlobal V s x t) (a := (0 : ℝ)) (b := T)
      hV_cont hV_lip_all
      (fun s x ↦ ODE.nonautFlowGlobal_init V s x)
      (fun s x τ ↦ ODE.hasDerivAt_nonautFlowGlobal hV_cont
        (fun t x y ↦ (hV_lip_all t).norm_sub_le x y) s x τ)
      hce_ν hν_cont (right_mem_Icc.2 hT.le)
    simp only [ν, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, hμ.2.2] at hT_eq
    have hd1 : dist (μ T) ν_pT ≤ η / 3 := by
      have hp_mass' : ∫ x : Eucl d, (p.ρ ∘ e) x ∂volume = 1 :=
        (hmp.integral_comp he_emb p.ρ).trans p.ρ_mass
      have hνpT_map : ((ν_pT : ProbabilityMeasure (Eucl d)) : Measure (Eucl d)) =
          (wdReal volume (p.ρ ∘ e)).map Φ_T := by
        simp only [ν_pT, μ_p, TauCeti.WassersteinSpace.coe_map,
          ProbabilityMeasure.toMeasure_map, mkWassersteinOfBall_coe]
      refine (wasserstein_dist_map_le_of_l1 hf₀_int hp_int hf₀_nn (fun z ↦ p.ρ_nonneg (e z))
        hf₀_mass hp_mass'
        hR₁ (fun z hz ↦ hf₀_supp z fun hB ↦ hz (closedBall_subset_closedBall hR_le_R₁ hB))
        (fun z hz ↦ p.ρ_supp (e z) fun hQ ↦ hz (hQ_ball z hQ))
        hΦ_T_lip.continuous (C₀ := 2 * R₁) hΦ_T_disp (μ T) ν_pT
        (by rw [hT_eq, hwd_f₀]) hνpT_map).trans ?_
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf₀_pl1) hCl1_pos.le).trans hεθ_l1_le
    have hd2 : dist ν_pT μ_q ≤ η / 3 := by
      let μ_p_m := wdReal volume (p.ρ ∘ e)
      have hμ_p_m_univ : μ_p_m univ = 1 := hp_univ
      have : IsFiniteMeasure μ_p_m := ⟨by rw [hμ_p_m_univ]; exact ENNReal.one_lt_top⟩
      have hsplit_p : μ_p_m = (1 : ℝ≥0∞) • μ_p_m.restrict G + (1 : ℝ≥0∞) • μ_p_m.restrict Gᶜ := by
        rw [one_smul, one_smul]; exact (Measure.restrict_add_restrict_compl hG_meas).symm
      have hG_agree : (μ_p_m.restrict G).map Φ_T = (μ_p_m.restrict G).map S_E :=
        Measure.map_congr ((ae_restrict_mem hG_meas).mono fun z hz ↦ hV_flow z hz.1 hz.2)
      have hνpT_eq : ((ν_pT : ProbabilityMeasure (Eucl d)) : Measure (Eucl d)) =
          ((1 : ℝ≥0∞) • (μ_p_m.restrict G).map S_E +
            (1 : ℝ≥0∞) • (μ_p_m.restrict Gᶜ).map Φ_T).map id := by
        rw [Measure.map_id]
        simp only [ν_pT, μ_p, TauCeti.WassersteinSpace.coe_map,
          ProbabilityMeasure.toMeasure_map, mkWassersteinOfBall_coe]
        change μ_p_m.map Φ_T = _
        conv_lhs => rw [hsplit_p]
        rw [Measure.map_add _ _ hΦ_T_lip.continuous.measurable,
          Measure.map_smul (hf := hΦ_T_lip.continuous.aemeasurable),
          Measure.map_smul (hf := hΦ_T_lip.continuous.aemeasurable), hG_agree]
      have hμq_eq : ((μ_q : ProbabilityMeasure (Eucl d)) : Measure (Eucl d)) =
          ((1 : ℝ≥0∞) • (μ_p_m.restrict G).map S_E +
            (1 : ℝ≥0∞) • (μ_p_m.restrict Gᶜ).map S_E).map id := by
        rw [Measure.map_id]
        simp only [μ_q, mkWassersteinOfBall_coe]
        change wdReal volume (q.ρ ∘ e) = _
        rw [← hmap_pq]
        change μ_p_m.map S_E = _
        conv_lhs => rw [hsplit_p]
        rw [Measure.map_add _ _ hSE_meas,
          Measure.map_smul (hf := hSE_meas.aemeasurable),
          Measure.map_smul (hf := hSE_meas.aemeasurable)]
      by_cases hGc0 : μ_p_m Gᶜ = 0
      · have hrest0 : μ_p_m.restrict Gᶜ = 0 := Measure.restrict_eq_zero.mpr hGc0
        rw [TauCeti.WassersteinSpace.dist_def, hνpT_eq, hμq_eq, hrest0, Measure.map_zero,
          Measure.map_zero, smul_zero, add_zero, TauCeti.wassersteinEDist_self,
          ENNReal.toReal_zero]
        positivity
      · have hQE_in_Gc : μ_p_m.restrict Gᶜ Q_Eᶜ = 0 := by
          dsimp only [μ_p_m]
          exact measure_mono_null (fun _ h ↦ h)
            (nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le Gᶜ Q_Eᶜ).trans hp_QE_null.le))
        have hsupp1 : ∀ᵐ z ∂((μ_p_m.restrict Gᶜ).map Φ_T), z ∈ closedBall (0 : Eucl d) R₁ := by
          rw [ae_iff, ← Set.compl_def, Measure.map_apply hΦ_T_lip.continuous.measurable
            isClosed_closedBall.measurableSet.compl]
          refine measure_mono_null (fun z hz ↦ ?_) hQE_in_Gc
          by_contra hzQE
          have hzQE' : z ∈ Q_E := not_not.mp hzQE
          apply hz
          by_cases hzK₁ : z ∈ K₁
          · exact hK₁_ball (hΦ_T_mem_K₁ z hzK₁)
          · have hzT : Φ_T z = z := by
              dsimp only [Φ_T]
              rw [ODE.nonautFlowGlobal_eq_nonautFlow (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le)
                hV_cont.continuousOn (fun t _ x y ↦ (hV_lip_all t).norm_sub_le x y) z]
              exact ODE.nonautFlow_eq_const_of_notMem (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le)
                hV_cont.continuousOn (fun t _ x y ↦ (hV_lip_all t).norm_sub_le x y)
                (fun t _ w hw ↦ hV_zero t w hw) hzK₁
            rw [hzT]; exact hQ_ball z hzQE'
        have hsupp2 : ∀ᵐ z ∂((μ_p_m.restrict Gᶜ).map S_E), z ∈ closedBall (0 : Eucl d) R₁ := by
          rw [ae_iff, ← Set.compl_def, Measure.map_apply hSE_meas
            isClosed_closedBall.measurableSet.compl]
          refine measure_mono_null (fun z hz ↦ ?_) hQE_in_Gc
          by_contra hzQE
          have hzQE' : z ∈ Q_E := not_not.mp hzQE
          apply hz
          have h1S : (fun x : FinR d ↦ (1 - (1 : ℝ)) • x + (1 : ℝ) • S x) = S := by ext x; simp
          have hS_bijOn := hS.bijOn_combo (right_mem_Icc.2 zero_le_one)
          rw [h1S] at hS_bijOn
          have hS_maps : S (e z) ∈ Q_pi d M := hS_bijOn.mapsTo hzQE'
          exact hQ_ball (S_E z) (by simpa [S_E, e] using hS_maps)
        have hfin1 : IsFiniteMeasure ((μ_p_m.restrict Gᶜ).map Φ_T) :=
          ⟨by rw [Measure.map_apply hΦ_T_lip.continuous.measurable MeasurableSet.univ,
                preimage_univ, Measure.restrict_apply_univ]; exact measure_lt_top μ_p_m _⟩
        have hfin2 : IsFiniteMeasure ((μ_p_m.restrict Gᶜ).map S_E) :=
          ⟨by rw [Measure.map_apply hSE_meas MeasurableSet.univ, preimage_univ,
                Measure.restrict_apply_univ]; exact measure_lt_top μ_p_m _⟩
        have hu1 : ((μ_p_m.restrict Gᶜ).map Φ_T) univ = μ_p_m Gᶜ := by
          rw [Measure.map_apply hΦ_T_lip.continuous.measurable MeasurableSet.univ, preimage_univ,
            Measure.restrict_apply_univ]
        have hu2 : ((μ_p_m.restrict Gᶜ).map S_E) univ = μ_p_m Gᶜ := by
          rw [Measure.map_apply hSE_meas MeasurableSet.univ, preimage_univ,
            Measure.restrict_apply_univ]
        have hbd := wasserstein_dist_map_le_of_diag_add_prod
          (μ₀ := (μ_p_m.restrict G).map S_E) (μ₁ := (μ_p_m.restrict Gᶜ).map Φ_T)
          (μ₂ := (μ_p_m.restrict Gᶜ).map S_E)
          (c₁ := 1) (c₂ := (μ_p_m Gᶜ)⁻¹) (c := 1) (ENNReal.inv_ne_top.mpr hGc0)
          (by rw [hu2, ENNReal.inv_mul_cancel hGc0 (measure_ne_top μ_p_m _)])
          (by rw [hu1, ENNReal.inv_mul_cancel hGc0 (measure_ne_top μ_p_m _)])
          continuous_id (C₀ := (0 : ℝ)) (fun _ ↦ by simp) (sq_nonneg R₁) (sq_nonneg R₁)
          (lintegral_norm_sq_le_of_ball hsupp1) (lintegral_norm_sq_le_of_ball hsupp2)
          ν_pT μ_q hνpT_eq hμq_eq
        rw [hu1, hu2, ENNReal.toReal_inv,
          inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hGc0, measure_ne_top μ_p_m _⟩),
          one_mul] at hbd
        have htoReal_le : (μ_p_m Gᶜ).toReal ≤ 2 * θ :=
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top hG_compl_le).trans_eq
            (ENNReal.toReal_ofReal (by positivity))
        refine hbd.trans ?_
        have hsq_eq : Real.sqrt ((μ_p_m Gᶜ).toReal * (3 * (4 * (0 : ℝ) ^ 2 + R₁ ^ 2 + R₁ ^ 2))) =
            Real.sqrt (μ_p_m Gᶜ).toReal * C_diag :=
          Real.sqrt_mul ENNReal.toReal_nonneg _
        rw [hsq_eq]
        have hθ_sqrt : Real.sqrt (2 * θ) * C_diag ≤ η / 3 := by
          have h1 : θ ≤ (η / 3) ^ 2 / (4 * C_diag ^ 2 + 1) :=
            (min_le_right _ _).trans (min_le_right _ _)
          have h2 : θ * (4 * C_diag ^ 2 + 1) ≤ (η / 3) ^ 2 := (le_div_iff₀ (by positivity)).mp h1
          have h3 : (Real.sqrt (2 * θ) * C_diag) ^ 2 ≤ (η / 3) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            calc 2 * θ * C_diag ^ 2 = 2 * (θ * C_diag ^ 2) := by ring
              _ ≤ 4 * (θ * C_diag ^ 2) + θ := by
                  linarith [mul_nonneg hθ_mem.1.le (sq_nonneg C_diag), hθ_mem.1]
              _ = θ * (4 * C_diag ^ 2 + 1) := by ring
              _ ≤ (η / 3) ^ 2 := h2
          have h4 := Real.sqrt_le_sqrt h3
          rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h4
        exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt htoReal_le)
          hCdiag_pos.le).trans hθ_sqrt
    have hd3 : dist μ_q μf ≤ η / 3 := by
      have hq_mass' : ∫ x : Eucl d, (q.ρ ∘ e) x ∂volume = 1 :=
        (hmp.integral_comp he_emb q.ρ).trans q.ρ_mass
      have hμq_id : ((μ_q : ProbabilityMeasure (Eucl d)) : Measure (Eucl d)) =
          (wdReal volume (q.ρ ∘ e)).map id := by
        rw [Measure.map_id]; simp only [μ_q, mkWassersteinOfBall_coe]
      have hμf_id : ((μf : ProbabilityMeasure (Eucl d)) : Measure (Eucl d)) =
          (wdReal volume ff).map id := by
        rw [Measure.map_id, hwd_ff]
      refine (wasserstein_dist_map_le_of_l1 hq_int hff_int (fun z ↦ q.ρ_nonneg (e z)) hff_nn
        hq_mass' hff_mass hR₁ (fun z hz ↦ q.ρ_supp (e z) fun hQ ↦ hz (hQ_ball z hQ))
        (fun z hz ↦ hff_supp z fun hB ↦ hz (closedBall_subset_closedBall hR_le_R₁ hB))
        continuous_id (C₀ := (0 : ℝ)) (fun _ ↦ by simp) μ_q μf hμq_id hμf_id).trans ?_
      have hC_le : Real.sqrt (3 * (4 * (0 : ℝ) ^ 2 + 2 * R₁ ^ 2)) ≤ C_l1 := by
        refine Real.sqrt_le_sqrt ?_
        have hR1sq : 0 ≤ R₁ ^ 2 := sq_nonneg R₁
        linarith
      exact (mul_le_mul hC_le (Real.sqrt_le_sqrt hqp_fl1) (Real.sqrt_nonneg _)
        hCl1_pos.le).trans hεθ_l1_le
    linarith [dist_triangle4 (μ T) ν_pT μ_q μf]

end Papers.arxiv_2205_09241
