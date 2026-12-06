module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Almaraz, Piotr Kalita, José A. Langa,
   Fernando Soler-Toscano, "Structural stability of invasion graphs for Lotka--Volterra
   systems", arXiv:2209.09802, https://arxiv.org/abs/2209.09802. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.UnstableManifold
public import TauCeti.Analysis.ODE.LyapunovPerron.Local

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.UniformOn

/-!
# Local Unstable Manifold and Hadamard–Perron Theorems

Formalizes the local invariant-manifold prerequisites used in Section 3 and Section 4.2
(`arXiv:2209.09802v6`): the local nonhyperbolic unstable manifold theorem and the hyperbolic
Hadamard–Perron local stable and unstable manifold theorem on finite-dimensional real normed
spaces.

## Main declarations

- `local_unstable_manifold_thm`: local $C^k$ (`3 ≤ k`) unstable manifold at a possibly
  nonhyperbolic equilibrium.
- `hadamard_perron_thm`: local $C^k$ (`3 ≤ k`) stable and unstable manifolds at a hyperbolic
  equilibrium with forward/backward invariance and local confinement characterizations.

## Source correspondence

- `ecology_v03_03_24_submit_PK.tex` (`arXiv:2209.09802v6`):
  Invariant-manifold infrastructure supporting Theorem 18 (Section 4.2).
-/

public section

namespace Papers.arxiv_2209_09802

open Filter Function Matrix Metric NormedSpace Set Topology
open scoped BoundedContinuousFunction ContDiff NNReal

/-! ### 1. Local Stable and Unstable Manifold Theorems (Section 3.1) -/

section InvariantManifolds

/-- **Nonhyperbolic local unstable manifold theorem** (`\label{thm:unstable}`, L314–328): at an
equilibrium `f 0 = 0` of a `C^k` (`3 ≤ k`) vector field on a finite-dimensional real normed space
`E`, `fderiv ℝ f 0` admits a spectral trichotomy `(Pc, Ps, Pu)` whose unstable range captures all
positive eigenvalues and carries a `C^k` graph `Φ : V₀ → E_s + E_c` tangent to `range Pu` at `0`
that is negatively invariant and converges to `0` as `t → -∞`. -/
theorem local_unstable_manifold_thm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {k : ℕ} (hk : 3 ≤ k) (hf : ContDiffAt ℝ k f 0) (hf0 : f 0 = 0) :
    ∃ (Pc Ps Pu : E →L[ℝ] E) (Kh α : ℝ), 0 < Kh ∧ 0 < α ∧
      (∀ γ : ℝ, 0 < γ → γ < α →
        ∃ Kc : ℝ, 0 < Kc ∧
          Dynamics.HasExponentialTrichotomy (fderiv ℝ f 0) Pc Ps Pu Kc Kh γ α) ∧
      (∀ (μ : ℝ) (v : E), 0 < μ → fderiv ℝ f 0 v = μ • v →
        Pu v = v ∧ v ∈ Set.range (Pu : E →ₗ[ℝ] E)) ∧
      ∃ (V₀ : Set E) (r : ℝ) (Φ : E → E),
        IsOpen V₀ ∧ (0 : E) ∈ V₀ ∧ 0 < r ∧
        ContDiffOn ℝ k Φ V₀ ∧
        Φ 0 = 0 ∧ HasFDerivAt Φ (0 : E →L[ℝ] E) 0 ∧
        (∀ ξ : E, Pu (Φ ξ) = 0) ∧
        (∀ ξ : E, Φ ξ ∈ Set.range ((Pc + Ps : E →L[ℝ] E) : E →ₗ[ℝ] E)) ∧
        (∀ ξ : E, Φ (Pu ξ) = Φ ξ) ∧
        ∀ v ∈ V₀ ∩ Set.range (Pu : E →ₗ[ℝ] E), ∃ y : ℝ → E,
          y 0 = v + Φ v ∧
          (∀ t ≤ (0 : ℝ), HasDerivWithinAt y (f (y t)) (Iic 0) t) ∧
          (∀ t < (0 : ℝ), HasDerivAt y (f (y t)) t) ∧
          (∀ t ≤ (0 : ℝ),
            y t ∈ (fun x ↦ x + Φ x) '' (V₀ ∩ Set.range (Pu : E →ₗ[ℝ] E))) ∧
          (∀ t ≤ (0 : ℝ), y t ∈ ball (0 : E) r) ∧
          Tendsto y atBot (𝓝 0) ∧
          (∀ z : ℝ → E, z 0 = v + Φ v →
            (∀ t ∈ Iic (0 : ℝ),
              z t ∈ ball (0 : E) r ∧ HasDerivWithinAt z (f (z t)) (Iic 0) t) →
            EqOn z y (Iic 0)) := by
  obtain ⟨Pc, Ps, Pu, Kh, α, hKh, hα, htrich, heig, V₀, r, Φ,
    hV₀, h0V₀, hr, hΦ_cd, hΦ0, hΦ_der, hPuΦ, hΦPu, hcurve⟩ :=
    ODE.exists_localUnstableManifold_of_contDiffAt (le_trans (by decide : 1 ≤ 3) hk) hf hf0
  obtain ⟨Kc, _, htrich0⟩ := htrich (α / 2) (half_pos hα) (half_lt_self hα)
  have hker : LinearMap.ker (Pu : E →ₗ[ℝ] E) =
      LinearMap.range ((Pc + Ps : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
    htrich0.ker_projUnstable_eq_range_add
  have hΦ_cs : ∀ ξ : E, Φ ξ ∈ Set.range ((Pc + Ps : E →L[ℝ] E) : E →ₗ[ℝ] E) := fun ξ ↦ by
    have hmem : Φ ξ ∈ LinearMap.ker (Pu : E →ₗ[ℝ] E) := hPuΦ ξ
    rw [hker] at hmem
    exact hmem
  exact ⟨Pc, Ps, Pu, Kh, α, hKh, hα, htrich, heig, V₀, r, Φ,
    hV₀, h0V₀, hr, hΦ_cd, hΦ0, hΦ_der, hPuΦ, hΦ_cs, hΦPu, hcurve⟩

private noncomputable def lpGauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E →L[ℝ] E) (sol : E → ℝ≥0 →ᵇ E) (ξ : E) : ℝ :=
  sSup (Set.range fun t : ℝ≥0 ↦ ‖Q (sol ξ t)‖)

private lemma lpGauge_bddAbove {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E →L[ℝ] E) (sol : E → ℝ≥0 →ᵇ E) (ξ : E) :
    BddAbove (Set.range fun t : ℝ≥0 ↦ ‖Q (sol ξ t)‖) := by
  refine ⟨‖Q‖ * ‖sol ξ‖, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (Q.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((sol ξ).norm_coe_le_norm t) (norm_nonneg _))

private lemma continuous_lpGauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E →L[ℝ] E) {C_LP : ℝ} (hC : 0 ≤ C_LP) {sol : E → ℝ≥0 →ᵇ E}
    (hsol : ∀ a b : E, dist (sol a) (sol b) ≤ C_LP * dist a b) :
    Continuous (lpGauge Q sol) := by
  refine continuous_iff_continuousAt.2 fun ξ ↦ Metric.continuousAt_iff.2 fun δ hδ ↦ ?_
  let L : ℝ := ‖Q‖ * C_LP
  have hL : 0 ≤ L := mul_nonneg (norm_nonneg _) hC
  refine ⟨δ / (L + 1), div_pos hδ (by positivity), fun ζ hζ ↦ ?_⟩
  have hle (a b : E) : lpGauge Q sol a - lpGauge Q sol b ≤ L * dist a b := by
    refine sub_le_iff_le_add.mpr (csSup_le (Set.range_nonempty _) ?_)
    rintro _ ⟨t, rfl⟩
    have htri := norm_sub_norm_le (Q (sol a t)) (Q (sol b t))
    have hdiff : ‖Q (sol a t) - Q (sol b t)‖ ≤ L * dist a b := by
      calc ‖Q (sol a t) - Q (sol b t)‖ = ‖Q (sol a t - sol b t)‖ := by rw [map_sub]
        _ ≤ ‖Q‖ * ‖sol a t - sol b t‖ := Q.le_opNorm _
        _ = ‖Q‖ * dist (sol a t) (sol b t) := by rw [dist_eq_norm]
        _ ≤ ‖Q‖ * dist (sol a) (sol b) :=
          mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist t) (norm_nonneg _)
        _ ≤ ‖Q‖ * (C_LP * dist a b) :=
          mul_le_mul_of_nonneg_left (hsol a b) (norm_nonneg _)
        _ = L * dist a b := by ring
    have hsup : ‖Q (sol b t)‖ ≤ lpGauge Q sol b :=
      le_csSup (lpGauge_bddAbove Q sol b) ⟨t, rfl⟩
    linarith
  have hmul : (L + 1) * dist ζ ξ < δ := by
    rw [mul_comm]; exact (lt_div_iff₀ (by positivity : (0 : ℝ) < L + 1)).mp hζ
  have h1 : lpGauge Q sol ζ - lpGauge Q sol ξ < δ :=
    (hle ζ ξ).trans_lt (by nlinarith [dist_nonneg (x := ζ) (y := ξ)])
  have h2 : lpGauge Q sol ξ - lpGauge Q sol ζ < δ := by
    rw [dist_comm] at hmul
    exact (hle ξ ζ).trans_lt (by nlinarith [dist_nonneg (x := ξ) (y := ζ)])
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma localStable_invariance_and_smooth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A P : E →L[ℝ] E} {K α ε : ℝ≥0} {N : E → E} {r : ℝ} {k : ℕ}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hr : 0 < r) (hN_lip : LipschitzOnWith ε N (closedBall 0 r))
    (hsmall : 2 * K * (ε * 2) < α) (hN0 : N 0 = 0)
    (hP : IsIdempotentElem P) (hAP : Commute A P)
    (hN_ucd : TauCeti.UniformContDiffOn ℝ k N (ball (0 : E) r)) :
    let Ψ := ContinuousLinearMap.localStableGraphMap A P N r hs hu hr.le hN_lip hsmall
    let C_LP : ℝ := (K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α)
    let ρ : ℝ := r / (2 * (C_LP + 1))
    0 < ρ ∧ C_LP * ρ < r ∧
    ∃ V : Set E, IsOpen V ∧ (0 : E) ∈ V ∧
      (∀ ξ ∈ V, C_LP * ‖P ξ‖ < r) ∧
      (∀ ξ ∈ V, ‖P ξ‖ ≤ ρ) ∧
      ContDiffOn ℝ k Ψ V ∧
      (∀ x ∈ (fun v ↦ v + Ψ v) '' (V ∩ Set.range P),
        ∃ y : ℝ → E, IsIntegralCurveOn y (fun _ z ↦ A z + N z) (Ici 0) ∧ y 0 = x ∧
          MapsTo y (Ici 0) (ball 0 r) ∧
          (∀ t ≥ (0 : ℝ), y t ∈ (fun v ↦ v + Ψ v) '' (V ∩ Set.range P)) ∧
          Tendsto y atTop (𝓝 0)) := by
  intro Ψ C_LP ρ
  have hα : 0 < α := lt_of_le_of_lt zero_le hsmall
  have hαR : (0 : ℝ) < α := hα
  have hsmallR : 2 * (K : ℝ) * ((ε : ℝ) * 2) < α := by exact_mod_cast hsmall
  have hC_LP_nn : 0 ≤ C_LP :=
    div_nonneg K.coe_nonneg (sub_pos.mpr ((div_lt_one hαR).mpr hsmallR)).le
  have hρ_pos : 0 < ρ := div_pos hr (by positivity)
  have hC_LP_ρ : C_LP * ρ < r := by
    have hlt1 : C_LP / (2 * (C_LP + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    rw [show C_LP * ρ = r * (C_LP / (2 * (C_LP + 1))) by dsimp [ρ]; ring]
    exact (mul_lt_mul_of_pos_left hlt1 hr).trans_eq (mul_one r)
  let Nr : E → E := N ∘ TauCeti.radialRetraction r
  have hNr_lip : LipschitzWith (ε * 2) Nr := hN_lip.comp_radialRetraction hr.le
  let sol := ContinuousLinearMap.lyapunovPerronSolution A P Nr hs hu hα hNr_lip hsmall
  have hsol_lip : ∀ a b : E, dist (sol a) (sol b) ≤ C_LP * dist a b := fun a b ↦ by
    have hl := (ContinuousLinearMap.lipschitzWith_lyapunovPerronSolution
      hs hu hα hNr_lip hsmall).dist_le_mul a b
    have hlt : (2 * K * (ε * 2) / α : ℝ≥0) < 1 := (div_lt_one hα).2 hsmall
    rwa [NNReal.coe_div, NNReal.coe_sub hlt.le, NNReal.coe_one, NNReal.coe_div,
      NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat] at hl
  have hgauge_cont : Continuous (lpGauge P sol) := continuous_lpGauge P hC_LP_nn hsol_lip
  let V : Set E := {ξ : E | lpGauge P sol ξ < ρ}
  have h0V : (0 : E) ∈ V := by
    have hsol0 : sol 0 = 0 :=
      ContinuousLinearMap.lyapunovPerronSolution_zero hs hu hα hNr_lip hsmall (by simp [Nr, hN0])
    have hg0 : lpGauge P sol 0 = 0 := by
      dsimp only [lpGauge]
      refine le_antisymm
        (csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; rw [hsol0]; simp))
        (le_csSup (lpGauge_bddAbove P sol 0) ⟨0, by rw [hsol0]; simp⟩)
    simpa [V, hg0] using hρ_pos
  have hP_le_gauge (ξ : E) : ‖P ξ‖ ≤ lpGauge P sol ξ := by
    have h0 : ‖P (sol ξ 0)‖ ≤ lpGauge P sol ξ := le_csSup (lpGauge_bddAbove P sol ξ) ⟨0, rfl⟩
    rwa [ContinuousLinearMap.apply_lyapunovPerronSolution_zero hs hu hα hNr_lip hsmall hP hAP] at h0
  have hV_lt_r : ∀ ξ ∈ V, C_LP * ‖P ξ‖ < r := fun ξ hξ ↦
    (mul_le_mul_of_nonneg_left ((hP_le_gauge ξ).trans_lt hξ).le hC_LP_nn).trans_lt hC_LP_ρ
  have hV_le_ρ : ∀ ξ ∈ V, ‖P ξ‖ ≤ ρ := fun ξ hξ ↦ (hP_le_gauge ξ).trans hξ.le
  have hΨ_cd : ContDiffOn ℝ k Ψ V := by
    intro ξ hξ
    have hcd_P : ContDiffAt ℝ k Ψ (P ξ) :=
      ContinuousLinearMap.contDiffAt_localStableGraphMap_of_uniformContDiffOn
        hs hu hr.le hN_lip hsmall hN0 hN_ucd (hV_lt_r ξ hξ)
    have hΨ_comp : Ψ = fun x ↦ Ψ (P x) :=
      funext fun x ↦
        (ContinuousLinearMap.localStableGraphMap_map hs hu hr.le hN_lip hsmall hP x).symm
    rw [hΨ_comp]
    exact (hcd_P.comp ξ P.contDiff.contDiffAt).contDiffWithinAt
  have hΨ_char_ρ := ContinuousLinearMap.setOf_exists_isIntegralCurveOn_mapsTo_closedBall_eq_image
    hs hu hr.le hN_lip hsmall hN0 hP hAP hC_LP_ρ.le
  have hΨ_sol0 : ∀ v : E, ‖P v‖ ≤ ρ → P v + Ψ (P v) = sol (P v) 0 := fun v hv ↦ by
    have hPP : P (P v) = P v := by rw [← mul_apply_eq_comp, hP.eq]
    have hmem : P v + Ψ (P v) ∈
        (fun u ↦ u + Ψ u) '' (Set.range P ∩ closedBall 0 ρ) :=
      ⟨P v, ⟨⟨v, rfl⟩, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
    rw [← hΨ_char_ρ] at hmem
    obtain ⟨⟨y₁, hy₁_ic, hy₁_0, hy₁_maps⟩, _⟩ := hmem
    have hy₁_cut := (ContinuousLinearMap.isIntegralCurveOn_comp_radialRetraction_iff hy₁_maps).1
      hy₁_ic
    have heq := ContinuousLinearMap.eqOn_lyapunovPerronSolution_of_isIntegralCurveOn
      hs hu hα hNr_lip hsmall hP hAP hy₁_cut (B := r)
      (fun t ht ↦ mem_closedBall_zero_iff.1 (hy₁_maps ht)) (mem_Ici.mpr le_rfl)
    have hPy₁ : P (y₁ 0) = P v := by
      rw [hy₁_0, map_add, hPP,
        ContinuousLinearMap.apply_localStableGraphMap hs hu hr.le hN_lip hsmall hP hAP, add_zero]
    have hsol_eq : sol (y₁ 0) = sol (P v) := by
      dsimp only [sol]
      rw [← ContinuousLinearMap.lyapunovPerronSolution_map hs hu hα hNr_lip hsmall hP (y₁ 0), hPy₁]
    have heq0 : y₁ 0 = sol (y₁ 0) 0 := by
      simpa only [sol, Real.toNNReal_zero] using heq
    rw [← hy₁_0, heq0, hsol_eq]
  refine ⟨hρ_pos, hC_LP_ρ, V, isOpen_Iio.preimage hgauge_cont, h0V, hV_lt_r, hV_le_ρ, hΨ_cd, ?_⟩
  rintro x ⟨v, ⟨hvV, ⟨w, rfl⟩⟩, rfl⟩
  have hPw_lt : ‖P w‖ < ρ := by
    have hPPw : P (P w) = P w := by rw [← mul_apply_eq_comp, hP.eq]
    have hg := (hP_le_gauge (P w)).trans_lt hvV
    rwa [hPPw] at hg
  let y : ℝ → E := fun t ↦ sol (P w) t.toNNReal
  have hy_ic_cut : IsIntegralCurveOn y (fun _ z ↦ A z + Nr z) (Ici 0) :=
    ContinuousLinearMap.isIntegralCurveOn_lyapunovPerronSolution hs hu hα hNr_lip hsmall (P w)
  have hy_ball : MapsTo y (Ici 0) (ball 0 r) := fun t _ ↦ by
    rw [mem_ball, dist_zero_right]
    have hb := ContinuousLinearMap.norm_lyapunovPerronSolution_le_mul_norm
      hs hu hα hNr_lip hsmall (by simp [Nr, hN0]) (P w) t.toNNReal
    exact hb.trans_lt ((mul_le_mul_of_nonneg_left hPw_lt.le hC_LP_nn).trans_lt hC_LP_ρ)
  have hy_closed : MapsTo y (Ici 0) (closedBall 0 r) :=
    fun t ht ↦ ball_subset_closedBall (hy_ball ht)
  have hy_ic : IsIntegralCurveOn y (fun _ z ↦ A z + N z) (Ici 0) :=
    (ContinuousLinearMap.isIntegralCurveOn_comp_radialRetraction_iff hy_closed).2 hy_ic_cut
  have hy0 : y 0 = P w + Ψ (P w) := by
    dsimp [y]; rw [Real.toNNReal_zero, hΨ_sol0 w hPw_lt.le]
  refine ⟨y, hy_ic, hy0, hy_ball, fun t ht ↦ ?_,
    ContinuousLinearMap.tendsto_of_isIntegralCurveOn_mapsTo_closedBall
      hs hu hN_lip hsmall hN0 hP hAP hy_ic hy_closed⟩
  let z : ℝ → E := fun s ↦ y (t + s)
  have hz_ic : IsIntegralCurveOn z (fun _ u ↦ A u + Nr u) (Ici 0) := fun s hs' ↦ by
    have hshift : HasDerivWithinAt (fun τ ↦ t + τ) 1 (Ici 0) s := by
      simpa using ((hasDerivAt_const s t).fun_add (hasDerivAt_id' s)).hasDerivWithinAt
    have hd := (hy_ic_cut (t + s) (add_nonneg ht hs')).scomp s hshift
      (fun τ hτ ↦ add_nonneg ht (mem_Ici.mp hτ))
    simpa [z, Function.comp_def] using hd
  have hz0 : z 0 = y t := by simp [z]
  have hz_eq : EqOn z (fun s ↦ sol (y t) s.toNNReal) (Ici 0) := by
    rw [← hz0]
    exact ContinuousLinearMap.eqOn_lyapunovPerronSolution_of_isIntegralCurveOn
      hs hu hα hNr_lip hsmall hP hAP hz_ic (B := r)
      (fun s hs' ↦ mem_closedBall_zero_iff.1 (hy_closed (add_nonneg ht hs')))
  have hsol_yt : sol (P (y t)) = sol (y t) :=
    ContinuousLinearMap.lyapunovPerronSolution_map hs hu hα hNr_lip hsmall hP (y t)
  have hPy_V : P (y t) ∈ V := by
    change lpGauge P sol (P (y t)) < ρ
    refine (csSup_le (Set.range_nonempty _) ?_).trans_lt (show lpGauge P sol (P w) < ρ from hvV)
    rintro _ ⟨s, rfl⟩
    have hzs : z s = sol (y t) s := by
      have h1 : z s = sol (y t) (s : ℝ).toNNReal := hz_eq s.2
      rwa [Real.toNNReal_coe] at h1
    have hyt_eq : z s = sol (P w) (t.toNNReal + s) :=
      congrArg (sol (P w)) (Subtype.ext (by simpa [max_eq_left ht] using add_nonneg ht s.2))
    dsimp only
    rw [hsol_yt, ← hzs, hyt_eq]
    exact le_csSup (lpGauge_bddAbove P sol (P w)) ⟨t.toNNReal + s, rfl⟩
  have hyt_graph : y t = P (y t) + Ψ (P (y t)) := by
    have hPP_yt : P (P (y t)) = P (y t) := by
      rw [← mul_apply_eq_comp, hP.eq]
    have hPyt_le : ‖P (y t)‖ ≤ ρ := by
      have hg := hV_le_ρ (P (y t)) hPy_V
      rwa [hPP_yt] at hg
    have h0 : y t = sol (y t) 0 := by
      simpa only [z, add_zero, Real.toNNReal_zero] using hz_eq (mem_Ici.mpr le_rfl)
    exact h0.trans ((congrArg (fun f : ℝ≥0 →ᵇ E ↦ f 0) hsol_yt.symm).trans
      (hΨ_sol0 (y t) hPyt_le).symm)
  exact ⟨P (y t), ⟨hPy_V, ⟨y t, rfl⟩⟩, hyt_graph.symm⟩

/-- **Hadamard–Perron theorem** (`\label{thm:hadamard-perron}`, L330–348): at a hyperbolic
equilibrium `f 0 = 0` of a `C^k` (`3 ≤ k`) vector field on a finite-dimensional real normed space
`E`, `fderiv ℝ f 0` has an exponential dichotomy with commuting stable projection `P`, and there
exist open neighborhoods `V, U` of `0`, a confinement radius `r > 0`, and `C^k` graph maps
`Ψ : V → ker P` (local stable manifold `graph(Ψ)` over `V ∩ range P`, positively invariant,
converging to `0` as `t → ∞`) and `Φ : U → range P` (local unstable manifold `graph(Φ)` over
`U ∩ range (1 - P)`, negatively invariant, converging to `0` as `t → -∞`) tangent to the
invariant subspaces at `0`, together with the local confinement characterizations on
`closedBall 0 r`. -/
theorem hadamard_perron_thm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {k : ℕ} (hk : 3 ≤ k) (hf : ContDiffAt ℝ k f 0) (hf0 : f 0 = 0)
    (hM_hyp : (fderiv ℝ f 0).IsSpectrallyHyperbolic) :
    let M : E →L[ℝ] E := fderiv ℝ f 0
    ∃ (P : E →L[ℝ] E) (K α : ℝ≥0), IsIdempotentElem P ∧ Commute M P ∧ 0 < K ∧ 0 < α ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • M) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • M) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) ∧
      ∃ (r ρ : ℝ) (V U : Set E) (Ψ Φ : E → E),
        0 < r ∧ 0 < ρ ∧ IsOpen V ∧ (0 : E) ∈ V ∧ IsOpen U ∧ (0 : E) ∈ U ∧
        ContDiffOn ℝ k Ψ V ∧ ContDiffOn ℝ k Φ U ∧
        Ψ 0 = 0 ∧ HasFDerivAt Ψ (0 : E →L[ℝ] E) 0 ∧
        Φ 0 = 0 ∧ HasFDerivAt Φ (0 : E →L[ℝ] E) 0 ∧
        (∀ ξ : E, P (Ψ ξ) = 0) ∧ (∀ ξ : E, Ψ (P ξ) = Ψ ξ) ∧
        (∀ ξ : E, P (Φ ξ) = Φ ξ) ∧ (∀ ξ : E, Φ (ξ - P ξ) = Φ ξ) ∧
        (∀ x ∈ (fun v ↦ v + Ψ v) '' (V ∩ Set.range P),
          ∃ y : ℝ → E, IsIntegralCurveOn y (fun _ z ↦ f z) (Ici 0) ∧ y 0 = x ∧
            MapsTo y (Ici 0) (ball 0 r) ∧
            (∀ t ≥ (0 : ℝ), y t ∈ (fun v ↦ v + Ψ v) '' (V ∩ Set.range P)) ∧
            Tendsto y atTop (𝓝 0)) ∧
        (∀ x ∈ (fun v ↦ v + Φ v) '' (U ∩ Set.range (ContinuousLinearMap.id ℝ E - P)),
          ∃ y : ℝ → E, IsIntegralCurveOn y (fun _ z ↦ f z) (Iic 0) ∧ y 0 = x ∧
            MapsTo y (Iic 0) (ball 0 r) ∧
            (∀ t ≤ (0 : ℝ),
              y t ∈ (fun v ↦ v + Φ v) '' (U ∩ Set.range (ContinuousLinearMap.id ℝ E - P))) ∧
            Tendsto y atBot (𝓝 0)) ∧
        ({x : E | (∃ y : ℝ → E, IsIntegralCurveOn y (fun _ z ↦ f z) (Ici 0) ∧ y 0 = x ∧
            MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P x‖ ≤ ρ} =
          (fun v ↦ v + Ψ v) '' (Set.range P ∩ closedBall 0 ρ)) ∧
        ({x : E | (∃ y : ℝ → E, IsIntegralCurveOn y (fun _ z ↦ f z) (Iic 0) ∧ y 0 = x ∧
            MapsTo y (Iic 0) (closedBall 0 r)) ∧
            ‖(ContinuousLinearMap.id ℝ E - P) x‖ ≤ ρ} =
          (fun v ↦ v + Φ v) '' (Set.range (ContinuousLinearMap.id ℝ E - P) ∩ closedBall 0 ρ)) ∧
        (∀ y : ℝ → E, IsIntegralCurveOn y (fun _ z ↦ f z) (Ici 0) →
          MapsTo y (Ici 0) (closedBall 0 r) → Tendsto y atTop (𝓝 0)) ∧
        (∀ y : ℝ → E, IsIntegralCurveOn y (fun _ z ↦ f z) (Iic 0) →
          MapsTo y (Iic 0) (closedBall 0 r) → Tendsto y atBot (𝓝 0)) := by
  have := FiniteDimensional.completeSpace ℝ E
  let M : E →L[ℝ] E := fderiv ℝ f 0
  obtain ⟨P, hP, hMP, K, α, hK, hα, hs, hu⟩ := hM_hyp.exists_dichotomy
  let N : E → E := fun x ↦ f x - M x
  have hN_cd : ContDiffAt ℝ k N 0 := hf.sub M.contDiff.contDiffAt
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 3) hk
  have hk_ne : ((k : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hk1
  have hN0 : N 0 = 0 := by simp [N, hf0]
  have hN_der0 : HasFDerivAt N (0 : E →L[ℝ] E) 0 := by
    simpa only [N, M, Pi.sub_def, sub_self] using
      (hf.differentiableAt hk_ne).hasFDerivAt.fun_sub M.hasFDerivAt
  let ε : ℝ≥0 := α / (8 * (K + 1))
  have hε_pos : 0 < ε := by
    have hαR : (0 : ℝ) < α := hα
    exact show (0 : ℝ) < α / (8 * ((K : ℝ) + 1)) by positivity
  have hsmall : 2 * K * (ε * 2) < α := by
    have hαR : (0 : ℝ) < α := hα
    rw [← NNReal.coe_lt_coe]; push_cast [ε]
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [α.coe_nonneg, K.coe_nonneg]
  obtain ⟨r₂, hr₂, hN_ucd₂⟩ := hN_cd.exists_uniformContDiffOn_closedBall
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk1
  have hN_ucd_ball : TauCeti.UniformContDiffOn ℝ (m + 1) N (ball (0 : E) r₂) :=
    (hm ▸ hN_ucd₂).mono ball_subset_closedBall
  obtain ⟨hNd, _, _, hN'⟩ :=
    (TauCeti.uniformContDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).1 hN_ucd_ball
  have hN'_cont : ContinuousAt (fderiv ℝ N) 0 :=
    hN'.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr₂))
  have hN'_0 : fderiv ℝ N 0 = 0 := hN_der0.fderiv
  have hnhds : ∀ᶠ x in 𝓝 (0 : E), ‖fderiv ℝ N x‖ < (ε : ℝ) := by
    have hcont_norm : ContinuousAt (fun x ↦ ‖fderiv ℝ N x‖) 0 := hN'_cont.norm
    have h0lt : ‖fderiv ℝ N 0‖ < (ε : ℝ) := by simpa [hN'_0] using hε_pos
    exact hcont_norm.eventually (gt_mem_nhds h0lt)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.1 hnhds
  let r : ℝ := min (r₁ / 2) (r₂ / 2)
  have hr : 0 < r := lt_min (half_pos hr₁) (half_pos hr₂)
  have hr_lt₁ : r < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
  have hr_lt₂ : r < r₂ := (min_le_right _ _).trans_lt (half_lt_self hr₂)
  have hN_lip : LipschitzOnWith ε N (closedBall (0 : E) r) := by
    refine (convex_closedBall (0 : E) r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x hx ↦ ((hNd x (closedBall_subset_ball hr_lt₂ hx)).differentiableAt
        (isOpen_ball.mem_nhds (closedBall_subset_ball hr_lt₂ hx))).hasFDerivAt.hasFDerivWithinAt)
      fun x hx ↦ ?_
    exact (hr₁_sub (closedBall_subset_ball hr_lt₁ hx)).le
  have hN_ucd : TauCeti.UniformContDiffOn ℝ k N (ball (0 : E) r) :=
    hN_ucd₂.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hr_lt₂.le))
  have hf_eq : (fun z ↦ M z + N z) = f := funext fun z ↦ by dsimp [N]; abel
  let Ψ := ContinuousLinearMap.localStableGraphMap M P N r hs hu hr.le hN_lip hsmall
  let Φ := ContinuousLinearMap.localUnstableGraphMap M P N r hs hu hr.le hN_lip hsmall
  obtain ⟨hρ_pos, _, V, hV_open, h0V, _, _, hΨ_cd, hV_inv⟩ :=
    localStable_invariance_and_smooth hs hu hr hN_lip hsmall hN0 hP hMP hN_ucd
  let Q := ContinuousLinearMap.id ℝ E - P
  have hQ : IsIdempotentElem Q := hP.one_sub
  have hMQ : Commute (-M) Q := (Commute.one_right (-M)).sub_right hMP.neg_left
  have hs_rev : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖exp (t • (-M)) (Q v)‖ ≤ K * Real.exp (-α * t) * ‖v‖ := fun t ht v ↦ by
    simpa only [Q, sub_apply, ContinuousLinearMap.id_apply, smul_neg,
      neg_smul, neg_neg, mul_neg, neg_mul] using hu (-t) (neg_nonpos.mpr ht) v
  have hu_rev : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖exp (t • (-M)) (v - Q v)‖ ≤ K * Real.exp (α * t) * ‖v‖ := fun t ht v ↦ by
    simpa only [Q, sub_apply, ContinuousLinearMap.id_apply, sub_sub_cancel,
      smul_neg, neg_smul, neg_neg, mul_neg, neg_mul] using hs (-t) (neg_nonneg.mpr ht) v
  have hN_neg_lip : LipschitzOnWith ε (-N) (closedBall (0 : E) r) := hN_lip.neg
  have hN_neg_ucd : TauCeti.UniformContDiffOn ℝ k (-N) (ball (0 : E) r) := hN_ucd.neg
  obtain ⟨_, hC_LP_ρ, U, hU_open, h0U, hU_lt_r, hU_le_ρ, _, hU_inv⟩ :=
    localStable_invariance_and_smooth hs_rev hu_rev hr hN_neg_lip hsmall
      (by simp [hN0]) hQ hMQ hN_neg_ucd
  let Ψ_rev := ContinuousLinearMap.localStableGraphMap (-M) Q (-N) r
    hs_rev hu_rev hr.le hN_neg_lip hsmall
  have hΨ_char := ContinuousLinearMap.setOf_exists_isIntegralCurveOn_mapsTo_closedBall_eq_image
    hs hu hr.le hN_lip hsmall hN0 hP hMP hC_LP_ρ.le
  have hΦ_char := ContinuousLinearMap.setOf_exists_isIntegralCurveOn_Iic_mapsTo_closedBall_eq_image
    hs hu hr.le hN_lip hsmall hN0 hP hMP hC_LP_ρ.le
  have hΨ_rev_char := ContinuousLinearMap.setOf_exists_isIntegralCurveOn_mapsTo_closedBall_eq_image
    hs_rev hu_rev hr.le hN_neg_lip hsmall (by simp [hN0]) hQ hMQ hC_LP_ρ.le
  have hΦ_eq_Ψ_rev_on : ∀ v : E, ‖Q v‖ ≤
      r / (2 * ((K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) + 1)) →
      Φ (Q v) = Ψ_rev (Q v) := fun v hv ↦ by
    have hQQ : Q (Q v) = Q v := by rw [← mul_apply_eq_comp, hQ.eq]
    have hmem : Q v + Φ (Q v) ∈
        (fun w ↦ w + Φ w) '' (Set.range Q ∩ closedBall 0
          (r / (2 * ((K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) + 1)))) :=
      ⟨Q v, ⟨⟨v, rfl⟩, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
    rw [← hΦ_char] at hmem
    obtain ⟨⟨y₁, hy₁_ic, hy₁_0, hy₁_maps⟩, hQ_le⟩ := hmem
    have hy₁_rev : IsIntegralCurveOn (fun t ↦ y₁ (-t)) (fun _ z ↦ (-M) z + (-N) z) (Ici 0) :=
      fun t ht ↦ by
        have hd := (hy₁_ic (-t) (neg_nonpos.mpr ht)).scomp t
          ((hasDerivAt_id' t).neg.hasDerivWithinAt) (fun s hs ↦ neg_nonpos.mpr (mem_Ici.mp hs))
        simpa [Function.comp_def, neg_add] using hd
    have hmem_rev : Q v + Φ (Q v) ∈
        {x : E | (∃ y : ℝ → E, IsIntegralCurveOn y (fun _ z ↦ (-M) z + (-N) z) (Ici 0) ∧
          y 0 = x ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧
          ‖Q x‖ ≤ r / (2 * ((K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) + 1))} :=
      ⟨⟨fun t ↦ y₁ (-t), hy₁_rev, by simpa using hy₁_0,
        fun t ht ↦ hy₁_maps (neg_nonpos.mpr ht)⟩, hQ_le⟩
    rw [hΨ_rev_char] at hmem_rev
    obtain ⟨w, ⟨⟨u_w, hw_eq⟩, _⟩, heq⟩ := hmem_rev
    have hQw : Q w = Q v := by
      have h1 := congrArg Q heq
      rw [map_add, ContinuousLinearMap.apply_localStableGraphMap
        hs_rev hu_rev hr.le hN_neg_lip hsmall hQ hMQ, add_zero, map_add, hQQ] at h1
      have hQΦ : Q (Φ (Q v)) = 0 := by
        dsimp [Q]
        rw [sub_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.apply_localUnstableGraphMap hs hu hr.le hN_lip hsmall hP hMP,
          sub_self]
      rw [hQΦ, add_zero] at h1
      exact h1
    have hw_eq' : w = Q v := by
      have hQu : Q (Q u_w) = Q u_w := by rw [← mul_apply_eq_comp, hQ.eq]
      rw [hw_eq] at hQu
      exact hQu.symm.trans hQw
    rw [hw_eq'] at heq
    exact add_left_cancel heq.symm
  have hΦ_cd : ContDiffOn ℝ k Φ U := by
    intro ξ hξ
    have hcd_Q : ContDiffAt ℝ k Φ (Q ξ) :=
      ContinuousLinearMap.contDiffAt_localUnstableGraphMap_of_uniformContDiffOn
        hs hu hr.le hN_lip hsmall hN0 hN_ucd (hU_lt_r ξ hξ)
    have hΦ_comp : Φ = fun x ↦ Φ (Q x) :=
      funext fun x ↦
        (ContinuousLinearMap.localUnstableGraphMap_sub_map hs hu hr.le hN_lip hsmall hP x).symm
    rw [hΦ_comp]
    exact (hcd_Q.comp ξ Q.contDiff.contDiffAt).contDiffWithinAt
  have hgraph_eq : (fun v ↦ v + Φ v) '' (U ∩ Set.range Q) =
      (fun v ↦ v + Ψ_rev v) '' (U ∩ Set.range Q) := by
    ext x
    constructor <;> rintro ⟨v, ⟨hvU, ⟨w, rfl⟩⟩, rfl⟩ <;> refine ⟨Q w, ⟨hvU, ⟨w, rfl⟩⟩, ?_⟩
    · have hQQ : Q (Q w) = Q w := by rw [← mul_apply_eq_comp, hQ.eq]
      have hle := hU_le_ρ (Q w) hvU
      rw [hQQ] at hle
      have heq := hΦ_eq_Ψ_rev_on w hle
      dsimp only
      rw [heq]
    · have hQQ : Q (Q w) = Q w := by rw [← mul_apply_eq_comp, hQ.eq]
      have hle := hU_le_ρ (Q w) hvU
      rw [hQQ] at hle
      have heq := hΦ_eq_Ψ_rev_on w hle
      dsimp only
      rw [← heq]
  have hf_eq2 : (fun (_ : ℝ) z ↦ (fderiv ℝ f 0) z + N z) = fun _ z ↦ f z :=
    funext fun _ ↦ hf_eq
  rw [hf_eq2] at hΨ_char hΦ_char
  refine ⟨P, K, α, hP, hMP, hK, hα, hs, hu,
    r, r / (2 * ((K : ℝ) / (1 - 2 * K * ((ε : ℝ) * 2) / α) + 1)),
    V, U, Ψ, Φ, hr, hρ_pos, hV_open, h0V, hU_open, h0U, hΨ_cd, hΦ_cd,
    ContinuousLinearMap.localStableGraphMap_zero hs hu hr.le hN_lip hsmall hN0,
    ContinuousLinearMap.hasFDerivAt_localStableGraphMap_zero hs hu hr.le hN_lip hsmall hN0 hN_der0,
    ContinuousLinearMap.localUnstableGraphMap_zero hs hu hr.le hN_lip hsmall hN0,
    ContinuousLinearMap.hasFDerivAt_localUnstableGraphMap_zero
      hs hu hr.le hN_lip hsmall hN0 hN_der0,
    ContinuousLinearMap.apply_localStableGraphMap hs hu hr.le hN_lip hsmall hP hMP,
    ContinuousLinearMap.localStableGraphMap_map hs hu hr.le hN_lip hsmall hP,
    ContinuousLinearMap.apply_localUnstableGraphMap hs hu hr.le hN_lip hsmall hP hMP,
    ContinuousLinearMap.localUnstableGraphMap_sub_map hs hu hr.le hN_lip hsmall hP,
    ?_, ?_, hΨ_char, hΦ_char, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy_ic, hy0, hy_ball, hy_inv, hy_lim⟩ := hV_inv x hx
    rw [hf_eq2] at hy_ic
    exact ⟨y, hy_ic, hy0, hy_ball, hy_inv, hy_lim⟩
  · intro x hx
    rw [hgraph_eq] at hx
    obtain ⟨z, hz_ic, hz0, hz_ball, hz_inv, hz_lim⟩ := hU_inv x hx
    let y : ℝ → E := fun t ↦ z (-t)
    have hy_ic : IsIntegralCurveOn y (fun _ z ↦ f z) (Iic 0) := fun t ht ↦ by
      have hd := (hz_ic (-t) (neg_nonneg.mpr ht)).scomp t
        ((hasDerivAt_id' t).neg.hasDerivWithinAt) (fun s hs ↦ neg_nonneg.mpr (mem_Iic.mp hs))
      exact hd.congr_deriv (by simp [y, M, N])
    refine ⟨y, hy_ic, by simpa [y] using hz0, fun t ht ↦ hz_ball (neg_nonneg.mpr ht),
      fun t ht ↦ ?_, by simpa [y, Function.comp_def] using hz_lim.comp tendsto_neg_atBot_atTop⟩
    rw [hgraph_eq]
    exact hz_inv (-t) (neg_nonneg.mpr ht)
  · intro y hy hmaps
    have hy' : IsIntegralCurveOn y (fun _ z ↦ M z + N z) (Ici 0) := by rwa [hf_eq2]
    exact ContinuousLinearMap.tendsto_of_isIntegralCurveOn_mapsTo_closedBall
      hs hu hN_lip hsmall hN0 hP hMP hy' hmaps
  · intro y hy hmaps
    have hy' : IsIntegralCurveOn y (fun _ z ↦ M z + N z) (Iic 0) := by rwa [hf_eq2]
    exact ContinuousLinearMap.tendsto_atBot_of_isIntegralCurveOn_mapsTo_closedBall
      hs hu hN_lip hsmall hN0 hP hMP hy' hmaps

end InvariantManifolds

end Papers.arxiv_2209_09802

end
