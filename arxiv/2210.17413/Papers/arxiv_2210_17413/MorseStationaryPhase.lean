module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Papers.arxiv_2210_17413.MultidimStationaryPhase
public import Papers.arxiv_2210_17413.PrincipalValueChangeVar
public import Papers.arxiv_2210_17413.StationaryPhase

import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Morse.LocalNormalForm

/-!
# Multidimensional Regular Stationary Phase Expansion

Formalizes the general multidimensional stationary phase asymptotic expansion around an isolated
nondegenerate critical point on a finite-dimensional real inner product space
(`regularStationaryPhase_asymp`):
$$
\int_E \varphi(x) e^{i s g(x)}\,dx =
  \left(\frac{2\pi}{s}\right)^{\dim E / 2} |\det \partial^2 g(a)|^{-1/2}
    e^{i\left(s g(a) + \frac{\pi}{4}\mathrm{sgn} \partial^2 g(a)\right)} \varphi(a)
  + O\left(s^{-\dim E / 2 - 1}\right)
  \quad (s \to +\infty).
$$

The proof combines:
1. Smooth cutoff localization (`IsCompact.exists_contDiff_cutoff`),
2. Rapid non-stationary phase decay away from the critical point
   (`nonstationaryPhase_schwartz_decay`),
3. The local Morse lemma (`TauCeti.IsNondegenerateCriticalPoint.exists_morse_chart_of_contDiffOn`),
4. Jacobian change of variables (`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`),
   showing $|\det D\psi^{-1}(0)| = 1$ from the Morse normal-form Hessian identity, and
5. Quadratic form stationary phase (`quadraticFormStationaryPhase_asymp`).

Used in Section 4 (`Lemma 4`) and Section 6 of M. N. Demchenko,
*Asymptotic properties of solutions to a certain ultrahyperbolic equation* (`arXiv:2210.17413`).

## Main declarations

- `regularStationaryPhase_asymp`: multidimensional stationary phase expansion around an isolated
  nondegenerate critical point.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 589–595, 647–653, and
  951–981.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Asymptotics Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace SchwartzMap

section MorseStationaryPhase

/-- Any smooth compactly supported real function satisfies `HasPolyDerivativeBound`. -/
private lemma hasPolyDerivativeBound_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    HasPolyDerivativeBound g := by
  refine ⟨hg_cd, fun k ↦ ?_⟩
  have hcont : Continuous (fun x : E ↦ ‖iteratedFDeriv ℝ k g x‖) :=
    ((hg_cd.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)).continuous_iteratedFDeriv
      (le_refl (k : WithTop ℕ∞))).norm
  have hsupp : HasCompactSupport (fun x : E ↦ ‖iteratedFDeriv ℝ k g x‖) :=
    (hg_supp.iteratedFDeriv (𝕜 := ℝ) (n := k)).norm
  obtain ⟨C, hC⟩ := hcont.bddAbove_range_of_hasCompactSupport hsupp
  refine ⟨max C 1, 0, zero_lt_one.trans_le (le_max_right C 1), fun x ↦ ?_⟩
  simpa using (hC ⟨x, rfl⟩).trans (le_max_left C 1)

/-- Multiply a Schwartz function by a smooth compactly supported real cutoff. -/
private noncomputable def cutoffMulSchwartz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {χ : E → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ)
    (φ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  let g_poly : HasPolyDerivativeBound χ :=
    hasPolyDerivativeBound_of_hasCompactSupport hχ_cd hχ_supp
  have h_cexp : HasPolyComplexDerivBound (⇑Complex.ofRealCLM ∘ χ) := by
    obtain ⟨_, hb⟩ := g_poly
    refine ⟨Complex.ofRealCLM.contDiff.comp hχ_cd, fun k ↦ ?_⟩
    obtain ⟨C, M, hC, hbk⟩ := hb k
    refine ⟨C, M, hC, fun x ↦ ?_⟩
    have heq : (⇑Complex.ofRealCLM ∘ χ) = (⇑Complex.ofRealLI ∘ χ) := rfl
    rw [heq, Complex.ofRealLI.norm_iteratedFDeriv_comp_left (n := ∞) hχ_cd.contDiffAt (by simp)]
    exact hbk x
  mulPolyComplexSchwartz h_cexp φ

private lemma cutoffMulSchwartz_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : E → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ)
    (φ : 𝓢(E, ℂ)) (x : E) :
    cutoffMulSchwartz hχ_cd hχ_supp φ x = (χ x : ℂ) * φ x := by
  dsimp only [cutoffMulSchwartz]
  rw [mulPolyComplexSchwartz_apply]
  rfl

/-- Extend a smooth function on an open set `S` to a globally smooth compactly supported function
on `E` equal to `g` on a neighborhood of a compact subset `L ⊆ S`. -/
private lemma exists_smooth_compact_extension {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S L : Set E} (hS : IsOpen S) (hL : IsCompact L) (hLS : L ⊆ S)
    {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g S) :
    ∃ G : E → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ ∀ᶠ x in 𝓝ˢ L, G x = g x := by
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_supp, hχ_tsupp⟩ := hL.exists_contDiff_cutoff hS hLS
  refine ⟨fun x ↦ χ x * g x, ?_, ?_, ?_⟩
  · have hmul : ContDiff ℝ ∞ (fun x ↦ g x * χ x) :=
      (ContinuousLinearMap.mul ℝ ℝ).contDiff_of_tsupport_subset_right
        hg hχ_cd.contDiffOn hS hχ_tsupp
    have heq : (fun x ↦ χ x * g x) = fun x ↦ g x * χ x := funext fun x ↦ mul_comm _ _
    rw [heq]
    exact hmul
  · exact hχ_supp.mul_right
  · rw [eventually_nhdsSet_iff_forall]
    intro x hx
    filter_upwards [isOpen_interior.mem_nhds (hχ_one hx)] with y hy
    have hxy : χ y = 1 := interior_subset hy
    simp [hxy]

/-- At a critical point `a` where `g ∘ ψ.symm` equals `g a + (1/2) D²g(a)(y, y)` near `0`,
the Jacobian determinant `|(fderiv ℝ ψ.symm 0).det|` equals `1`. -/
private lemma abs_det_fderiv_morse_symm_zero_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {a : E}
    {g : E → ℝ} (hg : ContDiffAt ℝ 2 g a) (hcrit : fderiv ℝ g a = 0)
    (hnondeg : (fderiv ℝ (fderiv ℝ g) a).IsInvertible)
    {ψ : OpenPartialHomeomorph E E} (ha : a ∈ ψ.source) (hψa : ψ a = 0)
    (hψ_cd : ContDiffOn ℝ ∞ ψ ψ.source) (hψsymm_cd : ContDiffOn ℝ ∞ ψ.symm ψ.target)
    (hmorse : ∀ y ∈ ψ.source, g y = g a + (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ g) a (ψ y) (ψ y)) :
    |LinearMap.det ((fderiv ℝ ψ.symm 0).toLinearMap)| = 1 := by
  have h0_tgt : (0 : E) ∈ ψ.target := hψa ▸ ψ.map_source ha
  have hsymm0 : ψ.symm 0 = a := by rw [← hψa]; exact ψ.left_inv ha
  have hψ_diff : DifferentiableAt ℝ ψ a :=
    (hψ_cd.differentiableOn (by simp) a ha).differentiableAt (ψ.open_source.mem_nhds ha)
  have hψsymm_diff : DifferentiableAt ℝ ψ.symm 0 :=
    (hψsymm_cd.differentiableOn (by simp) 0 h0_tgt).differentiableAt (ψ.open_target.mem_nhds h0_tgt)
  let L : E →L[ℝ] E := fderiv ℝ ψ.symm 0
  have hL_inv : (fderiv ℝ ψ a).comp L = ContinuousLinearMap.id ℝ E := by
    have hev : (ψ ∘ ψ.symm) =ᶠ[𝓝 (0 : E)] id := by
      filter_upwards [ψ.open_target.mem_nhds h0_tgt] with y hy
      exact ψ.right_inv hy
    have hcomp := HasFDerivAt.comp (0 : E) (hsymm0 ▸ hψ_diff.hasFDerivAt) hψsymm_diff.hasFDerivAt
    rw [hsymm0] at hcomp
    have h1 := hcomp.fderiv
    rw [hev.fderiv_eq, fderiv_id] at h1
    exact h1.symm
  let H : E →L[ℝ] E := hessianOp g a
  have hH_symm : H.toLinearMap.IsSymmetric := hessianOp_isSymmetric hg
  let q : E → ℝ := fun y ↦ g a + (2 : ℝ)⁻¹ * ⟪H y, y⟫_ℝ
  have hq_eq : ∀ y : E, q y = g a + (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ g) a y y := fun y ↦ by
    dsimp only [q, H]
    rw [hessianOp_def, TauCeti.inner_hessianOperator_left]
  have hev_gq : (g ∘ ψ.symm) =ᶠ[𝓝 (0 : E)] q := by
    filter_upwards [ψ.open_target.mem_nhds h0_tgt] with y hy
    dsimp only [Function.comp_apply]
    rw [hmorse (ψ.symm y) (ψ.map_target hy), ψ.right_inv hy, hq_eq y]
  have hfd_q : fderiv ℝ q = fun y : E ↦ (innerSL ℝ (H y)) := by
    ext y u
    have h1 := HasFDerivAt.inner ℝ H.hasFDerivAt (hasFDerivAt_id y)
    have h2 := (h1.const_mul (2 : ℝ)⁻¹).const_add (g a)
    change (fderiv ℝ (fun x ↦ g a + 2⁻¹ * ⟪H x, id x⟫_ℝ) y) u = _
    rw [h2.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply, id_eq, smul_eq_mul]
    have hsym : ⟪H u, y⟫_ℝ = ⟪y, H u⟫_ℝ := real_inner_comm _ _
    have hadj : ⟪H y, u⟫_ℝ = ⟪y, H u⟫_ℝ := hH_symm y u
    linarith
  have hfd2_q : fderiv ℝ (fderiv ℝ q) 0 = fderiv ℝ (fderiv ℝ g) a := by
    ext v u
    rw [hfd_q]
    have hlin : (fun y : E ↦ innerSL ℝ (H y)) =
        ⇑((innerSL ℝ (E := E)).comp H) := by
      ext y w; simp
    rw [hlin, ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    exact TauCeti.inner_hessianOperator_left g a v u
  have hg_cd_comp : ContDiffAt ℝ 2 (g ∘ ψ.symm) 0 :=
    (hsymm0 ▸ hg).comp 0 ((hψsymm_cd.contDiffAt (ψ.open_target.mem_nhds h0_tgt)).of_le (by simp))
  have hfd_comp_ev : fderiv ℝ (g ∘ ψ.symm) =ᶠ[𝓝 (0 : E)]
      fun y ↦ (fderiv ℝ g (ψ.symm y)).comp (fderiv ℝ ψ.symm y) := by
    filter_upwards [ψ.open_target.mem_nhds h0_tgt,
      hψsymm_diff.continuousAt.tendsto.eventually
        (hsymm0 ▸ hg.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞))] with y hy hgy
    have hd_g : DifferentiableAt ℝ g (ψ.symm y) := hgy.differentiableAt (by simp)
    have hd_s : DifferentiableAt ℝ ψ.symm y :=
      (hψsymm_cd.differentiableOn (by simp) y hy).differentiableAt (ψ.open_target.mem_nhds hy)
    exact (HasFDerivAt.comp y hd_g.hasFDerivAt hd_s.hasFDerivAt).fderiv
  have hfd2_comp : ∀ u v : E,
      fderiv ℝ (fderiv ℝ (g ∘ ψ.symm)) 0 u v = fderiv ℝ (fderiv ℝ g) a (L u) (L v) := by
    intro u v
    rw [hfd_comp_ev.fderiv_eq]
    have h1 : HasFDerivAt (fun y : E ↦ fderiv ℝ g (ψ.symm y))
        ((fderiv ℝ (fderiv ℝ g) a).comp L) 0 := by
      have hg_fderiv : DifferentiableAt ℝ (fderiv ℝ g) a :=
        (hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
      have hcomp1 : HasFDerivAt (fderiv ℝ g ∘ ψ.symm)
          ((fderiv ℝ (fderiv ℝ g) (ψ.symm 0)).comp (fderiv ℝ ψ.symm 0)) 0 :=
        HasFDerivAt.comp (0 : E) (hsymm0 ▸ hg_fderiv.hasFDerivAt) hψsymm_diff.hasFDerivAt
      convert hcomp1 using 2 <;> simp [hsymm0]
    have h2 : HasFDerivAt (fun y : E ↦ fderiv ℝ ψ.symm y)
        (fderiv ℝ (fderiv ℝ ψ.symm) 0) 0 :=
      (((hψsymm_cd.contDiffAt (ψ.open_target.mem_nhds h0_tgt)).fderiv_right
        (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have hprod := (ContinuousLinearMap.compL ℝ E E ℝ).isBoundedBilinearMap.hasFDerivAt
      (fderiv ℝ g (ψ.symm 0), fderiv ℝ ψ.symm 0) |>.comp (0 : E) (h1.prodMk h2)
    have hval := ContinuousLinearMap.ext_iff.mp (ContinuousLinearMap.ext_iff.mp hprod.fderiv u) v
    exact hval.trans (by simp [IsBoundedBilinearMap.deriv, hsymm0, hcrit, L])
  have h_adj_eq : L.toLinearMap.adjoint ∘ₗ H.toLinearMap ∘ₗ L.toLinearMap = H.toLinearMap := by
    apply LinearMap.ext_iff.mpr fun u ↦ ext_inner_right ℝ fun v ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    dsimp only [H]
    simp only [ContinuousLinearMap.coe_coe]
    rw [hessianOp_def, TauCeti.inner_hessianOperator_left, TauCeti.inner_hessianOperator_left,
      ← hfd2_comp u v, hev_gq.fderiv.fderiv_eq, hfd2_q]
  have hdet_adj : LinearMap.det L.toLinearMap.adjoint = LinearMap.det L.toLinearMap := by
    let b := stdOrthonormalBasis ℝ E
    rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis,
      LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose]
    simp
  have hdet_sq : (LinearMap.det L.toLinearMap) ^ 2 * hessianDet g a = hessianDet g a := by
    have hdet := congrArg LinearMap.det h_adj_eq
    simp only [LinearMap.det_comp, hdet_adj] at hdet
    rw [hessianDet_def]
    linarith [show LinearMap.det L.toLinearMap * (LinearMap.det H.toLinearMap *
      LinearMap.det L.toLinearMap) = (LinearMap.det L.toLinearMap) ^ 2 *
        LinearMap.det H.toLinearMap by ring]
  have hdet_H : hessianDet g a ≠ 0 := hessianDet_ne_zero_of_isInvertible hg hnondeg
  have hsq1 : (LinearMap.det L.toLinearMap) ^ 2 = 1 :=
    mul_right_cancel₀ hdet_H (hdet_sq.trans (one_mul _).symm)
  rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
  · rw [h1, abs_one]
  · rw [hm1, abs_neg, abs_one]

/-- General multidimensional stationary phase expansion around an isolated nondegenerate critical
point $a \in K \subseteq S$ on a finite-dimensional real inner product space $E$:
$$
\int_E \varphi(x) e^{i s g(x)}\,dx =
  \left(\frac{2\pi}{s}\right)^{\dim E / 2} |\det \partial^2 g(a)|^{-1/2}
    e^{i\left(s g(a) + \frac{\pi}{4}\mathrm{sgn} \partial^2 g(a)\right)} \varphi(a)
  + O\left(s^{-\dim E / 2 - 1}\right)
  \quad (s \to +\infty).
$$ -/
theorem regularStationaryPhase_asymp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S K : Set E} (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g S)
    {a : E} (ha : a ∈ S) (hcrit : fderiv ℝ g a = 0)
    (hnondeg : (fderiv ℝ (fderiv ℝ g) a).IsInvertible)
    (huniq : ∀ x ∈ K, x ≠ a → fderiv ℝ g x ≠ 0)
    (φ : 𝓢(E, ℂ)) (hφK : tsupport (φ : E → ℂ) ⊆ K) :
    (fun s : ℝ ↦
      (∫ x : E, φ x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))) -
        ((2 * Real.pi / s : ℝ) : ℂ) ^ ((Module.finrank ℝ E : ℂ) / 2) *
          ((|hessianDet g a| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            ((s * g a + Real.pi * (hessianSignature g a : ℝ) / 4 : ℝ) : ℂ)) *
          φ a) =O[atTop]
      (fun s : ℝ ↦ s ^ (-(Module.finrank ℝ E : ℝ) / 2 - 1)) := by
  classical
  set d' := Module.finrank ℝ E
  by_cases haK : a ∉ K
  · have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ haK (hφK h))
    obtain ⟨G, hG_cd, hG_supp, hG_eq⟩ := exists_smooth_compact_extension hS hK hKS hg
    have hG_poly : HasPolyDerivativeBound G :=
      hasPolyDerivativeBound_of_hasCompactSupport hG_cd hG_supp
    have hG_grad_eq : ∀ x ∈ K, ∇ G x = ∇ g x := by
      intro x hx
      have hev : G =ᶠ[𝓝 x] g := eventually_nhdsSet_iff_forall.mp hG_eq x hx
      simp [gradient, hev.fderiv_eq]
    by_cases htsupp_empty : (tsupport (φ : E → ℂ)).Nonempty
    · have hcont_grad : ContinuousOn (fun x : E ↦ ‖∇ G x‖) (tsupport (φ : E → ℂ)) :=
        ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
          ((hG_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).continuous)).norm.continuousOn
      obtain ⟨x₀, hx₀, hx₀_min⟩ :=
        (hK.of_isClosed_subset isClosed_closure hφK).exists_isMinOn htsupp_empty hcont_grad
      have hx₀_ne : x₀ ≠ a := fun h ↦ haK (hφK (h ▸ hx₀))
      have hc_pos : 0 < ‖∇ G x₀‖ := by
        rw [hG_grad_eq x₀ (hφK hx₀), norm_pos_iff]
        simp only [gradient, ne_eq, EmbeddingLike.map_eq_zero_iff]
        exact huniq x₀ (hφK hx₀) hx₀_ne
      have hdecay := nonstationaryPhase_schwartz_decay φ hG_poly hc_pos (M := 0)
        (fun x hx ↦ by simpa using hx₀_min hx) (d' + 2)
      refine (hdecay.trans ?_).congr' (Eventually.of_forall fun s ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      · refine IsBigO.of_bound 1 ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
        have hs_pos : 0 < s := by linarith
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
          abs_of_pos hs_pos, one_mul]
        refine Real.rpow_le_rpow_of_exponent_le hs ?_
        push_cast
        have : (0 : ℝ) ≤ (d' : ℝ) := Nat.cast_nonneg d'
        linarith
      · dsimp only
        rw [hφa, mul_zero, sub_zero]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        by_cases hx : x ∈ tsupport (φ : E → ℂ)
        · have hGx : G x = g x := (eventually_nhdsSet_iff_forall.mp hG_eq x (hφK hx)).self_of_nhds
          change φ x * Complex.exp (Complex.I * ((s * G x : ℝ) : ℂ)) =
            φ x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))
          rw [hGx]
        · have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
          simp [hφx]
    · rw [not_nonempty_iff_eq_empty] at htsupp_empty
      refine (isBigO_zero _ atTop).congr' (Eventually.of_forall fun s ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      dsimp only
      rw [hφa, mul_zero, sub_zero]
      have h0 : (fun x : E ↦ φ x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))) = 0 := by
        ext x
        have hx : x ∉ tsupport (φ : E → ℂ) := by simp [htsupp_empty]
        simp [image_eq_zero_of_notMem_tsupport hx]
      change (0 : ℂ) = ∫ x : E, φ x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))
      rw [h0]
      exact (integral_zero E ℂ).symm
  · push Not at haK
    by_cases hd' : d' = 0
    · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd'
      have hfin : IsFiniteMeasure (volume : Measure E) := by
        refine ⟨?_⟩
        have huniv : (univ : Set E) ⊆ closedBall (0 : E) 1 := fun x _ ↦ by
          rw [Subsingleton.elim x 0]; simp
        exact (measure_mono huniv).trans_lt measure_closedBall_lt_top
      have hvol_univ : (volume : Measure E) univ = 1 := by
        have hb := stdOrthonormalBasis ℝ E
        have hmp := hb.measurePreserving_repr_symm
        have hpre : (volume : Measure E) univ =
            (volume : Measure (EuclideanSpace ℝ (Fin d'))) univ := by
          have h1 := hmp.measure_preimage (MeasurableSet.univ (α := E))
          rw [preimage_univ] at h1
          have hb_eq : (‹MeasurableSpace E›) = borel E := BorelSpace.measurable_eq
          subst hb_eq
          exact h1.symm
        rw [hpre]
        have h0 : (volume : Measure (EuclideanSpace ℝ (Fin 0))) univ = 1 := by
          have h2 := (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
            (MeasurableSet.univ (α := EuclideanSpace ℝ (Fin 0)))
          have h3 : (volume : Measure (EuclideanSpace ℝ (Fin 0))) univ =
              (volume : Measure (Fin 0 → ℝ)) univ := by simpa using h2.symm
          have huniv_eq : (univ : Set (Fin 0 → ℝ)) =
              Set.pi univ (fun _ : Fin 0 ↦ (univ : Set ℝ)) := by
            ext x; simp
          rw [h3, huniv_eq, volume_pi_pi]
          simp
        generalize hd_eq : d' = k at hd' ⊢
        subst hd'
        exact h0
      refine (isBigO_zero _ atTop).congr' (Eventually.of_forall fun s ↦ ?_)
        (Eventually.of_forall fun _ ↦ rfl)
      have hconst : (fun x : E ↦ φ x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))) =
          fun _ ↦ φ a * Complex.exp (Complex.I * ((s * g a : ℝ) : ℂ)) := by
        ext x; rw [Subsingleton.elim x a]
      have hdet_eq : hessianDet g a = 1 := by
        have hb := stdOrthonormalBasis ℝ E
        change (TauCeti.hessianOperator g a).det = 1
        rw [hb.det_hessianOperator g a]
        simp [d', hd']
      have hsig_eq : hessianSignature g a = 0 := by
        by_cases h_sym : (hessianOp g a).toLinearMap.IsSymmetric
        · rw [hessianSignature_eq_of_isSymmetric h_sym]
          simp [d', hd']
        · exact hessianSignature_eq_zero_of_not_isSymmetric h_sym
      simp_rw [hconst]
      rw [integral_const, Measure.real, hvol_univ, ENNReal.toReal_one, one_smul, hdet_eq, hsig_eq]
      simp [d', hd', mul_comm]
    · have hg_at : ContDiffAt ℝ 2 g a :=
        (hg.contDiffAt (hS.mem_nhds ha)).of_le (by simp)
      have hndeg_pt : TauCeti.IsNondegenerateCriticalPoint g a := ⟨hg_at, hcrit, hnondeg⟩
      obtain ⟨ψ, hψS, haψ, hψa, hψ_cd, hψsymm_cd, hmorse⟩ :=
        hndeg_pt.exists_morse_chart_of_contDiffOn (hS.mem_nhds ha)
          (hg.of_le (by simp : ((⊤ : ℕ∞) + 2 : WithTop ℕ∞) ≤ ∞))
          (by simp : (⊤ : ℕ∞) ≠ 0)
      have h0_tgt : (0 : E) ∈ ψ.target := hψa ▸ ψ.map_source haψ
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp ψ.open_target 0 h0_tgt
      let K₀ : Set E := ψ.symm '' closedBall (0 : E) (r / 2)
      let U₀ : Set E := ψ.source ∩ ψ ⁻¹' ball (0 : E) r
      have hK₀_comp : IsCompact K₀ :=
        (isCompact_closedBall (0 : E) (r / 2)).image_of_continuousOn
          (ψ.symm.continuousOn.mono fun y hy ↦
            hr_ball (closedBall_subset_ball (half_lt_self hr_pos) hy))
      have hU₀_open : IsOpen U₀ := ψ.continuousOn.isOpen_inter_preimage ψ.open_source isOpen_ball
      have hK₀_U₀ : K₀ ⊆ U₀ := by
        rintro _ ⟨y, hy, rfl⟩
        have hy_tgt : y ∈ ψ.target := hr_ball (closedBall_subset_ball (half_lt_self hr_pos) hy)
        refine ⟨ψ.map_target hy_tgt, ?_⟩
        rw [mem_preimage, ψ.right_inv hy_tgt, mem_ball]
        exact lt_of_le_of_lt (mem_closedBall.mp hy) (half_lt_self hr_pos)
      obtain ⟨χ, hχ_cd, _, hχ_one, hχ_supp, hχ_tsupp⟩ :=
        hK₀_comp.exists_contDiff_cutoff hU₀_open hK₀_U₀
      let φ_near : 𝓢(E, ℂ) := cutoffMulSchwartz hχ_cd hχ_supp φ
      let φ_far : 𝓢(E, ℂ) := φ - φ_near
      -- 1. Rapid decay of the far piece `φ_far`
      have ha_int_one : a ∈ interior (χ ⁻¹' {1}) := by
        apply hχ_one
        refine ⟨0, mem_closedBall_self (by positivity), ?_⟩
        rw [← hψa]; exact ψ.left_inv haψ
      have hfar_tsupp : tsupport (φ_far : E → ℂ) ⊆ K \ interior (χ ⁻¹' {1}) := by
        intro x hx
        have hsub_eq : (φ_far : E → ℂ) = fun y ↦ ((1 - χ y : ℝ) : ℂ) * φ y := by
          ext y
          change φ y - ((χ y : ℂ) * φ y) = ((1 - χ y : ℝ) : ℂ) * φ y
          push_cast
          ring
        have hx1 : x ∈ tsupport (φ : E → ℂ) := by
          have : tsupport (φ_far : E → ℂ) ⊆ tsupport (φ : E → ℂ) := by
            rw [hsub_eq]
            exact tsupport_mul_subset_right
              (f := fun y : E ↦ ((1 - χ y : ℝ) : ℂ)) (g := (φ : E → ℂ))
          exact this hx
        have hx2 : x ∉ interior (χ ⁻¹' {1}) := by
          intro hxin
          have hev : (φ_far : E → ℂ) =ᶠ[𝓝 x] 0 := by
            filter_upwards [isOpen_interior.mem_nhds hxin] with y hy
            have hχy : χ y = 1 := interior_subset hy
            simp [hsub_eq, hχy]
          exact notMem_tsupport_iff_eventuallyEq.mpr hev hx
        exact ⟨hφK hx1, hx2⟩
      obtain ⟨G, hG_cd, hG_supp, hG_eq⟩ := exists_smooth_compact_extension hS hK hKS hg
      have hfar_decay : (fun s : ℝ ↦
          ∫ x : E, φ_far x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))) =O[atTop]
          (fun s : ℝ ↦ s ^ (-(d' : ℝ) / 2 - 1)) := by
        have hG_poly : HasPolyDerivativeBound G :=
          hasPolyDerivativeBound_of_hasCompactSupport hG_cd hG_supp
        have hG_grad_eq : ∀ x ∈ K, ∇ G x = ∇ g x := by
          intro x hx
          have hev : G =ᶠ[𝓝 x] g := eventually_nhdsSet_iff_forall.mp hG_eq x hx
          simp [gradient, hev.fderiv_eq]
        by_cases hne_far : (tsupport (φ_far : E → ℂ)).Nonempty
        · have hcont_grad : ContinuousOn (fun x : E ↦ ‖∇ G x‖) (tsupport (φ_far : E → ℂ)) :=
            ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
              ((hG_cd.fderiv_right
                (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).continuous)).norm.continuousOn
          obtain ⟨x₀, hx₀, hx₀_min⟩ :=
            (hK.of_isClosed_subset isClosed_closure (hfar_tsupp.trans sdiff_subset)).exists_isMinOn
              hne_far hcont_grad
          have hx₀_ne : x₀ ≠ a := fun h ↦ (hfar_tsupp hx₀).2 (h ▸ ha_int_one)
          have hc_pos : 0 < ‖∇ G x₀‖ := by
            rw [hG_grad_eq x₀ (hfar_tsupp hx₀).1, norm_pos_iff]
            simp only [gradient, ne_eq, EmbeddingLike.map_eq_zero_iff]
            exact huniq x₀ (hfar_tsupp hx₀).1 hx₀_ne
          have hdec := nonstationaryPhase_schwartz_decay φ_far hG_poly hc_pos (M := 0)
            (fun x hx ↦ by simpa using hx₀_min hx) (d' + 2)
          refine (hdec.trans ?_).congr' (Eventually.of_forall fun s ↦ ?_)
            (Eventually.of_forall fun _ ↦ rfl)
          · refine IsBigO.of_bound 1 ?_
            filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
            have hs_pos : 0 < s := by linarith
            rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
              abs_of_pos hs_pos, one_mul]
            refine Real.rpow_le_rpow_of_exponent_le hs ?_
            push_cast
            have : (0 : ℝ) ≤ (d' : ℝ) := Nat.cast_nonneg d'
            linarith
          · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            by_cases hx : x ∈ tsupport (φ_far : E → ℂ)
            · have hGx : G x = g x :=
                (eventually_nhdsSet_iff_forall.mp hG_eq x (hfar_tsupp hx).1).self_of_nhds
              change φ_far x * Complex.exp (Complex.I * ((s * G x : ℝ) : ℂ)) =
                φ_far x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))
              rw [hGx]
            · simp [image_eq_zero_of_notMem_tsupport hx]
        · rw [not_nonempty_iff_eq_empty] at hne_far
          refine (isBigO_zero _ atTop).congr' (Eventually.of_forall fun s ↦ ?_)
            (Eventually.of_forall fun _ ↦ rfl)
          have h0 : (fun x : E ↦ φ_far x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))) = 0 := by
            ext x
            have hx : x ∉ tsupport (φ_far : E → ℂ) := by simp [hne_far]
            simp [image_eq_zero_of_notMem_tsupport hx]
          change (0 : ℂ) = ∫ x : E, φ_far x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))
          rw [h0]
          exact (integral_zero E ℂ).symm
      -- 2. Morse chart change of variables on the near piece `φ_near`
      have hnear_tsupp_χ : tsupport (φ_near : E → ℂ) ⊆ tsupport χ := by
        rw [funext (cutoffMulSchwartz_apply hχ_cd hχ_supp φ)]
        intro x hx
        by_contra hxχ
        have hev : (fun y : E ↦ (χ y : ℂ) * φ y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxχ] with y hy
          simp [hy]
        exact notMem_tsupport_iff_eventuallyEq.mpr hev hx
      have hnear_tsupp : tsupport (φ_near : E → ℂ) ⊆ U₀ := hnear_tsupp_χ.trans hχ_tsupp
      let Ky : Set E := ψ '' tsupport (φ_near : E → ℂ)
      have hKy_comp : IsCompact Ky :=
        (hχ_supp.of_isClosed_subset isClosed_closure hnear_tsupp_χ).image_of_continuousOn
          (ψ.continuousOn.mono (hnear_tsupp.trans inter_subset_left))
      have hKy_ball : Ky ⊆ ball (0 : E) r := by
        rintro _ ⟨x, hx, rfl⟩
        exact (hnear_tsupp hx).2
      have hdet_ne : ∀ y ∈ ball (0 : E) r, LinearMap.det (fderiv ℝ ψ.symm y).toLinearMap ≠ 0 := by
        intro y hy
        have hy_tgt : y ∈ ψ.target := hr_ball hy
        have hsymm_y : ψ.symm y ∈ ψ.source := ψ.map_target hy_tgt
        have hd_ψ : DifferentiableAt ℝ ψ (ψ.symm y) :=
          (hψ_cd.differentiableOn (by simp) _ hsymm_y).differentiableAt
            (ψ.open_source.mem_nhds hsymm_y)
        have hd_s : DifferentiableAt ℝ ψ.symm y :=
          (hψsymm_cd.differentiableOn (by simp) y hy_tgt).differentiableAt
            (ψ.open_target.mem_nhds hy_tgt)
        have hev : (ψ ∘ ψ.symm) =ᶠ[𝓝 y] id := by
          filter_upwards [ψ.open_target.mem_nhds hy_tgt] with w hw
          exact ψ.right_inv hw
        have hcomp := (HasFDerivAt.comp y hd_ψ.hasFDerivAt hd_s.hasFDerivAt).fderiv
        rw [hev.fderiv_eq, fderiv_id] at hcomp
        intro hdet0
        have hcomp_lm :
            (fderiv ℝ ψ (ψ.symm y)).toLinearMap ∘ₗ (fderiv ℝ ψ.symm y).toLinearMap =
              LinearMap.id := by
          ext v
          simpa using (congrArg (fun L : E →L[ℝ] E ↦ L v) hcomp).symm
        have hdet_id := congrArg LinearMap.det hcomp_lm
        rw [LinearMap.det_comp, hdet0, mul_zero, LinearMap.det_id] at hdet_id
        exact zero_ne_one hdet_id
      let J : E → ℝ := fun y ↦ |LinearMap.det (fderiv ℝ ψ.symm y).toLinearMap|
      have hJ_cd : ContDiffOn ℝ ∞ J (ball (0 : E) r) := by
        intro y hy
        have hy_tgt : y ∈ ψ.target := hr_ball hy
        have hfd_cd : ContDiffAt ℝ ∞ (fderiv ℝ ψ.symm) y :=
          ((hψsymm_cd.contDiffAt (ψ.open_target.mem_nhds hy_tgt)).fderiv_right
            (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).of_le (by simp)
        let b := stdOrthonormalBasis ℝ E
        have hdet_eq : (fun w : E ↦ LinearMap.det (fderiv ℝ ψ.symm w).toLinearMap) =
            fun w ↦ ∑ σ : Equiv.Perm (Fin d'),
              (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d',
                (b.repr ((fderiv ℝ ψ.symm w) (b i)) (σ i)) := by
          ext w
          rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Units.smul_def, zsmul_eq_mul]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
            OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
        have hdet_cd : ContDiffAt ℝ ∞
            (fun w : E ↦ LinearMap.det (fderiv ℝ ψ.symm w).toLinearMap) y := by
          rw [hdet_eq]
          refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul ?_
          have hprod : ∀ s : Finset (Fin d'), ContDiffAt ℝ ∞
              (fun w : E ↦ ∏ i ∈ s, (b.repr ((fderiv ℝ ψ.symm w) (b i)) (σ i))) y := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp [contDiffAt_const]
            | @insert a s ha ih =>
              simp_rw [Finset.prod_insert ha]
              let ev_a : (E →L[ℝ] E) →L[ℝ] ℝ :=
                (EuclideanSpace.proj (σ a)).comp
                  (b.repr.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ E (b a)))
              exact (ev_a.contDiff.contDiffAt.comp y hfd_cd).mul ih
          exact hprod Finset.univ
        exact (hdet_cd.norm ℝ (hdet_ne y hy)).contDiffWithinAt
      let Φ_fun : E → ℂ := fun y ↦
        if y ∈ ball (0 : E) r then (J y : ℂ) * φ_near (ψ.symm y) else 0
      have hΦ_supp_Ky : ∀ y ∉ Ky, Φ_fun y = 0 := by
        intro y hy
        dsimp only [Φ_fun]
        split_ifs with hyb
        · have hy_tgt : y ∈ ψ.target := hr_ball hyb
          have hsymm_not_tsupp : ψ.symm y ∉ tsupport (φ_near : E → ℂ) := by
            intro hmem
            apply hy
            exact ⟨ψ.symm y, hmem, ψ.right_inv hy_tgt⟩
          simp [image_eq_zero_of_notMem_tsupport hsymm_not_tsupp]
        · rfl
      have hΦ_cd : ContDiff ℝ ∞ Φ_fun := by
        rw [contDiff_iff_contDiffAt]
        intro y
        by_cases hy : y ∈ ball (0 : E) r
        · have hev : Φ_fun =ᶠ[𝓝 y] fun w ↦ (J w : ℂ) * φ_near (ψ.symm w) := by
            filter_upwards [isOpen_ball.mem_nhds hy] with w (hw : w ∈ ball (0 : E) r)
            dsimp only [Φ_fun]
            simp only [hw, ↓reduceIte]
          have hy_tgt : y ∈ ψ.target := hr_ball hy
          have hprod_cd : ContDiffAt ℝ ∞ (fun w : E ↦ (J w : ℂ) * φ_near (ψ.symm w)) y :=
            (Complex.ofRealCLM.contDiff.contDiffAt.comp y (hJ_cd.contDiffAt
              (isOpen_ball.mem_nhds hy))).mul
              (((φ_near.smooth (⊤ : ℕ∞)).contDiffAt.of_le (by simp)).comp y
                ((hψsymm_cd.contDiffAt (ψ.open_target.mem_nhds hy_tgt)).of_le (by simp)))
          exact hprod_cd.congr_of_eventuallyEq hev
        · have hyKy : y ∉ Ky := fun hmem ↦ hy (hKy_ball hmem)
          have hev : Φ_fun =ᶠ[𝓝 y] 0 := by
            filter_upwards [hKy_comp.isClosed.isOpen_compl.mem_nhds hyKy] with w hw
            exact hΦ_supp_Ky w hw
          exact contDiffAt_const.congr_of_eventuallyEq hev
      have hΦ_supp : HasCompactSupport Φ_fun :=
        HasCompactSupport.of_support_subset_isCompact hKy_comp fun y hy ↦ by
          by_contra hyKy
          exact hy (hΦ_supp_Ky y hyKy)
      let Φ : 𝓢(E, ℂ) := hΦ_supp.toSchwartzMap hΦ_cd
      have hΦ0 : Φ 0 = φ a := by
        have h0b : (0 : E) ∈ ball (0 : E) r := mem_ball_self hr_pos
        have hsymm0 : ψ.symm 0 = a := by rw [← hψa]; exact ψ.left_inv haψ
        have hJ0 : J 0 = 1 :=
          abs_det_fderiv_morse_symm_zero_eq_one hg_at hcrit hnondeg haψ hψa hψ_cd hψsymm_cd
            hmorse
        have hχa : χ a = 1 :=
          interior_subset (hχ_one ⟨0, mem_closedBall_self (by positivity), hsymm0⟩)
        change Φ_fun 0 = φ a
        dsimp only [Φ_fun]
        simp only [h0b, ↓reduceIte, hsymm0, hJ0]
        change (1 : ℂ) * ((χ a : ℂ) * φ a) = φ a
        simp [hχa]
      have himg_eq : ψ.symm '' ball (0 : E) r = U₀ := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hy_tgt : y ∈ ψ.target := hr_ball hy
          refine ⟨ψ.map_target hy_tgt, ?_⟩
          rw [mem_preimage, ψ.right_inv hy_tgt]
          exact hy
        · rintro ⟨hx_src, hx_ball⟩
          refine ⟨ψ x, hx_ball, ψ.left_inv hx_src⟩
      have hnear_eq : ∀ s : ℝ,
          (∫ x : E, φ_near x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))) =
            Complex.exp (Complex.I * ((s * g a : ℝ) : ℂ)) *
              ∫ y : E, Φ y *
                Complex.exp (Complex.I *
                  ((s * ((2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ g) a y y) : ℝ) : ℂ)) := by
        intro s
        have hset1 : (∫ x : E, φ_near x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))) =
            ∫ x in U₀, φ_near x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ)) := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
          have hx_not : x ∉ tsupport (φ_near : E → ℂ) := fun hmem ↦ hx (hnear_tsupp hmem)
          simp [image_eq_zero_of_notMem_tsupport hx_not]
        have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
          measurableSet_ball
          (fun y hy ↦ ((hψsymm_cd.differentiableOn (by simp) y
            (hr_ball hy)).differentiableAt
            (ψ.open_target.mem_nhds (hr_ball hy))).hasFDerivAt.hasFDerivWithinAt)
          (ψ.symm.injOn.mono fun y hy ↦ hr_ball hy)
          (fun x : E ↦ φ_near x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ)))
        have h_rhs_ball : (∫ y : E, Complex.exp (Complex.I * ((s * g a : ℝ) : ℂ)) *
              (Φ y * Complex.exp (Complex.I *
                ((s * ((2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ g) a y y) : ℝ) : ℂ)))) =
            ∫ y in ball (0 : E) r, Complex.exp (Complex.I * ((s * g a : ℝ) : ℂ)) *
              (Φ y * Complex.exp (Complex.I *
                ((s * ((2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ g) a y y) : ℝ) : ℂ))) := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
          have hΦy : Φ y = 0 := by
            change Φ_fun y = 0
            dsimp only [Φ_fun]
            simp [hy]
          rw [hΦy, zero_mul, mul_zero]
        have hset2 : (∫ y in ball (0 : E) r,
              |LinearMap.det (fderiv ℝ ψ.symm y).toLinearMap| •
                (φ_near (ψ.symm y) * Complex.exp (Complex.I * ((s * g (ψ.symm y) : ℝ) : ℂ)))) =
            ∫ y in ball (0 : E) r, Complex.exp (Complex.I * ((s * g a : ℝ) : ℂ)) *
              (Φ y * Complex.exp (Complex.I *
                ((s * ((2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ g) a y y) : ℝ) : ℂ))) := by
          refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
          have hy_tgt : y ∈ ψ.target := hr_ball hy
          have hm := hmorse (ψ.symm y) (ψ.map_target hy_tgt)
          rw [ψ.right_inv hy_tgt] at hm
          have hΦy : Φ y = (J y : ℂ) * φ_near (ψ.symm y) := by
            change Φ_fun y = _
            dsimp only [Φ_fun]
            simp [hy]
          rw [hΦy, hm]
          simp only [J, Complex.real_smul, Complex.ofReal_add, mul_add, Complex.exp_add]
          ring
        rw [hset1, ← himg_eq, hcov, hset2, ← h_rhs_ball, integral_const_mul]
      obtain ⟨C_q, _, hquad⟩ := quadraticFormStationaryPhase_asymp hg_at hnondeg
      have hnear_asymp : (fun s : ℝ ↦
          (∫ x : E, φ_near x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))) -
            ((2 * Real.pi / s : ℝ) : ℂ) ^ ((d' : ℂ) / 2) *
              ((|hessianDet g a| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
              Complex.exp (Complex.I *
                ((s * g a + Real.pi * (hessianSignature g a : ℝ) / 4 : ℝ) : ℂ)) *
              φ a) =O[atTop]
          (fun s : ℝ ↦ s ^ (-(d' : ℝ) / 2 - 1)) := by
        refine IsBigO.of_bound (C_q * schwartzFunctional (4 * d') (2 * d' + 2) Φ) ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
        have hs_pos : 0 < s := by linarith
        rw [hnear_eq s, ← hΦ0]
        have hfactor : Complex.exp (Complex.I * ((s * g a : ℝ) : ℂ)) *
              (∫ y : E, Φ y *
                Complex.exp (Complex.I *
                  ((s * ((2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ g) a y y) : ℝ) : ℂ))) -
            ((2 * Real.pi / s : ℝ) : ℂ) ^ ((d' : ℂ) / 2) *
              ((|hessianDet g a| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
              Complex.exp (Complex.I *
                ((s * g a + Real.pi * (hessianSignature g a : ℝ) / 4 : ℝ) : ℂ)) *
              Φ 0 =
            Complex.exp (Complex.I * ((s * g a : ℝ) : ℂ)) *
              ((∫ y : E, Φ y *
                Complex.exp (Complex.I *
                  ((s * ((2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ g) a y y) : ℝ) : ℂ))) -
                ((2 * Real.pi / s : ℝ) : ℂ) ^ ((d' : ℂ) / 2) *
                  ((|hessianDet g a| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * ((Real.pi * (hessianSignature g a : ℝ) / 4 : ℝ) : ℂ)) *
                  Φ 0) := by
          have hexp_split : Complex.exp (Complex.I *
              ((s * g a + Real.pi * (hessianSignature g a : ℝ) / 4 : ℝ) : ℂ)) =
              Complex.exp (Complex.I * ((s * g a : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((Real.pi * (hessianSignature g a : ℝ) / 4 : ℝ) : ℂ)) := by
            rw [Complex.ofReal_add, mul_add, Complex.exp_add]
          rw [hexp_split]
          ring
        rw [hfactor, norm_mul,
          show Complex.I * ((s * g a : ℝ) : ℂ) = ((s * g a : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, one_mul,
          Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _)]
        exact hquad Φ hs
      have htot_split : ∀ s : ℝ,
          (∫ x : E, φ x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))) -
            ((2 * Real.pi / s : ℝ) : ℂ) ^ ((d' : ℂ) / 2) *
              ((|hessianDet g a| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
              Complex.exp (Complex.I *
                ((s * g a + Real.pi * (hessianSignature g a : ℝ) / 4 : ℝ) : ℂ)) *
              φ a =
          ((∫ x : E, φ_near x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))) -
            ((2 * Real.pi / s : ℝ) : ℂ) ^ ((d' : ℂ) / 2) *
              ((|hessianDet g a| ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
              Complex.exp (Complex.I *
                ((s * g a + Real.pi * (hessianSignature g a : ℝ) / 4 : ℝ) : ℂ)) *
              φ a) +
          (∫ x : E, φ_far x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))) := by
        intro s
        have hint_split : (∫ x : E, φ x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))) =
            (∫ x : E, φ_near x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))) +
            (∫ x : E, φ_far x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))) := by
          have hpt : ∀ x : E, φ x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ)) =
              φ_near x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ)) +
              φ_far x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ)) := fun x ↦ by
            simp [φ_far, sub_mul]
          simp_rw [hpt]
          have hint_near : Integrable
              (fun x : E ↦ φ_near x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))) volume := by
            have heqG :
                (fun x : E ↦ φ_near x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))) =
                fun x : E ↦ φ_near x * Complex.exp (Complex.I * ((s * G x : ℝ) : ℂ)) := by
              ext x
              by_cases hx : x ∈ tsupport (φ_near : E → ℂ)
              · have hGx : G x = g x := (eventually_nhdsSet_iff_forall.mp hG_eq x
                  (hφK (by
                    have : tsupport (φ_near : E → ℂ) ⊆ tsupport (φ : E → ℂ) := by
                      rw [funext (cutoffMulSchwartz_apply hχ_cd hχ_supp φ)]
                      exact tsupport_mul_subset_right
                    exact this hx))).self_of_nhds
                rw [hGx]
              · simp [image_eq_zero_of_notMem_tsupport hx]
            rw [heqG]
            refine (φ_near.integrable.norm).mono' ?_ (ae_of_all _ fun x ↦ by
              rw [norm_mul,
                show Complex.I * ((s * G x : ℝ) : ℂ) = ((s * G x : ℝ) : ℂ) * Complex.I by ring,
                Complex.norm_exp_ofReal_mul_I, mul_one])
            exact (φ_near.continuous.mul
              (Complex.continuous_exp.comp
                (continuous_const.mul (Complex.continuous_ofReal.comp
                  (continuous_const.mul hG_cd.continuous))))).aestronglyMeasurable
          have hint_far : Integrable
              (fun x : E ↦ φ_far x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))) volume := by
            have heqG :
                (fun x : E ↦ φ_far x * Complex.exp (Complex.I * ((s * g x : ℝ) : ℂ))) =
                fun x : E ↦ φ_far x * Complex.exp (Complex.I * ((s * G x : ℝ) : ℂ)) := by
              ext x
              by_cases hx : x ∈ tsupport (φ_far : E → ℂ)
              · have hGx : G x = g x :=
                  (eventually_nhdsSet_iff_forall.mp hG_eq x (hfar_tsupp hx).1).self_of_nhds
                rw [hGx]
              · simp [image_eq_zero_of_notMem_tsupport hx]
            rw [heqG]
            refine (φ_far.integrable.norm).mono' ?_ (ae_of_all _ fun x ↦ by
              rw [norm_mul,
                show Complex.I * ((s * G x : ℝ) : ℂ) = ((s * G x : ℝ) : ℂ) * Complex.I by ring,
                Complex.norm_exp_ofReal_mul_I, mul_one])
            exact (φ_far.continuous.mul
              (Complex.continuous_exp.comp
                (continuous_const.mul (Complex.continuous_ofReal.comp
                  (continuous_const.mul hG_cd.continuous))))).aestronglyMeasurable
          exact integral_add hint_near hint_far
        rw [hint_split]
        ring
      exact (hnear_asymp.add hfar_decay).congr'
        (Eventually.of_forall fun s ↦ (htot_split s).symm)
        (Eventually.of_forall fun _ ↦ rfl)

end MorseStationaryPhase

end Papers.arxiv_2210_17413
