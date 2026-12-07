module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darryl D. Holm, Ruiao Hu, Oliver D. Street,
   "Coupling of waves to sea surface currents via horizontal density gradients",
   arXiv:2202.04446 (v2), https://arxiv.org/abs/2202.04446, DOI:
   https://doi.org/10.1007/978-3-031-18988-3_8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04446.SVEVariational

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.DifferentialForm.Flow
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# SVE Kelvin–Noether Circulation, Wave–Current Separation, and Area-Form Advection

Formalization of the SVE Kelvin–Noether circulation theorem (**Theorem 5**, ,
`\eqref{KNthm-SVE}`), wave-momentum advection (`\eqref{Wave-Kel}`), wave–current decoupling
(**Remark 2.3**, ), and advection of the weighted buoyancy
gradient `1`-form and Jacobian area element $d|a|^2 \wedge d\rho$ (**Remark 2.4**,
) from Section 2.4 of Holm–Hu–Street (`arXiv:2202.04446v2`).

## Main declarations

* `Papers.arxiv_2202_04446.partialTime_of_diffAt`,
  `Papers.arxiv_2202_04446.spatialDiff_of_diffAt`,
  `Papers.arxiv_2202_04446.deriv_fderiv_comm_of_contDiffAt`,
  `Papers.arxiv_2202_04446.eulerianFormDeriv_smul`,
  `Papers.arxiv_2202_04446.eulerianFormDeriv_smul_spatialDiff`,
  `Papers.arxiv_2202_04446.contDiffOn_spatial_fderiv`: spacetime mixed-derivative symmetry and
  Eulerian form-derivative calculus identities.
* `Papers.arxiv_2202_04446.kelvinNoether_sve`: **Theorem 5** (,
  `\eqref{KNthm-SVE}`), the SVE Kelvin–Noether circulation theorem.
* `Papers.arxiv_2202_04446.sve_waveMomentum_convectedDeriv`: advection of the wave-momentum
  `1`-form `\eqref{Wave-Kel}`.
* `Papers.arxiv_2202_04446.sve_current_eulerPoincare`,
  `Papers.arxiv_2202_04446.kelvinNoether_sve_current`: **Remark 2.3** current decoupling.
* `Papers.arxiv_2202_04446.sve_weightedDensityGradient_convectedDeriv`,
  `Papers.arxiv_2202_04446.materialDeriv_jacobian2D_eq`,
  `Papers.arxiv_2202_04446.sve_jacobian_amplitude_rho_advection`,
  `Papers.arxiv_2202_04446.sve_areaFormCoeff_extDeriv_amplitude_rho`: **Remark 2.4**.

## Source correspondence

* Section 2.4 (`\eqref{KNthm-SVE}`--`\eqref{Jac-advec}`, lines 799--876) of
  `main.tex` (`arXiv:2202.04446v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04446

open ContinuousAlternatingMap MeasureTheory Set TauCeti TauCeti.PDE
open scoped Gradient InnerProductSpace Topology

/-! ### Section 1: Spacetime Calculus and Eulerian Form-Derivative Identities -/

/-- Time partial derivative of a jointly differentiable function $G : \mathbb{R} \times
\mathbb{R}^2 \to \mathbb{R}$ as $DG(t, r)(1, 0)$. -/
lemma partialTime_of_diffAt {G : ℝ × PlanarVec → ℝ} {t : ℝ} {r : PlanarVec}
    (hG : DifferentiableAt ℝ G (t, r)) :
    partialTime (fun s y ↦ G (s, y)) t r = fderiv ℝ G (t, r) (1, 0) := by
  rw [partialTime_apply]
  exact (hG.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t r))).deriv

/-- Spatial exterior differential of a jointly differentiable function $G : \mathbb{R} \times
\mathbb{R}^2 \to \mathbb{R}$ evaluated at $\xi$ as $DG(t, r)(0, \xi)$. -/
lemma spatialDiff_of_diffAt {G : ℝ × PlanarVec → ℝ} {t : ℝ} {r : PlanarVec}
    (hG : DifferentiableAt ℝ G (t, r)) (ξ : PlanarVec) :
    spatialDiff (fun y ↦ G (t, y)) r (fun _ ↦ ξ) = fderiv ℝ G (t, r) (0, ξ) := by
  have heq : (fun y ↦ G (t, y)) = G ∘ Prod.mk t := rfl
  rw [spatialDiff_apply, heq, (hG.hasFDerivAt.comp r (hasFDerivAt_prodMk_right t r)).fderiv]
  rfl

/-- Symmetry of mixed time and spatial derivatives at a jointly $C^2$ point $(t, r)$:
differentiability of `spatialDiff` in $t$ and $r$, differentiability of `partialTime` in $r$, and
$\partial_t(df) = d(\partial_t f)$. -/
lemma deriv_fderiv_comm_of_contDiffAt {g : ℝ → PlanarVec → ℝ} {t : ℝ} {r : PlanarVec}
    (hG : ContDiffAt ℝ 2 (Function.uncurry g) (t, r)) :
    DifferentiableAt ℝ (fun s ↦ spatialDiff (g s) r) t ∧
      DifferentiableAt ℝ (spatialDiff (g t)) r ∧
      DifferentiableAt ℝ (fun y ↦ partialTime g t y) r ∧
      partialTimeForm (fun s y ↦ spatialDiff (g s) y) t r =
        spatialDiff (fun y ↦ partialTime g t y) r := by
  set G : ℝ × PlanarVec → ℝ := Function.uncurry g
  have hG_diff_ev : ∀ᶠ q in 𝓝 (t, r), DifferentiableAt ℝ G q :=
    (hG.eventually (by norm_num)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)
  have hDf_diff : DifferentiableAt ℝ (fderiv ℝ G) (t, r) :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have ht_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ G (s, r) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually hG_diff_ev
  have hr_ev : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ G (t, y) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hG_diff_ev
  let ofSub : (PlanarVec →L[ℝ] ℝ) →L[ℝ] (PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := PlanarVec) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  let Ψ : (ℝ × PlanarVec →L[ℝ] ℝ) →L[ℝ] (PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) :=
    ofSub.comp ((ContinuousLinearMap.compL ℝ PlanarVec (ℝ × PlanarVec) ℝ).flip
      (ContinuousLinearMap.inr ℝ ℝ PlanarVec))
  have hΨ_eq : ∀ s y, DifferentiableAt ℝ G (s, y) →
      spatialDiff (g s) y = Ψ (fderiv ℝ G (s, y)) := fun s y hD ↦ by
    ext ξ
    have hξ : ξ = fun _ ↦ ξ 0 := funext fun i ↦ by fin_cases i; rfl
    have hg_eq : g s = fun z ↦ G (s, z) := rfl
    rw [hξ, hg_eq, spatialDiff_of_diffAt hD (ξ 0)]; rfl
  have hdiff_s : DifferentiableAt ℝ (fun s ↦ spatialDiff (g s) r) t :=
    ((Ψ.hasFDerivAt.comp_hasDerivAt t (hDf_diff.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t r)))).differentiableAt).congr_of_eventuallyEq
      (ht_ev.mono fun s hs ↦ hΨ_eq s r hs)
  have hdiff_y : DifferentiableAt ℝ (spatialDiff (g t)) r :=
    ((Ψ.hasFDerivAt.comp r (hDf_diff.hasFDerivAt.comp r
      (hasFDerivAt_prodMk_right t r))).differentiableAt).congr_of_eventuallyEq
      (hr_ev.mono fun y hy ↦ hΨ_eq t y hy)
  let ev10 : (ℝ × PlanarVec →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : PlanarVec))
  have hpt_diff : DifferentiableAt ℝ (fun y ↦ partialTime g t y) r :=
    ((ev10.hasFDerivAt.comp r (hDf_diff.hasFDerivAt.comp r
      (hasFDerivAt_prodMk_right t r))).differentiableAt).congr_of_eventuallyEq
      (hr_ev.mono fun y hy ↦ partialTime_of_diffAt hy)
  refine ⟨hdiff_s, hdiff_y, hpt_diff, ?_⟩
  ext ξ
  have hξ : ξ = fun _ ↦ ξ 0 := funext fun i ↦ by fin_cases i; rfl
  rw [hξ, partialTimeForm_apply hdiff_s (ξ 0), spatialDiff_apply]
  let ev0 : (ℝ × PlanarVec →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), ξ 0)
  have h1 : deriv (fun s ↦ spatialDiff (g s) r (fun _ ↦ ξ 0)) t =
      fderiv ℝ (fderiv ℝ G) (t, r) (1, 0) (0, ξ 0) := by
    have hderiv := ev0.hasFDerivAt.comp_hasDerivAt t (hDf_diff.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t r)))
    have heq : (fun s ↦ fderiv ℝ G (s, r) (0, ξ 0)) = ev0 ∘ fderiv ℝ G ∘ fun x ↦ (id x, r) := rfl
    rw [Filter.EventuallyEq.deriv_eq (by
      filter_upwards [ht_ev] with s hs; exact spatialDiff_of_diffAt hs (ξ 0)), heq, hderiv.deriv]
    rfl
  have h2 : fderiv ℝ (fun y ↦ partialTime g t y) r (ξ 0) =
      fderiv ℝ (fderiv ℝ G) (t, r) (0, ξ 0) (1, 0) := by
    have hfderiv := ev10.hasFDerivAt.comp r (hDf_diff.hasFDerivAt.comp r
      (hasFDerivAt_prodMk_right t r))
    have heq : (fun y ↦ fderiv ℝ G (t, y) (1, 0)) = ev10 ∘ fderiv ℝ G ∘ Prod.mk t := rfl
    rw [Filter.EventuallyEq.fderiv_eq (by
      filter_upwards [hr_ev] with y hy; exact partialTime_of_diffAt hy), heq, hfderiv.fderiv]; rfl
  rw [h1, h2]
  exact (hG.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, ξ 0)

/-- Leibniz product rule for the convected Eulerian form derivative of $f \, \omega$. -/
lemma eulerianFormDeriv_smul {v : ℝ → PlanarVec → PlanarVec}
    {f : ℝ → PlanarVec → ℝ} {ω : ℝ → PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ}
    {t : ℝ} {r : PlanarVec}
    (hft : DifferentiableAt ℝ (fun s ↦ f s r) t) (hfr : DifferentiableAt ℝ (f t) r)
    (hωt : DifferentiableAt ℝ (fun s ↦ ω s r) t) (hωr : DifferentiableAt ℝ (ω t) r) :
    eulerianFormDeriv v (fun s y ↦ f s y • ω s y) t r =
      materialDeriv v f t r • ω t r + f t r • eulerianFormDeriv v ω t r := by
  have hdt : partialTimeForm (fun s y ↦ f s y • ω s y) t r =
      partialTime f t r • ω t r + f t r • partialTimeForm ω t r := by
    simp only [partialTimeForm_def, partialTime_apply]
    rw [deriv_fun_smul hft hωt, add_comm]
  have hdr : lieDerivForm (v t) (fun y ↦ f t y • ω t y) r =
      ⟪v t r, gradient (f t) r⟫_ℝ • ω t r + f t r • lieDerivForm (v t) (ω t) r := by
    ext ξ
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [lieDerivForm_apply, lieDerivForm_apply, fderiv_fun_smul hfr hωr]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Fin.sum_univ_one,
      Fin.isValue, ContinuousLinearMap.smulRight_apply]
    rw [real_inner_comm (gradient (f t) r) (v t r), inner_gradient_left]
    ring
  rw [eulerianFormDeriv_def, hdt, hdr, eulerianFormDeriv_def, materialDeriv_apply]
  ext ξ
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

/-- Convected Eulerian form derivative of an exact product $f \, dg$:
$(\partial_t + \mathcal{L}_{\hat{\mathbf{v}}})(f \, dg) = (D_t f)\, dg + f \, d(D_t g)$. -/
lemma eulerianFormDeriv_smul_spatialDiff {v : ℝ → PlanarVec → PlanarVec}
    {f g : ℝ → PlanarVec → ℝ} {t : ℝ} {r : PlanarVec}
    (hft : DifferentiableAt ℝ (fun s ↦ f s r) t) (hfr : DifferentiableAt ℝ (f t) r)
    (hG : ContDiffAt ℝ 2 (Function.uncurry g) (t, r)) (hvr : DifferentiableAt ℝ (v t) r) :
    eulerianFormDeriv v (fun s y ↦ f s y • spatialDiff (g s) y) t r =
      materialDeriv v f t r • spatialDiff (g t) r +
        f t r • spatialDiff (materialDeriv v g t) r := by
  obtain ⟨hgt, hgr, _, _⟩ := deriv_fderiv_comm_of_contDiffAt hG
  rw [eulerianFormDeriv_smul hft hfr hgt hgr,
    eulerianFormDeriv_spatialDiff hG (contDiffAt_slice hG) hvr]

/-- Joint $C^m$-regularity of the spatial Fréchet derivative $(t, r) \mapsto Df(t)(r)$ on
$I \times \mathbb{R}^2$ for $f \in C^{m+1}$ on open $I \times \mathbb{R}^2$. -/
lemma contDiffOn_spatial_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ∞} {f : ℝ → PlanarVec → E} {I : Set ℝ} (hI : IsOpen I)
    (hf : ContDiffOn ℝ (m + 1) (Function.uncurry f) (I ×ˢ univ)) :
    ContDiffOn ℝ m (fun q : ℝ × PlanarVec ↦ fderiv ℝ (f q.1) q.2) (I ×ˢ univ) := by
  let Φ : PlanarVec × ℝ → E := fun p ↦ f p.2 p.1
  have hΦ : ContDiffOn ℝ (m + 1) Φ (univ ×ˢ I) := by
    have hcomm : Φ = Function.uncurry f ∘ ContinuousLinearEquiv.prodComm ℝ PlanarVec ℝ := rfl
    rw [hcomm]
    exact hf.comp (ContinuousLinearEquiv.prodComm ℝ PlanarVec ℝ).contDiff.contDiffOn
      fun p hp ↦ ⟨hp.2, mem_univ _⟩
  exact (hΦ.fderiv_partial_of_isOpen (isOpen_univ.prod hI)).comp
    (ContinuousLinearEquiv.prodComm ℝ ℝ PlanarVec).contDiff.contDiffOn
    fun q hq ↦ ⟨mem_univ _, hq.1⟩

/-! ### Section 2: SVE Kelvin–Noether Circulation, Wave–Current Separation, and Area Advection -/

/-- Moving-loop circulation derivative formula (`\eqref{EPeqn-Kel}`): along any $C^2$ Lagrangian
flow $\phi_t$ of $\hat{\mathbf{v}}$ and $C^2$ curve $\gamma$,
$\frac{d}{dt} \oint_{\phi_t \circ \gamma} \omega_t =
\oint_{\phi_{t_0} \circ \gamma} (\partial_t + \mathcal{L}_{\hat{\mathbf{v}}}) \omega_{t_0}$. -/
theorem sve_loopCirculation_hasDerivAt
    {ω : ℝ → PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ}
    {φ v : ℝ → PlanarVec → PlanarVec} {I : Set ℝ} {t₀ a b : ℝ} {γ : ℝ → PlanarVec}
    (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hω : ContDiffOn ℝ 1 (Function.uncurry ω) (I ×ˢ univ))
    (hφ_reg : ContDiffOn ℝ 2 (Function.uncurry φ) (I ×ˢ univ))
    (hflow : IsLagrangianFlow φ v I) (hγ : ContDiff ℝ 2 γ) :
    HasDerivAt
      (fun t ↦ loopCirculation (ω t) (fun s ↦ φ t (γ s)) a b)
      (loopCirculation (eulerianFormDeriv v ω t₀) (fun s ↦ φ t₀ (γ s)) a b) t₀ := by
  let L : (PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (PlanarVec →L[ℝ] ℝ) :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := PlanarVec) (F := ℝ)
      (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL_apply : ∀ (α : PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) (u : PlanarVec),
      L α u = α (fun _ ↦ u) := fun α u ↦ by
    have h1 : α = ofSubsingletonLIE (0 : Fin 1)
        ((ofSubsingletonLIE (𝕜 := ℝ) (E := PlanarVec) (F := ℝ) (0 : Fin 1)).symm α) := by simp
    conv_rhs => rw [h1]
    rfl
  have hDφ_xy : ContDiffOn ℝ 1 (fun q : ℝ × PlanarVec ↦ fderiv ℝ (φ q.1) q.2) (I ×ˢ univ) :=
    contDiffOn_spatial_fderiv hI hφ_reg
  have hγ1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ γ q.2) (I ×ˢ univ) :=
    ((hγ.of_le (by norm_num) : ContDiff ℝ 1 γ).comp contDiff_snd).contDiffOn
  have hDφ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ fderiv ℝ (φ q.1) (γ q.2)) (I ×ˢ univ) :=
    hDφ_xy.comp (contDiffOn_fst.prodMk hγ1) fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hdγ : ContDiff ℝ 1 (deriv γ) := by
    have hde : deriv γ = fun s ↦ fderiv ℝ γ s 1 := by ext s; rw [fderiv_eq_smul_deriv]; simp
    rw [hde]
    exact (ContinuousLinearMap.apply ℝ PlanarVec (1 : ℝ)).contDiff.comp
      (hγ.fderiv_right (m := 1) (by norm_num))
  let G : ℝ × ℝ → ℝ := fun q ↦
    (L (ω q.1 (φ q.1 (γ q.2)))) ((fderiv ℝ (φ q.1) (γ q.2)) (deriv γ q.2))
  have hG_cd : ContDiffOn ℝ 1 G (I ×ˢ univ) := by
    have hφγ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ φ q.1 (γ q.2)) (I ×ˢ univ) :=
      (hφ_reg.of_le (by norm_num)).comp (contDiffOn_fst.prodMk hγ1) fun q hq ↦ ⟨hq.1, mem_univ _⟩
    have hω_comp := hω.comp (contDiffOn_fst.prodMk hφγ) fun q hq ↦ ⟨hq.1, mem_univ _⟩
    have hLω := L.contDiff.comp_contDiffOn hω_comp
    exact hLω.clm_apply (hDφ.clm_apply (hdγ.comp contDiff_snd).contDiffOn)
  have hU : IsOpen (I ×ˢ (univ : Set ℝ)) := hI.prod isOpen_univ
  have hparam := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (a := a) (b := b) hU hG_cd
    (fun q hq ↦ ⟨by rw [Set.mem_singleton_iff.mp hq.1]; exact ht₀, mem_univ _⟩)).2
  have hG_eq : ∀ t ∈ I, loopCirculation (ω t) (fun s ↦ φ t (γ s)) a b = ∫ s in a..b, G (t, s) :=
    fun t ht ↦ by
      rw [loopCirculation_eq_integral]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hφt := ((contDiffOn_slice ht hφ_reg).differentiable (by norm_num)) (γ s)
      have hγs := (hγ.differentiable (by norm_num)) s
      have hd := (hφt.hasFDerivAt.comp_hasDerivAt s hγs.hasDerivAt).deriv
      change deriv (fun u ↦ φ t (γ u)) s = _ at hd
      rw [hd, ← hL_apply]
  have hG_deriv : ∀ s : ℝ, fderiv ℝ G (t₀, s) (1, 0) =
      (eulerianFormDeriv v ω t₀ (φ t₀ (γ s))) (fun _ ↦ deriv (fun u ↦ φ t₀ (γ u)) s) := by
    intro s
    have hφ_ev :=
      (hω.differentiableOn (by norm_num) (t₀, φ t₀ (γ s)) ⟨ht₀, mem_univ _⟩).differentiableAt
        ((hI.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ _⟩)
    rcases (isLagrangianFlow_iff.mp hflow) t₀ ht₀ (γ s) with ⟨hφ_s, hDφ_s⟩
    have hpull := hasDerivAt_compContinuousLinearMap_fderiv hφ_ev hφ_s hDφ_s
    let ev_γ : (PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousAlternatingMap.apply ℝ PlanarVec ℝ (fun _ ↦ deriv γ s)
    have heval := ev_γ.hasFDerivAt.comp_hasDerivAt t₀ hpull
    have hG_diff :=
      (hG_cd.differentiableOn (by norm_num) (t₀, s) ⟨ht₀, mem_univ _⟩).differentiableAt
        (hU.mem_nhds ⟨ht₀, mem_univ s⟩)
    have h10 : HasDerivAt (fun t ↦ ((ω t (φ t (γ s))).compContinuousLinearMap
        (fderiv ℝ (φ t) (γ s))) (fun _ ↦ deriv γ s)) (fderiv ℝ G (t₀, s) (1, 0)) t₀ := by
      have hg := hG_diff.hasFDerivAt.comp_hasDerivAt t₀
        ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ s))
      convert hg using 1; ext t; simp [G, hL_apply]; rfl
    have hd : deriv (fun u ↦ φ t₀ (γ u)) s = fderiv ℝ (φ t₀) (γ s) (deriv γ s) :=
      (((contDiffOn_slice ht₀ hφ_reg).differentiable (by norm_num)
        (γ s)).hasFDerivAt.comp_hasDerivAt s ((hγ.differentiable (by norm_num)) s).hasDerivAt).deriv
    rw [h10.unique heval, hd]
    simp only [ev_γ, ContinuousAlternatingMap.apply_apply, compContinuousLinearMap_apply]
    rw [eulerianFormDeriv_def, partialTimeForm_def]; rfl
  have hRHS : (∫ s in a..b, fderiv ℝ G (t₀, s) (1, 0)) =
      loopCirculation (eulerianFormDeriv v ω t₀) (fun s ↦ φ t₀ (γ s)) a b := by
    rw [loopCirculation_eq_integral]
    exact intervalIntegral.integral_congr fun s _ ↦ hG_deriv s
  rw [hRHS] at hparam
  refine hparam.congr_of_eventuallyEq ?_
  filter_upwards [hI.mem_nhds ht₀] with t ht
  exact hG_eq t ht

private lemma loopCirculation_kelvin_simplify {ρ₀ p₀ : PlanarVec → ℝ} {v₀ : PlanarVec → PlanarVec}
    {loop : ℝ → PlanarVec} {a b : ℝ}
    (hρ_pos : ∀ y, 0 < ρ₀ y) (hρ : ContDiff ℝ 1 ρ₀) (hp : ContDiff ℝ 1 p₀)
    (hv : ContDiff ℝ 1 v₀) (hloop : ContDiff ℝ 1 loop) (hclosed : loop a = loop b) :
    loopCirculation (fun y ↦
        -((1 / ρ₀ y) • spatialDiff p₀ y) + spatialDiff (fun z ↦ (1 / 2 : ℝ) * ‖v₀ z‖ ^ 2) y)
        loop a b =
      -loopCirculation (fun y ↦ (1 / ρ₀ y) • spatialDiff p₀ y) loop a b := by
  have hkin_cd : ContDiff ℝ 1 (fun z ↦ (1 / 2 : ℝ) * ‖v₀ z‖ ^ 2) := by
    have hinner : (fun z ↦ (1 / 2 : ℝ) * ‖v₀ z‖ ^ 2) =
        fun z ↦ (1 / 2 : ℝ) • ⟪v₀ z, v₀ z⟫_ℝ := by
      ext z; rw [real_inner_self_eq_norm_sq, smul_eq_mul]
    rw [hinner]; exact (hv.inner ℝ hv).const_smul (1 / 2 : ℝ)
  have hdc : Continuous (deriv loop) := by
    have hde : deriv loop = fun s ↦ fderiv ℝ loop s 1 := by ext s; rw [fderiv_eq_smul_deriv]; simp
    rw [hde]
    exact (ContinuousLinearMap.apply ℝ PlanarVec (1 : ℝ)).continuous.comp
      (hloop.continuous_fderiv (by norm_num))
  have hp_eq : (fun s ↦ ((1 / ρ₀ (loop s)) • spatialDiff p₀ (loop s)) (fun _ ↦ deriv loop s)) =
      fun s ↦ (1 / ρ₀ (loop s)) * fderiv ℝ p₀ (loop s) (deriv loop s) := by
    ext s; simp [spatialDiff_apply]
  have hp_int : IntervalIntegrable (fun s ↦
      ((1 / ρ₀ (loop s)) • spatialDiff p₀ (loop s)) (fun _ ↦ deriv loop s)) volume a b := by
    rw [hp_eq]
    exact ((continuous_const.div (hρ.continuous.comp hloop.continuous)
        (fun s ↦ ne_of_gt (hρ_pos _))).mul
      (((hp.continuous_fderiv (by norm_num)).comp hloop.continuous).clm_apply
        hdc)).intervalIntegrable a b
  have hk_eq : (fun s ↦ spatialDiff (fun z ↦ (1 / 2 : ℝ) * ‖v₀ z‖ ^ 2)
      (loop s) (fun _ ↦ deriv loop s)) =
      fun s ↦ fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * ‖v₀ z‖ ^ 2) (loop s) (deriv loop s) := by
    ext s; simp [spatialDiff_apply]
  have hk_int : IntervalIntegrable (fun s ↦
      spatialDiff (fun z ↦ (1 / 2 : ℝ) * ‖v₀ z‖ ^ 2) (loop s) (fun _ ↦ deriv loop s))
      volume a b := by
    rw [hk_eq]
    exact (((hkin_cd.continuous_fderiv (by norm_num)).comp hloop.continuous).clm_apply
      hdc).intervalIntegrable a b
  have hp_neg_int : IntervalIntegrable (fun s ↦
      -((1 / ρ₀ (loop s)) • spatialDiff p₀ (loop s)) (fun _ ↦ deriv loop s)) volume a b :=
    hp_int.neg
  rw [loopCirculation_eq_integral, loopCirculation_eq_integral]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply]
  rw [intervalIntegral.integral_add hp_neg_int hk_int, intervalIntegral.integral_neg,
    ← loopCirculation_eq_integral, loopCirculation_spatialDiff_eq_zero hkin_cd hloop hclosed,
    add_zero]

/-- **Theorem 5 (SVE Kelvin–Noether circulation theorem)** (,
`\eqref{KNthm-SVE}`): along any $C^2$ Lagrangian flow $\phi_t$ of $\hat{\mathbf{v}}$ and closed
$C^2$ loop $\gamma$,
$$\frac{d}{dt}\oint_{\phi_t \circ \gamma} \Big(\hat{\mathbf{v}}\cdot d\mathbf{r} +
\mathcal{N}\,d\frac{d\theta}{dt}\Big) = -\oint_{\phi_{t_0}\circ\gamma}\frac{1}{\rho}\,dp.$$ -/
theorem kelvinNoether_sve {P : ComParams} {v φ : ℝ → PlanarVec → PlanarVec}
    {aSq θ D ρ p : ℝ → PlanarVec → ℝ} {ε t₀ a b : ℝ} {I : Set ℝ} {γ : ℝ → PlanarVec}
    (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hsve : SatisfiesSveVariations P v aSq θ D ρ p ε I)
    (hv_reg : ContDiffOn ℝ 2 (Function.uncurry v) (I ×ˢ univ))
    (haSq_reg : ContDiffOn ℝ 1 (Function.uncurry aSq) (I ×ˢ univ))
    (hρ_reg : ContDiffOn ℝ 2 (Function.uncurry ρ) (I ×ˢ univ))
    (hp_reg : ContDiff ℝ 1 (p t₀))
    (hflow : IsLagrangianFlow φ v I)
    (hφ_reg : ContDiffOn ℝ 2 (Function.uncurry φ) (I ×ˢ univ))
    (hγ : ContDiff ℝ 2 γ) (hclosed : γ a = γ b) :
    HasDerivAt
      (fun t ↦ loopCirculation (fun y ↦
        sharpOneForm (v t) y + sveN P aSq ε t y • spatialDiff (materialDeriv v θ t) y)
        (fun s ↦ φ t (γ s)) a b)
      (-loopCirculation (fun y ↦ (1 / ρ t₀ y) • spatialDiff (p t₀) y)
        (fun s ↦ φ t₀ (γ s)) a b) t₀ := by
  let g : ℝ → PlanarVec → ℝ := fun s y ↦ Real.sqrt (P.rhoRef / ρ s y)
  let ω : ℝ → PlanarVec → PlanarVec [⋀^Fin 1]→L[ℝ] ℝ := fun s y ↦
    sharpOneForm (v s) y + sveN P aSq ε s y • spatialDiff (g s) y
  have hω_eq : ∀ t ∈ I,
      (fun y ↦ sharpOneForm (v t) y + sveN P aSq ε t y • spatialDiff (materialDeriv v θ t) y) =
        ω t := fun t ht ↦ by
    have hdisp : materialDeriv v θ t = g t :=
      funext fun z ↦ ((satisfiesSveVariations_iff.mp hsve).2.2 t ht z).2.2.2.2.2.2.2.2.2.2.1
    rw [hdisp]
  have hg_cd : ContDiffOn ℝ 2 (Function.uncurry g) (I ×ˢ univ) := by
    have hρ_ne : ∀ q ∈ I ×ˢ (univ : Set PlanarVec), Function.uncurry ρ q ≠ 0 :=
      fun q hq ↦ ne_of_gt ((satisfiesSveVariations_iff.mp hsve).2.2 q.1 hq.1 q.2).1
    exact (contDiffOn_const.div hρ_reg hρ_ne).sqrt
      fun q hq ↦ div_ne_zero (ne_of_gt P.hrhoRef) (hρ_ne q hq)
  have hω_cd : ContDiffOn ℝ 1 (Function.uncurry ω) (I ×ˢ univ) := by
    let ofSub : (PlanarVec →L[ℝ] ℝ) →L[ℝ] (PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) :=
      (ofSubsingletonLIE (𝕜 := ℝ) (E := PlanarVec) (F := ℝ)
        (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
    let shL : PlanarVec →L[ℝ] (PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) := ofSub.comp (innerSL ℝ)
    have hsh_eq : (fun q : ℝ × PlanarVec ↦ sharpOneForm (v q.1) q.2) =
        fun q ↦ shL (v q.1 q.2) := by
      ext q ξ; simp [shL, ofSub, sharpOneForm_apply]
    have hsh : ContDiffOn ℝ 1 (fun q : ℝ × PlanarVec ↦ sharpOneForm (v q.1) q.2) (I ×ˢ univ) := by
      rw [hsh_eq]
      exact (shL.contDiff (n := 1)).comp_contDiffOn (hv_reg.of_le (by norm_num))
    have hDg_eq : (fun q : ℝ × PlanarVec ↦ spatialDiff (g q.1) q.2) =
        fun q ↦ ofSub (fderiv ℝ (g q.1) q.2) := by
      ext q ξ; simp [ofSub, spatialDiff_apply]
    have hDg : ContDiffOn ℝ 1 (fun q : ℝ × PlanarVec ↦ spatialDiff (g q.1) q.2) (I ×ˢ univ) := by
      rw [hDg_eq]
      exact (ofSub.contDiff (n := 1)).comp_contDiffOn (contDiffOn_spatial_fderiv (m := 1) hI hg_cd)
    have hω_eq_fn : Function.uncurry ω = fun q : ℝ × PlanarVec ↦
        sharpOneForm (v q.1) q.2 +
          ((P.sigma ^ 2 / (4 * ε ^ 2)) * Function.uncurry aSq q) • spatialDiff (g q.1) q.2 := by
      ext q; simp only [ω, sveN_apply]; rfl
    rw [hω_eq_fn]
    exact hsh.add ((contDiffOn_const.mul haSq_reg).smul hDg)
  have hderiv := sve_loopCirculation_hasDerivAt (a := a) (b := b) hI ht₀ hω_cd hφ_reg hflow hγ
  have hEP : eulerianFormDeriv v ω t₀ = fun y ↦
      -((1 / ρ t₀ y) • spatialDiff (p t₀) y) +
        spatialDiff (fun z ↦ (1 / 2 : ℝ) * ‖v t₀ z‖ ^ 2) y := by
    ext y ξ
    have ht_eq : (fun s ↦
        sharpOneForm (v s) y + sveN P aSq ε s y • spatialDiff (materialDeriv v θ s) y) =ᶠ[𝓝 t₀]
        fun s ↦ ω s y := by
      filter_upwards [hI.mem_nhds ht₀] with s hs; exact congrFun (hω_eq s hs) y
    have hep_eq : eulerianFormDeriv v ω t₀ y = eulerianFormDeriv v (fun s z ↦
        sharpOneForm (v s) z +
          sveN P aSq ε s z • spatialDiff (materialDeriv v θ s) z) t₀ y := by
      simp only [eulerianFormDeriv_def, partialTimeForm_def, hω_eq t₀ ht₀]
      rw [Filter.EventuallyEq.deriv_eq ht_eq.symm]
    rw [hep_eq, sve_eulerPoincare_reduced (r := y) hsve ht₀]
  rw [hEP, loopCirculation_kelvin_simplify (loop := fun s ↦ φ t₀ (γ s)) (a := a) (b := b)
    (fun y ↦ ((satisfiesSveVariations_iff.mp hsve).2.2 t₀ ht₀ y).1)
    ((contDiffOn_slice ht₀ hρ_reg).of_le (by norm_num)) hp_reg
    ((contDiffOn_slice ht₀ hv_reg).of_le (by norm_num))
    (((contDiffOn_slice ht₀ hφ_reg).comp hγ).of_le (by norm_num)) (by simp [hclosed])] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [hI.mem_nhds ht₀] with t ht
  rw [hω_eq t ht]

/-- Advection of the SVE wave-momentum `1`-form (`\eqref{Wave-Kel}`):
$(\partial_t + \mathcal{L}_{\hat{\mathbf{v}}})(\mathcal{N}\,d(\frac{d\theta}{dt})) = 0$. -/
theorem sve_waveMomentum_convectedDeriv {P : ComParams} {v : ℝ → PlanarVec → PlanarVec}
    {aSq θ D ρ p : ℝ → PlanarVec → ℝ} {ε t : ℝ} {r : PlanarVec} {I : Set ℝ}
    (hsve : SatisfiesSveVariations P v aSq θ D ρ p ε I) (ht : t ∈ interior I)
    (hρ_reg : ContDiffAt ℝ 2 (Function.uncurry ρ) (t, r)) :
    eulerianFormDeriv v (fun s y ↦ sveN P aSq ε s y • spatialDiff (materialDeriv v θ s) y)
      t r = 0 := by
  rcases satisfiesSveVariations_iff.mp hsve with ⟨hε, hadv, hvar⟩
  have htI : t ∈ I := interior_subset ht
  have hamp := sve_amplitude_advection (r := r) hsve ht
  rcases (satisfiesAdvectionLaws_iff.mp hadv) t htI r with ⟨hv_r, _, _, _, _, _, _, _, _⟩
  rcases hvar t htI r with ⟨hρ_pos, _, haSq_r, _, _, _, _, haSq_t, _, _, _, _, _⟩
  let g : ℝ → PlanarVec → ℝ := fun s y ↦ Real.sqrt (P.rhoRef / ρ s y)
  have hg_cd : ContDiffAt ℝ 2 (Function.uncurry g) (t, r) :=
    (contDiffAt_const.div hρ_reg (ne_of_gt hρ_pos)).sqrt
      (div_ne_zero (ne_of_gt P.hrhoRef) (ne_of_gt hρ_pos))
  have heq_t : (fun s ↦ sveN P aSq ε s r • spatialDiff (materialDeriv v θ s) r) =ᶠ[𝓝 t]
      fun s ↦ sveN P aSq ε s r • spatialDiff (g s) r := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s hs
    rw [funext fun z ↦ (hvar s hs z).2.2.2.2.2.2.2.2.2.2.1]
  have heq_r : (fun y ↦ sveN P aSq ε t y • spatialDiff (materialDeriv v θ t) y) =
      fun y ↦ sveN P aSq ε t y • spatialDiff (g t) y := by
    ext y; rw [funext fun z ↦ (hvar t htI z).2.2.2.2.2.2.2.2.2.2.1]
  have hcongr : eulerianFormDeriv v
        (fun s y ↦ sveN P aSq ε s y • spatialDiff (materialDeriv v θ s) y) t r =
      eulerianFormDeriv v (fun s y ↦ sveN P aSq ε s y • spatialDiff (g s) y) t r := by
    simp only [eulerianFormDeriv_def, partialTimeForm_def, heq_r]
    rw [Filter.EventuallyEq.deriv_eq heq_t]
  have hsveN_eq : (fun s y ↦ sveN P aSq ε s y • spatialDiff (g s) y) =
      fun s y ↦ ((P.sigma ^ 2 / (4 * ε ^ 2)) * aSq s y) • spatialDiff (g s) y := by
    ext s y; simp [sveN_apply]
  rw [hcongr, hsveN_eq, eulerianFormDeriv_smul_spatialDiff (haSq_t.const_mul _)
    ((haSq_r.differentiableAt (by norm_num)).const_mul _) hg_cd hv_r]
  have hmN : materialDeriv v (fun s y ↦ (P.sigma ^ 2 / (4 * ε ^ 2)) * aSq s y) t r = 0 := by
    rw [materialDeriv_const_mul _ haSq_t (haSq_r.differentiableAt (by norm_num)), hamp, mul_zero]
  have hmg : materialDeriv v g t = 0 := funext fun y ↦
    materialDeriv_sqrt_const_div_eq_zero (hvar t htI y).1 P.hrhoRef
      ((satisfiesAdvectionLaws_iff.mp hadv) t htI y).2.2.2.2.1
      ((satisfiesAdvectionLaws_iff.mp hadv) t htI y).2.2.1
      ((satisfiesAdvectionLaws_iff.mp hadv) t htI y).2.2.2.2.2.2.2.2
  rw [hmN, zero_smul, zero_add, hmg]; ext ξ; simp [spatialDiff_apply]

/-- Remark 2.3: decoupling of the current Euler–Poincaré
equation from the wave momentum. -/
theorem sve_current_eulerPoincare {P : ComParams} {v : ℝ → PlanarVec → PlanarVec}
    {aSq θ D ρ p : ℝ → PlanarVec → ℝ} {ε t : ℝ} {r : PlanarVec} {I : Set ℝ}
    (hsve : SatisfiesSveVariations P v aSq θ D ρ p ε I) (ht : t ∈ interior I)
    (hρ_reg : ContDiffAt ℝ 2 (Function.uncurry ρ) (t, r)) :
    eulerianFormDeriv v (fun s y ↦ sharpOneForm (v s) y) t r =
      -((1 / ρ t r) • spatialDiff (p t) r) +
        spatialDiff (fun y ↦ (1 / 2 : ℝ) * ‖v t y‖ ^ 2) r := by
  have htI : t ∈ I := interior_subset ht
  have hwave := sve_waveMomentum_convectedDeriv hsve ht hρ_reg
  have hred := sve_eulerPoincare_reduced (r := r) hsve htI
  rcases satisfiesSveVariations_iff.mp hsve with ⟨_, hadv, hvar⟩
  rcases (satisfiesAdvectionLaws_iff.mp hadv) t htI r with ⟨hv_r, _, _, _, _, _, _, _, _⟩
  rcases hvar t htI r with ⟨hρ_pos, _, haSq_r, _, _, _, hv_t, haSq_t, _, _, _, _, _⟩
  let g : ℝ → PlanarVec → ℝ := fun s y ↦ Real.sqrt (P.rhoRef / ρ s y)
  have hg_cd : ContDiffAt ℝ 2 (Function.uncurry g) (t, r) :=
    (contDiffAt_const.div hρ_reg (ne_of_gt hρ_pos)).sqrt
      (div_ne_zero (ne_of_gt P.hrhoRef) (ne_of_gt hρ_pos))
  obtain ⟨hgt, hgr, _, _⟩ := deriv_fderiv_comm_of_contDiffAt hg_cd
  let shL : PlanarVec →L[ℝ] (PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := PlanarVec) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp (innerSL ℝ)
  have heq_t : (fun s ↦ sveN P aSq ε s r • spatialDiff (materialDeriv v θ s) r) =ᶠ[𝓝 t]
      fun s ↦ sveN P aSq ε s r • spatialDiff (g s) r := by
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s hs
    rw [funext fun z ↦ (hvar s hs z).2.2.2.2.2.2.2.2.2.2.1]
  have heq_r : (fun y ↦ sveN P aSq ε t y • spatialDiff (materialDeriv v θ t) y) =
      fun y ↦ sveN P aSq ε t y • spatialDiff (g t) y := by
    ext y; rw [funext fun z ↦ (hvar t htI z).2.2.2.2.2.2.2.2.2.2.1]
  have hcongr1 : eulerianFormDeriv v (fun s y ↦
        sharpOneForm (v s) y + sveN P aSq ε s y • spatialDiff (materialDeriv v θ s) y) t r =
      eulerianFormDeriv v (fun s y ↦
        sharpOneForm (v s) y + sveN P aSq ε s y • spatialDiff (g s) y) t r := by
    simp only [eulerianFormDeriv_def, partialTimeForm_def]
    have hsum_r : (fun y ↦ sharpOneForm (v t) y +
          sveN P aSq ε t y • spatialDiff (materialDeriv v θ t) y) =
        fun y ↦ sharpOneForm (v t) y + sveN P aSq ε t y • spatialDiff (g t) y := by
      ext y; rw [congrFun heq_r y]
    have hsum_t : (fun s ↦ sharpOneForm (v s) r +
          sveN P aSq ε s r • spatialDiff (materialDeriv v θ s) r) =ᶠ[𝓝 t]
        fun s ↦ sharpOneForm (v s) r + sveN P aSq ε s r • spatialDiff (g s) r := by
      filter_upwards [heq_t] with s hs; rw [hs]
    rw [hsum_r, hsum_t.deriv_eq]
  have hcongr2 : eulerianFormDeriv v (fun s y ↦
        sveN P aSq ε s y • spatialDiff (materialDeriv v θ s) y) t r =
      eulerianFormDeriv v (fun s y ↦ sveN P aSq ε s y • spatialDiff (g s) y) t r := by
    simp only [eulerianFormDeriv_def, partialTimeForm_def, heq_r]
    rw [Filter.EventuallyEq.deriv_eq heq_t]
  have hsh_t : DifferentiableAt ℝ (fun s ↦ sharpOneForm (v s) r) t := by
    have h : (fun s ↦ sharpOneForm (v s) r) = shL ∘ fun s ↦ v s r := by
      ext s ξ; simp [shL]
    rw [h]; exact shL.differentiableAt.comp t hv_t
  have hsh_r : DifferentiableAt ℝ (sharpOneForm (v t)) r := by
    have h : sharpOneForm (v t) = shL ∘ v t := by ext y ξ; simp [shL]
    rw [h]; exact shL.differentiableAt.comp r hv_r
  have hN_t : DifferentiableAt ℝ (fun s ↦ sveN P aSq ε s r) t := by
    have h : (fun s ↦ sveN P aSq ε s r) = fun s ↦ (P.sigma ^ 2 / (4 * ε ^ 2)) * aSq s r := by
      ext s; rw [sveN_apply]
    rw [h]; exact haSq_t.const_mul _
  have hN_r : DifferentiableAt ℝ (sveN P aSq ε t) r := by
    rw [sveN_def]; exact (haSq_r.differentiableAt (by norm_num)).const_mul _
  have hadd := eulerianFormDeriv_add (v := v)
    (ω₁ := fun s y ↦ sharpOneForm (v s) y)
    (ω₂ := fun s y ↦ sveN P aSq ε s y • spatialDiff (g s) y)
    hsh_t (hN_t.fun_smul hgt) hsh_r (hN_r.fun_smul hgr)
  rw [← hcongr2, ← hcongr1] at hadd
  rw [hadd, hwave, add_zero] at hred
  exact hred

/-- Remark 2.3: decoupled Kelvin–Noether circulation
theorem for the horizontal current $\hat{\mathbf{v}}\cdot d\mathbf{r}$. -/
theorem kelvinNoether_sve_current {P : ComParams} {v φ : ℝ → PlanarVec → PlanarVec}
    {aSq θ D ρ p : ℝ → PlanarVec → ℝ} {ε t₀ a b : ℝ} {I : Set ℝ} {γ : ℝ → PlanarVec}
    (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hsve : SatisfiesSveVariations P v aSq θ D ρ p ε I)
    (hv_reg : ContDiffOn ℝ 2 (Function.uncurry v) (I ×ˢ univ))
    (hρ_reg : ContDiffOn ℝ 2 (Function.uncurry ρ) (I ×ˢ univ))
    (hp_reg : ContDiff ℝ 1 (p t₀))
    (hflow : IsLagrangianFlow φ v I)
    (hφ_reg : ContDiffOn ℝ 2 (Function.uncurry φ) (I ×ˢ univ))
    (hγ : ContDiff ℝ 2 γ) (hclosed : γ a = γ b) :
    HasDerivAt
      (fun t ↦ loopCirculation (sharpOneForm (v t)) (fun s ↦ φ t (γ s)) a b)
      (-loopCirculation (fun y ↦ (1 / ρ t₀ y) • spatialDiff (p t₀) y)
        (fun s ↦ φ t₀ (γ s)) a b) t₀ := by
  let shL : PlanarVec →L[ℝ] (PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := PlanarVec) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp (innerSL ℝ)
  have hω_cd : ContDiffOn ℝ 1 (Function.uncurry (fun s y ↦ sharpOneForm (v s) y)) (I ×ˢ univ) := by
    have hsh_eq : Function.uncurry (fun s y ↦ sharpOneForm (v s) y) =
        fun q : ℝ × PlanarVec ↦ shL (v q.1 q.2) := by
      ext q ξ; simp [shL, Function.uncurry]
    rw [hsh_eq]
    exact (shL.contDiff (n := 1)).comp_contDiffOn (hv_reg.of_le (by norm_num))
  have hderiv := sve_loopCirculation_hasDerivAt (a := a) (b := b) hI ht₀ hω_cd hφ_reg hflow hγ
  have hcur : eulerianFormDeriv v (fun s y ↦ sharpOneForm (v s) y) t₀ = fun y ↦
      -((1 / ρ t₀ y) • spatialDiff (p t₀) y) +
        spatialDiff (fun z ↦ (1 / 2 : ℝ) * ‖v t₀ z‖ ^ 2) y := by
    ext y ξ
    rw [sve_current_eulerPoincare (r := y) hsve (by rwa [hI.interior_eq])
      (hρ_reg.contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ _⟩))]
  rw [hcur, loopCirculation_kelvin_simplify (loop := fun s ↦ φ t₀ (γ s)) (a := a) (b := b)
    (fun y ↦ ((satisfiesSveVariations_iff.mp hsve).2.2 t₀ ht₀ y).1)
    ((contDiffOn_slice ht₀ hρ_reg).of_le (by norm_num)) hp_reg
    ((contDiffOn_slice ht₀ hv_reg).of_le (by norm_num))
    (((contDiffOn_slice ht₀ hφ_reg).comp hγ).of_le (by norm_num)) (by simp [hclosed])] at hderiv
  exact hderiv

/-- Remark 2.4: advection of the weighted buoyancy gradient `1`-form $|a|^2 d\rho$. -/
theorem sve_weightedDensityGradient_convectedDeriv {P : ComParams}
    {v : ℝ → PlanarVec → PlanarVec} {aSq θ D ρ p : ℝ → PlanarVec → ℝ} {ε t : ℝ}
    {r : PlanarVec} {I : Set ℝ}
    (hsve : SatisfiesSveVariations P v aSq θ D ρ p ε I) (ht : t ∈ interior I)
    (hρ_reg : ContDiffAt ℝ 2 (Function.uncurry ρ) (t, r)) :
    eulerianFormDeriv v (fun s y ↦ aSq s y • spatialDiff (ρ s) y) t r = 0 := by
  have htI : t ∈ I := interior_subset ht
  have hamp := sve_amplitude_advection (r := r) hsve ht
  rcases satisfiesSveVariations_iff.mp hsve with ⟨_, hadv, hvar⟩
  rcases (satisfiesAdvectionLaws_iff.mp hadv) t htI r with ⟨hv_r, _, _, _, _, _, _, _, _⟩
  rcases hvar t htI r with ⟨_, _, haSq_r, _, _, _, _, haSq_t, _, _, _, _, _⟩
  rw [eulerianFormDeriv_smul_spatialDiff haSq_t (haSq_r.differentiableAt (by norm_num))
    hρ_reg hv_r, hamp, zero_smul, zero_add]
  have hmρ : materialDeriv v ρ t = 0 :=
    funext fun y ↦ ((satisfiesAdvectionLaws_iff.mp hadv) t htI y).2.2.2.2.2.2.2.2
  rw [hmρ]; ext ξ; simp [spatialDiff_apply]

/-- Universal identity for the material derivative of a planar Jacobian $J(f, g)$:
$\partial_t J(f, g) + \hat{\mathbf{v}}\cdot\nabla J(f, g) + (\nabla\cdot\hat{\mathbf{v}}) J(f, g)
= J(D_t f, g) + J(f, D_t g)$. -/
theorem materialDeriv_jacobian2D_eq {v : ℝ → PlanarVec → PlanarVec}
    {f g : ℝ → PlanarVec → ℝ} {t : ℝ} {r : PlanarVec}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t, r))
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (t, r))
    (hv : DifferentiableAt ℝ (v t) r) :
    materialDeriv v (fun s y ↦ jacobian2D (f s) (g s) y) t r +
        pointwiseDiv (v t) r * jacobian2D (f t) (g t) r =
      jacobian2D (materialDeriv v f t) (g t) r +
        jacobian2D (f t) (materialDeriv v g t) r := by
  have hcomm_f := deriv_fderiv_comm_of_contDiffAt hf
  have hcomm_g := deriv_fderiv_comm_of_contDiffAt hg
  have hft_cont := contDiffAt_slice hf
  have hgt_cont := contDiffAt_slice hg
  have hsymm_f := hft_cont.isSymmSndFDerivAt (by norm_num)
  have hsymm_g := hgt_cont.isSymmSndFDerivAt (by norm_num)
  have hDf_t : DifferentiableAt ℝ (fderiv ℝ (f t)) r :=
    (hft_cont.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDg_t : DifferentiableAt ℝ (fderiv ℝ (g t)) r :=
    (hgt_cont.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hm_partial : ∀ {u : ℝ → PlanarVec → ℝ},
      ContDiffAt ℝ 2 (Function.uncurry u) (t, r) → ∀ i : Fin 2,
      partialSpace i (materialDeriv v u t) r =
        partialSpace i (fun y ↦ partialTime u t y) r +
          fderiv ℝ (u t) r (fderiv ℝ (v t) r (planarBasis i)) +
          fderiv ℝ (fderiv ℝ (u t)) r (planarBasis i) (v t r) := fun {u} hu i ↦ by
    have hcomm := deriv_fderiv_comm_of_contDiffAt hu
    have hut := contDiffAt_slice hu
    have hDu : DifferentiableAt ℝ (fderiv ℝ (u t)) r :=
      (hut.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hi : (fun y ↦ ⟪v t y, gradient (u t) y⟫_ℝ) = fun y ↦ fderiv ℝ (u t) y (v t y) := by
      ext y; rw [real_inner_comm, inner_gradient_left]
    have hcon : DifferentiableAt ℝ (fun y ↦ ⟪v t y, gradient (u t) y⟫_ℝ) r :=
      hi ▸ (hDu.hasFDerivAt.clm_apply hv.hasFDerivAt).differentiableAt
    have hm : materialDeriv v u t = fun y ↦ partialTime u t y + ⟪v t y, gradient (u t) y⟫_ℝ := by
      ext y; rw [materialDeriv_apply]
    rw [partialSpace_def, hm, fderiv_fun_add hcomm.2.2.1 hcon]
    simp only [_root_.add_apply]
    have hcd : fderiv ℝ (fun y ↦ ⟪v t y, gradient (u t) y⟫_ℝ) r (planarBasis i) =
        fderiv ℝ (u t) r (fderiv ℝ (v t) r (planarBasis i)) +
          fderiv ℝ (fderiv ℝ (u t)) r (planarBasis i) (v t r) := by
      rw [hi, (hDu.hasFDerivAt.clm_apply hv.hasFDerivAt).fderiv]; simp
    rw [hcd, partialSpace_def]; ring
  have hd_s : ∀ {u : ℝ → PlanarVec → ℝ},
      ContDiffAt ℝ 2 (Function.uncurry u) (t, r) → ∀ i : Fin 2,
      DifferentiableAt ℝ (fun s ↦ partialSpace i (u s) r) t := fun {u} hu i ↦ by
    let ev : (PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousAlternatingMap.apply ℝ PlanarVec ℝ (fun _ ↦ planarBasis i)
    have heq : (fun s ↦ partialSpace i (u s) r) = ev ∘ fun s ↦ spatialDiff (u s) r := by
      ext s
      simp only [ev, ContinuousAlternatingMap.apply_apply, Function.comp_apply,
        partialSpace_def, spatialDiff_apply]
    rw [heq]
    exact ev.differentiableAt.comp t (deriv_fderiv_comm_of_contDiffAt hu).1
  have hd_comm : ∀ {u : ℝ → PlanarVec → ℝ},
      ContDiffAt ℝ 2 (Function.uncurry u) (t, r) → ∀ i : Fin 2,
      deriv (fun s ↦ partialSpace i (u s) r) t = partialSpace i (fun y ↦ partialTime u t y) r :=
    fun {u} hu i ↦ by
      have hc := deriv_fderiv_comm_of_contDiffAt hu
      have heq := congrArg (fun α : PlanarVec [⋀^Fin 1]→L[ℝ] ℝ ↦ α (fun _ ↦ planarBasis i))
        hc.2.2.2
      rw [partialTimeForm_apply hc.1 (planarBasis i)] at heq
      simp only [spatialDiff_apply] at heq
      have hpeq : (fun s ↦ partialSpace i (u s) r) =
          fun s ↦ fderiv ℝ (u s) r (planarBasis i) := by
        ext s; rw [partialSpace_def]
      rw [hpeq, partialSpace_def]
      exact heq
  have ht_J : partialTime (fun s y ↦ jacobian2D (f s) (g s) y) t r =
      (partialSpace 0 (fun y ↦ partialTime f t y) r * partialSpace 1 (g t) r +
        partialSpace 0 (f t) r * partialSpace 1 (fun y ↦ partialTime g t y) r) -
      (partialSpace 1 (fun y ↦ partialTime f t y) r * partialSpace 0 (g t) r +
        partialSpace 1 (f t) r * partialSpace 0 (fun y ↦ partialTime g t y) r) := by
    have hj_eq : (fun s ↦ jacobian2D (f s) (g s) r) = fun s ↦
        partialSpace 0 (f s) r * partialSpace 1 (g s) r -
          partialSpace 1 (f s) r * partialSpace 0 (g s) r := by
      ext s; exact jacobian2D_eq_partials (f s) (g s) r
    rw [partialTime_apply, hj_eq,
      deriv_fun_sub ((hd_s hf 0).fun_mul (hd_s hg 1)) ((hd_s hf 1).fun_mul (hd_s hg 0)),
      deriv_fun_mul (hd_s hf 0) (hd_s hg 1), deriv_fun_mul (hd_s hf 1) (hd_s hg 0),
      hd_comm hf 0, hd_comm hf 1, hd_comm hg 0, hd_comm hg 1]
  have hdf_y : ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ partialSpace i (f t) y) r := fun i ↦ by
    have heq : (fun y ↦ partialSpace i (f t) y) =
        (ContinuousLinearMap.apply ℝ ℝ (planarBasis i)) ∘ fderiv ℝ (f t) := by
      ext y; rw [Function.comp_apply, partialSpace_def]; rfl
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (planarBasis i)).differentiableAt.comp r hDf_t
  have hdg_y : ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ partialSpace i (g t) y) r := fun i ↦ by
    have heq : (fun y ↦ partialSpace i (g t) y) =
        (ContinuousLinearMap.apply ℝ ℝ (planarBasis i)) ∘ fderiv ℝ (g t) := by
      ext y; rw [Function.comp_apply, partialSpace_def]; rfl
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (planarBasis i)).differentiableAt.comp r hDg_t
  have hfd_J : ⟪v t r, gradient (fun y ↦ jacobian2D (f t) (g t) y) r⟫_ℝ =
      (fderiv ℝ (fderiv ℝ (f t)) r (v t r) (planarBasis 0) * partialSpace 1 (g t) r +
        partialSpace 0 (f t) r * fderiv ℝ (fderiv ℝ (g t)) r (v t r) (planarBasis 1)) -
      (fderiv ℝ (fderiv ℝ (f t)) r (v t r) (planarBasis 1) * partialSpace 0 (g t) r +
        partialSpace 1 (f t) r * fderiv ℝ (fderiv ℝ (g t)) r (v t r) (planarBasis 0)) := by
    rw [real_inner_comm, inner_gradient_left]
    have heq : (fun y ↦ jacobian2D (f t) (g t) y) = fun y ↦
        partialSpace 0 (f t) y * partialSpace 1 (g t) y -
          partialSpace 1 (f t) y * partialSpace 0 (g t) y := by
      ext y; exact jacobian2D_eq_partials (f t) (g t) y
    have hfd_p : ∀ {u : PlanarVec → ℝ}, DifferentiableAt ℝ (fderiv ℝ u) r → ∀ i : Fin 2,
        fderiv ℝ (fun y ↦ partialSpace i u y) r (v t r) =
          fderiv ℝ (fderiv ℝ u) r (v t r) (planarBasis i) := fun {u} hDu i ↦ by
      let ev : (PlanarVec →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (planarBasis i)
      have heq' : (fun y ↦ partialSpace i u y) = ev ∘ fderiv ℝ u := by
        ext y; rw [Function.comp_apply, partialSpace_def]; rfl
      rw [heq', (ev.hasFDerivAt.comp r hDu.hasFDerivAt).fderiv]; rfl
    rw [heq, fderiv_fun_sub ((hdf_y 0).fun_mul (hdg_y 1)) ((hdf_y 1).fun_mul (hdg_y 0)),
      fderiv_fun_mul (hdf_y 0) (hdg_y 1), fderiv_fun_mul (hdf_y 1) (hdg_y 0)]
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      hfd_p hDf_t, hfd_p hDg_t]
    ring
  have hv_exp : ∀ (L : PlanarVec →L[ℝ] ℝ) (j : Fin 2),
      L (fderiv ℝ (v t) r (planarBasis j)) =
        (fderiv ℝ (v t) r (EuclideanSpace.single j 1)) 0 * L (planarBasis 0) +
        (fderiv ℝ (v t) r (EuclideanSpace.single j 1)) 1 * L (planarBasis 1) := fun L j ↦ by
    have hw : fderiv ℝ (v t) r (planarBasis j) =
        (fderiv ℝ (v t) r (EuclideanSpace.single j 1)) 0 • planarBasis 0 +
        (fderiv ℝ (v t) r (EuclideanSpace.single j 1)) 1 • planarBasis 1 := by
      apply planarVec_ext <;> simp [planarBasis_def]
    conv_lhs => rw [hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [materialDeriv_apply, ht_J, hfd_J,
    jacobian2D_eq_partials (materialDeriv v f t) (g t) r,
    jacobian2D_eq_partials (f t) (materialDeriv v g t) r,
    hm_partial hf 0, hm_partial hf 1, hm_partial hg 0, hm_partial hg 1,
    pointwiseDiv_euclideanFinTwo_eq, jacobian2D_eq_partials (f t) (g t) r,
    hv_exp (fderiv ℝ (f t) r) 0, hv_exp (fderiv ℝ (f t) r) 1,
    hv_exp (fderiv ℝ (g t) r) 0, hv_exp (fderiv ℝ (g t) r) 1,
    ← partialSpace_def, ← partialSpace_def, ← partialSpace_def, ← partialSpace_def,
    hsymm_f.eq (v t r) (planarBasis 0), hsymm_f.eq (v t r) (planarBasis 1),
    hsymm_g.eq (v t r) (planarBasis 0), hsymm_g.eq (v t r) (planarBasis 1)]
  ring

/-- Remark 2.4: advection of the Jacobian $J(|a|^2, \rho)$, i.e.,
$\partial_t J(|a|^2, \rho) + \hat{\mathbf{v}}\cdot \nabla J(|a|^2, \rho) = 0$. -/
theorem sve_jacobian_amplitude_rho_advection {P : ComParams}
    {v : ℝ → PlanarVec → PlanarVec} {aSq θ D ρ p : ℝ → PlanarVec → ℝ} {ε t : ℝ}
    {r : PlanarVec} {I : Set ℝ}
    (hsve : SatisfiesSveVariations P v aSq θ D ρ p ε I) (ht : t ∈ interior I)
    (haSq_reg : ContDiffAt ℝ 2 (Function.uncurry aSq) (t, r))
    (hρ_reg : ContDiffAt ℝ 2 (Function.uncurry ρ) (t, r)) :
    materialDeriv v (fun s y ↦ jacobian2D (aSq s) (ρ s) y) t r = 0 := by
  have htI : t ∈ I := interior_subset ht
  have hadv := (satisfiesSveVariations_iff.mp hsve).2.1
  have hJ := materialDeriv_jacobian2D_eq haSq_reg hρ_reg
    ((satisfiesAdvectionLaws_iff.mp hadv) t htI r).1
  have hma : materialDeriv v aSq t = fun _ ↦ 0 :=
    funext fun z ↦ sve_amplitude_advection (r := z) hsve ht
  have hmρ : materialDeriv v ρ t = fun _ ↦ 0 :=
    funext fun y ↦ ((satisfiesAdvectionLaws_iff.mp hadv) t htI y).2.2.2.2.2.2.2.2
  rw [((satisfiesAdvectionLaws_iff.mp hadv) t htI r).2.2.2.2.2.2.1, zero_mul, add_zero, hma, hmρ,
    jacobian2D_const_left, jacobian2D_const_right, add_zero] at hJ
  exact hJ

/-- Remark 2.4: area-form coefficient of $d(|a|^2 d\rho)$ and
$d|a|^2 \wedge d\rho$ both equal $J(|a|^2, \rho)$. -/
theorem sve_areaFormCoeff_extDeriv_amplitude_rho {aSq ρ : PlanarVec → ℝ} {r : PlanarVec}
    (haSq : DifferentiableAt ℝ aSq r) (hρ : ContDiffAt ℝ 2 ρ r) :
    areaFormCoeff (extDeriv (fun y ↦ aSq y • spatialDiff ρ y)) r = jacobian2D aSq ρ r ∧
      areaFormCoeff (fun y ↦ wedge (spatialDiff aSq y) (spatialDiff ρ y)) r =
        jacobian2D aSq ρ r := by
  refine ⟨?_, areaFormCoeff_wedge_spatialDiff aSq ρ r⟩
  have heq : (fun y ↦ aSq y • spatialDiff ρ y) = aSq • spatialDiff ρ := rfl
  rw [areaFormCoeff_apply, heq, extDeriv_function_smul haSq (spatialDiff_differentiableAt hρ),
    extDeriv_spatialDiff_eq_zero hρ, smul_zero, zero_add, alternatizeUncurryFin_apply_pair]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, spatialDiff_apply, jacobian2D_eq_partials, partialSpace_def]

end Papers.arxiv_2202_04446
