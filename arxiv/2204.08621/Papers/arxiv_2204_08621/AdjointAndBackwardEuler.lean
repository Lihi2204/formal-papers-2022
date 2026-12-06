module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Baker, Hedi Xia, Yiwei Wang, Elena
   Cherkaev, Akil Narayan, Long Chen, Jack Xin, Andrea L. Bertozzi, Stanley J. Osher, Bao Wang,
   "Proximal Implicit ODE Solvers for Accelerating Learning Neural ODEs", arXiv:2204.08621v1,
   https://arxiv.org/abs/2204.08621. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic

/-!
# Neural ODE Adjoint Sensitivity and Proximal Backward Euler Formulations

Formalization under standard Lean axioms of Sections 1 and 2.1 of Baker et al.,
*Proximal Implicit ODE Solvers for Accelerating Learning Neural ODEs* (`arXiv:2204.08621v1`),
together with canonical bridges to `VariationalAnalysis.proximalOp`, `TauCeti.proximalMap`,
`backwardEulerTableau`, and `LinearMultistep.bdf1`.

## Main declarations

- **Neural ODEs & adjoint sensitivity** (`IsNeuralOdeSolution`, `isNeuralOdeSolution_def`,
  `isNeuralOdeSolution_iff`, `adjoint_sensitivity_fderiv_apply`, `adjoint_sensitivity_hasFDerivAt`,
  `adjoint_sensitivity_gradient`, `adjoint_sensitivity_gradient_eq`,
  `adjoint_sensitivity_gradient_eq_of_isNeuralOdeSolution`,
  `adjoint_sensitivity_intended_domain_witness`): defines Neural ODE solutions on a real
  Hilbert space, proves the continuous-time adjoint sensitivity integral formula for parameter
  gradients, and provides an explicit non-degenerate witness on `ℝ`.
- **Backward Euler & proximal backward Euler** (`IsBackwardEulerStep`, `isBackwardEulerStep_def`,
  `isBackwardEulerStep_iff`, `proxBackwardEulerObj`, `proxBackwardEulerObj_def`,
  `IsProxBackwardEulerStep`, `isProxBackwardEulerStep_def`, `isProxBackwardEulerStep_iff`,
  `hasGradientAt_proxBackwardEulerObj`, `isBackwardEulerStep_of_isProxBackwardEulerStep`,
  `isProxBackwardEulerStep_iff_isBackwardEulerStep_of_convexOn`,
  `convexOn_proxBackwardEulerObj_of_convexOn`,
  `mem_moreauYosidaResolvent_iff_isProxBackwardEulerStep`, `isProperPotential_coe_real`,
  `eq_proximalOp_of_isProxBackwardEulerStep_of_convexOn`,
  `eq_proximalMap_of_isProxBackwardEulerStep_of_convexOn`,
  `isBackwardEulerStep_iff_backwardEulerTableau`, `isBackwardEulerStep_iff_bdf1`): variational
  reformulation of the backward Euler update and canonical identifications with Moreau–Yosida
  resolvents, proximal operators, the implicit Euler Butcher tableau, and `BDF1`.

## Source correspondence

- `Eq. (1)` (`main_arxiv.tex:230`): `IsNeuralOdeSolution`
- `Eq. (2)`–`Eq. (3)` (`main_arxiv.tex:241–248`): `adjoint_sensitivity_fderiv_apply`,
  `adjoint_sensitivity_hasFDerivAt`, `adjoint_sensitivity_gradient`,
  `adjoint_sensitivity_gradient_eq`, `adjoint_sensitivity_gradient_eq_of_isNeuralOdeSolution`
- `Eq. (4)` (`main_arxiv.tex:468`): `IsBackwardEulerStep`,
  `isBackwardEulerStep_iff_backwardEulerTableau`, `isBackwardEulerStep_iff_bdf1`
- `Eq. (5)` (`main_arxiv.tex:474`): `proxBackwardEulerObj`,
  `IsProxBackwardEulerStep`, `isProxBackwardEulerStep_iff_isBackwardEulerStep_of_convexOn`,
  `mem_moreauYosidaResolvent_iff_isProxBackwardEulerStep`,
  `eq_proximalOp_of_isProxBackwardEulerStep_of_convexOn`,
  `eq_proximalMap_of_isProxBackwardEulerStep_of_convexOn`
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08621

open Filter Set Topology InnerProductSpace
open scoped RealInnerProductSpace NNReal

/-! ### Private Calculus & Convexity Helpers -/

section Helpers

private lemma hasGradientAt_add
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f g : H → ℝ} {f' g' x : H} (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun z ↦ f z + g z) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf.hasFDerivAt.add hg.hasFDerivAt

private lemma hasGradientAt_mul_norm_sq_sub
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (c : ℝ) (y z : H) :
    HasGradientAt (fun x : H ↦ c * ‖x - y‖ ^ 2) ((2 * c) • (z - y)) z := by
  have hsq : HasFDerivAt (fun x : H ↦ ‖x - y‖ ^ 2) (2 • innerSL ℝ (z - y)) z := by
    simpa using ((hasFDerivAt_id z).sub_const y).norm_sq
  have hder : c • (2 • innerSL ℝ (z - y)) = toDual ℝ H ((2 * c) • (z - y)) := by
    ext w
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      toDual_apply_apply, inner_smul_left, starRingEnd_apply, star_trivial, innerSL_apply_apply]
    ring
  rw [hasGradientAt_iff_hasFDerivAt, ← hder]; exact hsq.const_mul c

private lemma hasGradientAt_eq_zero_of_isMinOn_univ
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → ℝ} {g z : H} (hmin : IsMinOn Φ Set.univ z) (hg : HasGradientAt Φ g z) :
    g = 0 := by
  have hf : innerSL ℝ g = (0 : StrongDual ℝ H) :=
    (hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero hg.hasFDerivAt
  rw [← map_zero (innerSL ℝ (E := H))] at hf; exact innerSL_inj.mp hf

private lemma isMinOn_univ_iff_hasGradientAt_zero_of_convexOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → ℝ} {g z : H} (hconv : ConvexOn ℝ Set.univ Φ) (hg : HasGradientAt Φ g z) :
    IsMinOn Φ Set.univ z ↔ g = 0 := by
  refine ⟨fun hmin ↦ hasGradientAt_eq_zero_of_isMinOn_univ hmin hg, ?_⟩
  rintro rfl y -
  have hfd : HasFDerivAt Φ (0 : StrongDual ℝ H) z := by simpa using hg.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • (y - z)) (y - z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - z)).const_add z
  have hcomp : HasDerivAt (fun t : ℝ ↦ Φ (z + t • (y - z))) 0 0 := by
    have h0 : z + (0 : ℝ) • (y - z) = z := by simp
    have hfd' : HasFDerivAt Φ (0 : StrongDual ℝ H) (z + (0 : ℝ) • (y - z)) := by
      simpa [h0] using hfd
    simpa [Function.comp_def] using hfd'.comp_hasDerivAt 0 hline
  have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht ↦ ne_of_gt ht
  have htend : Tendsto (fun t : ℝ ↦ (Φ (z + t • (y - z)) - Φ z) / t) (𝓝[>] 0) (𝓝 0) :=
    ((hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left (nhdsWithin_mono 0 hsub)).congr fun t ↦ by
      simp [slope_def_field, div_eq_inv_mul]
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, (Φ (z + t • (y - z)) - Φ z) / t ≤ Φ y - Φ z := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : z + t • (y - z) = (1 - t) • z + t • y := by module
    have hcx : Φ (z + t • (y - z)) ≤ (1 - t) * Φ z + t * Φ y := by
      rw [hcomb]
      exact hconv.2 (Set.mem_univ z) (Set.mem_univ y) (by linarith [ht.2]) ht.1.le (by ring)
    rw [div_le_iff₀ ht.1]; nlinarith
  exact sub_nonneg.mp (le_of_tendsto_of_frequently htend hle.frequently)

private lemma inv_smul_add_neg_eq_zero_iff
    {H : Type*} [AddCommGroup H] [Module ℝ H] {s : ℝ} (hs : s ≠ 0) (u w : H) :
    (1 / s) • u + -w = 0 ↔ u = s • w := by
  rw [← sub_eq_add_neg, sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_smul, one_div_mul_cancel hs, one_smul]⟩
  calc u = (s * (1 / s)) • u := by simp [hs]
    _ = s • ((1 / s) • u) := (smul_smul s (1 / s) u).symm
    _ = s • w := by rw [h]

private lemma convexOn_quad_add
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a : ℝ} (ha : 0 ≤ a) (b : H) (c : ℝ) {F : H → ℝ} (hF : ConvexOn ℝ Set.univ F) :
    ConvexOn ℝ Set.univ (fun z : H ↦ a * ‖z‖ ^ 2 + inner ℝ b z + c + F z) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  have hFxy := hF.2 (Set.mem_univ x) (Set.mem_univ y) hu hv huv
  rw [smul_eq_mul, smul_eq_mul] at hFxy
  have hsq : ‖u • x + v • y‖ ^ 2 ≤ u * ‖x‖ ^ 2 + v * ‖y‖ ^ 2 := by
    have hnonneg : 0 ≤ u * v * ‖x - y‖ ^ 2 := mul_nonneg (mul_nonneg hu hv) (sq_nonneg _)
    have hid : u * ‖x‖ ^ 2 + v * ‖y‖ ^ 2 - ‖u • x + v • y‖ ^ 2 = u * v * ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg hu, Real.norm_of_nonneg hv, inner_smul_left, inner_smul_right,
        mul_pow, mul_pow, starRingEnd_apply, star_trivial]
      have hu2 : u ^ 2 = u - u * v := by nlinarith
      have hv2 : v ^ 2 = v - u * v := by nlinarith
      rw [hu2, hv2]; ring
    linarith
  have hmul : a * ‖u • x + v • y‖ ^ 2 ≤ u * (a * ‖x‖ ^ 2) + v * (a * ‖y‖ ^ 2) :=
    (mul_le_mul_of_nonneg_left hsq ha).trans_eq (by ring)
  have hinn : inner ℝ b (u • x + v • y) = u * inner ℝ b x + v * inner ℝ b y := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  have hc : c = u * c + v * c := by rw [← add_mul, huv, one_mul]
  rw [smul_eq_mul, smul_eq_mul]; linarith

private lemma continuous_fderiv_param {Θ H : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : H → ℝ → Θ → H) (h : ℝ → Θ → H) (θ₀ : Θ)
    (hh_c2 : ContDiff ℝ 2 (Function.uncurry h))
    (hf_c1 : ContDiff ℝ 1 (fun p : H × ℝ × Θ ↦ f p.1 p.2.1 p.2.2)) :
    Continuous (fun t : ℝ ↦ fderiv ℝ (fun θ ↦ f (h t θ₀) t θ) θ₀) := by
  let F : H × ℝ × Θ → H := fun p ↦ f p.1 p.2.1 p.2.2
  let j₃ : Θ →L[ℝ] H × ℝ × Θ :=
    (0 : Θ →L[ℝ] H).prod ((0 : Θ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Θ))
  have hF_diff : Differentiable ℝ F := hf_c1.differentiable one_ne_zero
  have hF_cont : Continuous (fderiv ℝ F) := (hf_c1.fderiv_right (m := 0) le_rfl).continuous
  have h_eq : (fun t : ℝ ↦ fderiv ℝ (fun θ ↦ f (h t θ₀) t θ) θ₀) =
      fun t : ℝ ↦ (fderiv ℝ F (h t θ₀, t, θ₀)).comp j₃ := by
    ext t w
    have hθ : HasFDerivAt (fun θ : Θ ↦ (h t θ₀, t, θ)) j₃ θ₀ :=
      (hasFDerivAt_const (h t θ₀) θ₀).prodMk ((hasFDerivAt_const t θ₀).prodMk (hasFDerivAt_id θ₀))
    have hcomp : HasFDerivAt (F ∘ fun θ : Θ ↦ (h t θ₀, t, θ))
        ((fderiv ℝ F (h t θ₀, t, θ₀)).comp j₃) θ₀ :=
      (hF_diff (h t θ₀, t, θ₀)).hasFDerivAt.comp θ₀ hθ
    change fderiv ℝ (F ∘ fun θ : Θ ↦ (h t θ₀, t, θ)) θ₀ w = _; rw [hcomp.fderiv]
  rw [h_eq]
  have h_path : Continuous (fun t : ℝ ↦ (h t θ₀, t, θ₀)) :=
    (hh_c2.continuous.comp (continuous_id.prodMk continuous_const)).prodMk
      (continuous_id.prodMk continuous_const)
  exact (ContinuousLinearMap.compL ℝ Θ (H × ℝ × Θ) H).flip j₃ |>.continuous.comp
    (hF_cont.comp h_path)

end Helpers

/-! ### Section 1: Neural ODEs and Adjoint Sensitivity (`Eqs. 1–3`) -/

section NeuralODE

/-- A trajectory `h : ℝ → H` solves the Neural ODE `dh/dt = f(h(t), t, θ)` on `[0, T]` with
initial condition `h(0) = h₀`. -/
@[nolint defsWithUnderscore]
def IsNeuralOdeSolution {H Θ : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : H → ℝ → Θ → H) (θ : Θ) (h₀ : H) (h : ℝ → H) (T : ℝ) : Prop :=
  h 0 = h₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivAt h (f (h t) t θ) t

/-- Definitional unfolding of `IsNeuralOdeSolution`. -/
theorem isNeuralOdeSolution_def {H Θ : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : H → ℝ → Θ → H) (θ : Θ) (h₀ : H) (h : ℝ → H) (T : ℝ) :
    IsNeuralOdeSolution f θ h₀ h T ↔
      h 0 = h₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivAt h (f (h t) t θ) t := by exact Iff.rfl

/-- Characterization of `IsNeuralOdeSolution`. -/
@[simp] theorem isNeuralOdeSolution_iff {H Θ : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : H → ℝ → Θ → H) (θ : Θ) (h₀ : H) (h : ℝ → H) (T : ℝ) :
    IsNeuralOdeSolution f θ h₀ h T ↔
      h 0 = h₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivAt h (f (h t) t θ) t := by exact Iff.rfl

/-- Directional derivative formula for the continuous-time Neural ODE adjoint sensitivity
method: for every parameter perturbation
`v : Θ`, `D_θ (loss (h T θ)) θ₀ v = ∫ t in 0..T, ⟪a t, D_θ (f (h t θ₀) t θ) θ₀ v⟫`. -/
theorem adjoint_sensitivity_fderiv_apply {Θ H : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ → Θ → H) (loss : H → ℝ) (h : ℝ → Θ → H) (a : ℝ → H)
    (h₀ : H) (θ₀ : Θ) (T : ℝ) (hT : 0 ≤ T) (hh0 : ∀ θ, h 0 θ = h₀)
    (hh_ode : ∀ t ∈ Set.Icc 0 T, ∀ θ, HasDerivAt (fun τ ↦ h τ θ) (f (h t θ) t θ) t)
    (hh_c2 : ContDiff ℝ 2 (Function.uncurry h))
    (hf_c1 : ContDiff ℝ 1 (fun p : H × ℝ × Θ ↦ f p.1 p.2.1 p.2.2))
    (hloss : DifferentiableAt ℝ loss (h T θ₀)) (haT : a T = gradient loss (h T θ₀))
    (ha_ode : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt a
        (-(ContinuousLinearMap.adjoint (fderiv ℝ (fun x ↦ f x t θ₀) (h t θ₀))) (a t)) t)
    (v : Θ) :
    fderiv ℝ (fun θ ↦ loss (h T θ)) θ₀ v =
      ∫ t in (0 : ℝ)..T, inner ℝ (a t) (fderiv ℝ (fun θ ↦ f (h t θ₀) t θ) θ₀ v) := by
  let U : ℝ × Θ → H := Function.uncurry h
  let F : H × ℝ × Θ → H := fun p ↦ f p.1 p.2.1 p.2.2
  let ι₁ : ℝ →L[ℝ] ℝ × Θ := ContinuousLinearMap.inl ℝ ℝ Θ
  let ι₂ : Θ →L[ℝ] ℝ × Θ := ContinuousLinearMap.inr ℝ ℝ Θ
  let j₁ : H →L[ℝ] H × ℝ × Θ := (ContinuousLinearMap.id ℝ H).prod 0
  let j₃ : Θ →L[ℝ] H × ℝ × Θ :=
    (0 : Θ →L[ℝ] H).prod ((0 : Θ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Θ))
  have hU_diff : Differentiable ℝ U := hh_c2.differentiable (by decide)
  have hDF_diff : Differentiable ℝ (fderiv ℝ U) :=
    (hh_c2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hF_diff : Differentiable ℝ F := hf_c1.differentiable one_ne_zero
  have h_in_t (t : ℝ) (θ : Θ) : HasFDerivAt (fun τ : ℝ ↦ (τ, θ)) ι₁ t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const θ t)
  have h_in_θ (t : ℝ) (θ : Θ) : HasFDerivAt (fun θ' : Θ ↦ (t, θ')) ι₂ θ :=
    (hasFDerivAt_const t θ).prodMk (hasFDerivAt_id θ)
  have h_hθ_fderiv (t : ℝ) (θ : Θ) :
      HasFDerivAt (fun θ' ↦ h t θ') ((fderiv ℝ U (t, θ)).comp ι₂) θ :=
    (hU_diff (t, θ)).hasFDerivAt.comp θ (h_in_θ t θ)
  have h_hθ_apply (t : ℝ) (θ : Θ) (w : Θ) :
      fderiv ℝ (fun θ' ↦ h t θ') θ w = fderiv ℝ U (t, θ) (0, w) := by
    rw [(h_hθ_fderiv t θ).fderiv]; rfl
  have h_ht_deriv (t : ℝ) (θ : Θ) :
      HasDerivAt (fun τ ↦ h τ θ) (fderiv ℝ U (t, θ) (1, 0)) t := by
    have hc := ((hU_diff (t, θ)).hasFDerivAt.comp t (h_in_t t θ)).hasDerivAt
    have hι : ι₁ 1 = ((1 : ℝ), (0 : Θ)) := rfl
    change HasDerivAt (fun τ ↦ h τ θ) (fderiv ℝ U (t, θ) (ι₁ 1)) t at hc; rwa [hι] at hc
  have h_U_t_eq (t : ℝ) (ht : t ∈ Set.Icc 0 T) (θ : Θ) :
      fderiv ℝ U (t, θ) (1, 0) = f (h t θ) t θ :=
    (h_ht_deriv t θ).unique (hh_ode t ht θ)
  let ψ : ℝ → H := fun τ ↦ fderiv ℝ (fun θ ↦ h τ θ) θ₀ v
  have hψ_deriv (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivAt ψ
        (fderiv ℝ (fun x ↦ f x t θ₀) (h t θ₀) (ψ t) +
          fderiv ℝ (fun θ ↦ f (h t θ₀) t θ) θ₀ v) t := by
    let ev0v : (ℝ × Θ →L[ℝ] H) →L[ℝ] H := ContinuousLinearMap.apply ℝ H (0, v)
    have h1 : HasDerivAt (fun τ ↦ fderiv ℝ U (τ, θ₀) (0, v))
        (fderiv ℝ (fderiv ℝ U) (t, θ₀) (1, 0) (0, v)) t := by
      have hdc := ((ev0v.hasFDerivAt.comp (t, θ₀)
        (hDF_diff (t, θ₀)).hasFDerivAt).comp t (h_in_t t θ₀)).hasDerivAt
      have hι : ι₁ 1 = ((1 : ℝ), (0 : Θ)) := rfl
      change HasDerivAt (fun τ ↦ fderiv ℝ U (τ, θ₀) (0, v))
        (fderiv ℝ (fderiv ℝ U) (t, θ₀) (ι₁ 1) (0, v)) t at hdc; rwa [hι] at hdc
    have h1' : HasDerivAt ψ (fderiv ℝ (fderiv ℝ U) (t, θ₀) (1, 0) (0, v)) t :=
      h1.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ h_hθ_apply τ θ₀ v)
    have hsymm :
        fderiv ℝ (fderiv ℝ U) (t, θ₀) (1, 0) (0, v) =
          fderiv ℝ (fderiv ℝ U) (t, θ₀) (0, v) (1, 0) :=
      (hh_c2.contDiffAt (x := (t, θ₀))).isSymmSndFDerivAt (by simp) (1, 0) (0, v)
    let ev10 : (ℝ × Θ →L[ℝ] H) →L[ℝ] H := ContinuousLinearMap.apply ℝ H (1, 0)
    have h2 : HasFDerivAt (fun θ ↦ fderiv ℝ U (t, θ) (1, 0))
        (ev10.comp ((fderiv ℝ (fderiv ℝ U) (t, θ₀)).comp ι₂)) θ₀ :=
      (ev10.hasFDerivAt.comp (t, θ₀) (hDF_diff (t, θ₀)).hasFDerivAt).comp θ₀ (h_in_θ t θ₀)
    let Lh : Θ →L[ℝ] H := fderiv ℝ (fun θ ↦ h t θ) θ₀
    have h3 : HasFDerivAt (fun θ ↦ f (h t θ) t θ)
        ((fderiv ℝ F (h t θ₀, t, θ₀)).comp
          (Lh.prod ((0 : Θ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Θ)))) θ₀ := by
      change HasFDerivAt (F ∘ fun θ ↦ (h t θ, t, θ)) _ θ₀
      exact (hF_diff (h t θ₀, t, θ₀)).hasFDerivAt.comp θ₀
        ((h_hθ_fderiv t θ₀).differentiableAt.hasFDerivAt.prodMk
          ((hasFDerivAt_const t θ₀).prodMk (hasFDerivAt_id θ₀)))
    have h23 := h2.unique ((funext (h_U_t_eq t ht)) ▸ h3)
    have h_ev : fderiv ℝ (fderiv ℝ U) (t, θ₀) (0, v) (1, 0) =
        fderiv ℝ F (h t θ₀, t, θ₀) (ψ t, 0, v) := by
      simpa [ev10, ι₂, Lh, ψ] using DFunLike.congr_fun h23 v
    have h_jx : HasFDerivAt (fun x ↦ f x t θ₀)
        ((fderiv ℝ F (h t θ₀, t, θ₀)).comp j₁) (h t θ₀) := by
      change HasFDerivAt (F ∘ fun x : H ↦ (x, t, θ₀)) _ (h t θ₀)
      exact (hF_diff (h t θ₀, t, θ₀)).hasFDerivAt.comp (h t θ₀)
        ((hasFDerivAt_id (h t θ₀)).prodMk
          ((hasFDerivAt_const t (h t θ₀)).prodMk (hasFDerivAt_const θ₀ (h t θ₀))))
    have h_jθ : HasFDerivAt (fun θ ↦ f (h t θ₀) t θ)
        ((fderiv ℝ F (h t θ₀, t, θ₀)).comp j₃) θ₀ := by
      change HasFDerivAt (F ∘ fun θ : Θ ↦ (h t θ₀, t, θ)) _ θ₀
      exact (hF_diff (h t θ₀, t, θ₀)).hasFDerivAt.comp θ₀
        ((hasFDerivAt_const (h t θ₀) θ₀).prodMk
          ((hasFDerivAt_const t θ₀).prodMk (hasFDerivAt_id θ₀)))
    have h_split : (ψ t, (0 : ℝ), v) = j₁ (ψ t) + j₃ v := by ext <;> simp [j₁, j₃]
    have h_rhs : fderiv ℝ F (h t θ₀, t, θ₀) (ψ t, 0, v) =
        fderiv ℝ (fun x ↦ f x t θ₀) (h t θ₀) (ψ t) +
          fderiv ℝ (fun θ ↦ f (h t θ₀) t θ) θ₀ v := by
      rw [h_split, map_add, h_jx.fderiv, h_jθ.fderiv]; rfl
    rwa [hsymm, h_ev, h_rhs] at h1'
  let φ : ℝ → ℝ := fun τ ↦ inner ℝ (a τ) (ψ τ)
  have hφ_deriv : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt φ (inner ℝ (a t) (fderiv ℝ (fun θ ↦ f (h t θ₀) t θ) θ₀ v)) t := by
    intro t ht; rw [Set.uIcc_of_le hT] at ht
    convert (ha_ode t ht).inner ℝ (hψ_deriv t ht) using 1
    rw [inner_add_right, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]; ring
  have ha_cont : ContinuousOn a (Set.Icc 0 T) :=
    fun t ht ↦ (ha_ode t ht).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable
      (fun t ↦ inner ℝ (a t) (fderiv ℝ (fun θ ↦ f (h t θ₀) t θ) θ₀ v))
      MeasureTheory.volume 0 T :=
    (ha_cont.inner
      (((continuous_fderiv_param f h θ₀ hh_c2 hf_c1).clm_apply
        continuous_const).continuousOn)).intervalIntegrable_of_Icc hT
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hint
  have hφ0 : φ 0 = 0 := by
    have hconst : (fun θ ↦ h 0 θ) = fun _ ↦ h₀ := funext hh0
    simp [φ, ψ, hconst]
  have hφT : φ T = fderiv ℝ (fun θ ↦ loss (h T θ)) θ₀ v := by
    have hcomp : HasFDerivAt (fun θ ↦ loss (h T θ))
        ((innerSL ℝ (gradient loss (h T θ₀))).comp (fderiv ℝ (fun θ ↦ h T θ) θ₀)) θ₀ :=
      hloss.hasGradientAt.hasFDerivAt.comp θ₀ (h_hθ_fderiv T θ₀).differentiableAt.hasFDerivAt
    rw [hcomp.fderiv]; simp [φ, ψ, haT]
  rw [hftc, hφT, hφ0, sub_zero]

section HilbertAdjoint

variable {Θ H : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Continuous-time Neural ODE adjoint sensitivity Fréchet derivative formula. -/
theorem adjoint_sensitivity_hasFDerivAt
    (f : H → ℝ → Θ → H) (loss : H → ℝ) (h : ℝ → Θ → H) (a : ℝ → H)
    (h₀ : H) (θ₀ : Θ) (T : ℝ) (hT : 0 ≤ T) (hh0 : ∀ θ, h 0 θ = h₀)
    (hh_ode : ∀ t ∈ Set.Icc 0 T, ∀ θ, HasDerivAt (fun τ ↦ h τ θ) (f (h t θ) t θ) t)
    (hh_c2 : ContDiff ℝ 2 (Function.uncurry h))
    (hf_c1 : ContDiff ℝ 1 (fun p : H × ℝ × Θ ↦ f p.1 p.2.1 p.2.2))
    (hloss : DifferentiableAt ℝ loss (h T θ₀)) (haT : a T = gradient loss (h T θ₀))
    (ha_ode : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt a
        (-(ContinuousLinearMap.adjoint (fderiv ℝ (fun x ↦ f x t θ₀) (h t θ₀))) (a t)) t) :
    HasFDerivAt (fun θ ↦ loss (h T θ))
      (innerSL ℝ
        (∫ t in (0 : ℝ)..T,
          (ContinuousLinearMap.adjoint (fderiv ℝ (fun θ ↦ f (h t θ₀) t θ) θ₀)) (a t)))
      θ₀ := by
  have hU_diff : Differentiable ℝ (Function.uncurry h) := hh_c2.differentiable (by decide)
  have h_hT_diff : DifferentiableAt ℝ (fun θ ↦ h T θ) θ₀ :=
    ((hU_diff (T, θ₀)).hasFDerivAt.comp θ₀
      ((hasFDerivAt_const T θ₀).prodMk (hasFDerivAt_id θ₀))).differentiableAt
  have h_comp : HasFDerivAt (fun θ ↦ loss (h T θ))
      ((innerSL ℝ (gradient loss (h T θ₀))).comp (fderiv ℝ (fun θ ↦ h T θ) θ₀)) θ₀ :=
    hloss.hasGradientAt.hasFDerivAt.comp θ₀ h_hT_diff.hasFDerivAt
  have ha_cont : ContinuousOn a (Set.Icc 0 T) :=
    fun t ht ↦ (ha_ode t ht).continuousAt.continuousWithinAt
  have hadj_cont : ContinuousOn
      (fun t : ℝ ↦ (ContinuousLinearMap.adjoint (fderiv ℝ (fun θ ↦ f (h t θ₀) t θ) θ₀)) (a t))
      (Set.Icc 0 T) :=
    (ContinuousLinearMap.adjoint.continuous.comp
      (continuous_fderiv_param f h θ₀ hh_c2 hf_c1)).continuousOn.clm_apply ha_cont
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (ContinuousLinearMap.adjoint (fderiv ℝ (fun θ ↦ f (h t θ₀) t θ) θ₀)) (a t))
      MeasureTheory.volume 0 T :=
    hadj_cont.intervalIntegrable_of_Icc hT
  convert h_comp using 1
  ext v
  have hcomm := (innerSL ℝ v).intervalIntegral_comp_comm hint
  rw [← h_comp.fderiv, adjoint_sensitivity_fderiv_apply f loss h a h₀ θ₀ T hT
    hh0 hh_ode hh_c2 hf_c1 hloss haT ha_ode v]
  change (∫ t in (0 : ℝ)..T, inner ℝ v _) = inner ℝ v _ at hcomm
  rw [innerSL_apply_apply, real_inner_comm v _, ← hcomm]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [real_inner_comm _ v, ContinuousLinearMap.adjoint_inner_left]

/-- Continuous-time Neural ODE adjoint sensitivity gradient theorem. -/
theorem adjoint_sensitivity_gradient
    (f : H → ℝ → Θ → H) (loss : H → ℝ) (h : ℝ → Θ → H) (a : ℝ → H)
    (h₀ : H) (θ₀ : Θ) (T : ℝ) (hT : 0 ≤ T) (hh0 : ∀ θ, h 0 θ = h₀)
    (hh_ode : ∀ t ∈ Set.Icc 0 T, ∀ θ, HasDerivAt (fun τ ↦ h τ θ) (f (h t θ) t θ) t)
    (hh_c2 : ContDiff ℝ 2 (Function.uncurry h))
    (hf_c1 : ContDiff ℝ 1 (fun p : H × ℝ × Θ ↦ f p.1 p.2.1 p.2.2))
    (hloss : DifferentiableAt ℝ loss (h T θ₀)) (haT : a T = gradient loss (h T θ₀))
    (ha_ode : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt a
        (-(ContinuousLinearMap.adjoint (fderiv ℝ (fun x ↦ f x t θ₀) (h t θ₀))) (a t)) t) :
    HasGradientAt (fun θ ↦ loss (h T θ))
      (∫ t in (0 : ℝ)..T,
        (ContinuousLinearMap.adjoint (fderiv ℝ (fun θ ↦ f (h t θ₀) t θ) θ₀)) (a t))
      θ₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact adjoint_sensitivity_hasFDerivAt f loss h a h₀ θ₀ T hT
    hh0 hh_ode hh_c2 hf_c1 hloss haT ha_ode

/-- Explicit `gradient` equality for the continuous-time Neural ODE adjoint sensitivity method. -/
theorem adjoint_sensitivity_gradient_eq
    (f : H → ℝ → Θ → H) (loss : H → ℝ) (h : ℝ → Θ → H) (a : ℝ → H)
    (h₀ : H) (θ₀ : Θ) (T : ℝ) (hT : 0 ≤ T) (hh0 : ∀ θ, h 0 θ = h₀)
    (hh_ode : ∀ t ∈ Set.Icc 0 T, ∀ θ, HasDerivAt (fun τ ↦ h τ θ) (f (h t θ) t θ) t)
    (hh_c2 : ContDiff ℝ 2 (Function.uncurry h))
    (hf_c1 : ContDiff ℝ 1 (fun p : H × ℝ × Θ ↦ f p.1 p.2.1 p.2.2))
    (hloss : DifferentiableAt ℝ loss (h T θ₀)) (haT : a T = gradient loss (h T θ₀))
    (ha_ode : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt a
        (-(ContinuousLinearMap.adjoint (fderiv ℝ (fun x ↦ f x t θ₀) (h t θ₀))) (a t)) t) :
    gradient (fun θ ↦ loss (h T θ)) θ₀ =
      ∫ t in (0 : ℝ)..T,
        (ContinuousLinearMap.adjoint (fderiv ℝ (fun θ ↦ f (h t θ₀) t θ) θ₀)) (a t) :=
  (adjoint_sensitivity_gradient f loss h a h₀ θ₀ T hT
    hh0 hh_ode hh_c2 hf_c1 hloss haT ha_ode).gradient

/-- Adjoint sensitivity `gradient` formula stated directly in terms of `IsNeuralOdeSolution`. -/
theorem adjoint_sensitivity_gradient_eq_of_isNeuralOdeSolution
    (f : H → ℝ → Θ → H) (loss : H → ℝ) (h : ℝ → Θ → H) (a : ℝ → H)
    (h₀ : H) (θ₀ : Θ) (T : ℝ) (hT : 0 ≤ T)
    (hh_sol : ∀ θ, IsNeuralOdeSolution f θ h₀ (fun τ ↦ h τ θ) T)
    (hh_c2 : ContDiff ℝ 2 (Function.uncurry h))
    (hf_c1 : ContDiff ℝ 1 (fun p : H × ℝ × Θ ↦ f p.1 p.2.1 p.2.2))
    (hloss : DifferentiableAt ℝ loss (h T θ₀)) (haT : a T = gradient loss (h T θ₀))
    (ha_ode : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt a
        (-(ContinuousLinearMap.adjoint (fderiv ℝ (fun x ↦ f x t θ₀) (h t θ₀))) (a t)) t) :
    gradient (fun θ ↦ loss (h T θ)) θ₀ =
      ∫ t in (0 : ℝ)..T,
        (ContinuousLinearMap.adjoint (fderiv ℝ (fun θ ↦ f (h t θ₀) t θ) θ₀)) (a t) :=
  adjoint_sensitivity_gradient_eq f loss h a h₀ θ₀ T hT
    (fun θ ↦ (hh_sol θ).1) (fun t ht θ ↦ (hh_sol θ).2 t ht)
    hh_c2 hf_c1 hloss haT ha_ode

end HilbertAdjoint

/-- Unconditional non-degenerate joint-hypothesis witness for `adjoint_sensitivity_gradient_eq`
on `H = ℝ, Θ = ℝ` with linear dynamics `f(x, t, θ) = θ x`, quadratic loss `loss(x) = x² / 2`,
initial state `h₀ = 1`, horizon `T = 1`, and parameter `θ₀ = 1`. -/
theorem adjoint_sensitivity_intended_domain_witness :
    let f : ℝ → ℝ → ℝ → ℝ := fun x _ θ ↦ θ * x
    let loss : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    let h : ℝ → ℝ → ℝ := fun t θ ↦ Real.exp (θ * t)
    let a : ℝ → ℝ := fun t ↦ Real.exp (2 - t)
    let h₀ : ℝ := 1
    let θ₀ : ℝ := 1
    let T : ℝ := 1
    (0 ≤ T) ∧ (∀ θ, h 0 θ = h₀) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ θ, HasDerivAt (fun τ ↦ h τ θ) (f (h t θ) t θ) t) ∧
      ContDiff ℝ 2 (Function.uncurry h) ∧
      ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) ∧
      DifferentiableAt ℝ loss (h T θ₀) ∧ a T = gradient loss (h T θ₀) ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivAt a
          (-(ContinuousLinearMap.adjoint (fderiv ℝ (fun x ↦ f x t θ₀) (h t θ₀))) (a t)) t) ∧
      gradient (fun θ ↦ loss (h T θ)) θ₀ = Real.exp 2 := by
  intro f loss h a h₀ θ₀ T
  have hh0 : ∀ θ, h 0 θ = h₀ := fun θ ↦ by simp [h, h₀]
  have hh_ode : ∀ t ∈ Set.Icc 0 T, ∀ θ, HasDerivAt (fun τ ↦ h τ θ) (f (h t θ) t θ) t := by
    intro t _ θ
    have hlin : HasDerivAt (fun τ : ℝ ↦ θ * τ) θ t := by
      simpa using (hasDerivAt_id t).const_mul θ
    have hexp : HasDerivAt (fun τ ↦ Real.exp (θ * τ)) (Real.exp (θ * t) * θ) t :=
      (Real.hasDerivAt_exp (θ * t)).comp t hlin
    simpa [h, mul_comm] using hexp
  have hh_c2 : ContDiff ℝ 2 (Function.uncurry h) :=
    Real.contDiff_exp.comp (contDiff_snd.mul contDiff_fst)
  have hf_c1 : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) :=
    contDiff_snd.snd.mul contDiff_fst
  have hloss_grad : HasGradientAt loss (h T θ₀) (h T θ₀) := by
    have hq := hasGradientAt_mul_norm_sq_sub (1 / 2 : ℝ) 0 (h T θ₀)
    have heq_fn : (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖x - 0‖ ^ 2) = loss := by
      ext x; simp [loss, Real.norm_eq_abs, sq_abs]
    have heq_g : (2 * (1 / 2 : ℝ)) • (h T θ₀ - 0) = h T θ₀ := by norm_num
    rwa [heq_fn, heq_g] at hq
  have hloss : DifferentiableAt ℝ loss (h T θ₀) := hloss_grad.differentiableAt
  have haT : a T = gradient loss (h T θ₀) := by rw [hloss_grad.gradient]; norm_num [a, h, T, θ₀]
  have ha_ode : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt a
        (-(ContinuousLinearMap.adjoint (fderiv ℝ (fun x ↦ f x t θ₀) (h t θ₀))) (a t)) t := by
    intro t _
    have hlin : HasDerivAt (fun τ : ℝ ↦ 2 - τ) (-1) t := (hasDerivAt_id t).const_sub (2 : ℝ)
    have hder : HasDerivAt a (-a t) t := by
      have hexp : HasDerivAt (fun τ ↦ Real.exp (2 - τ)) (Real.exp (2 - t) * (-1)) t :=
        (Real.hasDerivAt_exp (2 - t)).comp t hlin
      simpa [a] using hexp
    have hadj : (ContinuousLinearMap.adjoint (fderiv ℝ (fun x ↦ f x t θ₀) (h t θ₀))) (a t) =
        a t := by
      have hfn : (fun x : ℝ ↦ f x t θ₀) = id := by ext x; simp [f, θ₀]
      apply ext_inner_right ℝ; intro w
      rw [ContinuousLinearMap.adjoint_inner_left, hfn, fderiv_id]; simp
    rwa [hadj]
  refine ⟨zero_le_one, hh0, hh_ode, hh_c2, hf_c1, hloss, haT, ha_ode, ?_⟩
  rw [adjoint_sensitivity_gradient_eq f loss h a h₀ θ₀ T zero_le_one
    hh0 hh_ode hh_c2 hf_c1 hloss haT ha_ode]
  have hint_eq :
      (fun t : ℝ ↦
        (ContinuousLinearMap.adjoint (fderiv ℝ (fun θ ↦ f (h t θ₀) t θ) θ₀)) (a t)) =
        fun _ ↦ Real.exp 2 := by
    ext t
    have hfd : fderiv ℝ (fun θ ↦ f (h t θ₀) t θ) θ₀ =
        h t θ₀ • ContinuousLinearMap.id ℝ ℝ := by
      have h1 : HasFDerivAt (fun θ : ℝ ↦ h t θ₀ • θ) (h t θ₀ • ContinuousLinearMap.id ℝ ℝ) θ₀ :=
        (hasFDerivAt_id θ₀).const_smul (h t θ₀)
      simpa [f, smul_eq_mul, mul_comm] using h1.fderiv
    have hadj_val :
        (ContinuousLinearMap.adjoint (fderiv ℝ (fun θ ↦ f (h t θ₀) t θ) θ₀)) (a t) =
          a t * h t θ₀ := by
      apply ext_inner_right ℝ; intro w
      rw [ContinuousLinearMap.adjoint_inner_left, hfd]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial]
      ring
    rw [hadj_val]; simp only [a, h, θ₀, one_mul, ← Real.exp_add, sub_add_cancel]
  rw [hint_eq, intervalIntegral.integral_const]; simp [T]

end NeuralODE

/-! ### Section 2.1: Backward Euler & Proximal Backward Euler (`Eqs. 4–5`) -/

section BackwardEuler

/-- One step of the implicit backward Euler scheme `h_{k+1} = h_k + s • f(h_{k+1})`. -/
@[nolint defsWithUnderscore]
def IsBackwardEulerStep {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (f : H → H) (s : ℝ) (h_k h_next : H) : Prop :=
  h_next = h_k + s • f h_next

/-- Definitional unfolding of `IsBackwardEulerStep`. -/
theorem isBackwardEulerStep_def {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (f : H → H) (s : ℝ) (h_k h_next : H) :
    IsBackwardEulerStep f s h_k h_next ↔ h_next = h_k + s • f h_next := by exact Iff.rfl

/-- Characterization of `IsBackwardEulerStep`. -/
@[simp] theorem isBackwardEulerStep_iff {H : Type*} [AddCommMonoid H] [Module ℝ H]
    (f : H → H) (s : ℝ) (h_k h_next : H) :
    IsBackwardEulerStep f s h_k h_next ↔ h_next = h_k + s • f h_next := by exact Iff.rfl

/-- The proximal backward Euler variational objective
`G(z) = (1 / (2s)) ‖z - h_k‖² + F(z)`. -/
@[nolint defsWithUnderscore]
def proxBackwardEulerObj {H : Type*} [NormedAddCommGroup H]
    (F : H → ℝ) (s : ℝ) (h_k z : H) : ℝ :=
  (1 / (2 * s)) * ‖z - h_k‖ ^ 2 + F z

/-- Definitional unfolding of `proxBackwardEulerObj`. -/
theorem proxBackwardEulerObj_def {H : Type*} [NormedAddCommGroup H]
    (F : H → ℝ) (s : ℝ) (h_k z : H) :
    proxBackwardEulerObj F s h_k z = (1 / (2 * s)) * ‖z - h_k‖ ^ 2 + F z := by rfl

/-- One step of the proximal backward Euler scheme. -/
@[nolint defsWithUnderscore]
def IsProxBackwardEulerStep {H : Type*} [NormedAddCommGroup H]
    (F : H → ℝ) (s : ℝ) (h_k h_next : H) : Prop :=
  IsMinOn (proxBackwardEulerObj F s h_k) Set.univ h_next

/-- Definitional unfolding of `IsProxBackwardEulerStep`. -/
theorem isProxBackwardEulerStep_def {H : Type*} [NormedAddCommGroup H]
    (F : H → ℝ) (s : ℝ) (h_k h_next : H) :
    IsProxBackwardEulerStep F s h_k h_next ↔
      IsMinOn (proxBackwardEulerObj F s h_k) Set.univ h_next := by exact Iff.rfl

/-- Characterization of `IsProxBackwardEulerStep`. -/
@[simp] theorem isProxBackwardEulerStep_iff {H : Type*} [NormedAddCommGroup H]
    (F : H → ℝ) (s : ℝ) (h_k h_next : H) :
    IsProxBackwardEulerStep F s h_k h_next ↔
      IsMinOn (proxBackwardEulerObj F s h_k) Set.univ h_next := by exact Iff.rfl

/-- Gradient of the proximal backward Euler objective `proxBackwardEulerObj F s h_k`. -/
theorem hasGradientAt_proxBackwardEulerObj
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → ℝ} {s : ℝ} (hs : s ≠ 0) (h_k : H) {g z : H} (hg : HasGradientAt F g z) :
    HasGradientAt (proxBackwardEulerObj F s h_k) ((1 / s) • (z - h_k) + g) z := by
  have hq := hasGradientAt_mul_norm_sq_sub (1 / (2 * s)) h_k z
  have hcoeff : 2 * (1 / (2 * s)) = 1 / s := by field_simp
  rw [hcoeff] at hq; exact hasGradientAt_add hq hg

/-- Any global minimizer of `proxBackwardEulerObj F s h_k` with `∇F = -f` satisfies the implicit
backward Euler equation. -/
theorem isBackwardEulerStep_of_isProxBackwardEulerStep
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → ℝ} {f : H → H} {s : ℝ} (hs : s ≠ 0) {h_k h_next : H}
    (hg : HasGradientAt F (-f h_next) h_next)
    (hprox : IsProxBackwardEulerStep F s h_k h_next) :
    IsBackwardEulerStep f s h_k h_next :=
  eq_add_of_sub_eq' ((inv_smul_add_neg_eq_zero_iff hs (h_next - h_k) (f h_next)).mp
    (hasGradientAt_eq_zero_of_isMinOn_univ hprox (hasGradientAt_proxBackwardEulerObj hs h_k hg)))

/-- Equivalence between proximal backward Euler and implicit backward Euler when
`proxBackwardEulerObj F s h_k` is convex. -/
theorem isProxBackwardEulerStep_iff_isBackwardEulerStep_of_convexOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → ℝ} {f : H → H} {s : ℝ} (hs : 0 < s) {h_k h_next : H}
    (hconv : ConvexOn ℝ Set.univ (proxBackwardEulerObj F s h_k))
    (hf : ∀ z, HasGradientAt F (-f z) z) :
    IsProxBackwardEulerStep F s h_k h_next ↔ IsBackwardEulerStep f s h_k h_next := by
  rw [isProxBackwardEulerStep_iff, isMinOn_univ_iff_hasGradientAt_zero_of_convexOn hconv
    (hasGradientAt_proxBackwardEulerObj hs.ne' h_k (hf h_next)),
    inv_smul_add_neg_eq_zero_iff hs.ne' (h_next - h_k) (f h_next), isBackwardEulerStep_iff]
  exact ⟨eq_add_of_sub_eq', fun h ↦ sub_eq_iff_eq_add'.mpr h⟩

/-- Convexity of `proxBackwardEulerObj F s h_k` when `F` is convex and `0 < s`. -/
theorem convexOn_proxBackwardEulerObj_of_convexOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : H → ℝ} {s : ℝ} (hs : 0 < s) (h_k : H) (hF : ConvexOn ℝ Set.univ F) :
    ConvexOn ℝ Set.univ (proxBackwardEulerObj F s h_k) := by
  refine (convexOn_quad_add (a := 1 / (2 * s)) (by positivity)
    ((-(1 / s)) • h_k) ((1 / (2 * s)) * ‖h_k‖ ^ 2) hF).congr fun z _ ↦ ?_
  rw [proxBackwardEulerObj, norm_sub_sq_real]
  simp only [inner_smul_left, real_inner_comm z h_k, starRingEnd_apply, star_trivial]; ring

/-- Bridge between `TauCeti.moreauYosidaResolvent` and `IsProxBackwardEulerStep` for `0 < s`. -/
theorem mem_moreauYosidaResolvent_iff_isProxBackwardEulerStep
    {H : Type*} [NormedAddCommGroup H]
    (F : H → ℝ) {s : ℝ} (hs : 0 < s) (h_k h_next : H) :
    h_next ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (F z : EReal)) (⟨s, hs.le⟩ : ℝ≥0) h_k ↔
      IsProxBackwardEulerStep F s h_k h_next := by
  let τ : ℝ≥0 := ⟨s, hs.le⟩
  have hτ : (0 : ℝ≥0) < τ := hs
  have hmem := TauCeti.mem_moreauYosidaResolvent_iff_isMinOn
    (φ := fun z ↦ (F z : EReal)) (τ := τ) (x := h_k) (y := h_next)
  change h_next ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (F z : EReal)) τ h_k ↔ _
  rw [hmem, isMinOn_univ_iff, isProxBackwardEulerStep_iff, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  simp_rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (X := H) hτ,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  change F h_next + dist h_k h_next ^ 2 / (2 * s) ≤ F z + dist h_k z ^ 2 / (2 * s) ↔ _
  simp only [proxBackwardEulerObj, dist_eq_norm, norm_sub_rev]; ring_nf

/-- Every real-valued function `F : H → ℝ` on a nonempty type embeds into a proper extended-real
potential `z ↦ (F z : EReal)`. -/
theorem isProperPotential_coe_real {H : Type*} [Nonempty H] (F : H → ℝ) :
    VariationalAnalysis.IsProperPotential (fun z ↦ (F z : EReal)) := by
  obtain ⟨z₀⟩ := ‹Nonempty H›
  exact ⟨fun z ↦ EReal.coe_ne_bot (F z), ⟨z₀, EReal.coe_ne_top (F z₀)⟩⟩

private lemma epigraph_lsc_coe_real {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : H → ℝ} (hconv : ConvexOn ℝ Set.univ F) (hcont : Continuous F) :
    Convex ℝ {q : H × ℝ | ((F q.1 : EReal) ≤ q.2)} ∧
      LowerSemicontinuous (fun z ↦ (F z : EReal)) := by
  refine ⟨?_, (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous⟩
  convert hconv.convex_epigraph using 1; ext ⟨z, r⟩; simp [EReal.coe_le_coe_iff]

/-- Canonical characterization of `IsProxBackwardEulerStep` via `VariationalAnalysis.proximalOp`
for continuous convex potentials on a real Hilbert space (`0 < s`). -/
theorem eq_proximalOp_of_isProxBackwardEulerStep_of_convexOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → ℝ} (hconv : ConvexOn ℝ Set.univ F) (hcont : Continuous F)
    {s : ℝ} (hs : 0 < s) (h_k h_next : H) :
    IsProxBackwardEulerStep F s h_k h_next ↔
      h_next = VariationalAnalysis.proximalOp (fun z ↦ (F z : EReal)) (⟨s, hs.le⟩ : ℝ≥0) h_k := by
  let τ : ℝ≥0 := ⟨s, hs.le⟩
  have hτ : (0 : ℝ≥0) < τ := hs
  obtain ⟨hepi, hlsc⟩ := epigraph_lsc_coe_real hconv hcont
  change IsProxBackwardEulerStep F s h_k h_next ↔
    h_next = VariationalAnalysis.proximalOp (fun z ↦ (F z : EReal)) τ h_k
  rw [← mem_moreauYosidaResolvent_iff_isProxBackwardEulerStep F hs h_k h_next]
  exact (VariationalAnalysis.eq_proximalOp_iff_mem_moreauYosidaResolvent
    (isProperPotential_coe_real F) hepi hlsc hτ).symm

/-- Canonical characterization of `IsProxBackwardEulerStep` via `TauCeti.proximalMap` for
continuous convex potentials on a real Hilbert space (`0 < s`). -/
theorem eq_proximalMap_of_isProxBackwardEulerStep_of_convexOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → ℝ} (hconv : ConvexOn ℝ Set.univ F) (hcont : Continuous F)
    {s : ℝ} (hs : 0 < s) (h_k h_next : H) :
    IsProxBackwardEulerStep F s h_k h_next ↔
      h_next = TauCeti.proximalMap (fun z ↦ (F z : EReal)) (⟨s, hs.le⟩ : ℝ≥0) h_k := by
  let τ : ℝ≥0 := ⟨s, hs.le⟩
  have hτ : (0 : ℝ≥0) < τ := hs
  have hφ : TauCeti.IsProper (fun z ↦ (F z : EReal)) :=
    TauCeti.isProper_iff.2 ⟨(isProperPotential_coe_real F).1, (isProperPotential_coe_real F).2⟩
  obtain ⟨hepi, hlsc⟩ := epigraph_lsc_coe_real hconv hcont
  change IsProxBackwardEulerStep F s h_k h_next ↔
    h_next = TauCeti.proximalMap (fun z ↦ (F z : EReal)) τ h_k
  rw [← mem_moreauYosidaResolvent_iff_isProxBackwardEulerStep F hs h_k h_next]
  exact (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hepi hlsc hτ).symm

/-- Equivalence between `IsBackwardEulerStep` and the stage equation of the one-stage implicit
Runge–Kutta tableau `backwardEulerTableau`. -/
theorem isBackwardEulerStep_iff_backwardEulerTableau
    {H : Type*} [AddCommGroup H] [Module ℝ H]
    (f : H → H) (s : ℝ) (h_k h_next : H) :
    IsBackwardEulerStep f s h_k h_next ↔
      backwardEulerTableau.IsStageSolution f s h_k (fun _ ↦ h_next) := by
  rw [isBackwardEulerStep_iff, ButcherTableau.isStageSolution_iff_forall]
  simp only [Fin.forall_fin_one, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, backwardEulerTableau_matrix_apply, one_smul]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Equivalence between `IsBackwardEulerStep` and vanishing multistep defect of
`LinearMultistep.bdf1` along any trajectory passing through `y t = h_k` and `y (t + s) = h_next`. -/
theorem isBackwardEulerStep_iff_bdf1
    {H : Type*} [AddCommGroup H] [Module ℝ H]
    (f : H → H) (s : ℝ) (h_k h_next : H)
    {y : ℝ → H} {t : ℝ} (hy0 : y t = h_k) (hy1 : y (t + s) = h_next) :
    IsBackwardEulerStep f s h_k h_next ↔
      LinearMultistep.bdf1.multistepDefect y (fun τ ↦ f (y τ)) t s = 0 := by
  rw [isBackwardEulerStep_iff, LinearMultistep.multistepDefect_apply, Fin.sum_univ_two,
    show LinearMultistep.bdf1.alpha 0 = -1 from rfl,
    show LinearMultistep.bdf1.alpha 1 = 1 from rfl,
    show LinearMultistep.bdf1.beta 0 = 0 from rfl,
    show LinearMultistep.bdf1.beta 1 = 1 from rfl]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    zero_mul, one_mul, mul_one, add_zero, hy0, hy1,
    neg_smul, one_smul, mul_zero, zero_smul, sub_zero]
  rw [neg_add_eq_sub, sub_sub, add_comm, sub_eq_zero]

end BackwardEuler

end Papers.arxiv_2204_08621
