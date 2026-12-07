module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobo Ayensa-Jiménez, Mohamed H. Doweidar,
   Manuel Doblaré, Eamonn A. Gaffney, "Cell dynamics in microfluidic devices under heterogeneous
   chemotaxis and growth conditions: a mathematical study", arXiv:2210.14217,
   https://arxiv.org/abs/2210.14217v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Monotone.Defs
public import Papers.arxiv_2210_14217.Characteristics
public import Papers.arxiv_2210_14217.FastTransient
public import Papers.arxiv_2210_14217.LinearExpCases
public import Papers.arxiv_2210_14217.MicrofluidicLowO2
public import Papers.arxiv_2210_14217.Model
public import Papers.arxiv_2210_14217.OuterVerification

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Low-O₂ Outer PDE Verification and Boundary-Normalized Wavefront Speed

Formalization in Lean with standard Lean axioms verifying that the repaired low-O₂ gradient and
symmetric outer density profiles (`MicrofluidicLowO2.lean`) solve `IsOuterHyperbolicSol` via
`isOuterHyperbolicSol_charDensitySol`, together with the boundary-normalized low-O₂ gradient
configuration (`v(t, 0) = 0`, `v(t, 1) = ψ₂(t)`):
1. **Low-O₂ outer PDE verification**: `isOuterHyperbolicSol_lowO2GradProfile` and
   `isOuterHyperbolicSol_lowO2SymmProfile` prove that `lowO2GradProfile` and `lowO2SymmProfile`
   (with logistic denominator `β = m(v)`, repairing `equfin` L942/L968) satisfy
   `u_t + k (v_x u)_x = m(v) u (1 - u)` on their characteristic domains.
2. **Normalized gradient configuration (`v(t, 1) = ψ₂(t)`)**: `lowO2GradNormalizedAmp`,
   `outerHyperbolicSol_zero_eq_outerSinhSol`, `lowO2GradNormalizedFront`,
   `lowO2GradNormalizedFrontSpeed`, `hasDerivAt_lowO2GradNormalizedFront`, and the `λ`-reversal
   theorems `strictAntiOn_lowO2GradNormalizedFrontSpeed_lam_zero` and
   `eventually_lt_lowO2GradNormalizedFrontSpeed_nhds_zero` showing that under fixed right boundary
   concentration `v(t, 1) = ψ₂(t)` (L922, L1019), the low-O₂ wavefront speed strictly decreases
   with chemoattractant uptake `λ` at `t = 0` and on small positive times.

## Source correspondence

* `template_v1.2.tex`: Section 3.1.2 (`eq:governing_dimensionless_4a`
  –`eq:governing_dimensionless_4b`, L922, `vout3`, `equfin`, `vout4`) and Section 4 (L1019–L1021).

## Formalization notes

1. Verifies `IsOuterHyperbolicSol` for the exact `q = m(v)` denominator in `lowO2GradProfile` and
   `lowO2SymmProfile` (`equfin` L942/L968 erroneously writes `q = K`).
2. Under the stated boundary condition `v(t, 1) = ψ₂(t)` (L922, L1019), `ψ(t) = ψ₂(t) / sinh(√λ)`
   so `dx*/dt|_{t=0} = k √λ ψ₂(0) / sinh(√λ)` strictly decreases with `λ`
   (`strictAntiOn_lowO2GradNormalizedFrontSpeed_lam_zero`), reversing L1021's "always speeds up".
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2210_14217

private lemma contDiff_calT_one {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    ContDiff ℝ 1 (calT ψ) :=
  contDiff_one_iff_deriv.mpr
    ⟨fun τ ↦ (hasDerivAt_calT_of_continuous hψ τ).differentiableAt, by
      rw [show deriv (calT ψ) = ψ from
        funext fun τ ↦ (hasDerivAt_calT_of_continuous hψ τ).deriv]
      exact hψ⟩

private lemma hasDerivAt_sinh_sqrt_mul (lam x : ℝ) :
    HasDerivAt (fun z ↦ Real.sinh (Real.sqrt lam * z))
      (Real.sqrt lam * Real.cosh (Real.sqrt lam * x)) x := by
  have h1 : HasDerivAt (fun z : ℝ ↦ Real.sqrt lam * z) (Real.sqrt lam) x := by
    simpa using (hasDerivAt_id' x).const_mul (Real.sqrt lam)
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sinh (Real.sqrt lam * x)).comp x h1

private lemma hasDerivAt_cosh_sqrt_mul (lam x : ℝ) :
    HasDerivAt (fun z ↦ Real.cosh (Real.sqrt lam * z))
      (Real.sqrt lam * Real.sinh (Real.sqrt lam * x)) x := by
  have h1 : HasDerivAt (fun z : ℝ ↦ Real.sqrt lam * z) (Real.sqrt lam) x := by
    simpa using (hasDerivAt_id' x).const_mul (Real.sqrt lam)
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_cosh (Real.sqrt lam * x)).comp x h1

/-! ### 1. Outer hyperbolic PDE verification for `lowO2GradProfile` -/

section LowO2GradVerification

/-- Exact outer hyperbolic PDE verification (`IsOuterHyperbolicSol`) for `lowO2GradProfile`
(`eq:governing_dimensionless_4a`, `u_t + k (v_x u)_x = m(v) u (1 - u)` with `q = m(v)`). -/
theorem isOuterHyperbolicSol_lowO2GradProfile {lam : ℝ} (hlam : 0 < lam) (k : ℝ)
    {m u₀ ψ : ℝ → ℝ} (hm : ContDiff ℝ 1 m) (hψ : ContDiff ℝ 1 ψ)
    {I_t Ω_x : Set ℝ}
    (hu₀ : ∀ t ∈ I_t, ∀ x ∈ Ω_x, DifferentiableAt ℝ u₀ (lowO2GradG k lam ψ t x))
    (hnumG : ∀ t ∈ I_t, ∀ x ∈ Ω_x,
      0 < 1 - Real.exp (-x * Real.sqrt lam) * lowO2GradS k lam ψ t)
    (hdenG : ∀ t ∈ I_t, ∀ x ∈ Ω_x,
      0 < Real.exp (-x * Real.sqrt lam) + lowO2GradS k lam ψ t)
    (hcos : ∀ t ∈ I_t, ∀ η ∈ uIcc (0 : ℝ) t, Real.cos (k * lam * calT ψ η / 2) ≠ 0)
    (hnum : ∀ t ∈ I_t, ∀ x ∈ Ω_x, ∀ η ∈ uIcc (0 : ℝ) t,
      0 < 1 + Real.exp (-(lowO2GradG k lam ψ t x) * Real.sqrt lam) * lowO2GradS k lam ψ η)
    (hden : ∀ t ∈ I_t, ∀ x ∈ Ω_x, ∀ η ∈ uIcc (0 : ℝ) t,
      0 < Real.exp (-(lowO2GradG k lam ψ t x) * Real.sqrt lam) - lowO2GradS k lam ψ η)
    (hden_u : ∀ t ∈ I_t, ∀ x ∈ Ω_x,
      1 + u₀ (lowO2GradG k lam ψ t x) * ∫ η in (0 : ℝ)..t,
        m (outerSinhSol lam ψ η (lowO2GradF k lam ψ η (lowO2GradG k lam ψ t x))) *
          Real.exp (∫ ξ in (0 : ℝ)..η, lowO2GradK m k lam ψ ξ
            (lowO2GradF k lam ψ ξ (lowO2GradG k lam ψ t x))) ≠ 0) :
    IsOuterHyperbolicSol (fun t x ↦ lowO2GradChemoSpace k lam x * ψ t)
      (fun t x ↦ m (outerSinhSol lam ψ t x)) I_t Ω_x (lowO2GradProfile k lam m u₀ ψ) := by
  let α : ℝ → ℝ → ℝ := fun t x ↦ lowO2GradChemoSpace k lam x * ψ t
  let β : ℝ → ℝ → ℝ := fun t x ↦ m (outerSinhSol lam ψ t x)
  let F : ℝ → ℝ → ℝ := lowO2GradF k lam ψ
  let G : ℝ → ℝ → ℝ := lowO2GradG k lam ψ
  let H : ℝ → ℝ → ℝ := fun η s ↦ k * lam * outerSinhSol lam ψ η (F η s)
  let arg : ℝ × ℝ → ℝ := fun a ↦ k * lam * calT ψ a.1 / 2
  let V : Set (ℝ × ℝ) := {a : ℝ × ℝ | Real.cos (arg a) ≠ 0}
  let U : Set (ℝ × ℝ) := {a : ℝ × ℝ |
    0 < 1 + Real.exp (-a.2 * Real.sqrt lam) * lowO2GradS k lam ψ a.1 ∧
      0 < Real.exp (-a.2 * Real.sqrt lam) - lowO2GradS k lam ψ a.1 ∧
      Real.cos (arg a) ≠ 0}
  have hcalT_cd : ContDiff ℝ 1 (calT ψ) := contDiff_calT_one hψ.continuous
  have harg_cd : ContDiff ℝ 1 arg := (contDiff_const.mul (hcalT_cd.comp contDiff_fst)).div_const 2
  have hcos_cont : Continuous (fun a : ℝ × ℝ ↦ Real.cos (arg a)) :=
    Real.continuous_cos.comp harg_cd.continuous
  have hV_open : IsOpen V := isOpen_ne.preimage hcos_cont
  have hS_rew : (fun a : ℝ × ℝ ↦ lowO2GradS k lam ψ a.1) =
      fun a : ℝ × ℝ ↦ Real.sin (arg a) / Real.cos (arg a) := by
    ext a; simp only [lowO2GradS_apply, arg, Real.tan_eq_sin_div_cos]
  have hS_cd_V : ContDiffOn ℝ 1 (fun a : ℝ × ℝ ↦ lowO2GradS k lam ψ a.1) V := by
    rw [hS_rew]
    exact (Real.contDiff_sin.comp harg_cd).contDiffOn.div
      (Real.contDiff_cos.comp harg_cd).contDiffOn fun a ha ↦ ha
  let g₁ : ℝ × ℝ → ℝ := fun a ↦ 1 + Real.exp (-a.2 * Real.sqrt lam) * lowO2GradS k lam ψ a.1
  let g₂ : ℝ × ℝ → ℝ := fun a ↦ Real.exp (-a.2 * Real.sqrt lam) - lowO2GradS k lam ψ a.1
  have hexp_cd : ContDiff ℝ 1 (fun a : ℝ × ℝ ↦ Real.exp (-a.2 * Real.sqrt lam)) :=
    Real.contDiff_exp.comp (contDiff_snd.neg.mul contDiff_const)
  have hg₁_cd_V : ContDiffOn ℝ 1 g₁ V :=
    contDiffOn_const.add (hexp_cd.contDiffOn.mul hS_cd_V)
  have hg₂_cd_V : ContDiffOn ℝ 1 g₂ V :=
    hexp_cd.contDiffOn.sub hS_cd_V
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro a ha
    have h1_ev : ∀ᶠ p in 𝓝 a, 0 < g₁ p :=
      (hg₁_cd_V.continuousOn.continuousAt (hV_open.mem_nhds ha.2.2)).eventually
        (isOpen_Ioi.mem_nhds ha.1)
    have h2_ev : ∀ᶠ p in 𝓝 a, 0 < g₂ p :=
      (hg₂_cd_V.continuousOn.continuousAt (hV_open.mem_nhds ha.2.2)).eventually
        (isOpen_Ioi.mem_nhds ha.2.1)
    have hV_ev : ∀ᶠ p in 𝓝 a, p ∈ V := hV_open.mem_nhds ha.2.2
    filter_upwards [h1_ev, h2_ev, hV_ev] with p hp1 hp2 hpV
    exact ⟨hp1, hp2, hpV⟩
  have hUV : U ⊆ V := fun _ ha ↦ ha.2.2
  have hF_cd : ContDiffOn ℝ 1 (fun a : ℝ × ℝ ↦ F a.1 a.2) U := by
    have hrat : ContDiffOn ℝ 1 (fun a : ℝ × ℝ ↦ g₁ a / g₂ a) U :=
      (hg₁_cd_V.mono hUV).div (hg₂_cd_V.mono hUV) fun a ha ↦ ha.2.1.ne'
    have hlog : ContDiffOn ℝ 1 (fun a : ℝ × ℝ ↦ Real.log (g₁ a / g₂ a)) U :=
      hrat.log fun a ha ↦ (div_pos ha.1 ha.2.1).ne'
    simpa [F, lowO2GradF_apply, g₁, g₂] using contDiffOn_const.mul hlog
  have hsinh_cd : ContDiffOn ℝ 1 (fun a : ℝ × ℝ ↦ outerSinhSol lam ψ a.1 (F a.1 a.2)) U := by
    have hψ_cd : ContDiffOn ℝ 1 (fun a : ℝ × ℝ ↦ ψ a.1) U := (hψ.comp contDiff_fst).contDiffOn
    have hsh : ContDiffOn ℝ 1 (fun a : ℝ × ℝ ↦ Real.sinh (Real.sqrt lam * F a.1 a.2)) U :=
      Real.contDiff_sinh.comp_contDiffOn (contDiffOn_const.mul hF_cd)
    simpa only [outerSinhSol_apply] using hψ_cd.mul hsh
  have hq_cd : ContDiffOn ℝ 1 (fun a : ℝ × ℝ ↦ β a.1 (F a.1 a.2)) U :=
    hm.comp_contDiffOn hsinh_cd
  have hp_cd : ContDiffOn ℝ 1 (fun a : ℝ × ℝ ↦ β a.1 (F a.1 a.2) - H a.1 a.2) U :=
    hq_cd.sub (contDiffOn_const.mul hsinh_cd)
  have hseg : ∀ t ∈ I_t, ∀ x ∈ Ω_x, ∀ η ∈ uIcc (0 : ℝ) t, (η, G t x) ∈ U :=
    fun t ht x hx η hη ↦ ⟨hnum t ht x hx η hη, hden t ht x hx η hη, hcos t ht η hη⟩
  have hprof_eq : (fun t x ↦ charDensitySol (u₀ (G t x))
      (fun η ↦ β η (F η (G t x)) - H η (G t x))
      (fun η ↦ β η (F η (G t x))) t) = lowO2GradProfile k lam m u₀ ψ := by
    ext t x
    simpa only [F, G, H, β, ← lowO2GradK_apply] using
      lowO2GradProfile_eq_charDensitySol k lam m u₀ ψ t x
  have hden_u' : ∀ t ∈ I_t, ∀ x ∈ Ω_x,
      1 + u₀ (G t x) * ∫ η in (0 : ℝ)..t, β η (F η (G t x)) *
        Real.exp (∫ ξ in (0 : ℝ)..η, (β ξ (F ξ (G t x)) - H ξ (G t x))) ≠ 0 := by
    intro t ht x hx
    simpa only [F, G, H, β, ← lowO2GradK_apply] using hden_u t ht x hx
  rw [← hprof_eq]
  refine isOuterHyperbolicSol_charDensitySol (F := F) (G := G) (H := H) (u₀ := u₀)
    hU_open hp_cd hq_cd hseg ?_ ?_ ?_ ?_ ?_ ?_ hu₀ hden_u'
  · exact fun t ht x hx ↦ lowO2GradF_lowO2GradG hlam k ψ (hnumG t ht x hx) (hdenG t ht x hx)
  · intro t ht x hx
    have hts : (t, G t x) ∈ U := hseg t ht x hx t right_mem_uIcc
    have hev : ∀ᶠ τ in 𝓝 t, (τ, G t x) ∈ U :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (hU_open.mem_nhds hts)
    filter_upwards [hev] with τ hτ
    exact lowO2GradG_lowO2GradF hlam k ψ hτ.1 hτ.2.1
  · intro t ht x hx
    have hT' := hasDerivAt_calT_of_continuous hψ.continuous t
    have hts : (t, G t x) ∈ U := hseg t ht x hx t right_mem_uIcc
    have hd := hasDerivAt_lowO2GradF_time hlam k hT' hts.2.2 hts.1 hts.2.1
    simpa only [F, G, α, lowO2GradF_lowO2GradG hlam k ψ (hnumG t ht x hx) (hdenG t ht x hx)]
      using hd
  · intro t ht x hx
    let r₁ : ℝ × ℝ → ℝ := fun p ↦ 1 - Real.exp (-p.2 * Real.sqrt lam) * lowO2GradS k lam ψ p.1
    let r₂ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-p.2 * Real.sqrt lam) + lowO2GradS k lam ψ p.1
    have htxV : (t, x) ∈ V := hcos t ht t right_mem_uIcc
    have hS_at : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ lowO2GradS k lam ψ p.1) (t, x) :=
      (hS_cd_V (t, x) htxV).differentiableWithinAt one_ne_zero |>.differentiableAt
        (hV_open.mem_nhds htxV)
    have hexp_at : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Real.exp (-p.2 * Real.sqrt lam)) (t, x) :=
      (hexp_cd.differentiable one_ne_zero) (t, x)
    have hr₁_at : DifferentiableAt ℝ r₁ (t, x) :=
      (differentiableAt_const (1 : ℝ)).fun_sub (hexp_at.fun_mul hS_at)
    have hr₂_at : DifferentiableAt ℝ r₂ (t, x) := hexp_at.fun_add hS_at
    have hr₂_ne : r₂ (t, x) ≠ 0 := (hdenG t ht x hx).ne'
    have hinv_at : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (r₂ p)⁻¹) (t, x) :=
      ((hasDerivAt_inv hr₂_ne).comp_hasFDerivAt (t, x) hr₂_at.hasFDerivAt).differentiableAt
    have hq_div : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ r₁ p / r₂ p) (t, x) := by
      simpa only [div_eq_mul_inv] using hr₁_at.fun_mul hinv_at
    have hq_ne : r₁ (t, x) / r₂ (t, x) ≠ 0 :=
      (div_pos (hnumG t ht x hx) (hdenG t ht x hx)).ne'
    have hlog_at : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Real.log (r₁ p / r₂ p)) (t, x) :=
      hq_div.log hq_ne
    simpa only [Function.uncurry_def, G,
      lowO2GradG_apply] using hlog_at.const_mul (1 / Real.sqrt lam)
  · intro t _ x _
    have hd := ((hasDerivAt_cosh_sqrt_mul lam x).const_mul (k * Real.sqrt lam)).mul_const (ψ t)
    simpa only [α, lowO2GradChemoSpace_apply] using hd.differentiableAt
  · intro t ht x hx
    dsimp only [H, α, F, G]
    rw [lowO2GradF_lowO2GradG hlam k ψ (hnumG t ht x hx) (hdenG t ht x hx),
      deriv_lowO2GradChemo_eq hlam.le k ψ t x]

end LowO2GradVerification

/-! ### 2. Outer hyperbolic PDE verification for `lowO2SymmProfile` -/

section LowO2SymmVerification

/-- Spatial derivative of `lowO2SymmChemoSpace k lam * ψ η` equals
`k * lam * outerCoshSol lam ψ η X`. -/
theorem deriv_lowO2SymmChemo_eq {lam : ℝ} (hlam : 0 ≤ lam) (k : ℝ) (ψ : ℝ → ℝ) (η X : ℝ) :
    deriv (fun z ↦ lowO2SymmChemoSpace k lam z * ψ η) X =
      k * lam * outerCoshSol lam ψ η X := by
  have hd : HasDerivAt (fun z ↦ lowO2SymmChemoSpace k lam z * ψ η)
      (k * Real.sqrt lam * (Real.sqrt lam * Real.cosh (Real.sqrt lam * X)) * ψ η) X := by
    simpa [lowO2SymmChemoSpace_apply] using
      (((hasDerivAt_sinh_sqrt_mul lam X).const_mul (k * Real.sqrt lam)).mul_const (ψ η))
  rw [hd.deriv, outerCoshSol_apply]
  have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam
  calc k * Real.sqrt lam * (Real.sqrt lam * Real.cosh (Real.sqrt lam * X)) * ψ η
      = k * (Real.sqrt lam * Real.sqrt lam) * ψ η * Real.cosh (Real.sqrt lam * X) := by ring
    _ = k * lam * (ψ η * Real.cosh (Real.sqrt lam * X)) := by rw [hsq]; ring

/-- Exact outer hyperbolic PDE verification (`IsOuterHyperbolicSol`) for `lowO2SymmProfile`
(`eq:governing_dimensionless_4a`, `u_t + k (v_x u)_x = m(v) u (1 - u)` with `q = m(v)`). -/
theorem isOuterHyperbolicSol_lowO2SymmProfile {lam : ℝ} (hlam : 0 < lam) (k : ℝ)
    {m u₀ ψ : ℝ → ℝ} (hm : ContDiff ℝ 1 m) (hψ : ContDiff ℝ 1 ψ)
    {I_t Ω_x : Set ℝ}
    (hu₀ : ∀ t ∈ I_t, ∀ x ∈ Ω_x, DifferentiableAt ℝ u₀ (lowO2SymmG k lam ψ t x))
    (hdomG : ∀ t ∈ I_t, ∀ x ∈ Ω_x,
      |Real.exp (-k * lam * calT ψ t) * Real.tanh (x * Real.sqrt lam / 2)| < 1)
    (hdom : ∀ t ∈ I_t, ∀ x ∈ Ω_x, ∀ η ∈ uIcc (0 : ℝ) t,
      |Real.exp (k * lam * calT ψ η) *
        Real.tanh (lowO2SymmG k lam ψ t x * Real.sqrt lam / 2)| < 1)
    (hden_u : ∀ t ∈ I_t, ∀ x ∈ Ω_x,
      1 + u₀ (lowO2SymmG k lam ψ t x) * ∫ η in (0 : ℝ)..t,
        m (outerCoshSol lam ψ η (lowO2SymmF k lam ψ η (lowO2SymmG k lam ψ t x))) *
          Real.exp (∫ ξ in (0 : ℝ)..η, lowO2SymmK m k lam ψ ξ
            (lowO2SymmF k lam ψ ξ (lowO2SymmG k lam ψ t x))) ≠ 0) :
    IsOuterHyperbolicSol (fun t x ↦ lowO2SymmChemoSpace k lam x * ψ t)
      (fun t x ↦ m (outerCoshSol lam ψ t x)) I_t Ω_x (lowO2SymmProfile k lam m u₀ ψ) := by
  let α : ℝ → ℝ → ℝ := fun t x ↦ lowO2SymmChemoSpace k lam x * ψ t
  let β : ℝ → ℝ → ℝ := fun t x ↦ m (outerCoshSol lam ψ t x)
  let F : ℝ → ℝ → ℝ := lowO2SymmF k lam ψ
  let G : ℝ → ℝ → ℝ := lowO2SymmG k lam ψ
  let H : ℝ → ℝ → ℝ := fun η s ↦ k * lam * outerCoshSol lam ψ η (F η s)
  have hcalT_cd : ContDiff ℝ 1 (calT ψ) := contDiff_calT_one hψ.continuous
  have htanh_cd : ContDiff ℝ 1 Real.tanh := by
    have hrew : Real.tanh = fun z ↦ Real.sinh z / Real.cosh z :=
      funext fun z ↦ Real.tanh_eq_sinh_div_cosh z
    rw [hrew]
    exact Real.contDiff_sinh.div Real.contDiff_cosh fun z ↦ (Real.cosh_pos z).ne'
  let yF : ℝ × ℝ → ℝ := fun a ↦
    Real.exp (k * lam * calT ψ a.1) * Real.tanh (a.2 * Real.sqrt lam / 2)
  let yG : ℝ × ℝ → ℝ := fun a ↦
    Real.exp (-k * lam * calT ψ a.1) * Real.tanh (a.2 * Real.sqrt lam / 2)
  have hyF_cd : ContDiff ℝ 1 yF :=
    (Real.contDiff_exp.comp (contDiff_const.mul (hcalT_cd.comp contDiff_fst))).mul
      (htanh_cd.comp ((contDiff_snd.mul contDiff_const).div_const 2))
  have hyG_cd : ContDiff ℝ 1 yG :=
    (Real.contDiff_exp.comp (contDiff_const.mul (hcalT_cd.comp contDiff_fst))).mul
      (htanh_cd.comp ((contDiff_snd.mul contDiff_const).div_const 2))
  let U : Set (ℝ × ℝ) := {a : ℝ × ℝ | |yF a| < 1}
  let W : Set (ℝ × ℝ) := {a : ℝ × ℝ | |yG a| < 1}
  have hU_open : IsOpen U := isOpen_Iio.preimage hyF_cd.continuous.abs
  have hW_open : IsOpen W := isOpen_Iio.preimage hyG_cd.continuous.abs
  have hF_cd : ContDiffOn ℝ 1 (fun a : ℝ × ℝ ↦ F a.1 a.2) U := by
    have hden_ne : ∀ a ∈ U, 1 - yF a ≠ 0 := fun a ha ↦ by
      change |yF a| < 1 at ha; linarith [(abs_lt.mp ha).2]
    have harg_ne : ∀ a ∈ U, (1 + yF a) / (1 - yF a) ≠ 0 := fun a ha ↦ by
      change |yF a| < 1 at ha
      exact (div_pos (by linarith [(abs_lt.mp ha).1]) (by linarith [(abs_lt.mp ha).2])).ne'
    have hlog_cd : ContDiffOn ℝ 1
        (fun a : ℝ × ℝ ↦ (2 / Real.sqrt lam) * ((1 / 2) * Real.log ((1 + yF a) / (1 - yF a)))) U :=
      contDiffOn_const.mul (contDiffOn_const.mul
        (((contDiffOn_const.add hyF_cd.contDiffOn).div
          (contDiffOn_const.sub hyF_cd.contDiffOn) hden_ne).log harg_ne))
    refine hlog_cd.congr fun a ha ↦ ?_
    change |yF a| < 1 at ha
    have hmem : yF a ∈ Icc (-1 : ℝ) 1 :=
      ⟨(abs_lt.mp ha).1.le, (abs_lt.mp ha).2.le⟩
    simp only [F, lowO2SymmF_apply]
    rw [← Real.artanh_eq_half_log hmem]
  have hG_cd : ContDiffOn ℝ 1 (fun a : ℝ × ℝ ↦ G a.1 a.2) W := by
    have hden_ne : ∀ a ∈ W, 1 - yG a ≠ 0 := fun a ha ↦ by
      change |yG a| < 1 at ha; linarith [(abs_lt.mp ha).2]
    have harg_ne : ∀ a ∈ W, (1 + yG a) / (1 - yG a) ≠ 0 := fun a ha ↦ by
      change |yG a| < 1 at ha
      exact (div_pos (by linarith [(abs_lt.mp ha).1]) (by linarith [(abs_lt.mp ha).2])).ne'
    have hlog_cd : ContDiffOn ℝ 1
        (fun a : ℝ × ℝ ↦ (2 / Real.sqrt lam) * ((1 / 2) * Real.log ((1 + yG a) / (1 - yG a)))) W :=
      contDiffOn_const.mul (contDiffOn_const.mul
        (((contDiffOn_const.add hyG_cd.contDiffOn).div
          (contDiffOn_const.sub hyG_cd.contDiffOn) hden_ne).log harg_ne))
    refine hlog_cd.congr fun a ha ↦ ?_
    change |yG a| < 1 at ha
    have hmem : yG a ∈ Icc (-1 : ℝ) 1 :=
      ⟨(abs_lt.mp ha).1.le, (abs_lt.mp ha).2.le⟩
    simp only [G, lowO2SymmG_apply]
    rw [← Real.artanh_eq_half_log hmem]
  have hcosh_cd : ContDiffOn ℝ 1 (fun a : ℝ × ℝ ↦ outerCoshSol lam ψ a.1 (F a.1 a.2)) U := by
    have hψ_cd : ContDiffOn ℝ 1 (fun a : ℝ × ℝ ↦ ψ a.1) U := (hψ.comp contDiff_fst).contDiffOn
    have hch : ContDiffOn ℝ 1 (fun a : ℝ × ℝ ↦ Real.cosh (Real.sqrt lam * F a.1 a.2)) U :=
      Real.contDiff_cosh.comp_contDiffOn (contDiffOn_const.mul hF_cd)
    simpa only [outerCoshSol_apply] using hψ_cd.mul hch
  have hq_cd : ContDiffOn ℝ 1 (fun a : ℝ × ℝ ↦ β a.1 (F a.1 a.2)) U :=
    hm.comp_contDiffOn hcosh_cd
  have hp_cd : ContDiffOn ℝ 1 (fun a : ℝ × ℝ ↦ β a.1 (F a.1 a.2) - H a.1 a.2) U :=
    hq_cd.sub (contDiffOn_const.mul hcosh_cd)
  have hseg : ∀ t ∈ I_t, ∀ x ∈ Ω_x, ∀ η ∈ uIcc (0 : ℝ) t, (η, G t x) ∈ U := hdom
  have hprof_eq : (fun t x ↦ charDensitySol (u₀ (G t x))
      (fun η ↦ β η (F η (G t x)) - H η (G t x))
      (fun η ↦ β η (F η (G t x))) t) = lowO2SymmProfile k lam m u₀ ψ := by
    ext t x
    simpa only [F, G, H, β, ← lowO2SymmK_apply] using
      lowO2SymmProfile_eq_charDensitySol k lam m u₀ ψ t x
  have hden_u' : ∀ t ∈ I_t, ∀ x ∈ Ω_x,
      1 + u₀ (G t x) * ∫ η in (0 : ℝ)..t, β η (F η (G t x)) *
        Real.exp (∫ ξ in (0 : ℝ)..η, (β ξ (F ξ (G t x)) - H ξ (G t x))) ≠ 0 := by
    intro t ht x hx
    simpa only [F, G, H, β, ← lowO2SymmK_apply] using hden_u t ht x hx
  rw [← hprof_eq]
  refine isOuterHyperbolicSol_charDensitySol (F := F) (G := G) (H := H) (u₀ := u₀)
    hU_open hp_cd hq_cd hseg ?_ ?_ ?_ ?_ ?_ ?_ hu₀ hden_u'
  · exact fun t ht x hx ↦ lowO2SymmF_lowO2SymmG hlam k ψ (hdomG t ht x hx)
  · intro t ht x hx
    have hts : (t, G t x) ∈ U := hseg t ht x hx t right_mem_uIcc
    have hev : ∀ᶠ τ in 𝓝 t, (τ, G t x) ∈ U :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (hU_open.mem_nhds hts)
    filter_upwards [hev] with τ hτ
    exact lowO2SymmG_lowO2SymmF hlam k ψ hτ
  · intro t ht x hx
    have hT' := hasDerivAt_calT_of_continuous hψ.continuous t
    have hts : (t, G t x) ∈ U := hseg t ht x hx t right_mem_uIcc
    have hd := hasDerivAt_lowO2SymmF_time hlam k hT' hts
    simpa only [F, G, α, lowO2SymmF_lowO2SymmG hlam k ψ (hdomG t ht x hx)] using hd
  · intro t ht x hx
    have htxW : (t, x) ∈ W := hdomG t ht x hx
    exact (hG_cd (t, x) htxW).differentiableWithinAt one_ne_zero |>.differentiableAt
      (hW_open.mem_nhds htxW)
  · intro t _ x _
    have hd := ((hasDerivAt_sinh_sqrt_mul lam x).const_mul (k * Real.sqrt lam)).mul_const (ψ t)
    simpa only [α, lowO2SymmChemoSpace_apply] using hd.differentiableAt
  · intro t ht x hx
    dsimp only [H, α, F, G]
    rw [lowO2SymmF_lowO2SymmG hlam k ψ (hdomG t ht x hx),
      deriv_lowO2SymmChemo_eq hlam.le k ψ t x]

end LowO2SymmVerification

/-! ### 3. Boundary-normalized low-O₂ gradient problem and `λ`-monotonicity reversal -/

section LowO2NormalizedFrontSpeed

/-- Normalized gradient-profile time amplitude `ψ(t) = ψ₂(t) / sinh(√λ)` enforcing the stated
Dirichlet boundary condition `v(t, 1) = ψ₂(t)` (`L922`, `L1019`) in `outerHyperbolicSol`. -/
noncomputable def lowO2GradNormalizedAmp (lam : ℝ) (ψ₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ψ₂ t / Real.sinh (Real.sqrt lam)
theorem lowO2GradNormalizedAmp_def (lam : ℝ) (ψ₂ : ℝ → ℝ) :
    lowO2GradNormalizedAmp lam ψ₂ = fun t ↦ ψ₂ t / Real.sinh (Real.sqrt lam) := by rfl
@[simp, grind =] theorem lowO2GradNormalizedAmp_apply (lam : ℝ) (ψ₂ : ℝ → ℝ) (t : ℝ) :
    lowO2GradNormalizedAmp lam ψ₂ t = ψ₂ t / Real.sinh (Real.sqrt lam) := by rfl

/-- Exact equality between the Dirichlet outer solution `outerHyperbolicSol lam 0 ψ₂` and
`outerSinhSol lam (lowO2GradNormalizedAmp lam ψ₂)`. -/
theorem outerHyperbolicSol_zero_eq_outerSinhSol (lam : ℝ) (ψ₂ : ℝ → ℝ) (t x : ℝ) :
    outerHyperbolicSol lam (fun _ ↦ 0) ψ₂ t x =
      outerSinhSol lam (lowO2GradNormalizedAmp lam ψ₂) t x := by
  simp only [outerHyperbolicSol_apply, outerSinhSol_apply, lowO2GradNormalizedAmp_apply]
  ring

/-- For `0 < lam`, the normalized `outerSinhSol` solves `IsOuterChemoODESol` with exact boundary
conditions `v(t, 0) = 0` and `v(t, 1) = ψ₂(t)`. -/
theorem isOuterChemoODESol_outerSinhSol_normalized {lam : ℝ} (hlam : 0 < lam) (ψ₂ : ℝ → ℝ) :
    IsOuterChemoODESol lam 1 1 (fun _ ↦ 0) ψ₂
      (outerSinhSol lam (lowO2GradNormalizedAmp lam ψ₂)) := by
  have hfun : outerSinhSol lam (lowO2GradNormalizedAmp lam ψ₂) =
      outerHyperbolicSol lam (fun _ ↦ 0) ψ₂ := by
    ext t x; exact (outerHyperbolicSol_zero_eq_outerSinhSol lam ψ₂ t x).symm
  rw [hfun]
  exact isOuterChemoODESol_one_one hlam (fun _ ↦ 0) ψ₂

/-- Transition wavefront `x*(t)` under the boundary-normalized amplitude `ψ₂(t) / sinh(√λ)`. -/
noncomputable def lowO2GradNormalizedFront (k lam : ℝ) (ψ₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  lowO2GradFront k lam (lowO2GradNormalizedAmp lam ψ₂) t
theorem lowO2GradNormalizedFront_def (k lam : ℝ) (ψ₂ : ℝ → ℝ) :
    lowO2GradNormalizedFront k lam ψ₂ =
      fun t ↦ lowO2GradFront k lam (lowO2GradNormalizedAmp lam ψ₂) t := by rfl
@[simp, grind =] theorem lowO2GradNormalizedFront_apply (k lam : ℝ) (ψ₂ : ℝ → ℝ) (t : ℝ) :
    lowO2GradNormalizedFront k lam ψ₂ t =
      lowO2GradFront k lam (lowO2GradNormalizedAmp lam ψ₂) t := by rfl

/-- Wavefront speed `dx*/dt` under the boundary-normalized amplitude `ψ₂(t) / sinh(√λ)`. -/
noncomputable def lowO2GradNormalizedFrontSpeed (k lam : ℝ) (ψ₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  lowO2GradFrontSpeed k lam (lowO2GradNormalizedAmp lam ψ₂) t
theorem lowO2GradNormalizedFrontSpeed_def (k lam : ℝ) (ψ₂ : ℝ → ℝ) :
    lowO2GradNormalizedFrontSpeed k lam ψ₂ =
      fun t ↦ lowO2GradFrontSpeed k lam (lowO2GradNormalizedAmp lam ψ₂) t := by rfl
@[simp, grind =] theorem lowO2GradNormalizedFrontSpeed_apply (k lam : ℝ) (ψ₂ : ℝ → ℝ) (t : ℝ) :
    lowO2GradNormalizedFrontSpeed k lam ψ₂ t =
      lowO2GradFrontSpeed k lam (lowO2GradNormalizedAmp lam ψ₂) t := by rfl

theorem lowO2GradNormalizedFrontSpeed_zero (k lam : ℝ) (ψ₂ : ℝ → ℝ) :
    lowO2GradNormalizedFrontSpeed k lam ψ₂ 0 =
      k * Real.sqrt lam * ψ₂ 0 / Real.sinh (Real.sqrt lam) := by
  simp only [lowO2GradNormalizedFrontSpeed_apply, lowO2GradFrontSpeed_apply,
    lowO2GradNormalizedAmp_apply, calT_zero, mul_zero, Real.cos_zero, div_one]
  ring

/-- Time derivative of the boundary-normalized gradient wavefront `lowO2GradNormalizedFront`. -/
theorem hasDerivAt_lowO2GradNormalizedFront {lam : ℝ} (hlam : 0 < lam) (k : ℝ) {ψ₂ : ℝ → ℝ}
    (hψ₂ : Continuous ψ₂) {t : ℝ}
    (hT : |k * lam * calT (lowO2GradNormalizedAmp lam ψ₂) t| < Real.pi / 2) :
    HasDerivAt (lowO2GradNormalizedFront k lam ψ₂)
      (lowO2GradNormalizedFrontSpeed k lam ψ₂ t) t :=
  hasDerivAt_lowO2GradFront hlam k (hψ₂.div_const _) hT

private lemma strictAntiOn_div_sinh : StrictAntiOn (fun u : ℝ ↦ u / Real.sinh u) (Ioi 0) := by
  let g : ℝ → ℝ := fun u ↦ u * Real.cosh u - Real.sinh u
  have hg_der : ∀ u : ℝ, HasDerivAt g (u * Real.sinh u) u := fun u ↦ by
    have hd := ((hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)).sub (Real.hasDerivAt_sinh u)
    refine hd.congr_deriv ?_
    simp only [id_eq, one_mul]; ring
  have hg_mono : StrictMonoOn g (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun u _ ↦ (hg_der u).differentiableAt.continuousAt.continuousWithinAt)
      fun u hu ↦ by
        rw [interior_Ici, mem_Ioi] at hu
        rw [(hg_der u).deriv]
        exact mul_pos hu (Real.sinh_pos_iff.mpr hu)
  have hcont : ContinuousOn (fun u : ℝ ↦ u / Real.sinh u) (Ioi 0) :=
    continuousOn_id.div Real.continuous_sinh.continuousOn
      fun u hu ↦ (Real.sinh_pos_iff.mpr hu).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun u hu ↦ ?_
  rw [interior_Ioi] at hu
  have hsh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hd : HasDerivAt (fun w : ℝ ↦ w / Real.sinh w)
      ((Real.sinh u - u * Real.cosh u) / Real.sinh u ^ 2) u := by
    have := (hasDerivAt_id' u).fun_div (Real.hasDerivAt_sinh u) hsh_pos.ne'
    simpa only [id_eq, one_mul] using this
  rw [hd.deriv]
  have hg_pos : 0 < g u := by
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]; exact hg_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hu.le hu
  exact div_neg_of_neg_of_pos (by dsimp [g] at hg_pos; linarith) (pow_pos hsh_pos 2)

/-- Under the fixed right boundary condition `v(t, 1) = ψ₂(t)` (`L922`, `L1019`), the initial
low-O₂ gradient wavefront speed `dx*/dt|_{t=0} = k √λ ψ₂(0) / sinh(√λ)` is **strictly decreasing**
in `λ` on `Ioi 0`, reversing Section 4 (L1021)'s "always speeds up" conclusion. -/
theorem strictAntiOn_lowO2GradNormalizedFrontSpeed_lam_zero {k : ℝ} (hk : 0 < k)
    {ψ₂ : ℝ → ℝ} (hψ₂ : 0 < ψ₂ 0) :
    StrictAntiOn (fun lam ↦ lowO2GradNormalizedFrontSpeed k lam ψ₂ 0) (Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  have h1 : 0 < Real.sqrt lam₁ := Real.sqrt_pos.mpr hlam₁
  have h2 : 0 < Real.sqrt lam₂ := Real.sqrt_pos.mpr hlam₂
  have hanti := strictAntiOn_div_sinh h1 h2 (Real.sqrt_lt_sqrt hlam₁.le hlt)
  simp only [lowO2GradNormalizedFrontSpeed_zero]
  rw [show k * Real.sqrt lam₂ * ψ₂ 0 / Real.sinh (Real.sqrt lam₂) =
      (k * ψ₂ 0) * (Real.sqrt lam₂ / Real.sinh (Real.sqrt lam₂)) by ring,
    show k * Real.sqrt lam₁ * ψ₂ 0 / Real.sinh (Real.sqrt lam₁) =
      (k * ψ₂ 0) * (Real.sqrt lam₁ / Real.sinh (Real.sqrt lam₁)) by ring]
  exact mul_lt_mul_of_pos_left hanti (mul_pos hk hψ₂)

/-- For any `0 < lam₁ < lam₂`, `0 < k`, continuous `ψ₂` with `0 < ψ₂ 0`, the boundary-normalized
front speed at `lam₂` stays positive and strictly slower than at `lam₁` throughout a neighborhood
of `t = 0` (including small positive times `t > 0`). -/
theorem eventually_lt_lowO2GradNormalizedFrontSpeed_nhds_zero {k lam₁ lam₂ : ℝ} (hk : 0 < k)
    (hlam₁ : 0 < lam₁) (hlt : lam₁ < lam₂) {ψ₂ : ℝ → ℝ} (hψ₂ : Continuous ψ₂) (hψ₂0 : 0 < ψ₂ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      0 < lowO2GradNormalizedFrontSpeed k lam₂ ψ₂ t ∧
      lowO2GradNormalizedFrontSpeed k lam₂ ψ₂ t <
        lowO2GradNormalizedFrontSpeed k lam₁ ψ₂ t := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans hlt
  have hcont : ∀ lam : ℝ, 0 < lam →
      ContinuousAt (lowO2GradNormalizedFrontSpeed k lam ψ₂) 0 := fun lam hlam ↦ by
    have hamp : Continuous (lowO2GradNormalizedAmp lam ψ₂) := hψ₂.div_const _
    have hcalT : Continuous (calT (lowO2GradNormalizedAmp lam ψ₂)) :=
      continuous_iff_continuousAt.mpr
        fun τ ↦ (hasDerivAt_calT_of_continuous hamp τ).continuousAt
    have hcos0 : Real.cos (k * lam * calT (lowO2GradNormalizedAmp lam ψ₂) 0) ≠ 0 := by simp
    rw [lowO2GradNormalizedFrontSpeed_def, lowO2GradFrontSpeed_def]
    exact (Continuous.continuousAt (continuous_const.mul hamp)).div
      (Real.continuous_cos.comp (continuous_const.mul hcalT)).continuousAt hcos0
  have hpos0 : 0 < lowO2GradNormalizedFrontSpeed k lam₂ ψ₂ 0 := by
    rw [lowO2GradNormalizedFrontSpeed_zero]
    exact div_pos (mul_pos (mul_pos hk (Real.sqrt_pos.mpr hlam₂)) hψ₂0)
      (Real.sinh_pos_iff.mpr (Real.sqrt_pos.mpr hlam₂))
  have hlt0 : lowO2GradNormalizedFrontSpeed k lam₂ ψ₂ 0 <
      lowO2GradNormalizedFrontSpeed k lam₁ ψ₂ 0 :=
    strictAntiOn_lowO2GradNormalizedFrontSpeed_lam_zero hk hψ₂0 hlam₁ hlam₂ hlt
  have hev1 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < lowO2GradNormalizedFrontSpeed k lam₂ ψ₂ t :=
    (hcont lam₂ hlam₂).eventually (isOpen_Ioi.mem_nhds hpos0)
  have hev2 : ∀ᶠ t in 𝓝 (0 : ℝ),
      lowO2GradNormalizedFrontSpeed k lam₂ ψ₂ t < lowO2GradNormalizedFrontSpeed k lam₁ ψ₂ t :=
    (hcont lam₂ hlam₂).tendsto.eventually_lt (hcont lam₁ hlam₁).tendsto hlt0
  exact hev1.and hev2

end LowO2NormalizedFrontSpeed

end Papers.arxiv_2210_14217
