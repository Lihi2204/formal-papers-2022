module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "Conserved currents from
   nonlocal constants in relativistic scalar field theories", arXiv:2208.04442 (v1),
   https://arxiv.org/abs/2208.04442. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04442.HomogeneousDissipative
public import Papers.arxiv_2208_04442.ComplexApplications
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Source Discrepancy Counterexamples on Minkowski Solutions

Compiling counterexamples on smooth Minkowski spacetime solutions satisfying the standing and
local hypotheses of each printed statement in `manuscript.tex`
(`arXiv:2208.04442v1`), proved under standard Lean axioms.

## Source correspondence (`arXiv:2208.04442v1`)

1. Subsection `\ref{sec:3}` (Theorem `\ref{teo:ssf2}`, `\eqref{eq:cond2d}`, Corollary
   `\ref{teo:ssf3}`, `\eqref{eq:cond2.1}`) and Subsection `\ref{sub:KG}` (`\eqref{eq:x11}`):
   `counterexample_mixedShift_printed_cond`, `counterexample_x11_printed_lhs`.
2. Subsection `\ref{sec:4}` (`\eqref{eq:DIST}`, prose `\Delta_1 = -2`) and Subsection
   `\ref{sub:KG}` (`\eqref{eq:DISTmass}`): `counterexample_distMass_phi4_printed_sign`,
   `scalingDim_one_ne_neg_two` (complementing `exists_dist_printed_sign_counterexample`).
3. Subsection `\ref{sec:5}` (Theorem `\ref{teo:J}`, `\eqref{eq:lxc}`):
   `counterexample_finiteInvariance_printed_current`.
4. Subsection `\ref{sub:KG}` (free Klein-Gordon proportionality constant `\rho = 1/(2 m^2)`):
   `counterexample_freeKG_printed_rho`.
5. Subsection `\ref{sub:CKG}` (`\eqref{eq:EOMC1}`, `\eqref{eq:tTC}`, `\eqref{eq:jkl}`,
   `\eqref{eq:homHfdfdC}`, `\eqref{eq:DISTmassc}`): `counterexample_complexEOM_printed`,
   `counterexample_complexEM_printed_sign`, `counterexample_complexPhi4J_printed_sign`,
   `counterexample_complexPhi4H_printed_coeff`, `counterexample_complexPhi4Dist_printed`.
6. Subsection `\ref{sec:dissKG}` (`\eqref{eq:dissjs}`):
   `counterexample_dissipativeKG_printed_current`.
-/

public section

noncomputable section

open scoped ContDiff InnerProductSpace Real Topology
open Filter Set

namespace Papers.arxiv_2208_04442

/-! ### Calculus Helpers for Explicit Minkowski Solutions -/

section Helpers

private theorem minkowskiSign_zero4 : minkowskiSign (0 : Fin 4) = 1 :=
  minkowskiSign_zero (by decide)

private theorem diff_coord (μ : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ y μ) x :=
  (EuclideanSpace.proj μ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).differentiableAt

private theorem divVec_congr_eventuallyEq
    {F G : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {x : EuclideanSpace ℝ (Fin 4)} (h : F =ᶠ[𝓝 x] G) :
    TauCeti.PDE.divVec F x = TauCeti.PDE.divVec G x := by
  rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 4) ℝ),
    TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 4) ℝ), h.fderiv_eq]

private theorem divVec_mk {f : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hf : ∀ μ : Fin 4, DifferentiableAt ℝ (f μ) x) :
    TauCeti.PDE.divVec
      (fun y ↦ (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun μ ↦ f μ y)) x =
      ∑ μ : Fin 4, partialCoord μ (f μ) x := by
  have hdiff : DifferentiableAt ℝ
      (fun y ↦ (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun μ ↦ f μ y)) x :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.differentiableAt.comp x
      (differentiableAt_pi.mpr hf)
  rw [divVec_eq_sum_partialCoord hdiff]
  rfl

private theorem partialCoord_comp_coord0 {g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)} (μ : Fin 4)
    (hg : DifferentiableAt ℝ g (x 0)) :
    partialCoord μ (fun y : EuclideanSpace ℝ (Fin 4) ↦ g (y 0)) x =
      if μ = 0 then deriv g (x 0) else 0 := by
  rw [partialCoord_comp_real μ hg (diff_coord 0 x), partialCoord_coord μ 0 x]
  split_ifs <;> ring

private theorem divVec_coord0_only {g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hg : DifferentiableAt ℝ g (x 0)) :
    TauCeti.PDE.divVec
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ : Fin 4 ↦ if μ = 0 then g (y 0) else 0) x =
      deriv g (x 0) := by
  have hdiff : ∀ μ : Fin 4, DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ if μ = 0 then g (y 0) else 0) x := fun μ ↦ by
    by_cases hμ : μ = 0
    · subst hμ
      simp only [↓reduceIte]
      exact hg.comp (f := fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) x (diff_coord 0 x)
    · simp [hμ]
  rw [divVec_mk hdiff, Fin.sum_univ_four]
  simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, partialCoord_const, add_zero]
  rw [partialCoord_comp_coord0 0 hg]; simp

private theorem dalembertian_comp_coord0 {g g' : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hg : ∀ᶠ t in 𝓝 (x 0), HasDerivAt g (g' t) t) (hg' : DifferentiableAt ℝ g' (x 0)) :
    dalembertian (fun y : EuclideanSpace ℝ (Fin 4) ↦ g (y 0)) x = deriv g' (x 0) := by
  have hmem : {y : EuclideanSpace ℝ (Fin 4) | HasDerivAt g (g' (y 0)) (y 0)} ∈ 𝓝 x :=
    (EuclideanSpace.proj (0 : Fin 4) :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous.continuousAt.preimage_mem_nhds hg
  rw [dalembertian_def, Fin.sum_univ_four]
  have h0 : partialCoord 0 (partialCoord 0 (fun y : EuclideanSpace ℝ (Fin 4) ↦ g (y 0))) x =
      deriv g' (x 0) := by
    have hev : partialCoord 0 (fun y : EuclideanSpace ℝ (Fin 4) ↦ g (y 0)) =ᶠ[𝓝 x]
        fun y ↦ g' (y 0) := by
      filter_upwards [hmem] with y hy
      rw [partialCoord_comp_coord0 0 hy.differentiableAt, hy.deriv]; simp
    rw [partialCoord_congr_eventuallyEq 0 hev, partialCoord_comp_coord0 0 hg']; simp
  have hne : ∀ μ : Fin 4, μ ≠ 0 →
      partialCoord μ (partialCoord μ (fun y : EuclideanSpace ℝ (Fin 4) ↦ g (y 0))) x = 0 :=
    fun μ hμ ↦ by
      have hev : partialCoord μ (fun y : EuclideanSpace ℝ (Fin 4) ↦ g (y 0)) =ᶠ[𝓝 x]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hmem] with y hy
        rw [partialCoord_comp_coord0 μ hy.differentiableAt]; simp [hμ]
      rw [partialCoord_congr_eventuallyEq μ hev, partialCoord_const]
  rw [h0, hne 1 (by decide), hne 2 (by decide), hne 3 (by decide), minkowskiSign_zero4]
  ring

private theorem contDiffAt_cos_coord0 (n : WithTop ℕ∞) (x : EuclideanSpace ℝ (Fin 4)) :
    ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (y 0)) x :=
  (Real.contDiff_cos.comp
    (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff).contDiffAt

private theorem partialCoord_cos_coord0 (μ : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    partialCoord μ (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (y 0)) x =
      if μ = 0 then -Real.sin (x 0) else 0 := by
  rw [partialCoord_comp_coord0 μ (Real.differentiableAt_cos (x := x 0)), Real.deriv_cos]

private theorem dalembertian_cos_coord0 (x : EuclideanSpace ℝ (Fin 4)) :
    dalembertian (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (y 0)) x = -Real.cos (x 0) := by
  rw [dalembertian_comp_coord0 (Filter.Eventually.of_forall fun t ↦ Real.hasDerivAt_cos t)
      Real.differentiableAt_sin.fun_neg,
    (Real.hasDerivAt_sin (x 0)).fun_neg.deriv]

private theorem hasDerivAt_half_sq (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2) u u := by
  convert (hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ) using 1; ring

private theorem freeKG_cos_sol :
    IsEulerLagrangeSolOn (canonicalLagrangian (fun u ↦ (1 / 2 : ℝ) * u ^ 2)) Set.univ
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (y 0)) := by
  rw [isEulerLagrangeSolOn_iff]
  intro y _
  rw [eulerLagrangeOp_canonicalLagrangian (hasDerivAt_half_sq _).differentiableAt
      (contDiffAt_cos_coord0 2 y),
    dalembertian_cos_coord0, (hasDerivAt_half_sq _).deriv]
  ring

private theorem hasDerivAt_inv_pow (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (s ^ k)⁻¹) (-((k : ℝ) * (t ^ (k + 1))⁻¹)) t := by
  cases k with
  | zero => simpa using hasDerivAt_const t (1 : ℝ)
  | succ m =>
    have hd := (hasDerivAt_pow (m + 1) t).inv (pow_ne_zero (m + 1) ht)
    convert hd using 1
    simp only [Nat.add_sub_cancel]; field_simp [ht]; ring

private theorem diff_inv_pow_coord0 (k : ℕ) {x : EuclideanSpace ℝ (Fin 4)} (hx : x 0 ≠ 0) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ ((y 0) ^ k)⁻¹) x :=
  (hasDerivAt_inv_pow k hx).differentiableAt.comp
    (f := fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) x (diff_coord 0 x)

private theorem partialCoord_inv_pow_coord0 (k : ℕ) (μ : Fin 4) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x 0 ≠ 0) :
    partialCoord μ (fun y : EuclideanSpace ℝ (Fin 4) ↦ ((y 0) ^ k)⁻¹) x =
      if μ = 0 then -((k : ℝ) * ((x 0) ^ (k + 1))⁻¹) else 0 := by
  rw [partialCoord_comp_coord0 μ (hasDerivAt_inv_pow k hx).differentiableAt,
    (hasDerivAt_inv_pow k hx).deriv]

private theorem partialCoord_inv_coord0 (μ : Fin 4) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x 0 ≠ 0) :
    partialCoord μ (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 0)⁻¹) x =
      if μ = 0 then -((x 0) ^ 2)⁻¹ else 0 := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 0)⁻¹) = fun y ↦ ((y 0) ^ 1)⁻¹ :=
    funext fun y ↦ by simp
  rw [heq, partialCoord_inv_pow_coord0 1 μ hx]; split_ifs <;> simp

private theorem dalembertian_inv_coord0 {x : EuclideanSpace ℝ (Fin 4)} (hx : x 0 ≠ 0) :
    dalembertian (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 0)⁻¹) x = 2 * ((x 0) ^ 3)⁻¹ := by
  have hg : ∀ᶠ t in 𝓝 (x 0), HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t := by
    filter_upwards [isOpen_ne.mem_nhds hx] with t ht
    simpa using hasDerivAt_inv_pow 1 ht
  rw [dalembertian_comp_coord0 hg (hasDerivAt_inv_pow 2 hx).differentiableAt.fun_neg,
    (hasDerivAt_inv_pow 2 hx).fun_neg.deriv]
  simp

private theorem complex_inv_coord0_facts :
    let Ω : Set (EuclideanSpace ℝ (Fin 4)) := {x | 0 < x 0}
    let φ : EuclideanSpace ℝ (Fin 4) → ℂ := fun y ↦ ((y 0)⁻¹ : ℂ)
    (∀ y ∈ Ω, ContDiffAt ℝ 2 φ y) ∧
    (∀ y ∈ Ω, ∀ μ : Fin 4,
      partialCoord μ φ y = if μ = 0 then (((-((y 0) ^ 2)⁻¹ : ℝ) : ℂ)) else 0) ∧
    IsComplexNonlinearSolOn 0 (complexPhi4Coupling (-2)) Ω φ := by
  intro Ω φ
  have hofReal : φ = Complex.ofRealCLM ∘ fun z : EuclideanSpace ℝ (Fin 4) ↦ (z 0)⁻¹ :=
    funext fun z ↦ by simp [φ]
  have hre : (fun z : EuclideanSpace ℝ (Fin 4) ↦ (φ z).re) = fun z ↦ (z 0)⁻¹ :=
    funext fun z ↦ by rw [hofReal]; rfl
  have him : (fun z : EuclideanSpace ℝ (Fin 4) ↦ (φ z).im) = fun _ ↦ (0 : ℝ) :=
    funext fun z ↦ by rw [hofReal]; rfl
  have hcd : ∀ y ∈ Ω, ContDiffAt ℝ 2 φ y := fun y hy ↦ by
    rw [hofReal]
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp y
      ((contDiffAt_inv ℝ (ne_of_gt hy)).comp y
        (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.contDiffAt)
  have hpc : ∀ y ∈ Ω, ∀ μ : Fin 4,
      partialCoord μ φ y = if μ = 0 then (((-((y 0) ^ 2)⁻¹ : ℝ) : ℂ)) else 0 := fun y hy μ ↦ by
    have hd : DifferentiableAt ℝ φ y := (hcd y hy).differentiableAt (by simp)
    apply Complex.ext
    · rw [partialCoord_re μ hd, hre, partialCoord_inv_coord0 μ (ne_of_gt hy)]
      split_ifs <;> simp only [Complex.ofReal_re, Complex.zero_re]
    · rw [partialCoord_im μ hd, him, partialCoord_const]
      split_ifs <;> simp only [Complex.ofReal_im, Complex.zero_im]
  have hsol : IsComplexNonlinearSolOn 0 (complexPhi4Coupling (-2)) Ω φ := by
    rw [isComplexNonlinearSolOn_iff]
    intro y hy
    have hdal_im : dalembertian (fun z ↦ (φ z).im) y = 0 := by
      rw [him, dalembertian_comp_coord0 (Filter.Eventually.of_forall fun t ↦ hasDerivAt_const t 0)
        (differentiableAt_const 0), deriv_const]
    have hφ_re : (φ y).re = (y 0)⁻¹ := congrFun hre y
    have hφ_im : (φ y).im = 0 := congrFun him y
    have hns : Complex.normSq (φ y) = ((y 0) ^ 2)⁻¹ := by
      rw [Complex.normSq_apply, hφ_re, hφ_im]; ring
    have hy0 : y 0 ≠ 0 := ne_of_gt hy
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.zero_re]
      rw [complexDalembertian_re (hcd y hy), hre, dalembertian_inv_coord0 hy0,
        complexPotentialDerivSeries_phi4, hns, hφ_re]
      field_simp [hy0]; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im]
      rw [complexDalembertian_im (hcd y hy), hdal_im, hφ_im]; ring
  exact ⟨hcd, hpc, hsol⟩

private theorem partialCoord_complexPhi4PlaneWave_eq (μ : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) :
    partialCoord μ complexPhi4PlaneWave x =
      if μ = 0 then Complex.I * complexPhi4PlaneWave x else 0 := by
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    (LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ Complex.I)).comp
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 4)))
  have hexp : HasFDerivAt complexPhi4PlaneWave (complexPhi4PlaneWave x • L) x := by
    have hfn : complexPhi4PlaneWave = fun y ↦ Complex.exp (L y) :=
      funext fun y ↦ by simp [complexPhi4PlaneWave_def, L]
    rw [hfn]; exact L.hasFDerivAt.cexp
  rw [partialCoord_def, hexp.fderiv]
  simp only [smul_apply, smul_eq_mul, L, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.mulLeft_apply, Complex.ofRealCLM_apply]
  split_ifs with h
  · subst h; simp [mul_comm]
  · simp [Ne.symm h]

private theorem complexPhi4PlaneWave_normSq (y : EuclideanSpace ℝ (Fin 4)) :
    Complex.normSq (complexPhi4PlaneWave y) = 1 := by
  rw [complexPhi4PlaneWave_def, Complex.normSq_eq_norm_sq, mul_comm,
    Complex.norm_exp_ofReal_mul_I]
  norm_num

private theorem complexPhi4PlaneWave_lagrangian (y : EuclideanSpace ℝ (Fin 4)) :
    complexNonlinearLagrangian 0 (complexPhi4Coupling 1) complexPhi4PlaneWave y = 1 / 2 := by
  rw [complexNonlinearLagrangian_def, complexKineticTerm_def, complexNonlinearPotential_phi4,
    complexPhi4PlaneWave_normSq, Fin.sum_univ_four]
  have hpc0 : partialCoord 0 complexPhi4PlaneWave y = Complex.I * complexPhi4PlaneWave y := by
    simp [partialCoord_complexPhi4PlaneWave_eq]
  have hpc_ne : ∀ μ : Fin 4, μ ≠ 0 → partialCoord μ complexPhi4PlaneWave y = 0 := fun μ hμ ↦ by
    simp [partialCoord_complexPhi4PlaneWave_eq, hμ]
  have hns := complexPhi4PlaneWave_normSq y
  rw [Complex.normSq_apply] at hns
  rw [hpc0, hpc_ne 1 (by decide), hpc_ne 2 (by decide), hpc_ne 3 (by decide), minkowskiSign_zero4]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im]
  linear_combination hns

private theorem complexPhi4PlaneWave_J (y : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) :
    complexPhi4CurrentJ 1 complexPhi4PlaneWave y μ =
      (if μ = 0 then (3 / 2 : ℝ) else -(1 / 2 : ℝ)) * y μ := by
  rw [complexPhi4CurrentJ_apply]
  have hL := complexPhi4PlaneWave_lagrangian y
  have hns := complexPhi4PlaneWave_normSq y
  rw [Complex.normSq_apply] at hns
  have hpc0 : partialCoord 0 complexPhi4PlaneWave y = Complex.I * complexPhi4PlaneWave y := by
    simp [partialCoord_complexPhi4PlaneWave_eq]
  have hpc_ne : ∀ α : Fin 4, α ≠ 0 → partialCoord α complexPhi4PlaneWave y = 0 := fun α hα ↦ by
    simp [partialCoord_complexPhi4PlaneWave_eq, hα]
  by_cases hμ : μ = 0
  · subst hμ
    rw [Fin.sum_univ_four]
    simp only [↓reduceIte, complexEnergyMomentumTensor_def, hpc0, hpc_ne 1 (by decide),
      hpc_ne 2 (by decide), hpc_ne 3 (by decide), hL, minkowskiSign_zero4,
      show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
      show (0 : Fin 4) ≠ 3 by decide, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im]
    linear_combination (2 * y 0) * hns
  · rw [hpc_ne μ hμ]
    have hsum : (∑ α : Fin 4,
        y α * complexEnergyMomentumTensor 0 (complexPhi4Coupling 1) complexPhi4PlaneWave y μ α) =
        -(1 / 2 : ℝ) * y μ := by
      rw [Finset.sum_eq_single μ]
      · rw [complexEnergyMomentumTensor_def, hpc_ne μ hμ, hL]; simp; ring
      · intro α _ hα
        rw [complexEnergyMomentumTensor_def, hpc_ne μ hμ]; simp [Ne.symm hα]
      · intro hmem; exact (hmem (Finset.mem_univ μ)).elim
    rw [hsum]; simp [hμ]

private theorem one_ne_sqrt_two : (1 : ℝ) ≠ Real.sqrt 2 := by
  intro heq
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) heq
  rw [one_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end Helpers

/-! ### Discrepancy 1: Mixed-Shift Condition and Auxiliary Variation Base Point -/

section Discrepancy1

/-- On-shell counterexample to evaluating the auxiliary Lagrangian variation at the zero field
rather than around the background solution `φ` in the mixed-shift current theorem: for the 4D
free massive Klein-Gordon theory (`m = 1`), `φ(x) = cos(x⁰)`, constant shift `f = e₀`, and
`Ψ(ε, y) = ε`, the printed condition holds identically for every field `ψ` (both sides vanish),
yet the generated current has divergence `-1 ≠ 0` at `0`. -/
theorem counterexample_mixedShift_printed_cond :
    let L : Lagrangian 4 := canonicalLagrangian (fun u ↦ (1 / 2 : ℝ) * u ^ 2)
    let φ : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ Real.cos (x 0)
    let f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
      fun _ ↦ EuclideanSpace.single (0 : Fin 4) 1
    let Ψ : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ := fun ε _ ↦ ε
    IsSpacetimeIndependent L ∧
    (∀ x, ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x)) ∧
    (∀ x, ContDiffAt ℝ 2 φ x) ∧
    (∀ x, ContDiffAt ℝ 2 f x) ∧
    (∀ x, IsPerturbedFieldAt (fun _ ↦ 0) Ψ x) ∧
    IsEulerLagrangeSolOn L Set.univ φ ∧
    (∀ (ψ : EuclideanSpace ℝ (Fin 4) → ℝ) (x : EuclideanSpace ℝ (Fin 4)),
      lagrangianVariationDeriv L Ψ x =
        -∑ μ : Fin 4, ∑ α : Fin 4,
          energyMomentumTensor L ψ x μ α * partialCoord μ (fun y ↦ f y α) x) ∧
    TauCeti.PDE.divVec (energyMomentumGeneratedCurrent L φ f Ψ) 0 = -1 ∧
    ¬ IsConservedCurrentOn Set.univ (energyMomentumGeneratedCurrent L φ f Ψ) := by
  intro L φ f Ψ
  have hL_cd : ∀ x, ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x) := fun _ ↦
    contDiffAt_canonicalLagrangian (contDiffAt_const.mul (contDiffAt_id.pow 2))
  have hΨ : ∀ x, IsPerturbedFieldAt (fun _ ↦ 0) Ψ x := fun x ↦ by
    rw [isPerturbedFieldAt_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun _ ↦ rfl⟩
    have heq : Function.uncurry Ψ = Prod.fst := by funext ⟨ε, y⟩; rfl
    rw [heq]; exact contDiffAt_fst
  have hcond : ∀ (ψ : EuclideanSpace ℝ (Fin 4) → ℝ) (x : EuclideanSpace ℝ (Fin 4)),
      lagrangianVariationDeriv L Ψ x =
        -∑ μ : Fin 4, ∑ α : Fin 4,
          energyMomentumTensor L ψ x μ α * partialCoord μ (fun y ↦ f y α) x := fun ψ x ↦ by
    have hfn : (fun ε ↦ lagrangianEval L (Ψ ε) x) = fun ε ↦ -((1 / 2 : ℝ) * ε ^ 2) := by
      funext ε
      have hgrad : spacetimeGrad (Ψ ε) x = 0 := by ext μ; simp [Ψ]
      rw [lagrangianEval_def, hgrad]; simp [L, Ψ]
    have hd : HasDerivAt (fun ε : ℝ ↦ -((1 / 2 : ℝ) * ε ^ 2)) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).fun_neg
    rw [lagrangianVariationDeriv_def, hfn, hd.deriv]; simp [f]
  have hdiv : TauCeti.PDE.divVec (energyMomentumGeneratedCurrent L φ f Ψ) 0 = -1 := by
    have hcurr : energyMomentumGeneratedCurrent L φ f Ψ = fun y ↦
        (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ ↦
          if μ = 0 then (1 / 2 : ℝ) - Real.sin (y 0) else 0 := by
      funext y; ext μ
      change energyMomentumGeneratedCurrent L φ f Ψ y μ =
        if μ = 0 then (1 / 2 : ℝ) - Real.sin (y 0) else 0
      rw [energyMomentumGeneratedCurrent_apply]
      have hvar : variationDeriv Ψ y = 1 := by
        rw [variationDeriv_def]; exact (hasDerivAt_id (0 : ℝ)).deriv
      have hsum : (∑ α : Fin 4, energyMomentumTensor L φ y μ α * f y α) =
          energyMomentumTensor L φ y μ 0 := by
        rw [Finset.sum_eq_single (0 : Fin 4)]
        · simp [f]
        · intro α _ hα; simp [f, hα]
        · intro hmem; exact (hmem (Finset.mem_univ 0)).elim
      rw [hvar, hsum, mul_one, energyMomentumTensor_def, lagrangianEval_def]
      dsimp only [L]
      rw [lagrangianGradDeriv_canonicalLagrangian, canonicalLagrangian_apply,
        spacetimeGrad_apply, minkowskiInner_def, Fin.sum_univ_four]
      by_cases hμ : μ = 0
      · subst hμ
        simp only [↓reduceIte, φ, spacetimeGrad_apply, partialCoord_cos_coord0,
          minkowskiSign_zero4, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
          show (3 : Fin 4) ≠ 0 by decide]
        linarith [Real.sin_sq_add_cos_sq (y 0)]
      · simp [hμ, φ, partialCoord_cos_coord0]
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) - Real.sin t) (-1)
        ((0 : EuclideanSpace ℝ (Fin 4)) 0) := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).fun_sub (Real.hasDerivAt_sin 0)
    rw [hcurr, divVec_coord0_only hd.differentiableAt, hd.deriv]
  refine ⟨isSpacetimeIndependent_canonicalLagrangian _, hL_cd, contDiffAt_cos_coord0 2,
    fun _ ↦ contDiffAt_const, hΨ, freeKG_cos_sol, hcond, hdiv, ?_⟩
  intro hcons
  have h0 := (isConservedCurrentOn_iff _ _).mp hcons 0 (Set.mem_univ 0)
  rw [hdiv] at h0; norm_num at h0

/-- On the 4D free massive Klein-Gordon solution `φ(x) = cos(x⁰)` with `Ψ(ε, y) = ε φ(y)`, the
derivative of `L(Ψ ε, ∂(Ψ ε))` at `ε = 0` vanishes at `x = 0`, whereas
`∂_μ φ ∂^μ φ - φ² = -1 ≠ 0` matches the variation around `φ + Ψ ε`. -/
theorem counterexample_x11_printed_lhs :
    let L : Lagrangian 4 := canonicalLagrangian (fun u ↦ (1 / 2 : ℝ) * u ^ 2)
    let φ : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ Real.cos (x 0)
    let Ψ : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ := fun ε y ↦ ε * φ y
    IsEulerLagrangeSolOn L Set.univ φ ∧
    (∀ x, IsPerturbedFieldAt (fun _ ↦ 0) Ψ x) ∧
    lagrangianVariationDeriv L Ψ 0 = 0 ∧
    minkowskiInner (spacetimeGrad φ 0) (spacetimeGrad φ 0) - (φ 0) ^ 2 = -1 ∧
    lagrangianVariationDeriv L Ψ 0 ≠
      minkowskiInner (spacetimeGrad φ 0) (spacetimeGrad φ 0) - (φ 0) ^ 2 ∧
    lagrangianVariationDeriv L (fun ε y ↦ φ y + Ψ ε y) 0 =
      minkowskiInner (spacetimeGrad φ 0) (spacetimeGrad φ 0) - (φ 0) ^ 2 := by
  intro L φ Ψ
  have hφ_diff : DifferentiableAt ℝ φ 0 := (contDiffAt_cos_coord0 2 0).differentiableAt (by simp)
  have hΨ : ∀ x, IsPerturbedFieldAt (fun _ ↦ 0) Ψ x := fun x ↦ by
    rw [isPerturbedFieldAt_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun y ↦ by simp [Ψ]⟩
    have heq : Function.uncurry Ψ =
        fun z : ℝ × EuclideanSpace ℝ (Fin 4) ↦ z.1 * Real.cos (z.2 0) := by funext ⟨ε, y⟩; rfl
    rw [heq]
    have hcoord : ContDiffAt ℝ 2 (fun z : ℝ × EuclideanSpace ℝ (Fin 4) ↦ z.2 0) (0, x) :=
      (EuclideanSpace.proj (0 : Fin 4) :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.contDiffAt.comp (0, x) contDiffAt_snd
    exact contDiffAt_fst.mul (Real.contDiff_cos.contDiffAt.comp (0, x) hcoord)
  have hgrad0 : spacetimeGrad φ 0 = 0 := by ext μ; simp [φ, partialCoord_cos_coord0]
  have hlhs : lagrangianVariationDeriv L Ψ 0 = 0 := by
    have hfn : (fun ε ↦ lagrangianEval L (Ψ ε) 0) = fun ε ↦ -((1 / 2 : ℝ) * ε ^ 2) := by
      funext ε
      have hgrad : spacetimeGrad (Ψ ε) 0 = 0 := by
        ext μ; rw [spacetimeGrad_apply, PiLp.zero_apply]
        change partialCoord μ (fun y ↦ ε * φ y) 0 = 0
        rw [partialCoord_const_mul μ ε φ hφ_diff, partialCoord_cos_coord0]; simp
      rw [lagrangianEval_def, hgrad]; simp [L, Ψ, φ]
    have hd : HasDerivAt (fun ε : ℝ ↦ -((1 / 2 : ℝ) * ε ^ 2)) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).fun_neg
    rw [lagrangianVariationDeriv_def, hfn, hd.deriv]
  have hrhs : minkowskiInner (spacetimeGrad φ 0) (spacetimeGrad φ 0) - (φ 0) ^ 2 = -1 := by
    rw [hgrad0]; simp [φ]
  have hshift : lagrangianVariationDeriv L (fun ε y ↦ φ y + Ψ ε y) 0 = -1 := by
    have hfn : (fun ε ↦ lagrangianEval L (fun y ↦ φ y + Ψ ε y) 0) =
        fun ε ↦ -((1 / 2 : ℝ) * (1 + ε) ^ 2) := by
      funext ε
      have hgrad : spacetimeGrad (fun y ↦ φ y + Ψ ε y) 0 = 0 := by
        ext μ
        rw [spacetimeGrad_apply, PiLp.zero_apply,
          partialCoord_add μ hφ_diff (hφ_diff.const_mul ε),
          partialCoord_const_mul μ ε φ hφ_diff, partialCoord_cos_coord0]
        simp
      rw [lagrangianEval_def, hgrad]; simp [L, Ψ, φ]
    have hd : HasDerivAt (fun ε : ℝ ↦ -((1 / 2 : ℝ) * (1 + ε) ^ 2)) (-1) 0 := by
      have h1 : HasDerivAt (fun ε : ℝ ↦ 1 + ε) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id (0 : ℝ))
      convert ((h1.pow 2).const_mul (1 / 2 : ℝ)).fun_neg using 1; norm_num
    rw [lagrangianVariationDeriv_def, hfn, hd.deriv]
  exact ⟨freeKG_cos_sol, hΨ, hlhs, hrhs, by rw [hlhs, hrhs]; norm_num, by rw [hshift, hrhs]⟩

end Discrepancy1

/-! ### Discrepancy 2: Massless `φ⁴` Distance Formula Sign and `D = 1` Scaling Dimension -/

section Discrepancy2

/-- On-shell counterexample in 4D massless `φ⁴`-theory with nonzero quartic coupling `g₄ = -12`
(`U(u) = -(1/2) u⁴`), showing that the printed `- 2 x_μ J^μ` sign in the distance-from-origin
formula evaluates to `√2 ≠ 1 = |φ(x)|` for the exact solution `φ(x) = (x⁰)⁻¹` on `{x | 0 < x⁰}`
at `x = e₀`. -/
theorem counterexample_distMass_phi4_printed_sign :
    let Ω : Set (EuclideanSpace ℝ (Fin 4)) := {x | 0 < x 0}
    let U : ℝ → ℝ := fun u ↦ -(1 / 2 : ℝ) * u ^ 4
    let φ : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ (y 0)⁻¹
    let x : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (0 : Fin 4) 1
    let printedRHS : ℝ := (1 / 2 : ℝ) * Real.sqrt
      (2 * (∑ μ : Fin 4, minkowskiSign μ * homCurrentH U φ μ x μ) -
        minkowskiInner x x *
          (∑ μ : Fin 4, energyMomentumTensor (canonicalLagrangian U) φ x μ μ) -
        2 * minkowskiInner x (homCurrentJ U φ x))
    x ∈ Ω ∧
    IsPosHomogeneous ((4 : ℝ) * (scalingDim 4)⁻¹) U ∧
    (∀ y ∈ Ω, ContDiffAt ℝ 2 U (φ y)) ∧
    (∀ y ∈ Ω, ContDiffAt ℝ 2 φ y) ∧
    IsEulerLagrangeSolOn (canonicalLagrangian U) Ω φ ∧
    |φ x| = 1 ∧
    printedRHS = Real.sqrt 2 ∧
    |φ x| ≠ printedRHS := by
  intro Ω U φ x printedRHS
  have hxΩ : x ∈ Ω := by simp [Ω, x]
  have hhom : IsPosHomogeneous ((4 : ℝ) * (scalingDim 4)⁻¹) U := by
    rw [isPosHomogeneous_iff]
    intro u s _
    rw [show (4 : ℝ) * (scalingDim 4)⁻¹ = (4 : ℕ) by norm_num, Real.rpow_natCast]
    dsimp only [U]; ring
  have hφ_cd : ∀ y ∈ Ω, ContDiffAt ℝ 2 φ y := fun y hy ↦
    (contDiffAt_inv ℝ (ne_of_gt hy)).comp y
      (EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.contDiffAt
  have hsol : IsEulerLagrangeSolOn (canonicalLagrangian U) Ω φ := by
    rw [isEulerLagrangeSolOn_iff]
    intro y hy
    have hdU : HasDerivAt U (-2 * (φ y) ^ 3) (φ y) := by
      convert (hasDerivAt_pow 4 (φ y)).const_mul (-(1 / 2 : ℝ)) using 1; ring
    rw [eulerLagrangeOp_canonicalLagrangian hdU.differentiableAt (hφ_cd y hy),
      dalembertian_inv_coord0 (ne_of_gt hy), hdU.deriv]
    dsimp only [φ]; rw [inv_pow]; ring
  have hx0 : x 0 = 1 := by simp [x]
  have hφx : φ x = 1 := by simp [φ, hx0]
  have habs : |φ x| = 1 := by rw [hφx]; norm_num
  have hpcx : ∀ μ : Fin 4, partialCoord μ φ x = if μ = 0 then -1 else 0 := fun μ ↦ by
    rw [partialCoord_inv_coord0 μ (by rw [hx0]; norm_num), hx0]; split_ifs <;> norm_num
  have hLval : lagrangianEval (canonicalLagrangian U) φ x = 1 := by
    rw [lagrangianEval_def, canonicalLagrangian_apply, minkowskiInner_def, Fin.sum_univ_four]
    simp [U, hφx, hpcx, minkowskiSign_zero4]; norm_num
  have hT00 : energyMomentumTensor (canonicalLagrangian U) φ x 0 0 = 0 := by
    rw [energyMomentumTensor_def, lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply,
      hLval]
    simp [hpcx, minkowskiSign_zero4]
  have hxJ : minkowskiInner x (homCurrentJ U φ x) = -1 := by
    have hJ0 : homCurrentJ U φ x 0 = -1 := by
      rw [homCurrentJ_apply, Fin.sum_univ_four, hφx, hpcx 0, hT00]; simp [x, minkowskiSign_zero4]
    rw [minkowskiInner_def, Fin.sum_univ_four, hJ0]; simp [x, minkowskiSign_zero4]
  have htr := sq_field_eq_homCurrents_trace U φ x
  rw [hφx, hxJ, scalingDim_four] at htr
  have hrad :
      2 * (∑ μ : Fin 4, minkowskiSign μ * homCurrentH U φ μ x μ) -
        minkowskiInner x x *
          (∑ μ : Fin 4, energyMomentumTensor (canonicalLagrangian U) φ x μ μ) -
        2 * minkowskiInner x (homCurrentJ U φ x) = 8 := by
    rw [hxJ]; simp only [Nat.cast_ofNat, mul_one, one_pow] at htr; linarith
  have hval : printedRHS = Real.sqrt 2 := by
    dsimp only [printedRHS]
    rw [hrad, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    ring
  exact ⟨hxΩ, hhom, fun _ _ ↦ contDiffAt_const.mul (contDiffAt_id.pow 4), hφ_cd, hsol, habs, hval,
    by rw [habs, hval]; exact one_ne_sqrt_two⟩

/-- The scaling dimension in `D = 1` spacetime dimension is `Δ_1 = -1 / 2 ≠ -2` (whereas its
reciprocal `Δ_1⁻¹` equals `-2`). -/
theorem scalingDim_one_ne_neg_two : scalingDim 1 ≠ -2 := by
  rw [scalingDim_one]; norm_num

end Discrepancy2

/-! ### Discrepancy 3: Missing Dimension Factor `1 / D` in Finite-Invariance Current -/

section Discrepancy3

/-- On-shell counterexample in `D = 4` spacetime dimensions to omitting the `1 / D` factor in
the finite-invariance current: for `L = (1/2) ∂_μ φ ∂^μ φ + φ`, solution `φ(x) = (1/2) (x⁰)²`,
and shift `Φ(ε, x) = φ(x) + ε` (`ξ = 1`), the current with `- ξ x^μ` has divergence `-3 ≠ 0` at
`0`, whereas `finiteInvarianceCurrent` (with `- (ξ / 4) x^μ`) is conserved on `Set.univ`. -/
theorem counterexample_finiteInvariance_printed_current :
    let L : Lagrangian 4 := fun z ↦ (1 / 2 : ℝ) * minkowskiInner z.2.2 z.2.2 + z.2.1
    let φ : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2
    let Φ : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ := internalShiftFamily φ (fun _ ↦ 1)
    let j_printed : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
      fun y ↦ variationDeriv Φ y • momentumDensity L φ y - (1 : ℝ) • y
    IsSpacetimeIndependent L ∧
    (∀ x, ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x)) ∧
    (∀ x, ContDiffAt ℝ 2 φ x) ∧
    (∀ x, IsPerturbedFieldAt φ Φ x) ∧
    IsEulerLagrangeSolOn L Set.univ φ ∧
    (∀ x, lagrangianVariationDeriv L Φ x = 1) ∧
    TauCeti.PDE.divVec j_printed 0 = -3 ∧
    ¬ IsConservedCurrentOn Set.univ j_printed ∧
    IsConservedCurrentOn Set.univ (finiteInvarianceCurrent L φ Φ 1) := by
  intro L φ Φ j_printed
  have hLeq : L = canonicalLagrangian (fun u ↦ -u) := by
    funext z; rw [canonicalLagrangian_def]; dsimp only [L]; ring
  have hL_cd : ∀ x, ContDiffAt ℝ 2 L (x, φ x, spacetimeGrad φ x) := fun _ ↦ by
    rw [hLeq]; exact contDiffAt_canonicalLagrangian contDiffAt_id.neg
  have hφ_cd : ∀ x, ContDiffAt ℝ 2 φ x := fun _ ↦
    contDiffAt_const.mul
      (((EuclideanSpace.proj (0 : Fin 4) :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.contDiffAt).pow 2)
  have hΦ : ∀ x, IsPerturbedFieldAt φ Φ x := fun x ↦
    isPerturbedFieldAt_internalShiftFamily (hφ_cd x) contDiffAt_const
  have hpc : ∀ (μ : Fin 4) (y : EuclideanSpace ℝ (Fin 4)),
      partialCoord μ φ y = if μ = 0 then y 0 else 0 := fun μ y ↦ by
    rw [partialCoord_comp_coord0 μ (hasDerivAt_half_sq (y 0)).differentiableAt,
      (hasDerivAt_half_sq (y 0)).deriv]
  have hsol : IsEulerLagrangeSolOn L Set.univ φ := by
    rw [hLeq, isEulerLagrangeSolOn_iff]
    intro y _
    have hd : HasDerivAt (fun u : ℝ ↦ -u) (-1) (φ y) := (hasDerivAt_id (φ y)).fun_neg
    rw [eulerLagrangeOp_canonicalLagrangian hd.differentiableAt (hφ_cd y), hd.deriv,
      dalembertian_comp_coord0
        (Filter.Eventually.of_forall hasDerivAt_half_sq) differentiableAt_id,
      deriv_id'']
    ring
  have hinv : ∀ x, lagrangianVariationDeriv L Φ x = 1 := fun x ↦ by
    rw [lagrangianVariationDeriv_eq_chain ((hL_cd x).differentiableAt (by simp)) (hΦ x)]
    have hvar : variationDeriv Φ = fun _ ↦ (1 : ℝ) :=
      funext fun y ↦ variationDeriv_internalShiftFamily φ (fun _ ↦ 1) y
    have hfd : lagrangianFieldDeriv L x (φ x) (spacetimeGrad φ x) = 1 := by
      have hd : HasDerivAt (fun u : ℝ ↦ -u) (-1) (φ x) := (hasDerivAt_id (φ x)).fun_neg
      rw [hLeq, lagrangianFieldDeriv_canonicalLagrangian x _ hd.differentiableAt, hd.deriv]; ring
    simp [hvar, hfd]
  have hcons : IsConservedCurrentOn Set.univ (finiteInvarianceCurrent L φ Φ 1) :=
    finiteInvarianceCurrent_conserved (by decide) (fun x _ ↦ hL_cd x) (fun x _ ↦ hΦ x) hsol
      (fun x _ ↦ hinv x)
  have hdiv : TauCeti.PDE.divVec j_printed 0 = -3 := by
    have hcurr : j_printed = fun y ↦
        (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ ↦ if μ = 0 then (0 : ℝ) else -y μ := by
      funext y; ext μ
      change (variationDeriv Φ y • momentumDensity L φ y - (1 : ℝ) • y) μ =
        if μ = 0 then (0 : ℝ) else -y μ
      rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, variationDeriv_internalShiftFamily,
        momentumDensity_apply, hLeq, lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply,
        hpc]
      by_cases hμ : μ = 0
      · subst hμ; simp [minkowskiSign_zero4]
      · simp [hμ]
    have hdiff : ∀ μ : Fin 4, DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 4) ↦ if μ = 0 then (0 : ℝ) else -y μ) 0 := fun μ ↦ by
      by_cases hμ : μ = 0
      · simp [hμ]
      · simp only [hμ, ↓reduceIte]; exact (diff_coord μ 0).fun_neg
    rw [hcurr, divVec_mk hdiff, Fin.sum_univ_four]
    simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, partialCoord_const,
      partialCoord_neg, partialCoord_coord_self]
    norm_num
  refine ⟨by rw [hLeq]; exact isSpacetimeIndependent_canonicalLagrangian _, hL_cd, hφ_cd, hΦ,
    hsol, hinv, hdiv, ?_, hcons⟩
  intro hbad
  have h0 := (isConservedCurrentOn_iff _ _).mp hbad 0 (Set.mem_univ 0)
  rw [hdiv] at h0; norm_num at h0

end Discrepancy3

/-! ### Discrepancy 4: Free Real Klein-Gordon Proportionality Constant -/

section Discrepancy4

/-- On-shell counterexample to the printed proportionality constant `ρ = 1 / (2 m²)` for the 4D
free massive Klein-Gordon theory (`m = 1`, `φ(x) = cos(x⁰)`): the proportional-derivative
condition fails, `K⁰₀(0) = -1/4 ≠ 1/2 = T⁰₀(0)`, and the `ν = 0` current has divergence
`3 / 4 ≠ 0` at `x = (π / 4) e₀`. -/
theorem counterexample_freeKG_printed_rho :
    let L : Lagrangian 4 := canonicalLagrangian (fun u ↦ (1 / 2 : ℝ) * u ^ 2)
    let φ : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ Real.cos (x 0)
    let ρ_printed : ℝ := 1 / (2 * (1 : ℝ) ^ 2)
    let x : EuclideanSpace ℝ (Fin 4) := (Real.pi / 4) • EuclideanSpace.single (0 : Fin 4) 1
    (∀ y, ContDiffAt ℝ 3 L (y, φ y, spacetimeGrad φ y)) ∧
    (∀ y, ContDiffAt ℝ 3 φ y) ∧
    IsEulerLagrangeSolOn L Set.univ φ ∧
    ¬ SatisfiesProportionalDerivCondOn L ρ_printed Set.univ φ ∧
    proportionalDerivTensor L ρ_printed φ 0 0 0 = -(1 / 4 : ℝ) ∧
    energyMomentumTensor L φ 0 0 0 = 1 / 2 ∧
    proportionalDerivTensor L ρ_printed φ 0 0 0 ≠ energyMomentumTensor L φ 0 0 0 ∧
    TauCeti.PDE.divVec (proportionalDerivCurrent L ρ_printed φ 0) x = 3 / 4 ∧
    ¬ IsConservedCurrentOn Set.univ (proportionalDerivCurrent L ρ_printed φ 0) := by
  intro L φ ρ_printed x
  have hL_cd : ∀ y, ContDiffAt ℝ 3 L (y, φ y, spacetimeGrad φ y) := fun _ ↦
    contDiffAt_canonicalLagrangian (contDiffAt_const.mul (contDiffAt_id.pow 2))
  have hfield : ∀ y, lagrangianFieldDeriv L y (φ y) (spacetimeGrad φ y) = -φ y := fun y ↦ by
    rw [lagrangianFieldDeriv_canonicalLagrangian y _ (hasDerivAt_half_sq _).differentiableAt,
      (hasDerivAt_half_sq _).deriv]
  have hgrad : ∀ (α : Fin 4) (y : EuclideanSpace ℝ (Fin 4)),
      lagrangianGradDeriv L α y (φ y) (spacetimeGrad φ y) =
        if α = 0 then -Real.sin (y 0) else 0 := fun α y ↦ by
    dsimp only [L]
    rw [lagrangianGradDeriv_canonicalLagrangian, spacetimeGrad_apply, partialCoord_cos_coord0]
    by_cases hα : α = 0
    · subst hα; simp [minkowskiSign_zero4]
    · simp [hα]
  have hnot_cond : ¬ SatisfiesProportionalDerivCondOn L ρ_printed Set.univ φ := by
    intro hcond
    let x₀ : EuclideanSpace ℝ (Fin 4) := (Real.pi / 2) • EuclideanSpace.single (0 : Fin 4) 1
    have h0 := (satisfiesProportionalDerivCondOn_iff L ρ_printed Set.univ φ).mp hcond x₀
      (Set.mem_univ x₀) 0
    have hfn : (fun y ↦ lagrangianFieldDeriv L y (φ y) (spacetimeGrad φ y)) = fun y ↦ -φ y :=
      funext hfield
    rw [hgrad 0 x₀, hfn, partialCoord_neg, partialCoord_cos_coord0] at h0
    have hx₀ : x₀ 0 = Real.pi / 2 := by simp [x₀]
    rw [hx₀, minkowskiSign_zero4] at h0
    simp only [↓reduceIte, Real.sin_pi_div_two, ρ_printed] at h0
    norm_num at h0
  have hK00 : proportionalDerivTensor L ρ_printed φ 0 0 0 = -(1 / 4 : ℝ) := by
    rw [proportionalDerivTensor_def, hfield 0, Fin.sum_univ_four]
    simp only [hgrad]
    simp [φ, ρ_printed]; norm_num
  have hT00 : energyMomentumTensor L φ 0 0 0 = 1 / 2 := by
    rw [energyMomentumTensor_def, hgrad 0 0, lagrangianEval_def]
    dsimp only [L]
    rw [canonicalLagrangian_apply, minkowskiInner_def, Fin.sum_univ_four]
    simp [φ, partialCoord_cos_coord0]
  have hdiv : TauCeti.PDE.divVec (proportionalDerivCurrent L ρ_printed φ 0) x = 3 / 4 := by
    let g : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.sin t ^ 2 - (1 / 4 : ℝ) * Real.cos t ^ 2
    have hcurr : proportionalDerivCurrent L ρ_printed φ 0 = fun y ↦
        (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ ↦ if μ = 0 then g (y 0) else 0 := by
      funext y; ext μ
      change proportionalDerivCurrent L ρ_printed φ 0 y μ = if μ = 0 then g (y 0) else 0
      rw [proportionalDerivCurrent_apply, proportionalDerivTensor_def, hfield y,
        Fin.sum_univ_four]
      simp only [hgrad]
      by_cases hμ : μ = 0
      · subst hμ
        simp only [↓reduceIte, minkowskiSign_zero4, show (1 : Fin 4) ≠ 0 by decide,
          show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, φ, ρ_printed, g]
        ring
      · simp [hμ]
    have hg_d : HasDerivAt g ((3 / 2 : ℝ) * Real.sin (x 0) * Real.cos (x 0)) (x 0) := by
      convert (((Real.hasDerivAt_sin (x 0)).pow 2).const_mul (1 / 2 : ℝ)).fun_sub
        (((Real.hasDerivAt_cos (x 0)).pow 2).const_mul (1 / 4 : ℝ)) using 1
      ring
    rw [hcurr, divVec_coord0_only hg_d.differentiableAt, hg_d.deriv,
      show x 0 = Real.pi / 4 by simp [x], Real.sin_pi_div_four, Real.cos_pi_div_four]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  refine ⟨hL_cd, contDiffAt_cos_coord0 3, freeKG_cos_sol, hnot_cond, hK00, hT00,
    by rw [hK00, hT00]; norm_num, hdiv, ?_⟩
  intro hcons
  have h0 := (isConservedCurrentOn_iff _ _).mp hcons x (Set.mem_univ x)
  rw [hdiv] at h0; norm_num at h0

end Discrepancy4

/-! ### Discrepancy 5: Nonlinear Interacting Complex Scalar Field Theory -/

section Discrepancy5

/-- On-shell counterexamples to the printed complex Euler-Lagrange equation with prefactor
`2 / (n - 1)!` and exponent `|φ|^{2n - 1}`: on `complexPhi4PlaneWave` (`v₄ = 1`) the printed
equation evaluates to `1 ≠ 0` at `0`, and on `2 * complexPhi4PlaneWave` (`v₄ = 1/4`) it evaluates
to `6 ≠ 0` at `0`. -/
theorem counterexample_complexEOM_printed :
    let φ₁ := complexPhi4PlaneWave
    let φ₂ : EuclideanSpace ℝ (Fin 4) → ℂ := fun x ↦ (2 : ℂ) * complexPhi4PlaneWave x
    let eom₁ : ℂ := complexDalembertian φ₁ 0 +
      ((((2 : ℝ) / ((2 - 1).factorial : ℝ)) * (1 : ℝ) * ‖φ₁ 0‖ ^ 3 : ℝ) : ℂ) * φ₁ 0
    let eom₂ : ℂ := complexDalembertian φ₂ 0 +
      ((((2 : ℝ) / ((2 - 1).factorial : ℝ)) * (1 / 4 : ℝ) * ‖φ₂ 0‖ ^ 3 : ℝ) : ℂ) * φ₂ 0
    ContDiff ℝ 2 φ₁ ∧
    IsComplexNonlinearSolOn 0 (complexPhi4Coupling 1) Set.univ φ₁ ∧
    eom₁ = 1 ∧ eom₁ ≠ 0 ∧
    ContDiff ℝ 2 φ₂ ∧
    IsComplexNonlinearSolOn 0 (complexPhi4Coupling (1 / 4 : ℝ)) Set.univ φ₂ ∧
    eom₂ = 6 ∧ eom₂ ≠ 0 := by
  intro φ₁ φ₂ eom₁ eom₂
  rcases complexPhi4_planeWave_witness with ⟨hcd, hsol, _, _, _, _, _⟩
  have hdal : ∀ x, complexDalembertian φ₁ x = -φ₁ x := fun x ↦ by
    have h0 := (isComplexNonlinearSolOn_iff _ _ _ _).mp hsol x (Set.mem_univ x)
    rw [complexPotentialDerivSeries_phi4, complexPhi4PlaneWave_normSq] at h0
    simp only [mul_one, Complex.ofReal_one, one_mul] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hφ0 : φ₁ 0 = 1 := by simp [φ₁, complexPhi4PlaneWave_def]
  have heval1 : eom₁ = 1 := by
    dsimp only [eom₁]; rw [hdal 0, hφ0]; norm_num [Nat.factorial]
  have hdal₂ : ∀ x, complexDalembertian φ₂ x = -φ₂ x := fun x ↦ by
    have hmul : ∀ μ : Fin 4, partialCoord μ (partialCoord μ φ₂) x =
        (2 : ℂ) * partialCoord μ (partialCoord μ φ₁) x := fun μ ↦ by
      have h1 : partialCoord μ φ₂ = fun y ↦ (2 : ℂ) * partialCoord μ φ₁ y :=
        funext fun y ↦ partialCoord_const_mul_complex μ 2 φ₁ y
      rw [h1, partialCoord_const_mul_complex]
    have hlin : complexDalembertian φ₂ x = (2 : ℂ) * complexDalembertian φ₁ x := by
      rw [complexDalembertian_def, complexDalembertian_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ ↦ by rw [hmul μ]; ring
    rw [hlin, hdal x]; dsimp only [φ₂]; ring
  have hsol₂ : IsComplexNonlinearSolOn 0 (complexPhi4Coupling (1 / 4 : ℝ)) Set.univ φ₂ := by
    rw [isComplexNonlinearSolOn_iff]
    intro x _
    have hns : Complex.normSq (φ₂ x) = 4 := by
      dsimp only [φ₂]; rw [map_mul, complexPhi4PlaneWave_normSq]; norm_num [Complex.normSq_apply]
    rw [hdal₂ x, complexPotentialDerivSeries_phi4, hns]; norm_num
  have heval2 : eom₂ = 6 := by
    have hφ₂0 : φ₂ 0 = 2 := by
      dsimp only [φ₂]
      change (2 : ℂ) * φ₁ 0 = 2
      rw [hφ0]; ring
    dsimp only [eom₂]; rw [hdal₂ 0, hφ₂0]; norm_num [Nat.factorial]
  exact ⟨hcd, hsol, heval1, by rw [heval1]; norm_num, contDiff_const.mul hcd, hsol₂, heval2,
    by rw [heval2]; norm_num⟩

/-- On-shell counterexample to the printed `+` sign on the interaction potential in the complex
energy-momentum tensor: on `Ω = {x | 0 < x⁰}` with `φ(x) = (x⁰)⁻¹` and `v₄ = -2`, the printed
`ν = 0` current has divergence `-8 ≠ 0` at `x = e₀`. -/
theorem counterexample_complexEM_printed_sign :
    let Ω : Set (EuclideanSpace ℝ (Fin 4)) := {x | 0 < x 0}
    let φ : EuclideanSpace ℝ (Fin 4) → ℂ := fun y ↦ ((y 0)⁻¹ : ℂ)
    let x : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (0 : Fin 4) 1
    let T_printed : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y ↦
      (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ ↦
        2 * minkowskiSign μ *
            ((partialCoord μ φ y).re * (partialCoord 0 φ y).re +
              (partialCoord μ φ y).im * (partialCoord 0 φ y).im) -
          if μ = 0 then
            complexKineticTerm φ y + (1 / 2 : ℝ) * (-2 : ℝ) * (Complex.normSq (φ y)) ^ 2
          else 0
    x ∈ Ω ∧
    (∀ y ∈ Ω, ContDiffAt ℝ 2 φ y) ∧
    IsComplexNonlinearSolOn 0 (complexPhi4Coupling (-2)) Ω φ ∧
    TauCeti.PDE.divVec T_printed x = -8 ∧
    ¬ IsConservedCurrentOn Ω T_printed := by
  intro Ω φ x T_printed
  rcases complex_inv_coord0_facts with ⟨hcd, hpc, hsol⟩
  have hxΩ : x ∈ Ω := by simp [Ω, x]
  have hmem : Ω ∈ 𝓝 x :=
    (isOpen_lt continuous_const
      (EuclideanSpace.proj (0 : Fin 4) :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous).mem_nhds hxΩ
  have hev : T_printed =ᶠ[𝓝 x]
      fun y ↦ (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ ↦
        if μ = 0 then 2 * ((y 0) ^ 4)⁻¹ else 0 := by
    filter_upwards [hmem] with y hy
    ext μ
    change (2 * minkowskiSign μ *
        ((partialCoord μ φ y).re * (partialCoord 0 φ y).re +
          (partialCoord μ φ y).im * (partialCoord 0 φ y).im) -
        if μ = 0 then
          complexKineticTerm φ y + (1 / 2 : ℝ) * (-2 : ℝ) * (Complex.normSq (φ y)) ^ 2
        else 0) = if μ = 0 then 2 * ((y 0) ^ 4)⁻¹ else 0
    have hpc0 : partialCoord 0 φ y = (((-((y 0) ^ 2)⁻¹ : ℝ) : ℂ)) := by simpa using hpc y hy 0
    have hpc_ne : ∀ α : Fin 4, α ≠ 0 → partialCoord α φ y = 0 := fun α hα ↦ by
      simpa [hα] using hpc y hy α
    have hns : Complex.normSq (φ y) = ((y 0) ^ 2)⁻¹ := by
      have h1 : φ y = (((y 0)⁻¹ : ℝ) : ℂ) := by simp [φ]
      rw [h1, Complex.normSq_ofReal]; ring
    by_cases hμ : μ = 0
    · subst hμ
      rw [complexKineticTerm_def, Fin.sum_univ_four, hpc0, hpc_ne 1 (by decide),
        hpc_ne 2 (by decide), hpc_ne 3 (by decide), hns, minkowskiSign_zero4]
      simp only [↓reduceIte, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, Complex.zero_im]
      rw [← inv_pow]; ring
    · rw [hpc_ne μ hμ]; simp [hμ]
  have hx0 : x 0 ≠ 0 := by simp [x]
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * (t ^ 4)⁻¹) (-8) (x 0) := by
    convert (hasDerivAt_inv_pow 4 hx0).const_mul 2 using 1
    simp [x]; norm_num
  have hdiv : TauCeti.PDE.divVec T_printed x = -8 := by
    rw [divVec_congr_eventuallyEq hev, divVec_coord0_only hd.differentiableAt, hd.deriv]
  refine ⟨hxΩ, hcd, hsol, hdiv, ?_⟩
  intro hbad
  have h0 := (isConservedCurrentOn_iff _ _).mp hbad x hxΩ
  rw [hdiv] at h0; norm_num at h0

/-- On-shell counterexample to the printed `+ δ^α_μ L` sign in the complex massless `|φ|⁴`
dilatation current: on `complexPhi4PlaneWave` (`v₄ = 1`), the printed current differs from
`complexPhi4CurrentJ` by `+ y` and has divergence `4 ≠ 0` at `0`. -/
theorem counterexample_complexPhi4J_printed_sign :
    let φ := complexPhi4PlaneWave
    let J_printed : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y ↦
      (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ ↦
        2 * minkowskiSign μ *
            ((φ y).re * (partialCoord μ φ y).re + (φ y).im * (partialCoord μ φ y).im) +
          ∑ α : Fin 4, y α *
            (2 * minkowskiSign μ *
                ((partialCoord μ φ y).re * (partialCoord α φ y).re +
                  (partialCoord μ φ y).im * (partialCoord α φ y).im) +
              if μ = α then complexNonlinearLagrangian 0 (complexPhi4Coupling 1) φ y else 0)
    ContDiff ℝ 2 φ ∧
    IsComplexNonlinearSolOn 0 (complexPhi4Coupling 1) Set.univ φ ∧
    TauCeti.PDE.divVec J_printed 0 = 4 ∧
    ¬ IsConservedCurrentOn Set.univ J_printed := by
  intro φ J_printed
  rcases complexPhi4_planeWave_witness with ⟨hcd, hsol, _, _, _, _, _⟩
  have hcurr : J_printed = fun y ↦ (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ ↦
      (if μ = 0 then (5 / 2 : ℝ) else (1 / 2 : ℝ)) * y μ := by
    funext y; ext μ
    change (2 * minkowskiSign μ *
        ((φ y).re * (partialCoord μ φ y).re + (φ y).im * (partialCoord μ φ y).im) +
        ∑ α : Fin 4, y α *
          (2 * minkowskiSign μ *
              ((partialCoord μ φ y).re * (partialCoord α φ y).re +
                (partialCoord μ φ y).im * (partialCoord α φ y).im) +
            if μ = α then complexNonlinearLagrangian 0 (complexPhi4Coupling 1) φ y else 0)) =
      (if μ = 0 then (5 / 2 : ℝ) else (1 / 2 : ℝ)) * y μ
    have hL := complexPhi4PlaneWave_lagrangian y
    have hsum :
        (∑ α : Fin 4, y α *
          (2 * minkowskiSign μ *
              ((partialCoord μ φ y).re * (partialCoord α φ y).re +
                (partialCoord μ φ y).im * (partialCoord α φ y).im) +
            if μ = α then complexNonlinearLagrangian 0 (complexPhi4Coupling 1) φ y else 0)) =
        (∑ α : Fin 4, y α * complexEnergyMomentumTensor 0 (complexPhi4Coupling 1) φ y μ α) +
          y μ := by
      have hterm : ∀ α : Fin 4,
          y α * (2 * minkowskiSign μ *
              ((partialCoord μ φ y).re * (partialCoord α φ y).re +
                (partialCoord μ φ y).im * (partialCoord α φ y).im) +
              if μ = α then complexNonlinearLagrangian 0 (complexPhi4Coupling 1) φ y else 0) =
          y α * complexEnergyMomentumTensor 0 (complexPhi4Coupling 1) φ y μ α +
            if μ = α then y α else 0 := fun α ↦ by
        rw [complexEnergyMomentumTensor_def, hL]; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib]; simp
    have hJ := complexPhi4PlaneWave_J y μ
    rw [complexPhi4CurrentJ_apply] at hJ
    rw [hsum, ← add_assoc, hJ]
    split_ifs <;> ring
  have hdiff : ∀ μ : Fin 4, DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        (if μ = 0 then (5 / 2 : ℝ) else (1 / 2 : ℝ)) * y μ) 0 := fun μ ↦
    (diff_coord μ 0).const_mul _
  have hdiv : TauCeti.PDE.divVec J_printed 0 = 4 := by
    rw [hcurr, divVec_mk hdiff]
    have hterm : ∀ μ : Fin 4,
        partialCoord μ (fun y : EuclideanSpace ℝ (Fin 4) ↦
          (if μ = 0 then (5 / 2 : ℝ) else (1 / 2 : ℝ)) * y μ) 0 =
          if μ = 0 then (5 / 2 : ℝ) else (1 / 2 : ℝ) := fun μ ↦ by
      rw [partialCoord_const_mul μ _ _ (diff_coord μ 0), partialCoord_coord_self, mul_one]
    simp_rw [hterm, Fin.sum_univ_four]; norm_num
  refine ⟨hcd, hsol, hdiv, ?_⟩
  intro hbad
  have h0 := (isConservedCurrentOn_iff _ _).mp hbad 0 (Set.mem_univ 0)
  rw [hdiv] at h0; norm_num at h0

/-- On-shell counterexample to the printed `(1 / 2) η^{μν} |φ|²` coefficient in the complex
massless `|φ|⁴` tensor current `H^{μν}`: on `Ω = {x | 0 < x⁰}` with `φ(x) = (x⁰)⁻¹` and
`v₄ = -2`, the printed `ν = 0` current (using the repaired `T` and `J`) has divergence `1 ≠ 0`
at `x = e₀`. -/
theorem counterexample_complexPhi4H_printed_coeff :
    let Ω : Set (EuclideanSpace ℝ (Fin 4)) := {x | 0 < x 0}
    let φ : EuclideanSpace ℝ (Fin 4) → ℂ := fun y ↦ ((y 0)⁻¹ : ℂ)
    let x : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (0 : Fin 4) 1
    let H_printed : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y ↦
      (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ ↦
        (1 / 2 : ℝ) * minkowskiMetric 4 μ 0 * Complex.normSq (φ y) +
          (1 / 2 : ℝ) * minkowskiInner y y *
            (minkowskiSign (0 : Fin 4) *
              complexEnergyMomentumTensor 0 (complexPhi4Coupling (-2)) φ y μ 0) -
          y 0 * complexPhi4CurrentJ (-2) φ y μ
    x ∈ Ω ∧
    (∀ y ∈ Ω, ContDiffAt ℝ 2 φ y) ∧
    IsComplexNonlinearSolOn 0 (complexPhi4Coupling (-2)) Ω φ ∧
    TauCeti.PDE.divVec H_printed x = 1 ∧
    ¬ IsConservedCurrentOn Ω H_printed := by
  intro Ω φ x H_printed
  rcases complex_inv_coord0_facts with ⟨hcd, hpc, hsol⟩
  have hxΩ : x ∈ Ω := by simp [Ω, x]
  have hmem : Ω ∈ 𝓝 x :=
    (isOpen_lt continuous_const
      (EuclideanSpace.proj (0 : Fin 4) :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous).mem_nhds hxΩ
  have hev : H_printed =ᶠ[𝓝 x]
      fun y ↦ (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ ↦
        if μ = 0 then (5 / 2 : ℝ) * ((y 0) ^ 2)⁻¹ else 2 * ((y 0) ^ 3)⁻¹ * y μ := by
    filter_upwards [hmem] with y hy
    ext μ
    change ((1 / 2 : ℝ) * minkowskiMetric 4 μ 0 * Complex.normSq (φ y) +
        (1 / 2 : ℝ) * minkowskiInner y y *
          (minkowskiSign (0 : Fin 4) *
            complexEnergyMomentumTensor 0 (complexPhi4Coupling (-2)) φ y μ 0) -
        y 0 * complexPhi4CurrentJ (-2) φ y μ) =
      if μ = 0 then (5 / 2 : ℝ) * ((y 0) ^ 2)⁻¹ else 2 * ((y 0) ^ 3)⁻¹ * y μ
    have hpc0 : partialCoord 0 φ y = (((-((y 0) ^ 2)⁻¹ : ℝ) : ℂ)) := by simpa using hpc y hy 0
    have hpc_ne : ∀ α : Fin 4, α ≠ 0 → partialCoord α φ y = 0 := fun α hα ↦ by
      simpa [hα] using hpc y hy α
    have hφ_ofReal : φ y = (((y 0)⁻¹ : ℝ) : ℂ) := by simp [φ]
    have hns : Complex.normSq (φ y) = ((y 0) ^ 2)⁻¹ := by
      rw [hφ_ofReal, Complex.normSq_ofReal]; ring
    have hL : complexNonlinearLagrangian 0 (complexPhi4Coupling (-2)) φ y =
        2 * ((y 0) ^ 4)⁻¹ := by
      rw [complexNonlinearLagrangian_def, complexKineticTerm_def, complexNonlinearPotential_phi4,
        Fin.sum_univ_four, hpc0, hpc_ne 1 (by decide), hpc_ne 2 (by decide),
        hpc_ne 3 (by decide), hns, minkowskiSign_zero4]
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im]
      rw [← inv_pow]; ring
    have hT : ∀ α β : Fin 4,
        complexEnergyMomentumTensor 0 (complexPhi4Coupling (-2)) φ y α β =
          if α = β then (if α = 0 then 0 else -(2 * ((y 0) ^ 4)⁻¹)) else 0 := fun α β ↦ by
      rw [complexEnergyMomentumTensor_def, hL]
      by_cases hα : α = 0
      · subst hα
        by_cases hβ : (0 : Fin 4) = β
        · subst hβ
          rw [hpc0, minkowskiSign_zero4]
          simp only [↓reduceIte, Complex.ofReal_re, Complex.ofReal_im]
          rw [← inv_pow]; ring
        · rw [hpc_ne β (Ne.symm hβ)]; simp [hβ]
      · rw [hpc_ne α hα]
        by_cases hαβ : α = β
        · subst hαβ; simp [hα]
        · simp [hαβ]
    have hy0 : y 0 ≠ 0 := ne_of_gt hy
    rw [complexPhi4CurrentJ_apply, hT μ 0, hns, hφ_ofReal]
    have hsum : (∑ α : Fin 4,
        y α * complexEnergyMomentumTensor 0 (complexPhi4Coupling (-2)) φ y μ α) =
        if μ = 0 then 0 else -(2 * ((y 0) ^ 4)⁻¹) * y μ := by
      rw [Finset.sum_eq_single μ]
      · rw [hT μ μ]; simp only [↓reduceIte]; split_ifs <;> ring
      · intro α _ hα; rw [hT μ α]; simp [Ne.symm hα]
      · intro hmem; exact (hmem (Finset.mem_univ μ)).elim
    rw [hsum]
    by_cases hμ : μ = 0
    · subst hμ
      rw [hpc0, minkowskiMetric_apply, minkowskiSign_zero4]
      simp only [↓reduceIte, Complex.ofReal_re, Complex.ofReal_im]
      field_simp [hy0]; ring
    · rw [hpc_ne μ hμ, minkowskiMetric_apply]
      simp only [hμ, ↓reduceIte, Complex.zero_re, Complex.zero_im]
      field_simp [hy0]; ring
  have hdiff : ∀ μ : Fin 4, DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        if μ = 0 then (5 / 2 : ℝ) * ((y 0) ^ 2)⁻¹ else 2 * ((y 0) ^ 3)⁻¹ * y μ) x := fun μ ↦ by
    by_cases hμ : μ = 0
    · subst hμ; exact (diff_inv_pow_coord0 2 (by simp [x])).const_mul _
    · simp only [hμ, ↓reduceIte]
      exact ((diff_inv_pow_coord0 3 (by simp [x])).const_mul 2).mul (diff_coord μ x)
  have hdiv : TauCeti.PDE.divVec H_printed x = 1 := by
    rw [divVec_congr_eventuallyEq hev, divVec_mk hdiff, Fin.sum_univ_four]
    have h0 : partialCoord 0 (fun y : EuclideanSpace ℝ (Fin 4) ↦ (5 / 2 : ℝ) * ((y 0) ^ 2)⁻¹) x =
        -5 := by
      rw [partialCoord_const_mul 0 _ _ (diff_inv_pow_coord0 2 (by simp [x])),
        partialCoord_inv_pow_coord0 2 0 (by simp [x])]
      simp [x]
    have hne : ∀ μ : Fin 4, μ ≠ 0 →
        partialCoord μ (fun y : EuclideanSpace ℝ (Fin 4) ↦ 2 * ((y 0) ^ 3)⁻¹ * y μ) x = 2 :=
      fun μ hμ ↦ by
        rw [partialCoord_mul μ
            ((diff_inv_pow_coord0 3 (by simp [x])).const_mul 2) (diff_coord μ x),
          partialCoord_const_mul μ 2 _ (diff_inv_pow_coord0 3 (by simp [x])),
          partialCoord_inv_pow_coord0 3 μ (by simp [x]), partialCoord_coord_self]
        simp [hμ, x]
    simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]
    rw [h0, hne 1 (by decide), hne 2 (by decide), hne 3 (by decide)]
    norm_num
  refine ⟨hxΩ, hcd, hsol, hdiv, ?_⟩
  intro hbad
  have h0 := (isConservedCurrentOn_iff _ _).mp hbad x hxΩ
  rw [hdiv] at h0; norm_num at h0

/-- On-shell counterexamples to the printed complex massless `|φ|⁴` modulus formula on
`complexPhi4PlaneWave` (`v₄ = 1`):
(a) using the repaired `H, T, J`, the printed right-hand side evaluates at `0` to
`√2 ≠ 1 = ‖φ 0‖`;
(b) using the printed `(1 / 2) η^{μν} |φ|²` tensor `H`, the printed radicand at `x = e₀` is `-2`,
so the printed right-hand side evaluates to `0 ≠ 1 = ‖φ e₀‖`. -/
theorem counterexample_complexPhi4Dist_printed :
    let φ := complexPhi4PlaneWave
    let x₁ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (0 : Fin 4) 1
    let H_printed (ν : Fin 4) (y : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) : ℝ :=
      (1 / 2 : ℝ) * minkowskiMetric 4 μ ν * Complex.normSq (φ y) +
        (1 / 2 : ℝ) * minkowskiInner y y *
          (minkowskiSign ν *
            complexEnergyMomentumTensor 0 (complexPhi4Coupling 1) φ y μ ν) -
        y ν * complexPhi4CurrentJ 1 φ y μ
    let printedA : ℝ := (1 / 2 : ℝ) * Real.sqrt
      (2 * (∑ μ : Fin 4, minkowskiSign μ * complexPhi4CurrentH 1 φ μ 0 μ) -
        minkowskiInner (0 : EuclideanSpace ℝ (Fin 4)) 0 *
          (∑ μ : Fin 4, complexEnergyMomentumTensor 0 (complexPhi4Coupling 1) φ 0 μ μ) -
        2 * minkowskiInner (0 : EuclideanSpace ℝ (Fin 4)) (complexPhi4CurrentJ 1 φ 0))
    let radB : ℝ :=
      2 * (∑ μ : Fin 4, minkowskiSign μ * H_printed μ x₁ μ) -
        minkowskiInner x₁ x₁ *
          (∑ μ : Fin 4, complexEnergyMomentumTensor 0 (complexPhi4Coupling 1) φ x₁ μ μ) -
        2 * minkowskiInner x₁ (complexPhi4CurrentJ 1 φ x₁)
    ContDiff ℝ 2 φ ∧
    IsComplexNonlinearSolOn 0 (complexPhi4Coupling 1) Set.univ φ ∧
    ‖φ 0‖ = 1 ∧ printedA = Real.sqrt 2 ∧ ‖φ 0‖ ≠ printedA ∧
    ‖φ x₁‖ = 1 ∧ radB = -2 ∧ (1 / 2 : ℝ) * Real.sqrt radB = 0 ∧
    ‖φ x₁‖ ≠ (1 / 2 : ℝ) * Real.sqrt radB := by
  intro φ x₁ H_printed printedA radB
  rcases complexPhi4_planeWave_witness with ⟨hcd, hsol, _, _, _, _, _⟩
  have hnorm_eq : ∀ y, ‖φ y‖ = 1 := fun y ↦ by
    have hns := complexPhi4PlaneWave_normSq y
    rw [Complex.normSq_eq_norm_sq] at hns
    nlinarith [norm_nonneg (φ y)]
  have hH0 : (∑ μ : Fin 4, minkowskiSign μ * complexPhi4CurrentH 1 φ μ 0 μ) = 4 := by
    have hterm : ∀ μ : Fin 4, minkowskiSign μ * complexPhi4CurrentH 1 φ μ 0 μ = 1 := fun μ ↦ by
      rw [complexPhi4CurrentH_apply, minkowskiMetric_apply, complexPhi4PlaneWave_normSq]
      simp only [↓reduceIte, minkowskiInner_zero_left, mul_zero, zero_mul, add_zero,
        PiLp.zero_apply, sub_zero, mul_one]
      exact minkowskiSign_mul_self μ
    simp_rw [hterm]; norm_num
  have hpartA : printedA = Real.sqrt 2 := by
    dsimp only [printedA]
    rw [hH0, minkowskiInner_zero_left, minkowskiInner_zero_left]
    have h8 : (2 * (4 : ℝ) - 0 *
        (∑ μ : Fin 4, complexEnergyMomentumTensor 0 (complexPhi4Coupling 1) φ 0 μ μ) -
        2 * 0) = 2 ^ 2 * 2 := by ring
    rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  have hx1J : minkowskiInner x₁ (complexPhi4CurrentJ 1 φ x₁) = 3 / 2 := by
    rw [minkowskiInner_def, Fin.sum_univ_four]
    dsimp only [φ]
    simp_rw [complexPhi4PlaneWave_J]
    simp [x₁, minkowskiSign_zero4]
  have htrH_printed :
      (∑ μ : Fin 4, minkowskiSign μ * H_printed μ x₁ μ) =
        2 + (1 / 2 : ℝ) * minkowskiInner x₁ x₁ *
            (∑ μ : Fin 4, complexEnergyMomentumTensor 0 (complexPhi4Coupling 1) φ x₁ μ μ) -
          minkowskiInner x₁ (complexPhi4CurrentJ 1 φ x₁) := by
    have hterm : ∀ μ : Fin 4,
        minkowskiSign μ * H_printed μ x₁ μ =
          (1 / 2 : ℝ) +
            (1 / 2 : ℝ) * minkowskiInner x₁ x₁ *
              complexEnergyMomentumTensor 0 (complexPhi4Coupling 1) φ x₁ μ μ -
            minkowskiSign μ * x₁ μ * complexPhi4CurrentJ 1 φ x₁ μ := fun μ ↦ by
      dsimp only [H_printed]
      rw [minkowskiMetric_apply, complexPhi4PlaneWave_normSq]
      simp only [↓reduceIte, mul_one]
      have hs := minkowskiSign_mul_self μ
      linear_combination (1 / 2 : ℝ) * hs +
        (1 / 2 : ℝ) * minkowskiInner x₁ x₁ *
          complexEnergyMomentumTensor 0 (complexPhi4Coupling 1) φ x₁ μ μ * hs
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← minkowskiInner_def]
    norm_num
  have hradB : radB = -2 := by dsimp only [radB]; rw [htrH_printed, hx1J]; ring
  have hpartB : (1 / 2 : ℝ) * Real.sqrt radB = 0 := by
    rw [hradB, Real.sqrt_eq_zero_of_nonpos (by norm_num), mul_zero]
  exact ⟨hcd, hsol, hnorm_eq 0, hpartA, by rw [hnorm_eq 0, hpartA]; exact one_ne_sqrt_two,
    hnorm_eq x₁, hradB, hpartB, by rw [hnorm_eq x₁, hpartB]; norm_num⟩

end Discrepancy5

/-! ### Discrepancy 6: Mixed vs. Contravariant Tensor in Dissipative Klein-Gordon Current -/

section Discrepancy6

/-- On-shell counterexample to replacing the contravariant energy-momentum tensor `T_L^{μν}` with
the mixed tensor `T^μ_{L,ν}` in the dissipative Klein-Gordon current: for `h = e₁`, `h⁻¹ = -e₁`,
`U(u) = (1/2) u²`, and `φ(x) = cos(x⁰)`, the printed current has divergence `-2 ≠ 0` at `0`. -/
theorem counterexample_dissipativeKG_printed_current :
    let h : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (1 : Fin 4) 1
    let hInv : EuclideanSpace ℝ (Fin 4) := -h
    let U : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ 2
    let φ : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ Real.cos (x 0)
    let j_printed : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y ↦
      (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ ↦
        Real.exp ⟪h, y⟫_ℝ *
          (φ y * (minkowskiSign μ * partialCoord μ φ y) +
            2 * ∑ ν : Fin 4,
              hInv ν * energyMomentumTensor (canonicalLagrangian U) φ y μ ν)
    minkowskiInner h hInv = 1 ∧
    IsPosHomogeneous 2 U ∧
    (∀ y, ContDiffAt ℝ 2 U (φ y)) ∧
    (∀ y, ContDiffAt ℝ 2 φ y) ∧
    IsEulerLagrangeSolOn (dissipativeLagrangian h U) Set.univ φ ∧
    TauCeti.PDE.divVec j_printed 0 = -2 ∧
    ¬ IsConservedCurrentOn Set.univ j_printed := by
  intro h hInv U φ j_printed
  have hhInv : minkowskiInner h hInv = 1 := by
    simp [minkowskiInner_def, h, hInv, minkowskiSign_def]
  have hhom : IsPosHomogeneous 2 U := by
    rw [isPosHomogeneous_iff]
    intro u s _
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; dsimp only [U]; ring
  have hU_cd : ∀ y, ContDiffAt ℝ 2 U (φ y) := fun _ ↦ contDiffAt_const.mul (contDiffAt_id.pow 2)
  have hsol : IsEulerLagrangeSolOn (dissipativeLagrangian h U) Set.univ φ := by
    rw [isEulerLagrangeSolOn_iff]
    intro y _
    rw [eulerLagrangeOp_dissipativeLagrangian h (hasDerivAt_half_sq _).differentiableAt
        (contDiffAt_cos_coord0 2 y),
      dalembertian_cos_coord0, (hasDerivAt_half_sq _).deriv]
    have hinner : minkowskiInner h (spacetimeGrad φ y) = 0 := by
      rw [minkowskiInner_def, Fin.sum_univ_four]; simp [h, φ, partialCoord_cos_coord0]
    rw [hinner]; dsimp only [φ]; ring
  let g₀ : ℝ → ℝ := fun t ↦ -(Real.cos t * Real.sin t)
  let g₁ : ℝ → ℝ := fun t ↦ Real.sin t ^ 2 - Real.cos t ^ 2
  have hcurr : j_printed = fun y ↦ (EuclideanSpace.equiv (Fin 4) ℝ).symm fun μ ↦
      if μ = 0 then Real.exp (y 1) * g₀ (y 0)
      else if μ = 1 then Real.exp (y 1) * g₁ (y 0) else 0 := by
    funext y; ext μ
    change Real.exp ⟪h, y⟫_ℝ *
        (φ y * (minkowskiSign μ * partialCoord μ φ y) +
          2 * ∑ ν : Fin 4, hInv ν * energyMomentumTensor (canonicalLagrangian U) φ y μ ν) =
      if μ = 0 then Real.exp (y 1) * g₀ (y 0)
      else if μ = 1 then Real.exp (y 1) * g₁ (y 0) else 0
    have hhy : ⟪h, y⟫_ℝ = y 1 := by rw [inner_eq_sum_mul, Fin.sum_univ_four]; simp [h]
    have hL : lagrangianEval (canonicalLagrangian U) φ y = (1 / 2 : ℝ) * g₁ (y 0) := by
      rw [lagrangianEval_def, canonicalLagrangian_apply, minkowskiInner_def, Fin.sum_univ_four]
      simp [U, φ, partialCoord_cos_coord0, minkowskiSign_zero4, g₁]; ring
    have hsum : (∑ ν : Fin 4, hInv ν * energyMomentumTensor (canonicalLagrangian U) φ y μ ν) =
        if μ = 1 then (1 / 2 : ℝ) * g₁ (y 0) else 0 := by
      rw [Finset.sum_eq_single (1 : Fin 4)]
      · rw [energyMomentumTensor_def, hL]
        simp only [hInv, h, PiLp.neg_apply, φ, partialCoord_cos_coord0,
          show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_sub]
        by_cases hμ1 : μ = 1
        · subst hμ1; simp
        · simp [hμ1]
      · intro ν _ hν; simp [hInv, h, hν]
      · intro hmem; exact (hmem (Finset.mem_univ 1)).elim
    rw [hhy, hsum]
    by_cases hμ0 : μ = 0
    · subst hμ0; simp [φ, partialCoord_cos_coord0, minkowskiSign_zero4, g₀]
    · by_cases hμ1 : μ = 1
      · subst hμ1; simp [φ, partialCoord_cos_coord0]
      · simp [hμ0, hμ1, φ, partialCoord_cos_coord0]
  have hexp : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.exp (y 1)) 0 :=
    Real.differentiableAt_exp.comp
      (f := fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1) 0 (diff_coord 1 0)
  have hg₀_d : HasDerivAt g₀ (-1) ((0 : EuclideanSpace ℝ (Fin 4)) 0) := by
    rw [PiLp.zero_apply]
    convert ((Real.hasDerivAt_cos (0 : ℝ)).mul (Real.hasDerivAt_sin 0)).fun_neg using 1
    simp
  have hg₁_d : DifferentiableAt ℝ g₁ ((0 : EuclideanSpace ℝ (Fin 4)) 0) :=
    (Real.differentiableAt_sin.pow 2).fun_sub (Real.differentiableAt_cos.pow 2)
  have hg₀_comp : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ g₀ (y 0)) 0 :=
    hg₀_d.differentiableAt.comp (f := fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) 0 (diff_coord 0 0)
  have hg₁_comp : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ g₁ (y 0)) 0 :=
    hg₁_d.comp (f := fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) 0 (diff_coord 0 0)
  have hdiff : ∀ μ : Fin 4, DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        if μ = 0 then Real.exp (y 1) * g₀ (y 0)
        else if μ = 1 then Real.exp (y 1) * g₁ (y 0) else 0) 0 := fun μ ↦ by
    by_cases hμ0 : μ = 0
    · subst hμ0; simp only [↓reduceIte]; exact hexp.fun_mul hg₀_comp
    · by_cases hμ1 : μ = 1
      · subst hμ1; simp only [hμ0, ↓reduceIte]; exact hexp.fun_mul hg₁_comp
      · simp [hμ0, hμ1]
  have hdiv : TauCeti.PDE.divVec j_printed 0 = -2 := by
    rw [hcurr, divVec_mk hdiff, Fin.sum_univ_four]
    simp only [Fin.isValue, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
      partialCoord_const, add_zero]
    rw [partialCoord_mul 0 hexp hg₀_comp, partialCoord_mul 1 hexp hg₁_comp,
      partialCoord_comp_coord0 0 hg₀_d.differentiableAt, hg₀_d.deriv,
      partialCoord_comp_coord0 1 hg₁_d,
      partialCoord_comp_real 1 Real.differentiableAt_exp (diff_coord 1 0),
      Real.deriv_exp, partialCoord_coord_self]
    simp [g₀, g₁]; norm_num
  refine ⟨hhInv, hhom, hU_cd, contDiffAt_cos_coord0 2, hsol, hdiv, ?_⟩
  intro hbad
  have h0 := (isConservedCurrentOn_iff _ _).mp hbad 0 (Set.mem_univ 0)
  rw [hdiv] at h0; norm_num at h0

end Discrepancy6

end Papers.arxiv_2208_04442
