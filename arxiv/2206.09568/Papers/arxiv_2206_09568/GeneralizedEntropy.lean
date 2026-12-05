module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuan Anh Dao, Murtazo Nazarov, "Monolithic
   parabolic regularization of the MHD equations and entropy principles", arXiv:2206.09568,
   https://arxiv.org/abs/2206.09568, DOI: https://doi.org/10.1016/j.cma.2022.115269. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09568.ContactAndNumerical
public import Papers.arxiv_2206_09568.ConvexEntropy
public import Papers.arxiv_2206_09568.MinimumEntropy
public import Papers.arxiv_2206_09568.Positivity

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Generalized Entropy, Minimum Entropy Principle, and Joint MHD Witness (`arXiv:2206.09568`)

Continuous PDE analysis of the monolithic parabolic regularization of ideal MHD in Tuan Anh Dao
and Murtazo Nazarov (*Monolithic parabolic regularization of the MHD equations and entropy
principles*, `arXiv:2206.09568`, `manuscript.tex`):

1. **Guermond–Popov error form and generalized entropy inequalities**: `mhdJ2`, decomposition into
   the `gpErrorMatrix` sum, `mhdJ2 ≤ 0`, generalized entropy balance and dissipation inequalities
   in `ρ f(s)` and `S = -ρ f(s)` forms, and Hessian-definiteness corollaries.
2. **Non-circular combined positivity and minimum entropy principle**:
   `minimum_entropy_principle_of_nonneg_initial` derives strict positivity and positive essential
   infimum of density from `0 ≤ ρ(0, ·)` and an exterior lower bound before invoking the minimum
   entropy principle.
3. **Joint intended-domain non-vacuity witness**: simultaneous verification on `gaussianPulseMhd`
   (and a 3D witness with `u₀ ≠ 0`, `B₀ ≠ 0`) of monolithic MHD satisfaction, admissibility,
   positive essential infimum of density, thermodynamic convexity and EOS identity, strict minimum
   entropy increase, strict convexity of `-ρ s` and `ρ exp(-α s)`, and generalized entropy
   inequalities everywhere on `(0, ∞) × ℝ^d`.

## Main declarations

- **Error form and generalized entropy inequalities**: `mhdJ2`, `mhdJ2_def`, `mhdJ2_zero`,
  `mhdJ2_eq_sum_gpErrorMatrix`, `mhdJ2_nonpos`,
  `generalized_entropy_balance_of_isMonolithicMhdOn`,
  `generalized_entropy_inequality_of_isMonolithicMhdOn`,
  `mhdGeneralizedEntropy_dissipation_le_zero`,
  `mhdGeneralizedEntropy_dissipation_le_zero_of_strictPosDef_hessian`,
  `posSemidef_hessian_mhdGeneralizedEntropy_iff`,
  `mhdGeneralizedEntropy_dissipation_le_zero_of_posSemidef_hessian`.
- **Combined positivity and minimum entropy principle**:
  `minimum_entropy_principle_of_nonneg_initial`.
- **Joint intended-domain non-vacuity witnesses**: `gaussianPulseMhd_joint_witness`,
  `gaussianPulseMhd_3d_concrete_witness`.

## Source correspondence

- Section 3.3 (`manuscript.tex`, lines 447–490, Theorem 3.5 "entropy inequalities",
  Theorem 3.4 `\label{theorem:convex_entropy}`, Lemma 4 `\label{lemma:M_negative_definite}`):
  `mhdJ2`–`mhdGeneralizedEntropy_dissipation_le_zero_of_strictPosDef_hessian`.
- Sections 3.1–3.2 (Theorem 3.1 `\label{theorem:positivity_density}`, Theorem 3.2 "Minimum entropy
  principle"): `minimum_entropy_principle_of_nonneg_initial`.
- Section 4.5.1: `gaussianPulseMhd_joint_witness`,
  `gaussianPulseMhd_3d_concrete_witness`.

## Formalization Notes

- In `manuscript.tex` (Section 3.3, line 462), the prose writes "Multiplying the density equation
  `(3.3)` with $\rho$", whereas lines 465–466 multiply by $f(s)$
  (`generalized_entropy_balance_of_isMonolithicMhdOn`).
- In `manuscript.tex` (Section 3.3, line 469), `< f'(s) J_2` should read `≤ f'(s) J_2` since
  equality holds when `∇s = 0` (`generalized_entropy_inequality_of_isMonolithicMhdOn`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_09568

open Filter InnerProductSpace Laplacian Matrix Set Thermodynamics
open scoped Gradient Topology

/-! ### Local calculus and regularity helpers -/

private lemma differentiableAt_spaceGrad {d : ℕ} {ϕ : Vec d → ℝ} {x : Vec d}
    (hϕ : ContDiffAt ℝ 2 ϕ x) : DifferentiableAt ℝ (spaceGrad ϕ) x := by
  have hϕ1 := (hϕ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [show spaceGrad ϕ = (InnerProductSpace.toDual ℝ (Vec d)).symm ∘ fderiv ℝ ϕ from
    funext fun y ↦ by rw [spaceGrad_def]; rfl]
  exact (InnerProductSpace.toDual ℝ (Vec d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    |>.differentiableAt.comp x hϕ1

private lemma spaceDiv_congr_nhds {d : ℕ} {v w : Vec d → Vec d} {x : Vec d}
    (h : v =ᶠ[𝓝 x] w) : spaceDiv v x = spaceDiv w x := by
  simp only [spaceDiv_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (fun y ↦ v y i) =ᶠ[𝓝 x] fun y ↦ w y i :=
    h.mono fun y hy ↦ congrArg (fun u : Vec d ↦ u i) hy
  rw [hi.fderiv_eq]

private lemma spaceGrad_mul {d : ℕ} {f g : Vec d → ℝ} {x : Vec d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spaceGrad (fun y ↦ f y * g y) x = g x • spaceGrad f x + f x • spaceGrad g x := by
  ext i; simp only [spaceGrad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [fderiv_fun_mul hf hg, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]; ring

private lemma spaceGrad_neg {d : ℕ} (f : Vec d → ℝ) (x : Vec d) :
    spaceGrad (fun y ↦ -f y) x = -spaceGrad f x := by
  ext i; simp only [spaceGrad_apply, PiLp.neg_apply, fderiv_fun_neg, neg_apply]

private lemma spaceGrad_const_mul {d : ℕ} (c : ℝ) {f : Vec d → ℝ} {x : Vec d}
    (hf : DifferentiableAt ℝ f x) : spaceGrad (fun y ↦ c * f y) x = c • spaceGrad f x := by
  ext i; simp only [spaceGrad_apply, PiLp.smul_apply, smul_eq_mul]
  rw [fderiv_const_mul hf, smul_apply, smul_eq_mul]

private lemma spaceGrad_comp_real {d : ℕ} {f : ℝ → ℝ} {g : Vec d → ℝ} {x : Vec d}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) :
    spaceGrad (fun y ↦ f (g y)) x = deriv f (g x) • spaceGrad g x := by
  ext i; simp only [spaceGrad_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show (fun y ↦ f (g y)) = f ∘ g from rfl,
    (hf.hasDerivAt.comp_hasFDerivAt x hg.hasFDerivAt).fderiv, smul_apply, smul_eq_mul]

private lemma spaceDiv_const_mul_spaceGrad {d : ℕ} (c : ℝ) {ϕ ψ : Vec d → ℝ} {x : Vec d}
    (hϕ : DifferentiableAt ℝ ϕ x) (hψ : ContDiffAt ℝ 2 ψ x) :
    spaceDiv (fun y ↦ (c * ϕ y) • spaceGrad ψ y) x =
      c * ⟪spaceGrad ϕ x, spaceGrad ψ x⟫_ℝ + c * ϕ x * Δ ψ x := by
  rw [spaceDiv_smul_vec (hϕ.const_mul c) (differentiableAt_spaceGrad hψ),
    ← spaceGrad_inner_eq_fderiv, spaceGrad_const_mul c hϕ, real_inner_smul_left,
    spaceDiv_spaceGrad_eq_laplacian hψ]

private lemma mhdSpecificInternalEnergy_diff_time {d : ℕ} {U : ℝ → Vec d → MhdState d}
    {t : ℝ} {x : Vec d} (hρ_ne : mhdDensity (U t x) ≠ 0)
    (hρt : DifferentiableAt ℝ (fun τ ↦ mhdDensity (U τ x)) t)
    (hmt : DifferentiableAt ℝ (fun τ ↦ mhdMomentum (U τ x)) t)
    (hEt : DifferentiableAt ℝ (fun τ ↦ mhdTotalEnergy (U τ x)) t)
    (hBt : DifferentiableAt ℝ (fun τ ↦ mhdMagnetic (U τ x)) t) :
    DifferentiableAt ℝ (fun τ ↦ mhdSpecificInternalEnergy (U τ x)) t := by
  have hu : DifferentiableAt ℝ (fun τ ↦ mhdVelocity (U τ x)) t := by
    rw [show (fun τ ↦ mhdVelocity (U τ x)) = fun τ ↦ (mhdDensity (U τ x))⁻¹ • mhdMomentum (U τ x)
      from funext fun τ ↦ mhdVelocity_def _]
    exact (hρt.inv hρ_ne).smul hmt
  rw [show (fun τ ↦ mhdSpecificInternalEnergy (U τ x)) = fun τ ↦
      mhdTotalEnergy (U τ x) / mhdDensity (U τ x) - (1 / 2 : ℝ) *
        ⟪mhdVelocity (U τ x), mhdVelocity (U τ x)⟫_ℝ -
        ((1 / 2 : ℝ) * ⟪mhdMagnetic (U τ x), mhdMagnetic (U τ x)⟫_ℝ) / mhdDensity (U τ x) from
    funext fun τ ↦ by simp only [mhdSpecificInternalEnergy_def, mhdSpecificTotalEnergy_def,
      mhdSpecificKineticEnergy_def, mhdSpecificMagneticEnergy_def, real_inner_self_eq_norm_sq]]
  exact ((hEt.fun_div hρt hρ_ne).fun_sub ((hu.inner ℝ hu).const_mul (1 / 2 : ℝ))).fun_sub
    (((hBt.inner ℝ hBt).const_mul (1 / 2 : ℝ)).fun_div hρt hρ_ne)

private lemma mhdSpecificInternalEnergy_contDiffAt_space {d : ℕ} {U : Vec d → MhdState d}
    {x : Vec d} (hρ_ne : mhdDensity (U x) ≠ 0)
    (hρ : ContDiffAt ℝ 2 (fun y ↦ mhdDensity (U y)) x)
    (hm : ContDiffAt ℝ 2 (fun y ↦ mhdMomentum (U y)) x)
    (hE : ContDiffAt ℝ 2 (fun y ↦ mhdTotalEnergy (U y)) x)
    (hB : ContDiffAt ℝ 2 (fun y ↦ mhdMagnetic (U y)) x) :
    ContDiffAt ℝ 2 (fun y ↦ mhdSpecificInternalEnergy (U y)) x := by
  have hρinv := hρ.inv hρ_ne
  have hu : ContDiffAt ℝ 2 (fun y ↦ mhdVelocity (U y)) x := by
    rw [show (fun y ↦ mhdVelocity (U y)) = fun y ↦ (mhdDensity (U y))⁻¹ • mhdMomentum (U y)
      from funext fun y ↦ mhdVelocity_def _]
    exact hρinv.smul hm
  rw [show (fun y ↦ mhdSpecificInternalEnergy (U y)) = fun y ↦
      mhdTotalEnergy (U y) * (mhdDensity (U y))⁻¹ - (1 / 2 : ℝ) * ‖mhdVelocity (U y)‖ ^ 2 -
        ((1 / 2 : ℝ) * ‖mhdMagnetic (U y)‖ ^ 2) * (mhdDensity (U y))⁻¹ from
    funext fun y ↦ by simp only [mhdSpecificInternalEnergy_def, mhdSpecificTotalEnergy_def,
      mhdSpecificKineticEnergy_def, mhdSpecificMagneticEnergy_def, div_eq_mul_inv]]
  exact ((hE.mul hρinv).sub (contDiffAt_const.mul (hu.norm_sq ℝ))).sub
    ((contDiffAt_const.mul (hB.norm_sq ℝ)).mul hρinv)

/-! ### Part 1: Guermond–Popov error quadratic form `mhdJ2` and generalized entropy inequalities -/

/-- Guermond–Popov parabolic error quadratic form
`J₂(∇ρ, ∇e) = ε ρ c_p⁻¹ ‖∇s‖² + J₁(∇ρ, ∇e)`. -/
def mhdJ2 {d : ℕ} (ε : ℝ) (s : ℝ → ℝ → ℝ) (ρ e : Vec d → ℝ) (x : Vec d) : ℝ :=
  ε * ρ x * (specificHeatCp s (ρ x) (e x))⁻¹ * ‖spaceGrad (fun y ↦ s (ρ y) (e y)) x‖ ^ 2 +
    mhdJ1 ε s ρ e x

/-- Definitional unfolding of `mhdJ2`. -/
theorem mhdJ2_def {d : ℕ} (ε : ℝ) (s : ℝ → ℝ → ℝ) (ρ e : Vec d → ℝ) (x : Vec d) :
    mhdJ2 ε s ρ e x = ε * ρ x * (specificHeatCp s (ρ x) (e x))⁻¹ *
      ‖spaceGrad (fun y ↦ s (ρ y) (e y)) x‖ ^ 2 + mhdJ1 ε s ρ e x := rfl

@[simp]
theorem mhdJ2_zero {d : ℕ} (s : ℝ → ℝ → ℝ) (ρ e : Vec d → ℝ) (x : Vec d) :
    mhdJ2 0 s ρ e x = 0 := by simp [mhdJ2_def]

/-- Exact sum-of-quadratic-forms representation of `mhdJ2` via `gpErrorMatrix` over all spatial
coordinate directions `k : Fin d`. -/
theorem mhdJ2_eq_sum_gpErrorMatrix {d : ℕ} (ε : ℝ) {s : ℝ → ℝ → ℝ} {ρ e : Vec d → ℝ}
    {x : Vec d} (hρ_ne : ρ x ≠ 0) (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ x, e x))
    (hρ : DifferentiableAt ℝ ρ x) (he : DifferentiableAt ℝ e x) :
    mhdJ2 ε s ρ e x = ε * ∑ k : Fin d, star ![spaceGrad ρ x k, spaceGrad e x k] ⬝ᵥ
      (gpErrorMatrix s (ρ x) (e x) *ᵥ ![spaceGrad ρ x k, spaceGrad e x k]) := by
  have hnorm_sq : ∀ v : Vec d, ‖v‖ ^ 2 = ∑ k : Fin d, v k ^ 2 := fun v ↦ by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [sq]
  have hinner_eq : ∀ v w : Vec d, ⟪v, w⟫_ℝ = ∑ k : Fin d, v k * w k := fun v w ↦ by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [RCLike.inner_apply, mul_comm]
  rw [mhdJ2_def, mhdJ1_eq_j1CoeffMat ε hρ_ne hs hρ he,
    spaceGrad_comp_space (hs.differentiableAt (by norm_num)) hρ he,
    hnorm_sq, hnorm_sq, hnorm_sq, hinner_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, j1CoeffMat_def, gpErrorMatrix_def,
    hartenBlockMat_def, thermoMetricMat_def, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, vecMulVec_apply, cons_val_zero, cons_val_one, dotProduct, mulVec,
    Fin.sum_univ_two, Pi.star_apply, star_trivial, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Nonpositivity of the Guermond–Popov error quadratic form `mhdJ2 ε s ρ e x ≤ 0` for `0 ≤ ε`
at any convex thermodynamic state. -/
theorem mhdJ2_nonpos {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {s : ℝ → ℝ → ℝ} {ρ e : Vec d → ℝ}
    {x : Vec d} (hs : IsConvexThermoState s (ρ x) (e x))
    (hρ : DifferentiableAt ℝ ρ x) (he : DifferentiableAt ℝ e x) : mhdJ2 ε s ρ e x ≤ 0 := by
  rw [mhdJ2_eq_sum_gpErrorMatrix ε hs.1.ne' hs.2.1 hρ he]
  exact mul_nonpos_of_nonneg_of_nonpos hε (Finset.sum_nonpos fun k _ ↦
    gpErrorMatrix_quad_nonpos_repaired hs ![spaceGrad ρ x k, spaceGrad e x k])

/-- Exact generalized entropy balance identity for a `C²` solution `U` of
`IsMonolithicMhdOn p ε U D` at `(t, x) ∈ D` with nonvanishing density `ρ ≠ 0`, `s_e ≠ 0`,
thermodynamic pressure compatibility `p s_e + ρ² s_ρ = 0`, and `C²` scalar profile `f`. -/
theorem generalized_entropy_balance_of_isMonolithicMhdOn {d : ℕ} {p : MhdState d → ℝ} {ε : ℝ}
    {s : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {U : ℝ → Vec d → MhdState d} {D : Set (ℝ × Vec d)}
    {t : ℝ} {x : Vec d} (hMHD : IsMonolithicMhdOn p ε U D) (hD : (t, x) ∈ D)
    (hρ_ne : mhdDensity (U t x) ≠ 0)
    (hs : ContDiffAt ℝ 2 (Function.uncurry s)
      (mhdDensity (U t x), mhdSpecificInternalEnergy (U t x)))
    (hsE : sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) ≠ 0)
    (hp_eos : p (U t x) * sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) +
      mhdDensity (U t x) ^ 2 * sRho s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) = 0)
    (hf : ContDiffAt ℝ 2 f (s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))))
    (hρt : DifferentiableAt ℝ (fun τ ↦ mhdDensity (U τ x)) t)
    (hmt : DifferentiableAt ℝ (fun τ ↦ mhdMomentum (U τ x)) t)
    (hEt : DifferentiableAt ℝ (fun τ ↦ mhdTotalEnergy (U τ x)) t)
    (hBt : DifferentiableAt ℝ (fun τ ↦ mhdMagnetic (U τ x)) t)
    (hρx : ContDiffAt ℝ 2 (fun y ↦ mhdDensity (U t y)) x)
    (hmx : ContDiffAt ℝ 2 (fun y ↦ mhdMomentum (U t y)) x)
    (hEx : ContDiffAt ℝ 2 (fun y ↦ mhdTotalEnergy (U t y)) x)
    (hBx : ContDiffAt ℝ 2 (fun y ↦ mhdMagnetic (U t y)) x)
    (hpx : DifferentiableAt ℝ (fun y ↦ p (U t y)) x) :
    deriv (fun τ ↦ mhdDensity (U τ x) *
        f (s (mhdDensity (U τ x)) (mhdSpecificInternalEnergy (U τ x)))) t +
      spaceDiv (fun y ↦ (mhdDensity (U t y) *
          f (s (mhdDensity (U t y)) (mhdSpecificInternalEnergy (U t y)))) • mhdVelocity (U t y) -
        (ε * mhdDensity (U t y)) •
          spaceGrad (fun z ↦ f (s (mhdDensity (U t z)) (mhdSpecificInternalEnergy (U t z)))) y -
        (ε * f (s (mhdDensity (U t y)) (mhdSpecificInternalEnergy (U t y)))) •
          spaceGrad (fun z ↦ mhdDensity (U t z)) y) x +
      ε * mhdDensity (U t x) * deriv (deriv f)
        (s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))) *
        ‖spaceGrad (fun y ↦ s (mhdDensity (U t y)) (mhdSpecificInternalEnergy (U t y))) x‖ ^ 2 +
      deriv f (s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))) *
        mhdJ1 ε s (fun y ↦ mhdDensity (U t y)) (fun y ↦ mhdSpecificInternalEnergy (U t y)) x =
      deriv f (s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))) *
        sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) *
        (ε * mhdDensity (U t x) * frobeniusInner (vecJacobianMat (fun y ↦ mhdVelocity (U t y)) x)
            (vecJacobianMat (fun y ↦ mhdVelocity (U t y)) x) +
          ε * frobeniusInner (vecJacobianMat (fun y ↦ mhdMagnetic (U t y)) x)
            (vecJacobianMat (fun y ↦ mhdMagnetic (U t y)) x)) := by
  let ρ : ℝ → Vec d → ℝ := fun τ y ↦ mhdDensity (U τ y)
  let e : ℝ → Vec d → ℝ := fun τ y ↦ mhdSpecificInternalEnergy (U τ y)
  let u : ℝ → Vec d → Vec d := fun τ y ↦ mhdVelocity (U τ y)
  let sField : ℝ → Vec d → ℝ := fun τ y ↦ s (ρ τ y) (e τ y)
  let fsField : ℝ → Vec d → ℝ := fun τ y ↦ f (sField τ y)
  have hρ_diff := hρx.differentiableAt (by norm_num)
  have hst := (hasDerivAt_comp_time (hs.differentiableAt (by norm_num)) hρt.hasDerivAt
    (mhdSpecificInternalEnergy_diff_time hρ_ne hρt hmt hEt hBt).hasDerivAt).differentiableAt
  have hf_diff := hf.differentiableAt (by norm_num)
  have hfst : HasDerivAt (fun τ ↦ fsField τ x)
      (deriv f (sField t x) * deriv (fun τ ↦ sField τ x) t) t :=
    hf_diff.hasDerivAt.comp t hst.hasDerivAt
  have hdt_eq : deriv (fun τ ↦ ρ τ x * fsField τ x) t = deriv (fun τ ↦ ρ τ x) t * fsField t x +
      ρ t x * (deriv f (sField t x) * deriv (fun τ ↦ sField τ x) t) := by
    rw [deriv_fun_mul hρt hfst.differentiableAt, hfst.deriv]
  have hs_cd : ContDiffAt ℝ 2 (sField t) x := by
    rw [show sField t = Function.uncurry s ∘ fun y ↦ (ρ t y, e t y) from rfl]
    exact hs.comp x (hρx.prodMk (mhdSpecificInternalEnergy_contDiffAt_space hρ_ne hρx hmx hEx hBx))
  have hfs_cd : ContDiffAt ℝ 2 (fsField t) x := hf.comp x hs_cd
  have hs_diff := hs_cd.differentiableAt (by norm_num)
  have hfs_diff := hfs_cd.differentiableAt (by norm_num)
  have hu_diff : DifferentiableAt ℝ (u t) x := by
    rw [show u t = fun y ↦ (ρ t y)⁻¹ • mhdMomentum (U t y) from funext fun y ↦ mhdVelocity_def _]
    exact ((hρx.inv hρ_ne).smul hmx).differentiableAt (by norm_num)
  have hgrad_fs := spaceGrad_comp_real hf_diff hs_diff
  have hdiv1 : spaceDiv (fun y ↦ (ρ t y * fsField t y) • u t y) x =
      fsField t x * dirDerivScalar (u t x) (ρ t) x + ρ t x * deriv f (sField t x) *
        dirDerivScalar (u t x) (sField t) x + ρ t x * fsField t x * spaceDiv (u t) x := by
    rw [spaceDiv_smul_vec (hρ_diff.fun_mul hfs_diff) hu_diff, ← spaceGrad_inner_eq_fderiv,
      spaceGrad_mul hρ_diff hfs_diff, hgrad_fs, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, spaceGrad_inner_eq_fderiv,
      spaceGrad_inner_eq_fderiv, ← dirDerivScalar_def, ← dirDerivScalar_def]; ring
  have hgrad_fs_nhds : spaceGrad (fsField t) =ᶠ[𝓝 x]
      fun y ↦ deriv f (sField t y) • spaceGrad (sField t) y := by
    filter_upwards [(hs_cd.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num),
      hs_cd.continuousAt.eventually ((hf.eventually (by simp)).mono
        fun σ hσ ↦ hσ.differentiableAt (by norm_num))] with y hy_s hy_f
    exact spaceGrad_comp_real hy_f hy_s
  have hdf_diff : DifferentiableAt ℝ (deriv f) (sField t x) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp (sField t x)
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hdiv_grad_fs : spaceDiv (spaceGrad (fsField t)) x = deriv (deriv f) (sField t x) *
      ‖spaceGrad (sField t) x‖ ^ 2 + deriv f (sField t x) * Δ (sField t) x := by
    rw [spaceDiv_congr_nhds hgrad_fs_nhds,
      spaceDiv_smul_vec (show DifferentiableAt ℝ (fun y ↦ deriv f (sField t y)) x from
        hdf_diff.comp x hs_diff) (differentiableAt_spaceGrad hs_cd),
      ← spaceGrad_inner_eq_fderiv, spaceGrad_comp_real hdf_diff hs_diff, real_inner_smul_left,
      real_inner_self_eq_norm_sq, spaceDiv_spaceGrad_eq_laplacian hs_cd]
  have hdiv2 := spaceDiv_const_mul_spaceGrad ε hρ_diff hfs_cd
  have hdiv3 := spaceDiv_const_mul_spaceGrad ε hfs_diff hρx
  rw [hgrad_fs, real_inner_smul_right, ← spaceDiv_spaceGrad_eq_laplacian hfs_cd, hdiv_grad_fs]
    at hdiv2
  rw [hgrad_fs, real_inner_smul_left, real_inner_comm (spaceGrad (ρ t) x)] at hdiv3
  have hv1 : DifferentiableAt ℝ (fun y ↦ (ρ t y * fsField t y) • u t y) x :=
    (hρ_diff.fun_mul hfs_diff).smul hu_diff
  have hv2 : DifferentiableAt ℝ (fun y ↦ (ε * ρ t y) • spaceGrad (fsField t) y) x :=
    (hρ_diff.const_mul ε).smul (differentiableAt_spaceGrad hfs_cd)
  have hv3 : DifferentiableAt ℝ (fun y ↦ (ε * fsField t y) • spaceGrad (ρ t) y) x :=
    (hfs_diff.const_mul ε).smul (differentiableAt_spaceGrad hρx)
  have h1 := congrArg (fsField t x * ·) (noncon_rho_of_isMonolithicMhdOn hMHD hD hρ_ne hρ_diff
    (hmx.differentiableAt (by norm_num)))
  have h2 := congrArg (deriv f (sField t x) * ·) (entropy_equation_with_j1 hMHD hD hρ_ne hs hsE
    hp_eos hρt hmt hEt hBt hρx hmx hEx hBx hpx)
  change _ = _ at h1 h2 ⊢; dsimp only [ρ, e, u, sField, fsField] at hdt_eq hdiv1 hdiv2 hdiv3 h1 h2 ⊢
  rw [hdt_eq, spaceDiv_sub (hv1.fun_sub hv2) hv3, spaceDiv_sub hv1 hv2, hdiv1, hdiv2, hdiv3]
  linarith [h1, h2]

/-- **Generalized entropy inequality (`ρ f(s)` form)**: for `0 ≤ ε` and a convex thermodynamic
state `IsConvexThermoState s ρ e` with `p s_e + ρ² s_ρ = 0`, `0 ≤ f'(s)`, and
`0 ≤ f'(s) / c_p - f''(s)`, any smooth solution of `IsMonolithicMhdOn` satisfies
`0 ≤ ∂_t (ρ f(s)) + ∇ ⋅ ((ρ f(s)) u - (ε ρ) ∇(f(s)) - (ε f(s)) ∇ρ)`. -/
theorem generalized_entropy_inequality_of_isMonolithicMhdOn {d : ℕ} {p : MhdState d → ℝ} {ε : ℝ}
    {s : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {U : ℝ → Vec d → MhdState d} {D : Set (ℝ × Vec d)}
    {t : ℝ} {x : Vec d} (hε : 0 ≤ ε) (hMHD : IsMonolithicMhdOn p ε U D) (hD : (t, x) ∈ D)
    (hs : IsConvexThermoState s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))
    (hp_eos : p (U t x) * sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) +
      mhdDensity (U t x) ^ 2 * sRho s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) = 0)
    (hf : ContDiffAt ℝ 2 f (s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))))
    (hf_deriv : 0 ≤ deriv f (s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))))
    (hf_schur : 0 ≤ deriv f (s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))) /
        specificHeatCp s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) -
      deriv (deriv f) (s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))))
    (hρt : DifferentiableAt ℝ (fun τ ↦ mhdDensity (U τ x)) t)
    (hmt : DifferentiableAt ℝ (fun τ ↦ mhdMomentum (U τ x)) t)
    (hEt : DifferentiableAt ℝ (fun τ ↦ mhdTotalEnergy (U τ x)) t)
    (hBt : DifferentiableAt ℝ (fun τ ↦ mhdMagnetic (U τ x)) t)
    (hρx : ContDiffAt ℝ 2 (fun y ↦ mhdDensity (U t y)) x)
    (hmx : ContDiffAt ℝ 2 (fun y ↦ mhdMomentum (U t y)) x)
    (hEx : ContDiffAt ℝ 2 (fun y ↦ mhdTotalEnergy (U t y)) x)
    (hBx : ContDiffAt ℝ 2 (fun y ↦ mhdMagnetic (U t y)) x)
    (hpx : DifferentiableAt ℝ (fun y ↦ p (U t y)) x) :
    0 ≤ deriv (fun τ ↦ mhdDensity (U τ x) *
          f (s (mhdDensity (U τ x)) (mhdSpecificInternalEnergy (U τ x)))) t +
        spaceDiv (fun y ↦ (mhdDensity (U t y) *
            f (s (mhdDensity (U t y)) (mhdSpecificInternalEnergy (U t y)))) • mhdVelocity (U t y) -
          (ε * mhdDensity (U t y)) •
            spaceGrad (fun z ↦ f (s (mhdDensity (U t z)) (mhdSpecificInternalEnergy (U t z)))) y -
          (ε * f (s (mhdDensity (U t y)) (mhdSpecificInternalEnergy (U t y)))) •
            spaceGrad (fun z ↦ mhdDensity (U t z)) y) x := by
  have hbal := generalized_entropy_balance_of_isMonolithicMhdOn
    hMHD hD hs.1.ne' hs.2.1 hs.2.2.1.ne' hp_eos hf hρt hmt hEt hBt hρx hmx hEx hBx hpx
  let ρf : Vec d → ℝ := fun y ↦ mhdDensity (U t y)
  let ef : Vec d → ℝ := fun y ↦ mhdSpecificInternalEnergy (U t y)
  let σ : ℝ := s (ρf x) (ef x); let cp : ℝ := specificHeatCp s (ρf x) (ef x)
  have hf_J2 := mul_nonpos_of_nonneg_of_nonpos hf_deriv (mhdJ2_nonpos hε hs
    (hρx.differentiableAt (by norm_num))
    ((mhdSpecificInternalEnergy_contDiffAt_space hs.1.ne' hρx hmx hEx hBx).differentiableAt
      (by norm_num)))
  have hd2f_le : ε * ρf x * deriv (deriv f) σ * ‖spaceGrad (fun y ↦ s (ρf y) (ef y)) x‖ ^ 2 ≤
      deriv f σ * (ε * ρf x * cp⁻¹ * ‖spaceGrad (fun y ↦ s (ρf y) (ef y)) x‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left (show deriv (deriv f) σ ≤ deriv f σ * cp⁻¹ by
      rw [← div_eq_mul_inv]; linarith) (mul_nonneg (mul_nonneg hε hs.1.le)
      (sq_nonneg ‖spaceGrad (fun y ↦ s (ρf y) (ef y)) x‖))
    linarith
  have hJ2_eq : deriv f σ * mhdJ2 ε s ρf ef x = deriv f σ * (ε * ρf x * cp⁻¹ *
      ‖spaceGrad (fun y ↦ s (ρf y) (ef y)) x‖ ^ 2) + deriv f σ * mhdJ1 ε s ρf ef x := by
    rw [mhdJ2_def]; ring
  have hrhs_nn : 0 ≤ deriv f σ * sE s (ρf x) (ef x) *
      (ε * ρf x * frobeniusInner (vecJacobianMat (fun y ↦ mhdVelocity (U t y)) x)
          (vecJacobianMat (fun y ↦ mhdVelocity (U t y)) x) +
        ε * frobeniusInner (vecJacobianMat (fun y ↦ mhdMagnetic (U t y)) x)
          (vecJacobianMat (fun y ↦ mhdMagnetic (U t y)) x)) :=
    mul_nonneg (mul_nonneg hf_deriv hs.2.2.1.le) (add_nonneg (mul_nonneg (mul_nonneg hε hs.1.le)
      (frobeniusInner_self_nonneg _)) (mul_nonneg hε (frobeniusInner_self_nonneg _)))
  change _ ≤ _ at hrhs_nn; change _ = _ at hbal
  dsimp only [ρf, ef, σ] at hrhs_nn; linarith [hbal, hd2f_le, hf_J2, hJ2_eq, hrhs_nn]

/-- Equivalent conservative dissipation form for `S = mhdGeneralizedEntropy s f` (`S = -ρ f(s)`):
`∂_t S + ∇ ⋅ (S u - ε ∇S) ≤ 0`. -/
theorem mhdGeneralizedEntropy_dissipation_le_zero {d : ℕ} {p : MhdState d → ℝ} {ε : ℝ}
    {s : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {U : ℝ → Vec d → MhdState d} {D : Set (ℝ × Vec d)}
    {t : ℝ} {x : Vec d} (hε : 0 ≤ ε) (hMHD : IsMonolithicMhdOn p ε U D) (hD : (t, x) ∈ D)
    (hs : IsConvexThermoState s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))
    (hp_eos : p (U t x) * sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) +
      mhdDensity (U t x) ^ 2 * sRho s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) = 0)
    (hf : ContDiffAt ℝ 2 f (s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))))
    (hf_deriv : 0 ≤ deriv f (s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))))
    (hf_schur : 0 ≤ deriv f (s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))) /
        specificHeatCp s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) -
      deriv (deriv f) (s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))))
    (hρt : DifferentiableAt ℝ (fun τ ↦ mhdDensity (U τ x)) t)
    (hmt : DifferentiableAt ℝ (fun τ ↦ mhdMomentum (U τ x)) t)
    (hEt : DifferentiableAt ℝ (fun τ ↦ mhdTotalEnergy (U τ x)) t)
    (hBt : DifferentiableAt ℝ (fun τ ↦ mhdMagnetic (U τ x)) t)
    (hρx : ContDiffAt ℝ 2 (fun y ↦ mhdDensity (U t y)) x)
    (hmx : ContDiffAt ℝ 2 (fun y ↦ mhdMomentum (U t y)) x)
    (hEx : ContDiffAt ℝ 2 (fun y ↦ mhdTotalEnergy (U t y)) x)
    (hBx : ContDiffAt ℝ 2 (fun y ↦ mhdMagnetic (U t y)) x)
    (hpx : DifferentiableAt ℝ (fun y ↦ p (U t y)) x) :
    deriv (fun τ ↦ mhdGeneralizedEntropy s f (U τ x)) t +
      spaceDiv (fun y ↦ mhdGeneralizedEntropy s f (U t y) • mhdVelocity (U t y) -
        ε • spaceGrad (fun z ↦ mhdGeneralizedEntropy s f (U t z)) y) x ≤ 0 := by
  have hineq := generalized_entropy_inequality_of_isMonolithicMhdOn
    hε hMHD hD hs hp_eos hf hf_deriv hf_schur hρt hmt hEt hBt hρx hmx hEx hBx hpx
  let ρf : Vec d → ℝ := fun y ↦ mhdDensity (U t y)
  let ef : Vec d → ℝ := fun y ↦ mhdSpecificInternalEnergy (U t y)
  let fsf : Vec d → ℝ := fun y ↦ f (s (ρf y) (ef y))
  have hdt_eq : deriv (fun τ ↦ mhdGeneralizedEntropy s f (U τ x)) t = -deriv (fun τ ↦
      mhdDensity (U τ x) * f (s (mhdDensity (U τ x)) (mhdSpecificInternalEnergy (U τ x)))) t := by
    rw [show (fun τ ↦ mhdGeneralizedEntropy s f (U τ x)) = fun τ ↦ -(mhdDensity (U τ x) *
        f (s (mhdDensity (U τ x)) (mhdSpecificInternalEnergy (U τ x)))) from
      funext fun τ ↦ by rw [mhdGeneralizedEntropy_def]; ring, deriv.fun_neg]
  have hs_cd : ContDiffAt ℝ 2 (fun y ↦ s (ρf y) (ef y)) x := by
    rw [show (fun y ↦ s (ρf y) (ef y)) = Function.uncurry s ∘ fun y ↦ (ρf y, ef y) from rfl]
    exact hs.2.1.comp x (hρx.prodMk
      (mhdSpecificInternalEnergy_contDiffAt_space hs.1.ne' hρx hmx hEx hBx))
  have hfs_cd : ContDiffAt ℝ 2 fsf x := hf.comp x hs_cd
  have hρ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ρf y :=
    (hρx.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hfs_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ fsf y :=
    (hfs_cd.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hflux_nhds : (fun y ↦ mhdGeneralizedEntropy s f (U t y) • mhdVelocity (U t y) -
      ε • spaceGrad (fun z ↦ mhdGeneralizedEntropy s f (U t z)) y) =ᶠ[𝓝 x]
      fun y ↦ -((ρf y * fsf y) • mhdVelocity (U t y) -
        (ε * ρf y) • spaceGrad fsf y - (ε * fsf y) • spaceGrad ρf y) := by
    filter_upwards [hρ_ev, hfs_ev] with y hyρ hyfs
    rw [show (fun z ↦ mhdGeneralizedEntropy s f (U t z)) = fun z ↦ -(ρf z * fsf z) from
      funext fun z ↦ by rw [mhdGeneralizedEntropy_def]; ring,
      spaceGrad_neg (fun z ↦ ρf z * fsf z) y, spaceGrad_mul hyρ hyfs]
    ext i; simp only [mhdGeneralizedEntropy_def, PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, ρf, fsf, ef]; ring
  rw [hdt_eq, spaceDiv_congr_nhds hflux_nhds, spaceDiv_neg]
  dsimp only [ρf, fsf, ef] at hineq ⊢; linarith

/-- Sharp corollary connecting `strictPosDef_hessian_mhdGeneralizedEntropy_iff` directly to
`mhdGeneralizedEntropy_dissipation_le_zero`: any generalized entropy `S = -ρ f(s)` with strictly
positive-definite Hessian at `U t x` satisfies `∂_t S + ∇ ⋅ (S u - ε ∇S) ≤ 0`. -/
theorem mhdGeneralizedEntropy_dissipation_le_zero_of_strictPosDef_hessian {d : ℕ}
    {p : MhdState d → ℝ} {ε : ℝ} {s : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    {U : ℝ → Vec d → MhdState d} {D : Set (ℝ × Vec d)} {t : ℝ} {x : Vec d}
    (hε : 0 ≤ ε) (hMHD : IsMonolithicMhdOn p ε U D) (hD : (t, x) ∈ D)
    (hs : IsConvexThermoState s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))
    (hp_eos : p (U t x) * sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) +
      mhdDensity (U t x) ^ 2 * sRho s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) = 0)
    (hf : ContDiffAt ℝ 2 f (s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))))
    (hhess : ∀ V : MhdState d, V ≠ 0 →
      0 < fderiv ℝ (fderiv ℝ (mhdGeneralizedEntropy s f)) (U t x) V V)
    (hρt : DifferentiableAt ℝ (fun τ ↦ mhdDensity (U τ x)) t)
    (hmt : DifferentiableAt ℝ (fun τ ↦ mhdMomentum (U τ x)) t)
    (hEt : DifferentiableAt ℝ (fun τ ↦ mhdTotalEnergy (U τ x)) t)
    (hBt : DifferentiableAt ℝ (fun τ ↦ mhdMagnetic (U τ x)) t)
    (hρx : ContDiffAt ℝ 2 (fun y ↦ mhdDensity (U t y)) x)
    (hmx : ContDiffAt ℝ 2 (fun y ↦ mhdMomentum (U t y)) x)
    (hEx : ContDiffAt ℝ 2 (fun y ↦ mhdTotalEnergy (U t y)) x)
    (hBx : ContDiffAt ℝ 2 (fun y ↦ mhdMagnetic (U t y)) x)
    (hpx : DifferentiableAt ℝ (fun y ↦ p (U t y)) x) :
    deriv (fun τ ↦ mhdGeneralizedEntropy s f (U τ x)) t +
      spaceDiv (fun y ↦ mhdGeneralizedEntropy s f (U t y) • mhdVelocity (U t y) -
        ε • spaceGrad (fun z ↦ mhdGeneralizedEntropy s f (U t z)) y) x ≤ 0 := by
  obtain ⟨hf_pos, hf_schur⟩ := (strictPosDef_hessian_mhdGeneralizedEntropy_iff hs hf).mp hhess
  exact mhdGeneralizedEntropy_dissipation_le_zero hε hMHD hD hs hp_eos hf hf_pos.le hf_schur.le
    hρt hmt hEt hBt hρx hmx hEx hBx hpx

private lemma hartenBlockMat_isHermitian (s : ℝ → ℝ → ℝ) (ρ e df d2f : ℝ) :
    (hartenBlockMat s ρ e df d2f).IsHermitian := by
  rw [IsHermitian]; ext i j
  rw [conjTranspose_apply, star_trivial, hartenBlockMat_def, thermoMetricMat_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, of_apply, vecMulVec_apply, smul_eq_mul]
  have hcase : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> decide
  rcases hcase i with rfl | rfl <;> rcases hcase j with rfl | rfl <;>
    simp only [cons_val_zero, cons_val_one] <;> ring

/-- Exact positive-semidefiniteness criterion for the second Fréchet derivative of
`mhdGeneralizedEntropy s f` at a convex thermodynamic state: `D²S(U)(V, V) ≥ 0` for all `V`
if and only if `0 ≤ f'(s)` and `0 ≤ f'(s) / c_p - f''(s)`. -/
theorem posSemidef_hessian_mhdGeneralizedEntropy_iff {d : ℕ} {s : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    {U : MhdState d}
    (hs_thermo : IsConvexThermoState s (mhdDensity U) (mhdSpecificInternalEnergy U))
    (hf : ContDiffAt ℝ 2 f (s (mhdDensity U) (mhdSpecificInternalEnergy U))) :
    (∀ V : MhdState d, 0 ≤ fderiv ℝ (fderiv ℝ (mhdGeneralizedEntropy s f)) U V V) ↔
      0 ≤ deriv f (s (mhdDensity U) (mhdSpecificInternalEnergy U)) ∧
        0 ≤ deriv f (s (mhdDensity U) (mhdSpecificInternalEnergy U)) /
            specificHeatCp s (mhdDensity U) (mhdSpecificInternalEnergy U) -
          deriv (deriv f) (s (mhdDensity U) (mhdSpecificInternalEnergy U)) := by
  let ρ := mhdDensity U; let e := mhdSpecificInternalEnergy U
  have hρ := hs_thermo.1; have hs_cd := hs_thermo.2.1; have hsE := hs_thermo.2.2.1
  let H := hartenBlockMat s ρ e (deriv f (s ρ e)) (deriv (deriv f) (s ρ e))
  rw [← hartenBlockMat_posSemidef_iff hs_thermo, posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro hnn; refine ⟨hartenBlockMat_isHermitian s ρ e _ _, fun x ↦ ?_⟩
    let W : MhdState d := (x 0, 0, x 1, 0)
    have hcongr := mhdGeneralizedEntropy_hessian_congr hρ.ne' hs_cd hf W
    have hx_eq : ![mhdDensity W, mhdTotalEnergy W] = x := by ext i; fin_cases i <;> simp [W]
    have hval := hnn (hartenTangentCLE U hρ.ne' W)
    rw [hcongr, hx_eq, show mhdMomentum W = 0 from rfl, show mhdMagnetic W = 0 from rfl,
      norm_zero] at hval
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      using hval
  · rintro ⟨_, hH_nn⟩ V; let W := (hartenTangentCLE U hρ.ne').symm V
    have hcongr := mhdGeneralizedEntropy_hessian_congr hρ.ne' hs_cd hf W
    rw [(hartenTangentCLE U hρ.ne').apply_symm_apply V] at hcongr; rw [hcongr]
    have hH_psd : H.PosSemidef :=
      posSemidef_iff_dotProduct_mulVec.mpr ⟨hartenBlockMat_isHermitian s ρ e _ _, hH_nn⟩
    have hdf := ((hartenBlockMat_posSemidef_iff hs_thermo).mp hH_psd).1
    exact add_nonneg (hH_psd.dotProduct_mulVec_nonneg _) (mul_nonneg (mul_nonneg hdf hsE.le)
      (add_nonneg (mul_nonneg hρ.le (sq_nonneg _)) (sq_nonneg _)))

/-- Sharp borderline dissipation corollary: positive-semidefiniteness of the Hessian of
`mhdGeneralizedEntropy s f` at `U t x` already suffices for `∂_t S + ∇ ⋅ (S u - ε ∇S) ≤ 0`. -/
theorem mhdGeneralizedEntropy_dissipation_le_zero_of_posSemidef_hessian {d : ℕ}
    {p : MhdState d → ℝ} {ε : ℝ} {s : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    {U : ℝ → Vec d → MhdState d} {D : Set (ℝ × Vec d)} {t : ℝ} {x : Vec d}
    (hε : 0 ≤ ε) (hMHD : IsMonolithicMhdOn p ε U D) (hD : (t, x) ∈ D)
    (hs : IsConvexThermoState s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))
    (hp_eos : p (U t x) * sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) +
      mhdDensity (U t x) ^ 2 * sRho s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) = 0)
    (hf : ContDiffAt ℝ 2 f (s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))))
    (hhess : ∀ V : MhdState d, 0 ≤ fderiv ℝ (fderiv ℝ (mhdGeneralizedEntropy s f)) (U t x) V V)
    (hρt : DifferentiableAt ℝ (fun τ ↦ mhdDensity (U τ x)) t)
    (hmt : DifferentiableAt ℝ (fun τ ↦ mhdMomentum (U τ x)) t)
    (hEt : DifferentiableAt ℝ (fun τ ↦ mhdTotalEnergy (U τ x)) t)
    (hBt : DifferentiableAt ℝ (fun τ ↦ mhdMagnetic (U τ x)) t)
    (hρx : ContDiffAt ℝ 2 (fun y ↦ mhdDensity (U t y)) x)
    (hmx : ContDiffAt ℝ 2 (fun y ↦ mhdMomentum (U t y)) x)
    (hEx : ContDiffAt ℝ 2 (fun y ↦ mhdTotalEnergy (U t y)) x)
    (hBx : ContDiffAt ℝ 2 (fun y ↦ mhdMagnetic (U t y)) x)
    (hpx : DifferentiableAt ℝ (fun y ↦ p (U t y)) x) :
    deriv (fun τ ↦ mhdGeneralizedEntropy s f (U τ x)) t +
      spaceDiv (fun y ↦ mhdGeneralizedEntropy s f (U t y) • mhdVelocity (U t y) -
        ε • spaceGrad (fun z ↦ mhdGeneralizedEntropy s f (U t z)) y) x ≤ 0 := by
  obtain ⟨hf_nn, hf_schur⟩ := (posSemidef_hessian_mhdGeneralizedEntropy_iff hs hf).mp hhess
  exact mhdGeneralizedEntropy_dissipation_le_zero hε hMHD hD hs hp_eos hf hf_nn hf_schur
    hρt hmt hEt hBt hρx hmx hEx hBx hpx

/-! ### Part 2: Non-circular combined positivity and minimum entropy principle -/

/-- **Combined density positivity and continuous minimum entropy principle.**
Without circularly assuming `0 < ρ` on `(0, T) × ℝ^d`, derives strict positivity and positive
essential infimum of `mhdDensity (U t ·)` on `(0, T]` from initial nonnegativity `0 ≤ ρ(0, ·)`
and an exterior lower bound `ρ_min > 0`, and then proves that the spatial infimum of `s(ρ, e)` is
bounded below and nondecreasing on `[0, T]`. -/
theorem minimum_entropy_principle_of_nonneg_initial {d : ℕ} (hd : 1 ≤ d)
    {p : MhdState d → ℝ} {ε T sStar : ℝ} {s : ℝ → ℝ → ℝ}
    {U : ℝ → Vec d → MhdState d} (hε : 0 < ε) (hT : 0 < T)
    (hMHD : IsMonolithicMhdOn p ε U (Icc 0 T ×ˢ univ))
    (hinit : ∀ x : Vec d, 0 ≤ mhdDensity (U 0 x))
    (hext : ∃ ρmin > 0, ∃ R ≥ 0, ∀ t ∈ Ioo 0 T, ∀ x : Vec d, R < ‖x‖ → ρmin ≤ mhdDensity (U t x))
    (hm_vac : ∀ t ∈ Ioo 0 T, ∀ x : Vec d, mhdDensity (U t x) = 0 → mhdMomentum (U t x) = 0)
    (hρ_cont : ContinuousOn (Function.uncurry fun t x ↦ mhdDensity (U t x)) (Icc 0 T ×ˢ univ))
    (hu_cont : ContinuousOn (Function.uncurry fun t x ↦ mhdVelocity (U t x)) (Icc 0 T ×ˢ univ))
    (hdiv_cont : ContinuousOn (fun q : ℝ × Vec d ↦ spaceDiv (fun y ↦ mhdVelocity (U q.1 y)) q.2)
      (Icc 0 T ×ˢ univ))
    (hcont_s : ContinuousOn (Function.uncurry fun t x ↦
      s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))) (Icc 0 T ×ˢ univ))
    (hu_diff : ∀ t ∈ Ioo 0 T, ∀ x : Vec d, DifferentiableAt ℝ (fun y ↦ mhdVelocity (U t y)) x)
    (hs_thermo : ∀ t ∈ Ioo 0 T, ∀ x : Vec d, 0 < mhdDensity (U t x) →
      IsConvexThermoState s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))
    (hp_eos : ∀ t ∈ Ioo 0 T, ∀ x : Vec d, 0 < mhdDensity (U t x) →
      p (U t x) * sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) +
        mhdDensity (U t x) ^ 2 *
          sRho s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) = 0)
    (hρt : ∀ t ∈ Ioo 0 T, ∀ x : Vec d, DifferentiableAt ℝ (fun τ ↦ mhdDensity (U τ x)) t)
    (hmt : ∀ t ∈ Ioo 0 T, ∀ x : Vec d, DifferentiableAt ℝ (fun τ ↦ mhdMomentum (U τ x)) t)
    (hEt : ∀ t ∈ Ioo 0 T, ∀ x : Vec d, DifferentiableAt ℝ (fun τ ↦ mhdTotalEnergy (U τ x)) t)
    (hBt : ∀ t ∈ Ioo 0 T, ∀ x : Vec d, DifferentiableAt ℝ (fun τ ↦ mhdMagnetic (U τ x)) t)
    (hρx : ∀ t ∈ Ioo 0 T, ∀ x : Vec d, ContDiffAt ℝ 2 (fun y ↦ mhdDensity (U t y)) x)
    (hmx : ∀ t ∈ Ioo 0 T, ∀ x : Vec d, ContDiffAt ℝ 2 (fun y ↦ mhdMomentum (U t y)) x)
    (hEx : ∀ t ∈ Ioo 0 T, ∀ x : Vec d, ContDiffAt ℝ 2 (fun y ↦ mhdTotalEnergy (U t y)) x)
    (hBx : ∀ t ∈ Ioo 0 T, ∀ x : Vec d, ContDiffAt ℝ 2 (fun y ↦ mhdMagnetic (U t y)) x)
    (hpx : ∀ t ∈ Ioo 0 T, ∀ x : Vec d, DifferentiableAt ℝ (fun y ↦ p (U t y)) x)
    (htend : TendstoUniformlyOn (fun x t ↦
        s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))
      (fun _ ↦ sStar) (comap norm atTop) (Icc 0 T)) :
    (∀ t ∈ Ioc 0 T, 0 < TauCeti.PDE.essInfOnReal univ (fun x ↦ mhdDensity (U t x)) ∧
      ∃ c > 0, ∀ x : Vec d, c ≤ mhdDensity (U t x)) ∧
    ∀ t ∈ Icc 0 T,
      BddBelow (range (fun x ↦ s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))) ∧
      sInf (range (fun x ↦ s (mhdDensity (U 0 x)) (mhdSpecificInternalEnergy (U 0 x)))) ≤
        sInf (range (fun x ↦ s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))) := by
  have hpde : ∀ t ∈ Ioo 0 T, ∀ x : Vec d, deriv (fun τ ↦ mhdDensity (U τ x)) t +
      spaceDiv (fun y ↦ mhdDensity (U t y) • mhdVelocity (U t y)) x =
      ε * Δ (fun y ↦ mhdDensity (U t y)) x := by
    intro t ht x
    have hmass := ((isMonolithicMhdOn_iff p ε U (Icc 0 T ×ˢ univ)).mp hMHD t x
      ⟨⟨ht.1.le, ht.2.le⟩, mem_univ x⟩).1
    have hflux : (fun y ↦ mhdEulerMassFlux (U t y)) =
        fun y ↦ mhdDensity (U t y) • mhdVelocity (U t y) := by
      funext y; rw [mhdEulerMassFlux_def]
      by_cases hρ0 : mhdDensity (U t y) = 0
      · rw [hm_vac t ht y hρ0, hρ0, zero_smul]
      · rw [mhdVelocity_def, smul_inv_smul₀ hρ0]
    rwa [hflux] at hmass
  have hess := essInfOnReal_pos_of_nonneg_initial hd hε hT hρ_cont hu_cont hdiv_cont
    hρx hρt hu_diff hpde hinit hext
  have hpos_unif := positivity_density_of_nonneg_initial hd hε hT hρ_cont hu_cont hdiv_cont
    hρx hρt hu_diff hpde hinit hext
  have hρ_pos : ∀ t ∈ Ioo 0 T, ∀ x : Vec d, 0 < mhdDensity (U t x) := fun t ht x ↦
    let ⟨c, hc_pos, hc_le⟩ := hpos_unif t ⟨ht.1, ht.2.le⟩; hc_pos.trans_le (hc_le x)
  exact ⟨fun t ht ↦ ⟨hess t ht, hpos_unif t ht⟩,
    minimum_entropy_principle_of_uniform_tendsto hd hε hT hMHD hcont_s
      (fun t ht x ↦ hs_thermo t ht x (hρ_pos t ht x))
      (fun t ht x ↦ hp_eos t ht x (hρ_pos t ht x)) hρt hmt hEt hBt hρx hmx hEx hBx hpx htend⟩

/-! ### Part 3: Joint intended-domain non-vacuity witness on `gaussianPulseMhd` -/

private lemma gaussianPulseDensity_contOn (d : ℕ) {ε : ℝ} (hε : 0 < ε) (u₀ : Vec d) :
    ContinuousOn (Function.uncurry (gaussianPulseDensity d ε u₀)) (Ici 0 ×ˢ univ) := by
  rw [show Function.uncurry (gaussianPulseDensity d ε u₀) = fun q : ℝ × Vec d ↦ 1 + (1 / 2 : ℝ) *
      (1 + 4 * ε * q.1) ^ (-(d : ℝ) / 2) * Real.exp (-‖q.2 - q.1 • u₀‖ ^ 2 / (1 + 4 * ε * q.1))
    from funext fun q ↦ gaussianPulseDensity_def d ε u₀ q.1 q.2]
  intro q hq
  have ha : 1 + 4 * ε * q.1 ≠ 0 := by nlinarith [mem_Ici.mp hq.1]
  have ha_c : ContinuousAt (fun r : ℝ × Vec d ↦ 1 + 4 * ε * r.1) q :=
    continuousAt_const.add (continuousAt_const.mul continuousAt_fst)
  have hnorm_c : ContinuousAt (fun r : ℝ × Vec d ↦ ‖r.2 - r.1 • u₀‖ ^ 2) q :=
    ((continuousAt_snd.sub (continuousAt_fst.smul continuousAt_const)).norm.pow 2)
  exact (continuousAt_const.add ((continuousAt_const.mul (ha_c.rpow_const (Or.inl ha))).mul
    (Real.continuous_exp.continuousAt.comp (hnorm_c.neg.div ha_c ha)))).continuousWithinAt

private lemma gaussianPulseMhd_regularity {d : ℕ} {c_v γ p₀ ε : ℝ} (hcv : 0 < c_v)
    (hγ : 1 < γ) (hp₀ : 0 < p₀) (hε : 0 < ε) (u₀ B₀ : Vec d) :
    let U := contactWaveState γ u₀ B₀ p₀ (gaussianPulseDensity d ε u₀)
    let s := physicalIdealGasEntropy c_v γ
    (∀ t ≥ 0, ∀ x : Vec d, IsConvexThermoState s (mhdDensity (U t x))
        (mhdSpecificInternalEnergy (U t x)) ∧
      mhdIdealGasPressure γ (U t x) * sE s (mhdDensity (U t x))
          (mhdSpecificInternalEnergy (U t x)) + mhdDensity (U t x) ^ 2 *
          sRho s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) = 0) ∧
    (∀ t ≥ 0, ∀ x : Vec d, DifferentiableAt ℝ (fun τ ↦ mhdDensity (U τ x)) t ∧
      DifferentiableAt ℝ (fun τ ↦ mhdMomentum (U τ x)) t ∧
      DifferentiableAt ℝ (fun τ ↦ mhdTotalEnergy (U τ x)) t ∧
      DifferentiableAt ℝ (fun τ ↦ mhdMagnetic (U τ x)) t ∧
      ContDiffAt ℝ 2 (fun y ↦ mhdDensity (U t y)) x ∧
      ContDiffAt ℝ 2 (fun y ↦ mhdMomentum (U t y)) x ∧
      ContDiffAt ℝ 2 (fun y ↦ mhdTotalEnergy (U t y)) x ∧
      ContDiffAt ℝ 2 (fun y ↦ mhdMagnetic (U t y)) x ∧
      DifferentiableAt ℝ (fun y ↦ mhdIdealGasPressure γ (U t y)) x) := by
  intro U s; refine ⟨fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · have hρx_pos : 0 < mhdDensity (U t x) := by
      rw [mhdDensity_contactWaveState]
      exact zero_lt_one.trans (one_lt_gaussianPulseDensity hε ht u₀ x)
    have hex_pos : 0 < mhdSpecificInternalEnergy (U t x) :=
      (mem_mhdAdmissibleSet_iff.mp (mem_mhdAdmissibleSet_contactWaveState (u₀ := u₀) (B₀ := B₀)
        hγ hp₀ (zero_lt_one.trans (one_lt_gaussianPulseDensity hε ht u₀ x)))).2
    have hcvx := isConvexThermoState_physicalIdealGasEntropy hcv hγ hρx_pos hex_pos
    have hp_eq : mhdIdealGasPressure γ (U t x) =
        pressureOfEntropy s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) := by
      rw [mhdIdealGasPressure_def, idealGas_pressureOfEntropy hcv.ne' hγ hρx_pos hex_pos]; ring
    exact ⟨hcvx, hp_eq ▸ pressure_mul_sE_add_sq_mul_sRho hcvx.2.2.1.ne'⟩
  · have ha : 1 + 4 * ε * t ≠ 0 := by nlinarith
    have hρt : DifferentiableAt ℝ (fun τ ↦ gaussianPulseDensity d ε u₀ τ x) t := by
      rw [show (fun τ ↦ gaussianPulseDensity d ε u₀ τ x) = fun τ ↦ 1 + (1 / 2 : ℝ) *
          (1 + 4 * ε * τ) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - τ • u₀‖ ^ 2 / (1 + 4 * ε * τ))
        from funext fun τ ↦ gaussianPulseDensity_def d ε u₀ τ x]
      have ha_d := (differentiableAt_const (1 : ℝ)).add
        ((differentiableAt_const (4 * ε)).mul (differentiableAt_id : DifferentiableAt ℝ id t))
      have hv : DifferentiableAt ℝ (fun τ : ℝ ↦ x - τ • u₀) t :=
        (differentiableAt_const x).sub (differentiableAt_id.smul_const u₀)
      have hn : DifferentiableAt ℝ (fun τ : ℝ ↦ ‖x - τ • u₀‖ ^ 2) t := by
        rw [show (fun τ : ℝ ↦ ‖x - τ • u₀‖ ^ 2) = fun τ ↦ ⟪x - τ • u₀, x - τ • u₀⟫_ℝ from
          funext fun τ ↦ (real_inner_self_eq_norm_sq _).symm]; exact hv.inner ℝ hv
      exact (differentiableAt_const _).add
        (((ha_d.rpow_const (Or.inl ha)).const_mul _).mul ((hn.neg.div ha_d ha).exp))
    have hρx : ContDiffAt ℝ 2 (gaussianPulseDensity d ε u₀ t) x := by
      rw [show gaussianPulseDensity d ε u₀ t = fun y : Vec d ↦ 1 + (1 / 2 : ℝ) *
          (1 + 4 * ε * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖y - t • u₀‖ ^ 2 / (1 + 4 * ε * t))
        from funext fun y ↦ gaussianPulseDensity_def d ε u₀ t y]
      exact (contDiff_const.add (contDiff_const.mul (((((contDiff_id.sub contDiff_const).norm_sq
        ℝ).neg).div_const (1 + 4 * ε * t)).exp))).contDiffAt
    refine ⟨by simpa [U] using hρt, by simpa [U] using hρt.smul_const u₀, ?_,
      differentiableAt_const _, by simpa [U] using hρx,
      by simp only [U, mhdMomentum_contactWaveState]; exact hρx.smul contDiffAt_const,
      ?_, contDiffAt_const, ?_⟩
    · simp only [U, mhdTotalEnergy_contactWaveState]
      exact ((differentiableAt_const _).add ((hρt.const_mul _).mul_const _)).add
        (differentiableAt_const _)
    · simp only [U, mhdTotalEnergy_contactWaveState]
      exact (contDiffAt_const.add ((contDiffAt_const.mul hρx).mul contDiffAt_const)).add
        contDiffAt_const
    · rw [show (fun y ↦ mhdIdealGasPressure γ (U t y)) = fun _ ↦ p₀ from funext fun y ↦
        mhdIdealGasPressure_contactWaveState hγ.ne' (zero_lt_one.trans
          (one_lt_gaussianPulseDensity hε ht u₀ y)).ne']; exact differentiableAt_const _

private lemma gaussianPulseMhd_entropy_eq_log {d : ℕ} {c_v γ p₀ ε : ℝ} (hγ : 1 < γ)
    (hε : 0 < ε) (u₀ B₀ : Vec d) {t : ℝ} (ht : 0 ≤ t) (x : Vec d) :
    physicalIdealGasEntropy c_v γ
        (mhdDensity (contactWaveState γ u₀ B₀ p₀ (gaussianPulseDensity d ε u₀) t x))
        (mhdSpecificInternalEnergy
          (contactWaveState γ u₀ B₀ p₀ (gaussianPulseDensity d ε u₀) t x)) =
      c_v * Real.log (p₀ / gaussianPulseDensity d ε u₀ t x ^ γ) := by
  have hρ_pos := zero_lt_one.trans (one_lt_gaussianPulseDensity hε ht u₀ x)
  rw [mhdDensity_contactWaveState, physicalIdealGasEntropy_eq_log_pressure_div_rpow hρ_pos]
  have hpe := mhdDensity_mul_specificInternalEnergy_contactWaveState (γ := γ) (u₀ := u₀)
    (B₀ := B₀) (p₀ := p₀) (ρ := gaussianPulseDensity d ε u₀) (t := t) (x := x) hρ_pos.ne'
  rw [mhdDensity_contactWaveState] at hpe
  rw [mul_assoc, hpe, mul_div_cancel₀ _ (sub_pos.mpr hγ).ne']

private lemma gaussianPulseMhd_negExp_cond {c_v γ α ρ e : ℝ} (hcv : 0 < c_v) (hγ : 1 < γ)
    (hα : 0 < α) (hρ : 0 < ρ) (he : 0 < e) :
    let σ := physicalIdealGasEntropy c_v γ ρ e; let f : ℝ → ℝ := fun r ↦ -Real.exp (-α * r)
    ContDiffAt ℝ 2 f σ ∧ 0 ≤ deriv f σ ∧
      0 ≤ deriv f σ / specificHeatCp (physicalIdealGasEntropy c_v γ) ρ e - deriv (deriv f) σ := by
  intro σ f
  have hd1 : ∀ r : ℝ, deriv (fun z : ℝ ↦ -Real.exp (-α * z)) r = α * Real.exp (-α * r) :=
    fun r ↦ by
      have hlin : HasDerivAt (fun z : ℝ ↦ -α * z) (-α) r := by
        simpa using (hasDerivAt_id r).const_mul (-α)
      rw [hlin.exp.fun_neg.deriv]; ring
  have hd2 : deriv (deriv (fun z : ℝ ↦ -Real.exp (-α * z))) σ = -α ^ 2 * Real.exp (-α * σ) := by
    have hlin : HasDerivAt (fun z : ℝ ↦ -α * z) (-α) σ := by
      simpa using (hasDerivAt_id σ).const_mul (-α)
    rw [show deriv (fun z : ℝ ↦ -Real.exp (-α * z)) = fun z ↦ α * Real.exp (-α * z) from
      funext hd1]; exact ((hlin.exp.const_mul α).congr_deriv (by ring)).deriv
  have hcp := specificHeatCp_pos (isConvexThermoState_physicalIdealGasEntropy hcv hγ hρ he)
  have hexp : 0 < Real.exp (-α * σ) := Real.exp_pos _
  refine ⟨(contDiffAt_const.mul contDiffAt_id).exp.neg, ?_, ?_⟩
  · change 0 ≤ deriv (fun z : ℝ ↦ -Real.exp (-α * z)) σ
    rw [hd1 σ]; exact (mul_pos hα hexp).le
  · change 0 ≤ deriv (fun z : ℝ ↦ -Real.exp (-α * z)) σ / _ -
      deriv (deriv (fun z : ℝ ↦ -Real.exp (-α * z))) σ
    rw [hd1 σ, hd2, show α * Real.exp (-α * σ) /
        specificHeatCp (physicalIdealGasEntropy c_v γ) ρ e - -α ^ 2 * Real.exp (-α * σ) =
        (α / specificHeatCp (physicalIdealGasEntropy c_v γ) ρ e + α ^ 2) *
          Real.exp (-α * σ) by ring]
    exact (mul_pos (add_pos (div_pos hα hcp) (sq_pos_of_pos hα)) hexp).le

private lemma gaussianPulseMhd_tendsto_entropy {d : ℕ} {c_v γ p₀ ε T : ℝ}
    (hcv : 0 < c_v) (hγ : 1 < γ) (hp₀ : 0 < p₀) (hε : 0 < ε) (u₀ B₀ : Vec d) :
    let U := contactWaveState γ u₀ B₀ p₀ (gaussianPulseDensity d ε u₀)
    let s := physicalIdealGasEntropy c_v γ
    TendstoUniformlyOn (fun x t ↦ s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))
      (fun _ ↦ s 1 (p₀ / (γ - 1))) (comap norm atTop) (Icc 0 T) := by
  intro U s
  have he_star : TendstoUniformlyOn (fun x t ↦ mhdSpecificInternalEnergy (U t x))
      (fun _ ↦ p₀ / (γ - 1)) (comap norm atTop) (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    let c₀ : ℝ := p₀ / (γ - 1); have hc₀ : 0 < c₀ := div_pos hp₀ (sub_pos.mpr hγ)
    intro δ hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (gaussianPulseDensity_tendsto_one hε u₀ T) (δ / c₀) (div_pos hδ hc₀)] with x hx t ht
    have hρ_ge := (gaussianPulseDensity_bounds hε ht.1 u₀ x).1
    have hρ_pos := zero_lt_one.trans_le hρ_ge
    have he_eq : mhdSpecificInternalEnergy (U t x) = c₀ / gaussianPulseDensity d ε u₀ t x := by
      have hpe := mhdDensity_mul_specificInternalEnergy_contactWaveState (γ := γ) (u₀ := u₀)
        (B₀ := B₀) (p₀ := p₀) (ρ := gaussianPulseDensity d ε u₀) (t := t) (x := x) hρ_pos.ne'
      rw [mhdDensity_contactWaveState] at hpe
      exact eq_div_of_mul_eq hρ_pos.ne' (by rw [mul_comm]; exact hpe)
    rw [he_eq, Real.dist_eq, show c₀ - c₀ / gaussianPulseDensity d ε u₀ t x =
        c₀ * (gaussianPulseDensity d ε u₀ t x - 1) / gaussianPulseDensity d ε u₀ t x by
      field_simp [hρ_pos.ne'], abs_div, abs_mul, abs_of_pos hc₀, abs_of_pos hρ_pos]
    have hdist1 : gaussianPulseDensity d ε u₀ t x - 1 < δ / c₀ := by
      have h1 := hx t ht; rw [Real.dist_eq, abs_of_nonpos (by linarith [hρ_ge])] at h1; linarith
    have hnum : c₀ * |gaussianPulseDensity d ε u₀ t x - 1| < δ := by
      rw [abs_of_nonneg (by linarith [hρ_ge])]; exact (lt_div_iff₀' hc₀).mp hdist1
    exact (div_le_self (mul_nonneg hc₀.le (abs_nonneg _)) hρ_ge).trans_lt hnum
  refine tendstoUniformlyOn_entropy_of_tendstoUniformlyOn_state
    (isConvexThermoState_physicalIdealGasEntropy hcv hγ one_pos
      (div_pos hp₀ (sub_pos.mpr hγ))).2.1.continuousAt
    (by simpa [U] using gaussianPulseDensity_tendsto_one hε u₀ T) he_star

private lemma gaussianPulseMhd_strict_entropy_increase {d : ℕ} (hd : 1 ≤ d)
    {c_v γ p₀ ε : ℝ} (hcv : 0 < c_v) (hγ : 1 < γ) (hp₀ : 0 < p₀) (hε : 0 < ε)
    (u₀ B₀ : Vec d) {t : ℝ} (ht : 0 < t)
    (hbdd0 : BddBelow (range fun x ↦ physicalIdealGasEntropy c_v γ
      (mhdDensity (contactWaveState γ u₀ B₀ p₀ (gaussianPulseDensity d ε u₀) 0 x))
      (mhdSpecificInternalEnergy
        (contactWaveState γ u₀ B₀ p₀ (gaussianPulseDensity d ε u₀) 0 x)))) :
    sInf (range fun x ↦ physicalIdealGasEntropy c_v γ
        (mhdDensity (contactWaveState γ u₀ B₀ p₀ (gaussianPulseDensity d ε u₀) 0 x))
        (mhdSpecificInternalEnergy
          (contactWaveState γ u₀ B₀ p₀ (gaussianPulseDensity d ε u₀) 0 x))) <
      sInf (range fun x ↦ physicalIdealGasEntropy c_v γ
        (mhdDensity (contactWaveState γ u₀ B₀ p₀ (gaussianPulseDensity d ε u₀) t x))
        (mhdSpecificInternalEnergy
          (contactWaveState γ u₀ B₀ p₀ (gaussianPulseDensity d ε u₀) t x))) := by
  have hs00 : physicalIdealGasEntropy c_v γ
      (mhdDensity (contactWaveState γ u₀ B₀ p₀ (gaussianPulseDensity d ε u₀) 0 0))
      (mhdSpecificInternalEnergy
        (contactWaveState γ u₀ B₀ p₀ (gaussianPulseDensity d ε u₀) 0 0)) =
      c_v * Real.log (p₀ / (3 / 2 : ℝ) ^ γ) := by
    rw [gaussianPulseMhd_entropy_eq_log hγ hε u₀ B₀ le_rfl 0, gaussianPulseDensity_zero_time,
      norm_zero]; norm_num
  have hinf0_le : sInf (range fun x ↦ physicalIdealGasEntropy c_v γ
      (mhdDensity (contactWaveState γ u₀ B₀ p₀ (gaussianPulseDensity d ε u₀) 0 x))
      (mhdSpecificInternalEnergy
        (contactWaveState γ u₀ B₀ p₀ (gaussianPulseDensity d ε u₀) 0 x))) ≤
      c_v * Real.log (p₀ / (3 / 2 : ℝ) ^ γ) := by rw [← hs00]; exact csInf_le hbdd0 ⟨0, rfl⟩
  let ρMax : ℝ := 1 + (1 / 2 : ℝ) * (1 + 4 * ε * t) ^ (-(d : ℝ) / 2)
  have hρMax_pos : 0 < ρMax := by positivity
  have hρMax_lt : ρMax < 3 / 2 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlt := Real.rpow_lt_one_of_one_lt_of_neg (by nlinarith : 1 < 1 + 4 * ε * t)
      (by linarith : -(d : ℝ) / 2 < 0)
    dsimp only [ρMax]; linarith
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hgap : c_v * Real.log (p₀ / (3 / 2 : ℝ) ^ γ) < c_v * Real.log (p₀ / ρMax ^ γ) :=
    mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos hp₀ (by positivity))
      (div_lt_div_of_pos_left hp₀ (Real.rpow_pos_of_pos hρMax_pos γ)
        (Real.rpow_lt_rpow hρMax_pos.le hρMax_lt hγ_pos))) hcv
  refine lt_of_le_of_lt hinf0_le (lt_of_lt_of_le hgap (le_csInf (range_nonempty _) ?_))
  rintro _ ⟨x, rfl⟩; dsimp only; rw [gaussianPulseMhd_entropy_eq_log hγ hε u₀ B₀ ht.le x]
  have hρ_pos := zero_lt_one.trans (one_lt_gaussianPulseDensity hε ht.le u₀ x)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hp₀ (by positivity))
    (div_le_div_of_nonneg_left hp₀.le (Real.rpow_pos_of_pos hρ_pos γ) (Real.rpow_le_rpow
      hρ_pos.le (gaussianPulseDensity_bounds hε ht.le u₀ x).2.1 hγ_pos.le))) hcv.le

/-- **Joint intended-domain non-vacuity witness on `gaussianPulseMhd`.**
For `1 ≤ d`, `0 < c_v`, `1 < γ`, `0 < p₀`, `0 < ε`, `0 < T`, and `u₀ B₀ : Vec d`, the contact wave
`U := contactWaveState γ u₀ B₀ p₀ (gaussianPulseDensity d ε u₀)` and ideal-gas entropy
`s := physicalIdealGasEntropy c_v γ` jointly witness:
(a) global monolithic MHD satisfaction and admissibility on `[0, ∞) × ℝ^d`;
(b) strictly positive essential infimum of density for all `t > 0` via `positivity_density_global`;
(c) thermodynamic convexity and EOS compatibility for all `t ≥ 0`, `x : Vec d`;
(d) strict minimum entropy increase `sInf (range (s 0)) < sInf (range (s t))` on `(0, T]`;
(e) global strict convexity on `mhdAdmissibleSet d` for `f = id` and `f(σ) = -exp(-α σ)` (`0 < α`);
(f) pointwise generalized entropy inequalities in `ρ f(s)` and `S = -ρ f(s)` forms everywhere on
    `(0, ∞) × ℝ^d`, for `f = id` and `f(σ) = -exp(-α σ)` (`0 < α`). -/
theorem gaussianPulseMhd_joint_witness {d : ℕ} (hd : 1 ≤ d) {c_v γ p₀ ε T : ℝ}
    (hcv : 0 < c_v) (hγ : 1 < γ) (hp₀ : 0 < p₀) (hε : 0 < ε) (hT : 0 < T) (u₀ B₀ : Vec d) :
    let U := contactWaveState γ u₀ B₀ p₀ (gaussianPulseDensity d ε u₀)
    let s := physicalIdealGasEntropy c_v γ
    (IsMonolithicMhdOn (mhdIdealGasPressure γ) ε U (Ici 0 ×ˢ univ) ∧
      ∀ t ≥ 0, ∀ x : Vec d, U t x ∈ mhdAdmissibleSet d) ∧
    (∀ t > 0, 0 < TauCeti.PDE.essInfOnReal univ (fun x ↦ mhdDensity (U t x))) ∧
    (∀ t ≥ 0, ∀ x : Vec d, IsConvexThermoState s (mhdDensity (U t x))
        (mhdSpecificInternalEnergy (U t x)) ∧ mhdIdealGasPressure γ (U t x) * sE s (mhdDensity
          (U t x)) (mhdSpecificInternalEnergy (U t x)) + mhdDensity (U t x) ^ 2 * sRho s
          (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) = 0) ∧
    (∀ t ∈ Ioc 0 T,
      BddBelow (range (fun x ↦ s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))) ∧
      sInf (range (fun x ↦ s (mhdDensity (U 0 x)) (mhdSpecificInternalEnergy (U 0 x)))) <
        sInf (range (fun x ↦ s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))))) ∧
    (StrictConvexOn ℝ (mhdAdmissibleSet d) (mhdGeneralizedEntropy s id) ∧ ∀ α > 0,
      StrictConvexOn ℝ (mhdAdmissibleSet d)
        (mhdGeneralizedEntropy s (fun σ ↦ -Real.exp (-α * σ)))) ∧
    (∀ t > 0, ∀ x : Vec d, (0 ≤ deriv (fun τ ↦ mhdDensity (U τ x) * id (s (mhdDensity (U τ x))
        (mhdSpecificInternalEnergy (U τ x)))) t + spaceDiv (fun y ↦ (mhdDensity (U t y) *
          id (s (mhdDensity (U t y)) (mhdSpecificInternalEnergy (U t y)))) • mhdVelocity (U t y) -
          (ε * mhdDensity (U t y)) • spaceGrad (fun z ↦ id (s (mhdDensity (U t z))
            (mhdSpecificInternalEnergy (U t z)))) y - (ε * id (s (mhdDensity (U t y))
            (mhdSpecificInternalEnergy (U t y)))) • spaceGrad (fun z ↦ mhdDensity (U t z)) y) x ∧
        deriv (fun τ ↦ mhdGeneralizedEntropy s id (U τ x)) t + spaceDiv (fun y ↦
          mhdGeneralizedEntropy s id (U t y) • mhdVelocity (U t y) - ε • spaceGrad (fun z ↦
            mhdGeneralizedEntropy s id (U t z)) y) x ≤ 0) ∧
      ∀ α > 0, 0 ≤ deriv (fun τ ↦ mhdDensity (U τ x) * (-Real.exp (-α * s (mhdDensity (U τ x))
          (mhdSpecificInternalEnergy (U τ x))))) t + spaceDiv (fun y ↦ (mhdDensity (U t y) *
            (-Real.exp (-α * s (mhdDensity (U t y)) (mhdSpecificInternalEnergy (U t y))))) •
            mhdVelocity (U t y) - (ε * mhdDensity (U t y)) • spaceGrad (fun z ↦ -Real.exp (-α *
              s (mhdDensity (U t z)) (mhdSpecificInternalEnergy (U t z)))) y - (ε * (-Real.exp (-α *
              s (mhdDensity (U t y)) (mhdSpecificInternalEnergy (U t y))))) • spaceGrad (fun z ↦
              mhdDensity (U t z)) y) x ∧
        deriv (fun τ ↦ mhdGeneralizedEntropy s (fun σ ↦ -Real.exp (-α * σ)) (U τ x)) t +
          spaceDiv (fun y ↦ mhdGeneralizedEntropy s (fun σ ↦ -Real.exp (-α * σ)) (U t y) •
            mhdVelocity (U t y) - ε • spaceGrad (fun z ↦ mhdGeneralizedEntropy s
              (fun σ ↦ -Real.exp (-α * σ)) (U t z)) y) x ≤ 0) := by
  intro U s
  obtain ⟨hMHD, hAdm⟩ := gaussianPulseMhd_isMonolithicMhdOn hγ hp₀ hε u₀ B₀
  obtain ⟨hThermo, hReg⟩ := gaussianPulseMhd_regularity hcv hγ hp₀ hε u₀ B₀
  have hρ_cont : ContinuousOn (Function.uncurry fun t x ↦ mhdDensity (U t x)) (Ici 0 ×ˢ univ) := by
    rw [show (Function.uncurry fun t x ↦ mhdDensity (U t x)) =
        Function.uncurry (gaussianPulseDensity d ε u₀) from by ext ⟨t, x⟩; simp [U]]
    exact gaussianPulseDensity_contOn d hε u₀
  have hu_eq : ∀ t ≥ 0, (fun y ↦ mhdVelocity (U t y)) = fun _ ↦ u₀ := fun t ht ↦ funext fun y ↦
    mhdVelocity_contactWaveState (zero_lt_one.trans (one_lt_gaussianPulseDensity hε ht u₀ y)).ne'
  have hu_cont : ContinuousOn (Function.uncurry fun t x ↦ mhdVelocity (U t x)) (Ici 0 ×ˢ univ) :=
    continuousOn_const.congr fun q hq ↦ by
      rw [Function.uncurry_apply_pair, congrFun (hu_eq q.1 hq.1) q.2]
  have hdiv_cont : ContinuousOn (fun q : ℝ × Vec d ↦ spaceDiv (fun y ↦ mhdVelocity (U q.1 y)) q.2)
      (Ici 0 ×ˢ univ) := continuousOn_const.congr fun q hq ↦ by rw [hu_eq q.1 hq.1, spaceDiv_const]
  have hess_global : ∀ t > 0, 0 < TauCeti.PDE.essInfOnReal univ (fun x ↦ mhdDensity (U t x)) := by
    refine positivity_density_global hd hε hρ_cont hu_cont hdiv_cont
      (fun t ht x ↦ (hReg t ht.le x).2.2.2.2.1) (fun t ht x ↦ (hReg t ht.le x).1)
      (fun t ht _ ↦ by rw [hu_eq t ht.le]; exact differentiableAt_const _) (fun t ht x ↦ ?_)
      (fun x ↦ (zero_lt_one.trans (one_lt_gaussianPulseDensity hε le_rfl u₀ x)).le.trans_eq
        (mhdDensity_contactWaveState _ _ _ _ _ _ _).symm) (fun _ _ ↦ ⟨1, one_pos, 0, le_rfl,
        fun t ht x _ ↦ by rw [mhdDensity_contactWaveState]; exact
          (gaussianPulseDensity_bounds hε ht.1.le u₀ x).1⟩)
    rw [show (fun y ↦ mhdDensity (U t y) • mhdVelocity (U t y)) = fun y ↦
        gaussianPulseDensity d ε u₀ t y • u₀ from funext fun y ↦ by
          rw [mhdDensity_contactWaveState, congrFun (hu_eq t ht.le) y], show (fun s ↦
        mhdDensity (U s x)) = fun s ↦ gaussianPulseDensity d ε u₀ s x from funext fun s ↦
          mhdDensity_contactWaveState _ _ _ _ _ _ _, show (fun y ↦ mhdDensity (U t y)) =
        gaussianPulseDensity d ε u₀ t from funext fun y ↦ mhdDensity_contactWaveState _ _ _ _ _ _ _]
    exact gaussianPulseDensity_solves_contact hε ht.le u₀ x
  have hsub_cc : Icc 0 T ×ˢ (univ : Set (Vec d)) ⊆ Ici 0 ×ˢ univ :=
    prod_mono Icc_subset_Ici_self le_rfl
  have hcont_s : ContinuousOn (Function.uncurry fun t x ↦
      s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))) (Icc 0 T ×ˢ univ) := by
    refine ContinuousOn.congr (fun q hq ↦ ?_)
      (fun q hq ↦ gaussianPulseMhd_entropy_eq_log hγ hε u₀ B₀ hq.1.1 q.2)
    have hρ1 := zero_lt_one.trans (one_lt_gaussianPulseDensity hε hq.1.1 u₀ q.2)
    exact continuousWithinAt_const.mul ((continuousWithinAt_const.div
      (((gaussianPulseDensity_contOn d hε u₀).mono hsub_cc q hq).rpow_const (Or.inl hρ1.ne'))
      (Real.rpow_pos_of_pos hρ1 γ).ne').log (div_pos hp₀ (Real.rpow_pos_of_pos hρ1 γ)).ne')
  have hmep := minimum_entropy_principle_of_nonneg_initial hd hε hT
    (fun t x htx ↦ hMHD t x ⟨htx.1.1, htx.2⟩) (fun x ↦ (zero_lt_one.trans
      (one_lt_gaussianPulseDensity hε le_rfl u₀ x)).le.trans_eq
      (mhdDensity_contactWaveState _ _ _ _ _ _ _).symm) ⟨1, one_pos, 0, le_rfl, fun t ht x _ ↦ by
      rw [mhdDensity_contactWaveState]; exact (gaussianPulseDensity_bounds hε ht.1.le u₀ x).1⟩
    (fun t ht x h0 ↦ absurd (by simpa [U] using h0) (zero_lt_one.trans
      (one_lt_gaussianPulseDensity hε ht.1.le u₀ x)).ne') (hρ_cont.mono hsub_cc)
    (hu_cont.mono hsub_cc) (hdiv_cont.mono hsub_cc) hcont_s
    (fun t ht _ ↦ by rw [hu_eq t ht.1.le]; exact differentiableAt_const _)
    (fun t ht x _ ↦ (hThermo t ht.1.le x).1) (fun t ht x _ ↦ (hThermo t ht.1.le x).2)
    (fun t ht x ↦ (hReg t ht.1.le x).1) (fun t ht x ↦ (hReg t ht.1.le x).2.1)
    (fun t ht x ↦ (hReg t ht.1.le x).2.2.1) (fun t ht x ↦ (hReg t ht.1.le x).2.2.2.1)
    (fun t ht x ↦ (hReg t ht.1.le x).2.2.2.2.1) (fun t ht x ↦ (hReg t ht.1.le x).2.2.2.2.2.1)
    (fun t ht x ↦ (hReg t ht.1.le x).2.2.2.2.2.2.1)
    (fun t ht x ↦ (hReg t ht.1.le x).2.2.2.2.2.2.2.1)
    (fun t ht x ↦ (hReg t ht.1.le x).2.2.2.2.2.2.2.2)
    (gaussianPulseMhd_tendsto_entropy hcv hγ hp₀ hε u₀ B₀)
  refine ⟨⟨hMHD, fun t ht x ↦ hAdm t x ⟨ht, mem_univ x⟩⟩, hess_global, hThermo,
    fun t ht ↦ ⟨(hmep.2 t ⟨ht.1.le, ht.2⟩).1, gaussianPulseMhd_strict_entropy_increase hd hcv hγ
      hp₀ hε u₀ B₀ ht.1 (hmep.2 0 ⟨le_rfl, hT.le⟩).1⟩,
    ⟨idealGas_strictConvexOn_id hcv hγ, fun α hα ↦ idealGas_strictConvexOn_negExp hcv hγ hα⟩,
    fun t ht x ↦ ?_⟩
  have hD : (t, x) ∈ Ici 0 ×ˢ (univ : Set (Vec d)) := ⟨ht.le, mem_univ x⟩
  obtain ⟨hcvx, hp_eos⟩ := hThermo t ht.le x
  obtain ⟨hρt', hmt', hEt', hBt', hρx', hmx', hEx', hBx', hpx'⟩ := hReg t ht.le x
  have hid_d1 : deriv id (s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))) = 1 :=
    (hasDerivAt_id _).deriv
  have hid_schur : 0 ≤ deriv id (s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))) /
      specificHeatCp s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) -
      deriv (deriv id) (s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))) := by
    rw [hid_d1, show deriv id = fun _ : ℝ ↦ (1 : ℝ) from funext fun _ ↦ (hasDerivAt_id _).deriv,
      deriv_const, sub_zero]; exact (div_pos one_pos (specificHeatCp_pos hcvx)).le
  refine ⟨⟨generalized_entropy_inequality_of_isMonolithicMhdOn hε.le hMHD hD hcvx hp_eos
      contDiffAt_id (hid_d1.symm ▸ zero_le_one) hid_schur hρt' hmt' hEt' hBt' hρx' hmx' hEx' hBx'
      hpx', mhdGeneralizedEntropy_dissipation_le_zero_of_strictPosDef_hessian hε.le hMHD hD hcvx
      hp_eos contDiffAt_id (idealGas_strictPosDef_hessian_id hcv hγ (hAdm t x hD)) hρt' hmt' hEt'
      hBt' hρx' hmx' hEx' hBx' hpx'⟩, fun α hα ↦ ?_⟩
  obtain ⟨hcd_ne, hd1_ne, hschur_ne⟩ :=
    gaussianPulseMhd_negExp_cond hcv hγ hα hcvx.1 (mem_mhdAdmissibleSet_iff.mp (hAdm t x hD)).2
  exact ⟨generalized_entropy_inequality_of_isMonolithicMhdOn hε.le hMHD hD hcvx hp_eos hcd_ne
      hd1_ne hschur_ne hρt' hmt' hEt' hBt' hρx' hmx' hEx' hBx' hpx',
    mhdGeneralizedEntropy_dissipation_le_zero_of_strictPosDef_hessian hε.le hMHD hD hcvx hp_eos
      hcd_ne (idealGas_strictPosDef_hessian_negExp hcv hγ hα (hAdm t x hD)) hρt' hmt' hEt' hBt'
      hρx' hmx' hEx' hBx' hpx'⟩

/-- Concrete 3D monatomic ideal-gas joint non-vacuity witness (`d = 3`, `u₀ = basisVec 0`,
`B₀ = basisVec 1`, `p₀ = 1`, `γ = 5 / 3`, `c_v = 1`, `ε = 1`, `T = 1`, `α = 1`) establishing
simultaneously `u₀ ≠ 0`, `B₀ ≠ 0`, and all parts (a)–(f) of `gaussianPulseMhd_joint_witness`. -/
theorem gaussianPulseMhd_3d_concrete_witness :
    let u₀ : Vec 3 := basisVec 0; let B₀ : Vec 3 := basisVec 1
    let U := contactWaveState (5 / 3) u₀ B₀ 1 (gaussianPulseDensity 3 1 u₀)
    let s := physicalIdealGasEntropy 1 (5 / 3)
    (u₀ ≠ 0 ∧ B₀ ≠ 0) ∧
    (IsMonolithicMhdOn (mhdIdealGasPressure (5 / 3)) 1 U (Ici 0 ×ˢ univ) ∧
      ∀ t ≥ 0, ∀ x : Vec 3, U t x ∈ mhdAdmissibleSet 3) ∧
    (∀ t > 0, 0 < TauCeti.PDE.essInfOnReal univ (fun x ↦ mhdDensity (U t x))) ∧
    (∀ t ≥ 0, ∀ x : Vec 3, IsConvexThermoState s (mhdDensity (U t x))
        (mhdSpecificInternalEnergy (U t x)) ∧ mhdIdealGasPressure (5 / 3) (U t x) * sE s (mhdDensity
          (U t x)) (mhdSpecificInternalEnergy (U t x)) + mhdDensity (U t x) ^ 2 * sRho s
          (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) = 0) ∧
    (∀ t ∈ Ioc (0 : ℝ) 1,
      BddBelow (range (fun x ↦ s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))) ∧
      sInf (range (fun x ↦ s (mhdDensity (U 0 x)) (mhdSpecificInternalEnergy (U 0 x)))) <
        sInf (range (fun x ↦ s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))))) ∧
    (StrictConvexOn ℝ (mhdAdmissibleSet 3) (mhdGeneralizedEntropy s id) ∧
      StrictConvexOn ℝ (mhdAdmissibleSet 3)
        (mhdGeneralizedEntropy s (fun σ ↦ -Real.exp (-(1 : ℝ) * σ)))) ∧
    (∀ t > 0, ∀ x : Vec 3, (0 ≤ deriv (fun τ ↦ mhdDensity (U τ x) * id (s (mhdDensity (U τ x))
        (mhdSpecificInternalEnergy (U τ x)))) t + spaceDiv (fun y ↦ (mhdDensity (U t y) *
          id (s (mhdDensity (U t y)) (mhdSpecificInternalEnergy (U t y)))) • mhdVelocity (U t y) -
          (1 * mhdDensity (U t y)) • spaceGrad (fun z ↦ id (s (mhdDensity (U t z))
            (mhdSpecificInternalEnergy (U t z)))) y - (1 * id (s (mhdDensity (U t y))
            (mhdSpecificInternalEnergy (U t y)))) • spaceGrad (fun z ↦ mhdDensity (U t z)) y) x ∧
        deriv (fun τ ↦ mhdGeneralizedEntropy s id (U τ x)) t + spaceDiv (fun y ↦
          mhdGeneralizedEntropy s id (U t y) • mhdVelocity (U t y) - (1 : ℝ) • spaceGrad (fun z ↦
            mhdGeneralizedEntropy s id (U t z)) y) x ≤ 0) ∧
      (0 ≤ deriv (fun τ ↦ mhdDensity (U τ x) * (-Real.exp (-(1 : ℝ) * s (mhdDensity (U τ x))
          (mhdSpecificInternalEnergy (U τ x))))) t + spaceDiv (fun y ↦ (mhdDensity (U t y) *
            (-Real.exp (-(1 : ℝ) * s (mhdDensity (U t y)) (mhdSpecificInternalEnergy (U t y))))) •
            mhdVelocity (U t y) - (1 * mhdDensity (U t y)) • spaceGrad (fun z ↦ -Real.exp
              (-(1 : ℝ) * s (mhdDensity (U t z)) (mhdSpecificInternalEnergy (U t z)))) y -
            (1 * (-Real.exp (-(1 : ℝ) * s (mhdDensity (U t y))
              (mhdSpecificInternalEnergy (U t y))))) • spaceGrad (fun z ↦ mhdDensity (U t z)) y)
          x ∧
        deriv (fun τ ↦ mhdGeneralizedEntropy s (fun σ ↦ -Real.exp (-(1 : ℝ) * σ)) (U τ x)) t +
          spaceDiv (fun y ↦ mhdGeneralizedEntropy s (fun σ ↦ -Real.exp (-(1 : ℝ) * σ)) (U t y) •
            mhdVelocity (U t y) - (1 : ℝ) • spaceGrad (fun z ↦ mhdGeneralizedEntropy s
              (fun σ ↦ -Real.exp (-(1 : ℝ) * σ)) (U t z)) y) x ≤ 0)) := by
  have huB : (basisVec (0 : Fin 3) : Vec 3) ≠ 0 ∧ (basisVec (1 : Fin 3) : Vec 3) ≠ 0 :=
    ⟨fun h0 ↦ by have h := congrArg (fun v : Vec 3 ↦ v 0) h0; simp [basisVec_apply] at h,
     fun h0 ↦ by have h := congrArg (fun v : Vec 3 ↦ v 1) h0; simp [basisVec_apply] at h⟩
  obtain ⟨ha, hb, hc, hd_mep, ⟨he1, he2⟩, hf⟩ := gaussianPulseMhd_joint_witness
    (d := 3) (by omega) (c_v := 1) (γ := 5 / 3) (p₀ := 1) (ε := 1) (T := 1)
    one_pos (by norm_num) one_pos one_pos one_pos (basisVec 0) (basisVec 1)
  exact ⟨huB, ha, hb, hc, hd_mep, ⟨he1, he2 1 one_pos⟩,
    fun t ht x ↦ ⟨(hf t ht x).1, (hf t ht x).2 1 one_pos⟩⟩

end Papers.arxiv_2206_09568

end
