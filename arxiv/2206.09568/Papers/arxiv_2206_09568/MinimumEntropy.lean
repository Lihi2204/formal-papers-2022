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

public import PaperLib.Analysis.ThermodynamicEntropy
public import Papers.arxiv_2206_09568.Nonconservative

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic

/-!
# Entropy Equation, Dissipation Quadratic Form, and Minimum Entropy Principle (`arXiv:2206.09568`)

Section 3.2 derivation of the specific entropy balance for smooth solutions of the monolithic
parabolic regularization of the ideal MHD equations, negative definiteness of the thermodynamic
dissipation quadratic form `J₁`, the continuous minimum entropy principle via the parabolic weak
minimum principle, and positivity of specific internal energy and ideal-gas pressure for
*Monolithic parabolic regularization of the MHD equations and entropy principles* by Tuan Anh Dao
and Murtazo Nazarov (`arXiv:2206.09568`, `manuscript.tex`).

## Main declarations

- **Heat flux identity (`\eqref{eq:relation_rho_e_se}`)**: `mhdHeatFluxL`, `mhdHeatFluxL_def`,
  `mhdHeatFluxL_zero`, `spaceGrad_comp_space`, `mhdHeatFluxL_eq`.
- **Specific entropy balance (`\label{lemma:entropy_equation}`, `\eqref{eq:minimum_entropy_1}`)**:
  `entropy_equation_of_isMonolithicMhdOn`, `mhdJ1`, `mhdJ1_def`, `mhdJ1_zero`,
  `entropy_equation_with_j1`.
- **Thermodynamic dissipation**: `mhdJ1_eq_j1CoeffMat`,
  `mhdJ1_nonpos`, `mhdJ1_neg`, `entropy_dissipation_nonneg`.
- **Minimum entropy principle**: `tendstoUniformlyOn_entropy_of_tendstoUniformlyOn_state`,
  `minimum_entropy_principle_of_uniform_tendsto`, `minimum_entropy_principle_compact_const`,
  `constIdealGasMhd_minimum_entropy_witness`.
- **Positivity of internal energy and pressure**: `entropy_strictMonoOn_of_sE_pos`,
  `inverse_entropy_strictMono`, `specificInternalEnergy_pos_of_entropy_ge`,
  `specificInternalEnergy_pos_of_strictMono`, `idealGas_internalEnergy_eq_exp_of_entropy`,
  `idealGas_specificInternalEnergy_pos_of_entropy_ge`,
  `idealGas_specificInternalEnergy_pos_of_sE_pos`, `idealGas_pressure_pos_of_entropy_ge`.

## Source correspondence

- Section 3.2, unnumbered lemma (`\eqref{eq:relation_rho_e_se}`): `mhdHeatFluxL`,
  `mhdHeatFluxL_eq`.
- Section 3.2, Lemma `\label{lemma:entropy_equation}` and `\eqref{eq:minimum_entropy_1}`:
  `entropy_equation_of_isMonolithicMhdOn`, `mhdJ1`, `entropy_equation_with_j1`.
- Section 3.2, Lemma `\label{lemma_J_negative}` (`\eqref{eq:J_matrix_form}`,
  `\eqref{eq:J1_matrix}`): `mhdJ1_eq_j1CoeffMat`, `mhdJ1_nonpos`, `mhdJ1_neg`,
  `entropy_dissipation_nonneg`.
- Section 3.2, Theorem 3.2 ("Minimum entropy principle"):
  `minimum_entropy_principle_of_uniform_tendsto`, `minimum_entropy_principle_compact_const`.
- Section 3.2, Remark 3.3 ("Positivity of internal energy") and inverse monotonicity:
  `entropy_strictMonoOn_of_sE_pos`, `inverse_entropy_strictMono`,
  `specificInternalEnergy_pos_of_entropy_ge`, `idealGas_internalEnergy_eq_exp_of_entropy`,
  `idealGas_specificInternalEnergy_pos_of_entropy_ge`, `idealGas_pressure_pos_of_entropy_ge`.

## Formalization Notes

- In `manuscript.tex` (Section 3.2, `\eqref{eq:minimum_entropy_1}`, line 410), the expanded
  entropy balance displays `-\nabla \cdot (\epsilon \rho \nabla s) - a \nabla \rho \cdot \nabla s`
  with an undefined coefficient `a`; expanding `\nabla \cdot (\rho \epsilon \nabla s)` into
  `\epsilon \rho \Delta s + \epsilon \nabla \rho \cdot \nabla s` and isolating the
  `\epsilon \nabla \rho \cdot \nabla s` term absorbed into `J_1` yields the exact identity
  `-\epsilon \rho \Delta s - 2 \epsilon \nabla \rho \cdot \nabla s` recorded in
  `entropy_equation_with_j1`.
- In `manuscript.tex` (proof of Theorem "Minimum entropy principle", line 412), it is stated that
  `\Delta s(\bar{x}(t), t) > 0` at a spatial minimum `\bar{x}(t)`; a smooth spatial minimum only
  guarantees `\Delta s(\bar{x}(t), t) \ge 0`, and the conclusion follows via the weak parabolic
  minimum principle (`TauCeti.ge_of_laplacian_add_fderiv_le_deriv_ge_parabolicBoundary`).
- In `manuscript.tex` (Remark "Positivity of internal energy", line 420), the ideal-gas relation
  `s = c_v \ln((\gamma - 1) e \rho^{1 - \gamma})` implicitly restricts to the physical positive
  internal-energy branch `e > 0`; under Mathlib's totalized real logarithm (`Real.log 0 = 0`,
  `Real.log (-x) = Real.log x`), the ideal-gas positivity statements explicitly guard `0 < e`
  (or invert the logarithm via `Real.exp`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_09568

open InnerProductSpace Laplacian Filter Set Thermodynamics
open scoped Gradient Topology

/-! ### Spatial gradient and divergence helpers -/

private lemma basisFun_eq_basisVec {d : ℕ} (i : Fin d) :
    EuclideanSpace.basisFun (Fin d) ℝ i = basisVec i := by
  ext j
  simp [EuclideanSpace.basisFun_apply, basisVec_apply]

private lemma differentiableAt_spaceGrad {d : ℕ} {ϕ : Vec d → ℝ} {x : Vec d}
    (hϕ : ContDiffAt ℝ 2 ϕ x) : DifferentiableAt ℝ (spaceGrad ϕ) x := by
  have hϕ1 : DifferentiableAt ℝ (fderiv ℝ ϕ) x :=
    (hϕ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [show spaceGrad ϕ = (InnerProductSpace.toDual ℝ (Vec d)).symm ∘ fderiv ℝ ϕ from
    funext fun y ↦ by rw [spaceGrad_def]; rfl]
  exact (InnerProductSpace.toDual ℝ (Vec d)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    |>.differentiableAt.comp x hϕ1

private lemma spaceDiv_congr_nhds {d : ℕ} {v w : Vec d → Vec d} {x : Vec d}
    (h : v =ᶠ[𝓝 x] w) : spaceDiv v x = spaceDiv w x := by
  simp only [spaceDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (fun y ↦ v y i) =ᶠ[𝓝 x] fun y ↦ w y i :=
    h.mono fun y hy ↦ congrArg (fun u : Vec d ↦ u i) hy
  rw [hi.fderiv_eq]

private lemma spaceDiv_spaceGrad_eq_laplacian {d : ℕ} {ϕ : Vec d → ℝ} {x : Vec d}
    (hϕ : ContDiffAt ℝ 2 ϕ x) : spaceDiv (spaceGrad ϕ) x = Δ ϕ x := by
  have hϕ1 : DifferentiableAt ℝ (fderiv ℝ ϕ) x :=
    (hϕ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hϕ1,
    spaceDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [basisFun_eq_basisVec]
  simp_rw [spaceGrad_apply]

private lemma spaceGrad_mul {d : ℕ} {f g : Vec d → ℝ} {x : Vec d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spaceGrad (fun y ↦ f y * g y) x = g x • spaceGrad f x + f x • spaceGrad g x := by
  ext i
  simp only [spaceGrad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [fderiv_fun_mul hf hg, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private lemma spaceGrad_sub {d : ℕ} {f g : Vec d → ℝ} {x : Vec d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    spaceGrad (fun y ↦ f y - g y) x = spaceGrad f x - spaceGrad g x := by
  ext i
  simp only [spaceGrad_apply, PiLp.sub_apply]
  rw [fderiv_fun_sub hf hg, sub_apply]

private lemma spaceGrad_const_mul {d : ℕ} (c : ℝ) {f : Vec d → ℝ} {x : Vec d}
    (hf : DifferentiableAt ℝ f x) :
    spaceGrad (fun y ↦ c * f y) x = c • spaceGrad f x := by
  ext i
  simp only [spaceGrad_apply, PiLp.smul_apply, smul_eq_mul]
  rw [fderiv_const_mul hf, smul_apply, smul_eq_mul]

private lemma spaceGrad_eq_of_hasFDerivAt {d : ℕ} {ϕ : Vec d → ℝ} {f g : Vec d → ℝ}
    {x : Vec d} {a b : ℝ}
    (h : HasFDerivAt ϕ (a • fderiv ℝ f x + b • fderiv ℝ g x) x) :
    spaceGrad ϕ x = a • spaceGrad f x + b • spaceGrad g x := by
  ext i
  simp only [spaceGrad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [h.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

private lemma mhdSpecificInternalEnergy_diff_time {d : ℕ} {U : ℝ → Vec d → MhdState d}
    {t : ℝ} {x : Vec d} (hρ_ne : mhdDensity (U t x) ≠ 0)
    (hρt : DifferentiableAt ℝ (fun τ ↦ mhdDensity (U τ x)) t)
    (hmt : DifferentiableAt ℝ (fun τ ↦ mhdMomentum (U τ x)) t)
    (hEt : DifferentiableAt ℝ (fun τ ↦ mhdTotalEnergy (U τ x)) t)
    (hBt : DifferentiableAt ℝ (fun τ ↦ mhdMagnetic (U τ x)) t) :
    DifferentiableAt ℝ (fun τ ↦ mhdSpecificInternalEnergy (U τ x)) t := by
  have hut : DifferentiableAt ℝ (fun τ ↦ mhdVelocity (U τ x)) t := by
    rw [show (fun τ ↦ mhdVelocity (U τ x)) =
        fun τ ↦ (mhdDensity (U τ x))⁻¹ • mhdMomentum (U τ x) from
      funext fun τ ↦ mhdVelocity_def (U τ x)]
    exact (hρt.inv hρ_ne).smul hmt
  have hℰt : DifferentiableAt ℝ (fun τ ↦ mhdSpecificTotalEnergy (U τ x)) t := by
    rw [show (fun τ ↦ mhdSpecificTotalEnergy (U τ x)) =
        fun τ ↦ mhdTotalEnergy (U τ x) / mhdDensity (U τ x) from
      funext fun τ ↦ mhdSpecificTotalEnergy_def (U τ x)]
    exact hEt.fun_div hρt hρ_ne
  have hkut : DifferentiableAt ℝ (fun τ ↦ mhdSpecificKineticEnergy (U τ x)) t := by
    rw [show (fun τ ↦ mhdSpecificKineticEnergy (U τ x)) =
        fun τ ↦ (1 / 2 : ℝ) * ⟪mhdVelocity (U τ x), mhdVelocity (U τ x)⟫_ℝ from
      funext fun τ ↦ by rw [mhdSpecificKineticEnergy_def, real_inner_self_eq_norm_sq]]
    exact (hut.inner ℝ hut).const_mul (1 / 2 : ℝ)
  have hBt' : DifferentiableAt ℝ (fun τ ↦ mhdSpecificMagneticEnergy (U τ x)) t := by
    rw [show (fun τ ↦ mhdSpecificMagneticEnergy (U τ x)) =
        fun τ ↦ ((1 / 2 : ℝ) * ⟪mhdMagnetic (U τ x), mhdMagnetic (U τ x)⟫_ℝ) /
          mhdDensity (U τ x) from
      funext fun τ ↦ by rw [mhdSpecificMagneticEnergy_def, real_inner_self_eq_norm_sq]]
    exact ((hBt.inner ℝ hBt).const_mul (1 / 2 : ℝ)).fun_div hρt hρ_ne
  rw [show (fun τ ↦ mhdSpecificInternalEnergy (U τ x)) =
      fun τ ↦ mhdSpecificTotalEnergy (U τ x) - mhdSpecificKineticEnergy (U τ x) -
        mhdSpecificMagneticEnergy (U τ x) from
    funext fun τ ↦ mhdSpecificInternalEnergy_def (U τ x)]
  exact (hℰt.fun_sub hkut).fun_sub hBt'

private lemma mhdSpecificInternalEnergy_contDiffAt_space {d : ℕ} {U : Vec d → MhdState d}
    {x : Vec d} (hρ_ne : mhdDensity (U x) ≠ 0)
    (hρ : ContDiffAt ℝ 2 (fun y ↦ mhdDensity (U y)) x)
    (hm : ContDiffAt ℝ 2 (fun y ↦ mhdMomentum (U y)) x)
    (hE : ContDiffAt ℝ 2 (fun y ↦ mhdTotalEnergy (U y)) x)
    (hB : ContDiffAt ℝ 2 (fun y ↦ mhdMagnetic (U y)) x) :
    ContDiffAt ℝ 2 (fun y ↦ mhdSpecificInternalEnergy (U y)) x := by
  have hρinv : ContDiffAt ℝ 2 (fun y ↦ (mhdDensity (U y))⁻¹) x := hρ.inv hρ_ne
  have hu : ContDiffAt ℝ 2 (fun y ↦ mhdVelocity (U y)) x := by
    rw [show (fun y ↦ mhdVelocity (U y)) = fun y ↦ (mhdDensity (U y))⁻¹ • mhdMomentum (U y) from
      funext fun y ↦ mhdVelocity_def (U y)]
    exact hρinv.smul hm
  have hℰ : ContDiffAt ℝ 2 (fun y ↦ mhdSpecificTotalEnergy (U y)) x := by
    rw [show (fun y ↦ mhdSpecificTotalEnergy (U y)) =
        fun y ↦ mhdTotalEnergy (U y) * (mhdDensity (U y))⁻¹ from
      funext fun y ↦ by rw [mhdSpecificTotalEnergy_def, div_eq_mul_inv]]
    exact hE.mul hρinv
  have hku : ContDiffAt ℝ 2 (fun y ↦ mhdSpecificKineticEnergy (U y)) x := by
    rw [show (fun y ↦ mhdSpecificKineticEnergy (U y)) =
        fun y ↦ (1 / 2 : ℝ) * ‖mhdVelocity (U y)‖ ^ 2 from
      funext fun y ↦ mhdSpecificKineticEnergy_def (U y)]
    exact contDiffAt_const.mul (hu.norm_sq ℝ)
  have hBu : ContDiffAt ℝ 2 (fun y ↦ mhdSpecificMagneticEnergy (U y)) x := by
    rw [show (fun y ↦ mhdSpecificMagneticEnergy (U y)) =
        fun y ↦ ((1 / 2 : ℝ) * ‖mhdMagnetic (U y)‖ ^ 2) * (mhdDensity (U y))⁻¹ from
      funext fun y ↦ by rw [mhdSpecificMagneticEnergy_def, div_eq_mul_inv]]
    exact (contDiffAt_const.mul (hB.norm_sq ℝ)).mul hρinv
  rw [show (fun y ↦ mhdSpecificInternalEnergy (U y)) =
      fun y ↦ mhdSpecificTotalEnergy (U y) - mhdSpecificKineticEnergy (U y) -
        mhdSpecificMagneticEnergy (U y) from
    funext fun y ↦ mhdSpecificInternalEnergy_def (U y)]
  exact (hℰ.sub hku).sub hBu

/-! ### Heat flux identity and multivariable spatial chain rule -/

/-- Parabolic internal-energy heat flux vector `l = ε ∇(ρ e)`. -/
def mhdHeatFluxL {d : ℕ} (ε : ℝ) (ρ e : Vec d → ℝ) (x : Vec d) : Vec d :=
  ε • spaceGrad (fun y ↦ ρ y * e y) x

/-- Definitional unfolding of `mhdHeatFluxL`. -/
theorem mhdHeatFluxL_def {d : ℕ} (ε : ℝ) (ρ e : Vec d → ℝ) (x : Vec d) :
    mhdHeatFluxL ε ρ e x = ε • spaceGrad (fun y ↦ ρ y * e y) x := rfl

@[simp]
theorem mhdHeatFluxL_zero {d : ℕ} (ρ e : Vec d → ℝ) (x : Vec d) :
    mhdHeatFluxL 0 ρ e x = 0 := by
  simp [mhdHeatFluxL_def]

/-- Spatial gradient chain rule `∇(s(ρ, e)) = s_ρ ∇ρ + s_e ∇e`. -/
theorem spaceGrad_comp_space {d : ℕ} {s : ℝ → ℝ → ℝ} {ρ e : Vec d → ℝ} {x : Vec d}
    (hs : DifferentiableAt ℝ (Function.uncurry s) (ρ x, e x))
    (hρ : DifferentiableAt ℝ ρ x) (he : DifferentiableAt ℝ e x) :
    spaceGrad (fun y ↦ s (ρ y) (e y)) x =
      sRho s (ρ x) (e x) • spaceGrad ρ x + sE s (ρ x) (e x) • spaceGrad e x :=
  spaceGrad_eq_of_hasFDerivAt
    (hasFDerivAt_comp_space hs hρ.hasFDerivAt he.hasFDerivAt)

/-- Algebraic decomposition of the parabolic internal-energy flux `l = ε ∇(ρ e)` in terms of
`∇ρ` and `∇s`: `l = s_e⁻¹ (e s_e - ρ s_ρ) (ε ∇ρ) + (ε ρ s_e⁻¹) ∇s`. -/
theorem mhdHeatFluxL_eq {d : ℕ} (ε : ℝ) {s : ℝ → ℝ → ℝ} {ρ e : Vec d → ℝ} {x : Vec d}
    (hs : DifferentiableAt ℝ (Function.uncurry s) (ρ x, e x))
    (hsE : sE s (ρ x) (e x) ≠ 0)
    (hρ : DifferentiableAt ℝ ρ x) (he : DifferentiableAt ℝ e x) :
    mhdHeatFluxL ε ρ e x =
      ((sE s (ρ x) (e x))⁻¹ * (e x * sE s (ρ x) (e x) - ρ x * sRho s (ρ x) (e x))) •
          (ε • spaceGrad ρ x) +
        (ε * ρ x * (sE s (ρ x) (e x))⁻¹) • spaceGrad (fun y ↦ s (ρ y) (e y)) x := by
  rw [mhdHeatFluxL_def, spaceGrad_mul hρ he, spaceGrad_comp_space hs hρ he]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hsE]
  ring

/-! ### Specific entropy balance equation -/

/-- Exact specific entropy balance identity for a `C²` solution `U` of `IsMonolithicMhdOn p ε U D`
with nonvanishing density `ρ(t, x) ≠ 0`, positive/nonzero `s_e`, and thermodynamic pressure
compatibility `p s_e + ρ² s_ρ = 0`. -/
theorem entropy_equation_of_isMonolithicMhdOn {d : ℕ} {p : MhdState d → ℝ} {ε : ℝ}
    {s : ℝ → ℝ → ℝ} {U : ℝ → Vec d → MhdState d} {D : Set (ℝ × Vec d)} {t : ℝ} {x : Vec d}
    (hMHD : IsMonolithicMhdOn p ε U D) (hD : (t, x) ∈ D)
    (hρ_ne : mhdDensity (U t x) ≠ 0)
    (hs : ContDiffAt ℝ 2 (Function.uncurry s)
      (mhdDensity (U t x), mhdSpecificInternalEnergy (U t x)))
    (hsE : sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) ≠ 0)
    (hp_eos : p (U t x) * sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) +
      mhdDensity (U t x) ^ 2 * sRho s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) = 0)
    (hρt : DifferentiableAt ℝ (fun τ ↦ mhdDensity (U τ x)) t)
    (hmt : DifferentiableAt ℝ (fun τ ↦ mhdMomentum (U τ x)) t)
    (hEt : DifferentiableAt ℝ (fun τ ↦ mhdTotalEnergy (U τ x)) t)
    (hBt : DifferentiableAt ℝ (fun τ ↦ mhdMagnetic (U τ x)) t)
    (hρx : ContDiffAt ℝ 2 (fun y ↦ mhdDensity (U t y)) x)
    (hmx : ContDiffAt ℝ 2 (fun y ↦ mhdMomentum (U t y)) x)
    (hEx : ContDiffAt ℝ 2 (fun y ↦ mhdTotalEnergy (U t y)) x)
    (hBx : ContDiffAt ℝ 2 (fun y ↦ mhdMagnetic (U t y)) x)
    (hpx : DifferentiableAt ℝ (fun y ↦ p (U t y)) x) :
    mhdDensity (U t x) *
          (deriv (fun τ ↦ s (mhdDensity (U τ x)) (mhdSpecificInternalEnergy (U τ x))) t +
            dirDerivScalar (mhdVelocity (U t x))
              (fun y ↦ s (mhdDensity (U t y)) (mhdSpecificInternalEnergy (U t y))) x) -
        spaceDiv (fun y ↦ (mhdDensity (U t y) * ε) •
          spaceGrad (fun z ↦ s (mhdDensity (U t z)) (mhdSpecificInternalEnergy (U t z))) y) x -
        ⟪ε • spaceGrad (fun y ↦ mhdDensity (U t y)) x,
          spaceGrad (fun y ↦
            mhdSpecificInternalEnergy (U t y) *
                sE s (mhdDensity (U t y)) (mhdSpecificInternalEnergy (U t y)) -
              mhdDensity (U t y) *
                sRho s (mhdDensity (U t y)) (mhdSpecificInternalEnergy (U t y))) x⟫_ℝ +
        ⟪mhdHeatFluxL ε (fun y ↦ mhdDensity (U t y))
            (fun y ↦ mhdSpecificInternalEnergy (U t y)) x,
          spaceGrad (fun y ↦
            sE s (mhdDensity (U t y)) (mhdSpecificInternalEnergy (U t y))) x⟫_ℝ -
        sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) * ε * mhdDensity (U t x) *
          frobeniusInner (vecJacobianMat (fun y ↦ mhdVelocity (U t y)) x)
            (vecJacobianMat (fun y ↦ mhdVelocity (U t y)) x) -
        sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) * ε *
          frobeniusInner (vecJacobianMat (fun y ↦ mhdMagnetic (U t y)) x)
            (vecJacobianMat (fun y ↦ mhdMagnetic (U t y)) x) = 0 := by
  let ρ : ℝ → Vec d → ℝ := fun τ y ↦ mhdDensity (U τ y)
  let e : ℝ → Vec d → ℝ := fun τ y ↦ mhdSpecificInternalEnergy (U τ y)
  let u : ℝ → Vec d → Vec d := fun τ y ↦ mhdVelocity (U τ y)
  let B : ℝ → Vec d → Vec d := fun τ y ↦ mhdMagnetic (U τ y)
  let sField : ℝ → Vec d → ℝ := fun τ y ↦ s (ρ τ y) (e τ y)
  have het : DifferentiableAt ℝ (fun τ ↦ e τ x) t :=
    mhdSpecificInternalEnergy_diff_time hρ_ne hρt hmt hEt hBt
  have hex2 : ContDiffAt ℝ 2 (e t) x :=
    mhdSpecificInternalEnergy_contDiffAt_space hρ_ne hρx hmx hEx hBx
  have hρx_diff : DifferentiableAt ℝ (ρ t) x := hρx.differentiableAt (by norm_num)
  have hex_diff : DifferentiableAt ℝ (e t) x := hex2.differentiableAt (by norm_num)
  have hs_diff : DifferentiableAt ℝ (Function.uncurry s) (ρ t x, e t x) :=
    hs.differentiableAt (by norm_num)
  have hρe_cd : ContDiffAt ℝ 2 (fun y ↦ ρ t y * e t y) x := hρx.mul hex2
  have hs_t : deriv (fun τ ↦ sField τ x) t =
      sRho s (ρ t x) (e t x) * deriv (fun τ ↦ ρ τ x) t +
        sE s (ρ t x) (e t x) * deriv (fun τ ↦ e τ x) t :=
    (hasDerivAt_comp_time hs_diff hρt.hasDerivAt het.hasDerivAt).deriv
  have hs_x : dirDerivScalar (u t x) (sField t) x =
      sRho s (ρ t x) (e t x) * dirDerivScalar (u t x) (ρ t) x +
        sE s (ρ t x) (e t x) * dirDerivScalar (u t x) (e t) x := by
    rw [dirDerivScalar_def, dirDerivScalar_def, dirDerivScalar_def,
      (hasFDerivAt_comp_space hs_diff hρx_diff.hasFDerivAt hex_diff.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have he_bal := internal_energy_balance_expanded_of_isMonolithicMhdOn
    hMHD hD hρ_ne hρt hmt hEt hBt hρx hmx hEx hBx hpx
  have hrho_bal := noncon_rho_of_isMonolithicMhdOn
    hMHD hD hρ_ne hρx_diff (hmx.differentiableAt (by norm_num))
  have hs_prelim : ρ t x * (deriv (fun τ ↦ sField τ x) t + dirDerivScalar (u t x) (sField t) x) +
      (e t x * sE s (ρ t x) (e t x) - ρ t x * sRho s (ρ t x) (e t x)) * (ε * Δ (ρ t) x) -
      sE s (ρ t x) (e t x) * (ε * Δ (fun y ↦ ρ t y * e t y) x) -
      sE s (ρ t x) (e t x) * ε * ρ t x *
        frobeniusInner (vecJacobianMat (u t) x) (vecJacobianMat (u t) x) -
      sE s (ρ t x) (e t x) * ε *
        frobeniusInner (vecJacobianMat (B t) x) (vecJacobianMat (B t) x) = 0 := by
    have h1 := congrArg (sE s (ρ t x) (e t x) * ·) he_bal
    have h2 := congrArg (ρ t x * sRho s (ρ t x) (e t x) * ·) hrho_bal
    have h3 := congrArg (spaceDiv (u t) x * ·) hp_eos
    dsimp only [ρ, e, u, B, sField] at h1 h2 h3 hs_t hs_x ⊢
    rw [hs_t, hs_x]
    linarith [h1, h2, h3]
  let ϕ : Vec d → ℝ := fun y ↦
    e t y * sE s (ρ t y) (e t y) - ρ t y * sRho s (ρ t y) (e t y)
  have hsE_diff : DifferentiableAt ℝ (fun y ↦ sE s (ρ t y) (e t y)) x :=
    (hasFDerivAt_sE_comp_space (ρf := ρ t) (ef := e t) hs
      hρx_diff.hasFDerivAt hex_diff.hasFDerivAt).differentiableAt
  have hsRho_diff : DifferentiableAt ℝ (fun y ↦ sRho s (ρ t y) (e t y)) x :=
    (hasFDerivAt_sRho_comp_space (ρf := ρ t) (ef := e t) hs
      hρx_diff.hasFDerivAt hex_diff.hasFDerivAt).differentiableAt
  have hϕ_diff : DifferentiableAt ℝ ϕ x :=
    (hex_diff.mul hsE_diff).sub (hρx_diff.mul hsRho_diff)
  have hEpsGradRho_diff : DifferentiableAt ℝ (fun y ↦ ε • spaceGrad (ρ t) y) x :=
    (differentiableAt_spaceGrad hρx).const_smul ε
  have hl_diff : DifferentiableAt ℝ (mhdHeatFluxL ε (ρ t) (e t)) x := by
    rw [show mhdHeatFluxL ε (ρ t) (e t) = fun y ↦ ε • spaceGrad (fun z ↦ ρ t z * e t z) y from
      funext fun y ↦ mhdHeatFluxL_def ε (ρ t) (e t) y]
    exact (differentiableAt_spaceGrad hρe_cd).const_smul ε
  have hdiv1 : spaceDiv (fun y ↦ ϕ y • (ε • spaceGrad (ρ t) y)) x =
      ⟪ε • spaceGrad (ρ t) x, spaceGrad ϕ x⟫_ℝ + ϕ x * (ε * Δ (ρ t) x) := by
    rw [spaceDiv_smul_vec hϕ_diff hEpsGradRho_diff, ← spaceGrad_inner_eq_fderiv,
      real_inner_comm (spaceGrad ϕ x),
      show spaceDiv (fun y ↦ ε • spaceGrad (ρ t) y) x = ε * Δ (ρ t) x by
        rw [spaceDiv_const_smul ε (differentiableAt_spaceGrad hρx),
          spaceDiv_spaceGrad_eq_laplacian hρx]]
  have hdiv2 : spaceDiv (fun y ↦ sE s (ρ t y) (e t y) • mhdHeatFluxL ε (ρ t) (e t) y) x =
      ⟪mhdHeatFluxL ε (ρ t) (e t) x,
          spaceGrad (fun y ↦ sE s (ρ t y) (e t y)) x⟫_ℝ +
        sE s (ρ t x) (e t x) * (ε * Δ (fun y ↦ ρ t y * e t y) x) := by
    rw [spaceDiv_smul_vec hsE_diff hl_diff, ← spaceGrad_inner_eq_fderiv,
      real_inner_comm (spaceGrad (fun y ↦ sE s (ρ t y) (e t y)) x),
      show spaceDiv (mhdHeatFluxL ε (ρ t) (e t)) x = ε * Δ (fun y ↦ ρ t y * e t y) x by
        rw [show mhdHeatFluxL ε (ρ t) (e t) =
            fun y ↦ ε • spaceGrad (fun z ↦ ρ t z * e t z) y from
          funext fun y ↦ mhdHeatFluxL_def ε (ρ t) (e t) y,
          spaceDiv_const_smul ε (differentiableAt_spaceGrad hρe_cd),
          spaceDiv_spaceGrad_eq_laplacian hρe_cd]]
  have hdiv_sub : spaceDiv (fun y ↦ ϕ y • (ε • spaceGrad (ρ t) y) -
        sE s (ρ t y) (e t y) • mhdHeatFluxL ε (ρ t) (e t) y) x =
      spaceDiv (fun y ↦ ϕ y • (ε • spaceGrad (ρ t) y)) x -
        spaceDiv (fun y ↦ sE s (ρ t y) (e t y) • mhdHeatFluxL ε (ρ t) (e t) y) x :=
    spaceDiv_sub (hϕ_diff.smul hEpsGradRho_diff) (hsE_diff.smul hl_diff)
  have hnhds_s : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (Function.uncurry s) (ρ t y, e t y) :=
    (hρx.continuousAt.prodMk hex2.continuousAt).eventually (hs.eventually (by norm_num))
  have hnhds_sE : ∀ᶠ y in 𝓝 x, sE s (ρ t y) (e t y) ≠ 0 :=
    hsE_diff.continuousAt.eventually_ne hsE
  have hnhds_ρ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (ρ t) y :=
    (hρx.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hnhds_e : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (e t) y :=
    (hex2.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hflux_nhds :
      (fun y ↦ ϕ y • (ε • spaceGrad (ρ t) y) -
        sE s (ρ t y) (e t y) • mhdHeatFluxL ε (ρ t) (e t) y) =ᶠ[𝓝 x]
      fun y ↦ -((ρ t y * ε) • spaceGrad (sField t) y) := by
    filter_upwards [hnhds_s, hnhds_sE, hnhds_ρ, hnhds_e] with y hy_cd hy_sE hy_ρ hy_e
    have hl_eq := mhdHeatFluxL_eq ε (hy_cd.differentiableAt (by norm_num)) hy_sE hy_ρ hy_e
    rw [hl_eq]
    ext i
    simp only [ϕ, PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      sField]
    field_simp [hy_sE]
    ring
  have hdiv_flux :
      spaceDiv (fun y ↦ ϕ y • (ε • spaceGrad (ρ t) y) -
          sE s (ρ t y) (e t y) • mhdHeatFluxL ε (ρ t) (e t) y) x =
        -spaceDiv (fun y ↦ (ρ t y * ε) • spaceGrad (sField t) y) x := by
    rw [spaceDiv_congr_nhds hflux_nhds, spaceDiv_neg]
  dsimp only [ρ, e, u, B, sField] at hdiv1 hdiv2 hdiv_sub hdiv_flux hs_prelim ⊢
  linarith [hs_prelim, hdiv1, hdiv2, hdiv_sub, hdiv_flux]

/-- Thermodynamic dissipation quadratic form
`J₁(∇ρ, ∇e) = -(ε ∇ρ) ⋅ ∇(e s_e - ρ s_ρ) + l ⋅ ∇s_e + (ε ∇ρ) ⋅ ∇s`. -/
def mhdJ1 {d : ℕ} (ε : ℝ) (s : ℝ → ℝ → ℝ) (ρ e : Vec d → ℝ) (x : Vec d) : ℝ :=
  -⟪ε • spaceGrad ρ x,
      spaceGrad (fun y ↦ e y * sE s (ρ y) (e y) - ρ y * sRho s (ρ y) (e y)) x⟫_ℝ +
    ⟪mhdHeatFluxL ε ρ e x, spaceGrad (fun y ↦ sE s (ρ y) (e y)) x⟫_ℝ +
    ⟪ε • spaceGrad ρ x, spaceGrad (fun y ↦ s (ρ y) (e y)) x⟫_ℝ

/-- Definitional unfolding of `mhdJ1`. -/
theorem mhdJ1_def {d : ℕ} (ε : ℝ) (s : ℝ → ℝ → ℝ) (ρ e : Vec d → ℝ) (x : Vec d) :
    mhdJ1 ε s ρ e x =
      -⟪ε • spaceGrad ρ x,
          spaceGrad (fun y ↦ e y * sE s (ρ y) (e y) - ρ y * sRho s (ρ y) (e y)) x⟫_ℝ +
        ⟪mhdHeatFluxL ε ρ e x, spaceGrad (fun y ↦ sE s (ρ y) (e y)) x⟫_ℝ +
        ⟪ε • spaceGrad ρ x, spaceGrad (fun y ↦ s (ρ y) (e y)) x⟫_ℝ := rfl

@[simp]
theorem mhdJ1_zero {d : ℕ} (s : ℝ → ℝ → ℝ) (ρ e : Vec d → ℝ) (x : Vec d) :
    mhdJ1 0 s ρ e x = 0 := by
  simp [mhdJ1_def]

/-- Expanded parabolic entropy balance isolating the Laplacian, gradient cross-term, `-J₁`, and
the viscous velocity and magnetic dissipation terms. -/
theorem entropy_equation_with_j1 {d : ℕ} {p : MhdState d → ℝ} {ε : ℝ}
    {s : ℝ → ℝ → ℝ} {U : ℝ → Vec d → MhdState d} {D : Set (ℝ × Vec d)} {t : ℝ} {x : Vec d}
    (hMHD : IsMonolithicMhdOn p ε U D) (hD : (t, x) ∈ D)
    (hρ_ne : mhdDensity (U t x) ≠ 0)
    (hs : ContDiffAt ℝ 2 (Function.uncurry s)
      (mhdDensity (U t x), mhdSpecificInternalEnergy (U t x)))
    (hsE : sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) ≠ 0)
    (hp_eos : p (U t x) * sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) +
      mhdDensity (U t x) ^ 2 * sRho s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) = 0)
    (hρt : DifferentiableAt ℝ (fun τ ↦ mhdDensity (U τ x)) t)
    (hmt : DifferentiableAt ℝ (fun τ ↦ mhdMomentum (U τ x)) t)
    (hEt : DifferentiableAt ℝ (fun τ ↦ mhdTotalEnergy (U τ x)) t)
    (hBt : DifferentiableAt ℝ (fun τ ↦ mhdMagnetic (U τ x)) t)
    (hρx : ContDiffAt ℝ 2 (fun y ↦ mhdDensity (U t y)) x)
    (hmx : ContDiffAt ℝ 2 (fun y ↦ mhdMomentum (U t y)) x)
    (hEx : ContDiffAt ℝ 2 (fun y ↦ mhdTotalEnergy (U t y)) x)
    (hBx : ContDiffAt ℝ 2 (fun y ↦ mhdMagnetic (U t y)) x)
    (hpx : DifferentiableAt ℝ (fun y ↦ p (U t y)) x) :
    mhdDensity (U t x) *
          (deriv (fun τ ↦ s (mhdDensity (U τ x)) (mhdSpecificInternalEnergy (U τ x))) t +
            dirDerivScalar (mhdVelocity (U t x))
              (fun y ↦ s (mhdDensity (U t y)) (mhdSpecificInternalEnergy (U t y))) x) -
        ε * mhdDensity (U t x) *
          Δ (fun y ↦ s (mhdDensity (U t y)) (mhdSpecificInternalEnergy (U t y))) x -
        2 * ε *
          ⟪spaceGrad (fun y ↦ mhdDensity (U t y)) x,
            spaceGrad (fun y ↦
              s (mhdDensity (U t y)) (mhdSpecificInternalEnergy (U t y))) x⟫_ℝ =
      -mhdJ1 ε s (fun y ↦ mhdDensity (U t y)) (fun y ↦ mhdSpecificInternalEnergy (U t y)) x +
        sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) * ε * mhdDensity (U t x) *
          frobeniusInner (vecJacobianMat (fun y ↦ mhdVelocity (U t y)) x)
            (vecJacobianMat (fun y ↦ mhdVelocity (U t y)) x) +
        sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) * ε *
          frobeniusInner (vecJacobianMat (fun y ↦ mhdMagnetic (U t y)) x)
            (vecJacobianMat (fun y ↦ mhdMagnetic (U t y)) x) := by
  have heq := entropy_equation_of_isMonolithicMhdOn hMHD hD hρ_ne hs hsE hp_eos
    hρt hmt hEt hBt hρx hmx hEx hBx hpx
  let ρf : Vec d → ℝ := fun y ↦ mhdDensity (U t y)
  let ef : Vec d → ℝ := fun y ↦ mhdSpecificInternalEnergy (U t y)
  let sField : Vec d → ℝ := fun y ↦ s (ρf y) (ef y)
  have hex2 : ContDiffAt ℝ 2 ef x :=
    mhdSpecificInternalEnergy_contDiffAt_space hρ_ne hρx hmx hEx hBx
  have hs_cd : ContDiffAt ℝ 2 sField x := by
    rw [show sField = Function.uncurry s ∘ fun y ↦ (ρf y, ef y) from rfl]
    exact hs.comp x (hρx.prodMk hex2)
  have hdiv_s : spaceDiv (fun y ↦ (ρf y * ε) • spaceGrad sField y) x =
      ε * ⟪spaceGrad ρf x, spaceGrad sField x⟫_ℝ +
        ε * ρf x * Δ sField x := by
    have hρε_diff : DifferentiableAt ℝ (fun y ↦ ρf y * ε) x :=
      (hρx.differentiableAt (by norm_num)).mul_const ε
    rw [spaceDiv_smul_vec hρε_diff (differentiableAt_spaceGrad hs_cd),
      spaceDiv_spaceGrad_eq_laplacian hs_cd, ← spaceGrad_inner_eq_fderiv,
      show spaceGrad (fun y ↦ ρf y * ε) x = ε • spaceGrad ρf x by
        rw [show (fun y ↦ ρf y * ε) = fun y ↦ ε * ρf y from funext fun y ↦ mul_comm _ _]
        exact spaceGrad_const_mul ε (hρx.differentiableAt (by norm_num)),
      inner_smul_left, conj_trivial]
    ring
  have hsmul : ⟪ε • spaceGrad ρf x, spaceGrad sField x⟫_ℝ =
      ε * ⟪spaceGrad ρf x, spaceGrad sField x⟫_ℝ := by
    rw [inner_smul_left, conj_trivial]
  rw [mhdJ1_def]
  change _ = _ at heq
  dsimp only [ρf, ef, sField] at hdiv_s hsmul
  rw [hdiv_s] at heq
  linarith [heq, hsmul]

/-! ### Negative definiteness of `J₁` and entropy dissipation inequality -/

/-- Exact matrix-form expansion of `mhdJ1 ε s ρ e x` in terms of `j1CoeffMat ε s (ρ x) (e x)`,
`‖∇ρ‖²`, `⟪∇ρ, ∇e⟫`, and `‖∇e‖²`. -/
theorem mhdJ1_eq_j1CoeffMat {d : ℕ} (ε : ℝ) {s : ℝ → ℝ → ℝ} {ρ e : Vec d → ℝ} {x : Vec d}
    (hρ_ne : ρ x ≠ 0) (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ x, e x))
    (hρ : DifferentiableAt ℝ ρ x) (he : DifferentiableAt ℝ e x) :
    mhdJ1 ε s ρ e x =
      j1CoeffMat ε s (ρ x) (e x) 0 0 * ‖spaceGrad ρ x‖ ^ 2 +
        2 * j1CoeffMat ε s (ρ x) (e x) 0 1 * ⟪spaceGrad ρ x, spaceGrad e x⟫_ℝ +
        j1CoeffMat ε s (ρ x) (e x) 1 1 * ‖spaceGrad e x‖ ^ 2 := by
  have hs_diff : DifferentiableAt ℝ (Function.uncurry s) (ρ x, e x) :=
    hs.differentiableAt (by norm_num)
  have hsRho_fd := hasFDerivAt_sRho_comp_space hs hρ.hasFDerivAt he.hasFDerivAt
  have hsE_fd := hasFDerivAt_sE_comp_space hs hρ.hasFDerivAt he.hasFDerivAt
  have hsRho_grad : spaceGrad (fun y ↦ sRho s (ρ y) (e y)) x =
      sRhoRho s (ρ x) (e x) • spaceGrad ρ x + sRhoE s (ρ x) (e x) • spaceGrad e x :=
    spaceGrad_eq_of_hasFDerivAt hsRho_fd
  have hsE_grad : spaceGrad (fun y ↦ sE s (ρ y) (e y)) x =
      sRhoE s (ρ x) (e x) • spaceGrad ρ x + sEE s (ρ x) (e x) • spaceGrad e x :=
    spaceGrad_eq_of_hasFDerivAt hsE_fd
  have hs_grad := spaceGrad_comp_space hs_diff hρ he
  have hϕ_grad :
      spaceGrad (fun y ↦ e y * sE s (ρ y) (e y) - ρ y * sRho s (ρ y) (e y)) x =
        (e x * sRhoE s (ρ x) (e x) - sRho s (ρ x) (e x) -
            ρ x * sRhoRho s (ρ x) (e x)) • spaceGrad ρ x +
          (sE s (ρ x) (e x) + e x * sEE s (ρ x) (e x) -
            ρ x * sRhoE s (ρ x) (e x)) • spaceGrad e x := by
    rw [spaceGrad_sub (he.fun_mul hsE_fd.differentiableAt) (hρ.fun_mul hsRho_fd.differentiableAt),
      spaceGrad_mul he hsE_fd.differentiableAt, spaceGrad_mul hρ hsRho_fd.differentiableAt,
      hsE_grad, hsRho_grad]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hl_eq : mhdHeatFluxL ε ρ e x =
      (ε * e x) • spaceGrad ρ x + (ε * ρ x) • spaceGrad e x := by
    rw [mhdHeatFluxL_def, spaceGrad_mul hρ he]
    ext i
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  rw [mhdJ1_def, hϕ_grad, hl_eq, hsE_grad, hs_grad]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm (spaceGrad e x) (spaceGrad ρ x)]
  rw [j1CoeffMat_def, thermoMetricMat_def]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul, entropyConvexA_def, entropyConvexB_def, entropyConvexC_def]
  field_simp [hρ_ne]
  ring

/-- Nonpositivity of `mhdJ1 ε s ρ e x` for `0 < ε` at any convex thermodynamic state. -/
theorem mhdJ1_nonpos {d : ℕ} {ε : ℝ} {s : ℝ → ℝ → ℝ} {ρ e : Vec d → ℝ} {x : Vec d}
    (hε : 0 < ε) (hs : IsConvexThermoState s (ρ x) (e x))
    (hρ : DifferentiableAt ℝ ρ x) (he : DifferentiableAt ℝ e x) :
    mhdJ1 ε s ρ e x ≤ 0 := by
  rw [mhdJ1_eq_j1CoeffMat ε hs.1.ne' hs.2.1 hρ he]
  exact j1CoeffMat_inner_nonpos hε hs (spaceGrad ρ x) (spaceGrad e x)

/-- Strict negativity of `mhdJ1 ε s ρ e x` for `0 < ε` at a convex thermodynamic state whenever
`(∇ρ, ∇e) ≠ (0, 0)`. -/
theorem mhdJ1_neg {d : ℕ} {ε : ℝ} {s : ℝ → ℝ → ℝ} {ρ e : Vec d → ℝ} {x : Vec d}
    (hε : 0 < ε) (hs : IsConvexThermoState s (ρ x) (e x))
    (hρ : DifferentiableAt ℝ ρ x) (he : DifferentiableAt ℝ e x)
    (hgrad : spaceGrad ρ x ≠ 0 ∨ spaceGrad e x ≠ 0) :
    mhdJ1 ε s ρ e x < 0 := by
  rw [mhdJ1_eq_j1CoeffMat ε hs.1.ne' hs.2.1 hρ he]
  exact j1CoeffMat_inner_neg hε hs hgrad

/-- Nonnegativity of the parabolic entropy dissipation operator
`ρ (∂_t s + u ⋅ ∇s) - ε ρ Δs - 2 ε ⟪∇ρ, ∇s⟫ ≥ 0` for `0 < ε` at a convex thermodynamic state. -/
theorem entropy_dissipation_nonneg {d : ℕ} {p : MhdState d → ℝ} {ε : ℝ}
    {s : ℝ → ℝ → ℝ} {U : ℝ → Vec d → MhdState d} {D : Set (ℝ × Vec d)} {t : ℝ} {x : Vec d}
    (hε : 0 < ε) (hMHD : IsMonolithicMhdOn p ε U D) (hD : (t, x) ∈ D)
    (hs : IsConvexThermoState s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))
    (hp_eos : p (U t x) * sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) +
      mhdDensity (U t x) ^ 2 * sRho s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) = 0)
    (hρt : DifferentiableAt ℝ (fun τ ↦ mhdDensity (U τ x)) t)
    (hmt : DifferentiableAt ℝ (fun τ ↦ mhdMomentum (U τ x)) t)
    (hEt : DifferentiableAt ℝ (fun τ ↦ mhdTotalEnergy (U τ x)) t)
    (hBt : DifferentiableAt ℝ (fun τ ↦ mhdMagnetic (U τ x)) t)
    (hρx : ContDiffAt ℝ 2 (fun y ↦ mhdDensity (U t y)) x)
    (hmx : ContDiffAt ℝ 2 (fun y ↦ mhdMomentum (U t y)) x)
    (hEx : ContDiffAt ℝ 2 (fun y ↦ mhdTotalEnergy (U t y)) x)
    (hBx : ContDiffAt ℝ 2 (fun y ↦ mhdMagnetic (U t y)) x)
    (hpx : DifferentiableAt ℝ (fun y ↦ p (U t y)) x) :
    0 ≤ mhdDensity (U t x) *
          (deriv (fun τ ↦ s (mhdDensity (U τ x)) (mhdSpecificInternalEnergy (U τ x))) t +
            dirDerivScalar (mhdVelocity (U t x))
              (fun y ↦ s (mhdDensity (U t y)) (mhdSpecificInternalEnergy (U t y))) x) -
        ε * mhdDensity (U t x) *
          Δ (fun y ↦ s (mhdDensity (U t y)) (mhdSpecificInternalEnergy (U t y))) x -
        2 * ε *
          ⟪spaceGrad (fun y ↦ mhdDensity (U t y)) x,
            spaceGrad (fun y ↦
              s (mhdDensity (U t y)) (mhdSpecificInternalEnergy (U t y))) x⟫_ℝ := by
  have heq := entropy_equation_with_j1 hMHD hD hs.1.ne' hs.2.1 hs.2.2.1.ne' hp_eos
    hρt hmt hEt hBt hρx hmx hEx hBx hpx
  have hex_diff : DifferentiableAt ℝ (fun y ↦ mhdSpecificInternalEnergy (U t y)) x :=
    (mhdSpecificInternalEnergy_contDiffAt_space hs.1.ne' hρx hmx hEx hBx).differentiableAt
      (by norm_num)
  have hJ1 : mhdJ1 ε s (fun y ↦ mhdDensity (U t y))
      (fun y ↦ mhdSpecificInternalEnergy (U t y)) x ≤ 0 :=
    mhdJ1_nonpos hε hs (hρx.differentiableAt (by norm_num)) hex_diff
  have hu_nn : 0 ≤ sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) * ε *
      mhdDensity (U t x) * frobeniusInner (vecJacobianMat (fun y ↦ mhdVelocity (U t y)) x)
        (vecJacobianMat (fun y ↦ mhdVelocity (U t y)) x) :=
    mul_nonneg (mul_nonneg (mul_nonneg hs.2.2.1.le hε.le) hs.1.le) (frobeniusInner_self_nonneg _)
  have hB_nn : 0 ≤ sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) * ε *
      frobeniusInner (vecJacobianMat (fun y ↦ mhdMagnetic (U t y)) x)
        (vecJacobianMat (fun y ↦ mhdMagnetic (U t y)) x) :=
    mul_nonneg (mul_nonneg hs.2.2.1.le hε.le) (frobeniusInner_self_nonneg _)
  linarith [heq, hJ1, hu_nn, hB_nn]

/-! ### Minimum entropy principle -/

private lemma norm_basisVec {d : ℕ} (i : Fin d) : ‖basisVec i‖ = 1 := by
  have hsq : ‖basisVec i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [basisVec_apply]
  nlinarith [norm_nonneg (basisVec i)]

private lemma exists_norm_ge_of_one_le {d : ℕ} (hd : 1 ≤ d) (R : ℝ) :
    ∃ x : Vec d, R ≤ ‖x‖ := by
  let i₀ : Fin d := ⟨0, by omega⟩
  refine ⟨max R 0 • basisVec i₀, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (le_max_right R 0), norm_basisVec, mul_one]
  exact le_max_left R 0

/-- Uniform convergence of `(ρ, e) → (ρ*, e*)` as `‖x‖ → ∞` together with continuity of `s` at
`(ρ*, e*)` implies uniform convergence of `s(ρ, e) → s(ρ*, e*)`. -/
theorem tendstoUniformlyOn_entropy_of_tendstoUniformlyOn_state {d : ℕ}
    {s : ℝ → ℝ → ℝ} {ρ e : ℝ → Vec d → ℝ} {ρStar eStar : ℝ} {T : ℝ}
    (hs : ContinuousAt (Function.uncurry s) (ρStar, eStar))
    (hρ : TendstoUniformlyOn (fun x t ↦ ρ t x) (fun _ ↦ ρStar)
      (Filter.comap norm Filter.atTop) (Set.Icc 0 T))
    (he : TendstoUniformlyOn (fun x t ↦ e t x) (fun _ ↦ eStar)
      (Filter.comap norm Filter.atTop) (Set.Icc 0 T)) :
    TendstoUniformlyOn (fun x t ↦ s (ρ t x) (e t x)) (fun _ ↦ s ρStar eStar)
      (Filter.comap norm Filter.atTop) (Set.Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff] at hρ he ⊢
  intro δ hδ
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hs δ hδ
  filter_upwards [hρ η hη, he η hη] with x hρx hex t ht
  have hdist : dist (ρ t x, e t x) (ρStar, eStar) < η := by
    rw [Prod.dist_eq]
    exact max_lt (by simpa [dist_comm] using hρx t ht) (by simpa [dist_comm] using hex t ht)
  simpa [dist_comm] using hη_ball hdist

/-- **Continuous minimum entropy principle (uniform asymptotic convergence form).**
For a smooth solution `U` of `IsMonolithicMhdOn p ε U ([0, T] × ℝ^d)` (`1 ≤ d`, `0 < ε`, `0 < T`)
satisfying thermodynamic convexity `IsConvexThermoState s ρ e` and `p s_e + ρ² s_ρ = 0` on
`(0, T) × ℝ^d`, continuity of `s(ρ, e)` on `[0, T] × ℝ^d`, and uniform convergence
`s(ρ(t, x), e(t, x)) → s*` for `t ∈ [0, T]` as `‖x‖ → ∞`, the spatial infimum of `s` is bounded
below and nondecreasing in time: `sInf (range (s 0)) ≤ sInf (range (s t))` for all `t ∈ [0, T]`. -/
theorem minimum_entropy_principle_of_uniform_tendsto {d : ℕ} (hd : 1 ≤ d)
    {p : MhdState d → ℝ} {ε T sStar : ℝ} {s : ℝ → ℝ → ℝ}
    {U : ℝ → Vec d → MhdState d}
    (hε : 0 < ε) (hT : 0 < T)
    (hMHD : IsMonolithicMhdOn p ε U (Set.Icc 0 T ×ˢ Set.univ))
    (hcont : ContinuousOn
      (Function.uncurry fun t x ↦
        s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))
      (Set.Icc 0 T ×ˢ Set.univ))
    (hs : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      IsConvexThermoState s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))
    (hp_eos : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      p (U t x) * sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) +
        mhdDensity (U t x) ^ 2 *
          sRho s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) = 0)
    (hρt : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      DifferentiableAt ℝ (fun τ ↦ mhdDensity (U τ x)) t)
    (hmt : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      DifferentiableAt ℝ (fun τ ↦ mhdMomentum (U τ x)) t)
    (hEt : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      DifferentiableAt ℝ (fun τ ↦ mhdTotalEnergy (U τ x)) t)
    (hBt : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      DifferentiableAt ℝ (fun τ ↦ mhdMagnetic (U τ x)) t)
    (hρx : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      ContDiffAt ℝ 2 (fun y ↦ mhdDensity (U t y)) x)
    (hmx : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      ContDiffAt ℝ 2 (fun y ↦ mhdMomentum (U t y)) x)
    (hEx : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      ContDiffAt ℝ 2 (fun y ↦ mhdTotalEnergy (U t y)) x)
    (hBx : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      ContDiffAt ℝ 2 (fun y ↦ mhdMagnetic (U t y)) x)
    (hpx : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      DifferentiableAt ℝ (fun y ↦ p (U t y)) x)
    (htend : TendstoUniformlyOn
      (fun x t ↦ s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))
      (fun _ ↦ sStar) (Filter.comap norm Filter.atTop) (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T,
      BddBelow (Set.range (fun x ↦
        s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))) ∧
      sInf (Set.range (fun x ↦
        s (mhdDensity (U 0 x)) (mhdSpecificInternalEnergy (U 0 x)))) ≤
        sInf (Set.range (fun x ↦
          s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))) := by
  let sField : ℝ → Vec d → ℝ := fun t x ↦
    s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x))
  have htend_m := Metric.tendstoUniformlyOn_iff.mp htend
  have hbdd : ∀ t ∈ Set.Icc 0 T, BddBelow (Set.range (sField t)) := by
    intro t ht
    obtain ⟨R₁, hR₁⟩ :=
      Filter.eventually_atTop.mp (Filter.eventually_comap.mp (htend_m 1 zero_lt_one))
    have hcont_t : Continuous (sField t) :=
      continuous_iff_continuousAt.mpr fun x ↦
        ((hcont.comp (continuousOn_const.prodMk continuousOn_id)
          fun y _ ↦ ⟨ht, Set.mem_univ y⟩) x (Set.mem_univ x)).continuousAt
          (Filter.univ_mem)
    obtain ⟨mK, hmK⟩ := (isCompact_closedBall (0 : Vec d) R₁).bddBelow_image hcont_t.continuousOn
    refine ⟨min mK (sStar - 1), ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : ‖x‖ ≤ R₁
    · have hxB : x ∈ Metric.closedBall (0 : Vec d) R₁ := by simpa [Metric.mem_closedBall] using hx
      exact (min_le_left _ _).trans (hmK ⟨x, hxB, rfl⟩)
    · have hdist := hR₁ ‖x‖ (not_le.mp hx).le x rfl t ht
      rw [Real.dist_eq] at hdist
      have h1 : sStar - 1 ≤ sField t x := by
        dsimp only [sField]
        linarith [(abs_lt.mp hdist).2]
      exact (min_le_right _ _).trans h1
  have hbdd0 : BddBelow (Set.range (sField 0)) := hbdd 0 ⟨le_rfl, hT.le⟩
  let m₀ : ℝ := sInf (Set.range (sField 0))
  have hm₀_le_star : m₀ ≤ sStar := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨Rδ, hRδ⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp (htend_m δ hδ))
    obtain ⟨y, hy⟩ := exists_norm_ge_of_one_le hd Rδ
    have hdist := hRδ ‖y‖ hy y rfl 0 ⟨le_rfl, hT.le⟩
    rw [Real.dist_eq] at hdist
    have hy_le : m₀ ≤ sField 0 y := csInf_le hbdd0 ⟨y, rfl⟩
    dsimp only [sField] at hy_le
    linarith [(abs_lt.mp hdist).1]
  intro t ht
  refine ⟨hbdd t ht, ?_⟩
  refine le_csInf (Set.range_nonempty (sField t)) ?_
  rintro _ ⟨x, rfl⟩
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  suffices hsub : m₀ - η ≤ sField t x by linarith
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp (htend_m η hη))
  let R : ℝ := max R₀ (‖x‖ + 1)
  let K : Set (Vec d) := Metric.closedBall (0 : Vec d) R
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hxK : x ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_add_of_nonneg_right zero_le_one).trans (le_max_right R₀ (‖x‖ + 1))
  let v : ℝ → Vec d → ℝ := fun τ y ↦ sField (τ / ε) y
  let b : ℝ → Vec d → Vec d := fun τ y ↦
    (2 * (mhdDensity (U (τ / ε) y))⁻¹) • spaceGrad (fun z ↦ mhdDensity (U (τ / ε) z)) y -
      ε⁻¹ • mhdVelocity (U (τ / ε) y)
  have hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc 0 (ε * T) ×ˢ K) := by
    have hmap : Set.MapsTo (fun q : ℝ × Vec d ↦ (q.1 / ε, q.2))
        (Set.Icc 0 (ε * T) ×ˢ K) (Set.Icc 0 T ×ˢ Set.univ) := by
      rintro ⟨τ, y⟩ ⟨hτ, _⟩
      exact ⟨⟨div_nonneg hτ.1 hε.le, (div_le_iff₀ hε).mpr (by linarith [hτ.2])⟩, Set.mem_univ y⟩
    exact hcont.comp ((continuous_fst.div_const ε).prodMk continuous_snd).continuousOn hmap
  have hv_cd : ∀ ⦃τ⦄, τ ∈ Set.Ioo 0 (ε * T) → ∀ ⦃y⦄, y ∈ interior K →
      ContDiffAt ℝ 2 (v τ) y := by
    intro τ hτ y _
    have hr : τ / ε ∈ Set.Ioo 0 T :=
      ⟨div_pos hτ.1 hε, (div_lt_iff₀ hε).mpr (by linarith [hτ.2])⟩
    have hey : ContDiffAt ℝ 2 (fun z ↦ mhdSpecificInternalEnergy (U (τ / ε) z)) y :=
      mhdSpecificInternalEnergy_contDiffAt_space (hs _ hr y).1.ne'
        (hρx _ hr y) (hmx _ hr y) (hEx _ hr y) (hBx _ hr y)
    change ContDiffAt ℝ 2 (Function.uncurry s ∘ fun z ↦
      (mhdDensity (U (τ / ε) z), mhdSpecificInternalEnergy (U (τ / ε) z))) y
    exact (hs _ hr y).2.1.comp y ((hρx _ hr y).prodMk hey)
  have hv_diff : ∀ ⦃τ⦄, τ ∈ Set.Ioo 0 (ε * T) → ∀ ⦃y⦄, y ∈ interior K →
      DifferentiableAt ℝ (fun σ ↦ v σ y) τ := by
    intro τ hτ y _
    have hr : τ / ε ∈ Set.Ioo 0 T :=
      ⟨div_pos hτ.1 hε, (div_lt_iff₀ hε).mpr (by linarith [hτ.2])⟩
    have he_t : DifferentiableAt ℝ (fun σ ↦ mhdSpecificInternalEnergy (U σ y)) (τ / ε) :=
      mhdSpecificInternalEnergy_diff_time (hs _ hr y).1.ne'
        (hρt _ hr y) (hmt _ hr y) (hEt _ hr y) (hBt _ hr y)
    have hs_t : DifferentiableAt ℝ (fun σ ↦ sField σ y) (τ / ε) :=
      (hasDerivAt_comp_time ((hs _ hr y).2.1.differentiableAt (by norm_num))
        (hρt _ hr y).hasDerivAt he_t.hasDerivAt).differentiableAt
    exact (hs_t.hasDerivAt.comp τ ((hasDerivAt_id τ).div_const ε)).differentiableAt
  have hv_super : ∀ ⦃τ⦄, τ ∈ Set.Ioo 0 (ε * T) → ∀ ⦃y⦄, y ∈ interior K →
      Δ (v τ) y + fderiv ℝ (v τ) y (b τ y) ≤ deriv (fun σ ↦ v σ y) τ := by
    intro τ hτ y _
    have hr : τ / ε ∈ Set.Ioo 0 T :=
      ⟨div_pos hτ.1 hε, (div_lt_iff₀ hε).mpr (by linarith [hτ.2])⟩
    let r : ℝ := τ / ε
    have he_t : DifferentiableAt ℝ (fun σ ↦ mhdSpecificInternalEnergy (U σ y)) r :=
      mhdSpecificInternalEnergy_diff_time (hs r hr y).1.ne'
        (hρt r hr y) (hmt r hr y) (hEt r hr y) (hBt r hr y)
    have hs_t : DifferentiableAt ℝ (fun σ ↦ sField σ y) r :=
      (hasDerivAt_comp_time ((hs r hr y).2.1.differentiableAt (by norm_num))
        (hρt r hr y).hasDerivAt he_t.hasDerivAt).differentiableAt
    have hderiv_v : deriv (fun σ ↦ v σ y) τ = ε⁻¹ * deriv (fun σ ↦ sField σ y) r := by
      have hc := hs_t.hasDerivAt.comp τ ((hasDerivAt_id τ).div_const ε)
      simpa [v, r, one_div, Function.comp_def] using hc.deriv.trans (mul_comm _ _)
    have hdiss := entropy_dissipation_nonneg hε hMHD ⟨⟨hr.1.le, hr.2.le⟩, Set.mem_univ y⟩
      (hs r hr y) (hp_eos r hr y) (hρt r hr y) (hmt r hr y) (hEt r hr y) (hBt r hr y)
      (hρx r hr y) (hmx r hr y) (hEx r hr y) (hBx r hr y) (hpx r hr y)
    have hfderiv_b : fderiv ℝ (v τ) y (b τ y) =
        2 * (mhdDensity (U r y))⁻¹ *
            ⟪spaceGrad (fun z ↦ mhdDensity (U r z)) y, spaceGrad (sField r) y⟫_ℝ -
          ε⁻¹ * dirDerivScalar (mhdVelocity (U r y)) (sField r) y := by
      change fderiv ℝ (sField r) y
        ((2 * (mhdDensity (U r y))⁻¹) • spaceGrad (fun z ↦ mhdDensity (U r z)) y -
          ε⁻¹ • mhdVelocity (U r y)) = _
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← spaceGrad_inner_eq_fderiv, real_inner_comm (spaceGrad (sField r) y),
        ← dirDerivScalar_def]
    have hρ_pos : 0 < mhdDensity (U r y) := (hs r hr y).1
    have hεp : 0 < ε * mhdDensity (U r y) := mul_pos hε hρ_pos
    refine le_of_mul_le_mul_left ?_ hεp
    rw [mul_add, hfderiv_b, hderiv_v]
    have h1 : ε * mhdDensity (U r y) *
        (2 * (mhdDensity (U r y))⁻¹ *
            ⟪spaceGrad (fun z ↦ mhdDensity (U r z)) y, spaceGrad (sField r) y⟫_ℝ -
          ε⁻¹ * dirDerivScalar (mhdVelocity (U r y)) (sField r) y) =
        2 * ε * ⟪spaceGrad (fun z ↦ mhdDensity (U r z)) y, spaceGrad (sField r) y⟫_ℝ -
          mhdDensity (U r y) * dirDerivScalar (mhdVelocity (U r y)) (sField r) y := by
      field_simp [hε.ne', hρ_pos.ne']
    have h2 : ε * mhdDensity (U r y) * (ε⁻¹ * deriv (fun σ ↦ sField σ y) r) =
        mhdDensity (U r y) * deriv (fun σ ↦ sField σ y) r := by
      field_simp [hε.ne']
    rw [h1, h2]
    change _ ≤ _ at hdiss
    dsimp only [sField, r] at hdiss ⊢
    linarith [hdiss]
  have hv_init : ∀ ⦃y⦄, y ∈ K → m₀ - η ≤ v 0 y := fun y _ ↦ by
    have h0 : m₀ ≤ sField 0 y := csInf_le hbdd0 ⟨y, rfl⟩
    simpa [v, zero_div] using sub_le_self m₀ hη.le |>.trans h0
  have hv_lat : ∀ ⦃τ⦄, τ ∈ Set.Icc 0 (ε * T) → ∀ ⦃y⦄, y ∈ frontier K → m₀ - η ≤ v τ y := by
    intro τ hτ y hy
    have hball_sub : Metric.ball (0 : Vec d) R ⊆ interior K :=
      Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall
    have hy_not_ball : y ∉ Metric.ball (0 : Vec d) R := fun hyb ↦ hy.2 (hball_sub hyb)
    have hRy : R ≤ ‖y‖ := by
      simpa [Metric.mem_ball, dist_zero_right, not_lt] using hy_not_ball
    have hR0y : R₀ ≤ ‖y‖ := (le_max_left R₀ (‖x‖ + 1)).trans hRy
    have hr_mem : τ / ε ∈ Set.Icc 0 T :=
      ⟨div_nonneg hτ.1 hε.le, (div_le_iff₀ hε).mpr (by linarith [hτ.2])⟩
    have hdist := hR₀ ‖y‖ hR0y y rfl (τ / ε) hr_mem
    rw [Real.dist_eq] at hdist
    have hs_ge : sStar - η ≤ v τ y := by
      change sStar - η ≤ s (mhdDensity (U (τ / ε) y)) (mhdSpecificInternalEnergy (U (τ / ε) y))
      linarith [(abs_lt.mp hdist).2]
    linarith [hm₀_le_star, hs_ge]
  have hmin := TauCeti.ge_of_laplacian_add_fderiv_le_deriv_ge_parabolicBoundary
    hK hv_cont hv_cd hv_diff hv_super hv_init hv_lat
    ⟨mul_nonneg hε.le ht.1, mul_le_mul_of_nonneg_left ht.2 hε.le⟩ hxK
  simpa [v, mul_div_cancel_left₀ _ hε.ne'] using hmin

/-- **Continuous minimum entropy principle (constant outside a compact ball).**
If `(ρ(t, x), e(t, x)) = (ρ*, e*)` for all `t ∈ [0, T]` and `‖x‖ > R₀`, then the spatial infimum
of `s` is bounded below and satisfies `sInf (range (s 0)) ≤ sInf (range (s t))` and
`sInf (range (s 0)) ≤ s ρ* e*` for all `t ∈ [0, T]`. -/
theorem minimum_entropy_principle_compact_const {d : ℕ} (hd : 1 ≤ d)
    {p : MhdState d → ℝ} {ε T R₀ ρStar eStar : ℝ} {s : ℝ → ℝ → ℝ}
    {U : ℝ → Vec d → MhdState d}
    (hε : 0 < ε) (hT : 0 < T)
    (hMHD : IsMonolithicMhdOn p ε U (Set.Icc 0 T ×ˢ Set.univ))
    (hcont : ContinuousOn
      (Function.uncurry fun t x ↦
        s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))
      (Set.Icc 0 T ×ˢ Set.univ))
    (hs : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      IsConvexThermoState s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))
    (hp_eos : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      p (U t x) * sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) +
        mhdDensity (U t x) ^ 2 *
          sRho s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) = 0)
    (hρt : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      DifferentiableAt ℝ (fun τ ↦ mhdDensity (U τ x)) t)
    (hmt : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      DifferentiableAt ℝ (fun τ ↦ mhdMomentum (U τ x)) t)
    (hEt : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      DifferentiableAt ℝ (fun τ ↦ mhdTotalEnergy (U τ x)) t)
    (hBt : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      DifferentiableAt ℝ (fun τ ↦ mhdMagnetic (U τ x)) t)
    (hρx : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      ContDiffAt ℝ 2 (fun y ↦ mhdDensity (U t y)) x)
    (hmx : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      ContDiffAt ℝ 2 (fun y ↦ mhdMomentum (U t y)) x)
    (hEx : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      ContDiffAt ℝ 2 (fun y ↦ mhdTotalEnergy (U t y)) x)
    (hBx : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      ContDiffAt ℝ 2 (fun y ↦ mhdMagnetic (U t y)) x)
    (hpx : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      DifferentiableAt ℝ (fun y ↦ p (U t y)) x)
    (hconst : ∀ t ∈ Set.Icc 0 T, ∀ x : Vec d, R₀ < ‖x‖ →
      mhdDensity (U t x) = ρStar ∧ mhdSpecificInternalEnergy (U t x) = eStar) :
    ∀ t ∈ Set.Icc 0 T,
      BddBelow (Set.range (fun x ↦
        s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))) ∧
      sInf (Set.range (fun x ↦
        s (mhdDensity (U 0 x)) (mhdSpecificInternalEnergy (U 0 x)))) ≤
        sInf (Set.range (fun x ↦
          s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))) ∧
      sInf (Set.range (fun x ↦
        s (mhdDensity (U 0 x)) (mhdSpecificInternalEnergy (U 0 x)))) ≤ s ρStar eStar := by
  have htend : TendstoUniformlyOn
      (fun x t ↦ s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))
      (fun _ ↦ s ρStar eStar) (Filter.comap norm Filter.atTop) (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    rw [Filter.eventually_comap]
    refine Filter.eventually_atTop.mpr ⟨R₀ + 1, fun r hr x hxr t ht ↦ ?_⟩
    have hgt : R₀ < ‖x‖ := by linarith [hxr ▸ hr]
    obtain ⟨hρ_eq, he_eq⟩ := hconst t ht x hgt
    simpa [hρ_eq, he_eq] using hδ
  have hmep := minimum_entropy_principle_of_uniform_tendsto hd hε hT hMHD hcont hs hp_eos
    hρt hmt hEt hBt hρx hmx hEx hBx hpx htend
  have hbdd0 := (hmep 0 ⟨le_rfl, hT.le⟩).1
  obtain ⟨y₀, hy₀⟩ := exists_norm_ge_of_one_le hd (R₀ + 1)
  obtain ⟨hρ0, he0⟩ := hconst 0 ⟨le_rfl, hT.le⟩ y₀ (by linarith)
  have hstar : sInf (Set.range (fun x ↦
      s (mhdDensity (U 0 x)) (mhdSpecificInternalEnergy (U 0 x)))) ≤ s ρStar eStar := by
    have hle := csInf_le hbdd0 ⟨y₀, rfl⟩
    simpa [hρ0, he0] using hle
  exact fun t ht ↦ ⟨(hmep t ht).1, (hmep t ht).2, hstar⟩

/-! ### Positivity of internal energy and ideal-gas pressure -/

/-- Strict monotonicity of `e ↦ s ρ e` on a convex domain `D ⊆ ℝ` with `0 < sE s ρ e` on
`interior D`. -/
theorem entropy_strictMonoOn_of_sE_pos {s : ℝ → ℝ → ℝ} {ρ : ℝ} {D : Set ℝ}
    (hD : Convex ℝ D) (hcont : ContinuousOn (fun e ↦ s ρ e) D)
    (hsE : ∀ e ∈ interior D, 0 < sE s ρ e) :
    StrictMonoOn (fun e ↦ s ρ e) D :=
  strictMonoOn_of_deriv_pos hD hcont fun e he ↦ by
    rw [← sE_def]
    exact hsE e he

/-- Strict monotonicity of the inverse specific internal energy `σ ↦ eInv σ` with respect to
specific entropy `σ` on `S ⊆ ℝ` when `0 < sE s ρ e` on `Ioi 0`. -/
theorem inverse_entropy_strictMono {s : ℝ → ℝ → ℝ} {ρ : ℝ} {S : Set ℝ} {eInv : ℝ → ℝ}
    (hcont : ContinuousOn (fun e ↦ s ρ e) (Set.Ioi 0))
    (hsE : ∀ e ∈ Set.Ioi 0, 0 < sE s ρ e)
    (heInv_mem : ∀ σ ∈ S, eInv σ ∈ Set.Ioi 0)
    (heInv_eq : ∀ σ ∈ S, s ρ (eInv σ) = σ) :
    StrictMonoOn eInv S := by
  have hmono : StrictMonoOn (fun e ↦ s ρ e) (Set.Ioi 0) :=
    entropy_strictMonoOn_of_sE_pos (convex_Ioi 0) hcont (by simpa [interior_Ioi] using hsE)
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  by_contra hle
  rw [not_lt] at hle
  rcases hle.eq_or_lt with heq | hlt'
  · have hσ_eq : σ₂ = σ₁ := by rw [← heInv_eq σ₂ hσ₂, ← heInv_eq σ₁ hσ₁, heq]
    linarith
  · have hlt_s := hmono (heInv_mem σ₂ hσ₂) (heInv_mem σ₁ hσ₁) hlt'
    dsimp only at hlt_s
    rw [heInv_eq σ₂ hσ₂, heInv_eq σ₁ hσ₁] at hlt_s
    linarith

/-- Positivity of specific internal energy `e` and total internal energy `ρ * e` from an entropy
lower bound `sMin ≤ s ρ e` whenever nonpositive internal energies satisfy `s ρ u < sMin`. -/
theorem specificInternalEnergy_pos_of_entropy_ge {s : ℝ → ℝ → ℝ} {ρ e sMin : ℝ}
    (hρ : 0 < ρ) (hbelow : ∀ u ≤ 0, s ρ u < sMin) (hs : sMin ≤ s ρ e) :
    0 < e ∧ 0 < ρ * e := by
  have he : 0 < e := by
    by_contra hle
    exact absurd (hbelow e (not_lt.mp hle)) (not_lt.mpr hs)
  exact ⟨he, mul_pos hρ he⟩

/-- Positivity of specific internal energy `e` and `ρ * e` when `e ↦ s ρ e` is strictly
increasing on `ℝ` and `s ρ 0 < sMin ≤ s ρ e`. -/
theorem specificInternalEnergy_pos_of_strictMono {s : ℝ → ℝ → ℝ} {ρ e sMin : ℝ}
    (hρ : 0 < ρ) (hmono : StrictMono (fun u ↦ s ρ u))
    (h0 : s ρ 0 < sMin) (hs : sMin ≤ s ρ e) :
    0 < e ∧ 0 < ρ * e :=
  specificInternalEnergy_pos_of_entropy_ge hρ
    (fun _ hu ↦ (hmono.monotone hu).trans_lt h0) hs

/-- Exact exponential inversion of `physicalIdealGasEntropy` on the physical branch `0 < e`:
`e = (γ - 1)⁻¹ * ρ ^ (γ - 1) * exp (s / c_v)`. -/
theorem idealGas_internalEnergy_eq_exp_of_entropy {c_v γ ρ e : ℝ}
    (hcv : 0 < c_v) (hγ : 1 < γ) (hρ : 0 < ρ) (he : 0 < e) :
    e = (γ - 1)⁻¹ * ρ ^ (γ - 1) * Real.exp (physicalIdealGasEntropy c_v γ ρ e / c_v) := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have harg : 0 < (γ - 1) * e * ρ ^ (1 - γ) :=
    mul_pos (mul_pos hγ1 he) (Real.rpow_pos_of_pos hρ (1 - γ))
  have hdiv : physicalIdealGasEntropy c_v γ ρ e / c_v =
      Real.log ((γ - 1) * e * ρ ^ (1 - γ)) := by
    rw [physicalIdealGasEntropy_def, mul_div_cancel_left₀ _ hcv.ne']
  have hrpow : ρ ^ (γ - 1) * ρ ^ (1 - γ) = 1 := by
    rw [← Real.rpow_add hρ]
    simp
  rw [hdiv, Real.exp_log harg]
  calc e = (γ - 1)⁻¹ * ((γ - 1) * e) * 1 := by field_simp [hγ1.ne']
    _ = (γ - 1)⁻¹ * ((γ - 1) * e) * (ρ ^ (γ - 1) * ρ ^ (1 - γ)) := by rw [hrpow]
    _ = (γ - 1)⁻¹ * ρ ^ (γ - 1) * ((γ - 1) * e * ρ ^ (1 - γ)) := by ring

/-- On the physical ideal-gas branch `0 < e`, an entropy lower bound `sMin ≤ s` implies the
explicit positive lower bound `(γ - 1)⁻¹ * ρ ^ (γ - 1) * exp (sMin / c_v) ≤ e` and `0 < ρ * e`. -/
theorem idealGas_specificInternalEnergy_pos_of_entropy_ge {c_v γ ρ e sMin : ℝ}
    (hcv : 0 < c_v) (hγ : 1 < γ) (hρ : 0 < ρ) (he : 0 < e)
    (hs : sMin ≤ physicalIdealGasEntropy c_v γ ρ e) :
    (γ - 1)⁻¹ * ρ ^ (γ - 1) * Real.exp (sMin / c_v) ≤ e ∧
      0 < (γ - 1)⁻¹ * ρ ^ (γ - 1) * Real.exp (sMin / c_v) ∧ 0 < ρ * e := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hρpow : 0 < ρ ^ (γ - 1) := Real.rpow_pos_of_pos hρ (γ - 1)
  have hexp_le : Real.exp (sMin / c_v) ≤ Real.exp (physicalIdealGasEntropy c_v γ ρ e / c_v) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hs hcv.le)
  have he_eq := idealGas_internalEnergy_eq_exp_of_entropy hcv hγ hρ he
  have hmul := mul_le_mul_of_nonneg_left hexp_le (mul_pos (inv_pos.mpr hγ1) hρpow).le
  rw [← he_eq] at hmul
  exact ⟨hmul, by positivity, mul_pos hρ he⟩

/-- Positive temperature `0 < sE (physicalIdealGasEntropy c_v γ) ρ e` forces `0 < e`. -/
theorem idealGas_specificInternalEnergy_pos_of_sE_pos {c_v γ ρ e : ℝ}
    (hcv : 0 < c_v) (hγ : 1 < γ) (hρ : 0 < ρ)
    (hsE : 0 < sE (physicalIdealGasEntropy c_v γ) ρ e) : 0 < e := by
  by_contra hle
  rw [not_lt] at hle
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hρpow : 0 < ρ ^ (1 - γ) := Real.rpow_pos_of_pos hρ (1 - γ)
  rcases hle.eq_or_lt with rfl | he_neg
  · have hnot : ¬DifferentiableAt ℝ (fun u ↦ physicalIdealGasEntropy c_v γ ρ u) 0 := by
      intro hd
      have hlim := hd.continuousAt.tendsto
      have h0 : physicalIdealGasEntropy c_v γ ρ 0 = 0 := by
        simp [physicalIdealGasEntropy_def]
      rw [h0] at hlim
      have hpos_seq :
          Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hlog_bot : Filter.Tendsto
          (fun n : ℕ ↦ c_v * Real.log ((γ - 1) * (1 / ((n : ℝ) + 1)) * ρ ^ (1 - γ)))
          Filter.atTop Filter.atBot := by
        have harg : Filter.Tendsto
            (fun n : ℕ ↦ (γ - 1) * (1 / ((n : ℝ) + 1)) * ρ ^ (1 - γ))
            Filter.atTop (𝓝[>] 0) := by
          refine Filter.tendsto_inf.mpr ⟨?_, Filter.tendsto_principal.mpr ?_⟩
          · have hlim0 := ((hpos_seq.const_mul (γ - 1)).mul_const (ρ ^ (1 - γ)))
            simpa using hlim0
          · exact Filter.Eventually.of_forall fun n ↦
              mul_pos (mul_pos hγ1 (div_pos one_pos (by positivity))) hρpow
        exact Filter.Tendsto.const_mul_atBot hcv (Real.tendsto_log_nhdsGT_zero.comp harg)
      have hbot_eq := hlim.comp hpos_seq
      obtain ⟨N₁, hN₁⟩ :=
        Filter.eventually_atTop.mp (hbot_eq (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atBot.mp hlog_bot (-2))
      have h1 : (-1 : ℝ) < physicalIdealGasEntropy c_v γ ρ (1 / ((↑(max N₁ N₂) : ℝ) + 1)) :=
        hN₁ (max N₁ N₂) (le_max_left _ _)
      have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
      rw [physicalIdealGasEntropy_def] at h1
      linarith
    rw [sE_def, deriv_zero_of_not_differentiableAt hnot] at hsE
    exact lt_irrefl 0 hsE
  · have hev : (fun u ↦ physicalIdealGasEntropy c_v γ ρ u) =ᶠ[𝓝 e]
        fun u ↦ c_v * Real.log (-((γ - 1) * u * ρ ^ (1 - γ))) := by
      filter_upwards [eventually_lt_nhds he_neg] with u hu
      have hu_neg : (γ - 1) * u * ρ ^ (1 - γ) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hγ1 hu) hρpow
      rw [physicalIdealGasEntropy_def, ← Real.log_abs, abs_of_neg hu_neg]
    have harg_neg : (γ - 1) * e * ρ ^ (1 - γ) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hγ1 he_neg) hρpow
    have hd : HasDerivAt (fun u ↦ c_v * Real.log (-((γ - 1) * u * ρ ^ (1 - γ))))
        (c_v * e⁻¹) e := by
      have hlin : HasDerivAt (fun u ↦ -((γ - 1) * u * ρ ^ (1 - γ)))
          (-((γ - 1) * ρ ^ (1 - γ))) e := by
        have h1 := ((hasDerivAt_id e).const_mul (γ - 1)).mul_const (ρ ^ (1 - γ))
        simpa using h1.fun_neg
      have hlog := (hlin.log (neg_pos.mpr harg_neg).ne').const_mul c_v
      convert hlog using 1
      field_simp [hγ1.ne', hρpow.ne', he_neg.ne]
    have hsE_eq : sE (physicalIdealGasEntropy c_v γ) ρ e = c_v * e⁻¹ := by
      rw [sE_def, hev.deriv_eq, hd.deriv]
    rw [hsE_eq] at hsE
    have hneg_val : c_v * e⁻¹ < 0 := mul_neg_of_pos_of_neg hcv (inv_lt_zero.mpr he_neg)
    linarith

/-- On the physical ideal-gas branch `0 < e` with `0 < ρ`, an entropy lower bound
`sMin ≤ physicalIdealGasEntropy c_v γ ρ e` yields the positive pressure bound
`ρ ^ γ * exp (sMin / c_v) ≤ mhdIdealGasPressure γ U` and `0 < mhdIdealGasPressure γ U`. -/
theorem idealGas_pressure_pos_of_entropy_ge {d : ℕ} {c_v γ sMin : ℝ} {U : MhdState d}
    (hcv : 0 < c_v) (hγ : 1 < γ) (hρ : 0 < mhdDensity U)
    (he : 0 < mhdSpecificInternalEnergy U)
    (hs : sMin ≤ physicalIdealGasEntropy c_v γ (mhdDensity U) (mhdSpecificInternalEnergy U)) :
    mhdDensity U ^ γ * Real.exp (sMin / c_v) ≤ mhdIdealGasPressure γ U ∧
      0 < mhdIdealGasPressure γ U := by
  obtain ⟨he_ge, _, _⟩ := idealGas_specificInternalEnergy_pos_of_entropy_ge hcv hγ hρ he hs
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hmul := mul_le_mul_of_nonneg_left he_ge (mul_pos hγ1 hρ).le
  have hrpow : mhdDensity U * mhdDensity U ^ (γ - 1) = mhdDensity U ^ γ := by
    calc mhdDensity U * mhdDensity U ^ (γ - 1)
        = mhdDensity U ^ (1 : ℝ) * mhdDensity U ^ (γ - 1) := by rw [Real.rpow_one]
      _ = mhdDensity U ^ ((1 : ℝ) + (γ - 1)) := (Real.rpow_add hρ _ _).symm
      _ = mhdDensity U ^ γ := by ring_nf
  have hleft : (γ - 1) * mhdDensity U *
        ((γ - 1)⁻¹ * mhdDensity U ^ (γ - 1) * Real.exp (sMin / c_v)) =
      mhdDensity U ^ γ * Real.exp (sMin / c_v) := by
    calc (γ - 1) * mhdDensity U *
          ((γ - 1)⁻¹ * mhdDensity U ^ (γ - 1) * Real.exp (sMin / c_v))
        = ((γ - 1) * (γ - 1)⁻¹) * (mhdDensity U * mhdDensity U ^ (γ - 1)) *
            Real.exp (sMin / c_v) := by ring
      _ = 1 * mhdDensity U ^ γ * Real.exp (sMin / c_v) := by
          rw [mul_inv_cancel₀ hγ1.ne', hrpow]
      _ = mhdDensity U ^ γ * Real.exp (sMin / c_v) := by ring
  have hright : (γ - 1) * mhdDensity U * mhdSpecificInternalEnergy U =
      mhdIdealGasPressure γ U := by
    rw [mhdIdealGasPressure_def]
    ring
  rw [hleft, hright] at hmul
  have hpos_lb : 0 < mhdDensity U ^ γ * Real.exp (sMin / c_v) :=
    mul_pos (Real.rpow_pos_of_pos hρ γ) (Real.exp_pos _)
  exact ⟨hmul, lt_of_lt_of_le hpos_lb hmul⟩

/-- **PDE-level positivity of specific internal energy from the minimum entropy principle
(Remark 3.3)**: under the hypotheses of `minimum_entropy_principle_of_uniform_tendsto`, if
`0 < s_e(ρ(t, x), u)` for `u > 0` and `eMin0 > 0` realizes the initial spatial entropy infimum
`s(ρ(t, x), eMin0) = sInf (range (s 0))`, then `eMin0 ≤ e(t, x)`, `0 < e(t, x)`, and
`0 < ρ(t, x) * e(t, x)`. -/
theorem specificInternalEnergy_pos_of_minimum_entropy {d : ℕ} (hd : 1 ≤ d)
    {p : MhdState d → ℝ} {ε T sStar eMin0 : ℝ} {s : ℝ → ℝ → ℝ}
    {U : ℝ → Vec d → MhdState d}
    (hε : 0 < ε) (hT : 0 < T)
    (hMHD : IsMonolithicMhdOn p ε U (Set.Icc 0 T ×ˢ Set.univ))
    (hcont : ContinuousOn
      (Function.uncurry fun t x ↦
        s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))
      (Set.Icc 0 T ×ˢ Set.univ))
    (hs : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      IsConvexThermoState s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))
    (hp_eos : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      p (U t x) * sE s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) +
        mhdDensity (U t x) ^ 2 *
          sRho s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) = 0)
    (hρt : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      DifferentiableAt ℝ (fun τ ↦ mhdDensity (U τ x)) t)
    (hmt : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      DifferentiableAt ℝ (fun τ ↦ mhdMomentum (U τ x)) t)
    (hEt : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      DifferentiableAt ℝ (fun τ ↦ mhdTotalEnergy (U τ x)) t)
    (hBt : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      DifferentiableAt ℝ (fun τ ↦ mhdMagnetic (U τ x)) t)
    (hρx : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      ContDiffAt ℝ 2 (fun y ↦ mhdDensity (U t y)) x)
    (hmx : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      ContDiffAt ℝ 2 (fun y ↦ mhdMomentum (U t y)) x)
    (hEx : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      ContDiffAt ℝ 2 (fun y ↦ mhdTotalEnergy (U t y)) x)
    (hBx : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      ContDiffAt ℝ 2 (fun y ↦ mhdMagnetic (U t y)) x)
    (hpx : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      DifferentiableAt ℝ (fun y ↦ p (U t y)) x)
    (htend : TendstoUniformlyOn
      (fun x t ↦ s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))
      (fun _ ↦ sStar) (Filter.comap norm Filter.atTop) (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : Vec d)
    (hρ : 0 < mhdDensity (U t x))
    (he : 0 < mhdSpecificInternalEnergy (U t x))
    (hs_cont_e : ContinuousOn (fun u ↦ s (mhdDensity (U t x)) u) (Set.Ioi 0))
    (hsE_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < sE s (mhdDensity (U t x)) u)
    (heMin0_pos : 0 < eMin0)
    (heMin0_eq : s (mhdDensity (U t x)) eMin0 =
      sInf (Set.range (fun y ↦
        s (mhdDensity (U 0 y)) (mhdSpecificInternalEnergy (U 0 y))))) :
    eMin0 ≤ mhdSpecificInternalEnergy (U t x) ∧
      0 < mhdSpecificInternalEnergy (U t x) ∧
      0 < mhdDensity (U t x) * mhdSpecificInternalEnergy (U t x) := by
  obtain ⟨hbdd, hmin⟩ := minimum_entropy_principle_of_uniform_tendsto hd hε hT hMHD hcont hs
    hp_eos hρt hmt hEt hBt hρx hmx hEx hBx hpx htend t ht
  have hs_ge : s (mhdDensity (U t x)) eMin0 ≤
      s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) :=
    heMin0_eq ▸ hmin.trans (csInf_le hbdd ⟨x, rfl⟩)
  have hmono : StrictMonoOn (fun u ↦ s (mhdDensity (U t x)) u) (Set.Ioi 0) :=
    entropy_strictMonoOn_of_sE_pos (convex_Ioi 0) hs_cont_e
      (by simpa [interior_Ioi] using hsE_pos)
  have he_ge : eMin0 ≤ mhdSpecificInternalEnergy (U t x) := by
    by_contra hlt
    rw [not_le] at hlt
    exact (hmono he heMin0_pos hlt).not_ge hs_ge
  exact ⟨he_ge, he, mul_pos hρ he⟩

/-- **PDE-level positivity of ideal-gas specific internal energy and pressure from the minimum
entropy principle (Remark 3.3)**: for `s = physicalIdealGasEntropy c_v γ` (`0 < c_v`, `1 < γ`),
the initial spatial entropy infimum `s₀ := sInf (range (s 0))` yields explicit positive lower
bounds on `e(t, x)` and `mhdIdealGasPressure γ (U t x)` throughout `[0, T] × ℝ^d`. -/
theorem idealGas_specificInternalEnergy_and_pressure_pos_of_minimum_entropy {d : ℕ} (hd : 1 ≤ d)
    {p : MhdState d → ℝ} {c_v γ ε T sStar : ℝ} {U : ℝ → Vec d → MhdState d}
    (hcv : 0 < c_v) (hγ : 1 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hMHD : IsMonolithicMhdOn p ε U (Set.Icc 0 T ×ˢ Set.univ))
    (hcont : ContinuousOn
      (Function.uncurry fun t x ↦
        physicalIdealGasEntropy c_v γ (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))
      (Set.Icc 0 T ×ˢ Set.univ))
    (hs : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      IsConvexThermoState (physicalIdealGasEntropy c_v γ)
        (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))
    (hp_eos : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      p (U t x) * sE (physicalIdealGasEntropy c_v γ)
          (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) +
        mhdDensity (U t x) ^ 2 *
          sRho (physicalIdealGasEntropy c_v γ)
            (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)) = 0)
    (hρt : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      DifferentiableAt ℝ (fun τ ↦ mhdDensity (U τ x)) t)
    (hmt : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      DifferentiableAt ℝ (fun τ ↦ mhdMomentum (U τ x)) t)
    (hEt : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      DifferentiableAt ℝ (fun τ ↦ mhdTotalEnergy (U τ x)) t)
    (hBt : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      DifferentiableAt ℝ (fun τ ↦ mhdMagnetic (U τ x)) t)
    (hρx : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      ContDiffAt ℝ 2 (fun y ↦ mhdDensity (U t y)) x)
    (hmx : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      ContDiffAt ℝ 2 (fun y ↦ mhdMomentum (U t y)) x)
    (hEx : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      ContDiffAt ℝ 2 (fun y ↦ mhdTotalEnergy (U t y)) x)
    (hBx : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      ContDiffAt ℝ 2 (fun y ↦ mhdMagnetic (U t y)) x)
    (hpx : ∀ t ∈ Set.Ioo 0 T, ∀ x : Vec d,
      DifferentiableAt ℝ (fun y ↦ p (U t y)) x)
    (htend : TendstoUniformlyOn
      (fun x t ↦
        physicalIdealGasEntropy c_v γ (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))
      (fun _ ↦ sStar) (Filter.comap norm Filter.atTop) (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : Vec d)
    (hρ : 0 < mhdDensity (U t x))
    (he : 0 < mhdSpecificInternalEnergy (U t x)) :
    let s0 := sInf (Set.range (fun y ↦
      physicalIdealGasEntropy c_v γ (mhdDensity (U 0 y)) (mhdSpecificInternalEnergy (U 0 y))))
    (γ - 1)⁻¹ * mhdDensity (U t x) ^ (γ - 1) * Real.exp (s0 / c_v) ≤
        mhdSpecificInternalEnergy (U t x) ∧
      0 < mhdSpecificInternalEnergy (U t x) ∧
      0 < mhdDensity (U t x) * mhdSpecificInternalEnergy (U t x) ∧
      mhdDensity (U t x) ^ γ * Real.exp (s0 / c_v) ≤ mhdIdealGasPressure γ (U t x) ∧
      0 < mhdIdealGasPressure γ (U t x) := by
  intro s0
  obtain ⟨hbdd, hmin⟩ := minimum_entropy_principle_of_uniform_tendsto hd hε hT hMHD hcont hs
    hp_eos hρt hmt hEt hBt hρx hmx hEx hBx hpx htend t ht
  have hs_ge : s0 ≤ physicalIdealGasEntropy c_v γ (mhdDensity (U t x))
      (mhdSpecificInternalEnergy (U t x)) :=
    hmin.trans (csInf_le hbdd ⟨x, rfl⟩)
  obtain ⟨he_lb, _, hρe_pos⟩ :=
    idealGas_specificInternalEnergy_pos_of_entropy_ge hcv hγ hρ he hs_ge
  obtain ⟨hp_lb, hp_pos⟩ := idealGas_pressure_pos_of_entropy_ge hcv hγ hρ he hs_ge
  exact ⟨he_lb, he, hρe_pos, hp_lb, hp_pos⟩

/-- Non-vacuity witness instantiating `minimum_entropy_principle_compact_const` on the uniform
3D rest ideal-gas state `(1, 0, 2, 0)` with `γ = 2` and `c_v = 1`. -/
theorem constIdealGasMhd_minimum_entropy_witness :
    let U : ℝ → Vec 3 → MhdState 3 := fun _ _ ↦ ((1 : ℝ), (0 : Vec 3), (2 : ℝ), (0 : Vec 3))
    let s : ℝ → ℝ → ℝ := physicalIdealGasEntropy 1 2
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      BddBelow (Set.range (fun x ↦
        s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))) ∧
      sInf (Set.range (fun x ↦
        s (mhdDensity (U 0 x)) (mhdSpecificInternalEnergy (U 0 x)))) ≤
        sInf (Set.range (fun x ↦
          s (mhdDensity (U t x)) (mhdSpecificInternalEnergy (U t x)))) ∧
      sInf (Set.range (fun x ↦
        s (mhdDensity (U 0 x)) (mhdSpecificInternalEnergy (U 0 x)))) ≤ s 1 2 := by
  let U₀ : MhdState 3 := ((1 : ℝ), (0 : Vec 3), (2 : ℝ), (0 : Vec 3))
  let U : ℝ → Vec 3 → MhdState 3 := fun _ _ ↦ U₀
  let s : ℝ → ℝ → ℝ := physicalIdealGasEntropy 1 2
  have he_val : mhdSpecificInternalEnergy U₀ = 2 := by
    rw [mhdSpecificInternalEnergy_def, mhdSpecificTotalEnergy_def, mhdSpecificKineticEnergy_def,
      mhdSpecificMagneticEnergy_def, mhdVelocity_def]
    simp [U₀]
  have hp_val : mhdIdealGasPressure 2 U₀ = 2 := by
    rw [mhdIdealGasPressure_def, he_val]
    simp only [U₀, mhdDensity_mk]
    norm_num
  have hs_cvx : IsConvexThermoState s (mhdDensity U₀) (mhdSpecificInternalEnergy U₀) := by
    rw [show mhdDensity U₀ = 1 from rfl, he_val]
    exact isConvexThermoState_physicalIdealGasEntropy one_pos (by norm_num) one_pos two_pos
  have hp_eos : mhdIdealGasPressure 2 U₀ * sE s (mhdDensity U₀) (mhdSpecificInternalEnergy U₀) +
      mhdDensity U₀ ^ 2 * sRho s (mhdDensity U₀) (mhdSpecificInternalEnergy U₀) = 0 := by
    have hp_eq : mhdIdealGasPressure 2 U₀ =
        pressureOfEntropy s (mhdDensity U₀) (mhdSpecificInternalEnergy U₀) := by
      rw [hp_val, show mhdDensity U₀ = 1 from rfl, he_val,
        idealGas_pressureOfEntropy one_ne_zero (by norm_num) one_pos two_pos]
      norm_num
    rw [hp_eq]
    exact pressure_mul_sE_add_sq_mul_sRho hs_cvx.2.2.1.ne'
  exact minimum_entropy_principle_compact_const (d := 3) (by omega)
    (p := mhdIdealGasPressure 2) (ε := 1) (T := 1) (R₀ := 1) (ρStar := 1) (eStar := 2)
    (s := s) (U := U) one_pos one_pos
    (constMhdState_isMonolithicMhdOn (mhdIdealGasPressure 2) 1 U₀ _)
    (continuousOn_const (c := s (mhdDensity U₀) (mhdSpecificInternalEnergy U₀)))
    (fun _ _ _ ↦ hs_cvx) (fun _ _ _ ↦ hp_eos)
    (fun _ _ _ ↦ differentiableAt_const _) (fun _ _ _ ↦ differentiableAt_const _)
    (fun _ _ _ ↦ differentiableAt_const _) (fun _ _ _ ↦ differentiableAt_const _)
    (fun _ _ _ ↦ contDiffAt_const) (fun _ _ _ ↦ contDiffAt_const)
    (fun _ _ _ ↦ contDiffAt_const) (fun _ _ _ ↦ contDiffAt_const)
    (fun _ _ _ ↦ differentiableAt_const (mhdIdealGasPressure 2 U₀))
    (fun _ _ _ _ ↦ ⟨rfl, he_val⟩)

end Papers.arxiv_2206_09568

end
