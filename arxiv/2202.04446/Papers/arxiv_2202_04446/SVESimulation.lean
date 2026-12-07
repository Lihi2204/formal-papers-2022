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

public import Papers.arxiv_2202_04446.SVETpv

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Numerical Initial Conditions, Phase–Buoyancy Alignment, and SVE Non-Vacuity

Formalizes Section 3 (`Numerical implementation`, , lines 972–1016) of
Holm–Hu–Street (`arXiv:2202.04446v2`): Stage-1 spin-up and Stage-2 wave initial data on
$[0, 1]^2$, periodicity and smoothness, unique weak Dirichlet solvability of $\nabla \cdot (\rho_0
\nabla \psi) = -f$, Remark 3.1 on phase–buoyancy level-set coincidence, and
a non-degenerate analytical witness of `SatisfiesSveVariations` and `SatisfiesSveTpvSystem`.

## Main declarations

* `Papers.arxiv_2202_04446.stageOneInitialQF`,
  `Papers.arxiv_2202_04446.stageOneInitialRho`,
  `Papers.arxiv_2202_04446.stageTwoInitialZeta`,
  `Papers.arxiv_2202_04446.stageTwoInitialASq`,
  `Papers.arxiv_2202_04446.simStageTwoParams`: Section 3 Stage-1/Stage-2 initial fields and
  dimensionless parameters (`\rho_{\mathrm{ref}} = 1`, $\sigma^2 Fr^2 = 10^{-2}$).
* `Papers.arxiv_2202_04446.existsUnique_dirichletWeak_divRhoGrad_stageOneInitial`: well-posed
  weak Dirichlet inversion (`\eqref{psi-def}`) at `stageOneInitialRho`.
* `Papers.arxiv_2202_04446.svePhase_flowLine_eq`,
  `svePhase_levelSets_iff_buoyancy_levelSets`: Remark 3.1, proving $\theta(t, \phi_t(r_1)) =
  \theta(t, \phi_t(r_2)) \iff
  \rho(t, \phi_t(r_1)) = \rho(t, \phi_t(r_2))$ for $t > 0$.
* `Papers.arxiv_2202_04446.nonVacuity_sveVariations_and_tpv`: non-vacuity witness of
  `SatisfiesSveVariations`, `SatisfiesSveTpvSystem`, and `IsLagrangianFlow` with $Q_F \ne 0$ and
  $Q_W \ne 0$.
* `Papers.arxiv_2202_04446.sveLeadingWaveLagrangian_vel_variation`: exact
  $\delta \hat{\mathbf{v}}$ variation of `\eqref{HP-WCI-SVE}` compared with
  `\eqref{var-derivs-SVE}` (line 742).

## Source correspondence

* Section 3 (, , lines 972–1016) and `\eqref{HP-WCI-SVE}` /
  `\eqref{var-derivs-SVE}` (lines 714, 742) of `main.tex`
  (`arXiv:2202.04446v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04446

open ContinuousAlternatingMap MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Gradient InnerProductSpace

/-! ### Section 1: Stage-1 and Stage-2 Simulation Initial Data and Elliptic Inversion -/

/-- Stage-1 initial fluid potential vorticity $Q_F(x, y, 0)$ from Section 3. -/
def stageOneInitialQF (r : PlanarVec) : ℝ :=
  Real.sin (8 * Real.pi * r 0) * Real.sin (8 * Real.pi * r 1) +
    0.4 * Real.cos (6 * Real.pi * r 0) * Real.cos (6 * Real.pi * r 1) +
    0.3 * Real.cos (10 * Real.pi * r 0) * Real.cos (4 * Real.pi * r 1) +
    0.02 * Real.sin (2 * Real.pi * r 1) +
    0.02 * Real.sin (2 * Real.pi * r 0)

lemma stageOneInitialQF_def : stageOneInitialQF = fun r : PlanarVec ↦
    Real.sin (8 * Real.pi * r 0) * Real.sin (8 * Real.pi * r 1) +
      0.4 * Real.cos (6 * Real.pi * r 0) * Real.cos (6 * Real.pi * r 1) +
      0.3 * Real.cos (10 * Real.pi * r 0) * Real.cos (4 * Real.pi * r 1) +
      0.02 * Real.sin (2 * Real.pi * r 1) + 0.02 * Real.sin (2 * Real.pi * r 0) := (rfl)

@[simp, grind =] lemma stageOneInitialQF_apply (r : PlanarVec) : stageOneInitialQF r =
    Real.sin (8 * Real.pi * r 0) * Real.sin (8 * Real.pi * r 1) +
      0.4 * Real.cos (6 * Real.pi * r 0) * Real.cos (6 * Real.pi * r 1) +
      0.3 * Real.cos (10 * Real.pi * r 0) * Real.cos (4 * Real.pi * r 1) +
      0.02 * Real.sin (2 * Real.pi * r 1) + 0.02 * Real.sin (2 * Real.pi * r 0) := (rfl)

/-- Stage-1 initial buoyancy $\rho(x, y, 0) = 1 + 0.2 \sin(2\pi x) \sin(2\pi y)$
from Section 3. -/
def stageOneInitialRho (r : PlanarVec) : ℝ :=
  1 + 0.2 * Real.sin (2 * Real.pi * r 0) * Real.sin (2 * Real.pi * r 1)

lemma stageOneInitialRho_def : stageOneInitialRho = fun r : PlanarVec ↦
    1 + 0.2 * Real.sin (2 * Real.pi * r 0) * Real.sin (2 * Real.pi * r 1) := (rfl)

@[simp, grind =] lemma stageOneInitialRho_apply (r : PlanarVec) : stageOneInitialRho r =
    1 + 0.2 * Real.sin (2 * Real.pi * r 0) * Real.sin (2 * Real.pi * r 1) := (rfl)

/-- Stage-2 initial wave elevation $\zeta(x, y, 0)$ for the full C$\circ$M simulation. -/
def stageTwoInitialZeta (r : PlanarVec) : ℝ := stageOneInitialQF r

lemma stageTwoInitialZeta_def : stageTwoInitialZeta = stageOneInitialQF := (rfl)

@[simp, grind =] lemma stageTwoInitialZeta_apply (r : PlanarVec) :
    stageTwoInitialZeta r = stageOneInitialQF r := (rfl)

/-- Stage-2 initial squared wave amplitude $|a|^2(x, y, 0) = \zeta(x, y, 0)^2$. -/
def stageTwoInitialASq (r : PlanarVec) : ℝ := (stageTwoInitialZeta r) ^ 2

lemma stageTwoInitialASq_def : stageTwoInitialASq = fun r ↦ (stageTwoInitialZeta r) ^ 2 := (rfl)

@[simp, grind =] lemma stageTwoInitialASq_apply (r : PlanarVec) :
    stageTwoInitialASq r = (stageTwoInitialZeta r) ^ 2 := (rfl)

/-- Stage-2 dimensionless simulation parameters ($\rho_{\mathrm{ref}} = 1$,
$\sigma^2 Fr^2 = 10^{-2}$ from Section 3). -/
def simStageTwoParams : ComParams :=
  ⟨1 / 10, 1, 1, by norm_num, one_ne_zero, zero_lt_one⟩

lemma simStageTwoParams_rhoRef : simStageTwoParams.rhoRef = 1 := by simp [simStageTwoParams]

theorem simStageTwoParams_sigma_sq_froude_sq :
    simStageTwoParams.sigma ^ 2 * simStageTwoParams.froude ^ 2 = (10 : ℝ) ^ (-2 : ℤ) := by
  simp [simStageTwoParams]

/-- Uniform pointwise bounds $0.8 \le \rho(x, y, 0) \le 1.2$ on `stageOneInitialRho`. -/
theorem stageOneInitialRho_bounds (r : PlanarVec) :
    (0.8 : ℝ) ≤ stageOneInitialRho r ∧ stageOneInitialRho r ≤ 1.2 := by
  have hprod : |Real.sin (2 * Real.pi * r 0) * Real.sin (2 * Real.pi * r 1)| ≤ 1 := by
    rw [abs_mul]
    nlinarith [Real.abs_sin_le_one (2 * Real.pi * r 0), Real.abs_sin_le_one (2 * Real.pi * r 1),
      abs_nonneg (Real.sin (2 * Real.pi * r 0)), abs_nonneg (Real.sin (2 * Real.pi * r 1))]
  rw [abs_le] at hprod
  rw [stageOneInitialRho_apply]
  constructor <;> linarith

/-- Strict positivity $0 < \rho(x, y, 0)$ of `stageOneInitialRho`. -/
theorem stageOneInitialRho_pos (r : PlanarVec) : 0 < stageOneInitialRho r := by
  linarith [(stageOneInitialRho_bounds r).1]

/-- Constant boundary values $\rho(x, 0, 0) = \rho(x, 1, 0) = 1$ on the channel walls
$y = 0, 1$. -/
theorem stageOneInitialRho_boundary_y (x : ℝ) :
    stageOneInitialRho (WithLp.toLp 2 ![x, 0]) = 1 ∧
      stageOneInitialRho (WithLp.toLp 2 ![x, 1]) = 1 := by
  simp [stageOneInitialRho_apply, Real.sin_two_pi]

/-- Nonnegativity $0 \le |a|^2(x, y, 0)$ of `stageTwoInitialASq`. -/
theorem stageTwoInitialASq_nonneg (r : PlanarVec) : 0 ≤ stageTwoInitialASq r := by
  rw [stageTwoInitialASq_apply]; exact sq_nonneg _

/-- $1$-periodicity in the zonal coordinate $x$ of `stageOneInitialQF`. -/
theorem stageOneInitialQF_periodic_x (r : PlanarVec) :
    stageOneInitialQF (r + planarBasis 0) = stageOneInitialQF r := by
  have h0 : (r + planarBasis 0) 0 = r 0 + 1 := by simp [planarBasis_def]
  have h1 : (r + planarBasis 0) 1 = r 1 := by simp [planarBasis_def]
  simp only [stageOneInitialQF_apply, h0, h1]
  have hs8 : Real.sin (8 * Real.pi * (r 0 + 1)) = Real.sin (8 * Real.pi * r 0) := by
    rw [show 8 * Real.pi * (r 0 + 1) = 8 * Real.pi * r 0 + (4 : ℕ) * (2 * Real.pi) by
        push_cast; ring, Real.sin_periodic.nat_mul 4]
  have hc6 : Real.cos (6 * Real.pi * (r 0 + 1)) = Real.cos (6 * Real.pi * r 0) := by
    rw [show 6 * Real.pi * (r 0 + 1) = 6 * Real.pi * r 0 + (3 : ℕ) * (2 * Real.pi) by
        push_cast; ring, Real.cos_periodic.nat_mul 3]
  have hc10 : Real.cos (10 * Real.pi * (r 0 + 1)) = Real.cos (10 * Real.pi * r 0) := by
    rw [show 10 * Real.pi * (r 0 + 1) = 10 * Real.pi * r 0 + (5 : ℕ) * (2 * Real.pi) by
        push_cast; ring, Real.cos_periodic.nat_mul 5]
  have hs2 : Real.sin (2 * Real.pi * (r 0 + 1)) = Real.sin (2 * Real.pi * r 0) := by
    rw [show 2 * Real.pi * (r 0 + 1) = 2 * Real.pi * r 0 + 2 * Real.pi by ring, Real.sin_periodic]
  rw [hs8, hc6, hc10, hs2]

/-- $1$-periodicity in the zonal coordinate $x$ of `stageOneInitialRho`. -/
theorem stageOneInitialRho_periodic_x (r : PlanarVec) :
    stageOneInitialRho (r + planarBasis 0) = stageOneInitialRho r := by
  have h0 : (r + planarBasis 0) 0 = r 0 + 1 := by simp [planarBasis_def]
  have h1 : (r + planarBasis 0) 1 = r 1 := by simp [planarBasis_def]
  simp only [stageOneInitialRho_apply, h0, h1]
  rw [show 2 * Real.pi * (r 0 + 1) = 2 * Real.pi * r 0 + 2 * Real.pi by ring, Real.sin_periodic]

/-- $1$-periodicity in the zonal coordinate $x$ of `stageTwoInitialZeta`. -/
theorem stageTwoInitialZeta_periodic_x (r : PlanarVec) :
    stageTwoInitialZeta (r + planarBasis 0) = stageTwoInitialZeta r :=
  stageOneInitialQF_periodic_x r

/-- $1$-periodicity in the zonal coordinate $x$ of `stageTwoInitialASq`. -/
theorem stageTwoInitialASq_periodic_x (r : PlanarVec) :
    stageTwoInitialASq (r + planarBasis 0) = stageTwoInitialASq r := by
  simp only [stageTwoInitialASq_apply, stageTwoInitialZeta_apply, stageOneInitialQF_periodic_x]

/-- Smoothness (`ContDiff ℝ ⊤`) of `stageOneInitialQF`. -/
theorem contDiff_stageOneInitialQF : ContDiff ℝ ⊤ stageOneInitialQF := by
  have hx := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (𝕜 := ℝ) (n := ⊤)
  have hy := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (𝕜 := ℝ) (n := ⊤)
  rw [stageOneInitialQF_def]
  exact (((((Real.contDiff_sin.comp (contDiff_const.mul hx)).mul
      (Real.contDiff_sin.comp (contDiff_const.mul hy))).add
    ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul hx))).mul
      (Real.contDiff_cos.comp (contDiff_const.mul hy)))).add
    ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul hx))).mul
      (Real.contDiff_cos.comp (contDiff_const.mul hy)))).add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hy)))).add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hx)))

/-- Smoothness (`ContDiff ℝ ⊤`) of `stageOneInitialRho`. -/
theorem contDiff_stageOneInitialRho : ContDiff ℝ ⊤ stageOneInitialRho := by
  have hx := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (𝕜 := ℝ) (n := ⊤)
  have hy := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (𝕜 := ℝ) (n := ⊤)
  rw [stageOneInitialRho_def]
  exact contDiff_const.add
    ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hx))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul hy)))

/-- Smoothness (`ContDiff ℝ ⊤`) of `stageTwoInitialZeta`. -/
theorem contDiff_stageTwoInitialZeta : ContDiff ℝ ⊤ stageTwoInitialZeta :=
  contDiff_stageOneInitialQF

/-- Smoothness (`ContDiff ℝ ⊤`) of `stageTwoInitialASq`. -/
theorem contDiff_stageTwoInitialASq : ContDiff ℝ ⊤ stageTwoInitialASq := by
  rw [stageTwoInitialASq_def]; exact contDiff_stageTwoInitialZeta.pow 2

/-- Unique solvability of $-\nabla \cdot (\rho_0 \nabla \psi) = f$ (`\eqref{psi-def}`) for
`stageOneInitialRho` on any bounded open domain $\Omega \subseteq B(z, R)$. -/
theorem existsUnique_dirichletWeak_divRhoGrad_stageOneInitial
    {Ω : Opens PlanarVec} {z : PlanarVec} {R : ℝ} (hball : (Ω : Set PlanarVec) ⊆ Metric.ball z R)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set PlanarVec))) :
    ∃! ψ : W1p0 volume Ω 2,
      IsWeakSolutionDirichlet (fun r ↦ stageOneInitialRho r • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        0 0 f ψ :=
  existsUnique_dirichletWeak_divRhoGrad (lam := 0.8) (Lam := 1.2) (by norm_num) (by norm_num)
    contDiff_stageOneInitialRho.continuous.aestronglyMeasurable
    (fun r _ ↦ stageOneInitialRho_bounds r) hball f

/-! ### Section 2: Remark 3.1 Phase–Buoyancy Level-Set Alignment -/

/-- Remark 3.1: along any flow line $\phi_s(r_0)$ starting from
$\theta(0, \phi_0(r_0)) = 0$, buoyancy stays constant and phase grows linearly in time at rate
$\sqrt{\rho_{\mathrm{ref}} / \rho(0, \phi_0(r_0))}$. -/
theorem svePhase_flowLine_eq {P : ComParams} {v φ : ℝ → PlanarVec → PlanarVec}
    {ρ θ : ℝ → PlanarVec → ℝ} {t : ℝ} {r₀ : PlanarVec} (ht : 0 ≤ t)
    (hφ : ∀ s ∈ Icc 0 t, HasDerivAt (fun u ↦ φ u r₀) (v s (φ s r₀)) s)
    (hρ_diff : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (fun p : ℝ × PlanarVec ↦ ρ p.1 p.2) (s, φ s r₀))
    (hθ_diff : ∀ s ∈ Icc 0 t, DifferentiableAt ℝ (fun p : ℝ × PlanarVec ↦ θ p.1 p.2) (s, φ s r₀))
    (hρ_adv : ∀ s ∈ Icc 0 t, materialDeriv v ρ s (φ s r₀) = 0)
    (hθ_eq : ∀ s ∈ Icc 0 t, materialDeriv v θ s (φ s r₀) = Real.sqrt (P.rhoRef / ρ s (φ s r₀)))
    (hθ0 : θ 0 (φ 0 r₀) = 0) :
    ρ t (φ t r₀) = ρ 0 (φ 0 r₀) ∧
      θ t (φ t r₀) = t * Real.sqrt (P.rhoRef / ρ 0 (φ 0 r₀)) := by
  have hm_eq : ∀ (f : ℝ → PlanarVec → ℝ) (s : ℝ),
      DifferentiableAt ℝ (fun p : ℝ × PlanarVec ↦ f p.1 p.2) (s, φ s r₀) →
      fderiv ℝ (fun p : ℝ × PlanarVec ↦ f p.1 p.2) (s, φ s r₀) ((1 : ℝ), v s (φ s r₀)) =
        materialDeriv v f s (φ s r₀) := fun f s hf ↦ by
    have hsd := spatialDiff_of_diffAt hf (v s (φ s r₀))
    change spatialDiff (f s) (φ s r₀) (fun _ ↦ v s (φ s r₀)) = _ at hsd
    rw [materialDeriv_apply, partialTime_of_diffAt hf, real_inner_comm, inner_gradient_left,
      ← spatialDiff_apply_const, hsd]
    have hsum : ((1 : ℝ), v s (φ s r₀)) =
        ((1 : ℝ), (0 : PlanarVec)) + ((0 : ℝ), v s (φ s r₀)) := by
      ext <;> simp
    rw [hsum, map_add]
  have hρ_deriv : ∀ s ∈ Icc 0 t, HasDerivAt (fun u ↦ ρ u (φ u r₀)) 0 s := fun s hs ↦ by
    have hcomp := (hρ_diff s hs).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hφ s hs))
    rwa [hm_eq ρ s (hρ_diff s hs), hρ_adv s hs] at hcomp
  have hρ_const : ∀ s ∈ Icc 0 t, ρ s (φ s r₀) = ρ 0 (φ 0 r₀) :=
    constant_of_has_deriv_right_zero
      (fun s hs ↦ (hρ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hρ_deriv s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
  have hθ_deriv : ∀ s ∈ Icc 0 t,
      HasDerivAt (fun u ↦ θ u (φ u r₀) - u * Real.sqrt (P.rhoRef / ρ 0 (φ 0 r₀))) 0 s :=
    fun s hs ↦ by
      have hcomp :=
        (hθ_diff s hs).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hφ s hs))
      rw [hm_eq θ s (hθ_diff s hs), hθ_eq s hs, hρ_const s hs] at hcomp
      have hsub := hcomp.sub ((hasDerivAt_id s).mul_const (Real.sqrt (P.rhoRef / ρ 0 (φ 0 r₀))))
      exact (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by simp)
  have hθ_const := constant_of_has_deriv_right_zero
    (fun s hs ↦ (hθ_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hθ_deriv s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  have hθ_fin : θ t (φ t r₀) - t * Real.sqrt (P.rhoRef / ρ 0 (φ 0 r₀)) = 0 := by
    rw [hθ_const, hθ0]; ring
  exact ⟨hρ_const t ⟨ht, le_rfl⟩, sub_eq_zero.mp hθ_fin⟩

/-- Remark 3.1: at any positive time $t > 0$, level sets of wave phase
$\theta$ and buoyancy $\rho$ coincide along flow lines starting from $\theta(0, \cdot) = 0$. -/
theorem svePhase_levelSets_iff_buoyancy_levelSets {P : ComParams}
    {φ : ℝ → PlanarVec → PlanarVec} {ρ θ : ℝ → PlanarVec → ℝ} {t : ℝ} {r₁ r₂ : PlanarVec}
    (ht : 0 < t)
    (h1 : ρ t (φ t r₁) = ρ 0 (φ 0 r₁) ∧ θ t (φ t r₁) = t * Real.sqrt (P.rhoRef / ρ 0 (φ 0 r₁)))
    (h2 : ρ t (φ t r₂) = ρ 0 (φ 0 r₂) ∧ θ t (φ t r₂) = t * Real.sqrt (P.rhoRef / ρ 0 (φ 0 r₂)))
    (hρ1 : 0 < ρ 0 (φ 0 r₁)) (hρ2 : 0 < ρ 0 (φ 0 r₂)) :
    θ t (φ t r₁) = θ t (φ t r₂) ↔ ρ t (φ t r₁) = ρ t (φ t r₂) := by
  rw [h1.2, h2.2, h1.1, h2.1, mul_right_inj' (ne_of_gt ht),
    Real.sqrt_inj (div_nonneg (le_of_lt P.hrhoRef) (le_of_lt hρ1))
      (div_nonneg (le_of_lt P.hrhoRef) (le_of_lt hρ2))]
  exact ⟨fun hd ↦ inv_inj.mp (mul_left_cancel₀ (ne_of_gt P.hrhoRef) (by
    simpa [div_eq_mul_inv] using hd)), fun h ↦ by rw [h]⟩

/-! ### Section 3: Non-Vacuity Witness for SVE Variational and TPV Systems -/

/-- Non-vacuity witness for both `SatisfiesSveVariations` and `SatisfiesSveTpvSystem` together
with `IsLagrangianFlow`: an explicit non-degenerate moving stratified shear / traveling-wave
solution with non-constant $\rho$, non-constant $|a|^2$, nonzero velocity
$\hat{\mathbf{v}} = e_0$, and nonzero wave and fluid TPVs ($Q_W \ne 0$, $Q_F \ne 0$). -/
theorem nonVacuity_sveVariations_and_tpv (P : ComParams) :
    ∃ (ψ ρ aSq θ D p qF qW : ℝ → PlanarVec → ℝ) (v φ : ℝ → PlanarVec → PlanarVec),
      SatisfiesSveVariations P v aSq θ D ρ p 1 univ ∧
      SatisfiesSveTpvSystem P ψ ρ aSq θ qF qW univ ∧
      IsLagrangianFlow φ v univ ∧
      (∀ t : ℝ, ∀ r : PlanarVec, v t r = perpGrad2D (ψ t) r) ∧
      (∃ r₀ : PlanarVec, qF 0 r₀ ≠ 0 ∧ qW 0 r₀ ≠ 0) := by
  let ψ : ℝ → PlanarVec → ℝ := fun _ r ↦ -(r 1)
  let ρ : ℝ → PlanarVec → ℝ := fun _ r ↦ 1 + 0.2 * Real.sin (2 * Real.pi * r 1)
  let aSq : ℝ → PlanarVec → ℝ := fun t r ↦ (Real.sin (2 * Real.pi * (r 0 - t))) ^ 2
  let θ : ℝ → PlanarVec → ℝ := fun t r ↦ t * Real.sqrt (P.rhoRef / ρ t r)
  let D : ℝ → PlanarVec → ℝ := fun _ _ ↦ 1
  let p : ℝ → PlanarVec → ℝ := fun _ _ ↦ 0
  let v : ℝ → PlanarVec → PlanarVec := fun _ _ ↦ planarBasis 0
  let φ : ℝ → PlanarVec → PlanarVec := fun t r ↦ r + t • planarBasis 0
  let qF : ℝ → PlanarVec → ℝ := fun t r ↦ fluidTpv (ρ t) (ψ t) r
  let qW : ℝ → PlanarVec → ℝ := fun t r ↦ sveWaveTpv P (ρ t) (aSq t) r
  have hρ_bounds : ∀ r : PlanarVec, (0.8 : ℝ) ≤ ρ 0 r ∧ ρ 0 r ≤ 1.2 := fun r ↦ by
    have hs := Real.abs_sin_le_one (2 * Real.pi * r 1)
    rw [abs_le] at hs; simp only [ρ]; constructor <;> linarith
  have hρ_pos : ∀ t r, 0 < ρ t r := fun _ r ↦ by linarith [(hρ_bounds r).1]
  have hρ_cd : ContDiff ℝ ⊤ (Function.uncurry ρ) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd))))
  have hψ_cd : ContDiff ℝ ⊤ (Function.uncurry ψ) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd).neg
  have haSq_cd : ContDiff ℝ ⊤ (Function.uncurry aSq) :=
    (Real.contDiff_sin.comp (contDiff_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd).sub
        contDiff_fst))).pow 2
  have hθ_cd : ContDiff ℝ ⊤ (Function.uncurry θ) :=
    contDiff_fst.mul ((contDiff_const.div hρ_cd (fun q ↦ ne_of_gt (hρ_pos q.1 q.2))).sqrt
      (fun q ↦ div_ne_zero (ne_of_gt P.hrhoRef) (ne_of_gt (hρ_pos q.1 q.2))))
  have hψ_partial : ∀ t r, partialSpace 0 (ψ t) r = 0 ∧ partialSpace 1 (ψ t) r = -1 :=
    fun t r ↦ by
    have hfd : fderiv ℝ (ψ t) r = -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.neg).fderiv
    simp [hfd]
  have hv_eq_perp : ∀ t r, v t r = perpGrad2D (ψ t) r := fun t r ↦ by
    apply planarVec_ext
    · rw [perpGrad2D_apply_zero, gradient_coord, (hψ_partial t r).2]; simp [v]
    · rw [perpGrad2D_apply_one, gradient_coord, (hψ_partial t r).1]; simp [v, planarBasis_def]
  have hρ_p0 : ∀ t r, partialSpace 0 (ρ t) r = 0 := fun t r ↦ by
    let f1 : ℝ → ℝ := fun z ↦ 1 + 0.2 * Real.sin (2 * Real.pi * z)
    have hf1 : DifferentiableAt ℝ f1 (r 1) :=
      ((Real.differentiableAt_sin.comp _
        ((differentiableAt_const _).mul differentiableAt_id)).const_mul _).const_add _
    have hcomp := hf1.hasDerivAt.comp_hasFDerivAt r
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have hρeq : ρ t = f1 ∘ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := rfl
    rw [partialSpace_def, hρeq, hcomp.fderiv, _root_.smul_apply, PiLp.proj_apply]
    simp [planarBasis_def]
  have hθ_p0 : ∀ t r, partialSpace 0 (θ t) r = 0 := fun t r ↦ by
    let f2 : ℝ → ℝ := fun z ↦ t * Real.sqrt (P.rhoRef / (1 + 0.2 * Real.sin (2 * Real.pi * z)))
    have hf2 : DifferentiableAt ℝ f2 (r 1) := by
      have hs : 0 < 1 + 0.2 * Real.sin (2 * Real.pi * r 1) := hρ_pos t r
      have hd : DifferentiableAt ℝ (fun z ↦ 1 + 0.2 * Real.sin (2 * Real.pi * z)) (r 1) :=
        ((Real.differentiableAt_sin.comp _
          ((differentiableAt_const _).mul differentiableAt_id)).const_mul _).const_add _
      exact (((Real.hasDerivAt_sqrt (ne_of_gt (div_pos P.hrhoRef hs))).comp (r 1)
        ((differentiableAt_const _).div hd (ne_of_gt hs)).hasDerivAt).differentiableAt).const_mul
          t
    have hcomp := hf2.hasDerivAt.comp_hasFDerivAt r
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have hθeq : θ t = f2 ∘ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := rfl
    rw [partialSpace_def, hθeq, hcomp.fderiv, _root_.smul_apply, PiLp.proj_apply]
    simp [planarBasis_def]
  have ha_adv : ∀ t r, materialDeriv v aSq t r = 0 := fun t r ↦ by
    let fa : ℝ → ℝ := fun u ↦ (Real.sin (2 * Real.pi * u)) ^ 2
    have hfa : HasDerivAt fa (deriv fa (r 0 - t)) (r 0 - t) :=
      ((Real.differentiableAt_sin.comp _ ((differentiableAt_const _).mul differentiableAt_id)).pow
        2).hasDerivAt
    have hdt : partialTime aSq t r = -deriv fa (r 0 - t) := by
      rw [partialTime_apply]
      have hsub : HasDerivAt (fun s ↦ r 0 - s) (-1) t := (hasDerivAt_id t).const_sub (r 0)
      have hc := hfa.comp t hsub
      have haeq : (fun s ↦ aSq s r) = fa ∘ fun s ↦ r 0 - s := rfl
      rw [haeq, hc.deriv]; ring
    have hd0 : partialSpace 0 (aSq t) r = deriv fa (r 0 - t) := by
      have hsub : HasFDerivAt (fun y : PlanarVec ↦ y 0 - t)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) r := by
        simpa using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.sub_const t
      have hc := hfa.comp_hasFDerivAt r hsub
      have haeq : aSq t = fa ∘ fun y : PlanarVec ↦ y 0 - t := rfl
      rw [partialSpace_def, haeq, hc.fderiv, _root_.smul_apply, PiLp.proj_apply]
      simp [planarBasis_def]
    rw [materialDeriv_apply, inner_planarVec_eq, gradient_coord, gradient_coord]
    simp only [v, planarBasis_apply_same, planarBasis_apply_ne Fin.zero_ne_one]
    rw [hdt, hd0]; ring
  have hρ_adv : ∀ t r, materialDeriv v ρ t r = 0 := fun t r ↦ by
    rw [materialDeriv_apply, partialTime_apply, deriv_const, inner_planarVec_eq, gradient_coord,
      gradient_coord]
    simp only [v, planarBasis_apply_same, planarBasis_apply_ne Fin.zero_ne_one, hρ_p0 t r]
    ring
  have hθ_md : ∀ t r, materialDeriv v θ t r = Real.sqrt (P.rhoRef / ρ t r) := fun t r ↦ by
    have hdt : partialTime θ t r = Real.sqrt (P.rhoRef / ρ t r) := by
      rw [partialTime_apply]
      simp [θ, ρ]
    rw [materialDeriv_apply, inner_planarVec_eq, gradient_coord, gradient_coord]
    simp only [v, planarBasis_apply_same, planarBasis_apply_ne Fin.zero_ne_one, hθ_p0 t r, hdt]
    ring
  have hadv_laws : SatisfiesAdvectionLaws v D ρ univ :=
    satisfiesAdvectionLaws_iff.mpr fun t _ r ↦ by
      have hρ_d : DifferentiableAt ℝ (ρ t) r :=
        (contDiffAt_slice (t := t) (r := r) hρ_cd.contDiffAt).differentiableAt (by simp)
      refine ⟨differentiableAt_const _, differentiableAt_const _, hρ_d,
        differentiableAt_const _, differentiableAt_const _, rfl, pointwiseDiv_const _ _, ?_,
        hρ_adv t r⟩
      simp [D, v]
  have hsve : SatisfiesSveVariations P v aSq θ D ρ p 1 univ :=
    satisfiesSveVariations_iff.mpr ⟨one_ne_zero, hadv_laws, fun t _ r ↦ by
      have hρ_slice := (contDiffAt_slice (t := t) (r := r) hρ_cd.contDiffAt).of_le (m := 2) le_top
      have haSq_slice :=
        (contDiffAt_slice (t := t) (r := r) haSq_cd.contDiffAt).of_le (m := 2) le_top
      have hθ_slice := (contDiffAt_slice (t := t) (r := r) hθ_cd.contDiffAt).of_le (m := 2) le_top
      have hρ_t : DifferentiableAt ℝ (fun s ↦ ρ s r) t := differentiableAt_const _
      have haSq_t : DifferentiableAt ℝ (fun s ↦ aSq s r) t := by
        have heq : (fun s ↦ aSq s r) = Function.uncurry aSq ∘ fun s ↦ (s, r) := rfl
        rw [heq]
        exact (haSq_cd.differentiable (by simp) (t, r)).comp t
          (differentiableAt_id.prodMk (differentiableAt_const _))
      have hθ_t : DifferentiableAt ℝ (fun s ↦ θ s r) t := by
        have heq : (fun s ↦ θ s r) = Function.uncurry θ ∘ fun s ↦ (s, r) := rfl
        rw [heq]
        exact (hθ_cd.differentiable (by simp) (t, r)).comp t
          (differentiableAt_id.prodMk (differentiableAt_const _))
      have hdisp_sq : (materialDeriv v θ t r) ^ 2 = P.rhoRef / ρ t r := by
        rw [hθ_md t r, Real.sq_sqrt (div_nonneg (le_of_lt P.hrhoRef) (le_of_lt (hρ_pos t r)))]
      have hwave_cons : partialTime (waveActionDensity P v aSq θ D ρ 1) t r +
          pointwiseDiv (fun y ↦ waveActionDensity P v aSq θ D ρ 1 t y • v t y) r = 0 := by
        let c : ℝ := P.sigma ^ 2 / (4 * (1 : ℝ) ^ 2)
        let g : ℝ → PlanarVec → ℝ := fun s y ↦ c * Real.sqrt (ρ s y * P.rhoRef) * aSq s y
        have hweq : waveActionDensity P v aSq θ D ρ 1 = g := by
          ext s y
          rw [waveActionDensity_apply, sveN_apply, hθ_md s y,
            sqrt_div_eq_sqrt_mul_div (hρ_pos s y) P.hrhoRef]
          simp only [D, g, c]; field_simp [ne_of_gt (hρ_pos s y)]
        have hsq_t : DifferentiableAt ℝ (fun s ↦ Real.sqrt (ρ s r * P.rhoRef)) t := by
          have heq : (fun s ↦ Real.sqrt (ρ s r * P.rhoRef)) =
              fun _ ↦ Real.sqrt ((1 + 0.2 * Real.sin (2 * Real.pi * r 1)) * P.rhoRef) := rfl
          rw [heq]; exact differentiableAt_const _
        have hsq_r : DifferentiableAt ℝ (fun y ↦ Real.sqrt (ρ t y * P.rhoRef)) r :=
          ((Real.hasDerivAt_sqrt (ne_of_gt (mul_pos (hρ_pos t r) P.hrhoRef))).comp_hasFDerivAt r
            ((hρ_slice.differentiableAt (by norm_num)).hasFDerivAt.mul_const _)).differentiableAt
        have hg_r : DifferentiableAt ℝ (g t) r :=
          (hsq_r.const_mul c).mul (haSq_slice.differentiableAt (by norm_num))
        rw [hweq, pointwiseDiv_smul hg_r (differentiableAt_const _), pointwiseDiv_const, mul_zero,
          zero_add, show partialTime g t r + ⟪planarBasis 0, gradient (g t) r⟫_ℝ =
            materialDeriv v g t r from (materialDeriv_apply v g t r).symm]
        have hge : g = fun s y ↦ c * (Real.sqrt (ρ s y * P.rhoRef) * aSq s y) := by
          ext s y; simp [g, mul_assoc]
        rw [hge, materialDeriv_const_mul c (hsq_t.mul haSq_t)
            (hsq_r.mul (haSq_slice.differentiableAt (by norm_num))),
          materialDeriv_mul hsq_t hsq_r haSq_t (haSq_slice.differentiableAt (by norm_num)),
          materialDeriv_sqrt_mul_const_eq_zero (hρ_pos t r) P.hrhoRef hρ_t
            (hρ_slice.differentiableAt (by norm_num)) (hρ_adv t r),
          ha_adv t r]
        ring
      have hep : eulerianFormDeriv v (fun s y ↦
            sharpOneForm (v s) y + sveN P aSq 1 s y • spatialDiff (materialDeriv v θ s) y) t r =
          (1 / ρ t r) • spatialDiff (fun y ↦ (ρ t y / 2) * ‖v t y‖ ^ 2 - p t y) r -
          (((1 / 2 : ℝ) * ‖v t r‖ ^ 2) / ρ t r) • spatialDiff (ρ t) r := by
        let g : ℝ → PlanarVec → ℝ := fun s y ↦ Real.sqrt (P.rhoRef / ρ s y)
        have hg_cd : ContDiffAt ℝ 2 (Function.uncurry g) (t, r) :=
          ((contDiffAt_const.div (hρ_cd.contDiffAt : ContDiffAt ℝ ⊤ _ (t, r))
              (ne_of_gt (hρ_pos t r))).sqrt
            (div_ne_zero (ne_of_gt P.hrhoRef) (ne_of_gt (hρ_pos t r)))).of_le (by norm_num)
        have hNeq : sveN P aSq 1 = fun s y ↦ (P.sigma ^ 2 / (4 * (1 : ℝ) ^ 2)) * aSq s y := by
          ext s y; rw [sveN_apply]
        have hmd_eq : (fun s y ↦ sharpOneForm (v s) y +
              sveN P aSq 1 s y • spatialDiff (materialDeriv v θ s) y) =
            fun s y ↦ sharpOneForm (v s) y +
              ((P.sigma ^ 2 / (4 * (1 : ℝ) ^ 2)) * aSq s y) • spatialDiff (g s) y := by
          ext s y ξ; rw [hNeq, funext fun z ↦ hθ_md s z]
        rw [hmd_eq]
        obtain ⟨hgt, hgr, _, _⟩ := deriv_fderiv_comm_of_contDiffAt hg_cd
        have hsh_t_const : (fun s ↦ sharpOneForm (v s) r) = fun _ ↦ sharpOneForm (v t) r := rfl
        have hsh_x_const : sharpOneForm (v t) = fun _ ↦ sharpOneForm (v t) 0 := by
          funext y; ext ξ; simp [v, sharpOneForm_apply]
        have hsh_diff_t : DifferentiableAt ℝ (fun s ↦ sharpOneForm (v s) r) t := by
          rw [hsh_t_const]; exact differentiableAt_const _
        have hsh_diff_x : DifferentiableAt ℝ (sharpOneForm (v t)) r := by
          rw [hsh_x_const]; exact differentiableAt_const _
        have hsh_euler : eulerianFormDeriv v (fun s y ↦ sharpOneForm (v s) y) t r = 0 := by
          rw [eulerianFormDeriv_def, partialTimeForm_def, lieDerivForm_def]
          have h1 : deriv (fun s ↦ sharpOneForm (v s) r) t = 0 := by
            rw [hsh_t_const]; exact deriv_const t _
          have h2 : fderiv ℝ (sharpOneForm (v t)) r = 0 := by
            rw [hsh_x_const]; exact fderiv_const_apply _
          have h3 : fderiv ℝ (v t) r = 0 := fderiv_const_apply _
          simp [h1, h2, h3]
        have hwave_euler : eulerianFormDeriv v
            (fun s y ↦ ((P.sigma ^ 2 / (4 * (1 : ℝ) ^ 2)) * aSq s y) •
              spatialDiff (g s) y) t r = 0 := by
          rw [eulerianFormDeriv_smul_spatialDiff (haSq_t.const_mul _)
            ((haSq_slice.differentiableAt (by norm_num)).const_mul _)
            hg_cd (differentiableAt_const _)]
          have hmN : materialDeriv v (fun s y ↦ (P.sigma ^ 2 / (4 * (1 : ℝ) ^ 2)) * aSq s y)
              t r = 0 := by
            rw [materialDeriv_const_mul _ haSq_t
                (haSq_slice.differentiableAt (by norm_num)),
              ha_adv t r, mul_zero]
          have hmg : materialDeriv v g t = 0 := funext fun y ↦
            materialDeriv_sqrt_const_div_eq_zero (hρ_pos t y) P.hrhoRef (differentiableAt_const _)
              ((contDiffAt_slice (t := t) (r := y) hρ_cd.contDiffAt).differentiableAt
                (by simp))
              (hρ_adv t y)
          rw [hmN, zero_smul, zero_add, hmg]; ext ξ; simp [spatialDiff_apply]
        rw [eulerianFormDeriv_add hsh_diff_t ((haSq_t.const_mul _).fun_smul hgt)
            hsh_diff_x (((haSq_slice.differentiableAt (by norm_num)).const_mul _).fun_smul hgr),
          hsh_euler, hwave_euler, zero_add]
        ext ξ
        have hnorm : ‖planarBasis 0‖ ^ 2 = 1 := by simp [planarBasis_def]
        have hfun :
            (fun y ↦ (ρ t y / 2) * ‖v t y‖ ^ 2 - p t y) = fun y ↦ (1 / 2 : ℝ) * ρ t y := by
          ext y; simp [v, p, hnorm]; ring
        rw [hfun]
        simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
          smul_eq_mul, spatialDiff_apply,
          fderiv_const_mul (hρ_slice.differentiableAt (by norm_num)), _root_.smul_apply, v, hnorm]
        change (0 : ℝ) = _
        field_simp [ne_of_gt (hρ_pos t r)]; ring
      exact ⟨hρ_pos t r, contDiffAt_const, haSq_slice, hρ_slice, hθ_slice,
        differentiableAt_const _, differentiableAt_const _, haSq_t,
        hθ_t, hdisp_sq, hθ_md t r, hwave_cons, hep⟩⟩
  have hsve_perp : SatisfiesSveVariations P (fun s ↦ perpGrad2D (ψ s)) aSq θ D ρ p 1 univ := by
    have hv_eq : v = fun s ↦ perpGrad2D (ψ s) := by ext s r i; rw [hv_eq_perp s r]
    rwa [← hv_eq]
  have htpv : SatisfiesSveTpvSystem P ψ ρ aSq θ qF qW univ :=
    satisfiesSveTpvSystem_of_sveVariations isOpen_univ hsve_perp
      (hψ_cd.of_le (m := 3) le_top).contDiffOn (hρ_cd.of_le (m := 2) le_top).contDiffOn
      (haSq_cd.of_le (m := 2) le_top).contDiffOn (fun _ _ ↦ contDiff_const)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hflow : IsLagrangianFlow φ v univ := isLagrangianFlow_iff.mpr fun t _ r₀ ↦ by
    refine ⟨?_, ?_⟩
    · simpa [φ, v] using ((hasDerivAt_id t).smul_const (planarBasis 0)).const_add r₀
    · have hfd : ∀ s : ℝ, fderiv ℝ (φ s) r₀ = ContinuousLinearMap.id ℝ PlanarVec := fun s ↦ by
        exact ((hasFDerivAt_id r₀).add_const (s • planarBasis 0)).fderiv
      have hdv : fderiv ℝ (v t) (φ t r₀) = 0 := fderiv_const_apply _
      simp only [hfd, hdv, ContinuousLinearMap.zero_comp]
      exact hasDerivAt_const t (ContinuousLinearMap.id ℝ PlanarVec)
  refine ⟨ψ, ρ, aSq, θ, D, p, qF, qW, v, φ, hsve, htpv, hflow, hv_eq_perp, ?_⟩
  let r₀ : PlanarVec := WithLp.toLp 2 ![1 / 8, 0]
  have hr0_0 : r₀ 0 = 1 / 8 := by simp [r₀]
  have hr0_1 : r₀ 1 = 0 := by simp [r₀]
  have hρ0_diff := (contDiffAt_slice (t := 0) (r := r₀) hρ_cd.contDiffAt).differentiableAt
    (by simp)
  have hρ0_val : ρ 0 r₀ = 1 := by simp [ρ, hr0_1]
  have hρ0_p1 : partialSpace 1 (ρ 0) r₀ = 0.4 * Real.pi := by
    let f1 : ℝ → ℝ := fun z ↦ 1 + 0.2 * Real.sin (2 * Real.pi * z)
    have hf1 : HasDerivAt f1 (0.2 * (Real.cos (2 * Real.pi * r₀ 1) * (2 * Real.pi))) (r₀ 1) := by
      have hs := (Real.hasDerivAt_sin (2 * Real.pi * r₀ 1)).comp (r₀ 1)
        (by simpa using (hasDerivAt_id (r₀ 1)).const_mul (2 * Real.pi))
      exact (((hs.const_mul 0.2).const_add 1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hcomp := hf1.comp_hasFDerivAt r₀
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have hρ0_eq : ρ 0 = f1 ∘ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := rfl
    rw [partialSpace_def, hρ0_eq, hcomp.fderiv, _root_.smul_apply, PiLp.proj_apply]
    simp [planarBasis_def, hr0_1]
    ring
  refine ⟨r₀, ?_, ?_⟩
  · have hgrad_ψ : gradient (ψ 0) = fun _ ↦ -planarBasis 1 := by
      ext y i
      have hfd : fderiv ℝ (ψ 0) y = -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.neg).fderiv
      rw [gradient_coord, partialSpace_def, hfd]
      fin_cases i <;> simp [planarBasis_def]
    rw [show qF 0 r₀ = fluidTpv (ρ 0) (ψ 0) r₀ from rfl, fluidTpv_apply, divRhoGrad_apply,
      hgrad_ψ, pointwiseDiv_smul hρ0_diff (differentiableAt_const _), pointwiseDiv_const,
      mul_zero, zero_add, inner_neg_left, inner_planarVec_eq, gradient_coord, gradient_coord]
    simp only [planarBasis_apply_same, planarBasis_apply_ne (by decide : (1 : Fin 2) ≠ 0), hρ0_p1]
    norm_num
  · have hg_p0 : partialSpace 0 (fun y ↦ Real.sqrt (ρ 0 y * P.rhoRef)) r₀ = 0 := by
      have h :=
        ((Real.hasDerivAt_sqrt (ne_of_gt (mul_pos (hρ_pos 0 r₀) P.hrhoRef))).comp_hasFDerivAt
          r₀ (hρ0_diff.hasFDerivAt.mul_const P.rhoRef)).fderiv
      have heq : (fun y ↦ Real.sqrt (ρ 0 y * P.rhoRef)) =
          Real.sqrt ∘ (fun y ↦ ρ 0 y * P.rhoRef) := rfl
      rw [partialSpace_def, heq, h]
      simp only [_root_.smul_apply, smul_eq_mul, ← partialSpace_def, hρ_p0 0 r₀, mul_zero]
    have hg_p1 : partialSpace 1 (fun y ↦ Real.sqrt (ρ 0 y * P.rhoRef)) r₀ =
        (1 / (2 * Real.sqrt P.rhoRef)) * (0.4 * Real.pi * P.rhoRef) := by
      have h :=
        ((Real.hasDerivAt_sqrt (ne_of_gt (mul_pos (hρ_pos 0 r₀) P.hrhoRef))).comp_hasFDerivAt
          r₀ (hρ0_diff.hasFDerivAt.mul_const P.rhoRef)).fderiv
      have heq : (fun y ↦ Real.sqrt (ρ 0 y * P.rhoRef)) =
          Real.sqrt ∘ (fun y ↦ ρ 0 y * P.rhoRef) := rfl
      rw [partialSpace_def, heq, h]
      simp only [_root_.smul_apply, smul_eq_mul, ← partialSpace_def, hρ0_val, one_mul, hρ0_p1]
      ring
    have ha_p0 : partialSpace 0 (aSq 0) r₀ = 2 * Real.pi := by
      let fa : ℝ → ℝ := fun u ↦ (Real.sin (2 * Real.pi * u)) ^ 2
      have hfa : HasDerivAt fa
          (2 * Real.sin (2 * Real.pi * r₀ 0) *
            (Real.cos (2 * Real.pi * r₀ 0) * (2 * Real.pi))) (r₀ 0) := by
        have hs := (Real.hasDerivAt_sin (2 * Real.pi * r₀ 0)).comp (r₀ 0)
          (by simpa using (hasDerivAt_id (r₀ 0)).const_mul (2 * Real.pi))
        exact ((hs.pow 2).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by simp only [Function.comp_apply]; ring)
      have hcomp := hfa.comp_hasFDerivAt r₀
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      have hfun : aSq 0 = fa ∘ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) := by
        ext y; simp [aSq, fa]
      rw [partialSpace_def, hfun, hcomp.fderiv, _root_.smul_apply, PiLp.proj_apply]
      simp only [planarBasis_apply_same, smul_eq_mul, mul_one, hr0_0]
      have hsin : Real.sin (2 * Real.pi * (1 / 8)) = Real.sqrt 2 / 2 := by
        rw [show 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four]
      have hcos : Real.cos (2 * Real.pi * (1 / 8)) = Real.sqrt 2 / 2 := by
        rw [show 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four]
      rw [hsin, hcos]
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
    rw [show qW 0 r₀ = sveWaveTpv P (ρ 0) (aSq 0) r₀ from rfl, sveWaveTpv_apply,
      jacobian2D_eq_partials, hg_p0, hg_p1, ha_p0, zero_mul, zero_sub]
    have hgam : sveGamma P ≠ 0 := by
      rw [sveGamma_def]
      exact div_ne_zero (pow_ne_zero 2 P.hsigma)
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 P.hfroude))
    have hsqrt_pos : 0 < Real.sqrt P.rhoRef := Real.sqrt_pos.mpr P.hrhoRef
    have hfactor :
        (1 / (2 * Real.sqrt P.rhoRef)) * (0.4 * Real.pi * P.rhoRef) * (2 * Real.pi) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · positivity
      · refine mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (ne_of_gt P.hrhoRef)
      · exact mul_ne_zero (by norm_num) Real.pi_ne_zero
    exact mul_ne_zero hgam (neg_ne_zero.mpr hfactor)

/-- Exact $\delta \hat{\mathbf{v}}$ first variation of the leading-order SVE Lagrangian at fixed
$(D, \rho, a, \theta)$. For the phase-averaged $\sigma^2 / 4$ prefactor
(`sveLeadingWaveLagrangianDensity`), the wave momentum coefficient is
$2 D \rho \mathcal{N} \frac{d\theta}{dt}\,d\theta$; for the $\sigma^2 / 8$ prefactor
(`1 / 2 * sveLeadingWaveLagrangianDensity`), it is
$D \rho \mathcal{N} \frac{d\theta}{dt}\,d\theta$ (contrasting with the printed
$\mathcal{N}\,d(\frac{d\theta}{dt})$ form in `SatisfiesSveVariations`). -/
theorem sveLeadingWaveLagrangian_vel_variation (P : ComParams)
    {v η : ℝ → PlanarVec → PlanarVec} {a : ℝ → PlanarVec → ℂ} {θ D ρ p : ℝ → PlanarVec → ℝ}
    {ε t : ℝ} {r : PlanarVec} :
    HasDerivAt (fun δ : ℝ ↦
        (1 / 2 : ℝ) * D t r * ρ t r * ‖v t r + δ • η t r‖ ^ 2 - p t r * (D t r - 1) +
          sveLeadingWaveLagrangianDensity P (D t r) (ρ t r) (a t r)
            (materialDeriv (fun s y ↦ v s y + δ • η s y) θ t r) ε)
      ((D t r * ρ t r) *
        (sharpOneForm (v t) r (fun _ ↦ η t r) +
          (2 * sveN P (fun s y ↦ ‖a s y‖ ^ 2) ε t r * materialDeriv v θ t r) *
            spatialDiff (θ t) r (fun _ ↦ η t r))) 0 ∧
    HasDerivAt (fun δ : ℝ ↦
        (1 / 2 : ℝ) * D t r * ρ t r * ‖v t r + δ • η t r‖ ^ 2 - p t r * (D t r - 1) +
          (1 / 2 : ℝ) * sveLeadingWaveLagrangianDensity P (D t r) (ρ t r) (a t r)
            (materialDeriv (fun s y ↦ v s y + δ • η s y) θ t r) ε)
      ((D t r * ρ t r) *
        (sharpOneForm (v t) r (fun _ ↦ η t r) +
          (sveN P (fun s y ↦ ‖a s y‖ ^ 2) ε t r * materialDeriv v θ t r) *
            spatialDiff (θ t) r (fun _ ↦ η t r))) 0 := by
  have hv_lin : HasDerivAt (fun δ : ℝ ↦ v t r + δ • η t r) (η t r) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (η t r)).const_add (v t r)
  have hnorm : HasDerivAt (fun δ : ℝ ↦ ‖v t r + δ • η t r‖ ^ 2) (2 * ⟪v t r, η t r⟫_ℝ) 0 :=
    ((hv_lin.inner ℝ hv_lin).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (real_inner_self_eq_norm_sq _).symm)).congr_deriv
      (by simp only [zero_smul, add_zero, real_inner_comm (η t r) (v t r)]; ring)
  have hmat_eq : ∀ δ : ℝ, materialDeriv (fun s y ↦ v s y + δ • η s y) θ t r =
      materialDeriv v θ t r + δ * ⟪gradient (θ t) r, η t r⟫_ℝ := fun δ ↦ by
    simp only [materialDeriv_apply, inner_add_left, real_inner_smul_left,
      real_inner_comm (η t r) (gradient (θ t) r)]
    ring
  have hmat_d : HasDerivAt (fun δ : ℝ ↦ materialDeriv v θ t r +
      δ * ⟪gradient (θ t) r, η t r⟫_ℝ) ⟪gradient (θ t) r, η t r⟫_ℝ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪gradient (θ t) r, η t r⟫_ℝ).const_add
      (materialDeriv v θ t r)
  set c : ℝ := (P.sigma ^ 2 * ‖a t r‖ ^ 2 / (4 * ε ^ 2)) * D t r * ρ t r
  have hwave : HasDerivAt (fun δ : ℝ ↦ sveLeadingWaveLagrangianDensity P (D t r) (ρ t r) (a t r)
      (materialDeriv (fun s y ↦ v s y + δ • η s y) θ t r) ε)
      (2 * c * materialDeriv v θ t r * ⟪gradient (θ t) r, η t r⟫_ℝ) 0 := by
    have hpot := (((hmat_d.fun_pow 2).sub_const
      ((P.rhoRef / ρ t r) * (ε ^ 2 / (P.sigma ^ 2 * P.froude ^ 2)))).const_mul c)
    refine (hpot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun δ ↦ ?_)).congr_deriv ?_
    · rw [sveLeadingWaveLagrangianDensity_apply, hmat_eq δ]
    · simp only [zero_mul, add_zero]; ring
  have hkin : HasDerivAt (fun δ : ℝ ↦
      (1 / 2 : ℝ) * D t r * ρ t r * ‖v t r + δ • η t r‖ ^ 2 - p t r * (D t r - 1))
      (D t r * ρ t r * ⟪v t r, η t r⟫_ℝ) 0 := by
    refine ((hnorm.const_mul ((1 / 2 : ℝ) * D t r * ρ t r)).sub_const
      (p t r * (D t r - 1))).congr_deriv ?_
    ring
  have hsh : sharpOneForm (v t) r (fun _ ↦ η t r) = ⟪v t r, η t r⟫_ℝ :=
    sharpOneForm_apply_const _ _ _
  have hsp : spatialDiff (θ t) r (fun _ ↦ η t r) = ⟪gradient (θ t) r, η t r⟫_ℝ := by
    rw [spatialDiff_eq_sharpOneForm_gradient, sharpOneForm_apply_const]
  refine ⟨(hkin.add hwave).congr_deriv ?_,
    (hkin.add (hwave.const_mul (1 / 2 : ℝ))).congr_deriv ?_⟩
  · simp only [hsh, hsp, sveN_apply, c]; ring
  · simp only [hsh, hsp, sveN_apply, c]; ring

end Papers.arxiv_2202_04446
