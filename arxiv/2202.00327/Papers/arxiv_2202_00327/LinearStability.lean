module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Chertock, P. Degond, G. Dimarco, M.
   Lukáčová-Medviďová, A. Ruhi, "On a hybrid continuum-kinetic model for complex fluids",
   arXiv:2202.00327v1, https://arxiv.org/abs/2202.00327v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ComplexRouthHurwitz
public import Papers.arxiv_2202_00327.ContinuumModels
public import Papers.arxiv_2202_00327.ContinuumLinearization

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Linear Stability Analysis and Bilharz–Routh–Hurwitz Criterion for `HM2` (`arXiv:2202.00327`)
Section 3 (`lines 657–829`) of `Hybrid_complex_fluids_submitted.tex`: complexified `Linearized_HM2`,
`\eqref{eq:Fourier}`, true vs. printed `\eqref{Perturbed_HM2}`, projection `\eqref{3.5}`,
transverse/longitudinal branches, Bilharz `(RHC)` stability (`25T` vs. `16T`), Section 3 errata,
and 3D non-vacuous witnesses.
## Main declarations
- **Complexified `Linearized_HM2` & plane waves**: `complexSpaceDiv`,
  `complexLinearizedHM2MassResidual`, `complexLinearizedHM2Stress`,
  `complexLinearizedHM2MomentumResidual`, `IsComplexLinearizedHM2Solution`, `reVelField`,
  `imVelField`, `fourierPhase`, `fourierModeScalar`, `fourierModeVel`, `cdotK`,
  `IsTrueFourierHM2System`, `IsComplexLinearizedHM2Solution.re_isLinearizedHM2Solution`,
  `IsComplexLinearizedHM2Solution.im_isLinearizedHM2Solution`,
  `isComplexLinearizedHM2Solution_iff_re_and_im`, `isComplexLinearizedHM2Solution_fourierMode_iff`.
- **True vs. printed `\eqref{Perturbed_HM2}` & vacuum check**:
  `IsTruePerturbedHM2System`, `isTrueFourierHM2System_iff_perturbed`,
  `isTruePerturbedHM2System_iff_omega_form`, `IsPaperPerturbedHM2System`,
  `erratum_paperPerturbed_ne_trueFourier`, `erratum_rho0_zero_unstable`.
- **`k = 0`, `projKPerp`, `(3.5)`/`(uperp)` notes & dispersion**:
  `k_eq_zero_omega_eq_zero`, `paperPerturbed_k_eq_zero_omega_eq_zero`, `projKPerp`,
  `cdotK_projKPerp`, `projKPerp_eq_zero_iff`, `trueFourier_projKPerp_eq_zero`,
  `paperPerturbed_projKPerp_eq_zero`, `erratum_line730_shear_mode`, `erratum_line735_real_scalar`,
  `hm2CharA`, `hm2CharB`, `hm2CharPoly`, `trueCharPoly`, `paperCharPoly`,
  `trueFourier_nontrivial_branches`, `trueFourier_nontrivial_iff`, `paperPerturbed_nontrivial_iff`,
  `trueFourier_nontrivial_iff_two_le`, `paperPerturbed_nontrivial_iff_two_le`.
- **Bilharz `(RHC)` stability, notes & 3D witnesses**:
  `hm2CharPoly_bilharzMinor_one`, `hm2CharPoly_bilharzMinor_two`,
  `hm2CharPoly_bilharzMinor_two_div`, `hm2CharPoly_strict_stable_iff`,
  `hm2CharPoly_directional_stable_iff`, `hm2CharPoly_hopf_boundary`, `hm2CharPoly_unstable_of_gt`,
  `trueFourier_global_stability_iff`, `trueFourier_directional_stability_iff`,
  `trueComplexHM2_global_stability_iff`, `trueFourier_hopf_boundary`, `trueFourier_unstable_of_gt`,
  `paperPerturbed_global_stability_iff`, `paperPerturbed_directional_stability_iff`,
  `paperPerturbed_angle_threshold_iff`, `erratum_line818_reversed_ineq`,
  `erratum_line825_sound_speed`, `witness_3d_subsonic_vs_paper_instability`,
  `witness_3d_hopf_boundary`, `witness_3d_hypersonic_directional`.
## Source correspondence

Corresponds to `Hybrid_complex_fluids_submitted.tex`, Section 3 (`lines 657–829`:
`\label{Linearized_HM2}`, `\label{eq:Fourier}`, `\label{Perturbed_HM2}`, `\label{3.5}`,
`\label{uperp}`, `\label{Characteristic_polynomial}`, `\label{RHC}`).

## Formalization notes

See `README.md#formalization-notes` (§§1–6):
(1) `lines 695 & 712` (`ρ₀ = 0`, `erratum_rho0_zero_unstable`); (2) `line 713` (`5 ↦ 4`,
`erratum_paperPerturbed_ne_trueFourier`); (3) `lines 729–731` (shear branch,
`erratum_line730_shear_mode`); (4) `line 735` (`v ∈ ℂ`, `erratum_line735_real_scalar`);
(5) `line 818` (`u₀^2 ≥ 16 T`, `erratum_line818_reversed_ineq`); (6) `line 825` (`c = √T`,
`erratum_line825_sound_speed`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2202_00327

open Set Filter Topology

/-! ### 1. Complexified Linearized `HM2` and Plane-Wave Bridge (`\eqref{eq:Fourier}`) -/

section ComplexLinearizedAndFourier
variable {d : ℕ}

section ComplexDivVel
variable (u₁ : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℂ)) (p : ℝ × EuclideanSpace ℝ (Fin d))
/-- Complexified spatial divergence $\nabla_{\mathbf{x}} \cdot \mathbf{u}_1(p) \in \mathbb{C}$. -/
def complexSpaceDiv : ℂ := ∑ i : Fin d, spacePartial i (fun q ↦ u₁ q i) p
theorem complexSpaceDiv_def :
    complexSpaceDiv u₁ p = ∑ i : Fin d, spacePartial i (fun q ↦ u₁ q i) p := rfl
/-- Real velocity projection of a complex-valued velocity perturbation onto `EuclideanSpace`. -/
def reVelField : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (u₁ p i).re)
theorem reVelField_def : reVelField u₁ p = WithLp.toLp 2 (fun i ↦ (u₁ p i).re) := rfl
@[simp, grind =] theorem reVelField_apply (i : Fin d) : reVelField u₁ p i = (u₁ p i).re := rfl
/-- Imaginary velocity projection of a complex-valued velocity perturbation. -/
def imVelField : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (u₁ p i).im)
theorem imVelField_def : imVelField u₁ p = WithLp.toLp 2 (fun i ↦ (u₁ p i).im) := rfl
@[simp, grind =] theorem imVelField_apply (i : Fin d) : imVelField u₁ p i = (u₁ p i).im := rfl
end ComplexDivVel

/-- Complexified linearized `HM2` continuity residual. -/
def complexLinearizedHM2MassResidual (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    (ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℂ) (u₁ : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℂ))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℂ :=
  timeDeriv ρ₁ p + (ρ₀ : ℂ) * complexSpaceDiv u₁ p + ∑ j : Fin d, (u₀ j : ℂ) * spacePartial j ρ₁ p
theorem complexLinearizedHM2MassResidual_def (ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    (ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℂ) (u₁ : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℂ))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : complexLinearizedHM2MassResidual ρ₀ u₀ ρ₁ u₁ p =
      timeDeriv ρ₁ p + (ρ₀ : ℂ) * complexSpaceDiv u₁ p +
        ∑ j : Fin d, (u₀ j : ℂ) * spacePartial j ρ₁ p := rfl

section StressMomDefs
variable (τ_hmm R T ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
  (ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℂ) (u₁ : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℂ))
  (p : ℝ × EuclideanSpace ℝ (Fin d))
/-- Complexified linearized `HM2` viscous stress tensor. -/
def complexLinearizedHM2Stress : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ ((τ_hmm * R * T : ℝ) : ℂ) *
    (2 * (ρ₀ : ℂ) * (spacePartial j (fun q ↦ u₁ q i) p + spacePartial i (fun q ↦ u₁ q j) p) +
      if i = j then (ρ₀ : ℂ) * complexSpaceDiv u₁ p +
        ∑ k : Fin d, (u₀ k : ℂ) * spacePartial k ρ₁ p else 0)
theorem complexLinearizedHM2Stress_def : complexLinearizedHM2Stress τ_hmm R T ρ₀ u₀ ρ₁ u₁ p =
    Matrix.of fun i j ↦ ((τ_hmm * R * T : ℝ) : ℂ) * (2 * (ρ₀ : ℂ) *
      (spacePartial j (fun q ↦ u₁ q i) p + spacePartial i (fun q ↦ u₁ q j) p) +
      if i = j then (ρ₀ : ℂ) * complexSpaceDiv u₁ p +
        ∑ k : Fin d, (u₀ k : ℂ) * spacePartial k ρ₁ p else 0) := rfl
@[simp, grind =] theorem complexLinearizedHM2Stress_apply (i j : Fin d) :
    complexLinearizedHM2Stress τ_hmm R T ρ₀ u₀ ρ₁ u₁ p i j = ((τ_hmm * R * T : ℝ) : ℂ) *
      (2 * (ρ₀ : ℂ) * (spacePartial j (fun q ↦ u₁ q i) p + spacePartial i (fun q ↦ u₁ q j) p) +
        if i = j then (ρ₀ : ℂ) * complexSpaceDiv u₁ p +
          ∑ k : Fin d, (u₀ k : ℂ) * spacePartial k ρ₁ p else 0) := rfl
/-- Complexified linearized `HM2` momentum residual. -/
def complexLinearizedHM2MomentumResidual : Fin d → ℂ := fun i ↦ (ρ₀ : ℂ) *
    (timeDeriv (fun q ↦ u₁ q i) p + ∑ j, (u₀ j : ℂ) * spacePartial j (fun q ↦ u₁ q i) p) +
  ((R * T : ℝ) : ℂ) * spacePartial i ρ₁ p -
  ∑ j : Fin d, spacePartial j (fun q ↦ complexLinearizedHM2Stress τ_hmm R T ρ₀ u₀ ρ₁ u₁ q i j) p
theorem complexLinearizedHM2MomentumResidual_def :
    complexLinearizedHM2MomentumResidual τ_hmm R T ρ₀ u₀ ρ₁ u₁ p = fun i ↦ (ρ₀ : ℂ) *
      (timeDeriv (fun q ↦ u₁ q i) p + ∑ j, (u₀ j : ℂ) * spacePartial j (fun q ↦ u₁ q i) p) +
      ((R * T : ℝ) : ℂ) * spacePartial i ρ₁ p - ∑ j : Fin d,
        spacePartial j (fun q ↦ complexLinearizedHM2Stress τ_hmm R T ρ₀ u₀ ρ₁ u₁ q i j) p := rfl
@[simp, grind =] theorem complexLinearizedHM2MomentumResidual_apply (i : Fin d) :
    complexLinearizedHM2MomentumResidual τ_hmm R T ρ₀ u₀ ρ₁ u₁ p i = (ρ₀ : ℂ) *
      (timeDeriv (fun q ↦ u₁ q i) p + ∑ j, (u₀ j : ℂ) * spacePartial j (fun q ↦ u₁ q i) p) +
      ((R * T : ℝ) : ℂ) * spacePartial i ρ₁ p - ∑ j : Fin d,
        spacePartial j (fun q ↦ complexLinearizedHM2Stress τ_hmm R T ρ₀ u₀ ρ₁ u₁ q i j) p := rfl
end StressMomDefs

/-- Classical $C^2$ complexified solution predicate on open $\Omega$ for `Linearized_HM2`. -/
def IsComplexLinearizedHM2Solution (α τ_hat R T ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) (ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℂ)
    (u₁ : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℂ)) : Prop :=
  0 ≤ α ∧ IsOpen Ω ∧ ContDiffOn ℝ 2 ρ₁ Ω ∧ ContDiffOn ℝ 2 u₁ Ω ∧
    (∀ p ∈ Ω, complexLinearizedHM2MassResidual ρ₀ u₀ ρ₁ u₁ p = 0) ∧
    (∀ p ∈ Ω, complexLinearizedHM2MomentumResidual (hmmTau α τ_hat) R T ρ₀ u₀ ρ₁ u₁ p = 0)
theorem isComplexLinearizedHM2Solution_def (α τ_hat R T ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) (ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℂ)
    (u₁ : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℂ)) :
    IsComplexLinearizedHM2Solution α τ_hat R T ρ₀ u₀ Ω ρ₁ u₁ ↔
      0 ≤ α ∧ IsOpen Ω ∧ ContDiffOn ℝ 2 ρ₁ Ω ∧ ContDiffOn ℝ 2 u₁ Ω ∧
        (∀ p ∈ Ω, complexLinearizedHM2MassResidual ρ₀ u₀ ρ₁ u₁ p = 0) ∧
        (∀ p ∈ Ω, complexLinearizedHM2MomentumResidual (hmmTau α τ_hat) R T ρ₀ u₀ ρ₁ u₁ p = 0) :=
  Iff.rfl
private lemma clm_timeDeriv (φ : ℂ →L[ℝ] ℝ) {f : ℝ × EuclideanSpace ℝ (Fin d) → ℂ}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f p) :
    φ (timeDeriv f p) = timeDeriv (fun q ↦ φ (f q)) p := by
  have hd := φ.hasFDerivAt.comp_hasDerivAt p.1 (diff_time hf).hasDerivAt
  rw [Function.comp_def] at hd; rw [timeDeriv_def, timeDeriv_def, hd.deriv]
private lemma clm_spacePartial (φ : ℂ →L[ℝ] ℝ) (j : Fin d)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℂ} {p : ℝ × EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f p) :
    φ (spacePartial j f p) = spacePartial j (fun q ↦ φ (f q)) p := by
  have hfd := φ.hasFDerivAt.comp p.2 (diff_space hf).hasFDerivAt
  rw [Function.comp_def] at hfd; rw [spacePartial_def, spacePartial_def, hfd.fderiv]; rfl
private lemma clm_mul_ofReal (φ : ℂ →L[ℝ] ℝ) (r : ℝ) (z : ℂ) : φ ((r : ℂ) * z) = r * φ z := by
  rw [← Complex.real_smul, map_smul, smul_eq_mul]
private lemma clm_mul_two_ofReal (φ : ℂ →L[ℝ] ℝ) (r : ℝ) (z : ℂ) :
    φ (2 * (r : ℂ) * z) = 2 * r * φ z := by
  rw [show (2 : ℂ) * (r : ℂ) = ((2 * r : ℝ) : ℂ) by push_cast; rfl, clm_mul_ofReal]
private lemma contDiffOn_complexLinearizedHM2Stress (τ_hmm R T ρ₀ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℂ} (hρ₁ : ContDiffOn ℝ 2 ρ₁ Ω)
    {u₁ : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℂ)} (hu₁ : ContDiffOn ℝ 2 u₁ Ω) (i j : Fin d) :
    ContDiffOn ℝ 1 (fun q ↦ complexLinearizedHM2Stress τ_hmm R T ρ₀ u₀ ρ₁ u₁ q i j) Ω := by
  have hu_c := contDiffOn_pi.mp hu₁
  have hdiv : ContDiffOn ℝ 1 (complexSpaceDiv u₁) Ω :=
    ContDiffOn.sum fun k _ ↦ contDiffOn_spacePartial hΩ k (hu_c k)
  have hadv : ContDiffOn ℝ 1 (fun q ↦ ∑ k : Fin d, (u₀ k : ℂ) * spacePartial k ρ₁ q) Ω :=
    ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul (contDiffOn_spacePartial hΩ k hρ₁)
  have hdiag : ContDiffOn ℝ 1 (fun q ↦ if i = j then
      (ρ₀ : ℂ) * complexSpaceDiv u₁ q + ∑ k : Fin d, (u₀ k : ℂ) * spacePartial k ρ₁ q else 0) Ω :=
    if hij : i = j then by simpa [hij] using (contDiffOn_const.mul hdiv).add hadv
    else by simpa [hij] using contDiffOn_const
  exact (contDiffOn_const.mul (((contDiffOn_const.mul ((contDiffOn_spacePartial hΩ j (hu_c i)).add
    (contDiffOn_spacePartial hΩ i (hu_c j))))).add hdiag)).congr fun q _ ↦
    (complexLinearizedHM2Stress_apply τ_hmm R T ρ₀ u₀ ρ₁ u₁ q i j).symm
private lemma clm_complexResiduals (φ : ℂ →L[ℝ] ℝ) (τ_hmm R T ρ₀ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℂ} (hρ₁ : ContDiffOn ℝ 2 ρ₁ Ω)
    {u₁ : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℂ)} (hu₁ : ContDiffOn ℝ 2 u₁ Ω)
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hp : p ∈ Ω) :
    let uφ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun q ↦ WithLp.toLp 2 (fun i ↦ φ (u₁ q i))
    φ (complexLinearizedHM2MassResidual ρ₀ u₀ ρ₁ u₁ p) =
        linearizedHM2MassResidual ρ₀ u₀ (fun q ↦ φ (ρ₁ q)) uφ p ∧
      ∀ i : Fin d, φ (complexLinearizedHM2MomentumResidual τ_hmm R T ρ₀ u₀ ρ₁ u₁ p i) =
        linearizedHM2MomentumResidual τ_hmm R T ρ₀ u₀ (fun q ↦ φ (ρ₁ q)) uφ p i := by
  intro uφ; have hρd := diff_of_c hΩ (by norm_num) hρ₁ hp
  have hu_d := differentiableAt_pi.mp (diff_of_c hΩ (by norm_num) hu₁ hp)
  have huφ_d : DifferentiableAt ℝ uφ p :=
    (differentiableAt_piLp 2).mpr fun i ↦ φ.differentiableAt.comp p (hu_d i)
  have hnhds : (fun y : EuclideanSpace ℝ (Fin d) ↦ (p.1, y)) ⁻¹' Ω ∈ 𝓝 p.2 :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  have hsp : ∀ i j,
      φ (spacePartial j (fun q ↦ complexLinearizedHM2Stress τ_hmm R T ρ₀ u₀ ρ₁ u₁ q i j) p) =
        spacePartial j (fun q ↦
          linearizedHM2Stress τ_hmm R T ρ₀ u₀ (fun r ↦ φ (ρ₁ r)) uφ q i j) p := fun i j ↦ by
    rw [clm_spacePartial φ j (diff_of_c hΩ le_rfl
      (contDiffOn_complexLinearizedHM2Stress τ_hmm R T ρ₀ u₀ hΩ hρ₁ hu₁ i j) hp),
      spacePartial_def, spacePartial_def]
    have hev : (fun y ↦ φ (complexLinearizedHM2Stress τ_hmm R T ρ₀ u₀ ρ₁ u₁ (p.1, y) i j)) =ᶠ[𝓝 p.2]
        fun y ↦ linearizedHM2Stress τ_hmm R T ρ₀ u₀ (fun r ↦ φ (ρ₁ r)) uφ (p.1, y) i j := by
      filter_upwards [hnhds] with y hy
      have hρdq := diff_of_c hΩ (by norm_num) hρ₁ hy
      have hudq := differentiableAt_pi.mp (diff_of_c hΩ (by norm_num) hu₁ hy)
      rw [complexLinearizedHM2Stress_apply, complexSpaceDiv_def, linearizedHM2Stress_apply,
        spaceDiv_def]
      simp only [PiLp.inner_apply, spaceGrad_apply, RCLike.inner_apply, conj_trivial,
        clm_mul_ofReal, clm_mul_two_ofReal, map_add, clm_spacePartial φ _ (hudq _), uφ]
      congr 1; congr 1; split_ifs
      · simp only [map_add, map_sum, clm_mul_ofReal, clm_spacePartial φ _ hρdq,
          clm_spacePartial φ _ (hudq _), mul_comm]
      · simp
    rw [hev.fderiv_eq]
  refine ⟨?_, fun i ↦ ?_⟩
  · simp only [complexLinearizedHM2MassResidual_def, complexSpaceDiv_def,
      linearizedHM2MassResidual_def, spaceDiv_def, PiLp.inner_apply, spaceGrad_apply,
      RCLike.inner_apply, conj_trivial, map_add, map_sum, clm_mul_ofReal, clm_timeDeriv φ hρd,
      clm_spacePartial φ _ hρd, clm_spacePartial φ _ (hu_d _), uφ]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
  · rw [complexLinearizedHM2MomentumResidual_apply, linearizedHM2MomentumResidual_def]
    simp only [map_sub, map_add, map_sum, clm_mul_ofReal, clm_timeDeriv φ (hu_d _),
      clm_spacePartial φ _ (hu_d _), clm_spacePartial φ _ hρd, hsp, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, directionalAdvection_apply, spaceGrad_apply, tensorDiv_apply,
      timeDeriv_coord huφ_d, uφ]
private lemma proj_isLinearizedHM2Solution (φ : ℂ →L[ℝ] ℝ) {α τ_hat R T ρ₀ : ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d)} {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℂ} {u₁ : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℂ)}
    (hsol : IsComplexLinearizedHM2Solution α τ_hat R T ρ₀ u₀ Ω ρ₁ u₁) :
    IsLinearizedHM2Solution α τ_hat R T ρ₀ u₀ Ω (fun q ↦ φ (ρ₁ q))
      (fun q ↦ WithLp.toLp 2 (fun i ↦ φ (u₁ q i))) := by
  rcases hsol with ⟨hα, hΩ, hρ₁, hu₁, hmass, hmom⟩
  exact ⟨hα, hΩ, φ.contDiff.comp_contDiffOn hρ₁,
    (contDiffOn_piLp 2).mpr fun i ↦ φ.contDiff.comp_contDiffOn (contDiffOn_pi.mp hu₁ i),
    fun p hp ↦ by rw [← (clm_complexResiduals φ (hmmTau α τ_hat) R T ρ₀ u₀ hΩ hρ₁ hu₁ hp).1,
      hmass p hp, map_zero],
    fun p hp ↦ by ext i; rw [← (clm_complexResiduals φ (hmmTau α τ_hat) R T ρ₀ u₀ hΩ hρ₁ hu₁
      hp).2 i, congrFun (hmom p hp) i, Pi.zero_apply, map_zero, PiLp.zero_apply]⟩

section Projections
variable {α τ_hat R T ρ₀ : ℝ} {u₀ : EuclideanSpace ℝ (Fin d)}
  {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} {ρ₁ : ℝ × EuclideanSpace ℝ (Fin d) → ℂ}
  {u₁ : ℝ × EuclideanSpace ℝ (Fin d) → (Fin d → ℂ)}
/-- Real projection `(Re ρ₁, Re u₁)` solves `IsLinearizedHM2Solution`. -/
theorem IsComplexLinearizedHM2Solution.re_isLinearizedHM2Solution
    (hsol : IsComplexLinearizedHM2Solution α τ_hat R T ρ₀ u₀ Ω ρ₁ u₁) :
    IsLinearizedHM2Solution α τ_hat R T ρ₀ u₀ Ω (fun q ↦ (ρ₁ q).re) (reVelField u₁) :=
  proj_isLinearizedHM2Solution Complex.reCLM hsol
/-- Imaginary projection `(Im ρ₁, Im u₁)` solves `IsLinearizedHM2Solution`. -/
theorem IsComplexLinearizedHM2Solution.im_isLinearizedHM2Solution
    (hsol : IsComplexLinearizedHM2Solution α τ_hat R T ρ₀ u₀ Ω ρ₁ u₁) :
    IsLinearizedHM2Solution α τ_hat R T ρ₀ u₀ Ω (fun q ↦ (ρ₁ q).im) (imVelField u₁) :=
  proj_isLinearizedHM2Solution Complex.imCLM hsol
/-- Complexified `Linearized_HM2` holds iff both real and imaginary projections solve
`IsLinearizedHM2Solution`. -/
theorem isComplexLinearizedHM2Solution_iff_re_and_im :
    IsComplexLinearizedHM2Solution α τ_hat R T ρ₀ u₀ Ω ρ₁ u₁ ↔
      IsLinearizedHM2Solution α τ_hat R T ρ₀ u₀ Ω (fun q ↦ (ρ₁ q).re) (reVelField u₁) ∧
      IsLinearizedHM2Solution α τ_hat R T ρ₀ u₀ Ω (fun q ↦ (ρ₁ q).im) (imVelField u₁) := by
  refine ⟨fun h ↦ ⟨h.re_isLinearizedHM2Solution, h.im_isLinearizedHM2Solution⟩, fun ⟨hre, him⟩ ↦ ?_⟩
  rcases hre with ⟨hα, hΩ, hρre, hure, hmr, hmomr⟩; rcases him with ⟨_, _, hρim, huim, hmi, hmomi⟩
  have hρ₁ : ContDiffOn ℝ 2 ρ₁ Ω := ((Complex.ofRealCLM.contDiff.comp_contDiffOn hρre).add
    ((contDiffOn_const (c := Complex.I)).mul
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hρim))).congr fun q _ ↦ by
      dsimp; rw [mul_comm]; exact (Complex.re_add_im (ρ₁ q)).symm
  have hu₁ : ContDiffOn ℝ 2 u₁ Ω := contDiffOn_pi.mpr fun i ↦
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn (cd_coord hure i)).add
      ((contDiffOn_const (c := Complex.I)).mul
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (cd_coord huim i)))).congr fun q _ ↦ by
      dsimp; rw [mul_comm]; exact (Complex.re_add_im (u₁ q i)).symm
  refine ⟨hα, hΩ, hρ₁, hu₁, fun p hp ↦ ?_, fun p hp ↦ funext fun i ↦ ?_⟩
  · have h1 := (clm_complexResiduals Complex.reCLM (hmmTau α τ_hat) R T ρ₀ u₀ hΩ hρ₁ hu₁ hp).1
    have h2 := (clm_complexResiduals Complex.imCLM (hmmTau α τ_hat) R T ρ₀ u₀ hΩ hρ₁ hu₁ hp).1
    exact Complex.ext (by rw [← Complex.reCLM_apply, h1]; exact hmr p hp)
      (by rw [← Complex.imCLM_apply, h2]; exact hmi p hp)
  · have h3 := (clm_complexResiduals Complex.reCLM (hmmTau α τ_hat) R T ρ₀ u₀ hΩ hρ₁ hu₁ hp).2 i
    have h4 := (clm_complexResiduals Complex.imCLM (hmmTau α τ_hat) R T ρ₀ u₀ hΩ hρ₁ hu₁ hp).2 i
    exact Complex.ext (by rw [← Complex.reCLM_apply, h3]; exact congrArg (· i) (hmomr p hp))
      (by rw [← Complex.imCLM_apply, h4]; exact congrArg (· i) (hmomi p hp))
end Projections

/-- Plane-wave exponential factor $\exp(i(\mathbf{k} \cdot \mathbf{x} - \omega t))$. -/
def fourierPhase (k : EuclideanSpace ℝ (Fin d)) (ω : ℂ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (Complex.I * ((inner ℝ k p.2 : ℂ) - ω * (p.1 : ℂ)))
theorem fourierPhase_def (k : EuclideanSpace ℝ (Fin d)) (ω : ℂ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    fourierPhase k ω p = Complex.exp (Complex.I * ((inner ℝ k p.2 : ℂ) - ω * (p.1 : ℂ))) := rfl
/-- Non-vanishing of the complex plane-wave exponential `fourierPhase`. -/
theorem fourierPhase_ne_zero (k : EuclideanSpace ℝ (Fin d)) (ω : ℂ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : fourierPhase k ω p ≠ 0 := Complex.exp_ne_zero _
/-- Plane-wave density (`\eqref{eq:Fourier}`). -/
def fourierModeScalar (ρbar : ℂ) (k : EuclideanSpace ℝ (Fin d)) (ω : ℂ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℂ := ρbar * fourierPhase k ω p
theorem fourierModeScalar_def (ρbar : ℂ) (k : EuclideanSpace ℝ (Fin d)) (ω : ℂ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    fourierModeScalar ρbar k ω p = ρbar * fourierPhase k ω p := rfl
/-- Plane-wave velocity (`\eqref{eq:Fourier}`). -/
def fourierModeVel (ubar : Fin d → ℂ) (k : EuclideanSpace ℝ (Fin d)) (ω : ℂ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Fin d → ℂ := fun i ↦ ubar i * fourierPhase k ω p
theorem fourierModeVel_def (ubar : Fin d → ℂ) (k : EuclideanSpace ℝ (Fin d)) (ω : ℂ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    fourierModeVel ubar k ω p = fun i ↦ ubar i * fourierPhase k ω p := rfl
@[simp, grind =] theorem fourierModeVel_apply (ubar : Fin d → ℂ) (k : EuclideanSpace ℝ (Fin d))
    (ω : ℂ) (p : ℝ × EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fourierModeVel ubar k ω p i = ubar i * fourierPhase k ω p := rfl
private lemma contDiff_fourierPhase (k : EuclideanSpace ℝ (Fin d)) (ω : ℂ) :
    ContDiff ℝ 2 (fourierPhase k ω) := by
  let L : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ :=
    Complex.I • (Complex.ofRealCLM.comp ((innerSL ℝ k).comp (ContinuousLinearMap.snd ℝ ℝ _))) -
      (Complex.I * ω) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ _))
  rw [show fourierPhase k ω = fun p ↦ Complex.exp (L p) from funext fun p ↦ by
    simp only [fourierPhase_def, L, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', innerSL_apply_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]; ring_nf]
  exact (Complex.contDiff_exp (𝕜 := ℝ)).comp L.contDiff
private lemma timeDeriv_fourierPhase (k : EuclideanSpace ℝ (Fin d)) (ω : ℂ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    timeDeriv (fourierPhase k ω) p = (-Complex.I * ω) * fourierPhase k ω p := by
  let g : ℝ → ℂ := fun s ↦ Complex.I * ((inner ℝ k p.2 : ℂ) - ω * (s : ℂ))
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) p.1 := by
    rw [show (fun s : ℝ ↦ (s : ℂ)) = ⇑Complex.ofRealCLM from rfl]
    simpa using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt p.1 (hasDerivAt_id p.1)
  have hexp := (Complex.hasStrictFDerivAt_exp_real (g p.1)).hasFDerivAt.comp_hasDerivAt p.1
    (by simpa [g, mul_neg] using
      ((hasDerivAt_const p.1 (inner ℝ k p.2 : ℂ)).sub (h1.const_mul ω)).const_mul Complex.I)
  rw [Function.comp_def, smul_apply, show (1 : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ from rfl,
    ContinuousLinearMap.id_apply, smul_eq_mul] at hexp
  rw [timeDeriv_def, show (fun s ↦ fourierPhase k ω (s, p.2)) = fun s ↦ Complex.exp (g s)
    from rfl, hexp.deriv]; simp only [g, fourierPhase_def]; ring
private lemma spacePartial_fourierPhase (j : Fin d) (k : EuclideanSpace ℝ (Fin d)) (ω : ℂ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    spacePartial j (fourierPhase k ω) p = (Complex.I * (k j : ℂ)) * fourierPhase k ω p := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k))
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ L y + (-Complex.I * ω * (p.1 : ℂ))
  have hcomp := (Complex.hasStrictFDerivAt_exp_real (g p.2)).hasFDerivAt.comp p.2
    (L.hasFDerivAt.add_const (-Complex.I * ω * (p.1 : ℂ)))
  rw [Function.comp_def] at hcomp
  have hfun : (fun y ↦ fourierPhase k ω (p.1, y)) = fun y ↦ Complex.exp (g y) := funext fun y ↦ by
    simp only [g, L, fourierPhase_def, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul]; ring_nf
  have hin : L (EuclideanSpace.single j (1 : ℝ)) = Complex.I * (k j : ℂ) := by
    simp [L, EuclideanSpace.inner_single_right]
  rw [spacePartial_def, hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
    show (1 : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ from rfl, ContinuousLinearMap.id_apply,
    smul_eq_mul, hin, (congrFun hfun p.2).symm]; ring
private lemma timeDeriv_mul_fourierPhase (c : ℂ) (k : EuclideanSpace ℝ (Fin d)) (ω : ℂ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    timeDeriv (fun q ↦ c * fourierPhase k ω q) p = c * (-Complex.I * ω) * fourierPhase k ω p := by
  have hp := (contDiff_fourierPhase k ω).differentiable (by norm_num) p
  rw [timeDeriv_def, show (fun s ↦ c * fourierPhase k ω (s, p.2)) =
      fun s ↦ c * (fun t ↦ fourierPhase k ω (t, p.2)) s from rfl,
    deriv_const_mul c (diff_time hp), ← timeDeriv_def, timeDeriv_fourierPhase]; ring
private lemma spacePartial_mul_fourierPhase (j : Fin d) (c : ℂ) (k : EuclideanSpace ℝ (Fin d))
    (ω : ℂ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    spacePartial j (fun q ↦ c * fourierPhase k ω q) p =
      c * (Complex.I * (k j : ℂ)) * fourierPhase k ω p := by
  have hp := (contDiff_fourierPhase k ω).differentiable (by norm_num) p
  rw [spacePartial_def, ((diff_space hp).hasFDerivAt.const_mul c).fderiv]
  simp only [smul_apply, smul_eq_mul, ← spacePartial_def, spacePartial_fourierPhase]; ring
/-- Complex spatial dot product $\mathbf{k} \cdot \mathbf{u} = \sum_j k_j u_j$. -/
def cdotK (k : EuclideanSpace ℝ (Fin d)) (u : Fin d → ℂ) : ℂ := ∑ j : Fin d, (k j : ℂ) * u j
theorem cdotK_def (k : EuclideanSpace ℝ (Fin d)) (u : Fin d → ℂ) :
    cdotK k u = ∑ j : Fin d, (k j : ℂ) * u j := rfl
@[simp, grind =] theorem cdotK_zero (k : EuclideanSpace ℝ (Fin d)) : cdotK k 0 = 0 := by
  simp [cdotK_def]
@[simp, grind =] theorem cdotK_add (k : EuclideanSpace ℝ (Fin d)) (u w : Fin d → ℂ) :
    cdotK k (u + w) = cdotK k u + cdotK k w := by simp [cdotK_def, mul_add, Finset.sum_add_distrib]
@[simp, grind =] theorem cdotK_smul (k : EuclideanSpace ℝ (Fin d)) (c : ℂ) (u : Fin d → ℂ) :
    cdotK k (c • u) = c * cdotK k u := by
  simp only [cdotK_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
private lemma ofReal_inner_eq_cdotK (k u₀ : EuclideanSpace ℝ (Fin d)) :
    (inner ℝ k u₀ : ℂ) = cdotK k (fun j ↦ (u₀ j : ℂ)) := by
  rw [PiLp.inner_apply, cdotK_def]; push_cast
  exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
private lemma sum_sq_eq_norm_sq (k : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin d, (k j : ℂ) ^ 2 = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
  have h : ‖k‖ ^ 2 = ∑ j : Fin d, (k j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [sq]
  rw [h]; push_cast; rfl
/-- Exact Fourier algebraic system obtained from `\eqref{eq:Fourier}` in `Linearized_HM2`. -/
def IsTrueFourierHM2System (τ T ρ₀ : ℝ) (u₀ k : EuclideanSpace ℝ (Fin d)) (ω ρbar : ℂ)
    (ubar : Fin d → ℂ) : Prop :=
  (-Complex.I * ω * ρbar + (ρ₀ : ℂ) * Complex.I * cdotK k ubar +
      Complex.I * (inner ℝ k u₀ : ℂ) * ρbar = 0) ∧
    (∀ i : Fin d, (ρ₀ : ℂ) *
          (-Complex.I * ω * ubar i + Complex.I * (inner ℝ k u₀ : ℂ) * ubar i) +
        (T : ℂ) * Complex.I * (k i : ℂ) * ρbar = ((τ * T : ℝ) : ℂ) * Complex.I *
          (2 * (ρ₀ : ℂ) * Complex.I *
              (((‖k‖ ^ 2 : ℝ) : ℂ) * ubar i + cdotK k ubar * (k i : ℂ)) +
            (k i : ℂ) * ((ρ₀ : ℂ) * Complex.I * cdotK k ubar +
              Complex.I * (inner ℝ k u₀ : ℂ) * ρbar)))
theorem isTrueFourierHM2System_def (τ T ρ₀ : ℝ) (u₀ k : EuclideanSpace ℝ (Fin d)) (ω ρbar : ℂ)
    (ubar : Fin d → ℂ) : IsTrueFourierHM2System τ T ρ₀ u₀ k ω ρbar ubar ↔
      (-Complex.I * ω * ρbar + (ρ₀ : ℂ) * Complex.I * cdotK k ubar +
          Complex.I * (inner ℝ k u₀ : ℂ) * ρbar = 0) ∧
        (∀ i : Fin d, (ρ₀ : ℂ) *
              (-Complex.I * ω * ubar i + Complex.I * (inner ℝ k u₀ : ℂ) * ubar i) +
            (T : ℂ) * Complex.I * (k i : ℂ) * ρbar = ((τ * T : ℝ) : ℂ) * Complex.I *
              (2 * (ρ₀ : ℂ) * Complex.I *
                  (((‖k‖ ^ 2 : ℝ) : ℂ) * ubar i + cdotK k ubar * (k i : ℂ)) +
                (k i : ℂ) * ((ρ₀ : ℂ) * Complex.I * cdotK k ubar +
                  Complex.I * (inner ℝ k u₀ : ℂ) * ρbar))) := Iff.rfl
private lemma complexLinearizedHM2Residuals_fourier (τ_hmm R T ρ₀ : ℝ)
    (u₀ k : EuclideanSpace ℝ (Fin d)) (ω ρbar : ℂ) (ubar : Fin d → ℂ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    complexLinearizedHM2MassResidual ρ₀ u₀ (fourierModeScalar ρbar k ω)
        (fourierModeVel ubar k ω) p = (-Complex.I * ω * ρbar + (ρ₀ : ℂ) * Complex.I *
          cdotK k ubar + Complex.I * (inner ℝ k u₀ : ℂ) * ρbar) * fourierPhase k ω p ∧
    ∀ i : Fin d, complexLinearizedHM2MomentumResidual τ_hmm R T ρ₀ u₀ (fourierModeScalar ρbar k ω)
          (fourierModeVel ubar k ω) p i =
        ((ρ₀ : ℂ) * (-Complex.I * ω * ubar i + Complex.I * (inner ℝ k u₀ : ℂ) * ubar i) +
            ((R * T : ℝ) : ℂ) * Complex.I * (k i : ℂ) * ρbar - ((τ_hmm * (R * T) : ℝ) : ℂ) *
            Complex.I * (2 * (ρ₀ : ℂ) * Complex.I *
                (((‖k‖ ^ 2 : ℝ) : ℂ) * ubar i + cdotK k ubar * (k i : ℂ)) +
              (k i : ℂ) * ((ρ₀ : ℂ) * Complex.I * cdotK k ubar +
                Complex.I * (inner ℝ k u₀ : ℂ) * ρbar))) * fourierPhase k ω p := by
  have hdiv : ∀ q, complexSpaceDiv (fourierModeVel ubar k ω) q =
      (Complex.I * cdotK k ubar) * fourierPhase k ω q := fun q ↦ by
    have h1 : ∀ i, spacePartial i (fun r ↦ fourierModeVel ubar k ω r i) q =
        (Complex.I * fourierPhase k ω q) * ((k i : ℂ) * ubar i) := fun i ↦ by
      rw [show (fun r ↦ fourierModeVel ubar k ω r i) = fun r ↦ ubar i * fourierPhase k ω r from rfl,
        spacePartial_mul_fourierPhase]; ring
    rw [complexSpaceDiv_def, Finset.sum_congr rfl fun i _ ↦ h1 i, ← Finset.mul_sum, ← cdotK_def]
    ring
  have hsum_u : ∀ (c : ℂ) q, ∑ j : Fin d, (u₀ j : ℂ) *
      spacePartial j (fun r ↦ c * fourierPhase k ω r) q =
      (Complex.I * (inner ℝ k u₀ : ℂ) * c) * fourierPhase k ω q := fun c q ↦ by
    have h1 : ∀ j, (u₀ j : ℂ) * spacePartial j (fun r ↦ c * fourierPhase k ω r) q =
        (Complex.I * c * fourierPhase k ω q) * ((k j : ℂ) * (u₀ j : ℂ)) := fun j ↦ by
      rw [spacePartial_mul_fourierPhase]; ring
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j, ← Finset.mul_sum, ← cdotK_def,
      ← ofReal_inner_eq_cdotK]; ring
  refine ⟨by rw [complexLinearizedHM2MassResidual_def, hdiv p, show fourierModeScalar ρbar k ω =
      fun r ↦ ρbar * fourierPhase k ω r from rfl, hsum_u ρbar p, timeDeriv_mul_fourierPhase]; ring,
    fun i ↦ ?_⟩
  let S : Fin d → Fin d → ℂ := fun r s ↦ ((τ_hmm * (R * T) : ℝ) : ℂ) *
    (2 * (ρ₀ : ℂ) * Complex.I * ((k s : ℂ) * ubar r + (k r : ℂ) * ubar s) +
      if r = s then (ρ₀ : ℂ) * Complex.I * cdotK k ubar + Complex.I * (inner ℝ k u₀ : ℂ) * ρbar
      else 0)
  have htdiv : ∑ j : Fin d, spacePartial j (fun q ↦ complexLinearizedHM2Stress τ_hmm R T ρ₀ u₀
      (fourierModeScalar ρbar k ω) (fourierModeVel ubar k ω) q i j) p =
      (((τ_hmm * (R * T) : ℝ) : ℂ) * Complex.I * (2 * (ρ₀ : ℂ) * Complex.I *
        (((‖k‖ ^ 2 : ℝ) : ℂ) * ubar i + cdotK k ubar * (k i : ℂ)) + (k i : ℂ) *
        ((ρ₀ : ℂ) * Complex.I * cdotK k ubar + Complex.I * (inner ℝ k u₀ : ℂ) * ρbar))) *
      fourierPhase k ω p := by
    have hterm : ∀ j, spacePartial j (fun q ↦ complexLinearizedHM2Stress τ_hmm R T ρ₀ u₀
        (fourierModeScalar ρbar k ω) (fourierModeVel ubar k ω) q i j) p =
        (((τ_hmm * (R * T) : ℝ) : ℂ) * (2 * (ρ₀ : ℂ) * Complex.I) * Complex.I *
          fourierPhase k ω p) * (ubar i * (k j : ℂ) ^ 2 + (k i : ℂ) * ((k j : ℂ) * ubar j)) +
        if i = j then (((τ_hmm * (R * T) : ℝ) : ℂ) * Complex.I * ((k i : ℂ) *
          ((ρ₀ : ℂ) * Complex.I * cdotK k ubar + Complex.I * (inner ℝ k u₀ : ℂ) * ρbar))) *
          fourierPhase k ω p else 0 := fun j ↦ by
      have hst : (fun q ↦ complexLinearizedHM2Stress τ_hmm R T ρ₀ u₀ (fourierModeScalar ρbar k ω)
          (fourierModeVel ubar k ω) q i j) = fun q ↦ S i j * fourierPhase k ω q := funext fun q ↦ by
        rw [complexLinearizedHM2Stress_apply, hdiv q, show fourierModeScalar ρbar k ω = fun r ↦
          ρbar * fourierPhase k ω r from rfl, hsum_u ρbar q]
        simp only [fourierModeVel_def, spacePartial_mul_fourierPhase, S]; push_cast
        split_ifs <;> ring
      rw [hst, spacePartial_mul_fourierPhase]; dsimp [S]; split_ifs with hij <;> [subst hij; skip]
      all_goals ring
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ i), ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_sq_eq_norm_sq k, ← cdotK_def]; ring
  rw [complexLinearizedHM2MomentumResidual_apply, htdiv,
    show (fun q ↦ fourierModeVel ubar k ω q i) = fun q ↦ ubar i * fourierPhase k ω q from rfl,
    show fourierModeScalar ρbar k ω = fun q ↦ ρbar * fourierPhase k ω q from rfl,
    hsum_u (ubar i) p, timeDeriv_mul_fourierPhase, spacePartial_mul_fourierPhase]; ring
/-- **Plane-wave equivalence (`\eqref{eq:Fourier}`)**: for open nonempty `Ω` and `α ≥ 0`, plane
waves solve `IsComplexLinearizedHM2Solution α τ_hat R T ρ₀ u₀ Ω` iff
`IsTrueFourierHM2System (hmmTau α τ_hat) (R * T) ρ₀ u₀ k ω ρbar ubar`. -/
theorem isComplexLinearizedHM2Solution_fourierMode_iff {α : ℝ} (hα : 0 ≤ α)
    (τ_hat R T ρ₀ : ℝ) (u₀ k : EuclideanSpace ℝ (Fin d)) (ω ρbar : ℂ) (ubar : Fin d → ℂ)
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    IsComplexLinearizedHM2Solution α τ_hat R T ρ₀ u₀ Ω
        (fourierModeScalar ρbar k ω) (fourierModeVel ubar k ω) ↔
      IsTrueFourierHM2System (hmmTau α τ_hat) (R * T) ρ₀ u₀ k ω ρbar ubar := by
  constructor
  · intro ⟨_, _, _, _, hmass, hmom⟩; obtain ⟨p₀, hp₀⟩ := hne
    obtain ⟨hm, hmo⟩ := complexLinearizedHM2Residuals_fourier (hmmTau α τ_hat) R T ρ₀ u₀ k ω ρbar
      ubar p₀
    exact ⟨(mul_eq_zero.mp (hm ▸ hmass p₀ hp₀)).resolve_right (fourierPhase_ne_zero k ω p₀),
      fun i ↦ sub_eq_zero.mp ((mul_eq_zero.mp ((hmo i) ▸ congrFun (hmom p₀ hp₀) i)).resolve_right
        (fourierPhase_ne_zero k ω p₀))⟩
  · intro ⟨hmass, hmom⟩
    refine ⟨hα, hΩ, (contDiff_const.mul (contDiff_fourierPhase k ω)).contDiffOn,
      (contDiff_pi.mpr fun _ ↦ contDiff_const.mul (contDiff_fourierPhase k ω)).contDiffOn,
      fun p _ ↦ by rw [(complexLinearizedHM2Residuals_fourier (hmmTau α τ_hat) R T ρ₀ u₀ k ω ρbar
        ubar p).1, hmass, zero_mul],
      fun p _ ↦ funext fun i ↦ by rw [(complexLinearizedHM2Residuals_fourier (hmmTau α τ_hat) R T
        ρ₀ u₀ k ω ρbar ubar p).2 i, hmom i, sub_self, zero_mul, Pi.zero_apply]⟩

end ComplexLinearizedAndFourier

/-! ### 2. True vs. Printed `\eqref{Perturbed_HM2}` and `ρ₀ = 0` Vacuum Erratum -/

section PerturbedSystemAndVacuumErratum
variable {d : ℕ}

section PerturbedDefs
variable (τ T ρ₀ : ℝ) (u₀ k : EuclideanSpace ℝ (Fin d)) (ω ρbar : ℂ) (ubar : Fin d → ℂ)
private def isPerturbedSystemWith (c' : ℝ) : Prop :=
  ((-ω + (inner ℝ k u₀ : ℂ)) * ρbar + (ρ₀ : ℂ) * cdotK k ubar = 0) ∧
    (∀ i : Fin d, (-ω + (inner ℝ k u₀ : ℂ)) * ubar i +
        ((T / ρ₀ : ℝ) : ℂ) * (1 - Complex.I * (τ : ℂ) * (inner ℝ k u₀ : ℂ)) * (k i : ℂ) * ρbar -
        Complex.I * (τ : ℂ) * (T : ℂ) *
          (2 * ((‖k‖ ^ 2 : ℝ) : ℂ) * ubar i + (c' : ℂ) * cdotK k ubar * (k i : ℂ)) = 0)
/-- True simplified perturbed `HM2` system (`ρ₀ ≠ 0`), retaining `ρ₀ i (k · u)` from line 705. -/
def IsTruePerturbedHM2System : Prop :=
  ((-ω + (inner ℝ k u₀ : ℂ)) * ρbar + (ρ₀ : ℂ) * cdotK k ubar = 0) ∧
    (∀ i : Fin d, (-ω + (inner ℝ k u₀ : ℂ)) * ubar i +
        ((T / ρ₀ : ℝ) : ℂ) * (1 - Complex.I * (τ : ℂ) * (inner ℝ k u₀ : ℂ)) * (k i : ℂ) * ρbar -
        Complex.I * (τ : ℂ) * (T : ℂ) *
          (2 * ((‖k‖ ^ 2 : ℝ) : ℂ) * ubar i + 3 * cdotK k ubar * (k i : ℂ)) = 0)
theorem isTruePerturbedHM2System_def : IsTruePerturbedHM2System τ T ρ₀ u₀ k ω ρbar ubar ↔
    ((-ω + (inner ℝ k u₀ : ℂ)) * ρbar + (ρ₀ : ℂ) * cdotK k ubar = 0) ∧
      (∀ i : Fin d, (-ω + (inner ℝ k u₀ : ℂ)) * ubar i +
          ((T / ρ₀ : ℝ) : ℂ) * (1 - Complex.I * (τ : ℂ) * (inner ℝ k u₀ : ℂ)) * (k i : ℂ) * ρbar -
          Complex.I * (τ : ℂ) * (T : ℂ) *
            (2 * ((‖k‖ ^ 2 : ℝ) : ℂ) * ubar i + 3 * cdotK k ubar * (k i : ℂ)) = 0) := Iff.rfl
private lemma isTruePerturbedHM2System_iff_with3 :
    IsTruePerturbedHM2System τ T ρ₀ u₀ k ω ρbar ubar ↔
      isPerturbedSystemWith τ T ρ₀ u₀ k ω ρbar ubar 3 := by
  simp [IsTruePerturbedHM2System, isPerturbedSystemWith]
/-- Literal printed `\eqref{Perturbed_HM2}` (lines 711–714), printing factor `2` instead of
`3` on `(k · u) k`. -/
def IsPaperPerturbedHM2System : Prop :=
  ((-ω + (inner ℝ k u₀ : ℂ)) * ρbar + (ρ₀ : ℂ) * cdotK k ubar = 0) ∧
    (∀ i : Fin d, (-ω + (inner ℝ k u₀ : ℂ)) * ubar i +
        ((T / ρ₀ : ℝ) : ℂ) * (1 - Complex.I * (τ : ℂ) * (inner ℝ k u₀ : ℂ)) * (k i : ℂ) * ρbar -
        2 * Complex.I * (τ : ℂ) * (T : ℂ) *
          (((‖k‖ ^ 2 : ℝ) : ℂ) * ubar i + cdotK k ubar * (k i : ℂ)) = 0)
theorem isPaperPerturbedHM2System_def : IsPaperPerturbedHM2System τ T ρ₀ u₀ k ω ρbar ubar ↔
    ((-ω + (inner ℝ k u₀ : ℂ)) * ρbar + (ρ₀ : ℂ) * cdotK k ubar = 0) ∧
      (∀ i : Fin d, (-ω + (inner ℝ k u₀ : ℂ)) * ubar i +
          ((T / ρ₀ : ℝ) : ℂ) * (1 - Complex.I * (τ : ℂ) * (inner ℝ k u₀ : ℂ)) * (k i : ℂ) * ρbar -
          2 * Complex.I * (τ : ℂ) * (T : ℂ) *
            (((‖k‖ ^ 2 : ℝ) : ℂ) * ubar i + cdotK k ubar * (k i : ℂ)) = 0) := Iff.rfl
private lemma isPaperPerturbedHM2System_iff_with2 :
    IsPaperPerturbedHM2System τ T ρ₀ u₀ k ω ρbar ubar ↔
      isPerturbedSystemWith τ T ρ₀ u₀ k ω ρbar ubar 2 := by
  simp only [IsPaperPerturbedHM2System, isPerturbedSystemWith]
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ by
    rw [show 2 * Complex.I * (τ : ℂ) * (T : ℂ) *
        (((‖k‖ ^ 2 : ℝ) : ℂ) * ubar i + cdotK k ubar * (k i : ℂ)) =
        Complex.I * (τ : ℂ) * (T : ℂ) * (2 * ((‖k‖ ^ 2 : ℝ) : ℂ) * ubar i +
          ((2 : ℝ) : ℂ) * cdotK k ubar * (k i : ℂ)) by push_cast; ring]
end PerturbedDefs

/-- Exact equivalence between `IsTrueFourierHM2System` and `IsTruePerturbedHM2System` (`ρ₀ ≠ 0`). -/
theorem isTrueFourierHM2System_iff_perturbed {τ T ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0)
    (u₀ k : EuclideanSpace ℝ (Fin d)) (ω ρbar : ℂ) (ubar : Fin d → ℂ) :
    IsTrueFourierHM2System τ T ρ₀ u₀ k ω ρbar ubar ↔
      IsTruePerturbedHM2System τ T ρ₀ u₀ k ω ρbar ubar := by
  have hρC : (ρ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ₀
  rw [isTrueFourierHM2System_def, isTruePerturbedHM2System_def]
  refine and_congr (by rw [show -Complex.I * ω * ρbar + (ρ₀ : ℂ) * Complex.I * cdotK k ubar +
      Complex.I * (inner ℝ k u₀ : ℂ) * ρbar = Complex.I * ((-ω + (inner ℝ k u₀ : ℂ)) * ρbar +
      (ρ₀ : ℂ) * cdotK k ubar) from by ring, mul_eq_zero, or_iff_right_of_imp
      (absurd · Complex.I_ne_zero)]) (forall_congr' fun i ↦ by rw [← sub_eq_zero,
    show (ρ₀ : ℂ) * (-Complex.I * ω * ubar i + Complex.I * (inner ℝ k u₀ : ℂ) * ubar i) +
      (T : ℂ) * Complex.I * (k i : ℂ) * ρbar - ((τ * T : ℝ) : ℂ) * Complex.I * (2 * (ρ₀ : ℂ) *
      Complex.I * (((‖k‖ ^ 2 : ℝ) : ℂ) * ubar i + cdotK k ubar * (k i : ℂ)) + (k i : ℂ) *
      ((ρ₀ : ℂ) * Complex.I * cdotK k ubar + Complex.I * (inner ℝ k u₀ : ℂ) * ρbar)) =
      Complex.I * (ρ₀ : ℂ) * ((-ω + (inner ℝ k u₀ : ℂ)) * ubar i + ((T / ρ₀ : ℝ) : ℂ) * (1 -
      Complex.I * (τ : ℂ) * (inner ℝ k u₀ : ℂ)) * (k i : ℂ) * ρbar - Complex.I * (τ : ℂ) * (T : ℂ)
      * (2 * ((‖k‖ ^ 2 : ℝ) : ℂ) * ubar i + 3 * cdotK k ubar * (k i : ℂ))) from by
        push_cast; field_simp [hρC]; ring,
    mul_eq_zero, or_iff_right_of_imp (absurd · (mul_ne_zero Complex.I_ne_zero hρC))])
/-- Equivalent `ω`-formulation of `IsTruePerturbedHM2System` (`ρ₀ ≠ 0`), moving `ρ₀ i (k · u)`
into `(1 - i τ ω)` on `(T / ρ₀) k ρ` while leaving `2 (|k|^2 u + (k · u) k)`. -/
theorem isTruePerturbedHM2System_iff_omega_form {τ T ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0)
    (u₀ k : EuclideanSpace ℝ (Fin d)) (ω ρbar : ℂ) (ubar : Fin d → ℂ) :
    IsTruePerturbedHM2System τ T ρ₀ u₀ k ω ρbar ubar ↔
      ((-ω + (inner ℝ k u₀ : ℂ)) * ρbar + (ρ₀ : ℂ) * cdotK k ubar = 0) ∧
        (∀ i : Fin d, (-ω + (inner ℝ k u₀ : ℂ)) * ubar i +
            ((T / ρ₀ : ℝ) : ℂ) * (1 - Complex.I * (τ : ℂ) * ω) * (k i : ℂ) * ρbar -
            2 * Complex.I * (τ : ℂ) * (T : ℂ) *
              (((‖k‖ ^ 2 : ℝ) : ℂ) * ubar i + cdotK k ubar * (k i : ℂ)) = 0) := by
  have hρC : (ρ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ₀
  rw [isTruePerturbedHM2System_def]; refine and_congr_right fun hmass ↦ forall_congr' fun i ↦ ?_
  have hdiff : ((-ω + (inner ℝ k u₀ : ℂ)) * ubar i + ((T / ρ₀ : ℝ) : ℂ) * (1 - Complex.I *
          (τ : ℂ) * (inner ℝ k u₀ : ℂ)) * (k i : ℂ) * ρbar - Complex.I * (τ : ℂ) * (T : ℂ) *
          (2 * ((‖k‖ ^ 2 : ℝ) : ℂ) * ubar i + 3 * cdotK k ubar * (k i : ℂ))) -
        ((-ω + (inner ℝ k u₀ : ℂ)) * ubar i + ((T / ρ₀ : ℝ) : ℂ) * (1 - Complex.I * (τ : ℂ) * ω) *
          (k i : ℂ) * ρbar - 2 * Complex.I * (τ : ℂ) * (T : ℂ) * (((‖k‖ ^ 2 : ℝ) : ℂ) * ubar i +
          cdotK k ubar * (k i : ℂ))) = Complex.I * (τ : ℂ) * (T : ℂ) * (k i : ℂ) / (ρ₀ : ℂ) *
          ((ω - (inner ℝ k u₀ : ℂ)) * ρbar - (ρ₀ : ℂ) * cdotK k ubar) := by
    push_cast; field_simp [hρC]; ring
  rw [show (ρ₀ : ℂ) * cdotK k ubar = (ω - (inner ℝ k u₀ : ℂ)) * ρbar from
    (by linear_combination hmass), sub_self, mul_zero] at hdiff; rw [sub_eq_zero.mp hdiff]
/-- **Erratum (`\eqref{Perturbed_HM2}`, line 713)**: 3D longitudinal wave (`τ = 2/5, T = 1,
ρ₀ = 1, u₀ = 0, k = e₀, ω = -i, ρbar = 1, ubar = -i e₀`) with `k · ubar ≠ 0, τ * T ≠ 0` solving
`IsTrueFourierHM2System` while failing `IsPaperPerturbedHM2System`. -/
theorem erratum_paperPerturbed_ne_trueFourier :
    let u₀ : EuclideanSpace ℝ (Fin 3) := 0
    let k : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let ω : ℂ := -Complex.I; let ρbar : ℂ := 1
    let ubar : Fin 3 → ℂ := fun i ↦ if i = 0 then -Complex.I else 0
    cdotK k ubar ≠ 0 ∧ ((2 / 5 : ℝ) * 1 ≠ 0) ∧
      IsTrueFourierHM2System (2 / 5) 1 1 u₀ k ω ρbar ubar ∧
      IsTruePerturbedHM2System (2 / 5) 1 1 u₀ k ω ρbar ubar ∧
      ¬ IsPaperPerturbedHM2System (2 / 5) 1 1 u₀ k ω ρbar ubar := by
  dsimp only; let u₀ : EuclideanSpace ℝ (Fin 3) := 0
  let k : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let ubar : Fin 3 → ℂ := fun i ↦ if i = 0 then -Complex.I else 0
  have hk_norm : ‖k‖ = 1 := by simp [k, PiLp.norm_single]
  have hcdot : cdotK k ubar = -Complex.I := by simp [cdotK_def, k, ubar]
  have htrue_p : IsTruePerturbedHM2System (2 / 5) 1 1 u₀ k (-Complex.I) 1 ubar := by
    rw [isTruePerturbedHM2System_def]; refine ⟨by simp [u₀, hcdot], fun i ↦ ?_⟩
    fin_cases i
    · simp only [u₀, k, ubar, hk_norm, hcdot, inner_zero_right, Complex.ofReal_zero, mul_zero,
        sub_zero, mul_one, PiLp.single_apply, Complex.ofReal_one, one_pow]
      ring_nf; norm_num [Complex.I_sq]
    · simp [k, ubar]
    · simp [k, ubar]
  refine ⟨by rw [hcdot]; simp, by norm_num,
    (isTrueFourierHM2System_iff_perturbed one_ne_zero u₀ k (-Complex.I) 1 ubar).mpr htrue_p,
    htrue_p, fun hpaper ↦ ?_⟩
  rw [isPaperPerturbedHM2System_def] at hpaper; have h0 := hpaper.2 0
  simp only [k, ubar, hk_norm, hcdot, inner_zero_right, Complex.ofReal_zero, mul_zero, sub_zero,
    mul_one, PiLp.single_apply, ↓reduceIte, Complex.ofReal_one, one_pow] at h0
  ring_nf at h0; norm_num [Complex.I_sq] at h0
/-- **Erratum (`lines 695 & 712`, `ρ₀ = 0` vacuum instability)**: at `ρ₀ = 0`, `(ρbar = 0,
ubar = e₀, ω = i)` (`Im(ω) = 1 > 0`) solves `IsTrueFourierHM2System` and
`IsComplexLinearizedHM2Solution`. -/
theorem erratum_rho0_zero_unstable {α : ℝ} (hα : 0 ≤ α) (τ_hat R T : ℝ)
    (u₀ k : EuclideanSpace ℝ (Fin 3)) {Ω : Set (ℝ × EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) :
    let ω : ℂ := Complex.I; let ρbar : ℂ := 0
    let ubar : Fin 3 → ℂ := fun i ↦ if i = 0 then 1 else 0
    ubar ≠ 0 ∧ 0 < ω.im ∧ IsTrueFourierHM2System (hmmTau α τ_hat) (R * T) 0 u₀ k ω ρbar ubar ∧
      IsComplexLinearizedHM2Solution α τ_hat R T 0 u₀ Ω
        (fourierModeScalar ρbar k ω) (fourierModeVel ubar k ω) := by
  dsimp only; let ubar : Fin 3 → ℂ := fun i ↦ if i = 0 then 1 else 0
  have hf : IsTrueFourierHM2System (hmmTau α τ_hat) (R * T) 0 u₀ k Complex.I 0 ubar :=
    ⟨by simp, fun _ ↦ by simp⟩
  refine ⟨fun h ↦ by have h0 := congrFun h 0; simp at h0, by simp, hf, ?_⟩
  by_cases hneΩ : Ω.Nonempty
  · exact (isComplexLinearizedHM2Solution_fourierMode_iff hα τ_hat R T 0 u₀ k Complex.I 0 ubar hΩ
      hneΩ).mpr hf
  · rw [Set.not_nonempty_iff_eq_empty] at hneΩ; subst hneΩ
    exact ⟨hα, hΩ, (contDiff_const.mul (contDiff_fourierPhase k Complex.I)).contDiffOn,
      (contDiff_pi.mpr fun _ ↦ contDiff_const.mul (contDiff_fourierPhase k Complex.I)).contDiffOn,
      fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩

end PerturbedSystemAndVacuumErratum

/-! ### 3. `k = 0`, `projKPerp`, `(3.5)` & `(uperp)` Errata, and Dispersion Classification -/

section ProjectionAndBranchClassification
variable {d : ℕ}
private lemma k_eq_zero_omega_eq_zero_aux {c' τ T ρ₀ : ℝ} (u₀ : EuclideanSpace ℝ (Fin d))
    {ω ρbar : ℂ} {ubar : Fin d → ℂ} (hne : ρbar ≠ 0 ∨ ubar ≠ 0)
    (hsol : isPerturbedSystemWith τ T ρ₀ u₀ 0 ω ρbar ubar c') : ω = 0 := by
  rcases hsol with ⟨hmass, hmom⟩
  simp only [inner_zero_left, Complex.ofReal_zero, add_zero, cdotK_def,
    show ∀ i : Fin d, (0 : EuclideanSpace ℝ (Fin d)) i = 0 from fun _ ↦ rfl, zero_mul,
    Finset.sum_const_zero, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero] at hmass hmom
  rcases hne with hρ | hu
  · exact neg_eq_zero.mp ((mul_eq_zero.mp hmass).resolve_right hρ)
  · obtain ⟨i, hi⟩ : ∃ i : Fin d, ubar i ≠ 0 := by
      by_contra hno; push Not at hno; exact hu (funext hno)
    exact neg_eq_zero.mp ((mul_eq_zero.mp (hmom i)).resolve_right hi)
/-- **Zero-wavevector (`k = 0`) rigidity**: for `ρ₀ ≠ 0` and `(ρbar, ubar) ≠ (0, 0)` at
`k = 0`, necessarily `ω = 0`. -/
theorem k_eq_zero_omega_eq_zero {τ T ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) (u₀ : EuclideanSpace ℝ (Fin d))
    {ω ρbar : ℂ} {ubar : Fin d → ℂ} (hne : ρbar ≠ 0 ∨ ubar ≠ 0)
    (hsol : IsTrueFourierHM2System τ T ρ₀ u₀ 0 ω ρbar ubar) : ω = 0 :=
  k_eq_zero_omega_eq_zero_aux u₀ hne
    ((isTruePerturbedHM2System_iff_with3 τ T ρ₀ u₀ 0 ω ρbar ubar).mp
      ((isTrueFourierHM2System_iff_perturbed hρ₀ u₀ 0 ω ρbar ubar).mp hsol))
/-- Parallel zero-wavevector rigidity for `IsPaperPerturbedHM2System`. -/
theorem paperPerturbed_k_eq_zero_omega_eq_zero {τ T ρ₀ : ℝ} (u₀ : EuclideanSpace ℝ (Fin d))
    {ω ρbar : ℂ} {ubar : Fin d → ℂ} (hne : ρbar ≠ 0 ∨ ubar ≠ 0)
    (hsol : IsPaperPerturbedHM2System τ T ρ₀ u₀ 0 ω ρbar ubar) : ω = 0 :=
  k_eq_zero_omega_eq_zero_aux u₀ hne
    ((isPaperPerturbedHM2System_iff_with2 τ T ρ₀ u₀ 0 ω ρbar ubar).mp hsol)
/-- Orthogonal projection `P_{k^⊥} ubar` of `ubar : Fin d → ℂ` onto `{k}^⊥`. -/
def projKPerp (k : EuclideanSpace ℝ (Fin d)) (ubar : Fin d → ℂ) : Fin d → ℂ :=
  fun i ↦ ubar i - (cdotK k ubar / ((‖k‖ ^ 2 : ℝ) : ℂ)) * (k i : ℂ)
theorem projKPerp_def (k : EuclideanSpace ℝ (Fin d)) (ubar : Fin d → ℂ) :
    projKPerp k ubar = fun i ↦ ubar i - (cdotK k ubar / ((‖k‖ ^ 2 : ℝ) : ℂ)) * (k i : ℂ) := rfl
@[simp, grind =] theorem projKPerp_apply (k : EuclideanSpace ℝ (Fin d)) (ubar : Fin d → ℂ)
    (i : Fin d) : projKPerp k ubar i = ubar i - (cdotK k ubar / ((‖k‖ ^ 2 : ℝ) : ℂ)) * (k i : ℂ) :=
  rfl
@[simp, grind =] theorem projKPerp_zero (k : EuclideanSpace ℝ (Fin d)) : projKPerp k 0 = 0 := by
  ext i; simp
/-- Complex-scalar homogeneity of `projKPerp`. -/
theorem projKPerp_smul (k : EuclideanSpace ℝ (Fin d)) (c : ℂ) (ubar : Fin d → ℂ) :
    projKPerp k (c • ubar) = c • projKPerp k ubar := by
  ext i; simp only [projKPerp_apply, Pi.smul_apply, smul_eq_mul, cdotK_smul]; ring
/-- For `k ≠ 0`, `projKPerp k` annihilates `k` itself. -/
theorem projKPerp_k {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) :
    projKPerp k (fun j ↦ (k j : ℂ)) = 0 := by
  have hkn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  have hkk : cdotK k (fun j ↦ (k j : ℂ)) = ((‖k‖ ^ 2 : ℝ) : ℂ) := by
    rw [cdotK_def, ← sum_sq_eq_norm_sq k]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  ext i; simp only [projKPerp_apply, hkk, Pi.zero_apply]; push_cast; field_simp [hkn]; ring
/-- For `k ≠ 0`, `projKPerp k ubar` is orthogonal to `k`: `∑ j, k_j (projKPerp k ubar)_j = 0`. -/
theorem cdotK_projKPerp {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) (ubar : Fin d → ℂ) :
    ∑ j : Fin d, (k j : ℂ) * projKPerp k ubar j = 0 := by
  have hk2 : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk))
  simp only [projKPerp_apply, mul_sub, Finset.sum_sub_distrib]
  have h2 : ∑ j : Fin d, (k j : ℂ) * ((cdotK k ubar / ((‖k‖ ^ 2 : ℝ) : ℂ)) * (k j : ℂ)) =
      cdotK k ubar := by
    simp_rw [show ∀ j, (k j : ℂ) * ((cdotK k ubar / ((‖k‖ ^ 2 : ℝ) : ℂ)) * (k j : ℂ)) =
      (cdotK k ubar / ((‖k‖ ^ 2 : ℝ) : ℂ)) * (k j : ℂ) ^ 2 from fun j ↦ by ring,
      ← Finset.mul_sum, sum_sq_eq_norm_sq k, div_mul_cancel₀ _ hk2]
  rw [← cdotK_def, h2, sub_self]
/-- Characterization of `projKPerp k ubar = 0` (`k ≠ 0`): `ubar = v • (k / ‖k‖)` for `v : ℂ`. -/
theorem projKPerp_eq_zero_iff {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) (ubar : Fin d → ℂ) :
    projKPerp k ubar = 0 ↔ ∃ v : ℂ, ubar = v • (fun j ↦ (‖k‖⁻¹ : ℂ) * (k j : ℂ)) := by
  have hkn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  constructor
  · intro hp; refine ⟨cdotK k ubar / (‖k‖ : ℂ), funext fun i ↦ ?_⟩
    have hi := sub_eq_zero.mp (congrFun hp i)
    simp only [Pi.smul_apply, smul_eq_mul, hi]; push_cast; field_simp [hkn]
  · rintro ⟨v, rfl⟩
    rw [show (v • fun j ↦ (‖k‖⁻¹ : ℂ) * (k j : ℂ)) = (v * (‖k‖⁻¹ : ℂ)) • fun j ↦ (k j : ℂ)
        from by ext j; simp [mul_assoc], projKPerp_smul, projKPerp_k hk, smul_zero]
private lemma perturbed_dot_eq_aux {c' τ T ρ₀ : ℝ} (u₀ k : EuclideanSpace ℝ (Fin d))
    {ω ρbar : ℂ} {ubar : Fin d → ℂ} (hmom : ∀ i : Fin d,
      (-ω + (inner ℝ k u₀ : ℂ)) * ubar i + ((T / ρ₀ : ℝ) : ℂ) *
          (1 - Complex.I * (τ : ℂ) * (inner ℝ k u₀ : ℂ)) * (k i : ℂ) * ρbar -
        Complex.I * (τ : ℂ) * (T : ℂ) *
          (2 * ((‖k‖ ^ 2 : ℝ) : ℂ) * ubar i + (c' : ℂ) * cdotK k ubar * (k i : ℂ)) = 0) :
    (-ω + (inner ℝ k u₀ : ℂ) - (2 + c') * Complex.I * (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ)) *
        cdotK k ubar + ((T / ρ₀ : ℝ) : ℂ) * (1 - Complex.I * (τ : ℂ) * (inner ℝ k u₀ : ℂ)) *
        ((‖k‖ ^ 2 : ℝ) : ℂ) * ρbar = 0 := by
  have hdot : ∑ i : Fin d, (k i : ℂ) * ((-ω + (inner ℝ k u₀ : ℂ)) * ubar i + ((T / ρ₀ : ℝ) : ℂ) *
      (1 - Complex.I * (τ : ℂ) * (inner ℝ k u₀ : ℂ)) * (k i : ℂ) * ρbar - Complex.I * (τ : ℂ) *
      (T : ℂ) * (2 * ((‖k‖ ^ 2 : ℝ) : ℂ) * ubar i + (c' : ℂ) * cdotK k ubar * (k i : ℂ))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hmom i, mul_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ show (k j : ℂ) * ((-ω + (inner ℝ k u₀ : ℂ)) * ubar j +
      ((T / ρ₀ : ℝ) : ℂ) * (1 - Complex.I * (τ : ℂ) * (inner ℝ k u₀ : ℂ)) * (k j : ℂ) * ρbar -
      Complex.I * (τ : ℂ) * (T : ℂ) * (2 * ((‖k‖ ^ 2 : ℝ) : ℂ) * ubar j + (c' : ℂ) * cdotK k ubar
      * (k j : ℂ))) = (-ω + (inner ℝ k u₀ : ℂ) - 2 * Complex.I * (τ : ℂ) * (T : ℂ) *
      ((‖k‖ ^ 2 : ℝ) : ℂ)) * ((k j : ℂ) * ubar j) + (((T / ρ₀ : ℝ) : ℂ) * (1 - Complex.I * (τ : ℂ)
      * (inner ℝ k u₀ : ℂ)) * ρbar - (c' : ℂ) * Complex.I * (τ : ℂ) * (T : ℂ) * cdotK k ubar) *
      (k j : ℂ) ^ 2 from by ring, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← cdotK_def, sum_sq_eq_norm_sq k] at hdot; linear_combination hdot
private lemma perturbed_projKPerp_eq_zero_aux {c' τ T ρ₀ : ℝ} (u₀ : EuclideanSpace ℝ (Fin d))
    {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) {ω ρbar : ℂ} {ubar : Fin d → ℂ}
    (hsol : isPerturbedSystemWith τ T ρ₀ u₀ k ω ρbar ubar c') :
    (-ω + (inner ℝ k u₀ : ℂ) - 2 * Complex.I * (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ)) •
        projKPerp k ubar = 0 := by
  have hk2 : ((‖k‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk))
  ext i; simp only [Pi.smul_apply, smul_eq_mul, projKPerp_apply, Pi.zero_apply]
  rw [show (-ω + (inner ℝ k u₀ : ℂ) - 2 * Complex.I * (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ)) *
        (ubar i - cdotK k ubar / ((‖k‖ ^ 2 : ℝ) : ℂ) * (k i : ℂ)) =
      ((-ω + (inner ℝ k u₀ : ℂ)) * ubar i + ((T / ρ₀ : ℝ) : ℂ) * (1 - Complex.I * (τ : ℂ) *
          (inner ℝ k u₀ : ℂ)) * (k i : ℂ) * ρbar - Complex.I * (τ : ℂ) * (T : ℂ) * (2 *
          ((‖k‖ ^ 2 : ℝ) : ℂ) * ubar i + (c' : ℂ) * cdotK k ubar * (k i : ℂ))) -
        ((k i : ℂ) / ((‖k‖ ^ 2 : ℝ) : ℂ)) * ((-ω + (inner ℝ k u₀ : ℂ) - (2 + c') * Complex.I *
          (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ)) * cdotK k ubar + ((T / ρ₀ : ℝ) : ℂ) *
          (1 - Complex.I * (τ : ℂ) * (inner ℝ k u₀ : ℂ)) * ((‖k‖ ^ 2 : ℝ) : ℂ) * ρbar) from by
    field_simp [hk2]; ring, hsol.2 i, perturbed_dot_eq_aux u₀ k hsol.2, mul_zero, sub_zero]
/-- **Equation `(3.5)` for true `HM2`**:
`(-ω + ⟪k, u₀⟫ - 2 i τ T ‖k‖^2) • projKPerp k ubar = 0`. -/
theorem trueFourier_projKPerp_eq_zero {τ T ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) (u₀ : EuclideanSpace ℝ (Fin d))
    {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) {ω ρbar : ℂ} {ubar : Fin d → ℂ}
    (hsol : IsTrueFourierHM2System τ T ρ₀ u₀ k ω ρbar ubar) :
    (-ω + (inner ℝ k u₀ : ℂ) - 2 * Complex.I * (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ)) •
        projKPerp k ubar = 0 :=
  perturbed_projKPerp_eq_zero_aux u₀ hk ((isTruePerturbedHM2System_iff_with3 τ T ρ₀ u₀ k ω ρbar
    ubar).mp ((isTrueFourierHM2System_iff_perturbed hρ₀ u₀ k ω ρbar ubar).mp hsol))
/-- **Equation `(3.5)` for printed `\eqref{Perturbed_HM2}`**. -/
theorem paperPerturbed_projKPerp_eq_zero (τ T ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) {ω ρbar : ℂ} {ubar : Fin d → ℂ}
    (hsol : IsPaperPerturbedHM2System τ T ρ₀ u₀ k ω ρbar ubar) :
    (-ω + (inner ℝ k u₀ : ℂ) - 2 * Complex.I * (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ)) •
        projKPerp k ubar = 0 :=
  perturbed_projKPerp_eq_zero_aux u₀ hk
    ((isPaperPerturbedHM2System_iff_with2 τ T ρ₀ u₀ k ω ρbar ubar).mp hsol)
private lemma shearMode_solves_aux (c' τ T ρ₀ : ℝ) (u₀ k : EuclideanSpace ℝ (Fin d))
    {ubar : Fin d → ℂ} (hcdot : cdotK k ubar = 0) : isPerturbedSystemWith τ T ρ₀ u₀ k
      ((inner ℝ k u₀ : ℂ) - 2 * Complex.I * (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ)) 0 ubar c' :=
  ⟨by simp [hcdot], fun _ ↦ by simp only [hcdot]; ring⟩
private lemma im_shear_freq (r τ T kn2 : ℝ) :
    ((r : ℂ) - 2 * Complex.I * (τ : ℂ) * (T : ℂ) * (kn2 : ℂ)).im = -2 * τ * T * kn2 := by
  rw [show (2 : ℂ) * Complex.I * (τ : ℂ) * (T : ℂ) * (kn2 : ℂ) =
      Complex.I * ((2 * τ * T * kn2 : ℝ) : ℂ) by push_cast; ring, Complex.sub_im,
    Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]; ring
private lemma single_ne_zero (i : Fin d) {r : ℝ} (hr : r ≠ 0) :
    (EuclideanSpace.single i r : EuclideanSpace ℝ (Fin d)) ≠ 0 := fun h ↦ hr (by
  have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h; simpa using this)
/-- **Erratum (`lines 729–731`, `(3.5)` omitted shear mode)**: in 3D, `k = e₀, ubar = e₁,
ρbar = 0, ω = ⟪k, u₀⟫ - 2 i τ T ‖k‖^2` solves BOTH `IsTrueFourierHM2System` and
`IsPaperPerturbedHM2System` with `projKPerp k ubar ≠ 0` and `Im(ω) = -2 τ T ‖k‖^2 ≤ 0`. -/
theorem erratum_line730_shear_mode {τ T ρ₀ : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hρ₀ : ρ₀ ≠ 0)
    (u₀ : EuclideanSpace ℝ (Fin 3)) :
    let k : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let ubar : Fin 3 → ℂ := fun i ↦ if i = 1 then 1 else 0
    let ω : ℂ := (inner ℝ k u₀ : ℂ) - 2 * Complex.I * (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ)
    k ≠ 0 ∧ ubar ≠ 0 ∧ projKPerp k ubar ≠ 0 ∧ ω.im = -2 * τ * T * ‖k‖ ^ 2 ∧ ω.im ≤ 0 ∧
      IsTrueFourierHM2System τ T ρ₀ u₀ k ω 0 ubar ∧
      IsPaperPerturbedHM2System τ T ρ₀ u₀ k ω 0 ubar ∧
      ¬ (∀ (k' : EuclideanSpace ℝ (Fin 3)) (ω' ρbar' : ℂ) (ubar' : Fin 3 → ℂ),
        k' ≠ 0 → IsTrueFourierHM2System τ T ρ₀ u₀ k' ω' ρbar' ubar' → projKPerp k' ubar' = 0) := by
  dsimp only; let k : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let ubar : Fin 3 → ℂ := fun i ↦ if i = 1 then 1 else 0
  let ω : ℂ := (inner ℝ k u₀ : ℂ) - 2 * Complex.I * (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ)
  have hcdot : cdotK k ubar = 0 := by simp [cdotK_def, k, ubar]
  have hp_ne : projKPerp k ubar ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1; simp [projKPerp_apply, hcdot, k, ubar] at h1
  have him : ω.im = -2 * τ * T * ‖k‖ ^ 2 := im_shear_freq (inner ℝ k u₀) τ T (‖k‖ ^ 2)
  have htrue := (isTrueFourierHM2System_iff_perturbed hρ₀ u₀ k ω 0 ubar).mpr
    ((isTruePerturbedHM2System_iff_with3 τ T ρ₀ u₀ k ω 0 ubar).mpr
      (shearMode_solves_aux 3 τ T ρ₀ u₀ k hcdot))
  exact ⟨single_ne_zero 0 one_ne_zero, fun h ↦ by have h1 := congrFun h 1; simp at h1, hp_ne, him,
    by rw [him]; nlinarith [mul_nonneg hτ hT, sq_nonneg ‖k‖], htrue,
    (isPaperPerturbedHM2System_iff_with2 τ T ρ₀ u₀ k ω 0 ubar).mpr
      (shearMode_solves_aux 2 τ T ρ₀ u₀ k hcdot),
    fun hall ↦ hp_ne (hall k ω 0 ubar (single_ne_zero 0 one_ne_zero) htrue)⟩
/-- **Erratum (`line 735`, `(uperp)` real vs. complex scalar)**: refutes `v : ℝ` proportionality
on a genuine longitudinal `IsTrueFourierHM2System` solution (`ubar = -i k`), repaired by `v : ℂ`. -/
theorem erratum_line735_real_scalar :
    let k : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let ubar : Fin 3 → ℂ := fun j ↦ -Complex.I * (k j : ℂ)
    k ≠ 0 ∧ projKPerp k ubar = 0 ∧ IsTrueFourierHM2System (2 / 5) 1 1 0 k (-Complex.I) 1 ubar ∧
      (¬ ∃ v : ℝ, ubar = fun j ↦ (v : ℂ) * ((‖k‖⁻¹ : ℂ) * (k j : ℂ))) ∧
      (∃ v : ℂ, ubar = v • (fun j ↦ (‖k‖⁻¹ : ℂ) * (k j : ℂ))) := by
  dsimp only; let k : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let ubar : Fin 3 → ℂ := fun j ↦ -Complex.I * (k j : ℂ)
  have hk_ne : k ≠ 0 := single_ne_zero 0 one_ne_zero
  have hp0 : projKPerp k ubar = 0 := by
    rw [show ubar = (-Complex.I) • fun j ↦ (k j : ℂ) from by ext j; simp [ubar],
      projKPerp_smul, projKPerp_k hk_ne, smul_zero]
  exact ⟨hk_ne, hp0, by rw [show (fun j : Fin 3 ↦ -Complex.I * (k j : ℂ)) = fun i ↦ if i = 0 then
    -Complex.I else 0 from by ext i; fin_cases i <;> simp [k]]; exact
    erratum_paperPerturbed_ne_trueFourier.2.2.1,
    fun ⟨v, hv⟩ ↦ by have h0 := congrArg Complex.im (congrFun hv 0); simp at h0,
    (projKPerp_eq_zero_iff hk_ne ubar).mp hp0⟩

section CharA
variable (T : ℝ) (k : EuclideanSpace ℝ (Fin d))
/-- Real coefficient sequence `a` of `X^2 - c i τ T ‖k‖^2 X - T ‖k‖^2 (1 - i τ ⟪k, u₀⟫)`. -/
def hm2CharA : ℕ → ℝ | 0 => 1 | 1 => 0 | _ => -T * ‖k‖ ^ 2
theorem hm2CharA_def : hm2CharA T k = fun | 0 => 1 | 1 => 0 | _ => -T * ‖k‖ ^ 2 := rfl
@[simp, grind =] theorem hm2CharA_zero : hm2CharA T k 0 = 1 := rfl
@[simp, grind =] theorem hm2CharA_one : hm2CharA T k 1 = 0 := rfl
@[simp, grind =] theorem hm2CharA_two : hm2CharA T k 2 = -T * ‖k‖ ^ 2 := rfl
end CharA

section CharB
variable (c τ T : ℝ) (u₀ k : EuclideanSpace ℝ (Fin d))
/-- Imaginary coefficient sequence `b` of `X^2 - c i τ T ‖k‖^2 X - T ‖k‖^2 (1 - i τ ⟪k, u₀⟫)`. -/
def hm2CharB : ℕ → ℝ | 0 => 0 | 1 => -c * τ * T * ‖k‖ ^ 2 | _ => τ * T * ‖k‖ ^ 2 * inner ℝ k u₀
theorem hm2CharB_def : hm2CharB c τ T u₀ k =
    fun | 0 => 0 | 1 => -c * τ * T * ‖k‖ ^ 2 | _ => τ * T * ‖k‖ ^ 2 * inner ℝ k u₀ := rfl
@[simp, grind =] theorem hm2CharB_zero : hm2CharB c τ T u₀ k 0 = 0 := rfl
@[simp, grind =] theorem hm2CharB_one : hm2CharB c τ T u₀ k 1 = -c * τ * T * ‖k‖ ^ 2 := rfl
@[simp, grind =] theorem hm2CharB_two :
    hm2CharB c τ T u₀ k 2 = τ * T * ‖k‖ ^ 2 * inner ℝ k u₀ := rfl
/-- General `c`-damped longitudinal characteristic polynomial in `X = -ω + ⟪k, u₀⟫`. -/
def hm2CharPoly : Polynomial ℂ := Polynomial.complexPoly 2 (hm2CharA T k) (hm2CharB c τ T u₀ k)
theorem hm2CharPoly_def :
    hm2CharPoly c τ T u₀ k = Polynomial.complexPoly 2 (hm2CharA T k) (hm2CharB c τ T u₀ k) := rfl
@[simp, grind =] theorem eval_hm2CharPoly (μ : ℂ) : (hm2CharPoly c τ T u₀ k).eval μ =
    μ ^ 2 - (c : ℂ) * Complex.I * (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) * μ -
      (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) * (1 - Complex.I * (τ : ℂ) * (inner ℝ k u₀ : ℂ)) := by
  rw [hm2CharPoly_def, Polynomial.complexPoly_two_monic (hm2CharA_zero T k)
    (hm2CharB_zero c τ T u₀ k)]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, hm2CharA_one, hm2CharB_one, hm2CharA_two, hm2CharB_two]; push_cast; ring
end CharB

section CharTP
variable (τ T : ℝ) (u₀ k : EuclideanSpace ℝ (Fin d))
/-- True longitudinal characteristic polynomial (`c = 5`) of `Linearized_HM2`. -/
def trueCharPoly : Polynomial ℂ := hm2CharPoly 5 τ T u₀ k
theorem trueCharPoly_def : trueCharPoly τ T u₀ k = hm2CharPoly 5 τ T u₀ k := rfl
@[simp, grind =] theorem eval_trueCharPoly (μ : ℂ) : (trueCharPoly τ T u₀ k).eval μ =
    μ ^ 2 - 5 * Complex.I * (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) * μ -
      (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) * (1 - Complex.I * (τ : ℂ) * (inner ℝ k u₀ : ℂ)) := by
  rw [trueCharPoly_def, eval_hm2CharPoly]; norm_num
/-- Paper's printed characteristic polynomial `\eqref{Characteristic_polynomial}` (`c = 4`). -/
def paperCharPoly : Polynomial ℂ := hm2CharPoly 4 τ T u₀ k
theorem paperCharPoly_def : paperCharPoly τ T u₀ k = hm2CharPoly 4 τ T u₀ k := rfl
@[simp, grind =] theorem eval_paperCharPoly (μ : ℂ) : (paperCharPoly τ T u₀ k).eval μ =
    μ ^ 2 - 4 * Complex.I * (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) * μ -
      (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) * (1 - Complex.I * (τ : ℂ) * (inner ℝ k u₀ : ℂ)) := by
  rw [paperCharPoly_def, eval_hm2CharPoly]; norm_num
end CharTP

private lemma cdotK_kHat {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) :
    ∑ j : Fin d, (k j : ℂ) * ((‖k‖⁻¹ : ℂ) * (k j : ℂ)) = (‖k‖ : ℂ) := by
  have hkn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  simp_rw [show ∀ j : Fin d, (k j : ℂ) * ((‖k‖⁻¹ : ℂ) * (k j : ℂ)) =
    (‖k‖⁻¹ : ℂ) * (k j : ℂ) ^ 2 from fun j ↦ by ring, ← Finset.mul_sum, sum_sq_eq_norm_sq k]
  push_cast; field_simp [hkn]
private lemma long_system_to_charPoly {c' τ T ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0)
    (u₀ : EuclideanSpace ℝ (Fin d)) {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0)
    {ω ρbar : ℂ} {ubar : Fin d → ℂ} (hp0 : projKPerp k ubar = 0)
    (hne : ρbar ≠ 0 ∨ ubar ≠ 0) (hsol : isPerturbedSystemWith τ T ρ₀ u₀ k ω ρbar ubar c') :
    (hm2CharPoly (2 + c') τ T u₀ k).eval (-ω + (inner ℝ k u₀ : ℂ)) = 0 := by
  obtain ⟨v, hv⟩ := (projKPerp_eq_zero_iff hk ubar).mp hp0
  have hkn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  have hρC : (ρ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ₀
  have hv_dot : cdotK k ubar = (‖k‖ : ℂ) * v := by
    rw [hv, cdotK_smul, cdotK_def, cdotK_kHat hk]; ring
  set X : ℂ := -ω + (inner ℝ k u₀ : ℂ)
  have hmass : X * ρbar + (ρ₀ : ℂ) * (‖k‖ : ℂ) * v = 0 := by
    have hm := hsol.1; rw [hv_dot] at hm; linear_combination hm
  have hmom_v : ((T / ρ₀ : ℝ) : ℂ) * (1 - Complex.I * (τ : ℂ) * (inner ℝ k u₀ : ℂ)) *
        (‖k‖ : ℂ) * ρbar + (X - ((2 + c' : ℝ) : ℂ) * Complex.I * (τ : ℂ) * (T : ℂ) *
        ((‖k‖ ^ 2 : ℝ) : ℂ)) * v = 0 := by
    have hdot := perturbed_dot_eq_aux u₀ k hsol.2; rw [hv_dot] at hdot
    rw [show (-ω + (inner ℝ k u₀ : ℂ) - (2 + c') * Complex.I * (τ : ℂ) * (T : ℂ) *
        ((‖k‖ ^ 2 : ℝ) : ℂ)) * ((‖k‖ : ℂ) * v) + ((T / ρ₀ : ℝ) : ℂ) * (1 - Complex.I * (τ : ℂ) *
        (inner ℝ k u₀ : ℂ)) * ((‖k‖ ^ 2 : ℝ) : ℂ) * ρbar = (‖k‖ : ℂ) * (((T / ρ₀ : ℝ) : ℂ) *
        (1 - Complex.I * (τ : ℂ) * (inner ℝ k u₀ : ℂ)) * (‖k‖ : ℂ) * ρbar + (X - ((2 + c' : ℝ) :
        ℂ) * Complex.I * (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ)) * v) from by push_cast; ring,
      mul_eq_zero] at hdot
    exact hdot.resolve_left hkn
  rw [show (hm2CharPoly (2 + c') τ T u₀ k).eval X = X * (X - ((2 + c' : ℝ) : ℂ) * Complex.I *
      (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ)) - ((ρ₀ : ℂ) * (‖k‖ : ℂ)) * (((T / ρ₀ : ℝ) : ℂ) *
      (1 - Complex.I * (τ : ℂ) * (inner ℝ k u₀ : ℂ)) * (‖k‖ : ℂ)) from by
    rw [eval_hm2CharPoly]; push_cast; field_simp [hρC]]
  rcases hne with hρ | hu
  · exact (mul_eq_zero.mp (by linear_combination (X - ((2 + c' : ℝ) : ℂ) * Complex.I * (τ : ℂ) *
      (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ)) * hmass - ((ρ₀ : ℂ) * (‖k‖ : ℂ)) * hmom_v)).resolve_left hρ
  · have hv_ne : v ≠ 0 := fun hv0 ↦ hu (by rw [hv, hv0, zero_smul])
    exact (mul_eq_zero.mp (by linear_combination X * hmom_v - (((T / ρ₀ : ℝ) : ℂ) *
      (1 - Complex.I * (τ : ℂ) * (inner ℝ k u₀ : ℂ)) * (‖k‖ : ℂ)) * hmass)).resolve_left hv_ne
private lemma charPoly_to_long_system {c' τ T ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0)
    (u₀ : EuclideanSpace ℝ (Fin d)) {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) {ω : ℂ}
    (hpoly : (hm2CharPoly (2 + c') τ T u₀ k).eval (-ω + (inner ℝ k u₀ : ℂ)) = 0) :
    let X : ℂ := -ω + (inner ℝ k u₀ : ℂ); let ρbar : ℂ := -(ρ₀ : ℂ) * (‖k‖ : ℂ)
    let ubar : Fin d → ℂ := X • (fun j ↦ (‖k‖⁻¹ : ℂ) * (k j : ℂ))
    (ρbar ≠ 0 ∨ ubar ≠ 0) ∧ projKPerp k ubar = 0 ∧
      isPerturbedSystemWith τ T ρ₀ u₀ k ω ρbar ubar c' := by
  intro X ρbar ubar
  have hkn : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  have hρC : (ρ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ₀
  have hcdot : cdotK k ubar = (‖k‖ : ℂ) * X := by
    rw [show ubar = X • fun j ↦ (‖k‖⁻¹ : ℂ) * (k j : ℂ) from rfl, cdotK_smul, cdotK_def,
      cdotK_kHat hk]; ring
  refine ⟨Or.inl (mul_ne_zero (neg_ne_zero.mpr hρC) hkn), (projKPerp_eq_zero_iff hk ubar).mpr
    ⟨X, rfl⟩, by simp only [ρbar, hcdot, X]; ring, fun i ↦ ?_⟩
  rw [eval_hm2CharPoly] at hpoly
  rw [show (-ω + (inner ℝ k u₀ : ℂ)) * ubar i + ((T / ρ₀ : ℝ) : ℂ) * (1 - Complex.I * (τ : ℂ) *
        (inner ℝ k u₀ : ℂ)) * (k i : ℂ) * ρbar - Complex.I * (τ : ℂ) * (T : ℂ) * (2 * ((‖k‖ ^ 2 :
        ℝ) : ℂ) * ubar i + (c' : ℂ) * cdotK k ubar * (k i : ℂ)) = ((k i : ℂ) / (‖k‖ : ℂ)) *
      (X ^ 2 - ((2 + c' : ℝ) : ℂ) * Complex.I * (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) * X -
        (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) * (1 - Complex.I * (τ : ℂ) * (inner ℝ k u₀ : ℂ))) from by
    simp only [ubar, Pi.smul_apply, smul_eq_mul, ρbar, hcdot, X]; push_cast; field_simp [hkn, hρC]
    ring, hpoly, mul_zero]
private lemma nontrivial_iff_aux {c' τ T ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) (u₀ : EuclideanSpace ℝ (Fin d))
    {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) (ω : ℂ) :
    (∃ (ρbar : ℂ) (ubar : Fin d → ℂ),
        (ρbar ≠ 0 ∨ ubar ≠ 0) ∧ isPerturbedSystemWith τ T ρ₀ u₀ k ω ρbar ubar c') ↔
      ((∃ ubar : Fin d → ℂ, ubar ≠ 0 ∧ cdotK k ubar = 0) ∧
          ω = (inner ℝ k u₀ : ℂ) - 2 * Complex.I * (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ)) ∨
        (hm2CharPoly (2 + c') τ T u₀ k).eval (-ω + (inner ℝ k u₀ : ℂ)) = 0 := by
  constructor
  · rintro ⟨ρbar, ubar, hne, hsol⟩; by_cases hp0 : projKPerp k ubar = 0
    · exact Or.inr (long_system_to_charPoly hρ₀ u₀ hk hp0 hne hsol)
    · obtain ⟨i, hi⟩ : ∃ i : Fin d, projKPerp k ubar i ≠ 0 := by
        by_contra hno; push Not at hno; exact hp0 (funext hno)
      have hi0 := congrFun (perturbed_projKPerp_eq_zero_aux u₀ hk hsol) i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi0
      exact Or.inl ⟨⟨projKPerp k ubar, hp0, cdotK_projKPerp hk ubar⟩,
        by linear_combination -(hi0.resolve_right hi)⟩
  · rintro (⟨⟨ubar, hu_ne, hcdot⟩, hω⟩ | hpoly)
    · exact ⟨0, ubar, Or.inr hu_ne, by simpa [hω] using shearMode_solves_aux c' τ T ρ₀ u₀ k hcdot⟩
    · obtain ⟨hne, _, hsol⟩ := charPoly_to_long_system (c' := c') hρ₀ u₀ hk hpoly
      exact ⟨_, _, hne, hsol⟩
/-- Branch dichotomy for any nontrivial solution of `IsTrueFourierHM2System` (`k ≠ 0`, `ρ₀ ≠ 0`). -/
theorem trueFourier_nontrivial_branches {τ T ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) (u₀ : EuclideanSpace ℝ (Fin d))
    {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) {ω ρbar : ℂ} {ubar : Fin d → ℂ}
    (hne : ρbar ≠ 0 ∨ ubar ≠ 0) (hsol : IsTrueFourierHM2System τ T ρ₀ u₀ k ω ρbar ubar) :
    (projKPerp k ubar ≠ 0 ∧
        ω = (inner ℝ k u₀ : ℂ) - 2 * Complex.I * (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ)) ∨
      (projKPerp k ubar = 0 ∧ (trueCharPoly τ T u₀ k).eval (-ω + (inner ℝ k u₀ : ℂ)) = 0) := by
  have hp := (isTruePerturbedHM2System_iff_with3 τ T ρ₀ u₀ k ω ρbar ubar).mp
    ((isTrueFourierHM2System_iff_perturbed hρ₀ u₀ k ω ρbar ubar).mp hsol)
  by_cases hp0 : projKPerp k ubar = 0
  · exact Or.inr ⟨hp0, by simpa [trueCharPoly_def, show (2 + 3 : ℝ) = 5 by norm_num] using
      long_system_to_charPoly hρ₀ u₀ hk hp0 hne hp⟩
  · obtain ⟨i, hi⟩ : ∃ i : Fin d, projKPerp k ubar i ≠ 0 := by
      by_contra hno; push Not at hno; exact hp0 (funext hno)
    have hi0 := congrFun (perturbed_projKPerp_eq_zero_aux u₀ hk hp) i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi0
    exact Or.inl ⟨hp0, by linear_combination -(hi0.resolve_right hi)⟩
/-- **Full dispersion equivalence for true `Linearized_HM2`** (`k ≠ 0`, `ρ₀ ≠ 0`). -/
theorem trueFourier_nontrivial_iff {τ T ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) (u₀ : EuclideanSpace ℝ (Fin d))
    {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) (ω : ℂ) :
    (∃ (ρbar : ℂ) (ubar : Fin d → ℂ),
        (ρbar ≠ 0 ∨ ubar ≠ 0) ∧ IsTrueFourierHM2System τ T ρ₀ u₀ k ω ρbar ubar) ↔
      ((∃ ubar : Fin d → ℂ, ubar ≠ 0 ∧ cdotK k ubar = 0) ∧
          ω = (inner ℝ k u₀ : ℂ) - 2 * Complex.I * (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ)) ∨
        (trueCharPoly τ T u₀ k).eval (-ω + (inner ℝ k u₀ : ℂ)) = 0 := by
  rw [exists₂_congr fun ρbar ubar ↦ and_congr_right fun _ ↦
      (isTrueFourierHM2System_iff_perturbed hρ₀ u₀ k ω ρbar ubar).trans
        (isTruePerturbedHM2System_iff_with3 τ T ρ₀ u₀ k ω ρbar ubar),
    nontrivial_iff_aux hρ₀ u₀ hk ω, trueCharPoly_def, show (2 + 3 : ℝ) = 5 by norm_num]
/-- **Full dispersion equivalence for printed `\eqref{Perturbed_HM2}`** (`k ≠ 0`, `ρ₀ ≠ 0`). -/
theorem paperPerturbed_nontrivial_iff {τ T ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) (u₀ : EuclideanSpace ℝ (Fin d))
    {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) (ω : ℂ) :
    (∃ (ρbar : ℂ) (ubar : Fin d → ℂ),
        (ρbar ≠ 0 ∨ ubar ≠ 0) ∧ IsPaperPerturbedHM2System τ T ρ₀ u₀ k ω ρbar ubar) ↔
      ((∃ ubar : Fin d → ℂ, ubar ≠ 0 ∧ cdotK k ubar = 0) ∧
          ω = (inner ℝ k u₀ : ℂ) - 2 * Complex.I * (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ)) ∨
        (paperCharPoly τ T u₀ k).eval (-ω + (inner ℝ k u₀ : ℂ)) = 0 := by
  rw [exists₂_congr fun ρbar ubar ↦ and_congr_right fun _ ↦
      isPaperPerturbedHM2System_iff_with2 τ T ρ₀ u₀ k ω ρbar ubar,
    nontrivial_iff_aux hρ₀ u₀ hk ω, paperCharPoly_def, show (2 + 2 : ℝ) = 4 by norm_num]
private lemma exists_perp_ne_zero (hd : 2 ≤ d) {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) :
    ∃ ubar : Fin d → ℂ, ubar ≠ 0 ∧ cdotK k ubar = 0 := by
  obtain ⟨m, hm⟩ : ∃ m : Fin d, k m ≠ 0 := by
    by_contra hno; push Not at hno; exact hk ((WithLp.equiv 2 (Fin d → ℝ)).injective (funext hno))
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; simp [i₀, i₁] at hv
  let n : Fin d := if m = i₀ then i₁ else i₀
  have hmn : m ≠ n := by
    dsimp [n]; split_ifs with h <;> [exact fun e ↦ hi01 (h.symm.trans e); exact h]
  let ubar : Fin d → ℂ := fun j ↦ if j = m then (k n : ℂ) else if j = n then -(k m : ℂ) else 0
  refine ⟨ubar, fun h0 ↦ by have hn0 := congrFun h0 n; simp [ubar, hmn.symm, hm] at hn0, ?_⟩
  rw [cdotK_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hmn.symm, Finset.mem_univ n⟩),
    Finset.sum_eq_zero fun j hj ↦ by simp [ubar, (Finset.mem_erase.mp (Finset.mem_erase.mp
      hj).2).1, (Finset.mem_erase.mp hj).1], add_zero]
  simp only [ubar, ↓reduceIte, hmn.symm]; ring
/-- Dimension `d ≥ 2` specialization of `trueFourier_nontrivial_iff`. -/
theorem trueFourier_nontrivial_iff_two_le (hd : 2 ≤ d) {τ T ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0)
    (u₀ : EuclideanSpace ℝ (Fin d)) {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) (ω : ℂ) :
    (∃ (ρbar : ℂ) (ubar : Fin d → ℂ),
        (ρbar ≠ 0 ∨ ubar ≠ 0) ∧ IsTrueFourierHM2System τ T ρ₀ u₀ k ω ρbar ubar) ↔
      ω = (inner ℝ k u₀ : ℂ) - 2 * Complex.I * (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) ∨
        (trueCharPoly τ T u₀ k).eval (-ω + (inner ℝ k u₀ : ℂ)) = 0 := by
  rw [trueFourier_nontrivial_iff hρ₀ u₀ hk ω]; simp [exists_perp_ne_zero hd hk]
/-- Dimension `d ≥ 2` specialization of `paperPerturbed_nontrivial_iff`. -/
theorem paperPerturbed_nontrivial_iff_two_le (hd : 2 ≤ d) {τ T ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0)
    (u₀ : EuclideanSpace ℝ (Fin d)) {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) (ω : ℂ) :
    (∃ (ρbar : ℂ) (ubar : Fin d → ℂ),
        (ρbar ≠ 0 ∨ ubar ≠ 0) ∧ IsPaperPerturbedHM2System τ T ρ₀ u₀ k ω ρbar ubar) ↔
      ω = (inner ℝ k u₀ : ℂ) - 2 * Complex.I * (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) ∨
        (paperCharPoly τ T u₀ k).eval (-ω + (inner ℝ k u₀ : ℂ)) = 0 := by
  rw [paperPerturbed_nontrivial_iff hρ₀ u₀ hk ω]; simp [exists_perp_ne_zero hd hk]

end ProjectionAndBranchClassification

/-! ### 4. Bilharz `(RHC)` Stability Criteria, Section 3 Errata, and 3D Witnesses -/

section BilharzStabilityAndWitnesses
variable {d : ℕ}
/-- Order-1 Bilharz minor `-Δ₂ = c τ T ‖k‖^2` for `hm2CharPoly c τ T u₀ k`. -/
theorem hm2CharPoly_bilharzMinor_one (c τ T : ℝ) (u₀ k : EuclideanSpace ℝ (Fin d)) :
    (-1 : ℝ) ^ 1 * Polynomial.bilharzMinor 2 (hm2CharA T k) (hm2CharB c τ T u₀ k) 1 =
      c * τ * T * ‖k‖ ^ 2 := by
  rw [pow_one, Polynomial.bilharzMinor_one_monic (by decide : 1 ≤ 2) (hm2CharA_zero T k)
    (hm2CharB_zero c τ T u₀ k), hm2CharB_one]; ring
/-- Order-2 Bilharz minor `Δ₄ = τ^2 T^2 ‖k‖^4 (c^2 T ‖k‖^2 - ⟪k, u₀⟫^2)`. -/
theorem hm2CharPoly_bilharzMinor_two (c τ T : ℝ) (u₀ k : EuclideanSpace ℝ (Fin d)) :
    (-1 : ℝ) ^ 2 * Polynomial.bilharzMinor 2 (hm2CharA T k) (hm2CharB c τ T u₀ k) 2 =
      τ ^ 2 * T ^ 2 * ‖k‖ ^ 4 * (c ^ 2 * T * ‖k‖ ^ 2 - (inner ℝ k u₀) ^ 2) := by
  rw [neg_one_sq, one_mul, Polynomial.bilharzMinor_two_monic (hm2CharA_zero T k)
    (hm2CharB_zero c τ T u₀ k), hm2CharA_one, hm2CharB_one, hm2CharA_two, hm2CharB_two]; ring
/-- Guarded `k ≠ 0` factored form `Δ₄ = τ^2 T^2 ‖k‖^6 (c^2 T - (⟪k, u₀⟫ / ‖k‖)^2)`. -/
theorem hm2CharPoly_bilharzMinor_two_div (c τ T : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) :
    (-1 : ℝ) ^ 2 * Polynomial.bilharzMinor 2 (hm2CharA T k) (hm2CharB c τ T u₀ k) 2 =
      τ ^ 2 * T ^ 2 * ‖k‖ ^ 6 * (c ^ 2 * T - (inner ℝ k u₀ / ‖k‖) ^ 2) := by
  have hkn : ‖k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
  rw [hm2CharPoly_bilharzMinor_two]; field_simp [hkn]
private lemma hm2CharPoly_eval_ab (c τ T : ℝ) (u₀ k : EuclideanSpace ℝ (Fin d)) (μ : ℂ) :
    (hm2CharPoly c τ T u₀ k).eval μ =
      μ ^ 2 + ((hm2CharA T k 1 : ℂ) + Complex.I * (hm2CharB c τ T u₀ k 1 : ℂ)) * μ +
        ((hm2CharA T k 2 : ℂ) + Complex.I * (hm2CharB c τ T u₀ k 2 : ℂ)) := by
  rw [eval_hm2CharPoly]; simp only [hm2CharA_one, hm2CharB_one, hm2CharA_two, hm2CharB_two]
  push_cast; ring
private lemma re_I_mul_shift_eq_im (r : ℝ) (ω : ℂ) : (Complex.I * (-ω + (r : ℂ))).re = ω.im := by
  simp
/-- Strict stability of `hm2CharPoly c τ T u₀ k` (`0 < c, 0 < τ, 0 < T, k ≠ 0`) via
`ComplexRouthHurwitz`. -/
theorem hm2CharPoly_strict_stable_iff {c τ T : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hT : 0 < T)
    (u₀ : EuclideanSpace ℝ (Fin d)) {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) :
    (∀ ω : ℂ, (hm2CharPoly c τ T u₀ k).eval (-ω + (inner ℝ k u₀ : ℂ)) = 0 → ω.im < 0) ↔
      (inner ℝ k u₀ / ‖k‖) ^ 2 < c ^ 2 * T := by
  have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have h1 : 0 < -hm2CharB c τ T u₀ k 1 := by
    rw [show -hm2CharB c τ T u₀ k 1 = c * τ * T * ‖k‖ ^ 2 by rw [hm2CharB_one]; ring]; positivity
  have h2 : hm2CharA T k 1 * hm2CharB c τ T u₀ k 1 * hm2CharB c τ T u₀ k 2 - hm2CharA T k 2 *
      hm2CharB c τ T u₀ k 1 ^ 2 - hm2CharB c τ T u₀ k 2 ^ 2 =
      τ ^ 2 * T ^ 2 * ‖k‖ ^ 6 * (c ^ 2 * T - (inner ℝ k u₀ / ‖k‖) ^ 2) := by
    rw [← hm2CharPoly_bilharzMinor_two_div c τ T u₀ hk, neg_one_sq, one_mul,
      Polynomial.bilharzMinor_two_monic (hm2CharA_zero T k) (hm2CharB_zero c τ T u₀ k)]
  have hshift : (∀ ω : ℂ, (hm2CharPoly c τ T u₀ k).eval (-ω + (inner ℝ k u₀ : ℂ)) = 0 →
      ω.im < 0) ↔ (∀ μ : ℂ, μ ^ 2 + ((hm2CharA T k 1 : ℂ) + Complex.I * (hm2CharB c τ T u₀ k 1
      : ℂ)) * μ + ((hm2CharA T k 2 : ℂ) + Complex.I * (hm2CharB c τ T u₀ k 2 : ℂ)) = 0 →
      (Complex.I * μ).re < 0) := by
    refine ⟨fun h μ hμ ↦ ?_, fun h ω hω ↦ re_I_mul_shift_eq_im (inner ℝ k u₀) ω ▸
      h (-ω + (inner ℝ k u₀ : ℂ)) (hm2CharPoly_eval_ab c τ T u₀ k _ ▸ hω)⟩
    rw [← hm2CharPoly_eval_ab] at hμ; simpa using h (-μ + (inner ℝ k u₀ : ℂ)) (by simpa using hμ)
  rw [hshift, Polynomial.forall_re_I_mul_neg_of_complex_quadratic_iff, h2]
  simp only [h1, true_and, mul_pos_iff_of_pos_left (by positivity : 0 < τ ^ 2 * T ^ 2 * ‖k‖ ^ 6),
    sub_pos]
/-- **Hopf boundary for `hm2CharPoly c τ T u₀ k`**: at `(⟪k, u₀⟫ / ‖k‖)^2 = c^2 * T`, all
roots satisfy `ω.im ≤ 0` and a neutrally stable real-frequency root `ω.im = 0` exists. -/
theorem hm2CharPoly_hopf_boundary {c τ T : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hT : 0 < T)
    (u₀ : EuclideanSpace ℝ (Fin d)) {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0)
    (hhopf : (inner ℝ k u₀ / ‖k‖) ^ 2 = c ^ 2 * T) :
    (∀ ω : ℂ, (hm2CharPoly c τ T u₀ k).eval (-ω + (inner ℝ k u₀ : ℂ)) = 0 → ω.im ≤ 0) ∧
      ∃ ω : ℂ, ω.im = 0 ∧ (hm2CharPoly c τ T u₀ k).eval (-ω + (inner ℝ k u₀ : ℂ)) = 0 := by
  have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hb1_lt : hm2CharB c τ T u₀ k 1 < 0 := by
    have hpos : 0 < -hm2CharB c τ T u₀ k 1 := by
      rw [show -hm2CharB c τ T u₀ k 1 = c * τ * T * ‖k‖ ^ 2 by rw [hm2CharB_one]; ring]; positivity
    linarith
  have hdet0 : hm2CharA T k 1 * hm2CharB c τ T u₀ k 1 * hm2CharB c τ T u₀ k 2 - hm2CharA T k 2 *
      hm2CharB c τ T u₀ k 1 ^ 2 - hm2CharB c τ T u₀ k 2 ^ 2 = 0 := by
    have h2 := hm2CharPoly_bilharzMinor_two_div c τ T u₀ hk
    rw [neg_one_sq, one_mul, Polynomial.bilharzMinor_two_monic (hm2CharA_zero T k)
      (hm2CharB_zero c τ T u₀ k)] at h2; rw [h2, hhopf, sub_self, mul_zero]
  refine ⟨fun ω hω ↦ re_I_mul_shift_eq_im (inner ℝ k u₀) ω ▸
      Polynomial.forall_re_I_mul_neg_le_zero_of_complex_quadratic_boundary hb1_lt hdet0
        (-ω + (inner ℝ k u₀ : ℂ)) (hm2CharPoly_eval_ab c τ T u₀ k _ ▸ hω),
    ⟨(inner ℝ k u₀ : ℂ) - ((-hm2CharB c τ T u₀ k 2 / hm2CharB c τ T u₀ k 1 : ℝ) : ℂ),
      by rw [Complex.sub_im, Complex.ofReal_im, Complex.ofReal_im, sub_zero], ?_⟩⟩
  rw [hm2CharPoly_eval_ab, show -((inner ℝ k u₀ : ℂ) - ((-hm2CharB c τ T u₀ k 2 /
    hm2CharB c τ T u₀ k 1 : ℝ) : ℂ)) + (inner ℝ k u₀ : ℂ) =
    ((-hm2CharB c τ T u₀ k 2 / hm2CharB c τ T u₀ k 1 : ℝ) : ℂ) by ring]
  exact Polynomial.exists_real_root_of_complex_quadratic_boundary hb1_lt hdet0
/-- **Supercritical instability for `hm2CharPoly c τ T u₀ k`**: when
`c^2 * T < (⟪k, u₀⟫ / ‖k‖)^2`, a growing root `0 < ω.im` exists. -/
theorem hm2CharPoly_unstable_of_gt {c τ T : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hT : 0 < T)
    (u₀ : EuclideanSpace ℝ (Fin d)) {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0)
    (hgt : c ^ 2 * T < (inner ℝ k u₀ / ‖k‖) ^ 2) :
    ∃ ω : ℂ, (hm2CharPoly c τ T u₀ k).eval (-ω + (inner ℝ k u₀ : ℂ)) = 0 ∧ 0 < ω.im := by
  have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hnot : ¬ (∀ ω : ℂ, (hm2CharPoly c τ T u₀ k).eval (-ω + (inner ℝ k u₀ : ℂ)) = 0 →
      ω.im < 0) := by rw [hm2CharPoly_strict_stable_iff hc hτ hT u₀ hk]; linarith
  push Not at hnot; obtain ⟨ω, hω, hge⟩ := hnot; refine ⟨ω, hω, lt_of_le_of_ne hge fun him0 ↦ ?_⟩
  let x : ℝ := -ω.re + inner ℝ k u₀; let r₁ : ℝ := x ^ 2 - T * ‖k‖ ^ 2
  let r₂ : ℝ := -c * τ * T * ‖k‖ ^ 2 * x + τ * T * ‖k‖ ^ 2 * inner ℝ k u₀
  have hx : (r₁ : ℂ) + Complex.I * (r₂ : ℂ) = 0 := by
    rw [show ω = (ω.re : ℂ) from Complex.ext rfl (by simp [him0]), eval_hm2CharPoly] at hω
    exact (show (r₁ : ℂ) + Complex.I * (r₂ : ℂ) = (-(ω.re : ℂ) + (inner ℝ k u₀ : ℂ)) ^ 2 - (c : ℂ)
      * Complex.I * (τ : ℂ) * (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) * (-(ω.re : ℂ) + (inner ℝ k u₀ : ℂ))
      - (T : ℂ) * ((‖k‖ ^ 2 : ℝ) : ℂ) * (1 - Complex.I * (τ : ℂ) * (inner ℝ k u₀ : ℂ)) from by
      dsimp [r₁, r₂, x]; push_cast; ring).trans hω
  have him : r₂ = 0 := by simpa using congrArg Complex.im hx
  have hx_val : x = inner ℝ k u₀ / c := by
    have hsub := (mul_eq_zero.mp (show τ * T * ‖k‖ ^ 2 * (inner ℝ k u₀ - c * x) = 0 from by
      dsimp [r₂] at him; linarith)).resolve_left (by positivity)
    field_simp [hc.ne']; linarith
  have hre' : x ^ 2 - T * ‖k‖ ^ 2 = 0 := by simpa using congrArg Complex.re hx
  rw [hx_val] at hre'
  have heq : (inner ℝ k u₀ / ‖k‖) ^ 2 = c ^ 2 * T := by
    have hk2 : ‖k‖ ^ 2 ≠ 0 := by positivity
    field_simp [hc.ne', hk2] at hre' ⊢; linarith
  linarith
/-- **Directional stability equivalence for `hm2CharPoly c τ T u₀ k`**. -/
theorem hm2CharPoly_directional_stable_iff {c τ T : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hT : 0 < T)
    (u₀ : EuclideanSpace ℝ (Fin d)) {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) :
    (∀ ω : ℂ, (hm2CharPoly c τ T u₀ k).eval (-ω + (inner ℝ k u₀ : ℂ)) = 0 → ω.im ≤ 0) ↔
      (inner ℝ k u₀ / ‖k‖) ^ 2 ≤ c ^ 2 * T := by
  refine ⟨fun h ↦ by by_contra hlt; push Not at hlt; obtain ⟨ω, hω, him⟩ :=
      hm2CharPoly_unstable_of_gt hc hτ hT u₀ hk hlt; exact not_lt_of_ge (h ω hω) him,
    fun hle ω hω ↦ ?_⟩
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact ((hm2CharPoly_strict_stable_iff hc hτ hT u₀ hk).mpr hlt ω hω).le
  · exact (hm2CharPoly_hopf_boundary hc hτ hT u₀ hk heq).1 ω hω
private lemma dir_proj_sq_le_norm_sq (u₀ : EuclideanSpace ℝ (Fin d))
    {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) : (inner ℝ k u₀ / ‖k‖) ^ 2 ≤ ‖u₀‖ ^ 2 := by
  have hcs := real_inner_mul_inner_self_le k u₀
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hk))]; nlinarith
private lemma directional_stability_system_aux {c' τ T ρ₀ : ℝ} (hc' : 0 < 2 + c') (hρ₀ : ρ₀ ≠ 0)
    (hτ : 0 < τ) (hT : 0 < T) (u₀ : EuclideanSpace ℝ (Fin d)) {k : EuclideanSpace ℝ (Fin d)}
    (hk : k ≠ 0) : (∀ (ω ρbar : ℂ) (ubar : Fin d → ℂ), (ρbar ≠ 0 ∨ ubar ≠ 0) →
        isPerturbedSystemWith τ T ρ₀ u₀ k ω ρbar ubar c' → ω.im ≤ 0) ↔
      (inner ℝ k u₀ / ‖k‖) ^ 2 ≤ (2 + c') ^ 2 * T := by
  constructor
  · intro h; rw [← hm2CharPoly_directional_stable_iff hc' hτ hT u₀ hk]; intro ω hω
    obtain ⟨hne, _, hsol⟩ := charPoly_to_long_system (c' := c') hρ₀ u₀ hk hω; exact h ω _ _ hne hsol
  · intro hle ω ρbar ubar hne hsol
    rcases (nontrivial_iff_aux hρ₀ u₀ hk ω).mp ⟨ρbar, ubar, hne, hsol⟩ with ⟨_, hω⟩ | hpoly
    · rw [hω, im_shear_freq]; nlinarith [mul_nonneg hτ.le hT.le, sq_nonneg ‖k‖]
    · exact (hm2CharPoly_directional_stable_iff hc' hτ hT u₀ hk).mpr hle ω hpoly
private lemma global_stability_system_aux {c' τ T ρ₀ : ℝ} (hc' : 0 < 2 + c') (hρ₀ : ρ₀ ≠ 0)
    (hτ : 0 < τ) (hT : 0 < T) (u₀ : EuclideanSpace ℝ (Fin d)) :
    (∀ (k : EuclideanSpace ℝ (Fin d)) (ω ρbar : ℂ) (ubar : Fin d → ℂ),
        (ρbar ≠ 0 ∨ ubar ≠ 0) → isPerturbedSystemWith τ T ρ₀ u₀ k ω ρbar ubar c' → ω.im ≤ 0) ↔
      ‖u₀‖ ^ 2 ≤ (2 + c') ^ 2 * T := by
  constructor
  · intro h; by_cases hu0 : u₀ = 0
    · subst hu0; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have hdir := (directional_stability_system_aux hc' hρ₀ hτ hT u₀ hu0).mp (h u₀)
      rwa [show inner ℝ u₀ u₀ / ‖u₀‖ = ‖u₀‖ by
        rw [real_inner_self_eq_norm_sq, sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hu0)]]
        at hdir
  · intro hle k ω ρbar ubar hne hsol; by_cases hk : k = 0
    · subst hk; rw [k_eq_zero_omega_eq_zero_aux u₀ hne hsol, Complex.zero_im]
    · exact (directional_stability_system_aux hc' hρ₀ hτ hT u₀ hk).mpr
        ((dir_proj_sq_le_norm_sq u₀ hk).trans hle) ω ρbar ubar hne hsol
private lemma true_dir_iff_with3 {τ T ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) (u₀ k : EuclideanSpace ℝ (Fin d)) :
    (∀ (ω ρbar : ℂ) (ubar : Fin d → ℂ), (ρbar ≠ 0 ∨ ubar ≠ 0) →
        IsTrueFourierHM2System τ T ρ₀ u₀ k ω ρbar ubar → ω.im ≤ 0) ↔
      (∀ (ω ρbar : ℂ) (ubar : Fin d → ℂ), (ρbar ≠ 0 ∨ ubar ≠ 0) →
        isPerturbedSystemWith τ T ρ₀ u₀ k ω ρbar ubar 3 → ω.im ≤ 0) :=
  forall₃_congr fun ω ρbar ubar ↦ imp_congr_right fun _ ↦ imp_congr_left
    ((isTrueFourierHM2System_iff_perturbed hρ₀ u₀ k ω ρbar ubar).trans
      (isTruePerturbedHM2System_iff_with3 τ T ρ₀ u₀ k ω ρbar ubar))
private lemma paper_dir_iff_with2 (τ T ρ₀ : ℝ) (u₀ k : EuclideanSpace ℝ (Fin d)) :
    (∀ (ω ρbar : ℂ) (ubar : Fin d → ℂ), (ρbar ≠ 0 ∨ ubar ≠ 0) →
        IsPaperPerturbedHM2System τ T ρ₀ u₀ k ω ρbar ubar → ω.im ≤ 0) ↔
      (∀ (ω ρbar : ℂ) (ubar : Fin d → ℂ), (ρbar ≠ 0 ∨ ubar ≠ 0) →
        isPerturbedSystemWith τ T ρ₀ u₀ k ω ρbar ubar 2 → ω.im ≤ 0) :=
  forall₃_congr fun ω ρbar ubar ↦ imp_congr_right fun _ ↦ imp_congr_left
    (isPaperPerturbedHM2System_iff_with2 τ T ρ₀ u₀ k ω ρbar ubar)
/-- **Directional linear stability of true `Linearized_HM2` (`25T`)**. -/
theorem trueFourier_directional_stability_iff {τ T ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) (hτ : 0 < τ)
    (hT : 0 < T) (u₀ : EuclideanSpace ℝ (Fin d)) {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) :
    (∀ (ω ρbar : ℂ) (ubar : Fin d → ℂ), (ρbar ≠ 0 ∨ ubar ≠ 0) →
        IsTrueFourierHM2System τ T ρ₀ u₀ k ω ρbar ubar → ω.im ≤ 0) ↔
      (inner ℝ k u₀ / ‖k‖) ^ 2 ≤ 25 * T := by
  rw [true_dir_iff_with3 hρ₀, directional_stability_system_aux (by norm_num) hρ₀ hτ hT u₀ hk]
  norm_num
/-- **Global linear stability of true `Linearized_HM2` (`25T`)**: all nontrivial modes have
`Im(ω) ≤ 0` iff `‖u₀‖^2 ≤ 25 * T`. -/
theorem trueFourier_global_stability_iff {τ T ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) (hτ : 0 < τ) (hT : 0 < T)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    (∀ (k : EuclideanSpace ℝ (Fin d)) (ω ρbar : ℂ) (ubar : Fin d → ℂ),
        (ρbar ≠ 0 ∨ ubar ≠ 0) → IsTrueFourierHM2System τ T ρ₀ u₀ k ω ρbar ubar → ω.im ≤ 0) ↔
      ‖u₀‖ ^ 2 ≤ 25 * T := by
  rw [forall_congr' (fun k ↦ true_dir_iff_with3 hρ₀ u₀ k),
    global_stability_system_aux (by norm_num) hρ₀ hτ hT u₀]; norm_num
/-- Global plane-wave stability bridge directly to `IsComplexLinearizedHM2Solution` on open
nonempty `Ω` (`0 < α, 0 < τ_hat, 0 < R, 0 < T, ρ₀ ≠ 0`). -/
theorem trueComplexHM2_global_stability_iff {α τ_hat R T ρ₀ : ℝ} (hα : 0 < α) (hτ : 0 < τ_hat)
    (hR : 0 < R) (hT : 0 < T) (hρ₀ : ρ₀ ≠ 0) (u₀ : EuclideanSpace ℝ (Fin d))
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    (∀ (k : EuclideanSpace ℝ (Fin d)) (ω ρbar : ℂ) (ubar : Fin d → ℂ),
        (ρbar ≠ 0 ∨ ubar ≠ 0) → IsComplexLinearizedHM2Solution α τ_hat R T ρ₀ u₀ Ω
          (fourierModeScalar ρbar k ω) (fourierModeVel ubar k ω) → ω.im ≤ 0) ↔
      ‖u₀‖ ^ 2 ≤ 25 * (R * T) := by
  have htau_pos : 0 < hmmTau α τ_hat := by
    rw [hmmTau_def]; exact mul_pos (Real.rpow_pos_of_pos hα _) hτ
  simp_rw [isComplexLinearizedHM2Solution_fourierMode_iff hα.le _ _ _ _ _ _ _ _ _ hΩ hne]
  exact trueFourier_global_stability_iff hρ₀ htau_pos (mul_pos hR hT) u₀
/-- Hopf boundary for true `Linearized_HM2` (`(⟪k, u₀⟫ / ‖k‖)^2 = 25 * T`). -/
theorem trueFourier_hopf_boundary {τ T ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) (hτ : 0 < τ) (hT : 0 < T)
    (u₀ : EuclideanSpace ℝ (Fin d)) {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0)
    (hhopf : (inner ℝ k u₀ / ‖k‖) ^ 2 = 25 * T) :
    ∃ (ω ρbar : ℂ) (ubar : Fin d → ℂ),
      (ρbar ≠ 0 ∨ ubar ≠ 0) ∧ ω.im = 0 ∧ IsTrueFourierHM2System τ T ρ₀ u₀ k ω ρbar ubar := by
  obtain ⟨_, ω, him, hroot⟩ := hm2CharPoly_hopf_boundary (c := 5) (by norm_num) hτ hT u₀ hk
    (by linarith)
  obtain ⟨hne, _, hsol⟩ := charPoly_to_long_system (c' := 3) hρ₀ u₀ hk
    (by rw [show (2 + 3 : ℝ) = 5 by norm_num]; exact hroot)
  exact ⟨ω, _, _, hne, him, (isTrueFourierHM2System_iff_perturbed hρ₀ u₀ k ω _ _).mpr
    ((isTruePerturbedHM2System_iff_with3 τ T ρ₀ u₀ k ω _ _).mpr hsol)⟩
/-- Supercritical directional instability for true `Linearized_HM2`
(`25 * T < (⟪k, u₀⟫ / ‖k‖)^2`). -/
theorem trueFourier_unstable_of_gt {τ T ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) (hτ : 0 < τ) (hT : 0 < T)
    (u₀ : EuclideanSpace ℝ (Fin d)) {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0)
    (hgt : 25 * T < (inner ℝ k u₀ / ‖k‖) ^ 2) :
    ∃ (ω ρbar : ℂ) (ubar : Fin d → ℂ),
      (ρbar ≠ 0 ∨ ubar ≠ 0) ∧ 0 < ω.im ∧ IsTrueFourierHM2System τ T ρ₀ u₀ k ω ρbar ubar := by
  obtain ⟨ω, hroot, him⟩ := hm2CharPoly_unstable_of_gt (c := 5) (by norm_num) hτ hT u₀ hk
    (by linarith)
  obtain ⟨hne, _, hsol⟩ := charPoly_to_long_system (c' := 3) hρ₀ u₀ hk
    (by rw [show (2 + 3 : ℝ) = 5 by norm_num]; exact hroot)
  exact ⟨ω, _, _, hne, him, (isTrueFourierHM2System_iff_perturbed hρ₀ u₀ k ω _ _).mpr
    ((isTruePerturbedHM2System_iff_with3 τ T ρ₀ u₀ k ω _ _).mpr hsol)⟩
/-- **Parallel directional stability criterion for printed `\eqref{Perturbed_HM2}` (`16T`)**. -/
theorem paperPerturbed_directional_stability_iff {τ T ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) (hτ : 0 < τ)
    (hT : 0 < T) (u₀ : EuclideanSpace ℝ (Fin d)) {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) :
    (∀ (ω ρbar : ℂ) (ubar : Fin d → ℂ), (ρbar ≠ 0 ∨ ubar ≠ 0) →
        IsPaperPerturbedHM2System τ T ρ₀ u₀ k ω ρbar ubar → ω.im ≤ 0) ↔
      (inner ℝ k u₀ / ‖k‖) ^ 2 ≤ 16 * T := by
  rw [paper_dir_iff_with2, directional_stability_system_aux (by norm_num) hρ₀ hτ hT u₀ hk]; norm_num
/-- **Parallel global stability criterion for printed `\eqref{Perturbed_HM2}` (`16T`)**. -/
theorem paperPerturbed_global_stability_iff {τ T ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) (hτ : 0 < τ) (hT : 0 < T)
    (u₀ : EuclideanSpace ℝ (Fin d)) :
    (∀ (k : EuclideanSpace ℝ (Fin d)) (ω ρbar : ℂ) (ubar : Fin d → ℂ),
        (ρbar ≠ 0 ∨ ubar ≠ 0) → IsPaperPerturbedHM2System τ T ρ₀ u₀ k ω ρbar ubar → ω.im ≤ 0) ↔
      ‖u₀‖ ^ 2 ≤ 16 * T := by
  rw [forall_congr' (fun k ↦ paper_dir_iff_with2 τ T ρ₀ u₀ k),
    global_stability_system_aux (by norm_num) hρ₀ hτ hT u₀]; norm_num
/-- **Critical angle threshold `cos^2 θ_c = 16 T / ‖u₀‖^2` for `\eqref{Perturbed_HM2}`** when
`16 * T < ‖u₀‖^2`. -/
theorem paperPerturbed_angle_threshold_iff {τ T ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) (hτ : 0 < τ) (hT : 0 < T)
    {u₀ : EuclideanSpace ℝ (Fin d)} (hgt : 16 * T < ‖u₀‖ ^ 2) {k : EuclideanSpace ℝ (Fin d)}
    (hk : k ≠ 0) : (∀ (ω ρbar : ℂ) (ubar : Fin d → ℂ), (ρbar ≠ 0 ∨ ubar ≠ 0) →
        IsPaperPerturbedHM2System τ T ρ₀ u₀ k ω ρbar ubar → ω.im ≤ 0) ↔
      (inner ℝ k u₀ / (‖k‖ * ‖u₀‖)) ^ 2 ≤ 16 * T / ‖u₀‖ ^ 2 := by
  rw [paperPerturbed_directional_stability_iff hρ₀ hτ hT u₀ hk]
  have hu2 : 0 < ‖u₀‖ ^ 2 := lt_trans (by positivity) hgt
  conv_rhs => rw [show inner ℝ k u₀ / (‖k‖ * ‖u₀‖) = (inner ℝ k u₀ / ‖k‖) / ‖u₀‖ by ring,
    div_pow, div_le_div_iff_of_pos_right hu2]
/-- **Erratum (`line 818`, reversed inequality `u₀^2 ≥ 16 T`)**: at `T = 1, τ = 1, ‖u₀‖ = 5,
θ = 0`, `16 * 1 ≤ ‖u₀‖^2`, yet `Δ₄ < 0` and `paperCharPoly` has a growing mode (`0 < Im(ω)`). -/
theorem erratum_line818_reversed_ineq :
    let u₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 5
    let k : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    16 * (1 : ℝ) ≤ ‖u₀‖ ^ 2 ∧
      (-1 : ℝ) ^ 2 * Polynomial.bilharzMinor 2 (hm2CharA 1 k) (hm2CharB 4 1 1 u₀ k) 2 < 0 ∧
      ∃ ω : ℂ, (paperCharPoly 1 1 u₀ k).eval (-ω + (inner ℝ k u₀ : ℂ)) = 0 ∧ 0 < ω.im := by
  dsimp only; let u₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 5
  let k : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hu : ‖u₀‖ = 5 := by simp [u₀, PiLp.norm_single]
  have hk : ‖k‖ = 1 := by simp [k, PiLp.norm_single]
  have hin : inner ℝ k u₀ = 5 := by simp [k, u₀, EuclideanSpace.inner_single_left]
  refine ⟨by norm_num [hu], by rw [hm2CharPoly_bilharzMinor_two, hk, hin]; norm_num, ?_⟩
  obtain ⟨ω, hroot, him⟩ := hm2CharPoly_unstable_of_gt (c := 4) (by norm_num) one_pos one_pos u₀
    (single_ne_zero 0 one_ne_zero) (by rw [hk, hin]; norm_num)
  exact ⟨ω, by rw [paperCharPoly_def]; exact hroot, him⟩
/-- **Erratum (`line 825`, isothermal sound speed `c = T` vs. `c = √T`)**: bridges to
`CompressibleEuler.isenSoundSpeed T 1 ρ₀ = Real.sqrt T` and refutes `c = T` at `T = 4, u₀ = 9`. -/
theorem erratum_line825_sound_speed :
    (∀ (T ρ₀ : ℝ), CompressibleEuler.isenSoundSpeed T 1 ρ₀ = Real.sqrt T) ∧
      (∀ (R T : ℝ) {ρ₀ : ℝ}, 0 ≤ ρ₀ →
        idealGasPressure R T ρ₀ = CompressibleEuler.isenPressure (R * T) 1 ρ₀ ∧
        CompressibleEuler.isenSoundSpeed (R * T) 1 ρ₀ = Real.sqrt (R * T)) ∧
      ((16 * (4 : ℝ) < 9 ^ 2 ∧ 4 < 9 / Real.sqrt 4) ∧ 9 / (4 : ℝ) < 4) := by
  refine ⟨fun T ρ₀ ↦ by rw [CompressibleEuler.isenSoundSpeed_def]; simp,
    fun R T ρ₀ hρ₀ ↦ ⟨idealGasPressure_eq_isenPressure R T hρ₀,
      by rw [CompressibleEuler.isenSoundSpeed_def]; simp⟩, ?_⟩
  rw [show Real.sqrt 4 = 2 from by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; constructor <;> norm_num
/-- **3D non-vacuous witness (`‖u₀‖ = 9/2, T = 1`)**: globally stable in true `25T` `HM2`, yet
unstable in the paper's `16T` formula along `k = e₀`. -/
theorem witness_3d_subsonic_vs_paper_instability {Ω : Set (ℝ × EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    let u₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (9 / 2)
    let k : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    ‖u₀‖ ^ 2 < 25 * 1 ∧ 16 * 1 < ‖u₀‖ ^ 2 ∧
      (∀ (k' : EuclideanSpace ℝ (Fin 3)) (ω ρbar : ℂ) (ubar : Fin 3 → ℂ),
        (ρbar ≠ 0 ∨ ubar ≠ 0) → IsComplexLinearizedHM2Solution 1 1 1 1 1 u₀ Ω
          (fourierModeScalar ρbar k' ω) (fourierModeVel ubar k' ω) → ω.im ≤ 0) ∧
      ∃ (ω ρbar : ℂ) (ubar : Fin 3 → ℂ),
        (ρbar ≠ 0 ∨ ubar ≠ 0) ∧ 0 < ω.im ∧ IsPaperPerturbedHM2System 1 1 1 u₀ k ω ρbar ubar := by
  dsimp only; let u₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (9 / 2)
  let k : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hu : ‖u₀‖ = 9 / 2 := by simp [u₀, PiLp.norm_single]
  have hk : ‖k‖ = 1 := by simp [k, PiLp.norm_single]
  have hin : inner ℝ k u₀ = 9 / 2 := by simp [k, u₀, EuclideanSpace.inner_single_left]
  refine ⟨by rw [hu]; norm_num, by rw [hu]; norm_num, by rw [trueComplexHM2_global_stability_iff
      one_pos one_pos one_pos one_pos one_ne_zero u₀ hΩ hne, hu]; norm_num, ?_⟩
  obtain ⟨ω, hroot, him⟩ := hm2CharPoly_unstable_of_gt (c := 4) (by norm_num) one_pos one_pos u₀
    (single_ne_zero 0 one_ne_zero) (by rw [hk, hin]; norm_num)
  obtain ⟨hne_mode, _, hsol⟩ := charPoly_to_long_system (c' := 2) one_ne_zero u₀
    (single_ne_zero 0 one_ne_zero) (by rw [show (2 + 2 : ℝ) = 4 by norm_num]; exact hroot)
  exact ⟨ω, _, _, hne_mode, him, (isPaperPerturbedHM2System_iff_with2 1 1 1 u₀ k ω _ _).mpr hsol⟩
/-- **3D Hopf boundary witness (`‖u₀‖ = 5, T = 1, θ = 0`)**: all nontrivial true `HM2` modes
have `Im(ω) ≤ 0`, while traveling wave `ω = 4` (`Im(ω) = 0`) solves `IsTrueFourierHM2System` and
`IsComplexLinearizedHM2Solution`. -/
theorem witness_3d_hopf_boundary {Ω : Set (ℝ × EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    let u₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 5
    let k : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let ρbar : ℂ := -1; let ubar : Fin 3 → ℂ := fun i ↦ if i = 0 then 1 else 0
    ‖u₀‖ ^ 2 = 25 * 1 ∧
      (∀ (k' : EuclideanSpace ℝ (Fin 3)) (ω' ρbar' : ℂ) (ubar' : Fin 3 → ℂ),
        (ρbar' ≠ 0 ∨ ubar' ≠ 0) → IsTrueFourierHM2System 1 1 1 u₀ k' ω' ρbar' ubar' →
        ω'.im ≤ 0) ∧
      (ρbar ≠ 0 ∨ ubar ≠ 0) ∧ (4 : ℂ).im = 0 ∧ IsTrueFourierHM2System 1 1 1 u₀ k 4 ρbar ubar ∧
      IsComplexLinearizedHM2Solution 1 1 1 1 1 u₀ Ω
        (fourierModeScalar ρbar k 4) (fourierModeVel ubar k 4) := by
  dsimp only; let u₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 5
  let k : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let ubar : Fin 3 → ℂ := fun i ↦ if i = 0 then 1 else 0
  have hu : ‖u₀‖ = 5 := by simp [u₀, PiLp.norm_single]
  have hk : ‖k‖ = 1 := by simp [k, PiLp.norm_single]
  have hin : inner ℝ k u₀ = 5 := by simp [k, u₀, EuclideanSpace.inner_single_left]
  have hcdot : cdotK k ubar = 1 := by simp [cdotK_def, k, ubar]
  have htrue_p : IsTruePerturbedHM2System 1 1 1 u₀ k 4 (-1) ubar := by
    rw [isTruePerturbedHM2System_def]; refine ⟨by simp [hin, hcdot]; norm_num, fun i ↦ ?_⟩
    fin_cases i <;> [simp [hin, hk, ubar, k, hcdot]; simp [k, ubar]; simp [k, ubar]]; ring
  have htrue_f := (isTrueFourierHM2System_iff_perturbed one_ne_zero u₀ k 4 (-1) ubar).mpr htrue_p
  have htau1 : hmmTau 1 1 = 1 := by rw [hmmTau_def]; norm_num
  refine ⟨by rw [hu]; norm_num, ?_, Or.inl (by norm_num), by simp, htrue_f,
    (isComplexLinearizedHM2Solution_fourierMode_iff (le_of_lt one_pos) 1 1 1 1 u₀ k 4 (-1) ubar
      hΩ hne).mpr (by simpa [htau1] using htrue_f)⟩
  rw [trueFourier_global_stability_iff one_ne_zero one_pos one_pos u₀, hu]; norm_num
/-- **3D hypersonic directional witness (`‖u₀‖ = 6, T = 1`)**: unstable along `k = e₀` (`0 <
Im(ω)`), strictly stable (`Im(ω) < 0`) for all nontrivial modes perpendicular (`k = e₁`). -/
theorem witness_3d_hypersonic_directional {Ω : Set (ℝ × EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    let u₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 6
    let k_par : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let k_perp : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    25 * 1 < ‖u₀‖ ^ 2 ∧
      (∃ (ω ρbar : ℂ) (ubar : Fin 3 → ℂ),
        (ρbar ≠ 0 ∨ ubar ≠ 0) ∧ 0 < ω.im ∧ IsComplexLinearizedHM2Solution 1 1 1 1 1 u₀ Ω
          (fourierModeScalar ρbar k_par ω) (fourierModeVel ubar k_par ω)) ∧
      (∀ (ω ρbar : ℂ) (ubar : Fin 3 → ℂ), (ρbar ≠ 0 ∨ ubar ≠ 0) →
        IsComplexLinearizedHM2Solution 1 1 1 1 1 u₀ Ω
          (fourierModeScalar ρbar k_perp ω) (fourierModeVel ubar k_perp ω) → ω.im < 0) := by
  dsimp only; let u₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 6
  let k_par : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let k_perp : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have hu : ‖u₀‖ = 6 := by simp [u₀, PiLp.norm_single]
  have hk_par : ‖k_par‖ = 1 := by simp [k_par, PiLp.norm_single]
  have hk_perp : ‖k_perp‖ = 1 := by simp [k_perp, PiLp.norm_single]
  have hkperp_ne : k_perp ≠ 0 := single_ne_zero 1 one_ne_zero
  have hin_par : inner ℝ k_par u₀ = 6 := by simp [k_par, u₀, EuclideanSpace.inner_single_left]
  have hin_perp : inner ℝ k_perp u₀ = 0 := by simp [k_perp, u₀, EuclideanSpace.inner_single_left]
  have htau1 : hmmTau 1 1 = 1 := by rw [hmmTau_def]; norm_num
  refine ⟨by rw [hu]; norm_num, ?_, ?_⟩
  · obtain ⟨ω, ρbar, ubar, hne_m, him, htrue⟩ := trueFourier_unstable_of_gt (τ := 1) (T := 1)
      (ρ₀ := 1) one_ne_zero one_pos one_pos u₀ (single_ne_zero 0 one_ne_zero)
      (by rw [hk_par, hin_par]; norm_num)
    exact ⟨ω, ρbar, ubar, hne_m, him, (isComplexLinearizedHM2Solution_fourierMode_iff
      (le_of_lt one_pos) 1 1 1 1 u₀ k_par ω ρbar ubar hΩ hne).mpr (by simpa [htau1] using htrue)⟩
  · intro ω ρbar ubar hne_m hsol
    have htrue : IsTrueFourierHM2System 1 1 1 u₀ k_perp ω ρbar ubar := by
      simpa [htau1] using (isComplexLinearizedHM2Solution_fourierMode_iff (le_of_lt one_pos) 1 1 1
        1 u₀ k_perp ω ρbar ubar hΩ hne).mp hsol
    rcases trueFourier_nontrivial_branches one_ne_zero u₀ hkperp_ne hne_m htrue with
      ⟨_, hω⟩ | ⟨_, hpoly⟩
    · rw [hω, im_shear_freq, hk_perp]; norm_num
    · exact (hm2CharPoly_strict_stable_iff (c := 5) (by norm_num) one_pos one_pos u₀ hkperp_ne).mpr
        (by rw [hk_perp, hin_perp]; norm_num) ω (by simpa [trueCharPoly_def] using hpoly)
end BilharzStabilityAndWitnesses

end Papers.arxiv_2202_00327
