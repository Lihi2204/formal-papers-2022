module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darryl D. Holm, Ruiao Hu, Oliver D. Street,
   "Coupling of waves to sea surface currents via horizontal density gradients",
   arXiv:2202.04446 (v1), https://arxiv.org/abs/2202.04446, DOI:
   https://doi.org/10.1007/978-3-031-18988-3_8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04446.HamiltonianCasimir

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Printed Hamiltonian Counterexample, Repaired Energy Hamiltonian, and Channel Witness

Formalizes the counterexample showing that the literal sign in `\eqref{QPV-sys-erg}` fails
`\eqref{FS-diag-brkt-tau-B}`, constructs and analyzes the repaired Legendre-transform energy
Hamiltonian (`repairedTpvHamiltonian`), proves energy conservation for regular solutions of
`SatisfiesTpvSystem`, and gives an explicit smooth channel/zonal-periodic non-vacuity witness
from Section 2.3 (, lines 613–664) of Holm–Hu–Street
(`arXiv:2202.04446v1`).

## Main declarations

* `printedTpvHamiltonian_fails_fsDiag_counterexample`: smooth elliptic and `SatisfiesTpvSystem`
  witnesses refuting `\eqref{QPV-sys-erg}` with the printed `+1/2` sign.
* `repairedTpvHamiltonian`, `repairedTpvHamiltonian_eq_totalEnergy`,
  `repairedTpvHamiltonian_nonneg`, `repairedTpvHamiltonian_legendreTransform`,
  `repairedTpvHamiltonian_firstVariation`, `repairedTpvHamiltonian_recovers_tpvSystem`,
  `repairedTpvHamiltonian_conserved`: the `-1/2` Legendre-transform energy Hamiltonian, its
  positivity, exact first variation, recovery of `SatisfiesTpvSystem` under
  `tpvPoissonOpRepaired`, and conservation along solutions.
* `tpvChannelNonVacuity_witness`: explicit smooth channel-wall/zonal-periodic `SatisfiesTpvSystem`
  solution with strictly positive density, nonzero $Q_F(0, 0)$ and $Q_W(0, 0)$, and strictly
  positive repaired Hamiltonian.

## Source correspondence

* Section 2.3 (, `\eqref{FS-diag-brkt-tau-B}`, `\eqref{QPV-sys-erg}`,
  lines 613–664) of `main.tex` (`arXiv:2202.04446v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04446

open MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Gradient InnerProductSpace Interval Topology

/-! ### Private Helpers: Box Integral Constants, Calculus Shortcuts, and Channel Witness -/

private lemma boxIntegral_const_eq (c : ℝ) : boxIntegral (fun _ ↦ c) = c := by
  simp [boxIntegral_apply]

private lemma boxIntegral_congr_Icc {f g : PlanarVec → ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      f (WithLp.toLp 2 ![x, y]) = g (WithLp.toLp 2 ![x, y])) :
    boxIntegral f = boxIntegral g := by
  simp only [boxIntegral_apply]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hx
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hy
  exact h x hx y hy

private lemma fderiv_sin_pi_y (r : PlanarVec) :
    fderiv ℝ (fun y : PlanarVec ↦ Real.sin (Real.pi * y 1)) r =
      (Real.pi * Real.cos (Real.pi * r 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
  let p₁ : PlanarVec →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hs : HasDerivAt (fun z ↦ Real.sin (Real.pi * z)) (Real.pi * Real.cos (Real.pi * r 1))
      (r 1) :=
    ((Real.hasDerivAt_sin (Real.pi * r 1)).comp (r 1)
      (by simpa using (hasDerivAt_id (r 1)).const_mul Real.pi)).congr_deriv (by ring)
  have hc := hs.comp_hasFDerivAt r p₁.hasFDerivAt
  have heq : (fun y : PlanarVec ↦ Real.sin (Real.pi * y 1)) =
      (fun z ↦ Real.sin (Real.pi * z)) ∘ p₁ := rfl
  rw [heq, hc.fderiv]

private lemma gradient_sin_pi_y (r : PlanarVec) :
    gradient (fun y : PlanarVec ↦ Real.sin (Real.pi * y 1)) r =
      (Real.pi * Real.cos (Real.pi * r 1)) • planarBasis 1 := by
  apply planarVec_ext
  · rw [gradient_coord, partialSpace_def, fderiv_sin_pi_y]
    simp [planarBasis_def]
  · rw [gradient_coord, partialSpace_def, fderiv_sin_pi_y]
    simp [planarBasis_def]

private lemma divRhoGrad_one_sin_pi_y (r : PlanarVec) :
    divRhoGrad (fun _ ↦ 1) (fun y ↦ Real.sin (Real.pi * y 1)) r =
      -Real.pi ^ 2 * Real.sin (Real.pi * r 1) := by
  let p₁ : PlanarVec →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let F : PlanarVec → PlanarVec :=
    fun y ↦ (1 : ℝ) • gradient (fun z : PlanarVec ↦ Real.sin (Real.pi * z 1)) y
  have hF_eq : F = fun y ↦ (Real.pi * Real.cos (Real.pi * y 1)) • planarBasis 1 := by
    funext y
    dsimp only [F]
    rw [one_smul, gradient_sin_pi_y y]
  have hderiv : HasDerivAt (fun z : ℝ ↦ Real.pi * Real.cos (Real.pi * z))
      (-Real.pi ^ 2 * Real.sin (Real.pi * r 1)) (r 1) := by
    have hc := (Real.hasDerivAt_cos (Real.pi * r 1)).comp (r 1)
      (by simpa using (hasDerivAt_id (r 1)).const_mul Real.pi)
    exact (hc.const_mul Real.pi).congr_deriv (by ring)
  have hF_fd : HasFDerivAt F
      (((-Real.pi ^ 2 * Real.sin (Real.pi * r 1)) • p₁).smulRight (planarBasis 1)) r := by
    rw [hF_eq]
    exact (hderiv.comp_hasFDerivAt r p₁.hasFDerivAt).smul_const (planarBasis 1)
  rw [divRhoGrad_apply, pointwiseDiv_euclideanFinTwo_eq]
  change fderiv ℝ F r (EuclideanSpace.single 0 1) 0 +
    fderiv ℝ F r (EuclideanSpace.single 1 1) 1 = _
  rw [hF_fd.fderiv]
  simp [p₁, planarBasis_def]

private lemma isZonalPeriodic_of_shift {f : PlanarVec → ℝ}
    (hs : ∀ r, f (r + planarBasis 0) = f r) : IsZonalPeriodic f :=
  isZonalPeriodic_iff.mpr fun y ↦ by
    have h1 : WithLp.toLp 2 ![1, y] = WithLp.toLp 2 ![0, y] + planarBasis 0 :=
      planarVec_ext (by simp [planarBasis_def]) (by simp [planarBasis_def])
    rw [h1, hs]

private lemma fderiv_shift {f : PlanarVec → ℝ} (hs : ∀ r, f (r + planarBasis 0) = f r)
    (hd : ∀ r, DifferentiableAt ℝ f r) (r : PlanarVec) :
    fderiv ℝ f (r + planarBasis 0) = fderiv ℝ f r := by
  have hc := (hd (r + planarBasis 0)).hasFDerivAt.comp r
    ((hasFDerivAt_id r).add_const (planarBasis 0))
  have heq : (fun x ↦ f (id x + planarBasis 0)) = f := funext hs
  have hfd := hc.fderiv
  change fderiv ℝ (fun x ↦ f (id x + planarBasis 0)) r = _ at hfd
  rw [heq, ContinuousLinearMap.comp_id] at hfd
  exact hfd.symm

private lemma chOmega_props (P : ComParams) :
    let Ω : ℝ → ℝ := fun y ↦
      Real.sqrt (P.rhoRef / (P.sigma ^ 2 * P.froude ^ 2 *
        (1 + 0.2 * Real.sin (2 * Real.pi * y))))
    (∀ y, 0 < 1 + 0.2 * Real.sin (2 * Real.pi * y)) ∧
    ContDiff ℝ ⊤ Ω ∧
    (∀ y, Ω y ^ 2 = P.rhoRef / (P.sigma ^ 2 * P.froude ^ 2 *
      (1 + 0.2 * Real.sin (2 * Real.pi * y)))) := by
  intro Ω
  have hρ1_pos : ∀ y : ℝ, 0 < 1 + 0.2 * Real.sin (2 * Real.pi * y) := fun y ↦ by
    have hs := Real.abs_sin_le_one (2 * Real.pi * y)
    rw [abs_le] at hs; linarith
  have hden_pos : ∀ y : ℝ,
      0 < P.sigma ^ 2 * P.froude ^ 2 * (1 + 0.2 * Real.sin (2 * Real.pi * y)) := fun y ↦
    mul_pos (mul_pos (sq_pos_of_ne_zero P.hsigma) (sq_pos_of_ne_zero P.hfroude)) (hρ1_pos y)
  have hrad_pos : ∀ y : ℝ,
      0 < P.rhoRef / (P.sigma ^ 2 * P.froude ^ 2 *
        (1 + 0.2 * Real.sin (2 * Real.pi * y))) := fun y ↦
    div_pos P.hrhoRef (hden_pos y)
  have hΩ_cd : ContDiff ℝ ⊤ Ω := by
    have h1 : ContDiff ℝ ⊤ (fun y : ℝ ↦ 1 + 0.2 * Real.sin (2 * Real.pi * y)) :=
      contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
        (contDiff_const.mul contDiff_id)))
    have h2 : ContDiff ℝ ⊤ (fun y : ℝ ↦
        P.rhoRef / (P.sigma ^ 2 * P.froude ^ 2 * (1 + 0.2 * Real.sin (2 * Real.pi * y)))) :=
      contDiff_const.div (contDiff_const.mul h1) (fun y ↦ ne_of_gt (hden_pos y))
    exact h2.sqrt (fun y ↦ ne_of_gt (hrad_pos y))
  exact ⟨hρ1_pos, hΩ_cd, fun y ↦ Real.sq_sqrt (le_of_lt (hrad_pos y))⟩

private lemma channelWitness_core (P : ComParams) :
    let ψ : ℝ → PlanarVec → ℝ := fun _ r ↦ Real.sin (Real.pi * r 1)
    let ρ : ℝ → PlanarVec → ℝ := fun _ r ↦ 1 + 0.2 * Real.sin (2 * Real.pi * r 1)
    let Ω : ℝ → ℝ := fun y ↦
      Real.sqrt (P.rhoRef / (P.sigma ^ 2 * P.froude ^ 2 *
        (1 + 0.2 * Real.sin (2 * Real.pi * y))))
    let θ : ℝ → PlanarVec → ℝ := fun t r ↦
      Ω (r 1) * t + 2 * Real.pi * (r 0 + Real.pi * Real.cos (Real.pi * r 1) * t)
    let ζ : ℝ → PlanarVec → ℝ := fun t r ↦ Real.sin (θ t r)
    let wTilde : ℝ → PlanarVec → ℝ := fun t r ↦
      (1 + 0.2 * Real.sin (2 * Real.pi * r 1)) * Ω (r 1) * Real.cos (θ t r)
    let qF : ℝ → PlanarVec → ℝ := fun t r ↦ fluidTpv (ρ t) (ψ t) r
    let qW : ℝ → PlanarVec → ℝ := fun t r ↦ waveTpv P (wTilde t) (ζ t) r
    let Q : ℝ → PlanarVec → ℝ := fun t r ↦ qF t r + qW t r
    ContDiff ℝ ⊤ (Function.uncurry ψ) ∧
    ContDiff ℝ ⊤ (Function.uncurry ρ) ∧
    ContDiff ℝ ⊤ (Function.uncurry ζ) ∧
    ContDiff ℝ ⊤ (Function.uncurry wTilde) ∧
    ContDiffOn ℝ 1 (Function.uncurry Q) (univ ×ˢ univ) ∧
    SatisfiesTpvSystem P ψ ρ ζ wTilde qF qW univ ∧
    (∀ t r, 0 < ρ t r) ∧
    (∀ t, VanishesOnChannelWalls (ψ t)) ∧
    (∀ t, ConstOnChannelWalls (ρ t)) ∧
    (∀ t, IsZonalPeriodic (ψ t) ∧ IsZonalPeriodic (partialSpace 0 (ψ t)) ∧
      IsZonalPeriodic (ρ t) ∧ IsZonalPeriodic (wTilde t) ∧
      IsZonalPeriodic (ζ t) ∧ IsZonalPeriodic (Q t)) ∧
    qF 0 0 ≠ 0 ∧
    qW 0 0 ≠ 0 ∧
    jacobian2D (ζ 0) (ψ 0) 0 = 2 * Real.pi ^ 2 ∧
    partialTime ζ 0 0 = Ω 0 + 2 * Real.pi ^ 2 ∧
    wTilde 0 0 / ρ 0 0 = Ω 0 := by
  intro ψ ρ Ω θ ζ wTilde qF qW Q
  obtain ⟨hρ1_pos, hΩ_cd, hΩ_sq⟩ := chOmega_props P
  have hρ_pos : ∀ t r, 0 < ρ t r := fun _ r ↦ hρ1_pos (r 1)
  let p₀ : PlanarVec →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ : PlanarVec →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp00 : p₀ (planarBasis 0) = 1 := by simp [p₀, planarBasis_def]
  have hp01 : p₁ (planarBasis 0) = 0 := by simp [p₁, planarBasis_def]
  have hψ_cd : ContDiff ℝ ⊤ (Function.uncurry ψ) :=
    Real.contDiff_sin.comp (contDiff_const.mul (p₁.contDiff.comp contDiff_snd))
  have hρ_cd : ContDiff ℝ ⊤ (Function.uncurry ρ) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_const.mul (p₁.contDiff.comp contDiff_snd))))
  have hθ_cd : ContDiff ℝ ⊤ (Function.uncurry θ) :=
    ((hΩ_cd.comp (p₁.contDiff.comp contDiff_snd)).mul contDiff_fst).add
      (contDiff_const.mul ((p₀.contDiff.comp contDiff_snd).add
        ((contDiff_const.mul (Real.contDiff_cos.comp
          (contDiff_const.mul (p₁.contDiff.comp contDiff_snd)))).mul contDiff_fst)))
  have hζ_cd : ContDiff ℝ ⊤ (Function.uncurry ζ) := Real.contDiff_sin.comp hθ_cd
  have hw_cd : ContDiff ℝ ⊤ (Function.uncurry wTilde) :=
    (hρ_cd.mul (hΩ_cd.comp (p₁.contDiff.comp contDiff_snd))).mul
      (Real.contDiff_cos.comp hθ_cd)
  have hψ_p0 : ∀ t r, partialSpace 0 (ψ t) r = 0 := fun t r ↦ by
    rw [partialSpace_def, fderiv_sin_pi_y]; simp
  have hψ_p1 : ∀ t r, partialSpace 1 (ψ t) r = Real.pi * Real.cos (Real.pi * r 1) := fun t r ↦ by
    rw [partialSpace_def, fderiv_sin_pi_y]; simp
  have hρ_p0 : ∀ t r, partialSpace 0 (ρ t) r = 0 := fun t r ↦ by
    let fρ : ℝ → ℝ := fun z ↦ 1 + 0.2 * Real.sin (2 * Real.pi * z)
    have hfρ : DifferentiableAt ℝ fρ (r 1) :=
      ((Real.differentiableAt_sin.comp _
        ((differentiableAt_const _).mul differentiableAt_id)).const_mul _).const_add _
    have hcomp := hfρ.hasDerivAt.comp_hasFDerivAt r p₁.hasFDerivAt
    rw [partialSpace_def, show ρ t = fρ ∘ p₁ from rfl, hcomp.fderiv, _root_.smul_apply]
    simp [p₁, planarBasis_def]
  have hΩ_diff : ∀ y : ℝ, DifferentiableAt ℝ Ω y := fun y ↦
    hΩ_cd.contDiffAt.differentiableAt (by simp)
  have hθ_t : ∀ t r, HasDerivAt (fun s ↦ θ s r)
      (Ω (r 1) + 2 * Real.pi ^ 2 * Real.cos (Real.pi * r 1)) t := fun t r ↦ by
    have h1 := (hasDerivAt_id t).const_mul (Ω (r 1))
    have h2 := ((hasDerivAt_const t (r 0)).add
      ((hasDerivAt_id t).const_mul (Real.pi * Real.cos (Real.pi * r 1)))).const_mul (2 * Real.pi)
    exact (h1.add h2).congr_deriv (by ring)
  have hθ_x : ∀ t r, HasFDerivAt (θ t)
      ((deriv Ω (r 1) * t - 2 * Real.pi ^ 3 * Real.sin (Real.pi * r 1) * t) • p₁ +
        (2 * Real.pi) • p₀) r := fun t r ↦ by
    have h1 : HasFDerivAt (fun y : PlanarVec ↦ Ω (y 1) * t) ((deriv Ω (r 1) * t) • p₁) r := by
      have hc := ((hΩ_diff (r 1)).hasDerivAt.mul_const t).comp_hasFDerivAt r p₁.hasFDerivAt
      simpa [Function.comp_def, p₁] using hc
    have hcos : HasDerivAt (fun z : ℝ ↦ Real.pi * Real.cos (Real.pi * z) * t)
        (-Real.pi ^ 2 * Real.sin (Real.pi * r 1) * t) (r 1) := by
      have hc := (Real.hasDerivAt_cos (Real.pi * r 1)).comp (r 1)
        (by simpa using (hasDerivAt_id (r 1)).const_mul Real.pi)
      exact ((hc.const_mul Real.pi).mul_const t).congr_deriv (by ring)
    have h2 : HasFDerivAt (fun y : PlanarVec ↦
        2 * Real.pi * (y 0 + Real.pi * Real.cos (Real.pi * y 1) * t))
        ((2 * Real.pi) • p₀ + (-2 * Real.pi ^ 3 * Real.sin (Real.pi * r 1) * t) • p₁) r := by
      have hsub := p₀.hasFDerivAt.add (hcos.comp_hasFDerivAt r p₁.hasFDerivAt)
      exact (hsub.const_mul (2 * Real.pi)).congr_fderiv (by ext y; simp [p₀, p₁]; ring)
    exact (h1.add h2).congr_fderiv (by ext y; simp; ring)
  have hζ_t : ∀ t r, HasDerivAt (fun s ↦ ζ s r)
      (Real.cos (θ t r) * (Ω (r 1) + 2 * Real.pi ^ 2 * Real.cos (Real.pi * r 1))) t :=
    fun t r ↦ by
      have hs := (Real.hasDerivAt_sin (θ t r)).comp t (hθ_t t r)
      exact hs
  have hζ_x : ∀ t r, HasFDerivAt (ζ t)
      (Real.cos (θ t r) • ((deriv Ω (r 1) * t -
        2 * Real.pi ^ 3 * Real.sin (Real.pi * r 1) * t) • p₁ + (2 * Real.pi) • p₀)) r :=
    fun t r ↦ (Real.hasDerivAt_sin (θ t r)).comp_hasFDerivAt r (hθ_x t r)
  have hζ_p0 : ∀ t r, partialSpace 0 (ζ t) r = 2 * Real.pi * Real.cos (θ t r) := fun t r ↦ by
    rw [partialSpace_def, (hζ_x t r).fderiv]
    simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul, hp00, hp01]
    ring
  have hζ_eq : ∀ t r, partialTime ζ t r + jacobian2D (ψ t) (ζ t) r = wTilde t r / ρ t r :=
    fun t r ↦ by
      rw [partialTime_apply, (hζ_t t r).deriv, jacobian2D_eq_partials, hψ_p0 t, hψ_p1 t, hζ_p0]
      have hdiv : wTilde t r / ρ t r = Ω (r 1) * Real.cos (θ t r) := by
        dsimp only [wTilde, ρ]
        rw [mul_assoc, mul_div_cancel_left₀ _ (ne_of_gt (hρ1_pos (r 1)))]
      rw [hdiv]; ring
  have hw_t : ∀ t r, HasDerivAt (fun s ↦ wTilde s r)
      (-(ρ t r * Ω (r 1) * Real.sin (θ t r)) *
        (Ω (r 1) + 2 * Real.pi ^ 2 * Real.cos (Real.pi * r 1))) t := fun t r ↦
    show HasDerivAt (fun s ↦ wTilde s r) _ t from
      (((Real.hasDerivAt_cos (θ t r)).comp t (hθ_t t r)).const_mul
        (ρ t r * Ω (r 1))).congr_deriv (by ring)
  have hC_pos : 0 < P.rhoRef / (P.sigma ^ 2 * P.froude ^ 2) :=
    div_pos P.hrhoRef (mul_pos (sq_pos_of_ne_zero P.hsigma) (sq_pos_of_ne_zero P.hfroude))
  let C : ℝ := P.rhoRef / (P.sigma ^ 2 * P.froude ^ 2)
  let g : ℝ → ℝ := fun y ↦ Real.sqrt (C * (1 + 0.2 * Real.sin (2 * Real.pi * y)))
  have hg_eq : ∀ y : ℝ, (1 + 0.2 * Real.sin (2 * Real.pi * y)) * Ω y = g y := fun y ↦ by
    refine (sq_eq_sq₀ (mul_nonneg (le_of_lt (hρ1_pos y)) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, hΩ_sq y, Real.sq_sqrt (mul_nonneg (le_of_lt hC_pos) (le_of_lt (hρ1_pos y)))]
    have hne : 1 + 0.2 * Real.sin (2 * Real.pi * y) ≠ 0 := ne_of_gt (hρ1_pos y)
    field_simp [P.hsigma, P.hfroude, hne]
  have hw_eq_g : ∀ t r, wTilde t r = g (r 1) * Real.cos (θ t r) := fun t r ↦ by
    simp only [wTilde, hg_eq]
  have hg_cd : ContDiff ℝ ⊤ g := by
    have h1 : ContDiff ℝ ⊤ (fun y : ℝ ↦ C * (1 + 0.2 * Real.sin (2 * Real.pi * y))) :=
      contDiff_const.mul (contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
        (contDiff_const.mul contDiff_id))))
    exact h1.sqrt (fun y ↦ ne_of_gt (mul_pos hC_pos (hρ1_pos y)))
  have hg_diff : ∀ y : ℝ, DifferentiableAt ℝ g y := fun y ↦
    hg_cd.contDiffAt.differentiableAt (by simp)
  have hw_p0 : ∀ t r, partialSpace 0 (wTilde t) r =
      -2 * Real.pi * ρ t r * Ω (r 1) * Real.sin (θ t r) := fun t r ↦ by
    have h1 : HasFDerivAt (fun z : PlanarVec ↦ g (z 1)) (deriv g (r 1) • p₁) r := by
      have hc := (hg_diff (r 1)).hasDerivAt.comp_hasFDerivAt r p₁.hasFDerivAt
      simpa [Function.comp_def, p₁] using hc
    have h2 : HasFDerivAt (fun z : PlanarVec ↦ Real.cos (θ t z))
        (-Real.sin (θ t r) • ((deriv Ω (r 1) * t -
          2 * Real.pi ^ 3 * Real.sin (Real.pi * r 1) * t) • p₁ + (2 * Real.pi) • p₀)) r :=
      (Real.hasDerivAt_cos (θ t r)).comp_hasFDerivAt r (hθ_x t r)
    rw [partialSpace_def, show wTilde t = fun z ↦ g (z 1) * Real.cos (θ t z) from
      funext (hw_eq_g t), (h1.fun_mul h2).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hp00, hp01]
    have hg0 : g (r 1) = ρ t r * Ω (r 1) := (hg_eq (r 1)).symm
    rw [hg0]; ring
  have hw_eq : ∀ t r, partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t r +
      jacobian2D (ψ t) (fun y ↦ P.sigma ^ 2 * wTilde t y) r =
      -(P.rhoRef * ζ t r / P.froude ^ 2) := fun t r ↦ by
    have hw_d := ((contDiffAt_slice (t := t) (r := r) hw_cd.contDiffAt).of_le
      (m := 1) le_top).differentiableAt one_ne_zero
    rw [partialTime_apply, deriv_const_mul _ (hw_t t r).differentiableAt, (hw_t t r).deriv,
      jacobian2D_const_mul_right _ hw_d, jacobian2D_eq_partials, hψ_p0 t, hψ_p1 t, hw_p0]
    have hne : ρ t r ≠ 0 := ne_of_gt (hρ_pos t r)
    have hΩ2 : Ω (r 1) ^ 2 = P.rhoRef / (P.sigma ^ 2 * P.froude ^ 2 * ρ t r) := hΩ_sq (r 1)
    calc
      P.sigma ^ 2 * (-(ρ t r * Ω (r 1) * Real.sin (θ t r)) *
          (Ω (r 1) + 2 * Real.pi ^ 2 * Real.cos (Real.pi * r 1))) +
        P.sigma ^ 2 * (0 * partialSpace 1 (wTilde t) r -
          Real.pi * Real.cos (Real.pi * r 1) *
            (-2 * Real.pi * ρ t r * Ω (r 1) * Real.sin (θ t r)))
        = -(P.sigma ^ 2 * ρ t r * Ω (r 1) ^ 2 * Real.sin (θ t r)) := by ring
      _ = -(P.rhoRef * Real.sin (θ t r) / P.froude ^ 2) := by
          rw [hΩ2]; field_simp [P.hsigma, P.hfroude, hne]
  have hqF_indep : ∀ t r, qF t r =
      (0.4 * Real.pi * Real.cos (2 * Real.pi * r 1)) * (Real.pi * Real.cos (Real.pi * r 1)) -
        (1 + 0.2 * Real.sin (2 * Real.pi * r 1)) * Real.pi ^ 2 * Real.sin (Real.pi * r 1) := by
    intro t r
    let fρ : ℝ → ℝ := fun z ↦ 1 + 0.2 * Real.sin (2 * Real.pi * z)
    let F : PlanarVec → PlanarVec := fun y ↦ ρ t y • gradient (ψ t) y
    have hfρ_d : HasDerivAt fρ (0.4 * Real.pi * Real.cos (2 * Real.pi * r 1)) (r 1) := by
      have hs := (Real.hasDerivAt_sin (2 * Real.pi * r 1)).comp (r 1)
        (by simpa using (hasDerivAt_id (r 1)).const_mul (2 * Real.pi))
      exact ((hs.const_mul 0.2).const_add 1).congr_deriv (by ring)
    have hψ_d : HasDerivAt (fun z : ℝ ↦ Real.pi * Real.cos (Real.pi * z))
        (-Real.pi ^ 2 * Real.sin (Real.pi * r 1)) (r 1) := by
      have hc := (Real.hasDerivAt_cos (Real.pi * r 1)).comp (r 1)
        (by simpa using (hasDerivAt_id (r 1)).const_mul Real.pi)
      exact (hc.const_mul Real.pi).congr_deriv (by ring)
    have hF_eq : F = fun y ↦
        (fρ (y 1) * (Real.pi * Real.cos (Real.pi * y 1))) • planarBasis 1 :=
      funext fun y ↦ by
        simp only [F, fρ, ρ, ψ]
        rw [gradient_sin_pi_y y, smul_smul]
    have hF_fd : HasFDerivAt F
        (((0.4 * Real.pi * Real.cos (2 * Real.pi * r 1) * (Real.pi * Real.cos (Real.pi * r 1)) -
          fρ (r 1) * Real.pi ^ 2 * Real.sin (Real.pi * r 1)) • p₁).smulRight
          (planarBasis 1)) r := by
      rw [hF_eq]
      have hfd : HasFDerivAt (fun y : PlanarVec ↦ fρ (y 1) * (Real.pi * Real.cos (Real.pi * y 1)))
          ((0.4 * Real.pi * Real.cos (2 * Real.pi * r 1) * (Real.pi * Real.cos (Real.pi * r 1)) -
            fρ (r 1) * Real.pi ^ 2 * Real.sin (Real.pi * r 1)) • p₁) r := by
        refine ((hfρ_d.mul hψ_d).comp_hasFDerivAt r p₁.hasFDerivAt).congr_fderiv ?_
        ext y
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      exact hfd.smul_const (planarBasis 1)
    rw [show qF t r = fluidTpv (ρ t) (ψ t) r from rfl, fluidTpv_apply, divRhoGrad_apply]
    change pointwiseDiv F r = _
    rw [pointwiseDiv_euclideanFinTwo_eq]
    change fderiv ℝ F r (EuclideanSpace.single 0 1) 0 +
      fderiv ℝ F r (EuclideanSpace.single 1 1) 1 = _
    rw [hF_fd.fderiv]
    simp [fρ, p₁, planarBasis_def]
  have hqF_p0 : ∀ t r, partialSpace 0 (qF t) r = 0 := fun t r ↦ by
    let fq : ℝ → ℝ := fun z ↦
      (0.4 * Real.pi * Real.cos (2 * Real.pi * z)) * (Real.pi * Real.cos (Real.pi * z)) -
        (1 + 0.2 * Real.sin (2 * Real.pi * z)) * Real.pi ^ 2 * Real.sin (Real.pi * z)
    have hfq : DifferentiableAt ℝ fq (r 1) := by
      have hd := (Real.differentiableAt_cos (x := 2 * Real.pi * r 1)).comp (r 1)
        ((differentiableAt_const _).mul differentiableAt_id)
      have hd2 := (Real.differentiableAt_cos (x := Real.pi * r 1)).comp (r 1)
        ((differentiableAt_const _).mul differentiableAt_id)
      have hs := (Real.differentiableAt_sin (x := 2 * Real.pi * r 1)).comp (r 1)
        ((differentiableAt_const _).mul differentiableAt_id)
      have hs2 := (Real.differentiableAt_sin (x := Real.pi * r 1)).comp (r 1)
        ((differentiableAt_const _).mul differentiableAt_id)
      exact ((hd.const_mul _).fun_mul (hd2.const_mul _)).sub
        (((hs.const_mul _).const_add _ |>.mul_const _).fun_mul hs2)
    have hcomp := hfq.hasDerivAt.comp_hasFDerivAt r p₁.hasFDerivAt
    rw [partialSpace_def, show qF t = fq ∘ p₁ from funext (hqF_indep t), hcomp.fderiv]
    simp [p₁, planarBasis_def]
  have hqF_reg : ContDiffOn ℝ 1 (Function.uncurry qF) (univ ×ˢ univ) := by
    have heq : Function.uncurry qF = fun q : ℝ × PlanarVec ↦ divRhoGrad (ρ q.1) (ψ q.1) q.2 :=
      funext fun q ↦ fluidTpv_apply (ρ q.1) (ψ q.1) q.2
    rw [heq]
    exact contDiffOn_divRhoGrad_hc isOpen_univ
      (hρ_cd.of_le (m := 2) le_top).contDiffOn (hψ_cd.of_le (m := 3) le_top).contDiffOn
  have hqW_reg : ContDiffOn ℝ 1 (Function.uncurry qW) (univ ×ˢ univ) := by
    have heq : Function.uncurry qW = fun q : ℝ × PlanarVec ↦
        jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde q.1 y) (ζ q.1) q.2 :=
      funext fun q ↦ waveTpv_apply P (wTilde q.1) (ζ q.1) q.2
    have hM_cd : ContDiffOn ℝ 2
        (Function.uncurry (fun s y ↦ P.sigma ^ 2 * wTilde s y)) (univ ×ˢ univ) :=
      ((contDiff_const (c := P.sigma ^ 2)).mul (hw_cd.of_le (m := 2) le_top)).contDiffOn
    rw [heq]
    exact contDiffOn_jacobian2D_hc isOpen_univ hM_cd
      (hζ_cd.of_le (m := 2) le_top).contDiffOn
  have hQ_reg : ContDiffOn ℝ 1 (Function.uncurry Q) (univ ×ˢ univ) := hqF_reg.add hqW_reg
  have htpv : SatisfiesTpvSystem P ψ ρ ζ wTilde qF qW univ := by
    rw [satisfiesTpvSystem_iff]
    intro t _ r
    have hqF_t : partialTime qF t r = 0 := by
      rw [partialTime_apply, show (fun s ↦ qF s r) = fun _ ↦ qF 0 r from
        funext fun s ↦ by rw [hqF_indep s r, ← hqF_indep 0 r], deriv_const]
    have hqF_jac : jacobian2D (ψ t) (qF t) r = 0 := by
      rw [jacobian2D_eq_partials, hψ_p0 t, hqF_p0 t]; ring
    have hgrad_p0 : partialSpace 0 (fun y ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) y‖ ^ 2) r = 0 := by
      let fg : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * (Real.pi * Real.cos (Real.pi * z)) ^ 2
      have hfg : DifferentiableAt ℝ fg (r 1) :=
        (((Real.differentiableAt_cos (x := Real.pi * r 1)).comp (r 1)
          ((differentiableAt_const _).mul differentiableAt_id)).const_mul _ |>.pow 2).const_mul _
      have heq : (fun y : PlanarVec ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) y‖ ^ 2) = fg ∘ p₁ :=
        funext fun y ↦ by
          simp only [fg, ψ, Function.comp_apply, p₁]
          rw [gradient_sin_pi_y y, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
          simp [planarBasis_def]
      have hcomp := hfg.hasDerivAt.comp_hasFDerivAt r p₁.hasFDerivAt
      rw [partialSpace_def, heq, hcomp.fderiv]; simp [p₁, planarBasis_def]
    have hqF_rhs : jacobian2D (ρ t) (fun y ↦ (1 / 2 : ℝ) * ‖gradient (ψ t) y‖ ^ 2) r = 0 := by
      rw [jacobian2D_eq_partials, hρ_p0 t, hgrad_p0]; ring
    have hqW_ev : partialTime qW t r + jacobian2D (ψ t) (qW t) r =
        jacobian2D (ρ t) (fun y ↦ P.sigma ^ 2 * wTilde t y ^ 2 / (2 * ρ t y ^ 2)) r :=
      jacobian2D_waveTpv_evolution P isOpen_univ (mem_univ t)
        (hψ_cd.of_le (m := 2) le_top).contDiffOn
        (hρ_cd.of_le (m := 1) le_top).contDiffOn
        (hζ_cd.of_le (m := 2) le_top).contDiffOn
        (hw_cd.of_le (m := 2) le_top).contDiffOn
        (fun y ↦ ne_of_gt (hρ_pos t y)) (fun _ _ _ ↦ rfl) (fun y ↦ hζ_eq t y) (fun y ↦ hw_eq t y)
    have hρ_t : partialTime ρ t r = 0 := by rw [partialTime_apply, deriv_const]
    have hρ_jac : jacobian2D (ψ t) (ρ t) r = 0 := by
      rw [jacobian2D_eq_partials, hψ_p0 t, hρ_p0 t]; ring
    exact ⟨ne_of_gt (hρ_pos t r), rfl, rfl, by rw [hqF_t, hqF_jac, hqF_rhs, add_zero],
      hqW_ev, by rw [hρ_t, hρ_jac, add_zero], hζ_eq t r, hw_eq t r⟩
  have hshift_z (t : ℝ) : ∀ r : PlanarVec, ζ t (r + planarBasis 0) = ζ t r := fun r ↦ by
    have hth : θ t (r + planarBasis 0) = θ t r + 2 * Real.pi := by
      simp [θ, planarBasis_def]; ring
    simp [ζ, hth, Real.sin_add_two_pi]
  have hshift_w (t : ℝ) : ∀ r : PlanarVec, wTilde t (r + planarBasis 0) = wTilde t r := fun r ↦ by
    have hth : θ t (r + planarBasis 0) = θ t r + 2 * Real.pi := by
      simp [θ, planarBasis_def]; ring
    dsimp only [wTilde]; rw [hth, Real.cos_add_two_pi]; simp [planarBasis_def]
  have hz_all : ∀ t, IsZonalPeriodic (ψ t) ∧ IsZonalPeriodic (partialSpace 0 (ψ t)) ∧
      IsZonalPeriodic (ρ t) ∧ IsZonalPeriodic (wTilde t) ∧
      IsZonalPeriodic (ζ t) ∧ IsZonalPeriodic (Q t) := fun t ↦ by
    have hψ_z : IsZonalPeriodic (ψ t) := isZonalPeriodic_iff.mpr fun y ↦ by simp [ψ]
    have hψ0_z : IsZonalPeriodic (partialSpace 0 (ψ t)) :=
      isZonalPeriodic_iff.mpr fun y ↦ by rw [hψ_p0 t, hψ_p0 t]
    have hρ_z : IsZonalPeriodic (ρ t) := isZonalPeriodic_iff.mpr fun y ↦ by simp [ρ]
    have hw_z : IsZonalPeriodic (wTilde t) := isZonalPeriodic_of_shift (hshift_w t)
    have hζ_z : IsZonalPeriodic (ζ t) := isZonalPeriodic_of_shift (hshift_z t)
    have hqF_z : IsZonalPeriodic (qF t) := isZonalPeriodic_iff.mpr fun y ↦ by simp [hqF_indep]
    have hqW_z : IsZonalPeriodic (qW t) := by
      refine isZonalPeriodic_of_shift fun r ↦ ?_
      have hw_d : ∀ y, DifferentiableAt ℝ (wTilde t) y := fun y ↦
        ((contDiffAt_slice (t := t) (r := y) hw_cd.contDiffAt).of_le
          (m := 1) le_top).differentiableAt one_ne_zero
      have hζ_d : ∀ y, DifferentiableAt ℝ (ζ t) y := fun y ↦
        ((contDiffAt_slice (t := t) (r := y) hζ_cd.contDiffAt).of_le
          (m := 1) le_top).differentiableAt one_ne_zero
      have hM_d : ∀ y, DifferentiableAt ℝ (fun z ↦ P.sigma ^ 2 * wTilde t z) y := fun y ↦
        (hw_d y).const_mul _
      have hM_s : ∀ y, P.sigma ^ 2 * wTilde t (y + planarBasis 0) = P.sigma ^ 2 * wTilde t y :=
        fun y ↦ by rw [hshift_w t y]
      have hf1 := fderiv_shift hM_s hM_d r
      have hf2 := fderiv_shift (hshift_z t) hζ_d r
      simp only [qW, waveTpv_apply, jacobian2D_eq_partials, partialSpace_def, hf1, hf2]
    exact ⟨hψ_z, hψ0_z, hρ_z, hw_z, hζ_z, isZonalPeriodic_iff.mpr fun y ↦ by
      simp [Q, isZonalPeriodic_iff.mp hqF_z y, isZonalPeriodic_iff.mp hqW_z y]⟩
  have hqF0 : qF 0 0 ≠ 0 := by
    rw [hqF_indep 0 0]
    simp only [PiLp.zero_apply, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) Real.pi_ne_zero
  have hqW0 : qW 0 0 ≠ 0 := by
    have hg_deriv : HasDerivAt g ((1 / (2 * Real.sqrt C)) * (C * (0.4 * Real.pi))) 0 := by
      have hs := (Real.hasDerivAt_sin (2 * Real.pi * (0 : ℝ))).comp (0 : ℝ)
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi))
      have hin := ((hs.const_mul 0.2).const_add 1).const_mul C
      have hne0 : C * (1 + 0.2 * Real.sin (2 * Real.pi * 0)) ≠ 0 :=
        mul_ne_zero (ne_of_gt hC_pos) (by simp)
      have hsq := (Real.hasDerivAt_sqrt hne0).comp (0 : ℝ) hin
      refine (hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [mul_zero, Real.sin_zero, Real.cos_zero]; ring
    have hw0_eq : wTilde 0 = fun y : PlanarVec ↦ g (y 1) * Real.cos (2 * Real.pi * y 0) := by
      funext y
      simp only [hw_eq_g 0 y, θ, mul_zero, add_zero, zero_add]
    have hcos_x : HasFDerivAt (fun y : PlanarVec ↦ Real.cos (2 * Real.pi * y 0))
        (0 : PlanarVec →L[ℝ] ℝ) 0 := by
      have hs := (Real.hasDerivAt_cos (2 * Real.pi * (0 : ℝ))).comp (0 : ℝ)
        (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi))
      have hc := hs.comp_hasFDerivAt (0 : PlanarVec) p₀.hasFDerivAt
      simpa [Function.comp_def, p₀] using hc
    have hg_x : HasFDerivAt (fun y : PlanarVec ↦ g (y 1))
        (((1 / (2 * Real.sqrt C)) * (C * (0.4 * Real.pi))) • p₁) 0 := by
      have hc := hg_deriv.comp_hasFDerivAt (0 : PlanarVec) p₁.hasFDerivAt
      simpa [Function.comp_def, p₁] using hc
    have hw_p1 : partialSpace 1 (wTilde 0) 0 =
        (1 / (2 * Real.sqrt C)) * (C * (0.4 * Real.pi)) := by
      rw [partialSpace_def, hw0_eq, (hg_x.fun_mul hcos_x).fderiv]
      simp [p₁, planarBasis_def]
    have hζ_p1 : partialSpace 1 (ζ 0) 0 = 0 := by
      rw [partialSpace_def, (hζ_x 0 0).fderiv]; simp [p₀, p₁, planarBasis_def]
    have hζ_p0' : partialSpace 0 (ζ 0) 0 = 2 * Real.pi := by
      rw [hζ_p0 0 0]; simp [θ]
    have hw_d0 : DifferentiableAt ℝ (wTilde 0) 0 := by
      rw [hw0_eq]; exact hg_x.differentiableAt.fun_mul hcos_x.differentiableAt
    rw [show qW 0 0 = waveTpv P (wTilde 0) (ζ 0) 0 from rfl, waveTpv_apply,
      jacobian2D_const_mul_left (P.sigma ^ 2) hw_d0, jacobian2D_eq_partials, hζ_p1, hζ_p0',
      hw_p1, mul_zero, zero_sub, mul_neg, neg_ne_zero]
    exact ne_of_gt (mul_pos (sq_pos_of_ne_zero P.hsigma)
      (mul_pos (mul_pos (one_div_pos.mpr (mul_pos two_pos (Real.sqrt_pos.mpr hC_pos)))
        (mul_pos hC_pos (mul_pos (by norm_num) Real.pi_pos))) (mul_pos two_pos Real.pi_pos)))
  have hj0 : jacobian2D (ζ 0) (ψ 0) 0 = 2 * Real.pi ^ 2 := by
    have hζ_p1 : partialSpace 1 (ζ 0) 0 = 0 := by
      rw [partialSpace_def, (hζ_x 0 0).fderiv]; simp [p₀, p₁, planarBasis_def]
    have hζ_p0' : partialSpace 0 (ζ 0) 0 = 2 * Real.pi := by
      rw [hζ_p0 0 0]; simp [θ]
    rw [jacobian2D_eq_partials, hζ_p0', hζ_p1, hψ_p0 0, hψ_p1 0]; simp; ring
  have hptζ0 : partialTime ζ 0 0 = Ω 0 + 2 * Real.pi ^ 2 := by
    rw [partialTime_apply, (hζ_t 0 0).deriv]; simp [θ]
  have hwρ0 : wTilde 0 0 / ρ 0 0 = Ω 0 := by
    have hne : 1 + 0.2 * Real.sin (2 * Real.pi * 0) ≠ 0 := by norm_num
    simp [wTilde, ρ, θ]
  refine ⟨hψ_cd, hρ_cd, hζ_cd, hw_cd, hQ_reg, htpv, hρ_pos,
    fun _ ↦ vanishesOnChannelWalls_iff.mpr fun x ↦ by simp [ψ, Real.sin_pi],
    fun _ ↦ constOnChannelWalls_iff.mpr ⟨fun x ↦ by simp [ρ], fun x ↦ by simp [ρ]⟩,
    hz_all, hqF0, hqW0, hj0, hptζ0, hwρ0⟩

/-! ### Section 1: Counterexample for the Printed Hamiltonian `\eqref{QPV-sys-erg}` -/

/-- Counterexample refuting the printed Hamiltonian `\eqref{QPV-sys-erg}`:
(a) on an explicit $C^\infty$ channel elliptic state, the exact first-variation 4-tuple from
`printedTpvHamiltonian_firstVariation` disagrees with `tpvPaperRhsColumn` on components 2, 3,
and 4 at $r_0 = 0$;
(b) along a smooth elliptic variation family with $(\delta Q, \delta\rho,
\delta(\sigma^2\widetilde{w}), \delta\zeta) = (0, 1, 0, 0)$, the time derivative of
`printedTpvHamiltonian` is $-\sigma^2/2 < 0$ whereas the paired column integral is
$+\sigma^2/2 \ne -\sigma^2/2$, and on a pure-fluid channel state $\psi(x, y) = \sin(\pi y)$,
`printedTpvHamiltonian < 0`; and
(c) on the explicit channel `SatisfiesTpvSystem` witness, `tpvPoissonOpPaper` applied to the exact
variational derivatives of `printedTpvHamiltonian` fails to match $(\partial_t Q, \partial_t\rho,
\partial_t(\sigma^2\widetilde{w}), \partial_t\zeta)$. -/
theorem printedTpvHamiltonian_fails_fsDiag_counterexample (P : ComParams) :
    (let ψ₁ : ℝ → PlanarVec → ℝ := fun _ r ↦ Real.sin (Real.pi * r 1)
    let ρ₁ : ℝ → PlanarVec → ℝ := fun _ _ ↦ 1
    let w₁ : ℝ → PlanarVec → ℝ := fun _ r ↦ 1 + Real.sin (2 * Real.pi * r 0)
    let ζ₁ : ℝ → PlanarVec → ℝ := fun _ r ↦ Real.sin (2 * Real.pi * r 0)
    let Q₁ : ℝ → PlanarVec → ℝ := fun _ r ↦ -Real.pi ^ 2 * Real.sin (Real.pi * r 1)
    let dH₁ : PlanarVec → ℝ × ℝ × ℝ × ℝ := fun r ↦
      (ψ₁ 0 r,
       (1 / 2 : ℝ) * ‖gradient (ψ₁ 0) r‖ ^ 2 -
         P.sigma ^ 2 * w₁ 0 r ^ 2 / (2 * ρ₁ 0 r ^ 2),
       w₁ 0 r / ρ₁ 0 r - jacobian2D (ζ₁ 0) (ψ₁ 0) r,
       jacobian2D (fun y ↦ P.sigma ^ 2 * w₁ 0 y) (ψ₁ 0) r + P.rhoRef * ζ₁ 0 r / P.froude ^ 2)
    ContDiffOn ℝ 3 (Function.uncurry ψ₁) (univ ×ˢ univ) ∧
    ContDiffOn ℝ 2 (Function.uncurry ρ₁) (univ ×ˢ univ) ∧
    ContDiffOn ℝ 2 (Function.uncurry w₁) (univ ×ˢ univ) ∧
    ContDiffOn ℝ 2 (Function.uncurry ζ₁) (univ ×ˢ univ) ∧
    ContDiffOn ℝ 1 (Function.uncurry Q₁) (univ ×ˢ univ) ∧
    (∀ t r, 0 < ρ₁ t r) ∧
    (∀ t, VanishesOnChannelWalls (ψ₁ t) ∧ ConstOnChannelWalls (ρ₁ t) ∧
      IsZonalPeriodic (ψ₁ t) ∧ IsZonalPeriodic (partialSpace 0 (ψ₁ t)) ∧
      IsZonalPeriodic (ρ₁ t) ∧ IsZonalPeriodic (w₁ t) ∧
      IsZonalPeriodic (ζ₁ t) ∧ IsZonalPeriodic (Q₁ t)) ∧
    (∀ t r, divRhoGrad (ρ₁ t) (ψ₁ t) r = Q₁ t r - waveTpv P (w₁ t) (ζ₁ t) r) ∧
    HasDerivAt (fun s ↦ printedTpvHamiltonian P (ψ₁ s) (ρ₁ s) (w₁ s) (ζ₁ s) (Q₁ s))
      (boxIntegral (fun r ↦
        (dH₁ r).1 * partialTime Q₁ 0 r + (dH₁ r).2.1 * partialTime ρ₁ 0 r +
        (dH₁ r).2.2.1 * partialTime (fun s y ↦ P.sigma ^ 2 * w₁ s y) 0 r +
        (dH₁ r).2.2.2 * partialTime ζ₁ 0 r)) 0 ∧
    (dH₁ 0).2.1 ≠ (tpvPaperRhsColumn P (ψ₁ 0) (ρ₁ 0) (w₁ 0) (ζ₁ 0) 0).2.1 ∧
    (dH₁ 0).2.2.1 ≠ (tpvPaperRhsColumn P (ψ₁ 0) (ρ₁ 0) (w₁ 0) (ζ₁ 0) 0).2.2.1 ∧
    (dH₁ 0).2.2.2 ≠ (tpvPaperRhsColumn P (ψ₁ 0) (ρ₁ 0) (w₁ 0) (ζ₁ 0) 0).2.2.2) ∧
    (let I₂ : Set ℝ := Set.Ioo (-1 / 2 : ℝ) (1 / 2)
    let ψ₂ : ℝ → PlanarVec → ℝ := fun _ _ ↦ 0
    let ρ₂ : ℝ → PlanarVec → ℝ := fun t _ ↦ 1 + t
    let w₂ : ℝ → PlanarVec → ℝ := fun _ _ ↦ 1
    let ζ₂ : ℝ → PlanarVec → ℝ := fun _ _ ↦ 0
    let Q₂ : ℝ → PlanarVec → ℝ := fun _ _ ↦ 0
    IsOpen I₂ ∧ (0 : ℝ) ∈ I₂ ∧
    (∀ t ∈ I₂, ∀ r,
      0 < ρ₂ t r ∧ divRhoGrad (ρ₂ t) (ψ₂ t) r = Q₂ t r - waveTpv P (w₂ t) (ζ₂ t) r) ∧
    (∀ r, (partialTime Q₂ 0 r, partialTime ρ₂ 0 r,
        partialTime (fun s y ↦ P.sigma ^ 2 * w₂ s y) 0 r, partialTime ζ₂ 0 r) = (0, 1, 0, 0)) ∧
    HasDerivAt (fun s ↦ printedTpvHamiltonian P (ψ₂ s) (ρ₂ s) (w₂ s) (ζ₂ s) (Q₂ s))
      (-P.sigma ^ 2 / 2) 0 ∧
    -P.sigma ^ 2 / 2 < 0 ∧
    boxIntegral (fun r ↦
      let col := tpvPaperRhsColumn P (ψ₂ 0) (ρ₂ 0) (w₂ 0) (ζ₂ 0) r
      col.1 * partialTime Q₂ 0 r + col.2.1 * partialTime ρ₂ 0 r +
      col.2.2.1 * partialTime (fun s y ↦ P.sigma ^ 2 * w₂ s y) 0 r +
      col.2.2.2 * partialTime ζ₂ 0 r) = P.sigma ^ 2 / 2 ∧
    P.sigma ^ 2 / 2 ≠ -P.sigma ^ 2 / 2) ∧
    (let ψ_pf : PlanarVec → ℝ := fun r ↦ Real.sin (Real.pi * r 1)
    let ρ_pf : PlanarVec → ℝ := fun _ ↦ 1
    let w_pf : PlanarVec → ℝ := fun _ ↦ 0
    let ζ_pf : PlanarVec → ℝ := fun _ ↦ 0
    let Q_pf : PlanarVec → ℝ := fun r ↦ -Real.pi ^ 2 * Real.sin (Real.pi * r 1)
    (∀ r, divRhoGrad ρ_pf ψ_pf r = Q_pf r - waveTpv P w_pf ζ_pf r) ∧
    printedTpvHamiltonian P ψ_pf ρ_pf w_pf ζ_pf Q_pf < 0) ∧
    (let ψ₃ : ℝ → PlanarVec → ℝ := fun _ r ↦ Real.sin (Real.pi * r 1)
    let ρ₃ : ℝ → PlanarVec → ℝ := fun _ r ↦ 1 + 0.2 * Real.sin (2 * Real.pi * r 1)
    let Ω : ℝ → ℝ := fun y ↦
      Real.sqrt (P.rhoRef / (P.sigma ^ 2 * P.froude ^ 2 *
        (1 + 0.2 * Real.sin (2 * Real.pi * y))))
    let θ : ℝ → PlanarVec → ℝ := fun t r ↦
      Ω (r 1) * t + 2 * Real.pi * (r 0 + Real.pi * Real.cos (Real.pi * r 1) * t)
    let ζ₃ : ℝ → PlanarVec → ℝ := fun t r ↦ Real.sin (θ t r)
    let w₃ : ℝ → PlanarVec → ℝ := fun t r ↦
      (1 + 0.2 * Real.sin (2 * Real.pi * r 1)) * Ω (r 1) * Real.cos (θ t r)
    let qF₃ : ℝ → PlanarVec → ℝ := fun t r ↦ fluidTpv (ρ₃ t) (ψ₃ t) r
    let qW₃ : ℝ → PlanarVec → ℝ := fun t r ↦ waveTpv P (w₃ t) (ζ₃ t) r
    let Q₃ : ℝ → PlanarVec → ℝ := fun t r ↦ qF₃ t r + qW₃ t r
    let dH₃ : PlanarVec → ℝ × ℝ × ℝ × ℝ := fun r ↦
      (ψ₃ 0 r,
       (1 / 2 : ℝ) * ‖gradient (ψ₃ 0) r‖ ^ 2 -
         P.sigma ^ 2 * w₃ 0 r ^ 2 / (2 * ρ₃ 0 r ^ 2),
       w₃ 0 r / ρ₃ 0 r - jacobian2D (ζ₃ 0) (ψ₃ 0) r,
       jacobian2D (fun y ↦ P.sigma ^ 2 * w₃ 0 y) (ψ₃ 0) r + P.rhoRef * ζ₃ 0 r / P.froude ^ 2)
    SatisfiesTpvSystem P ψ₃ ρ₃ ζ₃ w₃ qF₃ qW₃ univ ∧
    tpvPoissonOpPaper (Q₃ 0) (ρ₃ 0)
      (fun y ↦ (dH₃ y).1) (fun y ↦ (dH₃ y).2.1)
      (fun y ↦ (dH₃ y).2.2.1) (fun y ↦ (dH₃ y).2.2.2) 0 ≠
      (partialTime Q₃ 0 0, partialTime ρ₃ 0 0,
       partialTime (fun s y ↦ P.sigma ^ 2 * w₃ s y) 0 0, partialTime ζ₃ 0 0)) := by
  let p₀ : PlanarVec →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ : PlanarVec →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp00 : p₀ (planarBasis 0) = 1 := by simp [p₀, planarBasis_def]
  have hp01 : p₀ (planarBasis 1) = 0 := by simp [p₀, planarBasis_def]
  have hp10 : p₁ (planarBasis 0) = 0 := by simp [p₁, planarBasis_def]
  have hp11 : p₁ (planarBasis 1) = 1 := by simp [p₁, planarBasis_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ψ₁ ρ₁ w₁ ζ₁ Q₁ dH₁
    have hψ₁ : ContDiff ℝ ⊤ (Function.uncurry ψ₁) :=
      Real.contDiff_sin.comp (contDiff_const.mul (p₁.contDiff.comp contDiff_snd))
    have hρ₁ : ContDiff ℝ ⊤ (Function.uncurry ρ₁) := contDiff_const
    have hw₁ : ContDiff ℝ ⊤ (Function.uncurry w₁) :=
      contDiff_const.add (Real.contDiff_sin.comp
        (contDiff_const.mul (p₀.contDiff.comp contDiff_snd)))
    have hζ₁ : ContDiff ℝ ⊤ (Function.uncurry ζ₁) :=
      Real.contDiff_sin.comp (contDiff_const.mul (p₀.contDiff.comp contDiff_snd))
    have hQ₁ : ContDiff ℝ ⊤ (Function.uncurry Q₁) :=
      contDiff_const.mul (Real.contDiff_sin.comp
        (contDiff_const.mul (p₁.contDiff.comp contDiff_snd)))
    have hψ₁_p0 : ∀ t r, partialSpace 0 (ψ₁ t) r = 0 := fun t r ↦ by
      rw [partialSpace_def, fderiv_sin_pi_y]; simp
    have hψ₁_p1 : ∀ t r, partialSpace 1 (ψ₁ t) r = Real.pi * Real.cos (Real.pi * r 1) :=
      fun t r ↦ by rw [partialSpace_def, fderiv_sin_pi_y]; simp
    have hζ₁_x : ∀ t r, HasFDerivAt (ζ₁ t)
        ((2 * Real.pi * Real.cos (2 * Real.pi * r 0)) • p₀) r := fun t r ↦ by
      have hs : HasDerivAt (fun z ↦ Real.sin (2 * Real.pi * z))
          (2 * Real.pi * Real.cos (2 * Real.pi * r 0)) (r 0) :=
        ((Real.hasDerivAt_sin (2 * Real.pi * r 0)).comp (r 0)
          (by simpa using (hasDerivAt_id (r 0)).const_mul (2 * Real.pi))).congr_deriv (by ring)
      exact hs.comp_hasFDerivAt r p₀.hasFDerivAt
    have hw₁_x : ∀ t r, HasFDerivAt (w₁ t)
        ((2 * Real.pi * Real.cos (2 * Real.pi * r 0)) • p₀) r := fun t r ↦
      (hζ₁_x t r).const_add 1
    have hell₁ : ∀ t r, divRhoGrad (ρ₁ t) (ψ₁ t) r = Q₁ t r - waveTpv P (w₁ t) (ζ₁ t) r :=
      fun t r ↦ by
        have hw_p1 : partialSpace 1 (w₁ t) r = 0 := by
          rw [partialSpace_def, (hw₁_x t r).fderiv]
          simp only [_root_.smul_apply, smul_eq_mul, hp01, mul_zero]
        have hζ_p1 : partialSpace 1 (ζ₁ t) r = 0 := by
          rw [partialSpace_def, (hζ₁_x t r).fderiv]
          simp only [_root_.smul_apply, smul_eq_mul, hp01, mul_zero]
        have hwT0 : waveTpv P (w₁ t) (ζ₁ t) r = 0 := by
          rw [waveTpv_apply, jacobian2D_const_mul_left _ (hw₁_x t r).differentiableAt,
            jacobian2D_eq_partials, hw_p1, hζ_p1]; ring
        rw [hwT0, sub_zero]
        exact divRhoGrad_one_sin_pi_y r
    have hbc₁ : ∀ t, VanishesOnChannelWalls (ψ₁ t) ∧ ConstOnChannelWalls (ρ₁ t) ∧
        IsZonalPeriodic (ψ₁ t) ∧ IsZonalPeriodic (partialSpace 0 (ψ₁ t)) ∧
        IsZonalPeriodic (ρ₁ t) ∧ IsZonalPeriodic (w₁ t) ∧
        IsZonalPeriodic (ζ₁ t) ∧ IsZonalPeriodic (Q₁ t) := fun t ↦
      ⟨vanishesOnChannelWalls_iff.mpr fun x ↦ by simp [ψ₁, Real.sin_pi],
        constOnChannelWalls_iff.mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩,
        isZonalPeriodic_iff.mpr fun y ↦ by simp [ψ₁],
        isZonalPeriodic_iff.mpr fun y ↦ by rw [hψ₁_p0 t, hψ₁_p0 t],
        isZonalPeriodic_iff.mpr fun y ↦ rfl,
        isZonalPeriodic_iff.mpr fun y ↦ by simp [w₁, Real.sin_two_pi],
        isZonalPeriodic_iff.mpr fun y ↦ by simp [ζ₁, Real.sin_two_pi],
        isZonalPeriodic_iff.mpr fun y ↦ by simp [Q₁]⟩
    have hfv₁ := printedTpvHamiltonian_firstVariation P isOpen_univ (mem_univ (0 : ℝ))
      (hψ₁.of_le (m := 3) le_top).contDiffOn
      (hρ₁.of_le (m := 2) le_top).contDiffOn
      (hw₁.of_le (m := 2) le_top).contDiffOn
      (hζ₁.of_le (m := 2) le_top).contDiffOn
      (hQ₁.of_le (m := 1) le_top).contDiffOn
      (fun _ _ _ ↦ one_ne_zero) (fun t _ r ↦ hell₁ t r)
      (fun t _ ↦ (hbc₁ t).2.2.2.2.1) (fun t _ ↦ (hbc₁ t).2.2.2.1) (fun t _ ↦ (hbc₁ t).2.2.1)
      (fun t _ ↦ (hbc₁ t).2.2.2.2.2.1) (fun t _ ↦ (hbc₁ t).2.2.2.2.2.2.1)
      (Or.inl fun t _ ↦ (hbc₁ t).1)
    have hj_ζψ : jacobian2D (ζ₁ 0) (ψ₁ 0) 0 = 2 * Real.pi ^ 2 := by
      have h0 : partialSpace 0 (ζ₁ 0) 0 = 2 * Real.pi := by
        rw [partialSpace_def, (hζ₁_x 0 0).fderiv]
        simp only [_root_.smul_apply, smul_eq_mul, hp00]
        simp
      have h1 : partialSpace 1 (ζ₁ 0) 0 = 0 := by
        rw [partialSpace_def, (hζ₁_x 0 0).fderiv]
        simp only [_root_.smul_apply, smul_eq_mul, hp01, mul_zero]
      rw [jacobian2D_eq_partials, h0, h1, hψ₁_p0 0, hψ₁_p1 0]
      simp; ring
    have hj_Mψ : jacobian2D (fun y ↦ P.sigma ^ 2 * w₁ 0 y) (ψ₁ 0) 0 =
        2 * P.sigma ^ 2 * Real.pi ^ 2 := by
      have h0 : partialSpace 0 (w₁ 0) 0 = 2 * Real.pi := by
        rw [partialSpace_def, (hw₁_x 0 0).fderiv]
        simp only [_root_.smul_apply, smul_eq_mul, hp00]
        simp
      have h1 : partialSpace 1 (w₁ 0) 0 = 0 := by
        rw [partialSpace_def, (hw₁_x 0 0).fderiv]
        simp only [_root_.smul_apply, smul_eq_mul, hp01, mul_zero]
      rw [jacobian2D_const_mul_left _ (hw₁_x 0 0).differentiableAt, jacobian2D_eq_partials,
        h0, h1, hψ₁_p0 0, hψ₁_p1 0]
      simp; ring
    have hc2 : (dH₁ 0).2.1 ≠ (tpvPaperRhsColumn P (ψ₁ 0) (ρ₁ 0) (w₁ 0) (ζ₁ 0) 0).2.1 := by
      simp only [dH₁, tpvPaperRhsColumn_apply, specificKineticEnergyTpv_apply, w₁, ρ₁,
        PiLp.zero_apply, mul_zero, Real.sin_zero, add_zero, one_pow, mul_one]
      intro h
      have hsq : P.sigma ^ 2 = 0 := by linarith
      exact P.hsigma (sq_eq_zero_iff.mp hsq)
    have hc3 : (dH₁ 0).2.2.1 ≠ (tpvPaperRhsColumn P (ψ₁ 0) (ρ₁ 0) (w₁ 0) (ζ₁ 0) 0).2.2.1 := by
      simp only [dH₁, tpvPaperRhsColumn_apply, hj_ζψ]
      intro h
      have hpi : Real.pi ^ 2 = 0 := by linarith
      exact Real.pi_ne_zero (sq_eq_zero_iff.mp hpi)
    have hc4 : (dH₁ 0).2.2.2 ≠ (tpvPaperRhsColumn P (ψ₁ 0) (ρ₁ 0) (w₁ 0) (ζ₁ 0) 0).2.2.2 := by
      simp only [dH₁, tpvPaperRhsColumn_apply, hj_Mψ]
      intro h
      have hsp : P.sigma ^ 2 * Real.pi ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp hsp with h1 | h2
      · exact P.hsigma (sq_eq_zero_iff.mp h1)
      · exact Real.pi_ne_zero (sq_eq_zero_iff.mp h2)
    refine ⟨(hψ₁.of_le (m := 3) le_top).contDiffOn,
      (hρ₁.of_le (m := 2) le_top).contDiffOn, (hw₁.of_le (m := 2) le_top).contDiffOn,
      (hζ₁.of_le (m := 2) le_top).contDiffOn, (hQ₁.of_le (m := 1) le_top).contDiffOn,
      fun _ _ ↦ zero_lt_one, hbc₁, hell₁, hfv₁, hc2, hc3, hc4⟩
  · intro I₂ ψ₂ ρ₂ w₂ ζ₂ Q₂
    have h0I : (0 : ℝ) ∈ I₂ := ⟨by norm_num, by norm_num⟩
    have hρ_pos : ∀ t ∈ I₂, ∀ r, 0 < ρ₂ t r := fun t ht _ ↦ by
      have ht1 : (-1 / 2 : ℝ) < t := ht.1
      dsimp only [ρ₂]; linarith
    have hell₂ : ∀ t ∈ I₂, ∀ r,
        divRhoGrad (ρ₂ t) (ψ₂ t) r = Q₂ t r - waveTpv P (w₂ t) (ζ₂ t) r :=
      fun t _ r ↦ by
        have hg : (fun y ↦ ρ₂ t y • gradient (ψ₂ t) y) = 0 := by
          funext y; simp [ψ₂]
        simp [divRhoGrad_apply, hg, Q₂, waveTpv_apply, ζ₂]
    have hpt_tuple : ∀ r, (partialTime Q₂ 0 r, partialTime ρ₂ 0 r,
        partialTime (fun s y ↦ P.sigma ^ 2 * w₂ s y) 0 r, partialTime ζ₂ 0 r) = (0, 1, 0, 0) :=
      fun r ↦ by
        have hρ_d : partialTime ρ₂ 0 r = 1 := by
          rw [partialTime_apply]
          exact ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).deriv
        have hQ0 : partialTime Q₂ 0 r = 0 := by simp [partialTime_apply, Q₂]
        have hw0 : partialTime (fun s y ↦ P.sigma ^ 2 * w₂ s y) 0 r = 0 := by
          simp [partialTime_apply, w₂]
        have hζ0 : partialTime ζ₂ 0 r = 0 := by simp [partialTime_apply, ζ₂]
        exact Prod.ext hQ0 (Prod.ext hρ_d (Prod.ext hw0 hζ0))
    have hρ₂_cd : ContDiffOn ℝ 2 (Function.uncurry ρ₂) (I₂ ×ˢ univ) :=
      (contDiffOn_const.add contDiffOn_fst)
    have hfv₂ := printedTpvHamiltonian_firstVariation P isOpen_Ioo h0I
      (contDiffOn_const (c := (0 : ℝ))) hρ₂_cd
      (contDiffOn_const (c := (1 : ℝ))) (contDiffOn_const (c := (0 : ℝ)))
      (contDiffOn_const (c := (0 : ℝ)))
      (fun t ht r ↦ ne_of_gt (hρ_pos t ht r)) hell₂
      (fun _ _ ↦ isZonalPeriodic_iff.mpr fun _ ↦ rfl)
      (fun _ _ ↦ isZonalPeriodic_iff.mpr fun y ↦ by simp [ψ₂])
      (fun _ _ ↦ isZonalPeriodic_iff.mpr fun _ ↦ rfl)
      (fun _ _ ↦ isZonalPeriodic_iff.mpr fun _ ↦ rfl)
      (fun _ _ ↦ isZonalPeriodic_iff.mpr fun _ ↦ rfl)
      (Or.inl fun _ _ ↦ vanishesOnChannelWalls_iff.mpr fun _ ↦ ⟨rfl, rfl⟩)
    have hderiv_eq : boxIntegral (fun r ↦
        ψ₂ 0 r * partialTime Q₂ 0 r +
        ((1 / 2 : ℝ) * ‖gradient (ψ₂ 0) r‖ ^ 2 -
          P.sigma ^ 2 * w₂ 0 r ^ 2 / (2 * ρ₂ 0 r ^ 2)) * partialTime ρ₂ 0 r +
        (w₂ 0 r / ρ₂ 0 r - jacobian2D (ζ₂ 0) (ψ₂ 0) r) *
          partialTime (fun s y ↦ P.sigma ^ 2 * w₂ s y) 0 r +
        (jacobian2D (fun y ↦ P.sigma ^ 2 * w₂ 0 y) (ψ₂ 0) r +
          P.rhoRef * ζ₂ 0 r / P.froude ^ 2) * partialTime ζ₂ 0 r) = -P.sigma ^ 2 / 2 := by
      have hcongr : (fun r ↦
          ψ₂ 0 r * partialTime Q₂ 0 r +
          ((1 / 2 : ℝ) * ‖gradient (ψ₂ 0) r‖ ^ 2 -
            P.sigma ^ 2 * w₂ 0 r ^ 2 / (2 * ρ₂ 0 r ^ 2)) * partialTime ρ₂ 0 r +
          (w₂ 0 r / ρ₂ 0 r - jacobian2D (ζ₂ 0) (ψ₂ 0) r) *
            partialTime (fun s y ↦ P.sigma ^ 2 * w₂ s y) 0 r +
          (jacobian2D (fun y ↦ P.sigma ^ 2 * w₂ 0 y) (ψ₂ 0) r +
            P.rhoRef * ζ₂ 0 r / P.froude ^ 2) * partialTime ζ₂ 0 r) =
          fun _ ↦ -P.sigma ^ 2 / 2 := by
        funext r
        have hpt := hpt_tuple r
        have hQ0 : partialTime Q₂ 0 r = 0 := congrArg Prod.fst hpt
        have hρ0 : partialTime ρ₂ 0 r = 1 := congrArg (fun x ↦ x.2.1) hpt
        have hw0 : partialTime (fun s y ↦ P.sigma ^ 2 * w₂ s y) 0 r = 0 :=
          congrArg (fun x ↦ x.2.2.1) hpt
        have hζ0 : partialTime ζ₂ 0 r = 0 := congrArg (fun x ↦ x.2.2.2) hpt
        have hg0 : gradient (ψ₂ 0) r = 0 := by
          rw [show ψ₂ 0 = Function.const _ 0 from rfl, gradient_const]
        simp only [hQ0, hρ0, hw0, hζ0, ψ₂, ρ₂, w₂, hg0, norm_zero, zero_pow two_ne_zero]
        ring
      rw [boxIntegral_congr (fun r ↦ congrFun hcongr r), boxIntegral_const_eq]
    have hrhs_eq : boxIntegral (fun r ↦
        let col := tpvPaperRhsColumn P (ψ₂ 0) (ρ₂ 0) (w₂ 0) (ζ₂ 0) r
        col.1 * partialTime Q₂ 0 r + col.2.1 * partialTime ρ₂ 0 r +
        col.2.2.1 * partialTime (fun s y ↦ P.sigma ^ 2 * w₂ s y) 0 r +
        col.2.2.2 * partialTime ζ₂ 0 r) = P.sigma ^ 2 / 2 := by
      have hcongr : (fun r ↦
          let col := tpvPaperRhsColumn P (ψ₂ 0) (ρ₂ 0) (w₂ 0) (ζ₂ 0) r
          col.1 * partialTime Q₂ 0 r + col.2.1 * partialTime ρ₂ 0 r +
          col.2.2.1 * partialTime (fun s y ↦ P.sigma ^ 2 * w₂ s y) 0 r +
          col.2.2.2 * partialTime ζ₂ 0 r) = fun _ ↦ P.sigma ^ 2 / 2 := by
        funext r
        have hpt := hpt_tuple r
        have hQ0 : partialTime Q₂ 0 r = 0 := congrArg Prod.fst hpt
        have hρ0 : partialTime ρ₂ 0 r = 1 := congrArg (fun x ↦ x.2.1) hpt
        have hw0 : partialTime (fun s y ↦ P.sigma ^ 2 * w₂ s y) 0 r = 0 :=
          congrArg (fun x ↦ x.2.2.1) hpt
        have hζ0 : partialTime ζ₂ 0 r = 0 := congrArg (fun x ↦ x.2.2.2) hpt
        have hg0 : gradient (ψ₂ 0) r = 0 := by
          rw [show ψ₂ 0 = Function.const _ 0 from rfl, gradient_const]
        simp only [tpvPaperRhsColumn_apply, specificKineticEnergyTpv_apply, hQ0, hρ0, hw0, hζ0,
          ψ₂, ρ₂, w₂, hg0, norm_zero, zero_pow two_ne_zero]
        ring
      rw [boxIntegral_congr (fun r ↦ congrFun hcongr r), boxIntegral_const_eq]
    have hsig_pos : 0 < P.sigma ^ 2 := sq_pos_of_ne_zero P.hsigma
    exact ⟨isOpen_Ioo, h0I, fun t ht r ↦ ⟨hρ_pos t ht r, hell₂ t ht r⟩, hpt_tuple,
      hfv₂.congr_deriv hderiv_eq, by linarith, hrhs_eq, by linarith⟩
  · intro ψ_pf ρ_pf w_pf ζ_pf Q_pf
    have hψ_cd : ContDiff ℝ 2 ψ_pf :=
      (Real.contDiff_sin.comp (contDiff_const.mul p₁.contDiff) : ContDiff ℝ ⊤ _).of_le le_top
    have hell_pf : ∀ r, divRhoGrad ρ_pf ψ_pf r = Q_pf r - waveTpv P w_pf ζ_pf r := fun r ↦ by
      have hwT0 : waveTpv P w_pf ζ_pf r = 0 := by simp [waveTpv_apply, ζ_pf]
      rw [hwT0, sub_zero]
      exact divRhoGrad_one_sin_pi_y r
    have hneg := printedTpvHamiltonian_neg_kinetic_energy P (contDiff_const) hψ_cd
      continuous_const continuous_const (fun _ ↦ one_ne_zero) hell_pf
      (isZonalPeriodic_iff.mpr fun _ ↦ rfl)
      (isZonalPeriodic_iff.mpr fun y ↦ by
        dsimp only [ψ_pf]
        rw [partialSpace_def, partialSpace_def, fderiv_sin_pi_y, fderiv_sin_pi_y]; simp)
      (isZonalPeriodic_iff.mpr fun _ ↦ rfl)
      (Or.inl (vanishesOnChannelWalls_iff.mpr fun _ ↦ by simp [ψ_pf, Real.sin_pi]))
    have hkin_eq : printedTpvHamiltonian P ψ_pf ρ_pf w_pf ζ_pf Q_pf =
        -boxIntegral (fun r ↦ (1 / 2 : ℝ) * ‖gradient ψ_pf r‖ ^ 2) := by
      rw [hneg, ← boxIntegral_neg]
      exact boxIntegral_congr fun r ↦ by simp
    have hpos : 0 < boxIntegral (fun r ↦ (1 / 2 : ℝ) * ‖gradient ψ_pf r‖ ^ 2) := by
      refine boxIntegral_pos_of_nonneg_of_pos
        (continuous_const.mul ((hψ_cd.continuous_gradient (by norm_num)).norm.pow 2))
        (fun r ↦ mul_nonneg (by norm_num) (sq_nonneg _))
        (⟨le_rfl, zero_le_one⟩) (⟨le_rfl, zero_le_one⟩) ?_
      have h0 : gradient ψ_pf (WithLp.toLp 2 ![0, 0]) = Real.pi • planarBasis 1 := by
        simpa [ψ_pf] using gradient_sin_pi_y (WithLp.toLp 2 ![0, 0])
      have hpb : ‖planarBasis 1‖ = 1 := by simp [planarBasis_def]
      rw [h0, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hpb, one_pow, mul_one]
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero Real.pi_ne_zero)
    exact ⟨hell_pf, by linarith⟩
  · intro ψ₃ ρ₃ Ω θ ζ₃ w₃ qF₃ qW₃ Q₃ dH₃
    obtain ⟨_, _, _, _, _, htpv, _, _, _, _, _, _, hj0, hptζ0, hwρ0⟩ := channelWitness_core P
    refine ⟨htpv, fun heq ↦ ?_⟩
    have h4 := congrArg (fun x ↦ x.2.2.2) heq
    simp only [tpvPoissonOpPaper_apply, dH₃] at h4
    rw [hwρ0, hj0, hptζ0] at h4
    have hpi : Real.pi ^ 2 = 0 := by linarith
    exact Real.pi_ne_zero (sq_eq_zero_iff.mp hpi)

/-! ### Section 2: Repaired Energy Hamiltonian, Legendre Transform, and Conservation -/

/-- Repaired energy Hamiltonian for the TPV–wave system (`\eqref{QPV-sys-erg}` with `-1/2` on
the stream-function term):
$h(Q, \rho, \widetilde{w}, \zeta) = \int_{[0, 1]^2} \Big(-\frac{1}{2}(Q -
J(\sigma^2 \widetilde{w}, \zeta))\psi + \Big(\frac{\sigma^2 \widetilde{w}^2}{2\rho^2} +
\frac{\rho_{\mathrm{ref}}}{\rho} \frac{\zeta^2}{2 Fr^2}\Big)\rho\Big)\,d^2 r$. -/
def repairedTpvHamiltonian (P : ComParams) (ψ ρ wTilde ζ Q : PlanarVec → ℝ) : ℝ :=
  boxIntegral (fun r ↦
    -(1 / 2 : ℝ) * (Q r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r) * ψ r +
      ((P.sigma ^ 2 * wTilde r ^ 2 / (2 * ρ r ^ 2) +
        (P.rhoRef / ρ r) * (ζ r ^ 2 / (2 * P.froude ^ 2))) * ρ r))

lemma repairedTpvHamiltonian_def (P : ComParams) (ψ ρ wTilde ζ Q : PlanarVec → ℝ) :
    repairedTpvHamiltonian P ψ ρ wTilde ζ Q = boxIntegral (fun r ↦
      -(1 / 2 : ℝ) * (Q r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r) * ψ r +
        ((P.sigma ^ 2 * wTilde r ^ 2 / (2 * ρ r ^ 2) +
          (P.rhoRef / ρ r) * (ζ r ^ 2 / (2 * P.froude ^ 2))) * ρ r)) := (rfl)

@[simp, grind =] lemma repairedTpvHamiltonian_apply (P : ComParams)
    (ψ ρ wTilde ζ Q : PlanarVec → ℝ) :
    repairedTpvHamiltonian P ψ ρ wTilde ζ Q = boxIntegral (fun r ↦
      -(1 / 2 : ℝ) * (Q r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r) * ψ r +
        ((P.sigma ^ 2 * wTilde r ^ 2 / (2 * ρ r ^ 2) +
          (P.rhoRef / ρ r) * (ζ r ^ 2 / (2 * P.froude ^ 2))) * ρ r)) := (rfl)

private lemma boxIntegral_neg_half_fluidEnergy_eq (P : ComParams)
    {ψ ρ wTilde ζ Q : PlanarVec → ℝ} (hρ : ContDiff ℝ 1 ρ) (hψ : ContDiff ℝ 2 ψ)
    (hell : ∀ r, divRhoGrad ρ ψ r = Q r - waveTpv P wTilde ζ r)
    (hz_ρ : IsZonalPeriodic ρ) (hz_ψ0 : IsZonalPeriodic (partialSpace 0 ψ))
    (hz_ψ : IsZonalPeriodic ψ)
    (hbc : VanishesOnChannelWalls ψ ∨
      (IsMeridionalPeriodic ρ ∧ IsMeridionalPeriodic (partialSpace 1 ψ) ∧
        IsMeridionalPeriodic ψ)) :
    boxIntegral (fun r ↦ -(1 / 2 : ℝ) *
        (Q r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r) * ψ r) =
      boxIntegral (fun r ↦ (1 / 2 : ℝ) * ρ r * ‖gradient ψ r‖ ^ 2) := by
  have h1 := boxIntegral_half_fluidEnergy_eq P hρ hψ hell hz_ρ hz_ψ0 hz_ψ hbc
  have heq1 : (fun r ↦ -(1 / 2 : ℝ) *
      (Q r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r) * ψ r) =
      fun r ↦ -((1 / 2 : ℝ) * (Q r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r) * ψ r) :=
    funext fun r ↦ by ring
  have heq2 : (fun r ↦ (1 / 2 : ℝ) * ρ r * ‖gradient ψ r‖ ^ 2) =
      fun r ↦ -(-(1 / 2 : ℝ) * ρ r * ‖gradient ψ r‖ ^ 2) := funext fun r ↦ by ring
  rw [heq1, boxIntegral_neg, h1, ← boxIntegral_neg, ← heq2]

/-- Under $\nabla \cdot (\rho \nabla \psi) = Q - J(\sigma^2 \widetilde{w}, \zeta)$ and the
channel or biperiodic boundary conditions, `repairedTpvHamiltonian` equals the total positive
fluid kinetic + wave kinetic + wave potential energy. -/
theorem repairedTpvHamiltonian_eq_totalEnergy (P : ComParams)
    {ψ ρ wTilde ζ Q : PlanarVec → ℝ} (hρ : ContDiff ℝ 1 ρ) (hψ : ContDiff ℝ 2 ψ)
    (hw : Continuous wTilde) (hζ : Continuous ζ) (hρ_ne : ∀ r, ρ r ≠ 0)
    (hell : ∀ r, divRhoGrad ρ ψ r = Q r - waveTpv P wTilde ζ r)
    (hz_ρ : IsZonalPeriodic ρ) (hz_ψ0 : IsZonalPeriodic (partialSpace 0 ψ))
    (hz_ψ : IsZonalPeriodic ψ)
    (hbc : VanishesOnChannelWalls ψ ∨
      (IsMeridionalPeriodic ρ ∧ IsMeridionalPeriodic (partialSpace 1 ψ) ∧
        IsMeridionalPeriodic ψ)) :
    repairedTpvHamiltonian P ψ ρ wTilde ζ Q =
      boxIntegral (fun r ↦
        (1 / 2 : ℝ) * ρ r * ‖gradient ψ r‖ ^ 2 +
          P.sigma ^ 2 * wTilde r ^ 2 / (2 * ρ r) + P.rhoRef * ζ r ^ 2 / (2 * P.froude ^ 2)) := by
  have h1 := boxIntegral_neg_half_fluidEnergy_eq P hρ hψ hell hz_ρ hz_ψ0 hz_ψ hbc
  have h2 := potTerm_simpl_eq P wTilde ζ ρ hρ_ne
  have hc1 : Continuous (fun r ↦ -(1 / 2 : ℝ) *
      (Q r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r) * ψ r) := by
    rw [show (fun r ↦ -(1 / 2 : ℝ) * (Q r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r) *
        ψ r) = fun r ↦ -((1 / 2 : ℝ) * (Q r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r) *
        ψ r) from funext fun r ↦ by ring]
    exact (continuous_halfFluidTerm P hρ hψ hell).neg
  have hkin_c : Continuous (fun r ↦ (1 / 2 : ℝ) * ρ r * ‖gradient ψ r‖ ^ 2) :=
    (continuous_const.mul hρ.continuous).mul ((hψ.continuous_gradient (by norm_num)).norm.pow 2)
  have hpot_c := continuous_wavePotEnergy P hρ.continuous hw hζ hρ_ne
  rw [repairedTpvHamiltonian_apply, boxIntegral_add hc1 (by simpa [h2] using hpot_c), h1, h2,
    show (fun r ↦ (1 / 2 : ℝ) * ρ r * ‖gradient ψ r‖ ^ 2 + P.sigma ^ 2 * wTilde r ^ 2 /
        (2 * ρ r) + P.rhoRef * ζ r ^ 2 / (2 * P.froude ^ 2)) =
      fun r ↦ (1 / 2 : ℝ) * ρ r * ‖gradient ψ r‖ ^ 2 +
        (P.sigma ^ 2 * wTilde r ^ 2 / (2 * ρ r) + P.rhoRef * ζ r ^ 2 / (2 * P.froude ^ 2)) from
      funext fun _ ↦ by ring, boxIntegral_add hkin_c hpot_c]

/-- Nonnegativity of `repairedTpvHamiltonian` whenever $0 < \rho$ on $[0, 1]^2$, the elliptic
relation $\nabla \cdot (\rho \nabla \psi) = Q - Q_W$ holds, and the boundary conditions hold. -/
theorem repairedTpvHamiltonian_nonneg (P : ComParams)
    {ψ ρ wTilde ζ Q : PlanarVec → ℝ} (hρ : ContDiff ℝ 1 ρ) (hψ : ContDiff ℝ 2 ψ)
    (hw : Continuous wTilde) (hζ : Continuous ζ)
    (hρ_pos : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, 0 < ρ (WithLp.toLp 2 ![x, y]))
    (hell : ∀ r, divRhoGrad ρ ψ r = Q r - waveTpv P wTilde ζ r)
    (hz_ρ : IsZonalPeriodic ρ) (hz_ψ0 : IsZonalPeriodic (partialSpace 0 ψ))
    (hz_ψ : IsZonalPeriodic ψ)
    (hbc : VanishesOnChannelWalls ψ ∨
      (IsMeridionalPeriodic ρ ∧ IsMeridionalPeriodic (partialSpace 1 ψ) ∧
        IsMeridionalPeriodic ψ)) :
    0 ≤ repairedTpvHamiltonian P ψ ρ wTilde ζ Q := by
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hK_cp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hcont_K : ContinuousOn (fun q : ℝ × ℝ ↦ ρ (WithLp.toLp 2 ![q.1, q.2])) K := by
    have hmap : Continuous (fun q : ℝ × ℝ ↦ WithLp.toLp 2 ![q.1, q.2]) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
        (continuous_iff_continuousAt.mpr fun _ ↦
          continuous_pi (fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
            |>.continuousAt)
    exact (hρ.continuous.comp hmap).continuousOn
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hK_cp.exists_isMinOn hK_ne hcont_K
  let m : ℝ := ρ (WithLp.toLp 2 ![q₀.1, q₀.2])
  have hm_pos : 0 < m := hρ_pos q₀.1 hq₀_mem.1 q₀.2 hq₀_mem.2
  let ρPos : PlanarVec → ℝ := fun r ↦ max (ρ r) m
  have hρPos_pos : ∀ r, 0 < ρPos r := fun r ↦ lt_of_lt_of_le hm_pos (le_max_right _ _)
  have hρPos_ne : ∀ r, ρPos r ≠ 0 := fun r ↦ ne_of_gt (hρPos_pos r)
  have hρPos_eq : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ρPos (WithLp.toLp 2 ![x, y]) = ρ (WithLp.toLp 2 ![x, y]) := fun x hx y hy ↦
    max_eq_left (hq₀_min (show (x, y) ∈ K from ⟨hx, hy⟩))
  have h1 := boxIntegral_neg_half_fluidEnergy_eq P hρ hψ hell hz_ρ hz_ψ0 hz_ψ hbc
  have hc1 : Continuous (fun r ↦ -(1 / 2 : ℝ) *
      (Q r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r) * ψ r) := by
    rw [show (fun r ↦ -(1 / 2 : ℝ) * (Q r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r) *
        ψ r) = fun r ↦ -((1 / 2 : ℝ) * (Q r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r) *
        ψ r) from funext fun r ↦ by ring]
    exact (continuous_halfFluidTerm P hρ hψ hell).neg
  have hpot_c := continuous_wavePotEnergy P (hρ.continuous.max continuous_const) hw hζ hρPos_ne
  have hcongr : repairedTpvHamiltonian P ψ ρ wTilde ζ Q =
      boxIntegral (fun r ↦ -(1 / 2 : ℝ) *
        (Q r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde y) ζ r) * ψ r +
        (P.sigma ^ 2 * wTilde r ^ 2 / (2 * ρPos r) +
          P.rhoRef * ζ r ^ 2 / (2 * P.froude ^ 2))) := by
    rw [repairedTpvHamiltonian_apply]
    refine boxIntegral_congr_Icc fun x hx y hy ↦ ?_
    have hρeq := hρPos_eq x hx y hy
    have hne : ρ (WithLp.toLp 2 ![x, y]) ≠ 0 := ne_of_gt (hρ_pos x hx y hy)
    rw [hρeq]; field_simp [hne]
  rw [hcongr, boxIntegral_add hc1 hpot_c, h1]
  have hnn1 : 0 ≤ boxIntegral (fun r ↦ (1 / 2 : ℝ) * ρ r * ‖gradient ψ r‖ ^ 2) :=
    boxIntegral_nonneg fun x hx y hy ↦
      mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (hρ_pos x hx y hy))) (sq_nonneg _)
  have hnn2 : 0 ≤ boxIntegral (fun r ↦
      P.sigma ^ 2 * wTilde r ^ 2 / (2 * ρPos r) + P.rhoRef * ζ r ^ 2 / (2 * P.froude ^ 2)) :=
    boxIntegral_nonneg fun x _ y _ ↦ add_nonneg
      (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg zero_le_two (le_of_lt (hρPos_pos _))))
      (div_nonneg (mul_nonneg (le_of_lt P.hrhoRef) (sq_nonneg _))
        (mul_nonneg zero_le_two (sq_nonneg _)))
  exact add_nonneg hnn1 hnn2

/-- Legendre-transform identities for `repairedTpvHamiltonian`: under $\widetilde{w} =
\rho\widehat{w}$ and $\mathbf{v} = \nabla^\perp \psi$, `repairedTpvHamiltonian` equals both
(1) the Lagrangian Legendre transform in $(\mathbf{v}, \widehat{w})$ and (2) the Eulerian
momentum-map Legendre transform with total momentum density $\rho\mathbf{v} + \sigma^2
\widetilde{w}\nabla\zeta$ when $\partial_t\zeta + J(\psi, \zeta) = \widehat{w}$. -/
theorem repairedTpvHamiltonian_legendreTransform (P : ComParams)
    {ψ ρ wHat wTilde ζ Q dtZeta : PlanarVec → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hψ : ContDiff ℝ 2 ψ) (hw : Continuous wTilde) (hζ : Continuous ζ)
    (hρ_ne : ∀ r, ρ r ≠ 0) (hell : ∀ r, divRhoGrad ρ ψ r = Q r - waveTpv P wTilde ζ r)
    (hz_ρ : IsZonalPeriodic ρ) (hz_ψ0 : IsZonalPeriodic (partialSpace 0 ψ))
    (hz_ψ : IsZonalPeriodic ψ)
    (hbc : VanishesOnChannelWalls ψ ∨
      (IsMeridionalPeriodic ρ ∧ IsMeridionalPeriodic (partialSpace 1 ψ) ∧
        IsMeridionalPeriodic ψ))
    (hwTilde : ∀ r, wTilde r = ρ r * wHat r)
    (hdtZeta : ∀ r, dtZeta r + jacobian2D ψ ζ r = wHat r) :
    let v : PlanarVec → PlanarVec := perpGrad2D ψ
    repairedTpvHamiltonian P ψ ρ wTilde ζ Q =
      boxIntegral (fun r ↦
        ρ r * ⟪v r, v r⟫_ℝ + P.sigma ^ 2 * wTilde r * wHat r -
          ((1 / 2 : ℝ) * ρ r * ‖v r‖ ^ 2 + (P.sigma ^ 2 / 2) * ρ r * wHat r ^ 2 -
            P.rhoRef * ζ r ^ 2 / (2 * P.froude ^ 2))) ∧
    repairedTpvHamiltonian P ψ ρ wTilde ζ Q =
      boxIntegral (fun r ↦
        ⟪ρ r • v r + (P.sigma ^ 2 * wTilde r) • gradient ζ r, v r⟫_ℝ +
          P.sigma ^ 2 * wTilde r * dtZeta r -
          ((1 / 2 : ℝ) * ρ r * ‖v r‖ ^ 2 + (P.sigma ^ 2 / 2) * ρ r * wHat r ^ 2 -
            P.rhoRef * ζ r ^ 2 / (2 * P.froude ^ 2))) := by
  intro v
  have hE := repairedTpvHamiltonian_eq_totalEnergy P hρ hψ hw hζ hρ_ne hell hz_ρ hz_ψ0 hz_ψ hbc
  have hv_norm : ∀ r, ‖v r‖ = ‖gradient ψ r‖ := fun r ↦ by
    simp only [v, perpGrad2D_def, LinearIsometryEquiv.norm_map]
  have hv_inner : ∀ r, ⟪v r, v r⟫_ℝ = ‖gradient ψ r‖ ^ 2 := fun r ↦ by
    rw [real_inner_self_eq_norm_sq, hv_norm r]
  refine ⟨?_, ?_⟩
  · rw [hE]
    refine boxIntegral_congr fun r ↦ ?_
    rw [hv_inner r, hv_norm r, hwTilde r]
    field_simp [hρ_ne r]; ring
  · rw [hE]
    refine boxIntegral_congr fun r ↦ ?_
    have hinner : ⟪ρ r • v r + (P.sigma ^ 2 * wTilde r) • gradient ζ r, v r⟫_ℝ =
        ρ r * ‖gradient ψ r‖ ^ 2 + P.sigma ^ 2 * wTilde r * jacobian2D ψ ζ r := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hv_inner r,
        real_inner_comm _ _]
      simp [v, jacobian2D_apply]
    have hdt : dtZeta r = wHat r - jacobian2D ψ ζ r := eq_sub_of_add_eq (hdtZeta r)
    rw [hinner, hdt, hv_norm r, hwTilde r]
    field_simp [hρ_ne r]; ring

/-- Exact first variation of `repairedTpvHamiltonian`: along any smooth elliptic variation family
solving $\nabla \cdot (\rho_\varepsilon \nabla \psi_\varepsilon) = Q_\varepsilon -
J(\sigma^2 \widetilde{w}_\varepsilon, \zeta_\varepsilon)$, the variational derivatives are
$(-\psi, -\frac{1}{2}|\nabla\psi|^2 - \frac{\sigma^2\widetilde{w}^2}{2\rho^2},
\frac{\widetilde{w}}{\rho} + J(\zeta, \psi), -J(\sigma^2\widetilde{w}, \psi) +
\frac{\rho_{\mathrm{ref}}\zeta}{Fr^2})$. -/
theorem repairedTpvHamiltonian_firstVariation (P : ComParams)
    {ψ ρ wTilde ζ Q : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t₀ : ℝ} (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hψ_reg : ContDiffOn ℝ 3 (Function.uncurry ψ) (I ×ˢ univ))
    (hρ_reg : ContDiffOn ℝ 2 (Function.uncurry ρ) (I ×ˢ univ))
    (hw_reg : ContDiffOn ℝ 2 (Function.uncurry wTilde) (I ×ˢ univ))
    (hζ_reg : ContDiffOn ℝ 2 (Function.uncurry ζ) (I ×ˢ univ))
    (hQ_reg : ContDiffOn ℝ 1 (Function.uncurry Q) (I ×ˢ univ))
    (hρ_ne : ∀ s ∈ I, ∀ r, ρ s r ≠ 0)
    (hell : ∀ s ∈ I, ∀ r, divRhoGrad (ρ s) (ψ s) r = Q s r - waveTpv P (wTilde s) (ζ s) r)
    (hz_ρ : ∀ s ∈ I, IsZonalPeriodic (ρ s))
    (hz_ψ0 : ∀ s ∈ I, IsZonalPeriodic (partialSpace 0 (ψ s)))
    (hz_ψ : ∀ s ∈ I, IsZonalPeriodic (ψ s))
    (hz_w : ∀ s ∈ I, IsZonalPeriodic (wTilde s))
    (hz_ζ : ∀ s ∈ I, IsZonalPeriodic (ζ s))
    (hbc : (∀ s ∈ I, VanishesOnChannelWalls (ψ s)) ∨
      (∀ s ∈ I, IsMeridionalPeriodic (ρ s) ∧ IsMeridionalPeriodic (partialSpace 1 (ψ s)) ∧
        IsMeridionalPeriodic (ψ s) ∧ IsMeridionalPeriodic (wTilde s) ∧
        IsMeridionalPeriodic (ζ s))) :
    HasDerivAt (fun s ↦ repairedTpvHamiltonian P (ψ s) (ρ s) (wTilde s) (ζ s) (Q s))
      (boxIntegral (fun r ↦
        -ψ t₀ r * partialTime Q t₀ r +
        (-(1 / 2 : ℝ) * ‖gradient (ψ t₀) r‖ ^ 2 -
          P.sigma ^ 2 * wTilde t₀ r ^ 2 / (2 * ρ t₀ r ^ 2)) * partialTime ρ t₀ r +
        (wTilde t₀ r / ρ t₀ r + jacobian2D (ζ t₀) (ψ t₀) r) *
          partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t₀ r +
        (-jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde t₀ y) (ψ t₀) r +
          P.rhoRef * ζ t₀ r / P.froude ^ 2) * partialTime ζ t₀ r)) t₀ := by
  have hM_reg : ContDiffOn ℝ 2
      (Function.uncurry (fun s y ↦ P.sigma ^ 2 * wTilde s y)) (I ×ˢ univ) :=
    (contDiffOn_const (c := P.sigma ^ 2)).mul hw_reg
  have hf := (boxIntegral_half_fluidEnergy_hasDerivAt P hI ht₀ hψ_reg hρ_reg hw_reg hζ_reg hQ_reg
    hell hz_ρ hz_ψ0 hz_ψ hz_w hz_ζ hbc).neg
  have hv := boxIntegral_wavePotEnergy_hasDerivAt P hI ht₀ hρ_reg hw_reg hζ_reg hρ_ne
  have h_eq : (fun s ↦ repairedTpvHamiltonian P (ψ s) (ρ s) (wTilde s) (ζ s) (Q s)) =ᶠ[𝓝 t₀]
      fun s ↦ -boxIntegral (fun r ↦ (1 / 2 : ℝ) *
        (Q s r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde s y) (ζ s) r) * ψ s r) +
      boxIntegral (fun r ↦ P.sigma ^ 2 * wTilde s r ^ 2 / (2 * ρ s r) +
        P.rhoRef * ζ s r ^ 2 / (2 * P.froude ^ 2)) :=
    Filter.eventually_of_mem (hI.mem_nhds ht₀) fun s hs ↦ by
      have hρs := (contDiff_slice_hc (m := 2) hI hs hρ_reg).of_le one_le_two
      have hψs := (contDiff_slice_hc (m := 3) hI hs hψ_reg).of_le
        (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
      have hws := (contDiff_slice_hc (m := 2) hI hs hw_reg).of_le one_le_two
      have hζs := (contDiff_slice_hc (m := 2) hI hs hζ_reg).of_le one_le_two
      have hc1 : Continuous (fun r ↦ -(1 / 2 : ℝ) *
          (Q s r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde s y) (ζ s) r) * ψ s r) := by
        rw [show (fun r ↦ -(1 / 2 : ℝ) * (Q s r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde s y)
            (ζ s) r) * ψ s r) = fun r ↦ -((1 / 2 : ℝ) * (Q s r -
            jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde s y) (ζ s) r) * ψ s r) from
          funext fun r ↦ by ring]
        exact (continuous_halfFluidTerm P hρs hψs (hell s hs)).neg
      have h2 := potTerm_simpl_eq P (wTilde s) (ζ s) (ρ s) (hρ_ne s hs)
      have hc2 := continuous_wavePotEnergy P hρs.continuous hws.continuous hζs.continuous
        (hρ_ne s hs)
      dsimp only
      rw [repairedTpvHamiltonian_apply, boxIntegral_add hc1 (by simpa [h2] using hc2), h2,
        show (fun r ↦ -(1 / 2 : ℝ) * (Q s r - jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde s y)
          (ζ s) r) * ψ s r) = fun r ↦ -((1 / 2 : ℝ) * (Q s r -
          jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde s y) (ζ s) r) * ψ s r) from
          funext fun r ↦ by ring, boxIntegral_neg]
  have hρ_cd := (contDiff_slice_hc (m := 2) hI ht₀ hρ_reg).of_le one_le_two
  have hψ_cd := (contDiff_slice_hc (m := 3) hI ht₀ hψ_reg).of_le
    (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hw_cd := (contDiff_slice_hc (m := 2) hI ht₀ hw_reg).of_le one_le_two
  have hζ_cd := (contDiff_slice_hc (m := 2) hI ht₀ hζ_reg).of_le one_le_two
  have hδρ_c := (contDiff_partialTime_hc hI ht₀ hρ_reg).continuous
  have hδM_c := (contDiff_partialTime_hc (m := 1) hI ht₀ hM_reg).continuous
  have hδζ_c := (contDiff_partialTime_hc hI ht₀ hζ_reg).continuous
  have hδQ_c := (contDiff_partialTime_hc (m := 0) hI ht₀ hQ_reg).continuous
  have hcA : Continuous (fun r ↦ ψ t₀ r * partialTime Q t₀ r +
      ((1 / 2 : ℝ) * ‖gradient (ψ t₀) r‖ ^ 2) * partialTime ρ t₀ r -
      jacobian2D (ζ t₀) (ψ t₀) r * partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t₀ r +
      jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde t₀ y) (ψ t₀) r * partialTime ζ t₀ r) :=
    (((hψ_cd.continuous.mul hδQ_c).add
      ((continuous_const.mul ((hψ_cd.continuous_gradient (by norm_num)).norm.pow 2)).mul
        hδρ_c)).sub
      ((continuous_jacobian2D_hc hζ_cd (hψ_cd.of_le one_le_two)).mul hδM_c)).add
      ((continuous_jacobian2D_hc (contDiff_const.mul hw_cd)
        (hψ_cd.of_le one_le_two)).mul hδζ_c)
  have hcB : Continuous (fun r ↦
      -(P.sigma ^ 2 * wTilde t₀ r ^ 2 / (2 * ρ t₀ r ^ 2)) * partialTime ρ t₀ r +
      (wTilde t₀ r / ρ t₀ r) * partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t₀ r +
      (P.rhoRef * ζ t₀ r / P.froude ^ 2) * partialTime ζ t₀ r) :=
    ((((continuous_const.mul (hw_cd.continuous.pow 2)).div
        (continuous_const.mul (hρ_cd.continuous.pow 2))
        fun r ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hρ_ne t₀ ht₀ r))).neg.mul hδρ_c).add
      ((hw_cd.continuous.div hρ_cd.continuous (hρ_ne t₀ ht₀)).mul hδM_c)).add
      (((continuous_const.mul hζ_cd.continuous).div_const _).mul hδζ_c)
  have hneg : -(boxIntegral (fun r ↦ ψ t₀ r * partialTime Q t₀ r +
      ((1 / 2 : ℝ) * ‖gradient (ψ t₀) r‖ ^ 2) * partialTime ρ t₀ r -
      jacobian2D (ζ t₀) (ψ t₀) r * partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t₀ r +
      jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde t₀ y) (ψ t₀) r * partialTime ζ t₀ r)) =
      boxIntegral (fun r ↦ -(ψ t₀ r * partialTime Q t₀ r +
      ((1 / 2 : ℝ) * ‖gradient (ψ t₀) r‖ ^ 2) * partialTime ρ t₀ r -
      jacobian2D (ζ t₀) (ψ t₀) r * partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t₀ r +
      jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde t₀ y) (ψ t₀) r * partialTime ζ t₀ r)) :=
    (boxIntegral_neg _).symm
  refine ((hf.add hv).congr_of_eventuallyEq h_eq).congr_deriv ?_
  rw [hneg, ← boxIntegral_add hcA.fun_neg hcB]
  exact boxIntegral_congr fun r ↦ by ring

/-- Equivalence between `SatisfiesTpvSystem` and the standard Lie–Poisson block-diagonal form
`tpvPoissonOpRepaired` evaluated on the exact variational derivatives of
`repairedTpvHamiltonian`. -/
theorem repairedTpvHamiltonian_recovers_tpvSystem (P : ComParams)
    {ψ ρ ζ wTilde qF qW Q : ℝ → PlanarVec → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hψ_reg : ContDiffOn ℝ 3 (Function.uncurry ψ) (I ×ˢ univ))
    (hρ_reg : ContDiffOn ℝ 2 (Function.uncurry ρ) (I ×ˢ univ))
    (hζ_reg : ContDiffOn ℝ 2 (Function.uncurry ζ) (I ×ˢ univ))
    (hw_reg : ContDiffOn ℝ 2 (Function.uncurry wTilde) (I ×ˢ univ))
    (hρ_ne : ∀ t ∈ I, ∀ r, ρ t r ≠ 0)
    (hqF : ∀ t ∈ I, ∀ r, qF t r = fluidTpv (ρ t) (ψ t) r)
    (hqW : ∀ t ∈ I, ∀ r, qW t r = waveTpv P (wTilde t) (ζ t) r)
    (hQ : ∀ t ∈ I, ∀ r, Q t r = qF t r + qW t r) :
    SatisfiesTpvSystem P ψ ρ ζ wTilde qF qW I ↔
      ∀ t ∈ I, ∀ r : PlanarVec,
        (partialTime Q t r, partialTime ρ t r,
          partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t r, partialTime ζ t r) =
        tpvPoissonOpRepaired (Q t) (ρ t)
          (fun y ↦ -ψ t y)
          (fun y ↦ -specificKineticEnergyTpv P ψ wTilde ρ t y)
          (fun y ↦ wTilde t y / ρ t y + jacobian2D (ζ t) (ψ t) y)
          (fun y ↦ -jacobian2D (fun z ↦ P.sigma ^ 2 * wTilde t z) (ψ t) y +
            P.rhoRef * ζ t y / P.froude ^ 2) r := by
  rw [tpv_matrix_eq_iff_tpvSystem P hI hψ_reg hρ_reg hζ_reg hw_reg hρ_ne hqF hqW hQ]
  refine forall₂_congr fun t _ ↦ forall_congr' fun r ↦ ?_
  dsimp only
  have heq : tpvPoissonOpPaper (Q t) (ρ t)
      (fun y ↦ (tpvPaperRhsColumn P (ψ t) (ρ t) (wTilde t) (ζ t) y).1)
      (fun y ↦ (tpvPaperRhsColumn P (ψ t) (ρ t) (wTilde t) (ζ t) y).2.1)
      (fun y ↦ (tpvPaperRhsColumn P (ψ t) (ρ t) (wTilde t) (ζ t) y).2.2.1)
      (fun y ↦ (tpvPaperRhsColumn P (ψ t) (ρ t) (wTilde t) (ζ t) y).2.2.2) r =
      tpvPoissonOpRepaired (Q t) (ρ t)
        (fun y ↦ -ψ t y)
        (fun y ↦ -specificKineticEnergyTpv P ψ wTilde ρ t y)
        (fun y ↦ wTilde t y / ρ t y + jacobian2D (ζ t) (ψ t) y)
        (fun y ↦ -jacobian2D (fun z ↦ P.sigma ^ 2 * wTilde t z) (ψ t) y +
          P.rhoRef * ζ t y / P.froude ^ 2) r := by
    simp only [tpvPoissonOpPaper_apply, tpvPoissonOpRepaired_apply, tpvPaperRhsColumn_apply,
      specificKineticEnergyTpv_apply, jacobian2D_neg_right, sub_neg_eq_add, neg_neg]
  rw [heq]

/-- Energy conservation along smooth solutions of `SatisfiesTpvSystem`: under zonal periodicity
and channel or meridional-periodic boundary conditions, $\frac{d}{dt} h_{\mathrm{rep}} = 0$. -/
theorem repairedTpvHamiltonian_conserved (P : ComParams)
    {ψ ρ wTilde ζ qF qW Q : ℝ → PlanarVec → ℝ} {I : Set ℝ} {t₀ : ℝ}
    (hI : IsOpen I) (ht₀ : t₀ ∈ I)
    (hψ_reg : ContDiffOn ℝ 3 (Function.uncurry ψ) (I ×ˢ univ))
    (hρ_reg : ContDiffOn ℝ 2 (Function.uncurry ρ) (I ×ˢ univ))
    (hw_reg : ContDiffOn ℝ 2 (Function.uncurry wTilde) (I ×ˢ univ))
    (hζ_reg : ContDiffOn ℝ 2 (Function.uncurry ζ) (I ×ˢ univ))
    (hQ_reg : ContDiffOn ℝ 1 (Function.uncurry Q) (I ×ˢ univ))
    (htpv : SatisfiesTpvSystem P ψ ρ ζ wTilde qF qW I)
    (hQ : ∀ s ∈ I, ∀ r, Q s r = qF s r + qW s r)
    (hz_ρ : ∀ s ∈ I, IsZonalPeriodic (ρ s))
    (hz_ψ0 : ∀ s ∈ I, IsZonalPeriodic (partialSpace 0 (ψ s)))
    (hz_ψ : ∀ s ∈ I, IsZonalPeriodic (ψ s))
    (hz_w : ∀ s ∈ I, IsZonalPeriodic (wTilde s))
    (hz_ζ : ∀ s ∈ I, IsZonalPeriodic (ζ s))
    (hz_Q : ∀ s ∈ I, IsZonalPeriodic (Q s))
    (hbc : (∀ s ∈ I, VanishesOnChannelWalls (ψ s)) ∨
      (∀ s ∈ I, IsMeridionalPeriodic (ρ s) ∧ IsMeridionalPeriodic (partialSpace 1 (ψ s)) ∧
        IsMeridionalPeriodic (ψ s) ∧ IsMeridionalPeriodic (wTilde s) ∧
        IsMeridionalPeriodic (ζ s) ∧ IsMeridionalPeriodic (Q s))) :
    HasDerivAt (fun s ↦ repairedTpvHamiltonian P (ψ s) (ρ s) (wTilde s) (ζ s) (Q s)) 0 t₀ := by
  have ht := satisfiesTpvSystem_iff.mp htpv
  have hρ_ne : ∀ s ∈ I, ∀ r, ρ s r ≠ 0 := fun s hs r ↦ (ht s hs r).1
  have hqF : ∀ s ∈ I, ∀ r, qF s r = fluidTpv (ρ s) (ψ s) r := fun s hs r ↦ (ht s hs r).2.1
  have hqW : ∀ s ∈ I, ∀ r, qW s r = waveTpv P (wTilde s) (ζ s) r := fun s hs r ↦ (ht s hs r).2.2.1
  have hell : ∀ s ∈ I, ∀ r, divRhoGrad (ρ s) (ψ s) r = Q s r - waveTpv P (wTilde s) (ζ s) r :=
    fun s hs r ↦ by rw [hQ s hs r, hqF s hs r, hqW s hs r, fluidTpv_apply]; ring
  have hbc' : (∀ s ∈ I, VanishesOnChannelWalls (ψ s)) ∨
      (∀ s ∈ I, IsMeridionalPeriodic (ρ s) ∧ IsMeridionalPeriodic (partialSpace 1 (ψ s)) ∧
        IsMeridionalPeriodic (ψ s) ∧ IsMeridionalPeriodic (wTilde s) ∧
        IsMeridionalPeriodic (ζ s)) := by
    rcases hbc with hv | hm
    · exact Or.inl hv
    · exact Or.inr fun s hs ↦ ⟨(hm s hs).1, (hm s hs).2.1, (hm s hs).2.2.1,
        (hm s hs).2.2.2.1, (hm s hs).2.2.2.2.1⟩
  have hfv := repairedTpvHamiltonian_firstVariation P hI ht₀ hψ_reg hρ_reg hw_reg hζ_reg hQ_reg
    hρ_ne hell hz_ρ hz_ψ0 hz_ψ hz_w hz_ζ hbc'
  have hmat := (repairedTpvHamiltonian_recovers_tpvSystem P hI hψ_reg hρ_reg hζ_reg hw_reg
    hρ_ne hqF hqW hQ).mp htpv t₀ ht₀
  let ϖ : PlanarVec → ℝ := specificKineticEnergyTpv P ψ wTilde ρ t₀
  have hψ_cd := (contDiff_slice_hc (m := 3) hI ht₀ hψ_reg).of_le
    (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hρ_cd := contDiff_slice_hc (m := 2) hI ht₀ hρ_reg
  have hw_cd := (contDiff_slice_hc (m := 2) hI ht₀ hw_reg).of_le one_le_two
  have hQ_cd := contDiff_slice_hc (m := 1) hI ht₀ hQ_reg
  have hgrad_cd : ContDiff ℝ 1 (gradient (ψ t₀)) :=
    (contDiff_slice_hc (m := 2) hI ht₀ (contDiffOn_gradient_hc hI (m := 2) hψ_reg)).of_le
      one_le_two
  have hϖ_cd : ContDiff ℝ 1 ϖ := by
    have heq : ϖ = fun r ↦ (1 / 2 : ℝ) * (⟪gradient (ψ t₀) r, gradient (ψ t₀) r⟫_ℝ +
        P.sigma ^ 2 * wTilde t₀ r ^ 2 / ρ t₀ r ^ 2) := funext fun r ↦ by
      simp [ϖ, specificKineticEnergyTpv_apply]
    rw [heq]
    exact contDiff_const.mul ((hgrad_cd.inner ℝ hgrad_cd).add
      ((contDiff_const.mul (hw_cd.pow 2)).div
        ((hρ_cd.of_le one_le_two).pow 2) fun r ↦ pow_ne_zero 2 (hρ_ne t₀ ht₀ r)))
  have hϖ_z : IsZonalPeriodic ϖ := isZonalPeriodic_iff.mpr fun y ↦ by
    have hψ1_z := isZonalPeriodic_partialSpace_one (hψ_cd.of_le one_le_two) (hz_ψ t₀ ht₀)
    have hng : ‖gradient (ψ t₀) (WithLp.toLp 2 ![1, y])‖ ^ 2 =
        ‖gradient (ψ t₀) (WithLp.toLp 2 ![0, y])‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_planarVec_eq,
        inner_planarVec_eq, gradient_coord, gradient_coord, gradient_coord, gradient_coord,
        isZonalPeriodic_iff.mp (hz_ψ0 t₀ ht₀) y, isZonalPeriodic_iff.mp hψ1_z y]
    simp only [ϖ, specificKineticEnergyTpv_apply, hng, isZonalPeriodic_iff.mp (hz_w t₀ ht₀) y,
      isZonalPeriodic_iff.mp (hz_ρ t₀ ht₀) y]
  have hQψ_zero : boxIntegral (fun r ↦ ψ t₀ r * jacobian2D (Q t₀) (ψ t₀) r) = 0 := by
    have hcyc := boxIntegral_mul_jacobian2D_eq_cyclic (hψ_cd.of_le one_le_two) hQ_cd hψ_cd
      (hz_ψ t₀ ht₀) (hz_Q t₀ ht₀) (hz_ψ t₀ ht₀) (by
        rcases hbc with hv | hm
        · exact Or.inl (hv t₀ ht₀)
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨(hm t₀ ht₀).2.2.1, (hm t₀ ht₀).2.2.2.2.2, (hm t₀ ht₀).2.2.1⟩))))
    rw [hcyc, boxIntegral_congr fun r ↦ show Q t₀ r * jacobian2D (ψ t₀) (ψ t₀) r = 0 by simp,
      boxIntegral_const_eq]
  have hρϖ_ibp : boxIntegral (fun r ↦ ψ t₀ r * jacobian2D (ρ t₀) ϖ r) =
      -boxIntegral (fun r ↦ ϖ r * jacobian2D (ρ t₀) (ψ t₀) r) := by
    refine boxIntegral_mul_jacobian2D_eq_neg_swap (hψ_cd.of_le one_le_two) hρ_cd hϖ_cd
      (hz_ψ t₀ ht₀) (hz_ρ t₀ ht₀) hϖ_z ?_
    rcases hbc with hv | hm
    · exact Or.inl (hv t₀ ht₀)
    · have hψ0_m := isMeridionalPeriodic_partialSpace_zero (hψ_cd.of_le one_le_two)
        (hm t₀ ht₀).2.2.1
      have hϖ_m : IsMeridionalPeriodic ϖ := isMeridionalPeriodic_iff.mpr fun x ↦ by
        have hng : ‖gradient (ψ t₀) (WithLp.toLp 2 ![x, 1])‖ ^ 2 =
            ‖gradient (ψ t₀) (WithLp.toLp 2 ![x, 0])‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_planarVec_eq,
            inner_planarVec_eq, gradient_coord, gradient_coord, gradient_coord, gradient_coord,
            isMeridionalPeriodic_iff.mp hψ0_m x, isMeridionalPeriodic_iff.mp (hm t₀ ht₀).2.1 x]
        simp only [ϖ, specificKineticEnergyTpv_apply, hng,
          isMeridionalPeriodic_iff.mp (hm t₀ ht₀).2.2.2.1 x,
          isMeridionalPeriodic_iff.mp (hm t₀ ht₀).1 x]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(hm t₀ ht₀).2.2.1, (hm t₀ ht₀).1, hϖ_m⟩)))
  have hc1 : Continuous (fun r ↦ ψ t₀ r * jacobian2D (Q t₀) (ψ t₀) r) :=
    hψ_cd.continuous.mul (continuous_jacobian2D_hc hQ_cd (hψ_cd.of_le one_le_two))
  have hc2 : Continuous (fun r ↦ ψ t₀ r * jacobian2D (ρ t₀) ϖ r) :=
    hψ_cd.continuous.mul (continuous_jacobian2D_hc (hρ_cd.of_le one_le_two) hϖ_cd)
  have hc3 : Continuous (fun r ↦ ϖ r * jacobian2D (ρ t₀) (ψ t₀) r) :=
    hϖ_cd.continuous.mul (continuous_jacobian2D_hc (hρ_cd.of_le one_le_two)
      (hψ_cd.of_le one_le_two))
  have hcongr : (fun r ↦
      -ψ t₀ r * partialTime Q t₀ r +
      (-(1 / 2 : ℝ) * ‖gradient (ψ t₀) r‖ ^ 2 -
        P.sigma ^ 2 * wTilde t₀ r ^ 2 / (2 * ρ t₀ r ^ 2)) * partialTime ρ t₀ r +
      (wTilde t₀ r / ρ t₀ r + jacobian2D (ζ t₀) (ψ t₀) r) *
        partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t₀ r +
      (-jacobian2D (fun y ↦ P.sigma ^ 2 * wTilde t₀ y) (ψ t₀) r +
        P.rhoRef * ζ t₀ r / P.froude ^ 2) * partialTime ζ t₀ r) =
      fun r ↦ -(ψ t₀ r * jacobian2D (Q t₀) (ψ t₀) r) -
        (ψ t₀ r * jacobian2D (ρ t₀) ϖ r + ϖ r * jacobian2D (ρ t₀) (ψ t₀) r) := by
    funext r
    have hr := hmat r
    simp only [tpvPoissonOpRepaired_apply, Prod.mk.injEq, jacobian2D_neg_right,
      sub_neg_eq_add, neg_neg] at hr
    have hptQ : partialTime Q t₀ r = jacobian2D (Q t₀) (ψ t₀) r + jacobian2D (ρ t₀) ϖ r := hr.1
    have hptρ : partialTime ρ t₀ r = jacobian2D (ρ t₀) (ψ t₀) r := hr.2.1
    have hptM : partialTime (fun s y ↦ P.sigma ^ 2 * wTilde s y) t₀ r =
        -(-jacobian2D (fun z ↦ P.sigma ^ 2 * wTilde t₀ z) (ψ t₀) r +
          P.rhoRef * ζ t₀ r / P.froude ^ 2) := hr.2.2.1
    have hptζ : partialTime ζ t₀ r = wTilde t₀ r / ρ t₀ r + jacobian2D (ζ t₀) (ψ t₀) r := hr.2.2.2
    have hϖ_eq : -(1 / 2 : ℝ) * ‖gradient (ψ t₀) r‖ ^ 2 -
        P.sigma ^ 2 * wTilde t₀ r ^ 2 / (2 * ρ t₀ r ^ 2) = -ϖ r := by
      simp only [ϖ, specificKineticEnergyTpv_apply]; ring
    rw [hptQ, hptρ, hptM, hptζ, hϖ_eq]; ring
  refine hfv.congr_deriv ?_
  rw [boxIntegral_congr (fun r ↦ congrFun hcongr r),
    boxIntegral_sub hc1.fun_neg (hc2.fun_add hc3), boxIntegral_neg, boxIntegral_add hc2 hc3,
    hQψ_zero, hρϖ_ibp]
  ring

/-! ### Section 3: Explicit Smooth Channel/Zonal-Periodic Non-Vacuity Witness -/

/-- Explicit smooth channel/zonal-periodic non-vacuity witness for `SatisfiesTpvSystem`:
a steady channel stream function $\psi(x, y) = \sin(\pi y)$, nontrivial $y$-dependent buoyancy
$\rho(x, y) = 1 + 0.2 \sin(2\pi y)$, and a propagating wave packet $(\zeta, \widetilde{w})$
whose dispersion frequency $\Omega(y)$ satisfies $\sigma^2 \rho(y)\Omega(y)^2 =
\rho_{\mathrm{ref}}/Fr^2$, yielding $0 < \rho$, nonzero $Q_F(0, 0)$ and $Q_W(0, 0)$, and
strictly positive `repairedTpvHamiltonian`. -/
theorem tpvChannelNonVacuity_witness (P : ComParams) :
    let ψ : ℝ → PlanarVec → ℝ := fun _ r ↦ Real.sin (Real.pi * r 1)
    let ρ : ℝ → PlanarVec → ℝ := fun _ r ↦ 1 + 0.2 * Real.sin (2 * Real.pi * r 1)
    let Ω : ℝ → ℝ := fun y ↦
      Real.sqrt (P.rhoRef / (P.sigma ^ 2 * P.froude ^ 2 *
        (1 + 0.2 * Real.sin (2 * Real.pi * y))))
    let θ : ℝ → PlanarVec → ℝ := fun t r ↦
      Ω (r 1) * t + 2 * Real.pi * (r 0 + Real.pi * Real.cos (Real.pi * r 1) * t)
    let ζ : ℝ → PlanarVec → ℝ := fun t r ↦ Real.sin (θ t r)
    let wTilde : ℝ → PlanarVec → ℝ := fun t r ↦
      (1 + 0.2 * Real.sin (2 * Real.pi * r 1)) * Ω (r 1) * Real.cos (θ t r)
    let qF : ℝ → PlanarVec → ℝ := fun t r ↦ fluidTpv (ρ t) (ψ t) r
    let qW : ℝ → PlanarVec → ℝ := fun t r ↦ waveTpv P (wTilde t) (ζ t) r
    let Q : ℝ → PlanarVec → ℝ := fun t r ↦ qF t r + qW t r
    ContDiff ℝ ⊤ (Function.uncurry ψ) ∧
    ContDiff ℝ ⊤ (Function.uncurry ρ) ∧
    ContDiff ℝ ⊤ (Function.uncurry ζ) ∧
    ContDiff ℝ ⊤ (Function.uncurry wTilde) ∧
    ContDiffOn ℝ 1 (Function.uncurry Q) (univ ×ˢ univ) ∧
    SatisfiesTpvSystem P ψ ρ ζ wTilde qF qW univ ∧
    (∀ t r, 0 < ρ t r) ∧
    (∀ t, VanishesOnChannelWalls (ψ t)) ∧
    (∀ t, ConstOnChannelWalls (ρ t)) ∧
    (∀ t, IsZonalPeriodic (ψ t) ∧ IsZonalPeriodic (partialSpace 0 (ψ t)) ∧
      IsZonalPeriodic (ρ t) ∧ IsZonalPeriodic (wTilde t) ∧
      IsZonalPeriodic (ζ t) ∧ IsZonalPeriodic (Q t)) ∧
    qF 0 0 ≠ 0 ∧
    qW 0 0 ≠ 0 ∧
    0 < repairedTpvHamiltonian P (ψ 0) (ρ 0) (wTilde 0) (ζ 0) (Q 0) := by
  intro ψ ρ Ω θ ζ wTilde qF qW Q
  obtain ⟨hψ_cd, hρ_cd, hζ_cd, hw_cd, hQ_reg, htpv, hρ_pos, hwall, hconst, hz_all,
    hqF0, hqW0, _⟩ := channelWitness_core P
  have hψ0_cd : ContDiff ℝ 2 (ψ 0) := contDiff_slice_hc (m := 2) isOpen_univ (mem_univ 0)
    (hψ_cd.of_le (m := 2) le_top).contDiffOn
  have hρ0_cd : ContDiff ℝ 1 (ρ 0) := contDiff_slice_hc (m := 1) isOpen_univ (mem_univ 0)
    (hρ_cd.of_le (m := 1) le_top).contDiffOn
  have hw0_c : Continuous (wTilde 0) := (contDiff_slice_hc (m := 1) isOpen_univ (mem_univ 0)
    (hw_cd.of_le (m := 1) le_top).contDiffOn).continuous
  have hζ0_c : Continuous (ζ 0) := (contDiff_slice_hc (m := 1) isOpen_univ (mem_univ 0)
    (hζ_cd.of_le (m := 1) le_top).contDiffOn).continuous
  have hell0 : ∀ r, divRhoGrad (ρ 0) (ψ 0) r = Q 0 r - waveTpv P (wTilde 0) (ζ 0) r := fun r ↦ by
    simp only [Q, qF, qW, fluidTpv_apply]; ring
  have hE := repairedTpvHamiltonian_eq_totalEnergy P hρ0_cd hψ0_cd hw0_c hζ0_c
    (fun r ↦ ne_of_gt (hρ_pos 0 r)) hell0 (hz_all 0).2.2.1 (hz_all 0).2.1 (hz_all 0).1
    (Or.inl (hwall 0))
  have hE_c : Continuous (fun r ↦ (1 / 2 : ℝ) * ρ 0 r * ‖gradient (ψ 0) r‖ ^ 2 +
      P.sigma ^ 2 * wTilde 0 r ^ 2 / (2 * ρ 0 r) + P.rhoRef * ζ 0 r ^ 2 / (2 * P.froude ^ 2)) :=
    ((((continuous_const (y := (1 / 2 : ℝ))).mul hρ0_cd.continuous).mul
      ((hψ0_cd.continuous_gradient (by norm_num)).norm.pow 2)).add
      (continuous_wavePotEnergy P hρ0_cd.continuous hw0_c hζ0_c
        (fun r ↦ ne_of_gt (hρ_pos 0 r)))).congr (fun _ ↦ by
          simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring)
  have hE_nn : ∀ r : PlanarVec, 0 ≤ (1 / 2 : ℝ) * ρ 0 r * ‖gradient (ψ 0) r‖ ^ 2 +
      P.sigma ^ 2 * wTilde 0 r ^ 2 / (2 * ρ 0 r) + P.rhoRef * ζ 0 r ^ 2 / (2 * P.froude ^ 2) :=
    fun r ↦ add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (hρ_pos 0 r))) (sq_nonneg _))
      (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg zero_le_two (le_of_lt (hρ_pos 0 r)))))
      (div_nonneg (mul_nonneg (le_of_lt P.hrhoRef) (sq_nonneg _))
        (mul_nonneg zero_le_two (sq_nonneg _)))
  have hE_pos : 0 < (1 / 2 : ℝ) * ρ 0 (WithLp.toLp 2 ![0, 0]) *
      ‖gradient (ψ 0) (WithLp.toLp 2 ![0, 0])‖ ^ 2 +
      P.sigma ^ 2 * wTilde 0 (WithLp.toLp 2 ![0, 0]) ^ 2 /
        (2 * ρ 0 (WithLp.toLp 2 ![0, 0])) +
      P.rhoRef * ζ 0 (WithLp.toLp 2 ![0, 0]) ^ 2 / (2 * P.froude ^ 2) := by
    have hg0 : gradient (ψ 0) (WithLp.toLp 2 ![0, 0]) = Real.pi • planarBasis 1 := by
      simpa [ψ] using gradient_sin_pi_y (WithLp.toLp 2 ![0, 0])
    have hk : 0 < (1 / 2 : ℝ) * ρ 0 (WithLp.toLp 2 ![0, 0]) *
        ‖gradient (ψ 0) (WithLp.toLp 2 ![0, 0])‖ ^ 2 := by
      have hpb : ‖planarBasis 1‖ = 1 := by simp [planarBasis_def]
      rw [hg0, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hpb, one_pow, mul_one]
      simp only [ρ, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
        Real.sin_zero, add_zero, mul_one]
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero Real.pi_ne_zero)
    have hrest : 0 ≤ P.sigma ^ 2 * wTilde 0 (WithLp.toLp 2 ![0, 0]) ^ 2 /
        (2 * ρ 0 (WithLp.toLp 2 ![0, 0])) +
        P.rhoRef * ζ 0 (WithLp.toLp 2 ![0, 0]) ^ 2 / (2 * P.froude ^ 2) :=
      add_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg zero_le_two (le_of_lt (hρ_pos 0 _))))
        (div_nonneg (mul_nonneg (le_of_lt P.hrhoRef) (sq_nonneg _))
          (mul_nonneg zero_le_two (sq_nonneg _)))
    linarith
  have hH_pos : 0 < repairedTpvHamiltonian P (ψ 0) (ρ 0) (wTilde 0) (ζ 0) (Q 0) := by
    rw [hE]
    exact boxIntegral_pos_of_nonneg_of_pos hE_c hE_nn ⟨le_rfl, zero_le_one⟩
      ⟨le_rfl, zero_le_one⟩ hE_pos
  exact ⟨hψ_cd, hρ_cd, hζ_cd, hw_cd, hQ_reg, htpv, hρ_pos, hwall, hconst, hz_all,
    hqF0, hqW0, hH_pos⟩

end Papers.arxiv_2202_04446
