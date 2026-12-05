module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José F. Cariñena, José Fernández-Núñez,
   "Some Applications of Affine in Velocities Lagrangians in Two-dimensional Systems",
   arXiv:2211.14264 (v1), https://arxiv.org/abs/2211.14264. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14264.HamiltonianFormulation
public import Papers.arxiv_2211_14264.JacobiMultiplier
public import Papers.arxiv_2211_14264.HigherDimensional
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Mechanical Systems: Inverse Problem, Affine Lagrangians, and Hamiltonians

Formalization of the first half of Subsection 5.1 ("Mechanical systems", `main.tex:440–578`) of
Cariñena and Fernández-Núñez (`arXiv:2211.14264v1`), analyzing second-order mechanical ODEs
$\ddot{x} = F(t, x, \dot{x})$ via the SODE vector field $\Gamma = \partial_t + v\,\partial_x +
F\,\partial_v$, Jacobi multipliers, affine-in-velocities Lagrangians, and canonical Darboux
Hamiltonians across velocity-independent, linear-in-velocity (damped harmonic oscillator in 1D
and 3D, Lane–Emden, and general Emden), and quadratic-in-velocity (Buchdahl) forces.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `velIndepLagrangian`, `velIndepLagrangian_betaGammaPDE`, `velIndepLagrangian_isRegular`,
  `velIndepLagrangian_eulerLagrange_iff`, `velIndepLagrangian_energy_deriv`,
  `velIndepLagrangian_energy_not_conserved_in_general`, `velIndepHamiltonian_recovery`:
  Example 1 for velocity-independent forces $F_0(t, x)$ (`main.tex:461–492`).
* `linVelMultiplier`, `linVelLagrangian`, `linVelLagrangian_betaGammaPDE`,
  `linVelLagrangian_isRegular`, `linVelLagrangian_eulerLagrange_iff`,
  `linVelHamiltonian_recovery`: Example 2 for linear-in-velocity forces $k(t)v + \varphi(t, x)$
  (`main.tex:495–518`).
* `dampedOscillatorLagrangian_eulerLagrange_iff`, `dampedOscillator_energy_deriv`,
  `dampedOscillator_energy_not_conserved`, `dampedOscillator3DLagrangian`,
  `dampedOscillator3DLagrangian_birkhoff_iff`: 1D and 3D isotropic damped harmonic oscillators
  (`main.tex:519–534`).
* `timeNonzero2D`, `laneEmdenLagrangian`, `laneEmdenLagrangian_isRegular`,
  `laneEmdenLagrangian_eulerLagrange_iff`, `laneEmdenHamiltonian_recovery`,
  `generalEmdenLagrangian`, `generalEmdenLagrangian_eulerLagrange_iff`: Lane–Emden and general
  Emden equations (`main.tex:536–553`).
* `quadVelLagrangian`, `quadVelLagrangian_betaGammaPDE`, `quadVelLagrangian_isRegular`,
  `quadVelLagrangian_eulerLagrange_iff`, `quadVelMultiplier_isJacobiMultiplier`,
  `buchdahlDomain2D`, `buchdahlLagrangian`, `buchdahlLagrangian_isRegular`,
  `buchdahlLagrangian_eulerLagrange_iff`, `buchdahlMultiplier_isJacobiMultiplier`: Example 3
  for quadratic-in-velocity forces and Buchdahl's equation (`main.tex:556–578`).
-/

public section

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold Topology ContDiff Matrix BigOperators Interval

namespace Papers.arxiv_2211_14264

/-! ### Private Coordinate, Parametric Integral, and Mechanical Lagrangian Helpers -/

private def tCLM : SpaceTime2D →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def xCLM : SpaceTime2D →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def vCLM : SpaceTime2D →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

@[simp] private lemma tCLM_eT : tCLM eT = 1 := by rw [eT_eq]; rfl
@[simp] private lemma tCLM_eX : tCLM eX = 0 := by rw [eX_eq]; rfl
@[simp] private lemma tCLM_eY : tCLM eY = 0 := by rw [eY_eq]; rfl
@[simp] private lemma xCLM_eT : xCLM eT = 0 := by rw [eT_eq]; rfl
@[simp] private lemma xCLM_eX : xCLM eX = 1 := by rw [eX_eq]; rfl
@[simp] private lemma xCLM_eY : xCLM eY = 0 := by rw [eY_eq]; rfl
@[simp] private lemma vCLM_eT : vCLM eT = 0 := by rw [eT_eq]; rfl
@[simp] private lemma vCLM_eX : vCLM eX = 0 := by rw [eX_eq]; rfl
@[simp] private lemma vCLM_eY : vCLM eY = 1 := by rw [eY_eq]; rfl

private lemma md_tOn (U : Opens SpaceTime2D) :
    ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u : U ↦ u.1.1) :=
  contDiff_fst.contMDiff.comp (contMDiff_subtype_val (U := U))

private lemma md_xOn (U : Opens SpaceTime2D) :
    ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u : U ↦ u.1.2.1) :=
  contDiff_snd.fst.contMDiff.comp (contMDiff_subtype_val (U := U))

private lemma md_vOn (U : Opens SpaceTime2D) :
    ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u : U ↦ u.1.2.2) :=
  contDiff_snd.snd.contMDiff.comp (contMDiff_subtype_val (U := U))

private lemma eulerLagrangeEqAt_iff_coords {U : Opens SpaceTime2D} (L : AffineLagrangian2D U)
    (u : U) (vx vy : ℝ) :
    L.EulerLagrangeEqAt u vx vy ↔
      (dxPartOn L.my u - dyPartOn L.mx u) * vy = dtPartOn L.mx u - dxPartOn L.H u ∧
      -(dxPartOn L.my u - dyPartOn L.mx u) * vx = dtPartOn L.my u - dyPartOn L.H u := by
  rw [L.eulerLagrangeEqAt_iff, L.mu_def, L.wx_def, L.wy_def]

private lemma isRegular_of_coord_mu_ne_zero {U : Opens SpaceTime2D} (L : AffineLagrangian2D U)
    (hmu : ∀ u : U, dxPartOn L.my u - dyPartOn L.mx u ≠ 0) (u : U) : L.mu u ≠ 0 := by
  rw [L.mu_def]
  exact hmu u

private lemma eulerLagrangeEqAt_iff_of_betaGammaPDE {U : Opens SpaceTime2D}
    (L : AffineLagrangian2D U) (X Y mu : U → ℝ)
    (hpde : BetaGammaPDE U X Y mu L.mx L.my L.H) (hne : ∀ u : U, mu u ≠ 0)
    (u : U) (vx vy : ℝ) :
    L.EulerLagrangeEqAt u vx vy ↔ vx = X u ∧ vy = Y u := by
  obtain ⟨h1, h2, h3⟩ := (betaGammaPDE_def.mp hpde) u
  rw [eulerLagrangeEqAt_iff_coords, h1, h2, h3]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨mul_left_cancel₀ (neg_ne_zero.mpr (hne u)) hb, mul_left_cancel₀ (hne u) ha⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, by ring⟩

private lemma fderiv_line_eq {f : SpaceTime2D → ℝ} {p : SpaceTime2D}
    (hf : DifferentiableAt ℝ f p) (e : SpaceTime2D) {c : ℝ}
    (hc : HasDerivAt (fun r : ℝ ↦ f (p + r • e)) c 0) :
    fderiv ℝ f p e = c := by
  have hline : HasDerivAt (fun r : ℝ ↦ p + r • e) e 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e |>.const_add p
  have hf0 : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • e) := by simpa using hf.hasFDerivAt
  exact (hf0.comp_hasDerivAt 0 hline).unique hc

private lemma fderiv_lift2D_eY {g : ℝ × ℝ → ℝ} {p : SpaceTime2D}
    (hg : DifferentiableAt ℝ (fun q : SpaceTime2D ↦ g (q.1, q.2.1)) p) :
    fderiv ℝ (fun q : SpaceTime2D ↦ g (q.1, q.2.1)) p eY = 0 := by
  refine fderiv_line_eq hg eY ?_
  have hc : (fun r : ℝ ↦ g ((p + r • eY).1, (p + r • eY).2.1)) = fun _ ↦ g (p.1, p.2.1) := by
    funext r; simp [eY_eq]
  rw [hc]; exact hasDerivAt_const 0 _

private lemma mech2D_betaGammaPDE_of_tx {U : Opens SpaceTime2D} (L : AffineLagrangian2D U)
    (Y : U → ℝ) (mu2D V2D : ℝ × ℝ → ℝ)
    (hmu2D : ∀ u : U, DifferentiableAt ℝ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) u.1)
    (hV2D : ∀ u : U, DifferentiableAt ℝ (fun p : SpaceTime2D ↦ V2D (p.1, p.2.1)) u.1)
    (hmx_eq : ∀ u : U, L.mx u = -mu2D (u.1.1, u.1.2.1) * u.1.2.2)
    (hmy_eq : ∀ u : U, L.my u = 0)
    (hH_eq : ∀ u : U, L.H u = mu2D (u.1.1, u.1.2.1) * (u.1.2.2 ^ 2 / 2) - V2D (u.1.1, u.1.2.1))
    (hrel : ∀ u : U,
      -fderiv ℝ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) u.1 eT * u.1.2.2 -
      fderiv ℝ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) u.1 eX * (u.1.2.2 ^ 2 / 2) +
      fderiv ℝ (fun p : SpaceTime2D ↦ V2D (p.1, p.2.1)) u.1 eX = mu2D (u.1.1, u.1.2.1) * Y u) :
    BetaGammaPDE U (fun u ↦ u.1.2.2) Y (fun u ↦ mu2D (u.1.1, u.1.2.1)) L.mx L.my L.H := by
  rw [betaGammaPDE_def]
  intro u
  have hdv : HasFDerivAt (fun p : SpaceTime2D ↦ p.2.2) vCLM u.1 := vCLM.hasFDerivAt
  have h1 : dxPartOn L.my u = 0 := by
    rw [dxPartOn_eq_of_hasFDerivAt (fun p hp ↦ hmy_eq ⟨p, hp⟩) (hasFDerivAt_const 0 u.1)]; simp
  have h2 : dyPartOn L.mx u = -mu2D (u.1.1, u.1.2.1) := by
    rw [dyPartOn_eq_of_hasFDerivAt (fun p hp ↦ hmx_eq ⟨p, hp⟩) ((hmu2D u).hasFDerivAt.neg.mul hdv)]
    simp [fderiv_lift2D_eY (hmu2D u)]
  have h3 : dtPartOn L.mx u =
      -fderiv ℝ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) u.1 eT * u.1.2.2 := by
    rw [dtPartOn_eq_of_hasFDerivAt (fun p hp ↦ hmx_eq ⟨p, hp⟩) ((hmu2D u).hasFDerivAt.neg.mul hdv)]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, vCLM_eT]
    dsimp [vCLM]; ring
  have h4 : dxPartOn L.H u =
      fderiv ℝ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) u.1 eX * (u.1.2.2 ^ 2 / 2) -
      fderiv ℝ (fun p : SpaceTime2D ↦ V2D (p.1, p.2.1)) u.1 eX := by
    rw [dxPartOn_eq_of_hasFDerivAt (fun p hp ↦ hH_eq ⟨p, hp⟩)
      (((hmu2D u).hasFDerivAt.mul ((hdv.pow 2).mul_const (2 : ℝ)⁻¹)).sub (hV2D u).hasFDerivAt)]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, vCLM_eX, div_eq_mul_inv]
    dsimp [vCLM]; ring
  have h5 : dtPartOn L.my u = 0 := by
    rw [dtPartOn_eq_of_hasFDerivAt (fun p hp ↦ hmy_eq ⟨p, hp⟩) (hasFDerivAt_const 0 u.1)]; simp
  have h6 : dyPartOn L.H u = mu2D (u.1.1, u.1.2.1) * u.1.2.2 := by
    rw [dyPartOn_eq_of_hasFDerivAt (fun p hp ↦ hH_eq ⟨p, hp⟩)
      (((hmu2D u).hasFDerivAt.mul ((hdv.pow 2).mul_const (2 : ℝ)⁻¹)).sub (hV2D u).hasFDerivAt)]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
      fderiv_lift2D_eY (hmu2D u), fderiv_lift2D_eY (hV2D u), vCLM_eY]
    dsimp [vCLM]; ring
  refine ⟨by rw [h1, h2]; ring, ?_, ?_⟩
  · rw [h3, h4, ← hrel u]; ring
  · rw [h5, h6]; ring

private lemma mech2D_hamiltonian_recovery {U : Opens SpaceTime2D} (L : AffineLagrangian2D U)
    (hreg : L.IsRegular) (mu2D V2D : ℝ × ℝ → ℝ)
    (hmu2D : ContDiff ℝ ∞ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)))
    (hV2D : ContDiff ℝ ∞ (fun p : SpaceTime2D ↦ V2D (p.1, p.2.1)))
    (hmx_eq : ∀ u : U, L.mx u = -mu2D (u.1.1, u.1.2.1) * u.1.2.2)
    (hmy : L.my = 0)
    (hH_eq : ∀ u : U, L.H u = mu2D (u.1.1, u.1.2.1) * (u.1.2.2 ^ 2 / 2) - V2D (u.1.1, u.1.2.1))
    (hne : ∀ u : U, mu2D (u.1.1, u.1.2.1) ≠ 0) (u : U) (vx vy : ℝ) :
    let Htilde : SpaceTime2D → ℝ := fun w ↦ w.2.2 ^ 2 / (2 * mu2D (w.1, w.2.1)) - V2D (w.1, w.2.1)
    let w : SpaceTime2D := (u.1.1, u.1.2.1, -L.mx u)
    let vp : ℝ := -(dtPartOn L.mx u + dxPartOn L.mx u * vx + dyPartOn L.mx u * vy)
    w = (u.1.1, u.1.2.1, u.1.2.2 * mu2D (u.1.1, u.1.2.1)) ∧
    (∀ z : U, L.H z = Htilde (z.1.1, z.1.2.1, -L.mx z)) ∧
    (L.NormalFormAt u vx vy ↔ vx = dyPart Htilde w ∧ vp = -dxPart Htilde w) ∧
    (dyPart Htilde w = u.1.2.2 ∧
      -dxPart Htilde w =
        fderiv ℝ (fun p : SpaceTime2D ↦ V2D (p.1, p.2.1)) u.1 eX +
        fderiv ℝ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) u.1 eX * (u.1.2.2 ^ 2 / 2)) := by
  intro Htilde w vp
  have hmu_u : DifferentiableAt ℝ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) u.1 :=
    hmu2D.differentiable (by simp) u.1
  have hV_u : DifferentiableAt ℝ (fun p : SpaceTime2D ↦ V2D (p.1, p.2.1)) u.1 :=
    hV2D.differentiable (by simp) u.1
  have hw : w = (u.1.1, u.1.2.1, u.1.2.2 * mu2D (u.1.1, u.1.2.1)) := by
    simp only [w, hmx_eq u]; ext <;> simp [mul_comm]
  have hmu_w : DifferentiableAt ℝ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) w :=
    hmu2D.differentiable (by simp) w
  have hV_w : DifferentiableAt ℝ (fun p : SpaceTime2D ↦ V2D (p.1, p.2.1)) w :=
    hV2D.differentiable (by simp) w
  have hne_w : mu2D (w.1, w.2.1) ≠ 0 := by
    have hw1 : w.1 = u.1.1 := rfl
    have hw2 : w.2.1 = u.1.2.1 := rfl
    rw [hw1, hw2]; exact hne u
  have hnum : DifferentiableAt ℝ (fun p : SpaceTime2D ↦ p.2.2 ^ 2) w :=
    (vCLM.differentiableAt (x := w)).pow 2
  have hden : DifferentiableAt ℝ (fun p : SpaceTime2D ↦ 2 * mu2D (p.1, p.2.1)) w :=
    hmu_w.const_mul 2
  have hden_ne : (fun p : SpaceTime2D ↦ 2 * mu2D (p.1, p.2.1)) w ≠ 0 :=
    mul_ne_zero two_ne_zero hne_w
  have hH_diff : DifferentiableAt ℝ Htilde w :=
    (hnum.mul (hden.inv hden_ne)).sub hV_w
  have hmatch : ∀ z : U, L.H z = Htilde (z.1.1, z.1.2.1, -L.mx z) := by
    intro z
    have hzt := hne z
    simp only [Htilde, hH_eq z, hmx_eq z]; field_simp [hzt]
  have hdy : dyPart Htilde w = u.1.2.2 := by
    rw [hw, dyPart_apply]
    refine fderiv_line_eq (hw ▸ hH_diff) eY ?_
    have h1 : HasDerivAt (fun r : ℝ ↦ u.1.2.2 * mu2D (u.1.1, u.1.2.1) + r) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (u.1.2.2 * mu2D (u.1.1, u.1.2.1))
    have hd := ((h1.pow 2).div_const (2 * mu2D (u.1.1, u.1.2.1))).sub_const (V2D (u.1.1, u.1.2.1))
    convert hd using 1
    · funext r; simp [Htilde, eY_eq]
    · simp; field_simp [hne u]
  have hdx : -dxPart Htilde w =
      fderiv ℝ (fun p : SpaceTime2D ↦ V2D (p.1, p.2.1)) u.1 eX +
      fderiv ℝ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) u.1 eX * (u.1.2.2 ^ 2 / 2) := by
    rw [hw, dxPart_apply]
    have hval : fderiv ℝ Htilde (u.1.1, u.1.2.1, u.1.2.2 * mu2D (u.1.1, u.1.2.1)) eX =
        -fderiv ℝ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) u.1 eX * (u.1.2.2 ^ 2 / 2) -
        fderiv ℝ (fun p : SpaceTime2D ↦ V2D (p.1, p.2.1)) u.1 eX := by
      refine fderiv_line_eq (hw ▸ hH_diff) eX ?_
      have hline : HasDerivAt (fun r : ℝ ↦ u.1 + r • eX) eX 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const eX |>.const_add u.1
      have h0 : u.1 + (0 : ℝ) • eX = u.1 := by simp
      have hne0 : mu2D ((u.1 + (0 : ℝ) • eX).1, (u.1 + (0 : ℝ) • eX).2.1) ≠ 0 := by
        simpa using hne u
      have hdmu : HasDerivAt (fun r : ℝ ↦ mu2D ((u.1 + r • eX).1, (u.1 + r • eX).2.1))
          (fderiv ℝ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) u.1 eX) 0 := by
        have h := hmu_u.hasFDerivAt; rw [← h0] at h
        have h1 := h.comp_hasDerivAt 0 hline; rw [h0] at h1; exact h1
      have hdV : HasDerivAt (fun r : ℝ ↦ V2D ((u.1 + r • eX).1, (u.1 + r • eX).2.1))
          (fderiv ℝ (fun p : SpaceTime2D ↦ V2D (p.1, p.2.1)) u.1 eX) 0 := by
        have h := hV_u.hasFDerivAt; rw [← h0] at h
        have h1 := h.comp_hasDerivAt 0 hline; rw [h0] at h1; exact h1
      have hd := ((hasDerivAt_const 0 ((u.1.2.2 * mu2D (u.1.1, u.1.2.1)) ^ 2)).div
        (hdmu.const_mul 2) (mul_ne_zero two_ne_zero hne0)).sub hdV
      convert hd using 1
      · funext r; simp [Htilde, eX_eq]
      · simp; field_simp [hne u]
    linarith
  exact ⟨hw, hmatch, L.normalFormAt_iff_hamiltonsEquations hmy hreg u Htilde
    hH_diff hmatch vx vy, hdy, hdx⟩

private def paramInt2D (g : ℝ × ℝ → ℝ) (x₀ : ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ z in x₀..q.2, g (q.1, z)

private lemma contDiff_paramInt2D {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x₀ : ℝ) :
    ContDiff ℝ ∞ (paramInt2D g x₀) := by
  have hker : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ g (q.1.1, x₀ + q.2 * (q.1.2 - x₀))) :=
    hg.comp (contDiff_fst.fst.prodMk
      (contDiff_const.add (contDiff_snd.mul (contDiff_fst.snd.sub contDiff_const))))
  have heq : paramInt2D g x₀ =
      fun q ↦ (q.2 - x₀) * ∫ τ in (0 : ℝ)..(1 : ℝ), g (q.1, x₀ + τ * (q.2 - x₀)) := by
    funext q
    have hsub := intervalIntegral.smul_integral_comp_add_mul
      (fun z ↦ g (q.1, z)) (q.2 - x₀) x₀ (a := 0) (b := 1)
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] at hsub
    have hcomm : (fun τ ↦ g (q.1, x₀ + (q.2 - x₀) * τ)) =
        (fun τ ↦ g (q.1, x₀ + τ * (q.2 - x₀))) := by funext τ; congr 2; ring
    rw [← hcomm, hsub, paramInt2D]
  rw [heq]
  exact (contDiff_snd.sub contDiff_const).mul hker.parametric_intervalIntegral

private lemma dtPart_lift_paramInt2D {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x₀ : ℝ)
    (p : SpaceTime2D) :
    fderiv ℝ (fun q : SpaceTime2D ↦ paramInt2D g x₀ (q.1, q.2.1)) p eT =
      ∫ z in x₀..p.2.1, fderiv ℝ g (p.1, z) (1, 0) := by
  have hcd : ContDiff ℝ ∞ (fun q : SpaceTime2D ↦ paramInt2D g x₀ (q.1, q.2.1)) :=
    (contDiff_paramInt2D hg x₀).comp (contDiff_fst.prodMk contDiff_snd.fst)
  refine fderiv_line_eq (hcd.differentiable (by simp) p) eT ?_
  have hker : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ g (p.1 + q.1, q.2)) :=
    (hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp
      ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
  have hfd := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := MeasureTheory.volume) (f := fun r z ↦ g (p.1 + r, z)) (x₀ := (0 : ℝ))
    (a := x₀) (b := p.2.1) univ_mem hker.contDiffOn).hasDerivAt
  have harg (z : ℝ) : HasFDerivAt (fun r : ℝ ↦ (p.1 + r, z))
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).const_add p.1).prodMk (hasFDerivAt_const z 0)
  have hderiv_z (z : ℝ) : fderiv ℝ (fun r ↦ g (p.1 + r, z)) 0 =
      (fderiv ℝ g (p.1, z)).comp ((ContinuousLinearMap.id ℝ ℝ).prod 0) := by
    have hg0 : HasFDerivAt g (fderiv ℝ g (p.1, z)) (p.1 + 0, z) := by
      simpa using (hg.differentiable (by simp) (p.1, z)).hasFDerivAt
    exact (hg0.comp 0 (harg z)).fderiv
  have hint_cont : Continuous (fun z : ℝ ↦ fderiv ℝ (fun r ↦ g (p.1 + r, z)) 0) := by
    simp_rw [hderiv_z]
    exact (((hg.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuous.comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const)
  rw [ContinuousLinearMap.intervalIntegral_apply (hint_cont.intervalIntegrable _ _) 1] at hfd
  simp_rw [hderiv_z] at hfd
  refine hfd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
  simp [paramInt2D, eT_eq]

private lemma dxPart_lift_paramInt2D {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x₀ : ℝ)
    (p : SpaceTime2D) :
    fderiv ℝ (fun q : SpaceTime2D ↦ paramInt2D g x₀ (q.1, q.2.1)) p eX = g (p.1, p.2.1) := by
  have hcd : ContDiff ℝ ∞ (fun q : SpaceTime2D ↦ paramInt2D g x₀ (q.1, q.2.1)) :=
    (contDiff_paramInt2D hg x₀).comp (contDiff_fst.prodMk contDiff_snd.fst)
  refine fderiv_line_eq (hcd.differentiable (by simp) p) eX ?_
  have hcont : Continuous (fun z : ℝ ↦ g (p.1, z)) :=
    hg.continuous.comp (continuous_const.prodMk continuous_id)
  have hftc : HasDerivAt (fun x ↦ ∫ z in x₀..x, g (p.1, z)) (g (p.1, p.2.1)) p.2.1 :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hcomp := (by simpa using hftc : HasDerivAt _ _ (p.2.1 + 0)).comp 0
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_add p.2.1)
  simp only [Function.comp_def, mul_one] at hcomp
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
  simp [paramInt2D, eX_eq]

private def paramInt1D (k : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  ∫ z in t₀..t, k z

private lemma contDiff_paramInt1D {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (t₀ : ℝ) :
    ContDiff ℝ ∞ (paramInt1D k t₀) := by
  have hker : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ k (t₀ + q.2 * (q.1 - t₀))) :=
    hk.comp (contDiff_const.add
      ((contDiff_snd : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ q.2)).mul
        ((contDiff_fst : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ q.1)).sub contDiff_const)))
  have heq : paramInt1D k t₀ =
      fun t ↦ (t - t₀) * ∫ τ in (0 : ℝ)..(1 : ℝ), k (t₀ + τ * (t - t₀)) := by
    funext t
    have hsub := intervalIntegral.smul_integral_comp_add_mul k (t - t₀) t₀ (a := 0) (b := 1)
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] at hsub
    have hcomm : (fun τ ↦ k (t₀ + (t - t₀) * τ)) = (fun τ ↦ k (t₀ + τ * (t - t₀))) := by
      funext τ; congr 2; ring
    rw [← hcomm, hsub, paramInt1D]
  rw [heq]
  exact (contDiff_id.sub contDiff_const).mul hker.parametric_intervalIntegral

private lemma isJacobiMultiplier_sode_of_betaGammaPDE {U : Opens SpaceTime2D}
    (L : AffineLagrangian2D U) (hreg : L.IsRegular) (F mu : U → ℝ)
    (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F)
    (hpde : BetaGammaPDE U (fun u ↦ u.1.2.2) F mu L.mx L.my L.H) :
    IsJacobiMultiplier (sodeVectorField F hF) mu := by
  have hpde' := betaGammaPDE_def.mp hpde
  have hmu_eq : L.mu = mu := funext fun u ↦ (L.mu_def u).trans (hpde' u).1
  have hmu : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ mu := hmu_eq ▸ L.mu_smooth
  have hne : ∀ u : U, mu u ≠ 0 := fun u ↦ hmu_eq ▸ (L.isRegular_def.mp hreg) u
  rw [isJacobiMultiplier_iff_dtPartOn_add_div_eq_zero _ (sodeVectorField_vt F hF) mu hmu hne]
  intro u
  have hwx : (fun w : U ↦ mu w * (sodeVectorField F hF).vy w) = L.wx := by
    funext w; rw [sodeVectorField_vy, L.wx_def, (hpde' w).2.1]
  have hwy : (fun w : U ↦ mu w * (sodeVectorField F hF).vx w) = fun w ↦ -L.wy w := by
    funext w; rw [sodeVectorField_vx, L.wy_def, (hpde' w).2.2]; ring
  rw [hwx, hwy, ← hmu_eq]
  exact L.closure_identity u

/-! ### Example 1: Velocity-Independent Force $F(t, x)$ (`main.tex:461–492`) -/

/-- Affine-in-velocities Lagrangian $L(t, x, v, \dot{x}, \dot{v}) = -v\,\dot{x} + \frac{v^2}{2} -
\int_{x_0}^x F_0(t, z)\,dz$ for a velocity-independent force $F_0(t, x)$ (`(\ref{mmH})`,
`(\ref{lf(t,x)})`, `main.tex:476–484`). -/
def velIndepLagrangian (F₀ : ℝ × ℝ → ℝ) (hF₀ : ContDiff ℝ ∞ F₀) (x₀ : ℝ) :
    AffineLagrangian2D (⊤ : Opens SpaceTime2D) where
  mx u := -u.1.2.2
  my _ := 0
  H u := u.1.2.2 ^ 2 / 2 - ∫ z in x₀..u.1.2.1, F₀ (u.1.1, z)
  mx_smooth := (md_vOn ⊤).neg
  my_smooth := contMDiff_const
  H_smooth := ((md_vOn ⊤).pow 2 |>.div_const 2).sub
    (((contDiff_paramInt2D hF₀ x₀).comp (contDiff_fst.prodMk contDiff_snd.fst)).contMDiff.comp
      (contMDiff_subtype_val (U := ⊤)))

/-- `velIndepLagrangian` solves the linear PDE system `(\ref{myH})` with $\mu = 1$ and
$(X, Y) = (v, F_0(t, x))$ (`main.tex:487`). -/
theorem velIndepLagrangian_betaGammaPDE (F₀ : ℝ × ℝ → ℝ) (hF₀ : ContDiff ℝ ∞ F₀) (x₀ : ℝ) :
    BetaGammaPDE (⊤ : Opens SpaceTime2D) (fun u ↦ u.1.2.2)
      (fun u ↦ F₀ (u.1.1, u.1.2.1)) (fun _ ↦ 1)
      (velIndepLagrangian F₀ hF₀ x₀).mx (velIndepLagrangian F₀ hF₀ x₀).my
      (velIndepLagrangian F₀ hF₀ x₀).H :=
  mech2D_betaGammaPDE_of_tx _ _ (fun _ ↦ 1) (paramInt2D F₀ x₀)
    (fun _ ↦ differentiableAt_const 1)
    (fun u ↦ ((contDiff_paramInt2D hF₀ x₀).comp
      (contDiff_fst.prodMk contDiff_snd.fst)).differentiable (by simp) u.1)
    (fun _ ↦ by simp [velIndepLagrangian]) (fun _ ↦ rfl)
    (fun _ ↦ by simp [velIndepLagrangian, paramInt2D])
    (fun u ↦ by simp [dxPart_lift_paramInt2D hF₀ x₀ u.1])

/-- Regularity $\mu = 1 \neq 0$ of `velIndepLagrangian`. -/
theorem velIndepLagrangian_isRegular (F₀ : ℝ × ℝ → ℝ) (hF₀ : ContDiff ℝ ∞ F₀) (x₀ : ℝ) :
    (velIndepLagrangian F₀ hF₀ x₀).IsRegular := by
  rw [AffineLagrangian2D.isRegular_def]
  intro u
  exact isRegular_of_coord_mu_ne_zero _ (fun w ↦ by
    rw [((betaGammaPDE_def.mp (velIndepLagrangian_betaGammaPDE F₀ hF₀ x₀)) w).1]
    exact one_ne_zero) u

/-- The Euler–Lagrange equations for `velIndepLagrangian` recover $\dot{x} = v$,
$\dot{v} = F_0(t, x)$ (`main.tex:487–488`). -/
theorem velIndepLagrangian_eulerLagrange_iff (F₀ : ℝ × ℝ → ℝ) (hF₀ : ContDiff ℝ ∞ F₀)
    (x₀ : ℝ) (u : (⊤ : Opens SpaceTime2D)) (vx vy : ℝ) :
    (velIndepLagrangian F₀ hF₀ x₀).EulerLagrangeEqAt u vx vy ↔
      vx = u.1.2.2 ∧ vy = F₀ (u.1.1, u.1.2.1) :=
  eulerLagrangeEqAt_iff_of_betaGammaPDE _ _ _ (fun _ ↦ 1)
    (velIndepLagrangian_betaGammaPDE F₀ hF₀ x₀) (fun _ ↦ one_ne_zero) u vx vy

/-- Evolution of $H = \frac{v^2}{2} - \int_{x_0}^x F_0(t, z)\,dz$ along the SODE vector field
$\Gamma$: $\Gamma(H) = -\int_{x_0}^x \partial_t F_0(t, z)\,dz$ (`main.tex:488`). -/
theorem velIndepLagrangian_energy_deriv (F₀ : ℝ × ℝ → ℝ) (hF₀ : ContDiff ℝ ∞ F₀)
    (x₀ : ℝ) (u : (⊤ : Opens SpaceTime2D)) :
    let hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞
        (fun w : (⊤ : Opens SpaceTime2D) ↦ F₀ (w.1.1, w.1.2.1)) :=
      (hF₀.comp (contDiff_fst.prodMk contDiff_snd.fst)).contMDiff.comp
        (contMDiff_subtype_val (U := ⊤))
    (sodeVectorField (fun w ↦ F₀ (w.1.1, w.1.2.1)) hF).applyFn
        (velIndepLagrangian F₀ hF₀ x₀).H u =
      -∫ z in x₀..u.1.2.1, fderiv ℝ F₀ (u.1.1, z) (1, 0) := by
  intro hF
  obtain ⟨_, h2, h3⟩ := (betaGammaPDE_def.mp (velIndepLagrangian_betaGammaPDE F₀ hF₀ x₀)) u
  simp only [one_mul, neg_mul] at h2 h3
  have hdt_mx : dtPartOn (velIndepLagrangian F₀ hF₀ x₀).mx u = 0 := by
    rw [dtPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) (vCLM.hasFDerivAt (x := u.1)).neg]; simp
  have hdt_my : dtPartOn (velIndepLagrangian F₀ hF₀ x₀).my u = 0 := by
    rw [dtPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) (hasFDerivAt_const (0 : ℝ) u.1)]; simp
  have hI_cd : ContDiff ℝ ∞ (fun p : SpaceTime2D ↦ paramInt2D F₀ x₀ (p.1, p.2.1)) :=
    (contDiff_paramInt2D hF₀ x₀).comp (contDiff_fst.prodMk contDiff_snd.fst)
  have hdt_H : dtPartOn (velIndepLagrangian F₀ hF₀ x₀).H u =
      -∫ z in x₀..u.1.2.1, fderiv ℝ F₀ (u.1.1, z) (1, 0) := by
    have hv2 := ((vCLM.hasFDerivAt (x := u.1)).pow 2).mul_const (2 : ℝ)⁻¹
    rw [dtPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl)
      (hv2.differentiableAt.sub (hI_cd.differentiable (by simp) u.1)).hasFDerivAt]
    rw [fderiv_sub hv2.differentiableAt (hI_cd.differentiable (by simp) u.1)]
    have hpow : fderiv ℝ (fun y : SpaceTime2D ↦ vCLM y ^ 2 * (2 : ℝ)⁻¹) u.1 eT = 0 := by
      rw [hv2.fderiv]; simp
    simp only [sub_apply, hpow, dtPart_lift_paramInt2D hF₀ x₀ u.1, zero_sub]
  have hdx_H : dxPartOn (velIndepLagrangian F₀ hF₀ x₀).H u = -F₀ (u.1.1, u.1.2.1) := by linarith
  have hdy_H : dyPartOn (velIndepLagrangian F₀ hF₀ x₀).H u = u.1.2.2 := by linarith
  simp only [VectorField3D.applyFn_apply, sodeVectorField_vt, sodeVectorField_vx,
    sodeVectorField_vy, one_mul, hdt_H, hdx_H, hdy_H]
  ring

/-- Non-conservation of the Lagrangian energy $H = \frac{v^2}{2} - \int_{x_0}^x F_0(t, z)\,dz$
in general: for the smooth velocity-independent force $F_0(t, x) = t$ and $u_0 = (0, 1, 0)$,
$\Gamma(H)(u_0) = -1 \neq 0$ (`main.tex:488`). -/
theorem velIndepLagrangian_energy_not_conserved_in_general :
    ∃ (F₀ : ℝ × ℝ → ℝ) (hF₀ : ContDiff ℝ ∞ F₀) (u₀ : (⊤ : Opens SpaceTime2D)),
      let hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞
          (fun w : (⊤ : Opens SpaceTime2D) ↦ F₀ (w.1.1, w.1.2.1)) :=
        (hF₀.comp (contDiff_fst.prodMk contDiff_snd.fst)).contMDiff.comp
          (contMDiff_subtype_val (U := ⊤))
      (sodeVectorField (fun w ↦ F₀ (w.1.1, w.1.2.1)) hF).applyFn
        (velIndepLagrangian F₀ hF₀ 0).H u₀ ≠ 0 := by
  let F₀ : ℝ × ℝ → ℝ := fun q ↦ q.1
  have hF₀ : ContDiff ℝ ∞ F₀ := contDiff_fst
  let u₀ : (⊤ : Opens SpaceTime2D) := ⟨(0, 1, 0), trivial⟩
  refine ⟨F₀, hF₀, u₀, ?_⟩
  intro hF
  rw [velIndepLagrangian_energy_deriv F₀ hF₀ 0 u₀]
  have hfd (z : ℝ) : fderiv ℝ F₀ (u₀.1.1, z) (1, 0) = 1 := by
    have h1 : HasFDerivAt F₀ (ContinuousLinearMap.fst ℝ ℝ ℝ) (u₀.1.1, z) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    rw [h1.fderiv]
    rfl
  simp only [hfd, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, u₀]
  norm_num

/-- Canonical Hamiltonian formulation for a velocity-independent force in Darboux variables
$(q, p) = (x, v)$ with $\widetilde{H}(t, q, p) = \frac{p^2}{2} - \int_{x_0}^q F_0(t, z)\,dz$
(`main.tex:490–491`). -/
theorem velIndepHamiltonian_recovery (F₀ : ℝ × ℝ → ℝ) (hF₀ : ContDiff ℝ ∞ F₀)
    (x₀ : ℝ) (u : (⊤ : Opens SpaceTime2D)) (vx vy : ℝ) :
    let L := velIndepLagrangian F₀ hF₀ x₀
    let Htilde : SpaceTime2D → ℝ :=
      fun w ↦ w.2.2 ^ 2 / 2 - ∫ z in x₀..w.2.1, F₀ (w.1, z)
    let w : SpaceTime2D := (u.1.1, u.1.2.1, -L.mx u)
    let vp : ℝ := -(dtPartOn L.mx u + dxPartOn L.mx u * vx + dyPartOn L.mx u * vy)
    w = (u.1.1, u.1.2.1, u.1.2.2) ∧
    (∀ z : (⊤ : Opens SpaceTime2D), L.H z = Htilde (z.1.1, z.1.2.1, -L.mx z)) ∧
    (L.NormalFormAt u vx vy ↔ vx = dyPart Htilde w ∧ vp = -dxPart Htilde w) ∧
    (dyPart Htilde w = u.1.2.2 ∧ -dxPart Htilde w = F₀ (u.1.1, u.1.2.1)) := by
  have h := mech2D_hamiltonian_recovery (velIndepLagrangian F₀ hF₀ x₀)
    (velIndepLagrangian_isRegular F₀ hF₀ x₀) (fun _ ↦ 1) (paramInt2D F₀ x₀)
    contDiff_const ((contDiff_paramInt2D hF₀ x₀).comp (contDiff_fst.prodMk contDiff_snd.fst))
    (fun _ ↦ by simp [velIndepLagrangian]) rfl
    (fun _ ↦ by simp [velIndepLagrangian, paramInt2D])
    (fun _ ↦ one_ne_zero) u vx vy
  rw [dxPart_lift_paramInt2D hF₀ x₀ u.1] at h
  simpa [velIndepLagrangian, paramInt2D] using h

/-! ### Example 2: Linear-in-Velocity Force $F(t, x, v) = k(t) v + \varphi(t, x)$
(`main.tex:495–518`) -/

/-- Integrating factor / Jacobi multiplier $\mu(t) = \exp(-\int_{t_0}^t k(z)\,dz)$ for a force
linear in velocity $F(t, x, v) = k(t) v + \varphi(t, x)$ (`(\ref{mut})`, `main.tex:501–504`). -/
def linVelMultiplier (k : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  Real.exp (-∫ z in t₀..t, k z)

private lemma contDiff_linVelMultiplier {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (t₀ : ℝ) :
    ContDiff ℝ ∞ (fun p : SpaceTime2D ↦ linVelMultiplier k t₀ p.1) :=
  Real.contDiff_exp.comp ((contDiff_paramInt1D hk t₀).comp contDiff_fst).neg

private lemma dtPart_linVelMultiplier {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (t₀ : ℝ)
    (p : SpaceTime2D) :
    fderiv ℝ (fun q : SpaceTime2D ↦ linVelMultiplier k t₀ q.1) p eT =
      -k p.1 * linVelMultiplier k t₀ p.1 := by
  refine fderiv_line_eq ((contDiff_linVelMultiplier hk t₀).differentiable (by simp) p) eT ?_
  have hftc : HasDerivAt (fun t ↦ ∫ z in t₀..t, k z) (k p.1) p.1 :=
    intervalIntegral.integral_hasDerivAt_right (hk.continuous.intervalIntegrable _ _)
      (hk.continuous.stronglyMeasurableAtFilter _ _) hk.continuous.continuousAt
  have hcomp := (((by simpa using hftc : HasDerivAt _ _ (p.1 + 0)).comp 0
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_add p.1)).neg).exp
  simp only [Function.comp_def, mul_one] at hcomp
  convert hcomp using 1
  · funext r; simp [linVelMultiplier, eT_eq]
  · simp [linVelMultiplier]; ring

private lemma linVelMultiplier_fderiv_x {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (t₀ : ℝ)
    (p : SpaceTime2D) : fderiv ℝ (fun q : SpaceTime2D ↦ linVelMultiplier k t₀ q.1) p eX = 0 := by
  refine fderiv_line_eq ((contDiff_linVelMultiplier hk t₀).differentiable (by simp) p) eX ?_
  have hc : (fun r : ℝ ↦ linVelMultiplier k t₀ (p + r • eX).1) =
      fun _ ↦ linVelMultiplier k t₀ p.1 := by
    funext r; simp [eX_eq]
  rw [hc]; exact hasDerivAt_const 0 _

/-- Affine-in-velocities Lagrangian $L(t, x, v, \dot{x}, \dot{v}) = \mu(t)\bigl(-v\,\dot{x} +
\frac{v^2}{2} - \int_{x_0}^x \varphi(t, z)\,dz\bigr)$ for $F(t, x, v) = k(t)v + \varphi(t, x)$
(`main.tex:506–512`). -/
def linVelLagrangian (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (phi : ℝ × ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (t₀ x₀ : ℝ) :
    AffineLagrangian2D (⊤ : Opens SpaceTime2D) where
  mx u := -linVelMultiplier k t₀ u.1.1 * u.1.2.2
  my _ := 0
  H u := linVelMultiplier k t₀ u.1.1 *
    (u.1.2.2 ^ 2 / 2 - ∫ z in x₀..u.1.2.1, phi (u.1.1, z))
  mx_smooth := ((contDiff_linVelMultiplier hk t₀).contMDiff.comp
    (contMDiff_subtype_val (U := ⊤))).neg.mul (md_vOn ⊤)
  my_smooth := contMDiff_const
  H_smooth := ((contDiff_linVelMultiplier hk t₀).contMDiff.comp
    (contMDiff_subtype_val (U := ⊤))).mul (((md_vOn ⊤).pow 2 |>.div_const 2).sub
      (((contDiff_paramInt2D hphi x₀).comp (contDiff_fst.prodMk contDiff_snd.fst)).contMDiff.comp
        (contMDiff_subtype_val (U := ⊤))))

/-- `linVelLagrangian` solves the linear PDE system `(\ref{myH})` with $\mu(t) =
\exp(-\int_{t_0}^t k(z)\,dz)$ and $Y = k(t)v + \varphi(t, x)$ (`main.tex:505–508`). -/
theorem linVelLagrangian_betaGammaPDE (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (phi : ℝ × ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (t₀ x₀ : ℝ) :
    BetaGammaPDE (⊤ : Opens SpaceTime2D) (fun u ↦ u.1.2.2)
      (fun u ↦ k u.1.1 * u.1.2.2 + phi (u.1.1, u.1.2.1))
      (fun u ↦ linVelMultiplier k t₀ u.1.1)
      (linVelLagrangian k hk phi hphi t₀ x₀).mx
      (linVelLagrangian k hk phi hphi t₀ x₀).my
      (linVelLagrangian k hk phi hphi t₀ x₀).H := by
  let mu2D : ℝ × ℝ → ℝ := fun q ↦ linVelMultiplier k t₀ q.1
  let V2D : ℝ × ℝ → ℝ := fun q ↦ linVelMultiplier k t₀ q.1 * paramInt2D phi x₀ q
  have hmu_cd := contDiff_linVelMultiplier hk t₀
  have hI_cd : ContDiff ℝ ∞ (fun p : SpaceTime2D ↦ paramInt2D phi x₀ (p.1, p.2.1)) :=
    (contDiff_paramInt2D hphi x₀).comp (contDiff_fst.prodMk contDiff_snd.fst)
  refine mech2D_betaGammaPDE_of_tx _ _ mu2D V2D
    (fun u ↦ hmu_cd.differentiable (by simp) u.1)
    (fun u ↦ (hmu_cd.mul hI_cd).differentiable (by simp) u.1)
    (fun _ ↦ by simp [linVelLagrangian, mu2D]) (fun _ ↦ rfl)
    (fun _ ↦ by simp [linVelLagrangian, mu2D, V2D, paramInt2D]; ring) (fun u ↦ ?_)
  have hmut := dtPart_linVelMultiplier hk t₀ u.1
  have hmux := linVelMultiplier_fderiv_x hk t₀ u.1
  have hVx : fderiv ℝ (fun p : SpaceTime2D ↦ V2D (p.1, p.2.1)) u.1 eX =
      mu2D (u.1.1, u.1.2.1) * phi (u.1.1, u.1.2.1) := by
    change fderiv ℝ ((fun p : SpaceTime2D ↦ linVelMultiplier k t₀ p.1) *
      fun p : SpaceTime2D ↦ paramInt2D phi x₀ (p.1, p.2.1)) u.1 eX = _
    rw [fderiv_mul (hmu_cd.differentiable (by simp) u.1) (hI_cd.differentiable (by simp) u.1)]
    simp only [add_apply, smul_apply, smul_eq_mul, hmux, dxPart_lift_paramInt2D hphi x₀ u.1]
    dsimp [mu2D]; ring
  change -fderiv ℝ (fun p : SpaceTime2D ↦ linVelMultiplier k t₀ p.1) u.1 eT * u.1.2.2 -
    fderiv ℝ (fun p : SpaceTime2D ↦ linVelMultiplier k t₀ p.1) u.1 eX * (u.1.2.2 ^ 2 / 2) +
    fderiv ℝ (fun p : SpaceTime2D ↦ V2D (p.1, p.2.1)) u.1 eX = _
  rw [hmut, hmux, hVx]; dsimp [mu2D]; ring

/-- Regularity $\mu(t) = \exp(-\int_{t_0}^t k(z)\,dz) \neq 0$ of `linVelLagrangian`. -/
theorem linVelLagrangian_isRegular (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (phi : ℝ × ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (t₀ x₀ : ℝ) :
    (linVelLagrangian k hk phi hphi t₀ x₀).IsRegular := by
  rw [AffineLagrangian2D.isRegular_def]
  intro u
  exact isRegular_of_coord_mu_ne_zero _ (fun w ↦ by
    rw [((betaGammaPDE_def.mp (linVelLagrangian_betaGammaPDE k hk phi hphi t₀ x₀)) w).1]
    exact Real.exp_ne_zero _) u

/-- The Euler–Lagrange equations for `linVelLagrangian` recover $\dot{x} = v$,
$\dot{v} = k(t) v + \varphi(t, x)$ (`main.tex:498–512`). -/
theorem linVelLagrangian_eulerLagrange_iff (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (phi : ℝ × ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (t₀ x₀ : ℝ)
    (u : (⊤ : Opens SpaceTime2D)) (vx vy : ℝ) :
    (linVelLagrangian k hk phi hphi t₀ x₀).EulerLagrangeEqAt u vx vy ↔
      vx = u.1.2.2 ∧ vy = k u.1.1 * u.1.2.2 + phi (u.1.1, u.1.2.1) :=
  eulerLagrangeEqAt_iff_of_betaGammaPDE _ _ _ (fun w ↦ linVelMultiplier k t₀ w.1.1)
    (linVelLagrangian_betaGammaPDE k hk phi hphi t₀ x₀) (fun _ ↦ Real.exp_ne_zero _) u vx vy

/-- Canonical Hamiltonian formulation for linear-in-velocity forces in Darboux coordinates
$(q, p) = (x, v\mu(t))$ with $\widetilde{H}(t, q, p) = \frac{p^2}{2\mu(t)} -
\mu(t)\int_{x_0}^q \varphi(t, z)\,dz$ (`main.tex:514–517`). -/
theorem linVelHamiltonian_recovery (k : ℝ → ℝ) (hk : ContDiff ℝ ∞ k)
    (phi : ℝ × ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (t₀ x₀ : ℝ)
    (u : (⊤ : Opens SpaceTime2D)) (vx vy : ℝ) :
    let L := linVelLagrangian k hk phi hphi t₀ x₀
    let Htilde : SpaceTime2D → ℝ := fun w ↦
      w.2.2 ^ 2 / (2 * linVelMultiplier k t₀ w.1) -
        linVelMultiplier k t₀ w.1 * ∫ z in x₀..w.2.1, phi (w.1, z)
    let w : SpaceTime2D := (u.1.1, u.1.2.1, -L.mx u)
    let vp : ℝ := -(dtPartOn L.mx u + dxPartOn L.mx u * vx + dyPartOn L.mx u * vy)
    w = (u.1.1, u.1.2.1, u.1.2.2 * linVelMultiplier k t₀ u.1.1) ∧
    (∀ z : (⊤ : Opens SpaceTime2D), L.H z = Htilde (z.1.1, z.1.2.1, -L.mx z)) ∧
    (L.NormalFormAt u vx vy ↔ vx = dyPart Htilde w ∧ vp = -dxPart Htilde w) ∧
    (dyPart Htilde w = u.1.2.2 ∧
      -dxPart Htilde w = linVelMultiplier k t₀ u.1.1 * phi (u.1.1, u.1.2.1)) := by
  let mu2D : ℝ × ℝ → ℝ := fun q ↦ linVelMultiplier k t₀ q.1
  let V2D : ℝ × ℝ → ℝ := fun q ↦ linVelMultiplier k t₀ q.1 * paramInt2D phi x₀ q
  have hmu_cd := contDiff_linVelMultiplier hk t₀
  have hI_cd : ContDiff ℝ ∞ (fun p : SpaceTime2D ↦ paramInt2D phi x₀ (p.1, p.2.1)) :=
    (contDiff_paramInt2D hphi x₀).comp (contDiff_fst.prodMk contDiff_snd.fst)
  have h := mech2D_hamiltonian_recovery (linVelLagrangian k hk phi hphi t₀ x₀)
    (linVelLagrangian_isRegular k hk phi hphi t₀ x₀) mu2D V2D hmu_cd (hmu_cd.mul hI_cd)
    (fun _ ↦ by simp [linVelLagrangian, mu2D]) rfl
    (fun _ ↦ by simp [linVelLagrangian, mu2D, V2D, paramInt2D]; ring)
    (fun _ ↦ Real.exp_ne_zero _) u vx vy
  have hVx : fderiv ℝ (fun p : SpaceTime2D ↦ V2D (p.1, p.2.1)) u.1 eX =
      mu2D (u.1.1, u.1.2.1) * phi (u.1.1, u.1.2.1) := by
    change fderiv ℝ ((fun p : SpaceTime2D ↦ linVelMultiplier k t₀ p.1) *
      fun p : SpaceTime2D ↦ paramInt2D phi x₀ (p.1, p.2.1)) u.1 eX = _
    rw [fderiv_mul (hmu_cd.differentiable (by simp) u.1) (hI_cd.differentiable (by simp) u.1)]
    simp only [add_apply, smul_apply, smul_eq_mul, linVelMultiplier_fderiv_x hk t₀ u.1,
      dxPart_lift_paramInt2D hphi x₀ u.1]
    dsimp [mu2D]; ring
  rw [hVx, linVelMultiplier_fderiv_x hk t₀ u.1] at h
  simpa [linVelLagrangian, mu2D, V2D, paramInt2D] using h

/-! ### Subcase 2a: 1D Damped Harmonic Oscillator (`main.tex:519–525`) -/

private lemma hasFDerivAt_two_mul_t (b : ℝ) (p : SpaceTime2D) :
    HasFDerivAt (fun q : SpaceTime2D ↦ 2 * b * q.1) ((2 * b) • tCLM) p := by
  simpa only [tCLM, ContinuousLinearMap.coe_fst', smul_eq_mul, mul_assoc] using
    (tCLM.hasFDerivAt (x := p)).const_mul (2 * b)

private lemma dampedOscillator_betaGammaPDE (b omega : ℝ) :
    BetaGammaPDE (⊤ : Opens SpaceTime2D) (fun u ↦ u.1.2.2)
      (fun u ↦ -omega ^ 2 * u.1.2.1 - 2 * b * u.1.2.2)
      (fun u ↦ Real.exp (2 * b * u.1.1))
      (dampedOscillatorLagrangian b omega).mx
      (dampedOscillatorLagrangian b omega).my
      (dampedOscillatorLagrangian b omega).H := by
  let mu2D : ℝ × ℝ → ℝ := fun q ↦ Real.exp (2 * b * q.1)
  let V2D : ℝ × ℝ → ℝ := fun q ↦ -Real.exp (2 * b * q.1) * (omega ^ 2 * q.2 ^ 2 / 2)
  have hV_fd (p : SpaceTime2D) := (hasFDerivAt_two_mul_t b p).exp.neg.mul
    (((xCLM.hasFDerivAt (x := p)).pow 2).const_mul (omega ^ 2) |>.mul_const (2 : ℝ)⁻¹)
  refine mech2D_betaGammaPDE_of_tx (dampedOscillatorLagrangian b omega) _ mu2D V2D
    (fun u ↦ (hasFDerivAt_two_mul_t b u.1).exp.differentiableAt)
    (fun u ↦ (hV_fd u.1).differentiableAt)
    (fun _ ↦ by simp [mu2D])
    (fun _ ↦ by simp)
    (fun _ ↦ by simp only [dampedOscillatorLagrangian_H, mu2D, V2D]; ring)
    (fun u ↦ ?_)
  have hmut : fderiv ℝ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) u.1 eT =
      2 * b * mu2D (u.1.1, u.1.2.1) := by
    rw [(hasFDerivAt_two_mul_t b u.1).exp.fderiv]; simp [mu2D, smul_eq_mul]; ring
  have hmux : fderiv ℝ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) u.1 eX = 0 := by
    rw [(hasFDerivAt_two_mul_t b u.1).exp.fderiv]; simp
  have hVx : fderiv ℝ (fun p : SpaceTime2D ↦ V2D (p.1, p.2.1)) u.1 eX =
      -mu2D (u.1.1, u.1.2.1) * omega ^ 2 * u.1.2.1 := by
    change fderiv ℝ ((-fun x : SpaceTime2D ↦ Real.exp (2 * b * x.1)) *
      fun y : SpaceTime2D ↦ omega ^ 2 * xCLM y ^ 2 * (2 : ℝ)⁻¹) u.1 eX = _
    rw [(hV_fd u.1).fderiv]; simp [mu2D, tCLM, xCLM, eX_eq]; ring
  rw [hmut, hmux, hVx]; dsimp [mu2D]; ring

/-- The Euler–Lagrange equations for `dampedOscillatorLagrangian b omega` (`(\ref{lho})`) recover
the 1D damped harmonic oscillator $\dot{x} = v$, $\dot{v} = -\omega^2 x - 2 b v$
(`main.tex:519–523`). -/
theorem dampedOscillatorLagrangian_eulerLagrange_iff (b omega : ℝ)
    (u : (⊤ : Opens SpaceTime2D)) (vx vy : ℝ) :
    (dampedOscillatorLagrangian b omega).EulerLagrangeEqAt u vx vy ↔
      vx = u.1.2.2 ∧ vy = -omega ^ 2 * u.1.2.1 - 2 * b * u.1.2.2 :=
  eulerLagrangeEqAt_iff_of_betaGammaPDE _ _ _ (fun w ↦ Real.exp (2 * b * w.1.1))
    (dampedOscillator_betaGammaPDE b omega) (fun _ ↦ Real.exp_ne_zero _) u vx vy

/-- Non-conservation of the Lagrangian energy $E_L = -H = -\frac{1}{2}e^{2bt}(v^2 + \omega^2 x^2)$
along the damped harmonic oscillator SODE vector field $\Gamma$:
$\Gamma(E_L) = b\,e^{2bt}(v^2 - \omega^2 x^2)$ (`main.tex:524`). -/
theorem dampedOscillator_energy_deriv (b omega : ℝ) (u : (⊤ : Opens SpaceTime2D)) :
    let hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞
        (fun w : (⊤ : Opens SpaceTime2D) ↦ -omega ^ 2 * w.1.2.1 - 2 * b * w.1.2.2) :=
      (contDiff_const.mul contDiff_snd.fst |>.sub
        (contDiff_const.mul contDiff_snd.snd)).contMDiff.comp
        (contMDiff_subtype_val (U := ⊤))
    (sodeVectorField (fun w ↦ -omega ^ 2 * w.1.2.1 - 2 * b * w.1.2.2) hF).applyFn
        (fun w ↦ -(dampedOscillatorLagrangian b omega).H w) u =
      b * Real.exp (2 * b * u.1.1) * (u.1.2.2 ^ 2 - omega ^ 2 * u.1.2.1 ^ 2) := by
  intro hF
  have hH₀ := ((hasFDerivAt_two_mul_t b u.1).exp.mul
    (((vCLM.hasFDerivAt (x := u.1)).pow 2).add
      (((xCLM.hasFDerivAt (x := u.1)).pow 2).const_mul (omega ^ 2)) |>.mul_const (2 : ℝ)⁻¹)).neg
  have hagree (p : SpaceTime2D) (hp : p ∈ (⊤ : Opens SpaceTime2D)) :
      -(dampedOscillatorLagrangian b omega).H ⟨p, hp⟩ =
        -(Real.exp (2 * b * p.1) * ((vCLM p ^ 2 + omega ^ 2 * xCLM p ^ 2) * (2 : ℝ)⁻¹)) := by
    simp only [dampedOscillatorLagrangian_H]; dsimp [vCLM, xCLM]; ring
  have hdt : dtPartOn (fun w ↦ -(dampedOscillatorLagrangian b omega).H w) u =
      -b * Real.exp (2 * b * u.1.1) * (u.1.2.2 ^ 2 + omega ^ 2 * u.1.2.1 ^ 2) := by
    rw [dtPartOn_eq_of_hasFDerivAt hagree hH₀]; simp [smul_eq_mul, tCLM, xCLM, vCLM, eT_eq]; ring
  have hdx : dxPartOn (fun w ↦ -(dampedOscillatorLagrangian b omega).H w) u =
      -Real.exp (2 * b * u.1.1) * omega ^ 2 * u.1.2.1 := by
    rw [dxPartOn_eq_of_hasFDerivAt hagree hH₀]; simp [smul_eq_mul, tCLM, xCLM, vCLM, eX_eq]; ring
  have hdy : dyPartOn (fun w ↦ -(dampedOscillatorLagrangian b omega).H w) u =
      -Real.exp (2 * b * u.1.1) * u.1.2.2 := by
    rw [dyPartOn_eq_of_hasFDerivAt hagree hH₀]; simp [smul_eq_mul, tCLM, xCLM, vCLM, eY_eq]
  simp only [VectorField3D.applyFn_apply, sodeVectorField_vt, sodeVectorField_vx,
    sodeVectorField_vy, hdt, hdx, hdy]
  ring

/-- Explicit non-conservation witness for the 1D damped harmonic oscillator energy
$E_L = -H = -\frac{1}{2}e^{2bt}(v^2 + \omega^2 x^2)$ when $b \neq 0$: at $u = (0, 0, 1)$,
$\Gamma(E_L)(u) = b \neq 0$ (`main.tex:524`). -/
theorem dampedOscillator_energy_not_conserved (b omega : ℝ) (hb : b ≠ 0) :
    let hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞
        (fun w : (⊤ : Opens SpaceTime2D) ↦ -omega ^ 2 * w.1.2.1 - 2 * b * w.1.2.2) :=
      (contDiff_const.mul contDiff_snd.fst |>.sub
        (contDiff_const.mul contDiff_snd.snd)).contMDiff.comp
        (contMDiff_subtype_val (U := ⊤))
    ∃ u : (⊤ : Opens SpaceTime2D),
      (sodeVectorField (fun w ↦ -omega ^ 2 * w.1.2.1 - 2 * b * w.1.2.2) hF).applyFn
        (fun w ↦ -(dampedOscillatorLagrangian b omega).H w) u ≠ 0 := by
  intro hF
  refine ⟨⟨(0, 0, 1), trivial⟩, ?_⟩
  rw [dampedOscillator_energy_deriv b omega ⟨(0, 0, 1), trivial⟩]
  simpa using hb

/-! ### Subcase 2b: 3D Isotropic Damped Harmonic Oscillator (`main.tex:526–534`) -/

private def proj6CLM (i : Fin 6) : PhasePoint 6 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i).comp
    (ContinuousLinearMap.snd ℝ ℝ (Fin 6 → ℝ))

@[simp] private lemma proj6CLM_eT (i : Fin 6) : proj6CLM i (eT_m 6) = 0 := by
  simp [proj6CLM, eT_m_eq]

@[simp] private lemma proj6CLM_eX (i j : Fin 6) :
    proj6CLM i (eX_m j) = if i = j then 1 else 0 := by
  simp only [proj6CLM, eX_m_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma contMDiff_phaseCoord6 (i : Fin 6) :
    ContMDiff 𝓘(ℝ, PhasePoint 6) 𝓘(ℝ, ℝ) ∞
      (fun u : (⊤ : Opens (PhasePoint 6)) ↦ u.1.2 i) :=
  ((proj6CLM i).contDiff.contMDiff).comp (contMDiff_subtype_val (U := ⊤))

private lemma contMDiff_exp6 (b : ℝ) :
    ContMDiff 𝓘(ℝ, PhasePoint 6) 𝓘(ℝ, ℝ) ∞
      (fun u : (⊤ : Opens (PhasePoint 6)) ↦ Real.exp (2 * b * u.1.1)) :=
  (Real.contDiff_exp.comp ((contDiff_const (c := 2 * b)).mul contDiff_fst)).contMDiff.comp
    (contMDiff_subtype_val (U := ⊤))

private lemma forall_fin6 (P : Fin 6 → Prop) :
    (∀ i : Fin 6, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩,
   fun ⟨h0, h1, h2, h3, h4, h5⟩ i ↦ by fin_cases i <;> assumption⟩

/-- Affine-in-velocities Lagrangian
$L = e^{2bt}\bigl(-\mathbf{v}\cdot\dot{\mathbf{r}} + \frac{\mathbf{v}^2}{2} +
\frac{1}{2}\omega^2\mathbf{r}^2\bigr)$ on $\mathbb{R} \times \mathbb{R}^6$ for the 3D isotropic
damped harmonic oscillator $\ddot{\mathbf{r}} + 2b\dot{\mathbf{r}} + \omega^2\mathbf{r} =
\mathbf{0}$ (`main.tex:527–533`), with coordinates `(r₀, r₁, r₂, v₀, v₁, v₂)`. -/
def dampedOscillator3DLagrangian (b omega : ℝ) :
    AffineLagrangianMD (⊤ : Opens (PhasePoint 6)) where
  m_coeff
    | 0, u => -Real.exp (2 * b * u.1.1) * u.1.2 3
    | 1, u => -Real.exp (2 * b * u.1.1) * u.1.2 4
    | 2, u => -Real.exp (2 * b * u.1.1) * u.1.2 5
    | 3, _ => 0
    | 4, _ => 0
    | 5, _ => 0
  H u := Real.exp (2 * b * u.1.1) *
    ((u.1.2 3 ^ 2 + u.1.2 4 ^ 2 + u.1.2 5 ^ 2 +
      omega ^ 2 * (u.1.2 0 ^ 2 + u.1.2 1 ^ 2 + u.1.2 2 ^ 2)) / 2)
  m_smooth i := by
    fin_cases i
    · exact (contMDiff_exp6 b).neg.mul (contMDiff_phaseCoord6 3)
    · exact (contMDiff_exp6 b).neg.mul (contMDiff_phaseCoord6 4)
    · exact (contMDiff_exp6 b).neg.mul (contMDiff_phaseCoord6 5)
    · exact contMDiff_const
    · exact contMDiff_const
    · exact contMDiff_const
  H_smooth := by
    have hv : ContMDiff 𝓘(ℝ, PhasePoint 6) 𝓘(ℝ, ℝ) ∞
        (fun u : (⊤ : Opens (PhasePoint 6)) ↦ u.1.2 3 ^ 2 + u.1.2 4 ^ 2 + u.1.2 5 ^ 2) :=
      ((contMDiff_phaseCoord6 3).pow 2).add ((contMDiff_phaseCoord6 4).pow 2) |>.add
        ((contMDiff_phaseCoord6 5).pow 2)
    have hr : ContMDiff 𝓘(ℝ, PhasePoint 6) 𝓘(ℝ, ℝ) ∞
        (fun u : (⊤ : Opens (PhasePoint 6)) ↦ u.1.2 0 ^ 2 + u.1.2 1 ^ 2 + u.1.2 2 ^ 2) :=
      ((contMDiff_phaseCoord6 0).pow 2).add ((contMDiff_phaseCoord6 1).pow 2) |>.add
        ((contMDiff_phaseCoord6 2).pow 2)
    exact (contMDiff_exp6 b).mul ((hv.add (contMDiff_const.mul hr)).div_const 2)

private lemma dampedOscillator3D_m_deriv (b omega : ℝ) (u : (⊤ : Opens (PhasePoint 6)))
    (i j : Fin 6) :
    dtPartOnMD ((dampedOscillator3DLagrangian b omega).m_coeff i) u =
      (match i with
       | 0 => -2 * b * Real.exp (2 * b * u.1.1) * u.1.2 3
       | 1 => -2 * b * Real.exp (2 * b * u.1.1) * u.1.2 4
       | 2 => -2 * b * Real.exp (2 * b * u.1.1) * u.1.2 5
       | 3 => 0 | 4 => 0 | 5 => 0) ∧
    dxPartOnMD j ((dampedOscillator3DLagrangian b omega).m_coeff i) u =
      (match i with
       | 0 => -Real.exp (2 * b * u.1.1) * (if 3 = j then 1 else 0)
       | 1 => -Real.exp (2 * b * u.1.1) * (if 4 = j then 1 else 0)
       | 2 => -Real.exp (2 * b * u.1.1) * (if 5 = j then 1 else 0)
       | 3 => 0 | 4 => 0 | 5 => 0) := by
  have h_lin : HasFDerivAt (fun p : PhasePoint 6 ↦ 2 * b * p.1)
      ((2 * b) • ContinuousLinearMap.fst ℝ ℝ (Fin 6 → ℝ)) u.1 := by
    simpa only [ContinuousLinearMap.coe_fst', smul_eq_mul, mul_assoc] using
      ((ContinuousLinearMap.fst ℝ ℝ (Fin 6 → ℝ)).hasFDerivAt (x := u.1)).const_mul (2 * b)
  fin_cases i <;> constructor
  · rw [dtPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ rfl) ((h_lin.exp.neg).mul (proj6CLM 3).hasFDerivAt)]
    simp [smul_eq_mul, proj6CLM, eT_m_eq]; ring
  · rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ rfl)
      ((h_lin.exp.neg).mul (proj6CLM 3).hasFDerivAt) j]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, proj6CLM_eX]
    rw [eX_m_eq]; dsimp; split_ifs <;> ring
  · rw [dtPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ rfl) ((h_lin.exp.neg).mul (proj6CLM 4).hasFDerivAt)]
    simp [smul_eq_mul, proj6CLM, eT_m_eq]; ring
  · rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ rfl)
      ((h_lin.exp.neg).mul (proj6CLM 4).hasFDerivAt) j]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, proj6CLM_eX]
    rw [eX_m_eq]; dsimp; split_ifs <;> ring
  · rw [dtPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ rfl) ((h_lin.exp.neg).mul (proj6CLM 5).hasFDerivAt)]
    simp [smul_eq_mul, proj6CLM, eT_m_eq]; ring
  · rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ rfl)
      ((h_lin.exp.neg).mul (proj6CLM 5).hasFDerivAt) j]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, proj6CLM_eX]
    rw [eX_m_eq]; dsimp; split_ifs <;> ring
  all_goals
    first
    | (rw [dtPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ rfl) (hasFDerivAt_const (0 : ℝ) u.1)]; simp)
    | (rw [dxPartOnMD_eq_of_hasFDerivAt (fun _ _ ↦ rfl) (hasFDerivAt_const (0 : ℝ) u.1) j]; simp)

/-- Birkhoff's first-order Euler–Lagrange equations for the 3D isotropic damped harmonic
oscillator (`main.tex:527–533`): $\dot{r}_k = v_k$ and $\dot{v}_k = -2b v_k - \omega^2 r_k$
for $k = 0, 1, 2$. -/
theorem dampedOscillator3DLagrangian_birkhoff_iff (b omega : ℝ)
    (u : (⊤ : Opens (PhasePoint 6))) (v : Fin 6 → ℝ) :
    (dampedOscillator3DLagrangian b omega).BirkhoffEqAt u v ↔
      (v 0 = u.1.2 3 ∧ v 1 = u.1.2 4 ∧ v 2 = u.1.2 5) ∧
      (v 3 = -2 * b * u.1.2 3 - omega ^ 2 * u.1.2 0 ∧
       v 4 = -2 * b * u.1.2 4 - omega ^ 2 * u.1.2 1 ∧
       v 5 = -2 * b * u.1.2 5 - omega ^ 2 * u.1.2 2) := by
  have h_lin : HasFDerivAt (fun p : PhasePoint 6 ↦ 2 * b * p.1)
      ((2 * b) • ContinuousLinearMap.fst ℝ ℝ (Fin 6 → ℝ)) u.1 := by
    simpa only [ContinuousLinearMap.coe_fst', smul_eq_mul, mul_assoc] using
      ((ContinuousLinearMap.fst ℝ ℝ (Fin 6 → ℝ)).hasFDerivAt (x := u.1)).const_mul (2 * b)
  have hq := (((((proj6CLM 3).hasFDerivAt (x := u.1)).pow 2).add
    ((((proj6CLM 4).hasFDerivAt (x := u.1)).pow 2).add
      (((proj6CLM 5).hasFDerivAt (x := u.1)).pow 2))).add
    ((((((proj6CLM 0).hasFDerivAt (x := u.1)).pow 2).add
      ((((proj6CLM 1).hasFDerivAt (x := u.1)).pow 2).add
        (((proj6CLM 2).hasFDerivAt (x := u.1)).pow 2))).const_mul (omega ^ 2)))).mul_const
    (2 : ℝ)⁻¹
  have hagree (p : PhasePoint 6) (hp : p ∈ (⊤ : Opens (PhasePoint 6))) :
      (dampedOscillator3DLagrangian b omega).H ⟨p, hp⟩ =
        Real.exp (2 * b * p.1) *
          (((proj6CLM 3 p ^ 2 + (proj6CLM 4 p ^ 2 + proj6CLM 5 p ^ 2)) +
            omega ^ 2 * (proj6CLM 0 p ^ 2 + (proj6CLM 1 p ^ 2 + proj6CLM 2 p ^ 2))) *
            (2 : ℝ)⁻¹) := by
    change Real.exp (2 * b * p.1) *
      ((p.2 3 ^ 2 + p.2 4 ^ 2 + p.2 5 ^ 2 +
        omega ^ 2 * (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2)) / 2) = _
    dsimp [proj6CLM]; ring
  have hH (j : Fin 6) : dxPartOnMD j (dampedOscillator3DLagrangian b omega).H u =
      Real.exp (2 * b * u.1.1) *
        (u.1.2 3 * (if 3 = j then 1 else 0) + u.1.2 4 * (if 4 = j then 1 else 0) +
         u.1.2 5 * (if 5 = j then 1 else 0) +
         omega ^ 2 * (u.1.2 0 * (if 0 = j then 1 else 0) + u.1.2 1 * (if 1 = j then 1 else 0) +
           u.1.2 2 * (if 2 = j then 1 else 0))) := by
    rw [dxPartOnMD_eq_of_hasFDerivAt hagree (h_lin.exp.mul hq) j]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_fst',
      proj6CLM_eX, eq_comm]
    rw [eX_m_eq]; dsimp [proj6CLM]; ring
  have hm1 (i : Fin 6) := (dampedOscillator3D_m_deriv b omega u i 0).1
  have hm2 (i j : Fin 6) := (dampedOscillator3D_m_deriv b omega u i j).2
  rw [AffineLagrangianMD.birkhoffEqAt_def, forall_fin6]
  simp only [Fin.sum_univ_six, AffineLagrangianMD.muMat_def, AffineLagrangianMD.wVec_def,
    hm1, hm2, hH]
  norm_num
  have hexp : Real.exp (2 * b * u.1.1) ≠ 0 := Real.exp_ne_zero _
  constructor
  · rintro ⟨e0, e1, e2, e3, e4, e5⟩
    exact ⟨⟨e3, e4, e5⟩,
      mul_left_cancel₀ hexp (by linarith), mul_left_cancel₀ hexp (by linarith),
      mul_left_cancel₀ hexp (by linarith)⟩
  · rintro ⟨⟨hv0, hv1, hv2⟩, hv3, hv4, hv5⟩
    rw [hv0, hv1, hv2, hv3, hv4, hv5]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-! ### Subcase 2c: Lane–Emden and General Emden Equations (`main.tex:536–553`) -/

/-- Open domain $\{(t, x, v) \in \mathbb{R} \times \mathbb{R}^2 : t \neq 0\}$ on which the
Lane–Emden equation (`(\ref{lemq})`) is defined (`main.tex:536–545`). -/
def timeNonzero2D : Opens SpaceTime2D where
  carrier := {p : SpaceTime2D | p.1 ≠ 0}
  is_open' := isOpen_ne.preimage continuous_fst

/-- Affine-in-velocities Lagrangian $L(t, x, v, \dot{x}, \dot{v}) = t^2\bigl(-v\,\dot{x} +
\frac{v^2}{2} + \frac{x^{n+1}}{n+1}\bigr)$ for the Lane–Emden equation
$\ddot{x} + \frac{2}{t}\dot{x} + x^n = 0$ (`(\ref{lemq})`, `(\ref{llemp})`, `main.tex:537–545`). -/
def laneEmdenLagrangian (n : ℕ) : AffineLagrangian2D timeNonzero2D where
  mx u := -u.1.1 ^ 2 * u.1.2.2
  my _ := 0
  H u := u.1.1 ^ 2 * (u.1.2.2 ^ 2 / 2 + u.1.2.1 ^ (n + 1) / (n + 1 : ℝ))
  mx_smooth := ((md_tOn timeNonzero2D).pow 2).neg.mul (md_vOn timeNonzero2D)
  my_smooth := contMDiff_const
  H_smooth := ((md_tOn timeNonzero2D).pow 2).mul
    (((md_vOn timeNonzero2D).pow 2 |>.div_const 2).add
      (((md_xOn timeNonzero2D).pow (n + 1)).div_const (n + 1 : ℝ)))

private lemma laneEmden_betaGammaPDE (n : ℕ) :
    BetaGammaPDE timeNonzero2D (fun u ↦ u.1.2.2)
      (fun u ↦ -(2 / u.1.1) * u.1.2.2 - u.1.2.1 ^ n)
      (fun u ↦ u.1.1 ^ 2)
      (laneEmdenLagrangian n).mx (laneEmdenLagrangian n).my (laneEmdenLagrangian n).H := by
  let mu2D : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 2
  let V2D : ℝ × ℝ → ℝ := fun q ↦ -q.1 ^ 2 * (q.2 ^ (n + 1) / (n + 1 : ℝ))
  have hmu_fd (p : SpaceTime2D) := (tCLM.hasFDerivAt (x := p)).pow 2
  have hV_fd (p : SpaceTime2D) :=
    (hmu_fd p).neg.mul (((xCLM.hasFDerivAt (x := p)).pow (n + 1)).mul_const (n + 1 : ℝ)⁻¹)
  refine mech2D_betaGammaPDE_of_tx _ _ mu2D V2D
    (fun u ↦ (hmu_fd u.1).differentiableAt) (fun u ↦ (hV_fd u.1).differentiableAt)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun u ↦ by
      change u.1.1 ^ 2 * (u.1.2.2 ^ 2 / 2 + u.1.2.1 ^ (n + 1) / (n + 1 : ℝ)) = _
      dsimp [mu2D, V2D]; ring)
    (fun u ↦ ?_)
  have ht : u.1.1 ≠ 0 := u.2
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hmut : fderiv ℝ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) u.1 eT = 2 * u.1.1 := by
    change fderiv ℝ (fun x : SpaceTime2D ↦ tCLM x ^ 2) u.1 eT = 2 * u.1.1
    rw [(hmu_fd u.1).fderiv]; simp [tCLM, eT_eq]
  have hmux : fderiv ℝ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) u.1 eX = 0 := by
    change fderiv ℝ (fun x : SpaceTime2D ↦ tCLM x ^ 2) u.1 eX = 0
    rw [(hmu_fd u.1).fderiv]; simp
  have hVx : fderiv ℝ (fun p : SpaceTime2D ↦ V2D (p.1, p.2.1)) u.1 eX =
      -u.1.1 ^ 2 * u.1.2.1 ^ n := by
    change fderiv ℝ ((-fun x : SpaceTime2D ↦ tCLM x ^ 2) *
      fun y : SpaceTime2D ↦ xCLM y ^ (n + 1) * (n + 1 : ℝ)⁻¹) u.1 eX = -u.1.1 ^ 2 * u.1.2.1 ^ n
    rw [(hV_fd u.1).fderiv]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, tCLM_eX, xCLM_eX, mul_zero]
    dsimp [tCLM, xCLM]; field_simp [hn1]; ring
  rw [hmut, hmux, hVx]; dsimp [mu2D]; field_simp [ht]; ring

/-- Regularity $\mu = t^2 \neq 0$ of `laneEmdenLagrangian` on `timeNonzero2D`. -/
theorem laneEmdenLagrangian_isRegular (n : ℕ) : (laneEmdenLagrangian n).IsRegular := by
  rw [AffineLagrangian2D.isRegular_def]
  intro u
  exact isRegular_of_coord_mu_ne_zero _ (fun w ↦ by
    rw [((betaGammaPDE_def.mp (laneEmden_betaGammaPDE n)) w).1]; exact pow_ne_zero 2 w.2) u

/-- The Euler–Lagrange equations for `laneEmdenLagrangian n` are equivalent to the Lane–Emden
system $\dot{x} = v$, $\dot{v} = -\frac{2}{t}v - x^n$ (`(\ref{lemq})`, `main.tex:537–545`). -/
theorem laneEmdenLagrangian_eulerLagrange_iff (n : ℕ) (u : timeNonzero2D) (vx vy : ℝ) :
    (laneEmdenLagrangian n).EulerLagrangeEqAt u vx vy ↔
      vx = u.1.2.2 ∧ vy = -(2 / u.1.1) * u.1.2.2 - u.1.2.1 ^ n :=
  eulerLagrangeEqAt_iff_of_betaGammaPDE _ _ _ (fun w ↦ w.1.1 ^ 2)
    (laneEmden_betaGammaPDE n) (fun w ↦ pow_ne_zero 2 w.2) u vx vy

/-- Canonical Hamiltonian formulation for the Lane–Emden equation in Darboux coordinates
$(q, p) = (x, v t^2)$ with $\widetilde{H}(t, q, p) = \frac{p^2}{2t^2} + t^2\frac{q^{n+1}}{n+1}$
(`main.tex:551–552`). -/
theorem laneEmdenHamiltonian_recovery (n : ℕ) (u : timeNonzero2D) (vx vy : ℝ) :
    let L := laneEmdenLagrangian n
    let Htilde : SpaceTime2D → ℝ := fun w ↦
      w.2.2 ^ 2 / (2 * w.1 ^ 2) + w.1 ^ 2 * w.2.1 ^ (n + 1) / (n + 1 : ℝ)
    let w : SpaceTime2D := (u.1.1, u.1.2.1, -L.mx u)
    let vp : ℝ := -(dtPartOn L.mx u + dxPartOn L.mx u * vx + dyPartOn L.mx u * vy)
    w = (u.1.1, u.1.2.1, u.1.2.2 * u.1.1 ^ 2) ∧
    (∀ z : timeNonzero2D, L.H z = Htilde (z.1.1, z.1.2.1, -L.mx z)) ∧
    (L.NormalFormAt u vx vy ↔ vx = dyPart Htilde w ∧ vp = -dxPart Htilde w) ∧
    (dyPart Htilde w = u.1.2.2 ∧ -dxPart Htilde w = -u.1.1 ^ 2 * u.1.2.1 ^ n) := by
  let mu2D : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 2
  let V2D : ℝ × ℝ → ℝ := fun q ↦ -q.1 ^ 2 * (q.2 ^ (n + 1) * (n + 1 : ℝ)⁻¹)
  have hmu_cd : ContDiff ℝ ∞ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) := contDiff_fst.pow 2
  have hV_cd : ContDiff ℝ ∞ (fun p : SpaceTime2D ↦ V2D (p.1, p.2.1)) :=
    (contDiff_fst.pow 2).neg.mul ((contDiff_snd.fst.pow (n + 1)).mul contDiff_const)
  have hV_fd (p : SpaceTime2D) :=
    ((tCLM.hasFDerivAt (x := p)).pow 2).neg.mul
      (((xCLM.hasFDerivAt (x := p)).pow (n + 1)).mul_const (n + 1 : ℝ)⁻¹)
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have h := mech2D_hamiltonian_recovery (laneEmdenLagrangian n)
    (laneEmdenLagrangian_isRegular n) mu2D V2D hmu_cd hV_cd
    (fun _ ↦ rfl) rfl
    (fun z ↦ by
      change z.1.1 ^ 2 * (z.1.2.2 ^ 2 / 2 + z.1.2.1 ^ (n + 1) / (n + 1 : ℝ)) = _
      dsimp [mu2D, V2D]; ring)
    (fun z ↦ pow_ne_zero 2 z.2) u vx vy
  have hmux : fderiv ℝ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) u.1 eX = 0 := by
    change fderiv ℝ (fun x : SpaceTime2D ↦ tCLM x ^ 2) u.1 eX = 0
    rw [(((tCLM.hasFDerivAt (x := u.1)).pow 2).fderiv)]; simp
  have hVx : fderiv ℝ (fun p : SpaceTime2D ↦ V2D (p.1, p.2.1)) u.1 eX =
      -u.1.1 ^ 2 * u.1.2.1 ^ n := by
    change fderiv ℝ ((-fun x : SpaceTime2D ↦ tCLM x ^ 2) *
      fun y : SpaceTime2D ↦ xCLM y ^ (n + 1) * (n + 1 : ℝ)⁻¹) u.1 eX = -u.1.1 ^ 2 * u.1.2.1 ^ n
    rw [(hV_fd u.1).fderiv]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, tCLM_eX, xCLM_eX, mul_zero]
    dsimp [tCLM, xCLM]; field_simp [hn1]; ring
  have h' := h
  rw [hmux, hVx] at h'
  simp only [laneEmdenLagrangian, mu2D, V2D, sub_eq_add_neg, div_eq_mul_inv,
    neg_mul, neg_neg, zero_mul, add_zero] at h'
  simpa only [laneEmdenLagrangian, sub_eq_add_neg, div_eq_mul_inv, mul_assoc, neg_mul,
    neg_neg] using h'

/-- Affine-in-velocities Lagrangian $L = \exp(\int_{t_0}^t a(z)\,dz)\bigl(-v\,\dot{x} +
\frac{v^2}{2} + b(t)\frac{x^{n+1}}{n+1}\bigr)$ for the general Emden equation
$\ddot{x} + a(t)\dot{x} + b(t)x^n = 0$ (`main.tex:547`). -/
def generalEmdenLagrangian (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (n : ℕ) (t₀ : ℝ) :
    AffineLagrangian2D (⊤ : Opens SpaceTime2D) where
  mx u := -Real.exp (∫ z in t₀..u.1.1, a z) * u.1.2.2
  my _ := 0
  H u := Real.exp (∫ z in t₀..u.1.1, a z) *
    (u.1.2.2 ^ 2 / 2 + b u.1.1 * u.1.2.1 ^ (n + 1) / (n + 1 : ℝ))
  mx_smooth := ((Real.contDiff_exp.comp (contDiff_paramInt1D ha t₀)).comp
    contDiff_fst).neg.contMDiff.comp (contMDiff_subtype_val (U := ⊤)) |>.mul (md_vOn ⊤)
  my_smooth := contMDiff_const
  H_smooth := (((Real.contDiff_exp.comp (contDiff_paramInt1D ha t₀)).comp
    contDiff_fst).contMDiff.comp (contMDiff_subtype_val (U := ⊤))).mul
      (((md_vOn ⊤).pow 2 |>.div_const 2).add
        (((hb.comp contDiff_fst).contMDiff.comp (contMDiff_subtype_val (U := ⊤)) |>.mul
          ((md_xOn ⊤).pow (n + 1))).div_const (n + 1 : ℝ)))

/-- The Euler–Lagrange equations for `generalEmdenLagrangian` recover the general Emden equation
$\dot{x} = v$, $\dot{v} = -a(t)v - b(t)x^n$ (`main.tex:547`). -/
theorem generalEmdenLagrangian_eulerLagrange_iff (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (b : ℝ → ℝ) (hb : ContDiff ℝ ∞ b) (n : ℕ) (t₀ : ℝ)
    (u : (⊤ : Opens SpaceTime2D)) (vx vy : ℝ) :
    (generalEmdenLagrangian a ha b hb n t₀).EulerLagrangeEqAt u vx vy ↔
      vx = u.1.2.2 ∧ vy = -a u.1.1 * u.1.2.2 - b u.1.1 * u.1.2.1 ^ n := by
  let k : ℝ → ℝ := fun t ↦ -a t
  let phi : ℝ × ℝ → ℝ := fun p ↦ -b p.1 * p.2 ^ n
  let L₂ := linVelLagrangian k ha.neg phi ((hb.comp contDiff_fst).neg.mul (contDiff_snd.pow n))
    t₀ 0
  have hmu_eq (t : ℝ) : linVelMultiplier k t₀ t = Real.exp (∫ z in t₀..t, a z) := by
    simp [linVelMultiplier, k, intervalIntegral.integral_neg]
  have hint_eq (t x : ℝ) : ∫ z in (0 : ℝ)..x, phi (t, z) =
      -b t * x ^ (n + 1) / (n + 1 : ℝ) := by
    have hpow : ∫ z in (0 : ℝ)..x, z ^ n = x ^ (n + 1) / (n + 1 : ℝ) := by rw [integral_pow]; simp
    have hmul : (fun z : ℝ ↦ phi (t, z)) = fun z ↦ (-b t) * z ^ n := by funext z; simp [phi]
    rw [hmul, intervalIntegral.integral_const_mul, hpow]; ring
  have hL_eq : generalEmdenLagrangian a ha b hb n t₀ = L₂ := by
    cases hL1 : generalEmdenLagrangian a ha b hb n t₀
    cases hL2 : L₂
    have hmx : (generalEmdenLagrangian a ha b hb n t₀).mx = L₂.mx := by
      funext w; simp [generalEmdenLagrangian, L₂, linVelLagrangian, hmu_eq]
    have hmy : (generalEmdenLagrangian a ha b hb n t₀).my = L₂.my := rfl
    have hH : (generalEmdenLagrangian a ha b hb n t₀).H = L₂.H := by
      funext w; simp [generalEmdenLagrangian, L₂, linVelLagrangian, hmu_eq, hint_eq]; ring
    rw [hL1, hL2] at hmx hmy hH; simp only at hmx hmy hH; subst hmx hmy hH; rfl
  rw [hL_eq, linVelLagrangian_eulerLagrange_iff]
  simp only [k, phi]; ring_nf

/-! ### Example 3: Quadratic-in-Velocity Force and Buchdahl's Equation (`main.tex:556–578`) -/

/-- Affine-in-velocities Lagrangian
$L(t, x, v, \dot{x}, \dot{v}) = e^{-\varphi(t, x)}\bigl(\frac{v^2}{2} - v\,\dot{x}\bigr) -
\int_{x_0}^x e^{-\varphi(t, z)} A(t, z)\,dz$ for $F(t, x, v) = A(t, x) + B(t, x)v + C(t, x)v^2$
with $d\varphi = B\,dt + 2C\,dx$ (`(\ref{Fquadrv})`, `(\ref{lfmu(t,x)})`, `main.tex:557–568`). -/
def quadVelLagrangian (A : ℝ × ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (phi : ℝ × ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (x₀ : ℝ) :
    AffineLagrangian2D (⊤ : Opens SpaceTime2D) where
  mx u := -Real.exp (-phi (u.1.1, u.1.2.1)) * u.1.2.2
  my _ := 0
  H u := Real.exp (-phi (u.1.1, u.1.2.1)) * (u.1.2.2 ^ 2 / 2) -
    ∫ z in x₀..u.1.2.1, Real.exp (-phi (u.1.1, z)) * A (u.1.1, z)
  mx_smooth :=
    ((Real.contDiff_exp.comp
      (hphi.comp (contDiff_fst.prodMk contDiff_snd.fst)).neg).neg.contMDiff.comp
      (contMDiff_subtype_val (U := ⊤))).mul (md_vOn ⊤)
  my_smooth := contMDiff_const
  H_smooth :=
    (((Real.contDiff_exp.comp
      (hphi.comp (contDiff_fst.prodMk contDiff_snd.fst)).neg).contMDiff.comp
      (contMDiff_subtype_val (U := ⊤))).mul ((md_vOn ⊤).pow 2 |>.div_const 2)).sub
      (((contDiff_paramInt2D ((Real.contDiff_exp.comp hphi.neg).mul hA) x₀).comp
        (contDiff_fst.prodMk contDiff_snd.fst)).contMDiff.comp (contMDiff_subtype_val (U := ⊤)))

/-- `quadVelLagrangian` solves the linear PDE system `(\ref{myH})` with $\mu = e^{-\varphi(t, x)}$
and $Y = A(t, x) + B(t, x)v + C(t, x)v^2$ (`main.tex:560–568`). -/
theorem quadVelLagrangian_betaGammaPDE (A : ℝ × ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (B C phi : ℝ × ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hB : ∀ t x, fderiv ℝ phi (t, x) (1, 0) = B (t, x))
    (hC : ∀ t x, fderiv ℝ phi (t, x) (0, 1) = 2 * C (t, x)) (x₀ : ℝ) :
    BetaGammaPDE (⊤ : Opens SpaceTime2D) (fun u ↦ u.1.2.2)
      (fun u ↦ A (u.1.1, u.1.2.1) + B (u.1.1, u.1.2.1) * u.1.2.2 +
        C (u.1.1, u.1.2.1) * u.1.2.2 ^ 2)
      (fun u ↦ Real.exp (-phi (u.1.1, u.1.2.1)))
      (quadVelLagrangian A hA phi hphi x₀).mx
      (quadVelLagrangian A hA phi hphi x₀).my
      (quadVelLagrangian A hA phi hphi x₀).H := by
  let g : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-phi q) * A q
  have hg : ContDiff ℝ ∞ g := (Real.contDiff_exp.comp hphi.neg).mul hA
  let mu2D : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-phi q)
  have hmu_cd : ContDiff ℝ ∞ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) :=
    Real.contDiff_exp.comp (hphi.comp (contDiff_fst.prodMk contDiff_snd.fst)).neg
  have hI_cd : ContDiff ℝ ∞ (fun p : SpaceTime2D ↦ paramInt2D g x₀ (p.1, p.2.1)) :=
    (contDiff_paramInt2D hg x₀).comp (contDiff_fst.prodMk contDiff_snd.fst)
  refine mech2D_betaGammaPDE_of_tx _ _ mu2D (paramInt2D g x₀)
    (fun u ↦ hmu_cd.differentiable (by simp) u.1)
    (fun u ↦ hI_cd.differentiable (by simp) u.1)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun u ↦ ?_)
  have hphi0 : HasFDerivAt phi (fderiv ℝ phi (u.1.1, u.1.2.1)) (u.1.1, u.1.2.1) :=
    (hphi.differentiable (by simp) _).hasFDerivAt
  have hmut : fderiv ℝ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) u.1 eT =
      -B (u.1.1, u.1.2.1) * mu2D (u.1.1, u.1.2.1) := by
    refine fderiv_line_eq (hmu_cd.differentiable (by simp) u.1) eT ?_
    have h1 : HasDerivAt (fun r : ℝ ↦ (u.1.1 + r, u.1.2.1)) (1, 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add u.1.1).prodMk (hasDerivAt_const (0 : ℝ) u.1.2.1)
    have hd := (((by simpa using hphi0 : HasFDerivAt _ _ (u.1.1 + 0, u.1.2.1)).comp_hasDerivAt
      0 h1).neg).exp
    simp only [Function.comp_def, hB] at hd
    convert hd using 1
    · funext r; simp [mu2D, eT_eq]
    · simp [mu2D]; ring
  have hmux : fderiv ℝ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) u.1 eX =
      -2 * C (u.1.1, u.1.2.1) * mu2D (u.1.1, u.1.2.1) := by
    refine fderiv_line_eq (hmu_cd.differentiable (by simp) u.1) eX ?_
    have h1 : HasDerivAt (fun r : ℝ ↦ (u.1.1, u.1.2.1 + r)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) u.1.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add u.1.2.1)
    have hd := (((by simpa using hphi0 : HasFDerivAt _ _ (u.1.1, u.1.2.1 + 0)).comp_hasDerivAt
      0 h1).neg).exp
    simp only [Function.comp_def, hC] at hd
    convert hd using 1
    · funext r; simp [mu2D, eX_eq]
    · simp [mu2D]; ring
  rw [hmut, hmux, dxPart_lift_paramInt2D hg x₀ u.1]; dsimp [mu2D, g]; ring

/-- Regularity $\mu = e^{-\varphi(t, x)} \neq 0$ of `quadVelLagrangian`. -/
theorem quadVelLagrangian_isRegular (A : ℝ × ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (phi : ℝ × ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (x₀ : ℝ) :
    (quadVelLagrangian A hA phi hphi x₀).IsRegular := by
  rw [AffineLagrangian2D.isRegular_def]
  intro u
  exact isRegular_of_coord_mu_ne_zero _ (fun w ↦ by
    rw [((betaGammaPDE_def.mp (quadVelLagrangian_betaGammaPDE A hA
      (fun q : ℝ × ℝ ↦ fderiv ℝ phi q (1, 0))
      (fun q : ℝ × ℝ ↦ (2 : ℝ)⁻¹ * fderiv ℝ phi q (0, 1))
      phi hphi (fun _ _ ↦ rfl) (fun _ _ ↦ by ring) x₀)) w).1]
    exact Real.exp_ne_zero _) u

/-- The Euler–Lagrange equations for `quadVelLagrangian` recover $\dot{x} = v$,
$\dot{v} = A(t, x) + B(t, x)v + C(t, x)v^2$ (`(\ref{Fquadrv})`, `main.tex:557–568`). -/
theorem quadVelLagrangian_eulerLagrange_iff (A : ℝ × ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (B C phi : ℝ × ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hB : ∀ t x, fderiv ℝ phi (t, x) (1, 0) = B (t, x))
    (hC : ∀ t x, fderiv ℝ phi (t, x) (0, 1) = 2 * C (t, x)) (x₀ : ℝ)
    (u : (⊤ : Opens SpaceTime2D)) (vx vy : ℝ) :
    (quadVelLagrangian A hA phi hphi x₀).EulerLagrangeEqAt u vx vy ↔
      vx = u.1.2.2 ∧
      vy = A (u.1.1, u.1.2.1) + B (u.1.1, u.1.2.1) * u.1.2.2 +
        C (u.1.1, u.1.2.1) * u.1.2.2 ^ 2 :=
  eulerLagrangeEqAt_iff_of_betaGammaPDE _ _ _ (fun w ↦ Real.exp (-phi (w.1.1, w.1.2.1)))
    (quadVelLagrangian_betaGammaPDE A hA B C phi hphi hB hC x₀)
    (fun _ ↦ Real.exp_ne_zero _) u vx vy

/-- For a quadratic-in-velocity force $F(t, x, v) = A(t, x) + B(t, x)v + C(t, x)v^2$ with
$d\varphi = B\,dt + 2C\,dx$, the function $\mu(t, x) = e^{-\varphi(t, x)}$ is a Jacobi multiplier
for the SODE vector field $\Gamma$ (`main.tex:557–563`). -/
theorem quadVelMultiplier_isJacobiMultiplier (A : ℝ × ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (B C phi : ℝ × ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hB : ∀ t x, fderiv ℝ phi (t, x) (1, 0) = B (t, x))
    (hC : ∀ t x, fderiv ℝ phi (t, x) (0, 1) = 2 * C (t, x)) :
    let F : (⊤ : Opens SpaceTime2D) → ℝ := fun u ↦
      A (u.1.1, u.1.2.1) + B (u.1.1, u.1.2.1) * u.1.2.2 + C (u.1.1, u.1.2.1) * u.1.2.2 ^ 2
    let hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F :=
      ((((hA.comp (contDiff_fst.prodMk contDiff_snd.fst)).add
        ((((funext fun p : ℝ × ℝ ↦ hB p.1 p.2 :
            (fun p : ℝ × ℝ ↦ fderiv ℝ phi p (1, 0)) = B) ▸
          ((hphi.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)).comp
            (contDiff_fst.prodMk contDiff_snd.fst)).mul
          contDiff_snd.snd)).add
        ((((funext fun p : ℝ × ℝ ↦ show (2 : ℝ)⁻¹ * fderiv ℝ phi p (0, 1) = C p by
            rw [hC p.1 p.2]; ring :
            (fun p : ℝ × ℝ ↦ (2 : ℝ)⁻¹ * fderiv ℝ phi p (0, 1)) = C) ▸
          (contDiff_const.mul
            ((hphi.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const))).comp
            (contDiff_fst.prodMk contDiff_snd.fst)).mul
          (contDiff_snd.snd.pow 2))).contMDiff).comp (contMDiff_subtype_val (U := ⊤))
    IsJacobiMultiplier (sodeVectorField F hF) (fun u ↦ Real.exp (-phi (u.1.1, u.1.2.1))) := by
  intro F hF
  exact isJacobiMultiplier_sode_of_betaGammaPDE (quadVelLagrangian A hA phi hphi 0)
    (quadVelLagrangian_isRegular A hA phi hphi 0) _ _ hF
    (quadVelLagrangian_betaGammaPDE A hA B C phi hphi hB hC 0)

/-- Open domain $\{(t, x, v) \in \mathbb{R} \times \mathbb{R}^2 : t \neq 0,\, x \neq 0\}$ on
which Buchdahl's General Relativity equation (`main.tex:570–578`) is defined. -/
def buchdahlDomain2D : Opens SpaceTime2D where
  carrier := {p : SpaceTime2D | p.1 ≠ 0 ∧ p.2.1 ≠ 0}
  is_open' := (isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd.fst)

@[simp]
lemma mem_buchdahlDomain2D (p : SpaceTime2D) :
    p ∈ buchdahlDomain2D ↔ p.1 ≠ 0 ∧ p.2.1 ≠ 0 := by
  rw [buchdahlDomain2D]
  rfl

lemma buchdahlDomain2D_t_ne_zero (u : buchdahlDomain2D) : u.1.1 ≠ 0 :=
  ((mem_buchdahlDomain2D u.1).mp u.2).1

lemma buchdahlDomain2D_x_ne_zero (u : buchdahlDomain2D) : u.1.2.1 ≠ 0 :=
  ((mem_buchdahlDomain2D u.1).mp u.2).2

/-- Affine-in-velocities Lagrangian $L(t, x, v, \dot{x}, \dot{v}) = \frac{1}{t x^6}\bigl(
\frac{v^2}{2} - v\,\dot{x}\bigr)$ for Buchdahl's equation $\ddot{x} = \frac{3\dot{x}^2}{x} +
\frac{\dot{x}}{t}$ (`main.tex:570–577`). -/
def buchdahlLagrangian : AffineLagrangian2D buchdahlDomain2D where
  mx u := -(u.1.1 * u.1.2.1 ^ 6)⁻¹ * u.1.2.2
  my _ := 0
  H u := (u.1.1 * u.1.2.1 ^ 6)⁻¹ * (u.1.2.2 ^ 2 / 2)
  mx_smooth :=
    ((((md_tOn buchdahlDomain2D).mul ((md_xOn buchdahlDomain2D).pow 6)).inv₀
      (fun u : buchdahlDomain2D ↦ mul_ne_zero u.2.1 (pow_ne_zero 6 u.2.2))).neg.mul
      (md_vOn buchdahlDomain2D))
  my_smooth := contMDiff_const
  H_smooth :=
    ((((md_tOn buchdahlDomain2D).mul ((md_xOn buchdahlDomain2D).pow 6)).inv₀
      (fun u : buchdahlDomain2D ↦ mul_ne_zero u.2.1 (pow_ne_zero 6 u.2.2))).mul
      (((md_vOn buchdahlDomain2D).pow 2).div_const 2))

private lemma buchdahl_betaGammaPDE :
    BetaGammaPDE buchdahlDomain2D (fun u ↦ u.1.2.2)
      (fun u ↦ 3 * u.1.2.2 ^ 2 / u.1.2.1 + u.1.2.2 / u.1.1)
      (fun u ↦ 1 / (u.1.1 * u.1.2.1 ^ 6))
      buchdahlLagrangian.mx buchdahlLagrangian.my buchdahlLagrangian.H := by
  let mu2D : ℝ × ℝ → ℝ := fun q ↦ (q.1 * q.2 ^ 6)⁻¹
  have hdenom (u : buchdahlDomain2D) :
      HasFDerivAt (fun p : SpaceTime2D ↦ tCLM p * xCLM p ^ 6)
        (tCLM u.1 • ((6 • xCLM u.1 ^ 5) • xCLM) + xCLM u.1 ^ 6 • tCLM) u.1 :=
    (tCLM.hasFDerivAt (x := u.1)).mul ((xCLM.hasFDerivAt (x := u.1)).pow 6)
  have hmu_fd (u : buchdahlDomain2D) :=
    (hasFDerivAt_inv (mul_ne_zero u.2.1 (pow_ne_zero 6 u.2.2))).comp u.1 (hdenom u)
  have hmu_one_div : (fun u : buchdahlDomain2D ↦ 1 / (u.1.1 * u.1.2.1 ^ 6)) =
      (fun u ↦ mu2D (u.1.1, u.1.2.1)) :=
    funext fun u ↦ one_div _
  rw [hmu_one_div]
  refine mech2D_betaGammaPDE_of_tx buchdahlLagrangian _
    mu2D (fun _ ↦ 0)
    (fun u ↦ (hmu_fd u).differentiableAt) (fun _ ↦ differentiableAt_const 0)
    (fun u ↦ by simp [buchdahlLagrangian, mu2D]) (fun _ ↦ rfl)
    (fun u ↦ by simp [buchdahlLagrangian, mu2D]) (fun u ↦ ?_)
  have ht : u.1.1 ≠ 0 := u.2.1
  have hx : u.1.2.1 ≠ 0 := u.2.2
  have hmut : fderiv ℝ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) u.1 eT =
      -(u.1.1 ^ 2 * u.1.2.1 ^ 6)⁻¹ := by
    change fderiv ℝ ((fun x ↦ x⁻¹) ∘ fun p : SpaceTime2D ↦ tCLM p * xCLM p ^ 6) u.1 eT = _
    rw [(hmu_fd u).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, add_apply, smul_eq_mul, tCLM_eT, xCLM_eT, mul_zero, mul_one]
    dsimp [tCLM, xCLM]; field_simp [ht, hx]; ring
  have hmux : fderiv ℝ (fun p : SpaceTime2D ↦ mu2D (p.1, p.2.1)) u.1 eX =
      -6 * (u.1.1 * u.1.2.1 ^ 7)⁻¹ := by
    change fderiv ℝ ((fun x ↦ x⁻¹) ∘ fun p : SpaceTime2D ↦ tCLM p * xCLM p ^ 6) u.1 eX = _
    rw [(hmu_fd u).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, add_apply, smul_eq_mul, tCLM_eX, xCLM_eX, mul_zero, mul_one]
    dsimp [tCLM, xCLM]; field_simp [ht, hx]; ring
  rw [hmut, hmux, (hasFDerivAt_const (0 : ℝ) u.1).fderiv]
  dsimp [mu2D]; simp only [zero_apply]
  field_simp [ht, hx]; ring

/-- Regularity $\mu = \frac{1}{t x^6} \neq 0$ of `buchdahlLagrangian` on `buchdahlDomain2D`. -/
theorem buchdahlLagrangian_isRegular : buchdahlLagrangian.IsRegular := by
  rw [AffineLagrangian2D.isRegular_def]
  intro u
  exact isRegular_of_coord_mu_ne_zero _ (fun w ↦ by
    rw [((betaGammaPDE_def.mp buchdahl_betaGammaPDE) w).1]
    exact one_div_ne_zero (mul_ne_zero w.2.1 (pow_ne_zero 6 w.2.2))) u

/-- The Euler–Lagrange equations for `buchdahlLagrangian` recover Buchdahl's equation
$\dot{x} = v$, $\dot{v} = \frac{3 v^2}{x} + \frac{v}{t}$ (`main.tex:570–577`). -/
theorem buchdahlLagrangian_eulerLagrange_iff (u : buchdahlDomain2D) (vx vy : ℝ) :
    buchdahlLagrangian.EulerLagrangeEqAt u vx vy ↔
      vx = u.1.2.2 ∧ vy = 3 * u.1.2.2 ^ 2 / u.1.2.1 + u.1.2.2 / u.1.1 :=
  eulerLagrangeEqAt_iff_of_betaGammaPDE _ _ _ (fun w ↦ 1 / (w.1.1 * w.1.2.1 ^ 6))
    buchdahl_betaGammaPDE (fun w ↦ one_div_ne_zero (mul_ne_zero w.2.1 (pow_ne_zero 6 w.2.2)))
    u vx vy

/-- For Buchdahl's General Relativity equation $\ddot{x} = \frac{3\dot{x}^2}{x} + \frac{\dot{x}}{t}$
on `buchdahlDomain2D`, the function $\mu(t, x) = \frac{1}{t x^6}$ is a Jacobi multiplier for the
SODE vector field $\Gamma$ (`main.tex:570–577`). -/
theorem buchdahlMultiplier_isJacobiMultiplier :
    let hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞
        (fun u : buchdahlDomain2D ↦ 3 * u.1.2.2 ^ 2 / u.1.2.1 + u.1.2.2 / u.1.1) :=
      (((contDiff_const (c := (3 : ℝ))).mul (contDiff_snd.snd.pow 2)).contMDiff.comp
        (contMDiff_subtype_val (U := buchdahlDomain2D))).mul
        ((contDiff_snd.fst.contMDiff.comp (contMDiff_subtype_val (U := buchdahlDomain2D))).inv₀
          buchdahlDomain2D_x_ne_zero) |>.add
        ((contDiff_snd.snd.contMDiff.comp (contMDiff_subtype_val (U := buchdahlDomain2D))).mul
          ((contDiff_fst.contMDiff.comp (contMDiff_subtype_val (U := buchdahlDomain2D))).inv₀
            buchdahlDomain2D_t_ne_zero))
    IsJacobiMultiplier
      (sodeVectorField (fun u : buchdahlDomain2D ↦ 3 * u.1.2.2 ^ 2 / u.1.2.1 + u.1.2.2 / u.1.1) hF)
      (fun u : buchdahlDomain2D ↦ 1 / (u.1.1 * u.1.2.1 ^ 6)) := by
  intro hF
  exact isJacobiMultiplier_sode_of_betaGammaPDE buchdahlLagrangian buchdahlLagrangian_isRegular
    _ _ hF buchdahl_betaGammaPDE

end Papers.arxiv_2211_14264
