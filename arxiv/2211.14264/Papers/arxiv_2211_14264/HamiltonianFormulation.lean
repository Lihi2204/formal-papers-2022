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

public import Papers.arxiv_2211_14264.AffineLagrangian
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Closed

/-!
# Time-Dependent Hamiltonian Formulation for Affine Lagrangians

This module formalizes Section 3 ("Hamiltonian formulation", `main.tex:246–276`) and the
Bateman–Caldirola damped harmonic oscillator Hamiltonian example (`main.tex:524`) of Cariñena
and Fernández-Núñez (`arXiv:2211.14264v1`).

## Main declarations

* `Papers.arxiv_2211_14264.AffineLagrangian2D.betaZero`: the closed 2-form
  $\beta_0 = dm_x \wedge dx + dm_y \wedge dy \in \Omega^2(U)$ satisfying
  $d\lambda = \beta_0 + dH \wedge dt$.
* `Papers.arxiv_2211_14264.IsRankTwoForm` and
  `Papers.arxiv_2211_14264.IsTimeDependentHamiltonianFor`: rank-two closed 2-form condition
  for time-dependent Hamiltonian formulations $(\omega, \widetilde{H})$ (`main.tex:251–254`).
* `Papers.arxiv_2211_14264.AffineLagrangian2D.isTimeDependentHamiltonianPair`: in the regular
  case $\mu \neq 0$, $(\beta_0, H)$ is a time-dependent Hamiltonian pair for the dynamical
  vector field $\Gamma$ with $\omega_H = \beta_0 + dH \wedge dt = d\lambda$.
* `Papers.arxiv_2211_14264.AffineLagrangian2D.gaugeEliminateMy`,
  `exists_gaugeEliminateMy_of_yStarConvex`, and `exists_gaugeEliminateMy_top`: gauge reduction
  eliminating $m_y$ via $\lambda' = \lambda + df$ with $m_y + \partial_y f = 0$.
* `Papers.arxiv_2211_14264.AffineLagrangian2D.normalFormAt_iff_hamiltonsEquations`: Darboux
  canonical variables $(q, p) = (x, -m_x)$ when $m_y = 0$, recovering Hamilton's equations
  $\dot{q} = \partial_p \widetilde{H}$ and $\dot{p} = -\partial_q \widetilde{H}$.
* `Papers.arxiv_2211_14264.batemanCaldirolaHamiltonian` and
  `dampedOscillator_hamiltonsEquations`: concrete Bateman–Caldirola Hamiltonian formulation
  $\widetilde{H}(t, q, p) = \frac{1}{2}(p^2 e^{-2bt} + \omega^2 e^{2bt} q^2)$ for
  `dampedOscillatorLagrangian` (`(\ref{lho})`).

## Source correspondence

* Section 3 (`main.tex:246–276`) and Section 5 (`main.tex:524`) of `arXiv:2211.14264v1`.
-/

public section

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TauCeti
open scoped Manifold Topology ContDiff Interval

namespace Papers.arxiv_2211_14264

/-! ### The Closed 2-Form $\beta_0$ and Time-Dependent Hamiltonian Pair -/

namespace AffineLagrangian2D

variable {U : Opens SpaceTime2D} (L : AffineLagrangian2D U)

/-- The 2-form $\beta_0 = dm_x \wedge dx + dm_y \wedge dy \in \Omega^2(U)$
(Section 3, `main.tex:261`). -/
def betaZero : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 2 :=
  SmoothForm.wedge (dSmoothFn L.mx L.mx_smooth) (dxForm U) +
    SmoothForm.wedge (dSmoothFn L.my L.my_smooth) (dyForm U)

/-- Coordinate evaluation of $\beta_0 = dm_x \wedge dx + dm_y \wedge dy$ on a pair of tangent
vectors `(v₀, v₁)`. -/
lemma betaZero_apply (u : U) (v₀ v₁ : TangentSpace 𝓘(ℝ, SpaceTime2D) u) :
    L.betaZero.1 u ![v₀, v₁] =
      dtPartOn L.mx u * (v₀.1 * v₁.2.1 - v₁.1 * v₀.2.1) +
        dtPartOn L.my u * (v₀.1 * v₁.2.2 - v₁.1 * v₀.2.2) +
        (dxPartOn L.my u - dyPartOn L.mx u) * (v₀.2.1 * v₁.2.2 - v₁.2.1 * v₀.2.2) := by
  simp only [betaZero, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, SmoothForm.coe_wedge, RoughForm.wedge_apply_one_one,
    dSmoothFn_apply, dxForm_apply, dyForm_apply, Matrix.cons_val_zero]
  ring

private lemma dtForm_isClosed (U : Opens SpaceTime2D) : (dtForm U).IsClosed := by
  have heq : dtForm U = SmoothForm.mpullback (Subtype.val : U → SpaceTime2D)
      contMDiff_subtype_val (SmoothForm.const dtCLM) := by
    ext u v
    rw [dtForm_apply, SmoothForm.mpullback_apply, SmoothForm.const_apply]
    simp only [TauCeti.Manifold.mfderiv_subtype_val, TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
      NormedSpace.fromTangentSpace, ContinuousLinearEquiv.coe_coe, dtCLM_apply]
    rfl
  rw [heq]
  exact (SmoothForm.isClosed_const dtCLM).mpullback
    (Subtype.val : U → SpaceTime2D) contMDiff_subtype_val

private lemma dxForm_isClosed (U : Opens SpaceTime2D) : (dxForm U).IsClosed := by
  have heq : dxForm U = SmoothForm.mpullback (Subtype.val : U → SpaceTime2D)
      contMDiff_subtype_val (SmoothForm.const dxCLM) := by
    ext u v
    rw [dxForm_apply, SmoothForm.mpullback_apply, SmoothForm.const_apply]
    simp only [TauCeti.Manifold.mfderiv_subtype_val, TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
      NormedSpace.fromTangentSpace, ContinuousLinearEquiv.coe_coe, dxCLM_apply]
    rfl
  rw [heq]
  exact (SmoothForm.isClosed_const dxCLM).mpullback
    (Subtype.val : U → SpaceTime2D) contMDiff_subtype_val

private lemma dyForm_isClosed (U : Opens SpaceTime2D) : (dyForm U).IsClosed := by
  have heq : dyForm U = SmoothForm.mpullback (Subtype.val : U → SpaceTime2D)
      contMDiff_subtype_val (SmoothForm.const dyCLM) := by
    ext u v
    rw [dyForm_apply, SmoothForm.mpullback_apply, SmoothForm.const_apply]
    simp only [TauCeti.Manifold.mfderiv_subtype_val, TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
      NormedSpace.fromTangentSpace, ContinuousLinearEquiv.coe_coe, dyCLM_apply]
    rfl
  rw [heq]
  exact (SmoothForm.isClosed_const dyCLM).mpullback
    (Subtype.val : U → SpaceTime2D) contMDiff_subtype_val

private lemma dSmoothFn_coe {U : Opens SpaceTime2D} (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f) :
    (dSmoothFn f hf).1 = mextDeriv (RoughForm.ofFunction 𝓘(ℝ, SpaceTime2D) f) := by
  funext u
  ext v
  have hv : v = ![v 0] := by funext i; fin_cases i; rfl
  rw [hv, mextDeriv_ofFunction_apply, dSmoothFn_apply]
  have hd : MDifferentiableAt 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) f u :=
    (hf u).mdifferentiableAt (by simp)
  rw [hd.mfderiv]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ, Matrix.cons_val_zero]
  have hpt : (extChartAt 𝓘(ℝ, SpaceTime2D) u) u = u.1 := rfl
  rw [hpt, (writtenInExtChartAt_opens_eventuallyEq f u).fderiv_eq]
  let w : SpaceTime2D := v 0
  change w.1 * dtPartOn f u + w.2.1 * dxPartOn f u + w.2.2 * dyPartOn f u =
    fderiv ℝ (extendByZeroFn f) u.1 w
  rw [fderiv_spaceTime2D_apply (extendByZeroFn f) u.1, dtPartOn_apply, dxPartOn_apply,
    dyPartOn_apply, dtPart_apply, dxPart_apply, dyPart_apply]

private lemma mextDeriv_wedge_dSmoothFn_of_isClosed {U : Opens SpaceTime2D} (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f)
    {ψ : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 1} (hψ : ψ.IsClosed) :
    (SmoothForm.wedge (dSmoothFn f hf) ψ).IsClosed := by
  rw [SmoothForm.isClosed_def] at hψ ⊢
  funext u
  ext v
  rw [SmoothForm.coe_wedge, SmoothForm.mextDeriv_wedge_apply]
  let f0 : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 0 :=
    ⟨RoughForm.ofFunction 𝓘(ℝ, SpaceTime2D) f,
      (isSmoothForm_ofFunction_iff.mpr hf).mem_smoothBundleForms⟩
  have hd2 : mextDeriv (dSmoothFn f hf).1 = 0 := by
    rw [dSmoothFn_coe]
    exact SmoothForm.mextDeriv_mextDeriv f0
  rw [hd2, hψ]
  simp

/-- The 2-form $\beta_0 = dm_x \wedge dx + dm_y \wedge dy$ is closed: $d\beta_0 = 0$
(Section 3, `main.tex:262`). -/
theorem mextDeriv_betaZero_eq_zero : mextDeriv L.betaZero.1 = 0 := by
  have h1 := mextDeriv_wedge_dSmoothFn_of_isClosed L.mx L.mx_smooth (dxForm_isClosed U)
  have h2 := mextDeriv_wedge_dSmoothFn_of_isClosed L.my L.my_smooth (dyForm_isClosed U)
  exact (SmoothForm.isClosed_def _).mp (h1.add h2)

/-- Closedness predicate `L.betaZero.IsClosed` for $\beta_0$. -/
theorem betaZero_isClosed : L.betaZero.IsClosed := by
  rw [SmoothForm.isClosed_def]
  exact L.mextDeriv_betaZero_eq_zero

/-- Decomposition $d\lambda = \beta_0 + dH \wedge dt$ (Section 3, `main.tex:259`). -/
theorem mextDeriv_oneForm_eq_betaZero_add :
    mextDeriv L.oneForm.1 =
      (L.betaZero + SmoothForm.wedge (dSmoothFn L.H L.H_smooth) (dtForm U)).1 := by
  rw [L.mextDeriv_oneForm]
  funext u
  ext v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    smulSmoothForm_apply, SmoothForm.coe_wedge, RoughForm.wedge_apply_one_one, dtForm_apply,
    dxForm_apply, dyForm_apply, dSmoothFn_apply, Matrix.cons_val_zero,
    L.betaZero_apply u (v 0) (v 1), L.mu_def u, L.wx_def u, L.wy_def u]
  ring

/-- Equivalence between the Euler–Lagrange equations $M\dot{X} = W$ (`(\ref{ecl})`) and the
explicit partial-derivative coordinate system at any point `u : U` and velocities `(vx, vy)`. -/
lemma eulerLagrange_coord_iff (u : U) (vx vy : ℝ) :
    ((dxPartOn L.my u - dyPartOn L.mx u) * vy = dtPartOn L.mx u - dxPartOn L.H u ∧
      -(dxPartOn L.my u - dyPartOn L.mx u) * vx = dtPartOn L.my u - dyPartOn L.H u) ↔
    (L.mu u * vy = L.wx u ∧ -L.mu u * vx = L.wy u) := by
  let x : ℝ → ℝ := fun t ↦ u.1.2.1 + vx * (t - u.1.1)
  let y : ℝ → ℝ := fun t ↦ u.1.2.2 + vy * (t - u.1.1)
  have hx0 : HasDerivAt x vx u.1.1 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - u.1.1) 1 u.1.1 := by
      simpa using (hasDerivAt_id u.1.1).sub_const u.1.1
    simpa [x] using (h1.const_mul vx).const_add u.1.2.1
  have hy0 : HasDerivAt y vy u.1.1 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - u.1.1) 1 u.1.1 := by
      simpa using (hasDerivAt_id u.1.1).sub_const u.1.1
    simpa [y] using (h1.const_mul vy).const_add u.1.2.2
  have hp : (u.1.1, x u.1.1, y u.1.1) = u.1 := by simp [x, y]
  have hu : (u.1.1, x u.1.1, y u.1.1) ∈ U := hp ▸ u.2
  have hγ : HasDerivAt (fun s : ℝ ↦ ((s, x s, y s) : SpaceTime2D)) (1, vx, vy) u.1.1 :=
    (hasDerivAt_id u.1.1).prodMk (hx0.prodMk hy0)
  have hmx_tot : deriv (fun s ↦ extendByZeroFn L.mx (s, x s, y s)) u.1.1 =
      dtPartOn L.mx u + dxPartOn L.mx u * vx + dyPartOn L.mx u * vy := by
    have hd := (hp.symm ▸ ((contDiffAt_extendByZeroFn L.mx_smooth u).differentiableAt
      (by simp)).hasFDerivAt).comp_hasDerivAt u.1.1 hγ
    change deriv (extendByZeroFn L.mx ∘ fun s ↦ (s, x s, y s)) u.1.1 = _
    rw [hd.deriv, hp, fderiv_spaceTime2D_apply]
    simp only [dtPartOn_apply, dxPartOn_apply, dyPartOn_apply, dtPart_apply, dxPart_apply,
      dyPart_apply]
    ring
  have hmy_tot : deriv (fun s ↦ extendByZeroFn L.my (s, x s, y s)) u.1.1 =
      dtPartOn L.my u + dxPartOn L.my u * vx + dyPartOn L.my u * vy := by
    have hd := (hp.symm ▸ ((contDiffAt_extendByZeroFn L.my_smooth u).differentiableAt
      (by simp)).hasFDerivAt).comp_hasDerivAt u.1.1 hγ
    change deriv (extendByZeroFn L.my ∘ fun s ↦ (s, x s, y s)) u.1.1 = _
    rw [hd.deriv, hp, fderiv_spaceTime2D_apply]
    simp only [dtPartOn_apply, dxPartOn_apply, dyPartOn_apply, dtPart_apply, dxPart_apply,
      dyPart_apply]
    ring
  have hvar := L.variational_eulerLagrange_iff x y u.1.1 (hx0.deriv.symm ▸ hx0)
    (hy0.deriv.symm ▸ hy0) hu
  have hu_eq : (⟨(u.1.1, x u.1.1, y u.1.1), hu⟩ : U) = u := Subtype.ext hp
  rw [hx0.deriv, hy0.deriv, hu_eq, hmx_tot, hmy_tot, L.eulerLagrangeEqAt_iff] at hvar
  constructor
  · rintro ⟨h1, h2⟩; exact hvar.mp ⟨by linarith, by linarith⟩
  · intro h; obtain ⟨h1, h2⟩ := hvar.mpr h; exact ⟨by linarith, by linarith⟩

end AffineLagrangian2D

/-- Pointwise rank-two condition on a smooth 2-form $\omega \in \Omega^2(U)$ on $U \subseteq
\mathbb{R} \times \mathbb{R}^2$: at every point $u \in U$, the associated skew-symmetric bilinear
form has rank $2$ (`main.tex:252, 261`). -/
def IsRankTwoForm {U : Opens SpaceTime2D}
    (omegaForm : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 2) : Prop :=
  ∀ u : U, Module.finrank ℝ (LinearMap.range (omegaForm.bilinFormAt u)) = 2

lemma isRankTwoForm_def {U : Opens SpaceTime2D}
    (omegaForm : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 2) :
    IsRankTwoForm omegaForm ↔
      ∀ u : U, Module.finrank ℝ (LinearMap.range (omegaForm.bilinFormAt u)) = 2 := by
  rw [IsRankTwoForm]

/-- A skew-symmetric 2-form on 3-dimensional space-time has rank $2$ at $u \in U$ if and only if
it is nonzero at $u$. -/
theorem isRankTwoForm_iff_ne_zero {U : Opens SpaceTime2D}
    (omegaForm : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 2) :
    IsRankTwoForm omegaForm ↔ ∀ u : U, omegaForm.1 u ≠ 0 := by
  refine forall_congr' fun u ↦ ?_
  let B := omegaForm.bilinFormAt u
  let eT : TangentSpace 𝓘(ℝ, SpaceTime2D) u := ((1 : ℝ), (0 : ℝ), (0 : ℝ))
  let eX : TangentSpace 𝓘(ℝ, SpaceTime2D) u := ((0 : ℝ), (1 : ℝ), (0 : ℝ))
  let eY : TangentSpace 𝓘(ℝ, SpaceTime2D) u := ((0 : ℝ), (0 : ℝ), (1 : ℝ))
  let a : ℝ := B eT eX
  let b : ℝ := B eT eY
  let c : ℝ := B eX eY
  have halt : ∀ z : TangentSpace 𝓘(ℝ, SpaceTime2D) u, B z z = 0 :=
    omegaForm.isAlt_bilinFormAt u
  have hskew : ∀ x y : TangentSpace 𝓘(ℝ, SpaceTime2D) u, B y x = -B x y := by
    intro x y
    have h := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt] at h
    linarith
  have hcoord : ∀ v w : TangentSpace 𝓘(ℝ, SpaceTime2D) u,
      B v w = a * (v.1 * w.2.1 - w.1 * v.2.1) +
        b * (v.1 * w.2.2 - w.1 * v.2.2) +
        c * (v.2.1 * w.2.2 - w.2.1 * v.2.2) := by
    intro v w
    have hv : v = v.1 • eT + v.2.1 • eX + v.2.2 • eY :=
      Prod.ext (by change v.1 = v.1 * 1 + v.2.1 * 0 + v.2.2 * 0; ring)
        (Prod.ext (by change v.2.1 = v.1 * 0 + v.2.1 * 1 + v.2.2 * 0; ring)
          (by change v.2.2 = v.1 * 0 + v.2.1 * 0 + v.2.2 * 1; ring))
    have hw : w = w.1 • eT + w.2.1 • eX + w.2.2 • eY :=
      Prod.ext (by change w.1 = w.1 * 1 + w.2.1 * 0 + w.2.2 * 0; ring)
        (Prod.ext (by change w.2.1 = w.1 * 0 + w.2.1 * 1 + w.2.2 * 0; ring)
          (by change w.2.2 = w.1 * 0 + w.2.1 * 0 + w.2.2 * 1; ring))
    conv_lhs => rw [hv, hw]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      halt, hskew eT eX, hskew eT eY, hskew eX eY, a, b, c]
    ring
  constructor
  · intro hrank h0
    have hB0 : B = 0 := (SmoothForm.bilinFormAt_eq_zero_iff omegaForm u).mpr h0
    have hr0 : Module.finrank ℝ (LinearMap.range B) = 0 := by
      rw [hB0, LinearMap.range_zero, finrank_bot]
    exact absurd (hr0.symm.trans hrank) (by decide)
  · intro hne
    have habc : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := by
      rintro ⟨ha, hb, hc⟩
      have hB0 : B = 0 := by
        ext v w
        simp [hcoord v w, ha, hb, hc]
      exact hne ((SmoothForm.bilinFormAt_eq_zero_iff omegaForm u).mp hB0)
    let k₀ : TangentSpace 𝓘(ℝ, SpaceTime2D) u := (c, -b, a)
    have hk₀ : k₀ ≠ 0 := by
      intro h0
      have hc : c = 0 := congrArg Prod.fst h0
      have hb : b = 0 := neg_eq_zero.mp (congrArg (fun p : SpaceTime2D ↦ p.2.1) h0)
      have ha : a = 0 := congrArg (fun p : SpaceTime2D ↦ p.2.2) h0
      exact habc ⟨ha, hb, hc⟩
    have hker_eq : LinearMap.ker B = Submodule.span ℝ {k₀} := by
      ext v
      simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro hv
        have h1 : B v eT = 0 := by rw [hv]; rfl
        have h2 : B v eX = 0 := by rw [hv]; rfl
        have h3 : B v eY = 0 := by rw [hv]; rfl
        rw [hcoord] at h1 h2 h3
        simp only [eT, eX, eY] at h1 h2 h3
        by_cases hc : c ≠ 0
        · refine ⟨v.1 / c, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
          · change (v.1 / c) * c = v.1; exact div_mul_cancel₀ _ hc
          · change (v.1 / c) * (-b) = v.2.1; field_simp [hc]; linarith
          · change (v.1 / c) * a = v.2.2; field_simp [hc]; linarith
        · push Not at hc
          by_cases hb : b ≠ 0
          · refine ⟨-v.2.1 / b, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
            · change (-v.2.1 / b) * c = v.1; rw [hc] at h3 ⊢; field_simp [hb]; linarith
            · change (-v.2.1 / b) * (-b) = v.2.1; field_simp [hb]
            · change (-v.2.1 / b) * a = v.2.2; field_simp [hb]; linarith
          · push Not at hb
            have ha : a ≠ 0 := fun ha0 ↦ habc ⟨ha0, hb, hc⟩
            refine ⟨v.2.2 / a, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
            · change (v.2.2 / a) * c = v.1; field_simp [ha]; linarith
            · change (v.2.2 / a) * (-b) = v.2.1; rw [hb] at h1 ⊢; field_simp [ha]; linarith
            · change (v.2.2 / a) * a = v.2.2; exact div_mul_cancel₀ _ ha
      · rintro ⟨r, rfl⟩
        ext w
        simp only [LinearMap.zero_apply]
        rw [hcoord]
        have hk1 : (r • k₀).1 = r * c := rfl
        have hk2 : (r • k₀).2.1 = r * (-b) := rfl
        have hk3 : (r • k₀).2.2 = r * a := rfl
        rw [hk1, hk2, hk3]
        ring
    have hrn := LinearMap.finrank_range_add_finrank_ker B
    have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, SpaceTime2D) u) = 3 := by
      change Module.finrank ℝ (ℝ × ℝ × ℝ) = 3
      simp [Module.finrank_prod]
    have hker_dim : Module.finrank ℝ (LinearMap.ker B) = 1 := by
      rw [hker_eq, finrank_span_singleton hk₀]
    change Module.finrank ℝ (LinearMap.range B) = 2
    omega

/-- The extended 2-form $\omega_{\widetilde{H}} = \omega + d\widetilde{H} \wedge dt \in \Omega^2(U)$
associated to a 2-form $\omega$ and smooth Hamiltonian $\widetilde{H}$
(Section 3, `main.tex:253`). -/
def extendedHamiltonianForm {U : Opens SpaceTime2D}
    (alpha : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 2)
    (Htilde : U → ℝ) (hHtilde : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ Htilde) :
    SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 2 :=
  alpha + SmoothForm.wedge (dSmoothFn Htilde hHtilde) (dtForm U)

/-- A pair $(\omega, \widetilde{H})$ of a rank-two closed 2-form $\omega \in \Omega^2(U)$ and a
smooth function $\widetilde{H} \in C^\infty(U)$ defines a time-dependent Hamiltonian formulation
for a vector field $\Gamma \in \mathfrak{X}(U)$ when $d\omega = 0$, $\mathrm{rank}(\omega) = 2$,
$d\omega_{\widetilde{H}} = 0$, $i(\Gamma)dt = 1$, and $i(\Gamma)\omega_{\widetilde{H}} = 0$ where
$\omega_{\widetilde{H}} = \omega + d\widetilde{H} \wedge dt$ (Section 3, `main.tex:251–254`). -/
def IsTimeDependentHamiltonianFor {U : Opens SpaceTime2D} (Γ : VectorField3D U)
    (alpha : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 2)
    (Htilde : U → ℝ) (hHtilde : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ Htilde) : Prop :=
  alpha.IsClosed ∧
    IsRankTwoForm alpha ∧
    (extendedHamiltonianForm alpha Htilde hHtilde).IsClosed ∧
    (∀ u : U, RoughForm.interior Γ.toSection (dtForm U).1 u ![] = 1) ∧
    RoughForm.interior Γ.toSection (extendedHamiltonianForm alpha Htilde hHtilde).1 = 0

/-- Sharpness witness for `IsTimeDependentHamiltonianFor`: the zero 2-form $\omega = 0$ fails the
rank-two condition on every nonempty open set $U$, so $(0, \widetilde{H})$ is never a valid
time-dependent Hamiltonian structure. -/
theorem not_isTimeDependentHamiltonianFor_zero {U : Opens SpaceTime2D}
    (hu : Nonempty U) (Γ : VectorField3D U)
    (Htilde : U → ℝ) (hHtilde : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ Htilde) :
    ¬ IsTimeDependentHamiltonianFor Γ 0 Htilde hHtilde := by
  intro h
  obtain ⟨u⟩ := hu
  exact ((isRankTwoForm_iff_ne_zero 0).mp h.2.1 u) rfl

namespace AffineLagrangian2D

variable {U : Opens SpaceTime2D} (L : AffineLagrangian2D U)

/-- In the regular case $\mu \neq 0$, the closed 2-form $\beta_0 = dm_x \wedge dx + dm_y \wedge dy$
has rank $2$ everywhere on $U$ (Section 3, `main.tex:261–262`). -/
theorem betaZero_isRankTwo (hreg : L.IsRegular) : IsRankTwoForm L.betaZero := by
  rw [isRankTwoForm_iff_ne_zero]
  intro u h0
  let eXu : TangentSpace 𝓘(ℝ, SpaceTime2D) u := ((0 : ℝ), (1 : ℝ), (0 : ℝ))
  let eYu : TangentSpace 𝓘(ℝ, SpaceTime2D) u := ((0 : ℝ), (0 : ℝ), (1 : ℝ))
  have heval : L.betaZero.1 u ![eXu, eYu] = 0 := by rw [h0]; rfl
  rw [L.betaZero_apply u eXu eYu] at heval
  simp only [eXu, eYu, mul_zero, sub_zero, mul_one, zero_add] at heval
  rw [← L.mu_def u] at heval
  exact (L.isRegular_def.mp hreg) u heval

/-- Evaluating $\omega_H = \beta_0 + dH \wedge dt$ on the spatial coordinate vectors $\partial_x$
and $\partial_y$ yields $\partial_x m_y - \partial_y m_x$ (Section 3, `main.tex:257–262`). -/
lemma extendedHamiltonianForm_apply_eX_eY (u : U) :
    (extendedHamiltonianForm L.betaZero L.H L.H_smooth).1 u
      ![((0 : ℝ), (1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ), (1 : ℝ))] =
      dxPartOn L.my u - dyPartOn L.mx u := by
  let eXu : TangentSpace 𝓘(ℝ, SpaceTime2D) u := ((0 : ℝ), (1 : ℝ), (0 : ℝ))
  let eYu : TangentSpace 𝓘(ℝ, SpaceTime2D) u := ((0 : ℝ), (0 : ℝ), (1 : ℝ))
  change (extendedHamiltonianForm L.betaZero L.H L.H_smooth).1 u ![eXu, eYu] = _
  simp only [extendedHamiltonianForm, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, L.betaZero_apply u eXu eYu, SmoothForm.coe_wedge,
    RoughForm.wedge_apply_one_one, dSmoothFn_apply, dtForm_apply, Matrix.cons_val_zero]
  simp only [eXu, eYu]
  ring

/-- In the regular case $\mu \neq 0$, the extended Cartan 2-form $\omega_H = \beta_0 + dH \wedge dt$
has rank $2$ everywhere on $U$ (Section 3, `main.tex:257`). -/
theorem extendedHamiltonianForm_isRankTwo (hreg : L.IsRegular) :
    IsRankTwoForm (extendedHamiltonianForm L.betaZero L.H L.H_smooth) := by
  rw [isRankTwoForm_iff_ne_zero]
  intro u h0
  have heval : (extendedHamiltonianForm L.betaZero L.H L.H_smooth).1 u
      ![((0 : ℝ), (1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ), (1 : ℝ))] = 0 := by
    rw [h0]; rfl
  rw [L.extendedHamiltonianForm_apply_eX_eY u, ← L.mu_def u] at heval
  exact (L.isRegular_def.mp hreg) u heval

/-- In the regular case $\mu \neq 0$, $(\beta_0, H)$ is a time-dependent Hamiltonian pair for
the dynamical vector field $\Gamma = L.\mathrm{dynamicalField}\ hreg$
(Section 3, `main.tex:259–263`). -/
theorem isTimeDependentHamiltonianPair (hreg : L.IsRegular) :
    IsTimeDependentHamiltonianFor (L.dynamicalField hreg) L.betaZero L.H L.H_smooth := by
  obtain ⟨hdt, hker, _⟩ := L.dynamicalField_unique hreg
  have hclosed : (extendedHamiltonianForm L.betaZero L.H L.H_smooth).IsClosed := by
    rw [SmoothForm.isClosed_def, extendedHamiltonianForm, ← L.mextDeriv_oneForm_eq_betaZero_add]
    exact L.mextDeriv_oneForm_isClosed
  refine ⟨L.betaZero_isClosed, L.betaZero_isRankTwo hreg, hclosed, hdt, ?_⟩
  rw [extendedHamiltonianForm, ← L.mextDeriv_oneForm_eq_betaZero_add]
  exact hker

/-! ### Gauge Reduction to $m_y' = 0$ -/

/-- Gauge elimination of $m_y$: if $f \in C^\infty(U)$ satisfies $m_y + \partial_y f = 0$, then
the gauge-transformed components $m_x' = m_x + \partial_x f$, $m_y' = m_y + \partial_y f = 0$,
and $H' = H + \partial_t f$ leave $d\lambda$ invariant and put $\beta_0 + dH \wedge dt$ into the
canonical Darboux form $dx \wedge d(-m_x') + dH' \wedge dt$ (Section 3, `main.tex:264–267`). -/
theorem gaugeEliminateMy (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f)
    (hmy : ∀ u : U, L.my u + dyPartOn f u = 0) :
    let mx' : U → ℝ := fun u ↦ L.mx u + dxPartOn f u
    let H' : U → ℝ := fun u ↦ L.H u + dtPartOn f u
    let hmx' : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ mx' := L.mx_smooth.add (contMDiff_dxPartOn hf)
    let hH' : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ H' := L.H_smooth.add (contMDiff_dtPartOn hf)
    (L.gaugeTransform f hf).my = 0 ∧
      mextDeriv (L.gaugeTransform f hf).oneForm.1 = mextDeriv L.oneForm.1 ∧
      (SmoothForm.wedge (dxForm U) (dSmoothFn (fun u ↦ -mx' u) hmx'.neg) +
        SmoothForm.wedge (dSmoothFn H' hH') (dtForm U)).1 =
        (L.betaZero + SmoothForm.wedge (dSmoothFn L.H L.H_smooth) (dtForm U)).1 := by
  intro mx' H' hmx' hH'
  have hf2 : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) 2 f := hf.of_le (by simp)
  have hmy' : (L.gaugeTransform f hf).my = 0 := by
    funext u
    rw [L.gaugeTransform_my]
    exact hmy u
  refine ⟨hmy', (L.gaugeTransform_invariance f hf).2.2.2.2.2, ?_⟩
  funext u
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  have hneg (g : U → ℝ) (hg : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ g) (w : SpaceTime2D) :
      fderiv ℝ (extendByZeroFn (fun z ↦ -g z)) u.1 w = -fderiv ℝ (extendByZeroFn g) u.1 w := by
    have heq : extendByZeroFn (fun z ↦ -g z) =ᶠ[𝓝 u.1] fun p ↦ -extendByZeroFn g p := by
      filter_upwards [U.isOpen.mem_nhds u.2] with p hp
      have hp' : p ∈ U := hp; simp [extendByZeroFn_of_mem, hp']
    have hd := ((contDiffAt_extendByZeroFn hg u).differentiableAt (by simp)).hasFDerivAt.fun_neg
    rw [heq.fderiv_eq, hd.fderiv]; rfl
  have hadd (a b : U → ℝ) (ha : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ a)
      (hb : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ b) (w : SpaceTime2D) :
      fderiv ℝ (extendByZeroFn (fun z ↦ a z + b z)) u.1 w =
        fderiv ℝ (extendByZeroFn a) u.1 w + fderiv ℝ (extendByZeroFn b) u.1 w := by
    have heq : extendByZeroFn (fun z ↦ a z + b z) =ᶠ[𝓝 u.1]
        fun p ↦ extendByZeroFn a p + extendByZeroFn b p := by
      filter_upwards [U.isOpen.mem_nhds u.2] with p hp
      have hp' : p ∈ U := hp; simp [extendByZeroFn_of_mem, hp']
    have hda := ((contDiffAt_extendByZeroFn ha u).differentiableAt (by simp)).hasFDerivAt
    have hdb := ((contDiffAt_extendByZeroFn hb u).differentiableAt (by simp)).hasFDerivAt
    rw [heq.fderiv_eq, (hda.fun_add hdb).fderiv]; rfl
  have hmy_neg (w : SpaceTime2D) :
      fderiv ℝ (extendByZeroFn L.my) u.1 w = -fderiv ℝ (extendByZeroFn (dyPartOn f)) u.1 w := by
    have heq : extendByZeroFn L.my =ᶠ[𝓝 u.1] fun p ↦ -extendByZeroFn (dyPartOn f) p := by
      filter_upwards [U.isOpen.mem_nhds u.2] with p hp
      have hp' : p ∈ U := hp
      have h0 := hmy ⟨p, hp'⟩
      simp only [extendByZeroFn_of_mem, hp']
      linarith
    have hb := ((contDiffAt_extendByZeroFn (contMDiff_dyPartOn hf) u).differentiableAt
      (by simp)).hasFDerivAt.fun_neg
    rw [heq.fderiv_eq, hb.fderiv]; rfl
  simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    SmoothForm.coe_wedge, RoughForm.wedge_apply_one_one, dxForm_apply, dtForm_apply,
    dSmoothFn_apply, Matrix.cons_val_zero, dtPartOn_apply, dxPartOn_apply, dyPartOn_apply,
    hneg mx' hmx', L.betaZero_apply u (v 0) (v 1)]
  dsimp only [mx', H']
  rw [hadd L.mx (dxPartOn f) L.mx_smooth (contMDiff_dxPartOn hf),
    hadd L.mx (dxPartOn f) L.mx_smooth (contMDiff_dxPartOn hf),
    hadd L.mx (dxPartOn f) L.mx_smooth (contMDiff_dxPartOn hf),
    hadd L.H (dtPartOn f) L.H_smooth (contMDiff_dtPartOn hf),
    hadd L.H (dtPartOn f) L.H_smooth (contMDiff_dtPartOn hf),
    hadd L.H (dtPartOn f) L.H_smooth (contMDiff_dtPartOn hf)]
  have hcomm1 := dtPartOn_dxPartOn_comm hf2 u
  have hcomm2 := dtPartOn_dyPartOn_comm hf2 u
  have hcomm3 := dxPartOn_dyPartOn_comm hf2 u
  simp only [dtPartOn_apply, dxPartOn_apply, dyPartOn_apply] at hcomm1 hcomm2 hcomm3
  simp only [hmy_neg, hcomm1, hcomm2, hcomm3]
  ring

/-- Local existence of a smooth gauge primitive eliminating $m_y$: on any open subset
`U : Opens SpaceTime2D` vertically star-convex around $y_0 \in \mathbb{R}$ (in particular, any
open coordinate box $I_t \times I_x \times I_y$ with $y_0 \in I_y$), the function
$f(t, x, y) = -\int_{y_0}^y m_y(t, x, s)\,ds$ is smooth and satisfies $m_y + \partial_y f = 0$
(Section 3, `main.tex:266`). -/
theorem exists_gaugeEliminateMy_of_yStarConvex (y₀ : ℝ)
    (hstar : ∀ p ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, (p.1, p.2.1, y₀ + τ * (p.2.2 - y₀)) ∈ U) :
    ∃ (f : U → ℝ) (_hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f),
      ∀ u : U, L.my u + dyPartOn f u = 0 := by
  let g : SpaceTime2D → ℝ := extendByZeroFn L.my
  let Φ : SpaceTime2D → ℝ → ℝ := fun p τ ↦ g (p.1, p.2.1, y₀ + τ * (p.2.2 - y₀))
  have hΦ_smooth : ContDiffOn ℝ ∞ Φ.uncurry (U.1 ×ˢ Icc (0 : ℝ) 1) := by
    rintro ⟨p, τ⟩ ⟨hp, hτ⟩
    let γ : SpaceTime2D × ℝ → SpaceTime2D :=
      fun q ↦ (q.1.1, q.1.2.1, y₀ + q.2 * (q.1.2.2 - y₀))
    have hγ_smooth : ContDiff ℝ ∞ γ :=
      contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk
        (contDiff_const.add (contDiff_snd.mul (contDiff_fst.snd.snd.sub contDiff_const))))
    exact ((contDiffAt_extendByZeroFn L.my_smooth ⟨γ (p, τ), hstar p hp τ hτ⟩).comp (p, τ)
      hγ_smooth.contDiffAt).contDiffWithinAt
  let I : SpaceTime2D → ℝ :=
    fun p ↦ ∫ τ in Ioc (0 : ℝ) 1, g (p.1, p.2.1, y₀ + τ * (p.2.2 - y₀))
  have hI_smooth : ContDiffOn ℝ ∞ I U.1 :=
    ContDiffOn.parametric_integral U.isOpen isCompact_Icc Ioc_subset_Icc_self hΦ_smooth (by simp)
  let F : SpaceTime2D → ℝ := fun p ↦ -(p.2.2 - y₀) * I p
  have hF_smooth : ContDiffOn ℝ ∞ F U.1 :=
    (contDiff_snd.snd.sub contDiff_const).neg.contDiffOn.mul hI_smooth
  have hF_eq : ∀ p : SpaceTime2D, F p = -∫ s in y₀..p.2.2, g (p.1, p.2.1, s) := by
    intro p
    have h1 : I p = ∫ τ in (0 : ℝ)..(1 : ℝ), g (p.1, p.2.1, y₀ + τ * (p.2.2 - y₀)) :=
      (intervalIntegral.integral_of_le zero_le_one).symm
    have hsub := intervalIntegral.smul_integral_comp_add_mul
      (fun s ↦ g (p.1, p.2.1, s)) (p.2.2 - y₀) y₀ (a := 0) (b := 1)
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] at hsub
    have h2 : (p.2.2 - y₀) * ∫ τ in (0 : ℝ)..(1 : ℝ), g (p.1, p.2.1, y₀ + τ * (p.2.2 - y₀)) =
        ∫ s in y₀..p.2.2, g (p.1, p.2.1, s) := by
      have hcomm : (fun x ↦ g (p.1, p.2.1, y₀ + (p.2.2 - y₀) * x)) =
          (fun τ ↦ g (p.1, p.2.1, y₀ + τ * (p.2.2 - y₀))) := by
        funext τ; simp only [mul_comm]
      rw [← hcomm, hsub]
    change -(p.2.2 - y₀) * I p = _
    rw [h1, neg_mul, h2]
  let f : U → ℝ := fun u ↦ F u.1
  have hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f := fun u ↦
    ((hF_smooth.contDiffAt (U.isOpen.mem_nhds u.2)).contMDiffAt).comp u
      (contMDiff_subtype_val (U := U) u)
  refine ⟨f, hf, fun u ↦ ?_⟩
  let ψ : ℝ → ℝ := fun s ↦ g (u.1.1, u.1.2.1, s)
  have hψ_cont : ∀ s ∈ uIcc y₀ u.1.2.2, ContinuousAt ψ s := by
    intro s hs
    have hmem_s : (u.1.1, u.1.2.1, s) ∈ U := by
      by_cases hy : u.1.2.2 = y₀
      · rw [hy, uIcc_self, mem_singleton_iff] at hs
        simpa [hy, hs] using hstar u.1 u.2 0 (left_mem_Icc.mpr zero_le_one)
      · have hτ : (s - y₀) / (u.1.2.2 - y₀) ∈ Icc (0 : ℝ) 1 := by
          rcases lt_or_gt_of_ne hy with hlt | hgt
          · rw [uIcc_of_ge hlt.le] at hs
            have hneg : u.1.2.2 - y₀ < 0 := sub_neg.mpr hlt
            exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hs.2) hneg.le,
              (div_le_one_of_neg hneg).mpr (by linarith [hs.1])⟩
          · rw [uIcc_of_le hgt.le] at hs
            have hpos : 0 < u.1.2.2 - y₀ := sub_pos.mpr hgt
            exact ⟨div_nonneg (sub_nonneg.mpr hs.1) hpos.le,
              (div_le_one hpos).mpr (by linarith [hs.2])⟩
        have hpt := hstar u.1 u.2 ((s - y₀) / (u.1.2.2 - y₀)) hτ
        have hcalc : y₀ + (s - y₀) / (u.1.2.2 - y₀) * (u.1.2.2 - y₀) = s := by
          rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]; ring
        rwa [hcalc] at hpt
    have hg_cont : ContinuousAt g (u.1.1, u.1.2.1, s) :=
      (contDiffAt_extendByZeroFn L.my_smooth ⟨(u.1.1, u.1.2.1, s), hmem_s⟩).continuousAt
    have hline : ContinuousAt (fun r : ℝ ↦ ((u.1.1, u.1.2.1, r) : SpaceTime2D)) s :=
      continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
    exact ContinuousAt.comp (g := g) (f := fun r : ℝ ↦ ((u.1.1, u.1.2.1, r) : SpaceTime2D))
      hg_cont hline
  have hψ_int : IntervalIntegrable ψ volume y₀ u.1.2.2 :=
    ContinuousOn.intervalIntegrable fun s hs ↦ (hψ_cont s hs).continuousWithinAt
  have hψ_at : ContinuousAt ψ u.1.2.2 := hψ_cont u.1.2.2 right_mem_uIcc
  let s_open : Set ℝ := {r : ℝ | (u.1.1, u.1.2.1, r) ∈ U}
  have hs_open : IsOpen s_open :=
    U.isOpen.preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hs_cont : ContinuousOn ψ s_open := fun r hr ↦
    (ContinuousAt.comp (g := g) (f := fun q : ℝ ↦ ((u.1.1, u.1.2.1, q) : SpaceTime2D))
      (contDiffAt_extendByZeroFn L.my_smooth ⟨(u.1.1, u.1.2.1, r), hr⟩).continuousAt
      (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))).continuousWithinAt
  have hftc : HasDerivAt (fun y ↦ ∫ s in y₀..y, ψ s) (ψ u.1.2.2) u.1.2.2 :=
    intervalIntegral.integral_hasDerivAt_right hψ_int
      (hs_cont.stronglyMeasurableAtFilter hs_open u.1.2.2 u.2) hψ_at
  have hF_diff : DifferentiableAt ℝ F u.1 :=
    (hF_smooth.contDiffAt (U.isOpen.mem_nhds u.2)).differentiableAt (by simp)
  have hcurve1 : HasDerivAt (fun r : ℝ ↦ F (u.1 + r • eY)) (fderiv ℝ F u.1 eY) 0 := by
    have hline : HasDerivAt (fun r : ℝ ↦ u.1 + r • eY) eY 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const eY |>.const_add u.1
    have hF0 : HasFDerivAt F (fderiv ℝ F u.1) (u.1 + (0 : ℝ) • eY) := by
      simpa using hF_diff.hasFDerivAt
    exact hF0.comp_hasDerivAt 0 hline
  have hcurve2 : HasDerivAt (fun r : ℝ ↦ F (u.1 + r • eY)) (-ψ u.1.2.2) 0 := by
    have hshift : HasDerivAt (fun r : ℝ ↦ -∫ s in y₀..(u.1.2.2 + r), ψ s) (-ψ u.1.2.2) 0 := by
      have hadd : HasDerivAt (fun r : ℝ ↦ u.1.2.2 + r) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add u.1.2.2
      have hftc0 : HasDerivAt (fun y ↦ ∫ s in y₀..y, ψ s) (ψ u.1.2.2) (u.1.2.2 + 0) := by
        simpa using hftc
      have hcomp : HasDerivAt ((fun y ↦ -∫ s in y₀..y, ψ s) ∘ fun r ↦ u.1.2.2 + r)
          ((-ψ u.1.2.2) * 1) 0 := (hftc0.neg).comp 0 hadd
      simpa only [Function.comp_def, mul_one] using hcomp
    refine hshift.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    dsimp only; rw [hF_eq]; simp [eY_eq, ψ]
  have heq_f : extendByZeroFn f =ᶠ[𝓝 u.1] F := by
    filter_upwards [U.isOpen.mem_nhds u.2] with p hp
    rw [extendByZeroFn_of_mem _ hp]
  have hdy : dyPartOn f u = -L.my u := by
    rw [dyPartOn_apply, heq_f.fderiv_eq, hcurve1.unique hcurve2]
    dsimp only [ψ, g]
    rw [extendByZeroFn_of_mem _ u.2]
  linarith

/-- Global existence of a smooth gauge primitive eliminating $m_y$ on
$U = \mathbb{R}\times\mathbb{R}^2$ (`U = ⊤`): $f(t, x, y) = -\int_0^y m_y(t, x, s)\,ds$ satisfies
$m_y + \partial_y f = 0$ (Section 3, `main.tex:266`). -/
theorem exists_gaugeEliminateMy_top (L : AffineLagrangian2D (⊤ : Opens SpaceTime2D)) :
    ∃ (f : (⊤ : Opens SpaceTime2D) → ℝ)
      (_hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f),
      ∀ u : (⊤ : Opens SpaceTime2D), L.my u + dyPartOn f u = 0 :=
  L.exists_gaugeEliminateMy_of_yStarConvex 0 (fun _ _ _ _ ↦ trivial)

/-! ### Canonical Darboux Coordinates $(q, p) = (x, -m_x)$ When $m_y = 0$ -/

/-- When $m_y = 0$, the Cartan 2-form takes the canonical Darboux form
$\beta_0 + dH \wedge dt = dx \wedge d(-m_x) + dH \wedge dt$ (Section 3, `main.tex:267`). -/
theorem betaZero_add_dH_of_my_eq_zero (hmy : L.my = 0) :
    (L.betaZero + SmoothForm.wedge (dSmoothFn L.H L.H_smooth) (dtForm U)).1 =
      (SmoothForm.wedge (dxForm U) (dSmoothFn (fun u ↦ -L.mx u) L.mx_smooth.neg) +
        SmoothForm.wedge (dSmoothFn L.H L.H_smooth) (dtForm U)).1 := by
  have h0 : ∀ u : U, L.my u + dyPartOn (fun _ : U ↦ (0 : ℝ)) u = 0 := by
    intro u
    rw [congrFun hmy u, Pi.zero_apply, zero_add,
      dyPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) (hasFDerivAt_const (0 : ℝ) u.1)]; simp
  have hg := L.gaugeEliminateMy (fun _ ↦ 0) contMDiff_const h0
  have hmx_neg_eq : (fun u ↦ -(L.mx u + dxPartOn (fun _ : U ↦ (0 : ℝ)) u)) = (fun u ↦ -L.mx u) := by
    funext u
    rw [dxPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) (hasFDerivAt_const (0 : ℝ) u.1)]; simp
  have hH_eq : (fun u ↦ L.H u + dtPartOn (fun _ : U ↦ (0 : ℝ)) u) = L.H := by
    funext u
    rw [dtPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) (hasFDerivAt_const (0 : ℝ) u.1)]; simp
  rw [hg.2.2.symm]
  simp only [hmx_neg_eq, hH_eq]

/-- Chain rule relating $H(t, x, y)$ and $\widetilde{H}(t, q, p)$ in canonical Darboux variables
$(q, p) = (x, -m_x(t, x, y))$: if $H(t, x, y) = \widetilde{H}(t, x, -m_x(t, x, y))$, then
$\partial_q \widetilde{H} = \partial_x H + (\partial_p \widetilde{H})\,\partial_x m_x$ and
$(\partial_p \widetilde{H})(-\partial_y m_x) = \partial_y H$ (Section 3, `main.tex:267–268`). -/
theorem chainRule_hamiltonian_of_my_eq_zero (Htilde : SpaceTime2D → ℝ) (u : U)
    (hHtilde : DifferentiableAt ℝ Htilde (u.1.1, u.1.2.1, -L.mx u))
    (hmatch : ∀ v : U, L.H v = Htilde (v.1.1, v.1.2.1, -L.mx v)) :
    let w : SpaceTime2D := (u.1.1, u.1.2.1, -L.mx u)
    dxPart Htilde w = dxPartOn L.H u + dyPart Htilde w * dxPartOn L.mx u ∧
      dyPart Htilde w * (-dyPartOn L.mx u) = dyPartOn L.H u := by
  intro w
  let Φ : SpaceTime2D → SpaceTime2D := fun p ↦ (p.1, p.2.1, -extendByZeroFn L.mx p)
  have hmx_diff := (contDiffAt_extendByZeroFn L.mx_smooth u).differentiableAt (by simp)
  let DΦ : SpaceTime2D →L[ℝ] SpaceTime2D :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (-(fderiv ℝ (extendByZeroFn L.mx) u.1)))
  have hΦ_fderiv : HasFDerivAt Φ DΦ u.1 :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.prodMk
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.prodMk hmx_diff.hasFDerivAt.neg)
  have heq : extendByZeroFn L.H =ᶠ[𝓝 u.1] Htilde ∘ Φ := by
    filter_upwards [U.isOpen.mem_nhds u.2] with p hp
    have hp' : p ∈ U := hp
    rw [extendByZeroFn_of_mem _ hp', Function.comp_apply, hmatch ⟨p, hp'⟩]
    simp [Φ, extendByZeroFn_of_mem _ hp']
  have hΦu : Φ u.1 = w := by
    change (u.1.1, u.1.2.1, -extendByZeroFn L.mx u.1) = w
    rw [extendByZeroFn_of_mem _ u.2]
  have hHtilde' : HasFDerivAt Htilde (fderiv ℝ Htilde w) (Φ u.1) := by
    rw [hΦu]; exact hHtilde.hasFDerivAt
  have hchain := hHtilde'.comp u.1 hΦ_fderiv
  have hDΦ_eX : DΦ eX = eX + (-dxPartOn L.mx u) • eY := by
    ext <;> simp [DΦ, eX_eq, eY_eq, dxPartOn_apply]
  have hDΦ_eY : DΦ eY = (-dyPartOn L.mx u) • eY := by
    ext <;> simp [DΦ, eY_eq, dyPartOn_apply]
  have hdx : dxPartOn L.H u = dxPart Htilde w + (-dxPartOn L.mx u) * dyPart Htilde w := by
    have hcomp := congrFun (congrArg DFunLike.coe hchain.fderiv) eX
    rw [dxPartOn_apply, heq.fderiv_eq, hcomp, ContinuousLinearMap.comp_apply,
      hDΦ_eX, map_add, map_smul, smul_eq_mul, dxPart_apply, dyPart_apply]
  have hdy : dyPartOn L.H u = (-dyPartOn L.mx u) * dyPart Htilde w := by
    have hcomp := congrFun (congrArg DFunLike.coe hchain.fderiv) eY
    rw [dyPartOn_apply, heq.fderiv_eq, hcomp, ContinuousLinearMap.comp_apply,
      hDΦ_eY, map_smul, smul_eq_mul, dyPart_apply]
  exact ⟨by linarith, by linarith⟩

/-- Equivalence with Hamilton's canonical equations in Darboux coordinates $(q, p) = (x, -m_x)$:
when $m_y = 0$, $\mu = -\partial_y m_x \neq 0$, and
$H(t, x, y) = \widetilde{H}(t, x, -m_x(t, x, y))$, the normal-form equations
$\dot{x} = -\mathrm{w}_y/\mu$, $\dot{y} = \mathrm{w}_x/\mu$ are equivalent to Hamilton's
equations $\dot{q} = \partial_p \widetilde{H}$ and $\dot{p} = -\partial_q \widetilde{H}$ for
$q = x$ and $p = -m_x$ (Section 3, `main.tex:267–268`). -/
theorem normalFormAt_iff_hamiltonsEquations (hmy : L.my = 0) (hreg : L.IsRegular)
    (u : U)
    (Htilde : SpaceTime2D → ℝ)
    (hHtilde : DifferentiableAt ℝ Htilde (u.1.1, u.1.2.1, -L.mx u))
    (hmatch : ∀ v : U, L.H v = Htilde (v.1.1, v.1.2.1, -L.mx v)) (vx vy : ℝ) :
    let w : SpaceTime2D := (u.1.1, u.1.2.1, -L.mx u)
    let vp : ℝ := -(dtPartOn L.mx u + dxPartOn L.mx u * vx + dyPartOn L.mx u * vy)
    L.NormalFormAt u vx vy ↔ vx = dyPart Htilde w ∧ vp = -dxPart Htilde w := by
  intro w vp
  have hdx_my : dxPartOn L.my u = 0 := by
    rw [dxPartOn_eq_of_hasFDerivAt (fun p hp ↦ congrFun hmy ⟨p, hp⟩)
      (hasFDerivAt_const (0 : ℝ) u.1)]; simp
  have hdt_my : dtPartOn L.my u = 0 := by
    rw [dtPartOn_eq_of_hasFDerivAt (fun p hp ↦ congrFun hmy ⟨p, hp⟩)
      (hasFDerivAt_const (0 : ℝ) u.1)]; simp
  have hmu_ne : dyPartOn L.mx u ≠ 0 := by
    have hreg_u := (L.isRegular_def.mp hreg) u
    rw [L.mu_def u, hdx_my, zero_sub, neg_ne_zero] at hreg_u
    exact hreg_u
  obtain ⟨hdq, hdp⟩ := L.chainRule_hamiltonian_of_my_eq_zero Htilde u hHtilde hmatch
  have hnf_iff : L.NormalFormAt u vx vy ↔
      (-dyPartOn L.mx u * vy = dtPartOn L.mx u - dxPartOn L.H u ∧
        dyPartOn L.mx u * vx = -dyPartOn L.H u) := by
    rw [← L.eulerLagrangeEqAt_iff_normalFormAt hreg u vx vy, L.eulerLagrangeEqAt_iff,
      ← L.eulerLagrange_coord_iff u vx vy, hdx_my, hdt_my]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  rw [hnf_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hvx : vx = dyPart Htilde w := by apply mul_left_cancel₀ hmu_ne; linarith
    refine ⟨hvx, ?_⟩
    dsimp only [vp]; rw [hvx, hdq]; linarith
  · rintro ⟨hvx, hp⟩
    refine ⟨?_, ?_⟩
    · dsimp only [vp] at hp; rw [hvx, hdq] at hp; linarith
    · rw [hvx]; linarith

end AffineLagrangian2D

/-! ### Bateman–Caldirola Hamiltonian for the Damped Harmonic Oscillator -/

/-- Time-dependent Hamiltonian pair $(\beta_0, H)$ for `dampedOscillatorLagrangian b omega`
(`(\ref{lho})`). -/
theorem dampedOscillatorLagrangian_isTimeDependentHamiltonianPair (b omega : ℝ) :
    IsTimeDependentHamiltonianFor
      ((dampedOscillatorLagrangian b omega).dynamicalField
        (dampedOscillatorLagrangian_isRegular b omega))
      (dampedOscillatorLagrangian b omega).betaZero
      (dampedOscillatorLagrangian b omega).H
      (dampedOscillatorLagrangian b omega).H_smooth :=
  (dampedOscillatorLagrangian b omega).isTimeDependentHamiltonianPair
    (dampedOscillatorLagrangian_isRegular b omega)

/-- Partial derivative $\partial_y m_x = -e^{2bt}$ for `dampedOscillatorLagrangian b omega`
(`(\ref{lho})`). -/
lemma dampedOscillatorLagrangian_dyPartOn_mx (b omega : ℝ)
    (u : (⊤ : Opens SpaceTime2D)) :
    dyPartOn (dampedOscillatorLagrangian b omega).mx u = -Real.exp (2 * b * u.1.1) := by
  have h_lin : HasFDerivAt (fun p : SpaceTime2D ↦ 2 * b * p.1)
      ((2 * b) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) u.1 := by
    simpa [smul_eq_mul, mul_assoc] using
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := u.1)).const_mul (2 * b)
  have h_y : HasFDerivAt (fun p : SpaceTime2D ↦ p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) u.1 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  rw [dyPartOn_eq_of_hasFDerivAt (fun p hp ↦ dampedOscillatorLagrangian_mx b omega ⟨p, hp⟩)
    ((h_lin.exp.neg).mul h_y)]
  simp [eY_eq, smul_eq_mul]

/-- The Bateman–Caldirola time-dependent Hamiltonian
$\widetilde{H}(t, q, p) = \frac{1}{2}(p^2 e^{-2bt} + \omega^2 e^{2bt} q^2)$
for the damped harmonic oscillator (`main.tex:524`). -/
def batemanCaldirolaHamiltonian (b omega : ℝ) (w : SpaceTime2D) : ℝ :=
  (w.2.2 ^ 2 * Real.exp (-2 * b * w.1) + omega ^ 2 * Real.exp (2 * b * w.1) * w.2.1 ^ 2) / 2

/-- Identification $H(t, x, y) = \widetilde{H}(t, x, e^{2bt} y)$ between the affine Lagrangian
term $H$ and the Bateman–Caldirola Hamiltonian (`main.tex:524`). -/
theorem dampedOscillator_H_eq_batemanCaldirola (b omega : ℝ) (u : (⊤ : Opens SpaceTime2D)) :
    (dampedOscillatorLagrangian b omega).H u =
      batemanCaldirolaHamiltonian b omega
        (u.1.1, u.1.2.1, -(dampedOscillatorLagrangian b omega).mx u) := by
  simp only [dampedOscillatorLagrangian_H, dampedOscillatorLagrangian_mx,
    batemanCaldirolaHamiltonian]
  have hexp : Real.exp (2 * b * u.1.1) * Real.exp (2 * b * u.1.1) * Real.exp (-2 * b * u.1.1) =
      Real.exp (2 * b * u.1.1) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc
    Real.exp (2 * b * u.1.1) * ((u.1.2.2 ^ 2 + omega ^ 2 * u.1.2.1 ^ 2) / 2)
        = (Real.exp (2 * b * u.1.1) * u.1.2.2 ^ 2 +
            omega ^ 2 * Real.exp (2 * b * u.1.1) * u.1.2.1 ^ 2) / 2 := by ring
    _ = ((Real.exp (2 * b * u.1.1) * Real.exp (2 * b * u.1.1) * Real.exp (-2 * b * u.1.1)) *
          u.1.2.2 ^ 2 + omega ^ 2 * Real.exp (2 * b * u.1.1) * u.1.2.1 ^ 2) / 2 := by
          rw [hexp]
    _ = ((-(-Real.exp (2 * b * u.1.1) * u.1.2.2)) ^ 2 * Real.exp (-2 * b * u.1.1) +
          omega ^ 2 * Real.exp (2 * b * u.1.1) * u.1.2.1 ^ 2) / 2 := by ring

private lemma differentiableAt_batemanCaldirola (b omega : ℝ) (w : SpaceTime2D) :
    DifferentiableAt ℝ (batemanCaldirolaHamiltonian b omega) w := by
  have ht : DifferentiableAt ℝ (fun z : SpaceTime2D ↦ z.1) w := differentiableAt_fst
  have hq : DifferentiableAt ℝ (fun z : SpaceTime2D ↦ z.2.1) w := differentiableAt_snd.fst
  have hp : DifferentiableAt ℝ (fun z : SpaceTime2D ↦ z.2.2) w := differentiableAt_snd.snd
  have hexp1 : DifferentiableAt ℝ (fun z : SpaceTime2D ↦ Real.exp (-2 * b * z.1)) w :=
    (ht.const_mul (-2 * b)).exp
  have hexp2 : DifferentiableAt ℝ (fun z : SpaceTime2D ↦ Real.exp (2 * b * z.1)) w :=
    (ht.const_mul (2 * b)).exp
  have hnum : DifferentiableAt ℝ (fun z : SpaceTime2D ↦
      z.2.2 ^ 2 * Real.exp (-2 * b * z.1) + omega ^ 2 * Real.exp (2 * b * z.1) * z.2.1 ^ 2) w := by
    have h1 := ((hp.fun_mul hp).fun_mul hexp1)
    have h2 := ((hexp2.const_mul (omega ^ 2)).fun_mul (hq.fun_mul hq))
    simpa only [sq] using h1.fun_add h2
  have hdiv : (fun z : SpaceTime2D ↦
      (z.2.2 ^ 2 * Real.exp (-2 * b * z.1) + omega ^ 2 * Real.exp (2 * b * z.1) * z.2.1 ^ 2) / 2) =
      (fun z : SpaceTime2D ↦
        (z.2.2 ^ 2 * Real.exp (-2 * b * z.1) + omega ^ 2 * Real.exp (2 * b * z.1) * z.2.1 ^ 2) *
          (2 : ℝ)⁻¹) := by
    funext z; exact div_eq_mul_inv _ _
  change DifferentiableAt ℝ (fun z : SpaceTime2D ↦
    (z.2.2 ^ 2 * Real.exp (-2 * b * z.1) + omega ^ 2 * Real.exp (2 * b * z.1) * z.2.1 ^ 2) / 2) w
  rw [hdiv]
  exact hnum.mul_const ((2 : ℝ)⁻¹)

/-- Partial derivative $\partial_q \widetilde{H}(t, q, p) = \omega^2 e^{2bt} q$ of the
Bateman–Caldirola Hamiltonian. -/
lemma batemanCaldirola_dxPart (b omega : ℝ) (w : SpaceTime2D) :
    dxPart (batemanCaldirolaHamiltonian b omega) w =
      omega ^ 2 * Real.exp (2 * b * w.1) * w.2.1 := by
  have hd : HasDerivAt (fun q : ℝ ↦ batemanCaldirolaHamiltonian b omega (w.1, q, w.2.2))
      (omega ^ 2 * Real.exp (2 * b * w.1) * w.2.1) w.2.1 := by
    have hq : HasDerivAt (fun q : ℝ ↦ q * q) (1 * w.2.1 + w.2.1 * 1) w.2.1 :=
      (hasDerivAt_id w.2.1).mul (hasDerivAt_id w.2.1)
    have hraw := ((hq.const_mul (omega ^ 2 * Real.exp (2 * b * w.1))).const_add
      (w.2.2 ^ 2 * Real.exp (-2 * b * w.1))).div_const 2
    convert hraw using 1
    · funext q; simp [batemanCaldirolaHamiltonian, sq]
    · ring
  have hline : HasDerivAt (fun r : ℝ ↦ w + r • eX) eX 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const eX |>.const_add w
  have hf0 : HasFDerivAt (batemanCaldirolaHamiltonian b omega)
      (fderiv ℝ (batemanCaldirolaHamiltonian b omega) w) (w + (0 : ℝ) • eX) := by
    simpa using (differentiableAt_batemanCaldirola b omega w).hasFDerivAt
  have h1 : HasDerivAt (fun r : ℝ ↦ batemanCaldirolaHamiltonian b omega (w + r • eX))
      (dxPart (batemanCaldirolaHamiltonian b omega) w) 0 := by
    have hcomp : HasDerivAt (batemanCaldirolaHamiltonian b omega ∘ fun r : ℝ ↦ w + r • eX)
        (fderiv ℝ (batemanCaldirolaHamiltonian b omega) w eX) 0 := hf0.comp_hasDerivAt 0 hline
    simpa [Function.comp_def, dxPart_apply] using hcomp
  have h2 : HasDerivAt (fun r : ℝ ↦ batemanCaldirolaHamiltonian b omega (w + r • eX))
      (omega ^ 2 * Real.exp (2 * b * w.1) * w.2.1) 0 := by
    have hadd : HasDerivAt (fun r : ℝ ↦ w.2.1 + r) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add w.2.1
    have hd0 : HasDerivAt (fun q : ℝ ↦ batemanCaldirolaHamiltonian b omega (w.1, q, w.2.2))
        (omega ^ 2 * Real.exp (2 * b * w.1) * w.2.1) (w.2.1 + 0) := by simpa using hd
    have hcomp : HasDerivAt
        ((fun q : ℝ ↦ batemanCaldirolaHamiltonian b omega (w.1, q, w.2.2)) ∘ fun r ↦ w.2.1 + r)
        ((omega ^ 2 * Real.exp (2 * b * w.1) * w.2.1) * 1) 0 := hd0.comp 0 hadd
    simp only [Function.comp_def, mul_one] at hcomp
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    dsimp only
    have hw : w + r • eX = (w.1, w.2.1 + r, w.2.2) := by ext <;> simp [eX_eq]
    rw [hw]
  exact h1.unique h2

/-- Partial derivative $\partial_p \widetilde{H}(t, q, p) = e^{-2bt} p$ of the Bateman–Caldirola
Hamiltonian. -/
lemma batemanCaldirola_dyPart (b omega : ℝ) (w : SpaceTime2D) :
    dyPart (batemanCaldirolaHamiltonian b omega) w = Real.exp (-2 * b * w.1) * w.2.2 := by
  have hd : HasDerivAt (fun p : ℝ ↦ batemanCaldirolaHamiltonian b omega (w.1, w.2.1, p))
      (Real.exp (-2 * b * w.1) * w.2.2) w.2.2 := by
    have hp : HasDerivAt (fun p : ℝ ↦ p * p) (1 * w.2.2 + w.2.2 * 1) w.2.2 :=
      (hasDerivAt_id w.2.2).mul (hasDerivAt_id w.2.2)
    have hraw := ((hp.mul_const (Real.exp (-2 * b * w.1))).add_const
      (omega ^ 2 * Real.exp (2 * b * w.1) * w.2.1 ^ 2)).div_const 2
    convert hraw using 1
    · funext p; simp [batemanCaldirolaHamiltonian, sq]
    · ring
  have hline : HasDerivAt (fun r : ℝ ↦ w + r • eY) eY 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const eY |>.const_add w
  have hf0 : HasFDerivAt (batemanCaldirolaHamiltonian b omega)
      (fderiv ℝ (batemanCaldirolaHamiltonian b omega) w) (w + (0 : ℝ) • eY) := by
    simpa using (differentiableAt_batemanCaldirola b omega w).hasFDerivAt
  have h1 : HasDerivAt (fun r : ℝ ↦ batemanCaldirolaHamiltonian b omega (w + r • eY))
      (dyPart (batemanCaldirolaHamiltonian b omega) w) 0 := by
    have hcomp : HasDerivAt (batemanCaldirolaHamiltonian b omega ∘ fun r : ℝ ↦ w + r • eY)
        (fderiv ℝ (batemanCaldirolaHamiltonian b omega) w eY) 0 := hf0.comp_hasDerivAt 0 hline
    simpa [Function.comp_def, dyPart_apply] using hcomp
  have h2 : HasDerivAt (fun r : ℝ ↦ batemanCaldirolaHamiltonian b omega (w + r • eY))
      (Real.exp (-2 * b * w.1) * w.2.2) 0 := by
    have hadd : HasDerivAt (fun r : ℝ ↦ w.2.2 + r) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add w.2.2
    have hd0 : HasDerivAt (fun p : ℝ ↦ batemanCaldirolaHamiltonian b omega (w.1, w.2.1, p))
        (Real.exp (-2 * b * w.1) * w.2.2) (w.2.2 + 0) := by simpa using hd
    have hcomp : HasDerivAt
        ((fun p : ℝ ↦ batemanCaldirolaHamiltonian b omega (w.1, w.2.1, p)) ∘ fun r ↦ w.2.2 + r)
        ((Real.exp (-2 * b * w.1) * w.2.2) * 1) 0 := hd0.comp 0 hadd
    simp only [Function.comp_def, mul_one] at hcomp
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    dsimp only
    have hw : w + r • eY = (w.1, w.2.1, w.2.2 + r) := by ext <;> simp [eY_eq]
    rw [hw]
  exact h1.unique h2

/-- Canonical Hamilton equations for the damped harmonic oscillator in Darboux variables
$(q, p) = (x, e^{2bt} y)$ with Bateman–Caldirola Hamiltonian
$\widetilde{H}(t, q, p) = \frac{1}{2}(p^2 e^{-2bt} + \omega^2 e^{2bt} q^2)$:
$\dot{q} = e^{-2bt} p = y$ and $\dot{p} = -\omega^2 e^{2bt} q = -\omega^2 e^{2bt} x$
(`main.tex:524`). -/
theorem dampedOscillator_hamiltonsEquations (b omega : ℝ) (u : (⊤ : Opens SpaceTime2D))
    (vx vy : ℝ) :
    let L := dampedOscillatorLagrangian b omega
    let vp : ℝ := -(dtPartOn L.mx u + dxPartOn L.mx u * vx + dyPartOn L.mx u * vy)
    L.EulerLagrangeEqAt u vx vy ↔
      vx = u.1.2.2 ∧ vp = -omega ^ 2 * Real.exp (2 * b * u.1.1) * u.1.2.1 := by
  intro L vp
  have hmy : L.my = 0 := funext fun v ↦ dampedOscillatorLagrangian_my b omega v
  have hreg : L.IsRegular := dampedOscillatorLagrangian_isRegular b omega
  have hnf := L.normalFormAt_iff_hamiltonsEquations hmy hreg u (batemanCaldirolaHamiltonian b omega)
    (differentiableAt_batemanCaldirola b omega _)
    (dampedOscillator_H_eq_batemanCaldirola b omega) vx vy
  dsimp only at hnf
  rw [L.eulerLagrangeEqAt_iff_normalFormAt hreg u vx vy, hnf,
    batemanCaldirola_dyPart, batemanCaldirola_dxPart]
  have hexp : Real.exp (-2 * b * u.1.1) * (-(L.mx u)) = u.1.2.2 := by
    simp only [L, dampedOscillatorLagrangian_mx]
    have h1 : Real.exp (-2 * b * u.1.1) * (Real.exp (2 * b * u.1.1) * u.1.2.2) = u.1.2.2 := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    linarith [h1]
  simp only [hexp]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

end Papers.arxiv_2211_14264
