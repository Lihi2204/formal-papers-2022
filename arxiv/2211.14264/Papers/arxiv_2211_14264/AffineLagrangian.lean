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

public import Papers.arxiv_2211_14264.SpaceTimeForms
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Affine in Velocities Lagrangians on Two-Dimensional Systems

This module formalizes Section 2 of Cariñena and Fernández-Núñez (`arXiv:2211.14264v1`),
analyzing time-dependent Lagrangians $L(t,x,y,v_x,v_y) = m_x(t,x,y) v_x + m_y(t,x,y) v_y + H(t,x,y)$
that are affine in the velocities on an open subset $U \subseteq \mathbb{R} \times \mathbb{R}^2$.

## Main declarations

* `Papers.arxiv_2211_14264.AffineLagrangian2D`: smooth affine-in-velocities Lagrangian
  $L = i_{\mathbf{T}}\lambda$ determined by a smooth 1-form
  $\lambda = m_x\,dx + m_y\,dy + H\,dt$.
* `Papers.arxiv_2211_14264.AffineLagrangian2D.eulerLagrangeEqAt_iff_normalFormAt`: first-order
  Euler–Lagrange matrix system $M\dot{X} = W$ (`(\ref{ecl})`) and normal form (`(\ref{ec1})`).
* `Papers.arxiv_2211_14264.AffineLagrangian2D.mextDeriv_oneForm`: coordinate expansion
  $d\lambda = \mathrm{w}_x\,dt\wedge dx + \mathrm{w}_y\,dt\wedge dy + \mu\,dx\wedge dy$ and
  closure identity $\partial_t\mu + \partial_x(-\mathrm{w}_y) + \partial_y\mathrm{w}_x = 0$.
* `Papers.arxiv_2211_14264.AffineLagrangian2D.dynamicalField_unique`: characterization of the
  dynamical vector field $\Gamma$ via $i(\Gamma)dt = 1$ and $i(\Gamma)d\lambda = 0$ (Property 1).
* `Papers.arxiv_2211_14264.AffineLagrangian2D.gaugeTransform_invariance`: gauge invariance under
  $\lambda \mapsto \lambda + df$.
* `Papers.arxiv_2211_14264.AffineLagrangian2D.mu_smul_interior_volumeForm3D` and
  `mlieDerivForm_mu_smul_volumeForm3D`: volume identities $dt \wedge d\lambda = \mu\Omega$,
  $\mu\,i(\Gamma)\Omega = d\lambda$, and $\mathcal{L}_{\mu\Gamma}\Omega = 0$ (Property 2).

## Source correspondence

* Equations `(\ref{ala})`–`(\ref{dfamb})` and Properties 1–2 in `main.tex` (Section 2).
-/

public section

noncomputable section

open Set Filter TopologicalSpace TauCeti
open scoped Manifold Topology ContDiff Matrix

namespace Papers.arxiv_2211_14264

/-- A time-dependent Lagrangian $L(t,x,y,v_x,v_y) = m_x(t,x,y) v_x + m_y(t,x,y) v_y + H(t,x,y)$
affine in the velocities on an open subset `U : Opens SpaceTime2D` (equation `(\ref{ala})`). -/
structure AffineLagrangian2D (U : Opens SpaceTime2D) where
  /-- Coefficient $m_x(t,x,y)$ multiplying $v_x$. -/
  mx : U → ℝ
  /-- Coefficient $m_y(t,x,y)$ multiplying $v_y$. -/
  my : U → ℝ
  /-- Autonomous/potential term $H(t,x,y)$. -/
  H : U → ℝ
  /-- Smoothness of $m_x$. -/
  mx_smooth : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ mx
  /-- Smoothness of $m_y$. -/
  my_smooth : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ my
  /-- Smoothness of $H$. -/
  H_smooth : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ H

namespace AffineLagrangian2D

variable {U : Opens SpaceTime2D} (L : AffineLagrangian2D U)

/-- Evaluation of the affine Lagrangian $L(t,x,y,v_x,v_y) = m_x v_x + m_y v_y + H$
(equation `(\ref{ala})`). -/
def eval (u : U) (vx vy : ℝ) : ℝ :=
  L.mx u * vx + L.my u * vy + L.H u

/-- Definitional expansion of `AffineLagrangian2D.eval`. -/
lemma eval_def (u : U) (vx vy : ℝ) :
    L.eval u vx vy = L.mx u * vx + L.my u * vy + L.H u := by
  rw [eval]

/-- Associated smooth 1-form $\lambda = m_x\,dx + m_y\,dy + H\,dt$ on `U`
(equation `(\ref{1flambda})`). -/
def oneForm : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 1 :=
  smulSmoothForm L.mx L.mx_smooth (dxForm U) +
    smulSmoothForm L.my L.my_smooth (dyForm U) +
    smulSmoothForm L.H L.H_smooth (dtForm U)

/-- The total-time-derivative tangent vector $\mathbf{T}(t,x,y,v_x,v_y) = \partial_t +
v_x\partial_x + v_y\partial_y$ along the projection $\pi : \mathbb{R}\times T\mathbb{R}^2 \to
\mathbb{R}\times\mathbb{R}^2$. -/
def totalTimeVector (vx vy : ℝ) (u : U) : TangentSpace 𝓘(ℝ, SpaceTime2D) u :=
  (1, vx, vy)

/-- Contraction $i_{\mathbf{T}}\lambda$ reproduces the affine Lagrangian `L.eval u vx vy`
(Section 2, $L = i_{\mathbf{T}}\lambda$). -/
theorem oneForm_apply_totalTimeVector (u : U) (vx vy : ℝ) :
    L.oneForm.1 u ![totalTimeVector vx vy u] = L.eval u vx vy := by
  simp only [oneForm, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, smulSmoothForm_apply, dxForm_apply, dyForm_apply,
    dtForm_apply, totalTimeVector, eval]
  simp

/-- The vorticity/regularity coefficient $\mu = \partial_x m_y - \partial_y m_x$
(equation `(\ref{mu})`). -/
def mu (u : U) : ℝ :=
  dxPartOn L.my u - dyPartOn L.mx u

/-- The first right-hand side component $\mathrm{w}_x = \partial_t m_x - \partial_x H$
(equation `(\ref{mu})`). -/
def wx (u : U) : ℝ :=
  dtPartOn L.mx u - dxPartOn L.H u

/-- The second right-hand side component $\mathrm{w}_y = \partial_t m_y - \partial_y H$
(equation `(\ref{mu})`). -/
def wy (u : U) : ℝ :=
  dtPartOn L.my u - dyPartOn L.H u

/-- Definitional expansion of `AffineLagrangian2D.mu`. -/
lemma mu_def (u : U) : L.mu u = dxPartOn L.my u - dyPartOn L.mx u := by
  rw [mu]

/-- Definitional expansion of `AffineLagrangian2D.wx`. -/
lemma wx_def (u : U) : L.wx u = dtPartOn L.mx u - dxPartOn L.H u := by
  rw [wx]

/-- Definitional expansion of `AffineLagrangian2D.wy`. -/
lemma wy_def (u : U) : L.wy u = dtPartOn L.my u - dyPartOn L.H u := by
  rw [wy]

/-- Smoothness of $\mu$. -/
lemma mu_smooth : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ L.mu :=
  (contMDiff_dxPartOn L.my_smooth).sub (contMDiff_dyPartOn L.mx_smooth)

/-- Smoothness of $\mathrm{w}_x$. -/
lemma wx_smooth : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ L.wx :=
  (contMDiff_dtPartOn L.mx_smooth).sub (contMDiff_dxPartOn L.H_smooth)

/-- Smoothness of $\mathrm{w}_y$. -/
lemma wy_smooth : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ L.wy :=
  (contMDiff_dtPartOn L.my_smooth).sub (contMDiff_dyPartOn L.H_smooth)

/-- The skew-symmetric $2 \times 2$ Euler–Lagrange matrix $M = \begin{pmatrix} 0 & \mu \\
-\mu & 0 \end{pmatrix}$ (equation `(\ref{ecl})`). -/
def elMatrix (u : U) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, L.mu u; -L.mu u, 0]

/-- Determinant of $M$ is $\mu^2$. -/
@[simp]
lemma det_elMatrix (u : U) : (L.elMatrix u).det = (L.mu u) ^ 2 := by
  simp [elMatrix, Matrix.det_fin_two, sq]

/-- The Euler–Lagrange first-order matrix equation $M \begin{pmatrix}\dot{x} \\ \dot{y}
\end{pmatrix} = \begin{pmatrix}\mathrm{w}_x \\ \mathrm{w}_y\end{pmatrix}$
(equation `(\ref{ecl})`). -/
def EulerLagrangeEqAt (u : U) (vx vy : ℝ) : Prop :=
  L.elMatrix u *ᵥ ![vx, vy] = ![L.wx u, L.wy u]

lemma eulerLagrangeEqAt_iff (u : U) (vx vy : ℝ) :
    L.EulerLagrangeEqAt u vx vy ↔ L.mu u * vy = L.wx u ∧ -L.mu u * vx = L.wy u := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [EulerLagrangeEqAt, elMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun h 0
    · simpa [EulerLagrangeEqAt, elMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun h 1
  · rintro ⟨h1, h2⟩
    ext i
    fin_cases i <;>
      simp [elMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1, h2]

/-- Equivalence between the variational Euler–Lagrange equations
$\frac{d}{dt}(\partial_{v_x} L) - \partial_x L = 0$,
$\frac{d}{dt}(\partial_{v_y} L) - \partial_y L = 0$ along a curve $(x(t), y(t))$ and the
first-order matrix system $M\dot{X} = W$ (`(\ref{ecl})`). -/
theorem variational_eulerLagrange_iff (x y : ℝ → ℝ) (t : ℝ)
    (hx : HasDerivAt x (deriv x t) t) (hy : HasDerivAt y (deriv y t) t)
    (hu : (t, x t, y t) ∈ U) :
    let u : U := ⟨(t, x t, y t), hu⟩
    (deriv (fun s ↦ extendByZeroFn L.mx (s, x s, y s)) t -
        (dxPartOn L.mx u * deriv x t + dxPartOn L.my u * deriv y t + dxPartOn L.H u) = 0 ∧
      deriv (fun s ↦ extendByZeroFn L.my (s, x s, y s)) t -
        (dyPartOn L.mx u * deriv x t + dyPartOn L.my u * deriv y t + dyPartOn L.H u) = 0) ↔
    L.EulerLagrangeEqAt ⟨(t, x t, y t), hu⟩ (deriv x t) (deriv y t) := by
  dsimp only
  let u : U := ⟨(t, x t, y t), hu⟩
  have hγ : HasDerivAt (fun s : ℝ ↦ ((s, x s, y s) : SpaceTime2D)) (1, deriv x t, deriv y t) t :=
    (hasDerivAt_id t).prodMk (hx.prodMk hy)
  have hmx_tot : deriv (fun s ↦ extendByZeroFn L.mx (s, x s, y s)) t =
      dtPartOn L.mx u + dxPartOn L.mx u * deriv x t + dyPartOn L.mx u * deriv y t := by
    have hd := ((contDiffAt_extendByZeroFn L.mx_smooth u).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hγ
    have hd_eq : deriv (fun s ↦ extendByZeroFn L.mx (s, x s, y s)) t =
        fderiv ℝ (extendByZeroFn L.mx) u.1 (1, deriv x t, deriv y t) := hd.deriv
    rw [hd_eq, fderiv_spaceTime2D_apply]
    simp only [u, dtPartOn_apply, dxPartOn_apply, dyPartOn_apply, dtPart_apply, dxPart_apply,
      dyPart_apply]
    ring
  have hmy_tot : deriv (fun s ↦ extendByZeroFn L.my (s, x s, y s)) t =
      dtPartOn L.my u + dxPartOn L.my u * deriv x t + dyPartOn L.my u * deriv y t := by
    have hd := ((contDiffAt_extendByZeroFn L.my_smooth u).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hγ
    have hd_eq : deriv (fun s ↦ extendByZeroFn L.my (s, x s, y s)) t =
        fderiv ℝ (extendByZeroFn L.my) u.1 (1, deriv x t, deriv y t) := hd.deriv
    rw [hd_eq, fderiv_spaceTime2D_apply]
    simp only [u, dtPartOn_apply, dxPartOn_apply, dyPartOn_apply, dtPart_apply, dxPart_apply,
      dyPart_apply]
    ring
  rw [hmx_tot, hmy_tot, eulerLagrangeEqAt_iff]
  simp only [u, mu, wx, wy]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- The closure identity $\partial_t \mu + \partial_x(-\mathrm{w}_y) + \partial_y \mathrm{w}_x = 0$
expressing $d^2\lambda = 0$ (equation `(\ref{mu/w})`). -/
theorem closure_identity (u : U) :
    dtPartOn L.mu u + dxPartOn (fun w ↦ -L.wy w) u + dyPartOn L.wx u = 0 := by
  have hmx2 : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) 2 L.mx := L.mx_smooth.of_le (by simp)
  have hmy2 : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) 2 L.my := L.my_smooth.of_le (by simp)
  have hH2 : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) 2 L.H := L.H_smooth.of_le (by simp)
  have h1 : dtPartOn L.mu u = dtPartOn (dxPartOn L.my) u - dtPartOn (dyPartOn L.mx) u := by
    have heq : extendByZeroFn L.mu =ᶠ[𝓝 u.1]
        fun p ↦ extendByZeroFn (dxPartOn L.my) p - extendByZeroFn (dyPartOn L.mx) p := by
      filter_upwards [U.isOpen.mem_nhds u.2] with p hp
      have hp' : p ∈ U := hp
      simp [extendByZeroFn_of_mem, hp', mu]
    simp only [dtPartOn_apply, heq.fderiv_eq]
    rw [fderiv_fun_sub
      ((contDiffAt_extendByZeroFn (contMDiff_dxPartOn L.my_smooth) u).differentiableAt (by simp))
      ((contDiffAt_extendByZeroFn (contMDiff_dyPartOn L.mx_smooth) u).differentiableAt (by simp))]
    rfl
  have h2 : dxPartOn (fun w ↦ -L.wy w) u =
      dxPartOn (dyPartOn L.H) u - dxPartOn (dtPartOn L.my) u := by
    have heq : extendByZeroFn (fun w ↦ -L.wy w) =ᶠ[𝓝 u.1]
        fun p ↦ extendByZeroFn (dyPartOn L.H) p - extendByZeroFn (dtPartOn L.my) p := by
      filter_upwards [U.isOpen.mem_nhds u.2] with p hp
      have hp' : p ∈ U := hp
      simp [extendByZeroFn_of_mem, hp', wy]
    simp only [dxPartOn_apply, heq.fderiv_eq]
    rw [fderiv_fun_sub
      ((contDiffAt_extendByZeroFn (contMDiff_dyPartOn L.H_smooth) u).differentiableAt (by simp))
      ((contDiffAt_extendByZeroFn (contMDiff_dtPartOn L.my_smooth) u).differentiableAt (by simp))]
    rfl
  have h3 : dyPartOn L.wx u = dyPartOn (dtPartOn L.mx) u - dyPartOn (dxPartOn L.H) u := by
    have heq : extendByZeroFn L.wx =ᶠ[𝓝 u.1]
        fun p ↦ extendByZeroFn (dtPartOn L.mx) p - extendByZeroFn (dxPartOn L.H) p := by
      filter_upwards [U.isOpen.mem_nhds u.2] with p hp
      have hp' : p ∈ U := hp
      simp [extendByZeroFn_of_mem, hp', wx]
    simp only [dyPartOn_apply, heq.fderiv_eq]
    rw [fderiv_fun_sub
      ((contDiffAt_extendByZeroFn (contMDiff_dtPartOn L.mx_smooth) u).differentiableAt (by simp))
      ((contDiffAt_extendByZeroFn (contMDiff_dxPartOn L.H_smooth) u).differentiableAt (by simp))]
    rfl
  rw [h1, h2, h3, dtPartOn_dxPartOn_comm hmy2 u, dtPartOn_dyPartOn_comm hmx2 u,
    dxPartOn_dyPartOn_comm hH2 u]
  ring

/-- Exterior derivative $d\lambda = \mathrm{w}_x\,dt\wedge dx + \mathrm{w}_y\,dt\wedge dy +
\mu\,dx\wedge dy$ (equation `(\ref{diflambda})`). -/
theorem mextDeriv_oneForm :
    mextDeriv L.oneForm.1 =
      (smulSmoothForm L.wx L.wx_smooth (SmoothForm.wedge (dtForm U) (dxForm U)) +
        smulSmoothForm L.wy L.wy_smooth (SmoothForm.wedge (dtForm U) (dyForm U)) +
        smulSmoothForm L.mu L.mu_smooth (SmoothForm.wedge (dxForm U) (dyForm U))).1 := by
  funext u
  ext v
  have h1 : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [h1]
  have heq : RoughForm.inChartAt L.oneForm.1 u =ᶠ[𝓝 u.1]
      fun p : SpaceTime2D ↦
        extendByZeroFn L.mx p • dxCLM + extendByZeroFn L.my p • dyCLM +
          extendByZeroFn L.H p • dtCLM := by
    have hsub := subtype_val_chartAt_symm_eventuallyEq u
    filter_upwards [U.isOpen.mem_nhds u.2, hsub, hsub.eventually_nhds] with p hp hsp hsub_p
    have hp' : p ∈ U := hp
    have hidx : (extChartAt 𝓘(ℝ, SpaceTime2D) u).symm p = ⟨p, hp'⟩ := Subtype.ext hsp
    ext w
    have hmf : (mfderivWithin 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, SpaceTime2D)
        (extChartAt 𝓘(ℝ, SpaceTime2D) u).symm (range 𝓘(ℝ, SpaceTime2D)) p) (w 0) = w 0 := by
      have hid : writtenInExtChartAt 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, SpaceTime2D) p
          (extChartAt 𝓘(ℝ, SpaceTime2D) u).symm =ᶠ[𝓝 p] id := by
        filter_upwards [hsub_p] with q hq
        change ((chartAt SpaceTime2D u).symm q : SpaceTime2D) = q
        exact hq
      have hmd : MDifferentiableWithinAt 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, SpaceTime2D)
          (extChartAt 𝓘(ℝ, SpaceTime2D) u).symm (range 𝓘(ℝ, SpaceTime2D)) p := by
        rw [mdifferentiableWithinAt_iff]
        refine ⟨?_, ?_⟩
        · rw [Topology.IsInducing.subtypeVal.continuousWithinAt_iff]
          exact (continuousAt_id.congr_of_eventuallyEq hsub_p).continuousWithinAt
        · simp only [modelWithCornersSelf_coe, range_id, extChartAt_self_apply,
            preimage_univ, univ_inter, differentiableWithinAt_univ, id_eq]
          exact differentiableAt_id.congr_of_eventuallyEq hid
      rw [hmd.mfderivWithin]
      simp only [modelWithCornersSelf_coe, range_id, extChartAt_self_apply,
        preimage_univ, univ_inter, fderivWithin_univ, id_eq]
      rw [hid.fderiv_eq, fderiv_id]
      rfl
    rw [RoughForm.inChartAt_apply]
    simp only [oneForm, SmoothForm.add_toRoughForm, Pi.add_apply, hmf,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      smulSmoothForm_apply, dxForm_apply, dyForm_apply, dtForm_apply,
      extendByZeroFn_of_mem _ hp', dxCLM_apply, dyCLM_apply, dtCLM_apply]
    rw [hidx]
  simp only [mextDeriv_def, modelWithCornersSelf_coe, range_id, extDerivWithin_univ]
  have hpt : (extChartAt 𝓘(ℝ, SpaceTime2D) u) u = u.1 := rfl
  rw [hpt, heq.extDeriv_eq]
  change (extDeriv (fun p : SpaceTime2D ↦
      extendByZeroFn L.mx p • dxCLM + extendByZeroFn L.my p • dyCLM +
        extendByZeroFn L.H p • dtCLM) u.1) ![v 0, v 1] =
    ((smulSmoothForm L.wx L.wx_smooth (SmoothForm.wedge (dtForm U) (dxForm U))).1 u +
      (smulSmoothForm L.wy L.wy_smooth (SmoothForm.wedge (dtForm U) (dyForm U))).1 u +
      (smulSmoothForm L.mu L.mu_smooth (SmoothForm.wedge (dxForm U) (dyForm U))).1 u)
      ![v 0, v 1]
  simp only [ContinuousAlternatingMap.add_apply, smulSmoothForm_apply, SmoothForm.coe_wedge,
    RoughForm.wedge_apply_one_one, dtForm_apply, dxForm_apply, dyForm_apply, Matrix.cons_val_zero]
  let w₀ : SpaceTime2D := v 0
  let w₁ : SpaceTime2D := v 1
  change (extDeriv (fun p : SpaceTime2D ↦
      extendByZeroFn L.mx p • dxCLM + extendByZeroFn L.my p • dyCLM +
        extendByZeroFn L.H p • dtCLM) u.1) ![w₀, w₁] =
    L.wx u * (w₀.1 * w₁.2.1 - w₁.1 * w₀.2.1) +
      L.wy u * (w₀.1 * w₁.2.2 - w₁.1 * w₀.2.2) +
      L.mu u * (w₀.2.1 * w₁.2.2 - w₁.2.1 * w₀.2.2)
  rw [extDeriv_apply_pair]
  have hfderiv (w : SpaceTime2D) :
      fderiv ℝ (fun p : SpaceTime2D ↦
        extendByZeroFn L.mx p • dxCLM + extendByZeroFn L.my p • dyCLM +
          extendByZeroFn L.H p • dtCLM) u.1 w =
      fderiv ℝ (extendByZeroFn L.mx) u.1 w • dxCLM +
        fderiv ℝ (extendByZeroFn L.my) u.1 w • dyCLM +
        fderiv ℝ (extendByZeroFn L.H) u.1 w • dtCLM := by
    have hmx := ((contDiffAt_extendByZeroFn L.mx_smooth u).differentiableAt (by simp)).hasFDerivAt
    have hmy := ((contDiffAt_extendByZeroFn L.my_smooth u).differentiableAt (by simp)).hasFDerivAt
    have hH := ((contDiffAt_extendByZeroFn L.H_smooth u).differentiableAt (by simp)).hasFDerivAt
    have htot := ((hmx.smul_const dxCLM).add (hmy.smul_const dyCLM)).add (hH.smul_const dtCLM)
    exact congrFun (congrArg DFunLike.coe htot.fderiv) w
  simp only [hfderiv, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, dxCLM_apply, dyCLM_apply, dtCLM_apply,
    fderiv_spaceTime2D_apply (extendByZeroFn L.mx) u.1,
    fderiv_spaceTime2D_apply (extendByZeroFn L.my) u.1,
    fderiv_spaceTime2D_apply (extendByZeroFn L.H) u.1,
    wx, wy, mu, dtPartOn_apply, dxPartOn_apply, dyPartOn_apply, eT_eq, eX_eq, eY_eq]
  ring

/-- The smooth exterior derivative 2-form $d\lambda$ on `U`. -/
def dOneForm : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 2 :=
  ⟨mextDeriv L.oneForm.1, mextDeriv_mem_smoothBundleForms L.oneForm.2⟩

/-- Underlying rough 2-form of `AffineLagrangian2D.dOneForm`. -/
@[simp]
lemma dOneForm_coe : L.dOneForm.1 = mextDeriv L.oneForm.1 := by
  rw [dOneForm]

/-- The 2-form $d\lambda$ is closed: $d(d\lambda) = 0$. -/
theorem mextDeriv_oneForm_isClosed : mextDeriv (mextDeriv L.oneForm.1) = 0 :=
  SmoothForm.mextDeriv_mextDeriv L.oneForm

/-- The smooth 2-form $d\lambda$ is closed. -/
theorem dOneForm_isClosed : L.dOneForm.IsClosed := by
  rw [SmoothForm.isClosed_def, dOneForm_coe]
  exact L.mextDeriv_oneForm_isClosed

/-- Adding any closed smooth 1-form to $\lambda$ leaves $d\lambda$ invariant. -/
theorem mextDeriv_oneForm_closed_shift (α : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 1)
    (hα : α.IsClosed) :
    mextDeriv (L.oneForm + α).1 = mextDeriv L.oneForm.1 := by
  rw [← mextDerivₗ_apply 𝓘(ℝ, SpaceTime2D) 1 (L.oneForm + α), map_add,
    SmoothForm.add_toRoughForm, mextDerivₗ_apply, mextDerivₗ_apply,
    (SmoothForm.isClosed_def α).mp hα, add_zero]

/-- Regularity condition $\mu(t,x,y) \neq 0$ everywhere on `U` (Section 2). -/
def IsRegular : Prop :=
  ∀ u : U, L.mu u ≠ 0

lemma isRegular_def : L.IsRegular ↔ ∀ u : U, L.mu u ≠ 0 := by rw [IsRegular]

/-- Normal-form first-order ODE system $\dot{x} = -\mathrm{w}_y/\mu$, $\dot{y} = \mathrm{w}_x/\mu$
(equation `(\ref{ec1})`). -/
def NormalFormAt (u : U) (vx vy : ℝ) : Prop :=
  vx = -L.wy u / L.mu u ∧ vy = L.wx u / L.mu u

/-- In the regular case $\mu \neq 0$, the Euler–Lagrange matrix system $M\dot{X} = W$ is
equivalent to the normal-form ODE system `(\ref{ec1})`. -/
theorem eulerLagrangeEqAt_iff_normalFormAt (hreg : L.IsRegular) (u : U) (vx vy : ℝ) :
    L.EulerLagrangeEqAt u vx vy ↔ L.NormalFormAt u vx vy := by
  have hmu := hreg u
  rw [eulerLagrangeEqAt_iff, NormalFormAt]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · field_simp [hmu]
      linarith
    · field_simp [hmu]
      linarith
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    refine ⟨?_, ?_⟩
    · field_simp [hmu]
    · field_simp [hmu]

/-- The dynamical vector field $\Gamma = \partial_t - \frac{\mathrm{w}_y}{\mu}\partial_x +
\frac{\mathrm{w}_x}{\mu}\partial_y \in \mathfrak{X}(U)$ (equation `(\ref{vfg})`). -/
def dynamicalField (hreg : L.IsRegular) : VectorField3D U where
  vt _ := 1
  vx u := -L.wy u / L.mu u
  vy u := L.wx u / L.mu u
  vt_smooth := contMDiff_const
  vx_smooth := fun u ↦ (L.wy_smooth u).neg.mul ((L.mu_smooth u).inv₀ (hreg u))
  vy_smooth := fun u ↦ (L.wx_smooth u).mul ((L.mu_smooth u).inv₀ (hreg u))

/-- Time component of `AffineLagrangian2D.dynamicalField`. -/
@[simp]
lemma dynamicalField_vt (hreg : L.IsRegular) (u : U) :
    (L.dynamicalField hreg).vt u = 1 := by
  rw [dynamicalField]

/-- First spatial component of `AffineLagrangian2D.dynamicalField`. -/
@[simp]
lemma dynamicalField_vx (hreg : L.IsRegular) (u : U) :
    (L.dynamicalField hreg).vx u = -L.wy u / L.mu u := by
  rw [dynamicalField]

/-- Second spatial component of `AffineLagrangian2D.dynamicalField`. -/
@[simp]
lemma dynamicalField_vy (hreg : L.IsRegular) (u : U) :
    (L.dynamicalField hreg).vy u = L.wx u / L.mu u := by
  rw [dynamicalField]

/-- Property 1 (kernel characterization): when $\mu \neq 0$, a vector field
$X = C\partial_t + A\partial_x + B\partial_y$ satisfies $i(X)d\lambda = 0$ if and only if
$X = C\,\Gamma$. -/
theorem ker_mextDeriv_oneForm_iff (hreg : L.IsRegular) (X : VectorField3D U) :
    RoughForm.interior X.toSection (mextDeriv L.oneForm.1) = 0 ↔
      ∀ u : U, X.vx u = X.vt u * (-L.wy u / L.mu u) ∧
        X.vy u = X.vt u * (L.wx u / L.mu u) := by
  rw [L.mextDeriv_oneForm]
  constructor
  · intro hker u
    have hmu := hreg u
    let v0 : TangentSpace 𝓘(ℝ, SpaceTime2D) u := ((0 : ℝ), (1 : ℝ), (0 : ℝ))
    let v1 : TangentSpace 𝓘(ℝ, SpaceTime2D) u := ((0 : ℝ), (0 : ℝ), (1 : ℝ))
    have h0 := DFunLike.congr_fun (congrFun hker u) ![v0]
    have h1 := DFunLike.congr_fun (congrFun hker u) ![v1]
    change (RoughForm.interior X.toSection
      (smulSmoothForm L.wx L.wx_smooth (SmoothForm.wedge (dtForm U) (dxForm U)) +
        smulSmoothForm L.wy L.wy_smooth (SmoothForm.wedge (dtForm U) (dyForm U)) +
        smulSmoothForm L.mu L.mu_smooth (SmoothForm.wedge (dxForm U) (dyForm U))).1 u)
      ![v0] = 0 at h0
    change (RoughForm.interior X.toSection
      (smulSmoothForm L.wx L.wx_smooth (SmoothForm.wedge (dtForm U) (dxForm U)) +
        smulSmoothForm L.wy L.wy_smooth (SmoothForm.wedge (dtForm U) (dyForm U)) +
        smulSmoothForm L.mu L.mu_smooth (SmoothForm.wedge (dxForm U) (dyForm U))).1 u)
      ![v1] = 0 at h1
    simp only [RoughForm.interior_apply, SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, smulSmoothForm_apply, SmoothForm.coe_wedge,
      RoughForm.wedge_apply_one_one, dtForm_apply, dxForm_apply, dyForm_apply,
      Matrix.cons_val_zero] at h0 h1
    simp only [VectorField3D.toSection_apply, v0, v1] at h0 h1
    refine ⟨?_, ?_⟩
    · field_simp [hmu]
      linarith
    · field_simp [hmu]
      linarith
  · intro hprop
    funext u
    ext w
    have hw : w = ![w 0] := by ext i; fin_cases i; rfl
    rw [hw]
    obtain ⟨hA, hB⟩ := hprop u
    have hmu := hreg u
    change (RoughForm.interior X.toSection
      (smulSmoothForm L.wx L.wx_smooth (SmoothForm.wedge (dtForm U) (dxForm U)) +
        smulSmoothForm L.wy L.wy_smooth (SmoothForm.wedge (dtForm U) (dyForm U)) +
        smulSmoothForm L.mu L.mu_smooth (SmoothForm.wedge (dxForm U) (dyForm U))).1 u)
      ![w 0] = 0
    simp only [RoughForm.interior_apply, SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, smulSmoothForm_apply, SmoothForm.coe_wedge,
      RoughForm.wedge_apply_one_one, dtForm_apply, dxForm_apply, dyForm_apply,
      Matrix.cons_val_zero]
    simp only [VectorField3D.toSection_apply]
    rw [hA, hB]
    field_simp [hmu]
    ring

/-- Property 1 (uniqueness of $\Gamma$): in the regular case $\mu \neq 0$, $\Gamma$ is the unique
vector field satisfying $i(\Gamma)dt = 1$ and $i(\Gamma)d\lambda = 0$. -/
theorem dynamicalField_unique (hreg : L.IsRegular) :
    (∀ u : U, RoughForm.interior (L.dynamicalField hreg).toSection (dtForm U).1 u ![] = 1) ∧
    (RoughForm.interior (L.dynamicalField hreg).toSection (mextDeriv L.oneForm.1) = 0) ∧
    ∀ X : VectorField3D U,
      (∀ u : U, RoughForm.interior X.toSection (dtForm U).1 u ![] = 1) →
      RoughForm.interior X.toSection (mextDeriv L.oneForm.1) = 0 →
      X.toSection = (L.dynamicalField hreg).toSection := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    simp [RoughForm.interior_apply, dtForm_apply, VectorField3D.toSection_apply]
  · rw [L.ker_mextDeriv_oneForm_iff hreg]
    intro u
    simp only [dynamicalField]
    exact ⟨by ring, by ring⟩
  · intro X hdt hker
    rw [L.ker_mextDeriv_oneForm_iff hreg] at hker
    funext u
    have ht : X.vt u = 1 := by
      simpa [RoughForm.interior_apply, dtForm_apply, VectorField3D.toSection_apply] using hdt u
    obtain ⟨hx, hy⟩ := hker u
    change (X.toSection u : SpaceTime2D) = ((L.dynamicalField hreg).toSection u : SpaceTime2D)
    simp only [VectorField3D.toSection_apply, dynamicalField, ht, hx, hy, one_mul]
    rfl

private lemma dOneForm_bilinFormAt_apply (u : U)
    (v w : TangentSpace 𝓘(ℝ, SpaceTime2D) u) :
    L.dOneForm.bilinFormAt u v w =
      L.wx u * (v.1 * w.2.1 - w.1 * v.2.1) +
      L.wy u * (v.1 * w.2.2 - w.1 * v.2.2) +
      L.mu u * (v.2.1 * w.2.2 - w.2.1 * v.2.2) := by
  rw [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply, dOneForm_coe, L.mextDeriv_oneForm]
  simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    smulSmoothForm_apply, SmoothForm.coe_wedge, RoughForm.wedge_apply_one_one, dtForm_apply,
    dxForm_apply, dyForm_apply, Matrix.cons_val_zero]

/-- Pointwise kernel of the bilinear form of $d\lambda$ at a regular point is the line spanned by
the dynamical vector field $\Gamma$. -/
theorem ker_dOneForm_bilinFormAt_eq_span (hreg : L.IsRegular) (u : U) :
    LinearMap.ker (L.dOneForm.bilinFormAt u) =
      Submodule.span ℝ {(L.dynamicalField hreg).toSection u} := by
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have hmu := hreg u
    let ex : TangentSpace 𝓘(ℝ, SpaceTime2D) u := ((0 : ℝ), (1 : ℝ), (0 : ℝ))
    let ey : TangentSpace 𝓘(ℝ, SpaceTime2D) u := ((0 : ℝ), (0 : ℝ), (1 : ℝ))
    have hx : L.dOneForm.bilinFormAt u v ex = 0 := by rw [hv]; rfl
    have hy : L.dOneForm.bilinFormAt u v ey = 0 := by rw [hv]; rfl
    rw [L.dOneForm_bilinFormAt_apply] at hx hy
    simp only [ex, ey] at hx hy
    refine ⟨v.1, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · change (v.1 • ((L.dynamicalField hreg).toSection u : SpaceTime2D)).1 = v.1
      rw [VectorField3D.toSection_apply, dynamicalField_vt]
      exact mul_one v.1
    · change (v.1 • ((L.dynamicalField hreg).toSection u : SpaceTime2D)).2.1 = v.2.1
      rw [VectorField3D.toSection_apply, dynamicalField_vx]
      change v.1 * (-L.wy u / L.mu u) = v.2.1
      field_simp [hmu]
      linarith
    · change (v.1 • ((L.dynamicalField hreg).toSection u : SpaceTime2D)).2.2 = v.2.2
      rw [VectorField3D.toSection_apply, dynamicalField_vy]
      change v.1 * (L.wx u / L.mu u) = v.2.2
      field_simp [hmu]
      linarith
  · rintro ⟨c, rfl⟩
    ext w
    simp only [LinearMap.zero_apply]
    rw [L.dOneForm_bilinFormAt_apply]
    have hmu := hreg u
    have h1 : (c • (L.dynamicalField hreg).toSection u).1 = c := by
      rw [VectorField3D.toSection_apply, dynamicalField_vt]
      exact mul_one c
    have h2 : (c • (L.dynamicalField hreg).toSection u).2.1 = c * (-L.wy u / L.mu u) := by
      rw [VectorField3D.toSection_apply, dynamicalField_vx]
      rfl
    have h3 : (c • (L.dynamicalField hreg).toSection u).2.2 = c * (L.wx u / L.mu u) := by
      rw [VectorField3D.toSection_apply, dynamicalField_vy]
      rfl
    rw [h1, h2, h3]
    field_simp [hmu]
    ring

/-- Pointwise rank of the closed 2-form $d\lambda$ is $2$ at every regular point. -/
theorem finrank_range_dOneForm_bilinFormAt (hreg : L.IsRegular) (u : U) :
    Module.finrank ℝ (LinearMap.range (L.dOneForm.bilinFormAt u)) = 2 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (L.dOneForm.bilinFormAt u)
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, SpaceTime2D) u) = 3 := by
    change Module.finrank ℝ (ℝ × ℝ × ℝ) = 3
    simp [Module.finrank_prod]
  have hne : (L.dynamicalField hreg).toSection u ≠ 0 := by
    intro h0
    have h1 : ((L.dynamicalField hreg).toSection u : SpaceTime2D).1 = 0 := by
      rw [h0]
      rfl
    simp only [VectorField3D.toSection_apply, dynamicalField_vt] at h1
    exact one_ne_zero h1
  have hker : Module.finrank ℝ (LinearMap.ker (L.dOneForm.bilinFormAt u)) = 1 := by
    rw [L.ker_dOneForm_bilinFormAt_eq_span hreg u, finrank_span_singleton hne]
  omega

/-- Gauge transformation $m_x \mapsto m_x + \partial_x f$, $m_y \mapsto m_y + \partial_y f$,
$H \mapsto H + \partial_t f$ induced by a smooth function `f : U → ℝ` (equation `(\ref{dfamb})`). -/
def gaugeTransform (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f) :
    AffineLagrangian2D U where
  mx u := L.mx u + dxPartOn f u
  my u := L.my u + dyPartOn f u
  H u := L.H u + dtPartOn f u
  mx_smooth := L.mx_smooth.add (contMDiff_dxPartOn hf)
  my_smooth := L.my_smooth.add (contMDiff_dyPartOn hf)
  H_smooth := L.H_smooth.add (contMDiff_dtPartOn hf)

/-- First velocity coefficient of `AffineLagrangian2D.gaugeTransform`. -/
@[simp]
lemma gaugeTransform_mx (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f) (u : U) :
    (L.gaugeTransform f hf).mx u = L.mx u + dxPartOn f u := by
  rw [gaugeTransform]

/-- Second velocity coefficient of `AffineLagrangian2D.gaugeTransform`. -/
@[simp]
lemma gaugeTransform_my (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f) (u : U) :
    (L.gaugeTransform f hf).my u = L.my u + dyPartOn f u := by
  rw [gaugeTransform]

/-- Potential term of `AffineLagrangian2D.gaugeTransform`. -/
@[simp]
lemma gaugeTransform_H (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f) (u : U) :
    (L.gaugeTransform f hf).H u = L.H u + dtPartOn f u := by
  rw [gaugeTransform]

/-- Gauge transformations add $df$ to $\lambda$, shift $L$ by total time derivative $df/dt$,
and leave $\mu$, $\mathrm{w}_x$, $\mathrm{w}_y$, and $d\lambda$ invariant
(Section 2, equation `(\ref{dfamb})`). -/
theorem gaugeTransform_invariance (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f) :
    (L.gaugeTransform f hf).oneForm = L.oneForm + dSmoothFn f hf ∧
    (∀ u vx vy, (L.gaugeTransform f hf).eval u vx vy =
      L.eval u vx vy + (dtPartOn f u + dxPartOn f u * vx + dyPartOn f u * vy)) ∧
    (L.gaugeTransform f hf).mu = L.mu ∧
    (L.gaugeTransform f hf).wx = L.wx ∧
    (L.gaugeTransform f hf).wy = L.wy ∧
    mextDeriv (L.gaugeTransform f hf).oneForm.1 = mextDeriv L.oneForm.1 := by
  have hf2 : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) 2 f := hf.of_le (by simp)
  have hmu : (L.gaugeTransform f hf).mu = L.mu := by
    funext u
    have heq1 : extendByZeroFn (L.gaugeTransform f hf).my =ᶠ[𝓝 u.1]
        extendByZeroFn L.my + extendByZeroFn (dyPartOn f) := by
      filter_upwards [U.isOpen.mem_nhds u.2] with p hp
      change extendByZeroFn (L.gaugeTransform f hf).my p =
        extendByZeroFn L.my p + extendByZeroFn (dyPartOn f) p
      rw [extendByZeroFn_of_mem _ hp, extendByZeroFn_of_mem _ hp, extendByZeroFn_of_mem _ hp]
      rfl
    have heq2 : extendByZeroFn (L.gaugeTransform f hf).mx =ᶠ[𝓝 u.1]
        extendByZeroFn L.mx + extendByZeroFn (dxPartOn f) := by
      filter_upwards [U.isOpen.mem_nhds u.2] with p hp
      change extendByZeroFn (L.gaugeTransform f hf).mx p =
        extendByZeroFn L.mx p + extendByZeroFn (dxPartOn f) p
      rw [extendByZeroFn_of_mem _ hp, extendByZeroFn_of_mem _ hp, extendByZeroFn_of_mem _ hp]
      rfl
    have hd1 :=
      ((contDiffAt_extendByZeroFn L.my_smooth u).differentiableAt (by simp)).hasFDerivAt.add
        ((contDiffAt_extendByZeroFn (contMDiff_dyPartOn hf) u).differentiableAt
          (by simp)).hasFDerivAt
    have hd2 :=
      ((contDiffAt_extendByZeroFn L.mx_smooth u).differentiableAt (by simp)).hasFDerivAt.add
        ((contDiffAt_extendByZeroFn (contMDiff_dxPartOn hf) u).differentiableAt
          (by simp)).hasFDerivAt
    simp only [mu, dxPartOn_apply, dyPartOn_apply, heq1.fderiv_eq, heq2.fderiv_eq, hd1.fderiv,
      hd2.fderiv, add_apply]
    have hcomm := dxPartOn_dyPartOn_comm hf2 u
    simp only [dxPartOn_apply, dyPartOn_apply] at hcomm
    linarith
  have hwx : (L.gaugeTransform f hf).wx = L.wx := by
    funext u
    have heq1 : extendByZeroFn (L.gaugeTransform f hf).mx =ᶠ[𝓝 u.1]
        extendByZeroFn L.mx + extendByZeroFn (dxPartOn f) := by
      filter_upwards [U.isOpen.mem_nhds u.2] with p hp
      change extendByZeroFn (L.gaugeTransform f hf).mx p =
        extendByZeroFn L.mx p + extendByZeroFn (dxPartOn f) p
      rw [extendByZeroFn_of_mem _ hp, extendByZeroFn_of_mem _ hp, extendByZeroFn_of_mem _ hp]
      rfl
    have heq2 : extendByZeroFn (L.gaugeTransform f hf).H =ᶠ[𝓝 u.1]
        extendByZeroFn L.H + extendByZeroFn (dtPartOn f) := by
      filter_upwards [U.isOpen.mem_nhds u.2] with p hp
      change extendByZeroFn (L.gaugeTransform f hf).H p =
        extendByZeroFn L.H p + extendByZeroFn (dtPartOn f) p
      rw [extendByZeroFn_of_mem _ hp, extendByZeroFn_of_mem _ hp, extendByZeroFn_of_mem _ hp]
      rfl
    have hd1 :=
      ((contDiffAt_extendByZeroFn L.mx_smooth u).differentiableAt (by simp)).hasFDerivAt.add
        ((contDiffAt_extendByZeroFn (contMDiff_dxPartOn hf) u).differentiableAt
          (by simp)).hasFDerivAt
    have hd2 :=
      ((contDiffAt_extendByZeroFn L.H_smooth u).differentiableAt (by simp)).hasFDerivAt.add
        ((contDiffAt_extendByZeroFn (contMDiff_dtPartOn hf) u).differentiableAt
          (by simp)).hasFDerivAt
    simp only [wx, dtPartOn_apply, dxPartOn_apply, heq1.fderiv_eq, heq2.fderiv_eq, hd1.fderiv,
      hd2.fderiv, add_apply]
    have hcomm := dtPartOn_dxPartOn_comm hf2 u
    simp only [dtPartOn_apply, dxPartOn_apply] at hcomm
    linarith
  have hwy : (L.gaugeTransform f hf).wy = L.wy := by
    funext u
    have heq1 : extendByZeroFn (L.gaugeTransform f hf).my =ᶠ[𝓝 u.1]
        extendByZeroFn L.my + extendByZeroFn (dyPartOn f) := by
      filter_upwards [U.isOpen.mem_nhds u.2] with p hp
      change extendByZeroFn (L.gaugeTransform f hf).my p =
        extendByZeroFn L.my p + extendByZeroFn (dyPartOn f) p
      rw [extendByZeroFn_of_mem _ hp, extendByZeroFn_of_mem _ hp, extendByZeroFn_of_mem _ hp]
      rfl
    have heq2 : extendByZeroFn (L.gaugeTransform f hf).H =ᶠ[𝓝 u.1]
        extendByZeroFn L.H + extendByZeroFn (dtPartOn f) := by
      filter_upwards [U.isOpen.mem_nhds u.2] with p hp
      change extendByZeroFn (L.gaugeTransform f hf).H p =
        extendByZeroFn L.H p + extendByZeroFn (dtPartOn f) p
      rw [extendByZeroFn_of_mem _ hp, extendByZeroFn_of_mem _ hp, extendByZeroFn_of_mem _ hp]
      rfl
    have hd1 :=
      ((contDiffAt_extendByZeroFn L.my_smooth u).differentiableAt (by simp)).hasFDerivAt.add
        ((contDiffAt_extendByZeroFn (contMDiff_dyPartOn hf) u).differentiableAt
          (by simp)).hasFDerivAt
    have hd2 :=
      ((contDiffAt_extendByZeroFn L.H_smooth u).differentiableAt (by simp)).hasFDerivAt.add
        ((contDiffAt_extendByZeroFn (contMDiff_dtPartOn hf) u).differentiableAt
          (by simp)).hasFDerivAt
    simp only [wy, dtPartOn_apply, dyPartOn_apply, heq1.fderiv_eq, heq2.fderiv_eq, hd1.fderiv,
      hd2.fderiv, add_apply]
    have hcomm := dtPartOn_dyPartOn_comm hf2 u
    simp only [dtPartOn_apply, dyPartOn_apply] at hcomm
    linarith
  refine ⟨?_, ?_, hmu, hwx, hwy, ?_⟩
  · ext u v
    have h1 : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [h1]
    simp only [oneForm, gaugeTransform, SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, smulSmoothForm_apply, dxForm_apply, dyForm_apply,
      dtForm_apply, dSmoothFn_apply, Matrix.cons_val_zero]
    ring
  · intro u vx vy
    simp only [eval, gaugeTransform]
    ring
  · rw [(L.gaugeTransform f hf).mextDeriv_oneForm, L.mextDeriv_oneForm]
    funext u
    ext v
    simp [smulSmoothForm_apply, hmu, hwx, hwy]

/-- Property 2 (volume relation): $dt \wedge d\lambda = \mu\,\Omega$ (Section 2, item 2). -/
theorem dt_wedge_mextDeriv_oneForm :
    RoughForm.wedge (dtForm U).1 (mextDeriv L.oneForm.1) =
      (smulSmoothForm L.mu L.mu_smooth (volumeForm3D U)).1 := by
  rw [L.mextDeriv_oneForm]
  funext u
  ext v
  rw [RoughForm.wedge_apply]
  have hperm : ∀ σ : Equiv.Perm (Fin 3),
      Equiv.Perm.sign σ •
        ((dtForm U).1 u (fun i ↦ v (σ (Fin.castAdd (1 + 1) i))) *
          (smulSmoothForm L.wx L.wx_smooth (SmoothForm.wedge (dtForm U) (dxForm U)) +
            smulSmoothForm L.wy L.wy_smooth (SmoothForm.wedge (dtForm U) (dyForm U)) +
            smulSmoothForm L.mu L.mu_smooth (SmoothForm.wedge (dxForm U) (dyForm U))).1 u
            (fun j ↦ v (σ (Fin.natAdd 1 j)))) =
      Equiv.Perm.sign σ •
        ((v (σ 0)).1 *
          (L.wx u * ((v (σ 1)).1 * (v (σ 2)).2.1 - (v (σ 2)).1 * (v (σ 1)).2.1) +
           L.wy u * ((v (σ 1)).1 * (v (σ 2)).2.2 - (v (σ 2)).1 * (v (σ 1)).2.2) +
           L.mu u * ((v (σ 1)).2.1 * (v (σ 2)).2.2 - (v (σ 2)).2.1 * (v (σ 1)).2.2))) := by
    intro σ
    congr 1
    have h2 : ∀ (α β : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 1),
        (SmoothForm.wedge α β).1 u (fun j : Fin 2 ↦ v (σ (Fin.natAdd 1 j))) =
        (RoughForm.wedge α.1 β.1) u ![v (σ 1), v (σ 2)] := by
      intro α β
      rw [SmoothForm.coe_wedge]
      congr 1; ext j; fin_cases j <;> rfl
    have hcast : Fin.castAdd (1 + 1) (0 : Fin 1) = 0 := rfl
    simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      smulSmoothForm_apply, dtForm_apply, h2, RoughForm.wedge_apply_one_one,
      dxForm_apply, dyForm_apply, Matrix.cons_val_zero, hcast]
  rw [Finset.sum_congr rfl fun σ _ ↦ hperm σ]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
        Equiv.swap 0 1 * Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 0 1} := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hs12_0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have hs01_2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have hs02_1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  have hs120_0 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
  have hs120_1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2) 1 = 0 := by decide
  have hs120_2 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (0 : Fin 3) 2) 2 = 1 := by decide
  have hs210_0 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
  have hs210_1 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 1 = 2 := by decide
  have hs210_2 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) 2 = 0 := by decide
  simp only [smulSmoothForm_apply, volumeForm3D_apply, Units.smul_def, zsmul_eq_mul,
    Nat.factorial_succ, Nat.factorial_zero, Fin.isValue,
    hs12_0, hs01_2, hs02_1, hs120_0, hs120_1, hs120_2, hs210_0, hs210_1, hs210_2]
  norm_num
  ring

/-- Property 2 (contraction relation): in the regular case $\mu \neq 0$,
$\mu\,i(\Gamma)\Omega = d\lambda$ (Section 2, item 2). -/
theorem mu_smul_interior_volumeForm3D (hreg : L.IsRegular) :
    (fun u ↦ L.mu u • RoughForm.interior (L.dynamicalField hreg).toSection
      (volumeForm3D U).1 u) = mextDeriv L.oneForm.1 := by
  rw [L.mextDeriv_oneForm]
  funext u
  ext w
  have h1 : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
  rw [h1]
  have hmu := hreg u
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, interior_volumeForm3D_apply,
    dynamicalField, SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    smulSmoothForm_apply, SmoothForm.coe_wedge, RoughForm.wedge_apply_one_one, dtForm_apply,
    dxForm_apply, dyForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hmu]
  ring

/-- Property 2 (Lie derivative invariance): in the regular case $\mu \neq 0$,
$\mathcal{L}_{\mu\Gamma}\Omega = 0$ and $\mathcal{L}_\Gamma(\mu\Omega) = 0$
(Section 2, item 2). -/
theorem mlieDerivForm_mu_smul_volumeForm3D (hreg : L.IsRegular) :
    mlieDerivForm ((L.dynamicalField hreg).smulFn L.mu L.mu_smooth).toSection
      (volumeForm3D U).1 = 0 ∧
    mlieDerivForm (L.dynamicalField hreg).toSection
      (smulSmoothForm L.mu L.mu_smooth (volumeForm3D U)).1 = 0 := by
  have hcartan1 := TauCeti.SmoothForm.mlieDerivForm_eq_mextDeriv_interior
    (((L.dynamicalField hreg).smulFn L.mu L.mu_smooth).contMDiff_section_iff.mdifferentiable
      (by simp))
    ((volumeForm3D U).isClosed_of_finrank_le (by simp))
  have hcartan2 := TauCeti.SmoothForm.mlieDerivForm_eq_mextDeriv_interior
    ((L.dynamicalField hreg).contMDiff_section_iff.mdifferentiable (by simp))
    ((smulSmoothForm L.mu L.mu_smooth (volumeForm3D U)).isClosed_of_finrank_le (by simp))
  have hint : RoughForm.interior
      ((L.dynamicalField hreg).smulFn L.mu L.mu_smooth).toSection (volumeForm3D U).1 =
      mextDeriv L.oneForm.1 := by
    rw [← L.mu_smul_interior_volumeForm3D hreg]
    funext u
    ext w
    simp [RoughForm.interior_apply, VectorField3D.smulFn_vt, VectorField3D.smulFn_vx,
      VectorField3D.smulFn_vy, VectorField3D.toSection_apply, volumeForm3D_apply]
    ring
  have hint2 : RoughForm.interior (L.dynamicalField hreg).toSection
      (smulSmoothForm L.mu L.mu_smooth (volumeForm3D U)).1 =
      mextDeriv L.oneForm.1 := by
    rw [← L.mu_smul_interior_volumeForm3D hreg]
    funext u
    ext w
    simp [RoughForm.interior_apply, smulSmoothForm_apply]
  refine ⟨?_, ?_⟩
  · rw [hcartan1, hint, SmoothForm.mextDeriv_mextDeriv]
  · rw [hcartan2, hint2, SmoothForm.mextDeriv_mextDeriv]

end AffineLagrangian2D

private lemma contMDiff_exp_two_mul (b : ℝ) :
    ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞
      (fun u : (⊤ : Opens SpaceTime2D) ↦ Real.exp (2 * b * u.1.1)) := by
  have hc : ContDiff ℝ ∞ (fun p : SpaceTime2D ↦ Real.exp (2 * b * p.1)) :=
    Real.contDiff_exp.comp ((contDiff_const (c := 2 * b)).mul contDiff_fst)
  exact hc.contMDiff.comp (contMDiff_subtype_val (U := ⊤))

/-- Non-vacuity witness on `U = ⊤`: the damped harmonic oscillator affine Lagrangian
$L = e^{2bt}(-y\,v_x + \frac{1}{2}(y^2 + \omega^2 x^2))$ (`(\ref{lho})`) is regular everywhere
with $\mu(t,x,y) = e^{2bt} \neq 0$. -/
def dampedOscillatorLagrangian (b omega : ℝ) : AffineLagrangian2D (⊤ : Opens SpaceTime2D) where
  mx u := -Real.exp (2 * b * u.1.1) * u.1.2.2
  my _ := 0
  H u := Real.exp (2 * b * u.1.1) * ((u.1.2.2 ^ 2 + omega ^ 2 * u.1.2.1 ^ 2) / 2)
  mx_smooth := by
    have hy : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u : (⊤ : Opens SpaceTime2D) ↦ u.1.2.2) :=
      (contDiff_snd.snd.contMDiff).comp (contMDiff_subtype_val (U := ⊤))
    exact (contMDiff_exp_two_mul b).neg.mul hy
  my_smooth := contMDiff_const
  H_smooth := by
    have hx : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u : (⊤ : Opens SpaceTime2D) ↦ u.1.2.1) :=
      (contDiff_snd.fst.contMDiff).comp (contMDiff_subtype_val (U := ⊤))
    have hy : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u : (⊤ : Opens SpaceTime2D) ↦ u.1.2.2) :=
      (contDiff_snd.snd.contMDiff).comp (contMDiff_subtype_val (U := ⊤))
    exact (contMDiff_exp_two_mul b).mul
      (((hy.pow 2).add (contMDiff_const.mul (hx.pow 2))).div_const 2)

@[simp] lemma dampedOscillatorLagrangian_mx (b omega : ℝ) (u : (⊤ : Opens SpaceTime2D)) :
    (dampedOscillatorLagrangian b omega).mx u = -Real.exp (2 * b * u.1.1) * u.1.2.2 := by
  rw [dampedOscillatorLagrangian]

@[simp] lemma dampedOscillatorLagrangian_my (b omega : ℝ) (u : (⊤ : Opens SpaceTime2D)) :
    (dampedOscillatorLagrangian b omega).my u = 0 := by
  rw [dampedOscillatorLagrangian]

@[simp] lemma dampedOscillatorLagrangian_H (b omega : ℝ) (u : (⊤ : Opens SpaceTime2D)) :
    (dampedOscillatorLagrangian b omega).H u =
      Real.exp (2 * b * u.1.1) * ((u.1.2.2 ^ 2 + omega ^ 2 * u.1.2.1 ^ 2) / 2) := by
  rw [dampedOscillatorLagrangian]

lemma dampedOscillatorLagrangian_isRegular (b omega : ℝ) :
    (dampedOscillatorLagrangian b omega).IsRegular := by
  intro u
  have h1 : dxPartOn (dampedOscillatorLagrangian b omega).my u = 0 := by
    rw [dxPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) (hasFDerivAt_const (0 : ℝ) u.1)]
    simp
  have h2 : dyPartOn (dampedOscillatorLagrangian b omega).mx u = -Real.exp (2 * b * u.1.1) := by
    have h_lin : HasFDerivAt (fun p : SpaceTime2D ↦ 2 * b * p.1)
        ((2 * b) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) u.1 := by
      simpa [smul_eq_mul, mul_assoc] using
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := u.1)).const_mul (2 * b)
    have h_y : HasFDerivAt (fun p : SpaceTime2D ↦ p.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) u.1 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    have hd := (h_lin.exp.neg).mul h_y
    rw [dyPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hd]
    simp [eY_eq, smul_eq_mul]
  simp only [AffineLagrangian2D.mu, h1, h2, sub_neg_eq_add, zero_add]
  exact Real.exp_ne_zero _

end Papers.arxiv_2211_14264
