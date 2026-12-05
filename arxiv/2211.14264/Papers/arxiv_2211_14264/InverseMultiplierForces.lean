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

public import Papers.arxiv_2211_14264.JacobiMultiplier
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Inverse Jacobi Multiplier Classification for Mechanical Systems

Formalization of the second half of Subsection 5.1 ("Mechanical systems", `main.tex:579–644`)
of Cariñena and Fernández-Núñez (`arXiv:2211.14264v1`), reversing the determining equation
`(\ref{muforce})` ($\Gamma(\log\mu) + \partial_v F = 0$) for the second-order differential
equation vector field $\Gamma = \partial_t + v\,\partial_x + F(t,x,v)\,\partial_v$
(`(\ref{mech})`, `sodeVectorField`) to classify the six families of forces $F(t,x,v)$ admitting a
prescribed form of Jacobi multiplier $\mu$ on an open subset
$U \subseteq \mathbb{R} \times \mathbb{R}^2$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_14264.IsVConvex`: vertical star-convexity in the velocity coordinate around a
  reference velocity $v_0$.
* `isJacobiMultiplier_sode_const_iff`, `force_of_const_multiplier`,
  `constMultiplier_of_vIndepForce`: Case 1 (`main.tex:581`), constant multiplier $\mu = c \neq 0$
  and velocity-independent forces $F = \varphi(t,x)$.
* `isJacobiMultiplier_sode_timeOnly_iff`, `force_of_timeOnly_multiplier`,
  `timeOnlyMultiplier_of_linearVelForce`: Case 2 (`main.tex:581–589`, `(\ref{fmu(t)})`),
  time-only multiplier $\mu(t) > 0$ and affine-in-velocity forces $F = k(t)v + \varphi(t,x)$.
* `isJacobiMultiplier_sode_posOnly_iff`, `force_of_posOnly_multiplier`,
  `posOnlyMultiplier_of_quadVelForce`: Case 3 (`main.tex:591–604`, `(\ref{fmu(x)})`,
  `(\ref{mu(x)})`), position-only multiplier $\mu(x) > 0$ and quadratic-in-velocity forces
  $F = k(x)v^2 + \varphi(t,x)$.
* `isJacobiMultiplier_sode_velOnly_iff`, `force_of_velOnly_multiplier`,
  `velOnlyMultiplier_of_sepForce`: Case 4 (`main.tex:607–620`), velocity-only multiplier
  $\mu(v) \neq 0$ and multiplicative forces $F = \varphi(t,x)\,\Phi(v)$ with $\Phi(v) = 1/\mu(v)$.
* `isJacobiMultiplier_sode_txOnly_iff`, `txMultiplier_integrability`,
  `force_of_txOnly_multiplier`, `exists_potential_of_txIntegrability`,
  `txOnlyMultiplier_of_integrableQuadVelForce`: Case 5 (`main.tex:622–632`, `(\ref{fmu(t,x)})`),
  velocity-independent multiplier $\mu(t,x) > 0$, closure condition
  $\partial_x B = 2\partial_t C$, potential construction $d\varphi = B\,dt + 2C\,dx$, and
  quadratic forces $F = A(t,x) + B(t,x)v + C(t,x)v^2$.
* `isJacobiMultiplier_sode_separable_iff`, `force_of_separable_multiplier`,
  `separableMultiplier_of_force`: Case 6 (`main.tex:634–644`, `(\ref{fa(t)b(v)})`), separable
  multiplier $\mu(t,v) = a(t)b(v)$ and integrated force family
  $F(t,x,v) = B(v)(\varphi(t,x) + A(t)\int_{v_0}^v dz/B(z))$.

## Source correspondence

* Subsection 5.1 (`main.tex:443–460` and `main.tex:579–644`), equations `(\ref{mech})`,
  `(\ref{muforce})`, `(\ref{fmu(t)})`, `(\ref{fmu(x)})`, `(\ref{mu(x)})`, `(\ref{fmu(t,x)})`,
  and `(\ref{fa(t)b(v)})`.
-/

public section

noncomputable section

open Set Filter TopologicalSpace MeasureTheory
open scoped Manifold Topology ContDiff Interval

namespace Papers.arxiv_2211_14264

/-- Vertical star-convexity in the velocity coordinate around `v₀ : ℝ`: for every
`(t, x, v) ∈ U`, the vertical segment joining `(t, x, v₀)` to `(t, x, v)` lies in `U`. -/
def IsVConvex (U : Opens SpaceTime2D) (v₀ : ℝ) : Prop :=
  ∀ p ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, (p.1, p.2.1, v₀ + τ * (p.2.2 - v₀)) ∈ U

/-! ### Private Calculus and Vertical Integration Helpers -/

private lemma isJacobiMultiplier_sodeVectorField_iff {U : Opens SpaceTime2D} (F : U → ℝ)
    (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F) (mu : U → ℝ)
    (hmu : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ mu) (hne : ∀ u : U, mu u ≠ 0) :
    IsJacobiMultiplier (sodeVectorField F hF) mu ↔
      ∀ u : U, dtPartOn mu u + u.1.2.2 * dxPartOn mu u +
        F u * dyPartOn mu u + mu u * dyPartOn F u = 0 := by
  have h15 := (isJacobiMultiplier_equivalences (sodeVectorField F hF) mu hmu hne).out 1 5
  rw [h15]
  simp only [VectorField3D.applyFn_apply, sodeVectorField_vt, sodeVectorField_vx,
    sodeVectorField_vy, sodeVectorField_div3D, one_mul]

private lemma isJacobiMultiplier_sodeVectorField_pos_iff {U : Opens SpaceTime2D} (F : U → ℝ)
    (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F) (mu : U → ℝ)
    (hmu : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ mu) (hpos : ∀ u : U, 0 < mu u) :
    IsJacobiMultiplier (sodeVectorField F hF) mu ↔
      ∀ u : U, dtPartOn (fun w ↦ Real.log (mu w)) u +
        u.1.2.2 * dxPartOn (fun w ↦ Real.log (mu w)) u +
        F u * dyPartOn (fun w ↦ Real.log (mu w)) u + dyPartOn F u = 0 := by
  rw [sode_isJacobiMultiplier_iff_log F hF mu hmu hpos]
  simp only [VectorField3D.applyFn_apply, sodeVectorField_vt, sodeVectorField_vx,
    sodeVectorField_vy, one_mul]

private lemma contDiff_log_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hpos : ∀ s, 0 < f s) :
    ContDiff ℝ ∞ (fun s ↦ Real.log (f s)) :=
  contDiff_iff_contDiffAt.mpr fun s ↦
    (Real.contDiffAt_log.mpr (hpos s).ne').comp s hf.contDiffAt

private lemma contDiff_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

private lemma integral_hasDerivAt_of_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (v₀ v : ℝ) :
    HasDerivAt (fun w ↦ ∫ z in v₀..w, g z) (g v) v :=
  intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable v₀ v)
    (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt

private lemma contDiff_primitive {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (v₀ : ℝ) :
    ContDiff ℝ ∞ (fun v ↦ ∫ z in v₀..v, g z) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun v ↦ (integral_hasDerivAt_of_contDiff hg v₀ v).differentiableAt, ?_⟩
  have hdeq : deriv (fun w ↦ ∫ z in v₀..w, g z) = g :=
    funext fun v ↦ (integral_hasDerivAt_of_contDiff hg v₀ v).deriv
  rwa [hdeq]

private lemma partials_of_tFn {U : Opens SpaceTime2D} (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (u : U) :
    dtPartOn (fun w : U ↦ f w.1.1) u = deriv f u.1.1 ∧
      dxPartOn (fun w : U ↦ f w.1.1) u = 0 ∧
      dyPartOn (fun w : U ↦ f w.1.1) u = 0 := by
  have hhd : HasFDerivAt (fun p : SpaceTime2D ↦ f p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv f u.1.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) u.1 :=
    ((hf.differentiable (by simp) u.1.1).hasDerivAt).hasFDerivAt.comp u.1
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  refine ⟨?_, ?_, ?_⟩
  · rw [dtPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hhd]; simp [eT_eq]
  · rw [dxPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hhd]; simp [eX_eq]
  · rw [dyPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hhd]; simp [eY_eq]

private lemma partials_of_xFn {U : Opens SpaceTime2D} (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (u : U) :
    dtPartOn (fun w : U ↦ f w.1.2.1) u = 0 ∧
      dxPartOn (fun w : U ↦ f w.1.2.1) u = deriv f u.1.2.1 ∧
      dyPartOn (fun w : U ↦ f w.1.2.1) u = 0 := by
  let xL : SpaceTime2D →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hhd : HasFDerivAt (fun p : SpaceTime2D ↦ f p.2.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv f u.1.2.1)).comp xL) u.1 :=
    ((hf.differentiable (by simp) u.1.2.1).hasDerivAt).hasFDerivAt.comp u.1 xL.hasFDerivAt
  refine ⟨?_, ?_, ?_⟩
  · rw [dtPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hhd]; simp [xL, eT_eq]
  · rw [dxPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hhd]; simp [xL, eX_eq]
  · rw [dyPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hhd]; simp [xL, eY_eq]

private lemma partials_of_vFn {U : Opens SpaceTime2D} (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (u : U) :
    dtPartOn (fun w : U ↦ f w.1.2.2) u = 0 ∧
      dxPartOn (fun w : U ↦ f w.1.2.2) u = 0 ∧
      dyPartOn (fun w : U ↦ f w.1.2.2) u = deriv f u.1.2.2 := by
  let vL : SpaceTime2D →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hhd : HasFDerivAt (fun p : SpaceTime2D ↦ f p.2.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv f u.1.2.2)).comp vL) u.1 :=
    ((hf.differentiable (by simp) u.1.2.2).hasDerivAt).hasFDerivAt.comp u.1 vL.hasFDerivAt
  refine ⟨?_, ?_, ?_⟩
  · rw [dtPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hhd]; simp [vL, eT_eq]
  · rw [dxPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hhd]; simp [vL, eX_eq]
  · rw [dyPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hhd]; simp [vL, eY_eq]

private lemma partials_of_txFn {U : Opens SpaceTime2D} (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (u : U) :
    dtPartOn (fun w : U ↦ f (w.1.1, w.1.2.1)) u = fderiv ℝ f (u.1.1, u.1.2.1) (1, 0) ∧
      dxPartOn (fun w : U ↦ f (w.1.1, w.1.2.1)) u = fderiv ℝ f (u.1.1, u.1.2.1) (0, 1) ∧
      dyPartOn (fun w : U ↦ f (w.1.1, w.1.2.1)) u = 0 := by
  let txL : SpaceTime2D →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hhd : HasFDerivAt (fun p : SpaceTime2D ↦ f (p.1, p.2.1))
      ((fderiv ℝ f (u.1.1, u.1.2.1)).comp txL) u.1 :=
    ((hf.differentiable (by simp) (u.1.1, u.1.2.1)).hasFDerivAt).comp u.1 txL.hasFDerivAt
  refine ⟨?_, ?_, ?_⟩
  · rw [dtPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hhd]; simp [txL, eT_eq]
  · rw [dxPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hhd]; simp [txL, eX_eq]
  · rw [dyPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hhd]
    have h0 : txL eY = 0 := by simp [txL, eY_eq]
    simp [h0]

private lemma dyPartOn_add {U : Opens SpaceTime2D} {f g : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ g) (u : U) :
    dyPartOn (fun w ↦ f w + g w) u = dyPartOn f u + dyPartOn g u := by
  have heq : extendByZeroFn (fun w ↦ f w + g w) =ᶠ[𝓝 u.1]
      fun y ↦ extendByZeroFn f y + extendByZeroFn g y := by
    filter_upwards [U.isOpen.mem_nhds u.2] with p hp
    have hp' : p ∈ U := hp
    simp [extendByZeroFn_of_mem, hp']
  simp only [dyPartOn_apply, heq.fderiv_eq]
  rw [fderiv_fun_add ((contDiffAt_extendByZeroFn hf u).differentiableAt (by simp))
    ((contDiffAt_extendByZeroFn hg u).differentiableAt (by simp))]
  rfl

private lemma dirPartOn_mul_local {U : Opens SpaceTime2D} {f g : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ g) (v : SpaceTime2D) (u : U) :
    fderiv ℝ (extendByZeroFn (fun w ↦ f w * g w)) u.1 v =
      f u * fderiv ℝ (extendByZeroFn g) u.1 v + fderiv ℝ (extendByZeroFn f) u.1 v * g u := by
  have heq : extendByZeroFn (fun w ↦ f w * g w) =ᶠ[𝓝 u.1]
      extendByZeroFn f * extendByZeroFn g := by
    filter_upwards [U.isOpen.mem_nhds u.2] with p hp
    have hp' : p ∈ U := hp
    simp [Pi.mul_apply, extendByZeroFn_of_mem, hp']
  have hdf := ((contDiffAt_extendByZeroFn hf u).differentiableAt (by simp)).hasFDerivAt
  have hdg := ((contDiffAt_extendByZeroFn hg u).differentiableAt (by simp)).hasFDerivAt
  have hmul := congrFun (congrArg DFunLike.coe (hdf.mul hdg).fderiv) v
  simp only [heq.fderiv_eq, hmul, add_apply, smul_apply, smul_eq_mul, extendByZeroFn_of_mem, u.2]
  ring

private lemma dyPartOn_mul {U : Opens SpaceTime2D} {f g : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ g) (u : U) :
    dyPartOn (fun w ↦ f w * g w) u = f u * dyPartOn g u + dyPartOn f u * g u := by
  simp only [dyPartOn_apply]
  exact dirPartOn_mul_local hf hg eY u

private lemma isVConvex_mem_v0 {U : Opens SpaceTime2D} {v₀ : ℝ} (hv : IsVConvex U v₀) (u : U) :
    (u.1.1, u.1.2.1, v₀) ∈ U := by
  simpa using hv u.1 u.2 0 ⟨le_rfl, zero_le_one⟩

private lemma isVConvex_mem_uIcc {U : Opens SpaceTime2D} {v₀ : ℝ} (hv : IsVConvex U v₀) (u : U)
    {s : ℝ} (hs : s ∈ uIcc v₀ u.1.2.2) :
    (u.1.1, u.1.2.1, s) ∈ U := by
  by_cases hy : u.1.2.2 = v₀
  · rw [hy, uIcc_self, mem_singleton_iff] at hs
    rw [hs]; exact isVConvex_mem_v0 hv u
  · have hτ : (s - v₀) / (u.1.2.2 - v₀) ∈ Icc (0 : ℝ) 1 := by
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · rw [uIcc_of_ge hlt.le] at hs
        have hneg : u.1.2.2 - v₀ < 0 := sub_neg.mpr hlt
        exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hs.2) hneg.le,
          (div_le_one_of_neg hneg).mpr (by linarith [hs.1])⟩
      · rw [uIcc_of_le hgt.le] at hs
        have hpos : 0 < u.1.2.2 - v₀ := sub_pos.mpr hgt
        exact ⟨div_nonneg (sub_nonneg.mpr hs.1) hpos.le,
          (div_le_one hpos).mpr (by linarith [hs.2])⟩
    have hpt := hv u.1 u.2 ((s - v₀) / (u.1.2.2 - v₀)) hτ
    have hcalc : v₀ + (s - v₀) / (u.1.2.2 - v₀) * (u.1.2.2 - v₀) = s := by
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]; ring
    rwa [hcalc] at hpt

private lemma vertical_line_hasDerivAt {U : Opens SpaceTime2D} {g : U → ℝ}
    (hg : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ g) (t x s : ℝ) (hs : (t, x, s) ∈ U) :
    HasDerivAt (fun r : ℝ ↦ extendByZeroFn g (t, x, r))
      (dyPartOn g ⟨(t, x, s), hs⟩) s := by
  have hline : HasDerivAt (fun r : ℝ ↦ ((t, x, r) : SpaceTime2D)) eY s := by
    rw [eY_eq]
    exact (hasDerivAt_const s t).prodMk ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))
  have hgd := ((contDiffAt_extendByZeroFn hg ⟨(t, x, s), hs⟩).differentiableAt
    (by simp)).hasFDerivAt
  simpa only [Function.comp_def, dyPartOn_apply] using hgd.comp_hasDerivAt s hline

private lemma integral_dyPartOn_congr {U : Opens SpaceTime2D} {v₀ : ℝ} (hv : IsVConvex U v₀)
    {g : U → ℝ} (hg : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ g) {h : SpaceTime2D → ℝ}
    (hh : ∀ w : U, dyPartOn g w = h w.1) (u : U) :
    g u - extendByZeroFn g (u.1.1, u.1.2.1, v₀) =
      ∫ s in v₀..u.1.2.2, h (u.1.1, u.1.2.1, s) := by
  have hderiv : ∀ s ∈ uIcc v₀ u.1.2.2,
      HasDerivAt (fun r : ℝ ↦ extendByZeroFn g (u.1.1, u.1.2.1, r))
        (extendByZeroFn (dyPartOn g) (u.1.1, u.1.2.1, s)) s := by
    intro s hs
    have hmem := isVConvex_mem_uIcc hv u hs
    rw [extendByZeroFn_of_mem _ hmem]
    exact vertical_line_hasDerivAt hg u.1.1 u.1.2.1 s hmem
  have hint : IntervalIntegrable (fun s ↦ extendByZeroFn (dyPartOn g) (u.1.1, u.1.2.1, s))
      MeasureTheory.volume v₀ u.1.2.2 :=
    ContinuousOn.intervalIntegrable fun s hs ↦
      (vertical_line_hasDerivAt (contMDiff_dyPartOn hg) u.1.1 u.1.2.1 s
        (isVConvex_mem_uIcc hv u hs)).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [extendByZeroFn_of_mem _ u.2] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hmem := isVConvex_mem_uIcc hv u hs
  rw [extendByZeroFn_of_mem _ hmem, hh ⟨(u.1.1, u.1.2.1, s), hmem⟩]

/-! ### Case 1: Constant Multiplier $\mu = c \neq 0$ (`main.tex:581`) -/

/-- Case 1 PDE characterization (`main.tex:581`): a nonzero constant `c` is a Jacobi multiplier
for $\Gamma = \partial_t + v\,\partial_x + F(t,x,v)\,\partial_v$ iff $\partial_v F = 0$. -/
theorem isJacobiMultiplier_sode_const_iff {U : Opens SpaceTime2D} (F : U → ℝ)
    (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F) (c : ℝ) (hc : c ≠ 0) :
    IsJacobiMultiplier (sodeVectorField F hF) (fun _ ↦ c) ↔ ∀ u : U, dyPartOn F u = 0 := by
  rw [isJacobiMultiplier_sodeVectorField_iff F hF (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)]
  refine forall_congr' fun u ↦ ?_
  have hdt : dtPartOn (fun _ : U ↦ c) u = 0 := by
    rw [dtPartOn_eq_of_hasFDerivAt (G := fun _ ↦ c) (fun _ _ ↦ rfl) (hasFDerivAt_const c u.1)]
    simp
  have hdx : dxPartOn (fun _ : U ↦ c) u = 0 := by
    rw [dxPartOn_eq_of_hasFDerivAt (G := fun _ ↦ c) (fun _ _ ↦ rfl) (hasFDerivAt_const c u.1)]
    simp
  have hdy : dyPartOn (fun _ : U ↦ c) u = 0 := by
    rw [dyPartOn_eq_of_hasFDerivAt (G := fun _ ↦ c) (fun _ _ ↦ rfl) (hasFDerivAt_const c u.1)]
    simp
  simp only [hdt, hdx, hdy, mul_zero, add_zero, zero_add]
  exact mul_eq_zero_iff_left hc

/-- Case 1 integrated representation (`main.tex:581`): on a `v₀`-vertically convex open set `U`,
if a nonzero constant `c` is a Jacobi multiplier for `sodeVectorField F hF`, then `F` is
independent of velocity: $F(t,x,v) = F(t,x,v_0)$. -/
theorem force_of_const_multiplier {U : Opens SpaceTime2D} {v₀ : ℝ} (hv : IsVConvex U v₀)
    (F : U → ℝ) (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F) (c : ℝ) (hc : c ≠ 0)
    (hmu : IsJacobiMultiplier (sodeVectorField F hF) (fun _ ↦ c)) (u : U) :
    F u = extendByZeroFn F (u.1.1, u.1.2.1, v₀) := by
  have hdy := (isJacobiMultiplier_sode_const_iff F hF c hc).mp hmu
  have hint := integral_dyPartOn_congr hv hF (h := fun _ ↦ 0) hdy u
  simp only [intervalIntegral.integral_zero, sub_eq_zero] at hint
  exact hint

/-- Case 1 sufficiency (`main.tex:581`): any smooth velocity-independent force
$F(t,x,v) = \varphi(t,x)$ admits every nonzero constant `c` as a Jacobi multiplier. -/
theorem constMultiplier_of_vIndepForce {U : Opens SpaceTime2D} (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (hc : c ≠ 0) :
    let F : U → ℝ := fun u ↦ φ (u.1.1, u.1.2.1)
    have hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F :=
      (hφ.comp (contDiff_fst.prodMk contDiff_snd.fst)).contMDiff.comp
        (contMDiff_subtype_val (U := U))
    IsJacobiMultiplier (sodeVectorField F hF) (fun _ ↦ c) := by
  intro F hF
  exact (isJacobiMultiplier_sode_const_iff F hF c hc).mpr fun u ↦ (partials_of_txFn φ hφ u).2.2

/-! ### Case 2: Time-Only Multiplier $\mu = \mu_0(t) > 0$ (`main.tex:581–589`) -/

/-- Case 2 PDE characterization (`main.tex:583`): a positive time-dependent function
$\mu_0(t) > 0$ is a Jacobi multiplier for $\Gamma$ iff $\partial_v F = -d(\log\mu_0)/dt$. -/
theorem isJacobiMultiplier_sode_timeOnly_iff {U : Opens SpaceTime2D} (F : U → ℝ)
    (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F) (μ₀ : ℝ → ℝ) (hμ₀ : ContDiff ℝ ∞ μ₀)
    (hpos : ∀ t : ℝ, 0 < μ₀ t) :
    IsJacobiMultiplier (sodeVectorField F hF) (fun u ↦ μ₀ u.1.1) ↔
      ∀ u : U, dyPartOn F u = -deriv (fun t ↦ Real.log (μ₀ t)) u.1.1 := by
  have hmu_smooth : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u : U ↦ μ₀ u.1.1) :=
    (hμ₀.comp contDiff_fst).contMDiff.comp (contMDiff_subtype_val (U := U))
  rw [isJacobiMultiplier_sodeVectorField_pos_iff F hF _ hmu_smooth (fun u ↦ hpos u.1.1)]
  refine forall_congr' fun u ↦ ?_
  have hp := partials_of_tFn (fun t ↦ Real.log (μ₀ t)) (contDiff_log_of_pos hμ₀ hpos) u
  simp only [hp.1, hp.2.1, hp.2.2, mul_zero, add_zero]
  constructor <;> intro h <;> linarith

/-- Case 2 integrated representation (`(\ref{fmu(t)})`, `main.tex:587`): on a `v₀`-vertically
convex open set `U`, a positive time-only Jacobi multiplier $\mu_0(t)$ forces
$F(t,x,v) = k(t)(v - v_0) + F(t,x,v_0)$ with $k(t) = -d(\log\mu_0)/dt$. -/
theorem force_of_timeOnly_multiplier {U : Opens SpaceTime2D} {v₀ : ℝ} (hv : IsVConvex U v₀)
    (F : U → ℝ) (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F) (μ₀ : ℝ → ℝ)
    (hμ₀ : ContDiff ℝ ∞ μ₀) (hpos : ∀ t : ℝ, 0 < μ₀ t)
    (hmu : IsJacobiMultiplier (sodeVectorField F hF) (fun u ↦ μ₀ u.1.1)) (u : U) :
    let k : ℝ → ℝ := fun t ↦ -deriv (fun s ↦ Real.log (μ₀ s)) t
    F u = k u.1.1 * (u.1.2.2 - v₀) + extendByZeroFn F (u.1.1, u.1.2.1, v₀) := by
  intro k
  have hdy := (isJacobiMultiplier_sode_timeOnly_iff F hF μ₀ hμ₀ hpos).mp hmu
  have hint := integral_dyPartOn_congr hv hF (h := fun p : SpaceTime2D ↦ k p.1) hdy u
  dsimp only at hint
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  linarith

/-- Case 2 sufficiency (`main.tex:589`): for any smooth affine-in-velocity force
$F(t,x,v) = k(t)v + \varphi(t,x)$, $\mu(t) = \exp(-\int_{t_0}^t k(s)\,ds)$ is a Jacobi
multiplier. -/
theorem timeOnlyMultiplier_of_linearVelForce {U : Opens SpaceTime2D} (k : ℝ → ℝ)
    (hk : ContDiff ℝ ∞ k) (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (t₀ : ℝ) :
    let F : U → ℝ := fun u ↦ k u.1.1 * u.1.2.2 + φ (u.1.1, u.1.2.1)
    have hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F :=
      ((hk.comp contDiff_fst).mul contDiff_snd.snd).add
        (hφ.comp (contDiff_fst.prodMk contDiff_snd.fst)) |>.contMDiff.comp
        (contMDiff_subtype_val (U := U))
    IsJacobiMultiplier (sodeVectorField F hF) (fun u ↦ Real.exp (-∫ s in t₀..u.1.1, k s)) := by
  intro F hF
  refine isJacobiMultiplier_exp_neg_integral (sodeVectorField F hF)
    (fun u ↦ sodeVectorField_vt F hF u) k hk (fun u ↦ ?_) t₀
  have hk_s : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun w : U ↦ k w.1.1) :=
    (hk.comp contDiff_fst).contMDiff.comp (contMDiff_subtype_val (U := U))
  have hv_s : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun w : U ↦ w.1.2.2) :=
    contDiff_snd.snd.contMDiff.comp (contMDiff_subtype_val (U := U))
  have hφ_s : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun w : U ↦ φ (w.1.1, w.1.2.1)) :=
    (hφ.comp (contDiff_fst.prodMk contDiff_snd.fst)).contMDiff.comp
      (contMDiff_subtype_val (U := U))
  have hv1 : dyPartOn (fun w : U ↦ w.1.2.2) u = 1 := by
    simpa using (partials_of_vFn id contDiff_id u).2.2
  rw [sodeVectorField_div3D, dyPartOn_add (f := fun w : U ↦ k w.1.1 * w.1.2.2)
    (g := fun w : U ↦ φ (w.1.1, w.1.2.1)) (hk_s.mul hv_s) hφ_s u,
    dyPartOn_mul hk_s hv_s u, (partials_of_tFn k hk u).2.2,
    hv1, (partials_of_txFn φ hφ u).2.2]
  ring

/-! ### Case 3: Position-Only Multiplier $\mu = \mu_0(x) > 0$ (`main.tex:591–604`) -/

/-- Case 3 PDE characterization (`main.tex:592`): a positive position-dependent function
$\mu_0(x) > 0$ is a Jacobi multiplier for $\Gamma$ iff $\partial_v F = 2 k(x) v$ where
$2 k(x) = -d(\log\mu_0)/dx$. -/
theorem isJacobiMultiplier_sode_posOnly_iff {U : Opens SpaceTime2D} (F : U → ℝ)
    (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F) (μ₀ : ℝ → ℝ) (hμ₀ : ContDiff ℝ ∞ μ₀)
    (hpos : ∀ x : ℝ, 0 < μ₀ x) :
    let k : ℝ → ℝ := fun x ↦ -(1 / 2) * deriv (fun s ↦ Real.log (μ₀ s)) x
    IsJacobiMultiplier (sodeVectorField F hF) (fun u ↦ μ₀ u.1.2.1) ↔
      ∀ u : U, dyPartOn F u = 2 * k u.1.2.1 * u.1.2.2 := by
  intro k
  have hmu_smooth : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u : U ↦ μ₀ u.1.2.1) :=
    (hμ₀.comp contDiff_snd.fst).contMDiff.comp (contMDiff_subtype_val (U := U))
  rw [isJacobiMultiplier_sodeVectorField_pos_iff F hF _ hmu_smooth (fun u ↦ hpos u.1.2.1)]
  refine forall_congr' fun u ↦ ?_
  have hp := partials_of_xFn (fun x ↦ Real.log (μ₀ x)) (contDiff_log_of_pos hμ₀ hpos) u
  simp only [k, hp.1, hp.2.1, hp.2.2, zero_add, mul_zero, add_zero]
  constructor <;> intro h <;> linarith

/-- Case 3 integrated representation (`(\ref{fmu(x)})`, `main.tex:597`): on a `v₀`-vertically
convex open set `U`, a positive position-only Jacobi multiplier $\mu_0(x)$ forces
$F(t,x,v) = k(x)(v^2 - v_0^2) + F(t,x,v_0)$ with $2k(x) = -d(\log\mu_0)/dx$. -/
theorem force_of_posOnly_multiplier {U : Opens SpaceTime2D} {v₀ : ℝ} (hv : IsVConvex U v₀)
    (F : U → ℝ) (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F) (μ₀ : ℝ → ℝ)
    (hμ₀ : ContDiff ℝ ∞ μ₀) (hpos : ∀ x : ℝ, 0 < μ₀ x)
    (hmu : IsJacobiMultiplier (sodeVectorField F hF) (fun u ↦ μ₀ u.1.2.1)) (u : U) :
    let k : ℝ → ℝ := fun x ↦ -(1 / 2) * deriv (fun s ↦ Real.log (μ₀ s)) x
    F u = k u.1.2.1 * (u.1.2.2 ^ 2 - v₀ ^ 2) + extendByZeroFn F (u.1.1, u.1.2.1, v₀) := by
  intro k
  have hdy := (isJacobiMultiplier_sode_posOnly_iff F hF μ₀ hμ₀ hpos).mp hmu
  have hint := integral_dyPartOn_congr hv hF
    (h := fun p : SpaceTime2D ↦ 2 * k p.2.1 * p.2.2) hdy u
  have hprim : ∀ s ∈ uIcc v₀ u.1.2.2,
      HasDerivAt (fun r : ℝ ↦ k u.1.2.1 * r ^ 2) (2 * k u.1.2.1 * s) s := by
    intro s _
    simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_pow 2 s).const_mul (k u.1.2.1))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    ((continuous_const.mul continuous_id).intervalIntegrable v₀ u.1.2.2)
  rw [hftc] at hint
  linarith

/-- Case 3 sufficiency (`(\ref{mu(x)})`, `main.tex:601`): for any smooth quadratic-in-velocity
force $F(t,x,v) = k(x)v^2 + \varphi(t,x)$, $\mu(x) = \exp(-2\int_{x_0}^x k(s)\,ds)$ is a Jacobi
multiplier. -/
theorem posOnlyMultiplier_of_quadVelForce {U : Opens SpaceTime2D} (k : ℝ → ℝ)
    (hk : ContDiff ℝ ∞ k) (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (x₀ : ℝ) :
    let F : U → ℝ := fun u ↦ k u.1.2.1 * u.1.2.2 ^ 2 + φ (u.1.1, u.1.2.1)
    have hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F :=
      ((hk.comp contDiff_snd.fst).mul (contDiff_snd.snd.pow 2)).add
        (hφ.comp (contDiff_fst.prodMk contDiff_snd.fst)) |>.contMDiff.comp
        (contMDiff_subtype_val (U := U))
    IsJacobiMultiplier (sodeVectorField F hF)
      (fun u ↦ Real.exp (-2 * ∫ s in x₀..u.1.2.1, k s)) := by
  intro F hF
  let μ₀ : ℝ → ℝ := fun x ↦ Real.exp (-2 * ∫ s in x₀..x, k s)
  have hμ₀ : ContDiff ℝ ∞ μ₀ :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_primitive hk x₀))
  refine (isJacobiMultiplier_sode_posOnly_iff F hF μ₀ hμ₀ (fun x ↦ Real.exp_pos _)).mpr fun u ↦ ?_
  have hlog : (fun s ↦ Real.log (μ₀ s)) = fun s ↦ -2 * ∫ z in x₀..s, k z :=
    funext fun s ↦ Real.log_exp _
  have hd : deriv (fun s ↦ Real.log (μ₀ s)) u.1.2.1 = -2 * k u.1.2.1 := by
    rw [hlog]
    exact ((integral_hasDerivAt_of_contDiff hk x₀ u.1.2.1).const_mul (-2)).deriv
  have hk_s : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun w : U ↦ k w.1.2.1) :=
    (hk.comp contDiff_snd.fst).contMDiff.comp (contMDiff_subtype_val (U := U))
  have hv_s : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun w : U ↦ w.1.2.2) :=
    contDiff_snd.snd.contMDiff.comp (contMDiff_subtype_val (U := U))
  have hφ_s : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun w : U ↦ φ (w.1.1, w.1.2.1)) :=
    (hφ.comp (contDiff_fst.prodMk contDiff_snd.fst)).contMDiff.comp
      (contMDiff_subtype_val (U := U))
  have hv1 : dyPartOn (fun w : U ↦ w.1.2.2) u = 1 := by
    simpa using (partials_of_vFn id contDiff_id u).2.2
  have hF_eq : F = fun w : U ↦ k w.1.2.1 * (w.1.2.2 * w.1.2.2) + φ (w.1.1, w.1.2.1) := by
    funext w; simp [F, sq]
  rw [hF_eq, dyPartOn_add (f := fun w : U ↦ k w.1.2.1 * (w.1.2.2 * w.1.2.2))
    (g := fun w : U ↦ φ (w.1.1, w.1.2.1)) (hk_s.mul (hv_s.mul hv_s)) hφ_s u,
    dyPartOn_mul (f := fun w : U ↦ k w.1.2.1) (g := fun w : U ↦ w.1.2.2 * w.1.2.2)
      hk_s (hv_s.mul hv_s) u,
    dyPartOn_mul hv_s hv_s u, (partials_of_xFn k hk u).2.2,
    hv1, (partials_of_txFn φ hφ u).2.2]
  dsimp only
  rw [hd]
  ring

/-! ### Case 4: Velocity-Only Multiplier $\mu = \mu_0(v) \neq 0$ (`main.tex:607–620`) -/

/-- Case 4 PDE characterization (`main.tex:610–614`): a nonvanishing velocity-dependent function
$\mu_0(v) \neq 0$ is a Jacobi multiplier for $\Gamma$ iff $\partial_v(\mu_0(v)\,F(t,x,v)) = 0$. -/
theorem isJacobiMultiplier_sode_velOnly_iff {U : Opens SpaceTime2D} (F : U → ℝ)
    (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F) (μ₀ : ℝ → ℝ) (hμ₀ : ContDiff ℝ ∞ μ₀)
    (hne : ∀ v : ℝ, μ₀ v ≠ 0) :
    IsJacobiMultiplier (sodeVectorField F hF) (fun u ↦ μ₀ u.1.2.2) ↔
      ∀ u : U, dyPartOn (fun w ↦ μ₀ w.1.2.2 * F w) u = 0 := by
  have hmu_smooth : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u : U ↦ μ₀ u.1.2.2) :=
    (hμ₀.comp contDiff_snd.snd).contMDiff.comp (contMDiff_subtype_val (U := U))
  rw [isJacobiMultiplier_sodeVectorField_iff F hF _ hmu_smooth (fun u ↦ hne u.1.2.2)]
  refine forall_congr' fun u ↦ ?_
  have hp := partials_of_vFn μ₀ hμ₀ u
  rw [dyPartOn_mul hmu_smooth hF u]
  simp only [hp.1, hp.2.1, hp.2.2, zero_add, mul_zero]
  constructor <;> intro h <;> linarith

/-- Case 4 integrated representation (`main.tex:618–620`): on a `v₀`-vertically convex open set
`U`, a nonvanishing velocity-only Jacobi multiplier $\mu_0(v)$ forces
$F(t,x,v) = (\mu_0(v_0)F(t,x,v_0)) \cdot (1/\mu_0(v))$. -/
theorem force_of_velOnly_multiplier {U : Opens SpaceTime2D} {v₀ : ℝ} (hv : IsVConvex U v₀)
    (F : U → ℝ) (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F) (μ₀ : ℝ → ℝ)
    (hμ₀ : ContDiff ℝ ∞ μ₀) (hne : ∀ v : ℝ, μ₀ v ≠ 0)
    (hmu : IsJacobiMultiplier (sodeVectorField F hF) (fun u ↦ μ₀ u.1.2.2)) (u : U) :
    F u = (μ₀ v₀ * extendByZeroFn F (u.1.1, u.1.2.1, v₀)) * (1 / μ₀ u.1.2.2) := by
  have hmu_smooth : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun w : U ↦ μ₀ w.1.2.2) :=
    (hμ₀.comp contDiff_snd.snd).contMDiff.comp (contMDiff_subtype_val (U := U))
  have hdy := (isJacobiMultiplier_sode_velOnly_iff F hF μ₀ hμ₀ hne).mp hmu
  have hint := integral_dyPartOn_congr hv (hmu_smooth.mul hF) (h := fun _ ↦ 0) hdy u
  simp only [Pi.mul_apply, intervalIntegral.integral_zero, sub_eq_zero,
    extendByZeroFn_of_mem _ (isVConvex_mem_v0 hv u)] at hint ⊢
  rw [← hint]
  field_simp [hne u.1.2.2]

/-- Case 4 sufficiency (`main.tex:618`): any smooth separable force
$F(t,x,v) = \varphi(t,x)\,(1/\mu_0(v))$ admits $\mu_0(v)$ as a Jacobi multiplier. -/
theorem velOnlyMultiplier_of_sepForce {U : Opens SpaceTime2D} (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (μ₀ : ℝ → ℝ) (hμ₀ : ContDiff ℝ ∞ μ₀) (hne : ∀ v : ℝ, μ₀ v ≠ 0) :
    let F : U → ℝ := fun u ↦ φ (u.1.1, u.1.2.1) * (1 / μ₀ u.1.2.2)
    have hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F :=
      ((hφ.comp (contDiff_fst.prodMk contDiff_snd.fst)).mul
        (contDiff_const.div (hμ₀.comp contDiff_snd.snd) fun p ↦ hne p.2.2)).contMDiff.comp
        (contMDiff_subtype_val (U := U))
    IsJacobiMultiplier (sodeVectorField F hF) (fun u ↦ μ₀ u.1.2.2) := by
  intro F hF
  refine (isJacobiMultiplier_sode_velOnly_iff F hF μ₀ hμ₀ hne).mpr fun u ↦ ?_
  have heq : (fun w : U ↦ μ₀ w.1.2.2 * F w) = fun w : U ↦ φ (w.1.1, w.1.2.1) := by
    funext w; dsimp only [F]; field_simp [hne w.1.2.2]
  rw [heq]
  exact (partials_of_txFn φ hφ u).2.2

/-! ### Case 5: Velocity-Independent Multiplier $\mu = \mu_0(t,x) > 0$ (`main.tex:622–632`) -/

/-- Case 5 PDE characterization (`main.tex:624–632`): a positive velocity-independent function
$\mu_0(t,x) > 0$ is a Jacobi multiplier for $\Gamma$ iff $\partial_v F = B(t,x) + 2C(t,x)v$ where
$B = -\partial_t\log\mu_0$ and $C = -\frac{1}{2}\partial_x\log\mu_0$. -/
theorem isJacobiMultiplier_sode_txOnly_iff {U : Opens SpaceTime2D} (F : U → ℝ)
    (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F) (μ₀ : ℝ × ℝ → ℝ)
    (hμ₀ : ContDiff ℝ ∞ μ₀) (hpos : ∀ p : ℝ × ℝ, 0 < μ₀ p) :
    let B : ℝ × ℝ → ℝ := fun p ↦ -fderiv ℝ (fun q ↦ Real.log (μ₀ q)) p (1, 0)
    let C : ℝ × ℝ → ℝ := fun p ↦ -(1 / 2) * fderiv ℝ (fun q ↦ Real.log (μ₀ q)) p (0, 1)
    IsJacobiMultiplier (sodeVectorField F hF) (fun u ↦ μ₀ (u.1.1, u.1.2.1)) ↔
      ∀ u : U, dyPartOn F u = B (u.1.1, u.1.2.1) + 2 * C (u.1.1, u.1.2.1) * u.1.2.2 := by
  intro B C
  have hmu_smooth : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u : U ↦ μ₀ (u.1.1, u.1.2.1)) :=
    (hμ₀.comp (contDiff_fst.prodMk contDiff_snd.fst)).contMDiff.comp
      (contMDiff_subtype_val (U := U))
  rw [isJacobiMultiplier_sodeVectorField_pos_iff F hF _ hmu_smooth (fun u ↦ hpos (u.1.1, u.1.2.1))]
  refine forall_congr' fun u ↦ ?_
  have hp := partials_of_txFn (fun q ↦ Real.log (μ₀ q)) (contDiff_log_of_pos hμ₀ hpos) u
  simp only [B, C, hp.1, hp.2.1, hp.2.2, mul_zero, add_zero]
  constructor <;> intro h <;> linarith

/-- Case 5 closure / integrability condition (`main.tex:632`): for
$B = -\partial_t\log\mu_0$ and $C = -\frac{1}{2}\partial_x\log\mu_0$, equality of mixed partials
implies $\partial_x B = 2\,\partial_t C$ (closedness of $B\,dt + 2C\,dx$). -/
theorem txMultiplier_integrability (μ₀ : ℝ × ℝ → ℝ) (hμ₀ : ContDiff ℝ ∞ μ₀)
    (hpos : ∀ p : ℝ × ℝ, 0 < μ₀ p) (p : ℝ × ℝ) :
    let B : ℝ × ℝ → ℝ := fun q ↦ -fderiv ℝ (fun r ↦ Real.log (μ₀ r)) q (1, 0)
    let C : ℝ × ℝ → ℝ := fun q ↦ -(1 / 2) * fderiv ℝ (fun r ↦ Real.log (μ₀ r)) q (0, 1)
    fderiv ℝ B p (0, 1) = 2 * fderiv ℝ C p (1, 0) := by
  intro B C
  let g : ℝ × ℝ → ℝ := fun r ↦ Real.log (μ₀ r)
  have hg : ContDiff ℝ ∞ g := contDiff_log_of_pos hμ₀ hpos
  have hd : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (hg.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hB : fderiv ℝ B p (0, 1) = -fderiv ℝ (fderiv ℝ g) p (0, 1) (1, 0) := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp p hd.hasFDerivAt).neg
    exact congrFun (congrArg DFunLike.coe h1.fderiv) (0, 1)
  have hC : fderiv ℝ C p (1, 0) = -(1 / 2) * fderiv ℝ (fderiv ℝ g) p (1, 0) (0, 1) := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp
      p hd.hasFDerivAt).const_mul (-(1 / 2))
    exact congrFun (congrArg DFunLike.coe h1.fderiv) (1, 0)
  rw [hB, hC, hg.contDiffAt.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)]
  ring

/-- Case 5 integrated quadratic force representation (`(\ref{fmu(t,x)})`, `main.tex:629`): on a
`v₀`-vertically convex open set `U`, a positive velocity-independent Jacobi multiplier
$\mu_0(t,x)$ forces $F(t,x,v) = A(t,x) + B(t,x)v + C(t,x)v^2$. -/
theorem force_of_txOnly_multiplier {U : Opens SpaceTime2D} {v₀ : ℝ} (hv : IsVConvex U v₀)
    (F : U → ℝ) (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F) (μ₀ : ℝ × ℝ → ℝ)
    (hμ₀ : ContDiff ℝ ∞ μ₀) (hpos : ∀ p : ℝ × ℝ, 0 < μ₀ p)
    (hmu : IsJacobiMultiplier (sodeVectorField F hF) (fun u ↦ μ₀ (u.1.1, u.1.2.1))) (u : U) :
    let B : ℝ × ℝ → ℝ := fun p ↦ -fderiv ℝ (fun q ↦ Real.log (μ₀ q)) p (1, 0)
    let C : ℝ × ℝ → ℝ := fun p ↦ -(1 / 2) * fderiv ℝ (fun q ↦ Real.log (μ₀ q)) p (0, 1)
    let A : ℝ × ℝ → ℝ := fun p ↦ extendByZeroFn F (p.1, p.2, v₀) - B p * v₀ - C p * v₀ ^ 2
    F u = A (u.1.1, u.1.2.1) + B (u.1.1, u.1.2.1) * u.1.2.2 +
      C (u.1.1, u.1.2.1) * u.1.2.2 ^ 2 := by
  intro B C A
  have hdy := (isJacobiMultiplier_sode_txOnly_iff F hF μ₀ hμ₀ hpos).mp hmu
  have hint := integral_dyPartOn_congr hv hF
    (h := fun p : SpaceTime2D ↦ B (p.1, p.2.1) + 2 * C (p.1, p.2.1) * p.2.2) hdy u
  have hprim : ∀ s ∈ uIcc v₀ u.1.2.2,
      HasDerivAt (fun r : ℝ ↦ B (u.1.1, u.1.2.1) * r + C (u.1.1, u.1.2.1) * r ^ 2)
        (B (u.1.1, u.1.2.1) + 2 * C (u.1.1, u.1.2.1) * s) s := by
    intro s _
    have hd1 : HasDerivAt (fun r : ℝ ↦ B (u.1.1, u.1.2.1) * r) (B (u.1.1, u.1.2.1)) s := by
      simpa using (hasDerivAt_id s).const_mul (B (u.1.1, u.1.2.1))
    have hd2 : HasDerivAt (fun r : ℝ ↦ C (u.1.1, u.1.2.1) * r ^ 2)
        (2 * C (u.1.1, u.1.2.1) * s) s := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((hasDerivAt_pow 2 s).const_mul (C (u.1.1, u.1.2.1)))
    exact hd1.add hd2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable v₀ u.1.2.2)
  rw [hftc] at hint
  dsimp only [A]
  linarith

private lemma fderiv_line_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p : E} (hf : DifferentiableAt ℝ f p) (e : E) {c : ℝ}
    (hc : HasDerivAt (fun r : ℝ ↦ f (p + r • e)) c 0) :
    fderiv ℝ f p e = c := by
  have hline : HasDerivAt (fun r : ℝ ↦ p + r • e) e 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e |>.const_add p
  have hf0 : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • e) := by simpa using hf.hasFDerivAt
  exact (hf0.comp_hasDerivAt 0 hline).unique hc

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

/-- Case 5 Poincaré potential construction (`main.tex:632`): if smooth functions
$B, C : \mathbb{R}^2 \to \mathbb{R}$ satisfy $\partial_x B = 2\,\partial_t C$, then there exists
$\varphi \in C^\infty(\mathbb{R}^2)$ such that $d\varphi = B\,dt + 2C\,dx$. -/
theorem exists_potential_of_txIntegrability (B C : ℝ × ℝ → ℝ)
    (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C)
    (hint : ∀ p : ℝ × ℝ, fderiv ℝ B p (0, 1) = 2 * fderiv ℝ C p (1, 0)) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      (∀ p : ℝ × ℝ, fderiv ℝ φ p (1, 0) = B p) ∧
      (∀ p : ℝ × ℝ, fderiv ℝ φ p (0, 1) = 2 * C p) := by
  let g : ℝ × ℝ → ℝ := fun q ↦ 2 * C q
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul hC
  let b₀ : ℝ → ℝ := fun s ↦ B (s, 0)
  have hb₀ : ContDiff ℝ ∞ b₀ := hB.comp (contDiff_id.prodMk contDiff_const)
  let φ : ℝ × ℝ → ℝ := fun p ↦ (∫ s in (0 : ℝ)..p.1, b₀ s) + paramInt2D g 0 p
  have hφ : ContDiff ℝ ∞ φ :=
    ((contDiff_primitive hb₀ 0).comp contDiff_fst).add (contDiff_paramInt2D hg 0)
  refine ⟨φ, hφ, fun p ↦ ?_, fun p ↦ ?_⟩
  · refine fderiv_line_eq (hφ.differentiable (by simp) p) (1, 0) ?_
    have hd1 : HasDerivAt (fun r : ℝ ↦ ∫ s in (0 : ℝ)..(p.1 + r), b₀ s) (B (p.1, 0)) 0 := by
      have hcomp := (by simpa using integral_hasDerivAt_of_contDiff hb₀ 0 p.1 :
        HasDerivAt _ _ (p.1 + 0)).comp 0 (by simpa using (hasDerivAt_id (0 : ℝ)).const_add p.1)
      simpa [Function.comp_def, b₀] using hcomp
    have hker : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ g (p.1 + q.1, q.2)) :=
      (hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp
        ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
    have hfd := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn
      (μ := MeasureTheory.volume) (f := fun r y ↦ g (p.1 + r, y)) (x₀ := (0 : ℝ))
      (a := (0 : ℝ)) (b := p.2) univ_mem hker.contDiffOn).hasDerivAt
    have harg (y : ℝ) : HasDerivAt (fun r : ℝ ↦ (p.1 + r, y)) (1, 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add p.1).prodMk (hasDerivAt_const 0 y)
    have hderiv_y (y : ℝ) :
        fderiv ℝ (fun r : ℝ ↦ g (p.1 + r, y)) 0 =
          (2 * fderiv ℝ C (p.1, y) (1, 0)) • ContinuousLinearMap.id ℝ ℝ := by
      have hC0 : HasFDerivAt C (fderiv ℝ C (p.1, y)) (p.1 + 0, y) := by
        simpa using (hC.differentiable (by simp) (p.1, y)).hasFDerivAt
      have hg0 : HasDerivAt (fun r : ℝ ↦ g (p.1 + r, y)) (2 * fderiv ℝ C (p.1, y) (1, 0)) 0 :=
        HasDerivAt.const_mul 2 (hC0.comp_hasDerivAt 0 (harg y))
      rw [(HasDerivAt.hasFDerivAt hg0).fderiv]
      ext
      simp [smul_eq_mul, mul_comm]
    have hint_cont : Continuous (fun y : ℝ ↦ fderiv ℝ (fun r : ℝ ↦ g (p.1 + r, y)) 0) := by
      simp_rw [hderiv_y]
      exact (continuous_const.mul
        (((hC.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuous.comp
          (continuous_const.prodMk continuous_id)).clm_apply continuous_const)).smul
        continuous_const
    rw [ContinuousLinearMap.intervalIntegral_apply (hint_cont.intervalIntegrable _ _) 1] at hfd
    have hBy (y : ℝ) : HasDerivAt (fun z : ℝ ↦ B (p.1, z)) (fderiv ℝ B (p.1, y) (0, 1)) y := by
      have hB0 : HasFDerivAt B (fderiv ℝ B (p.1, y)) (p.1, y) :=
        (hB.differentiable (by simp) (p.1, y)).hasFDerivAt
      have hy : HasDerivAt (fun z : ℝ ↦ (p.1, z)) (0, 1) y :=
        (hasDerivAt_const y p.1).prodMk (hasDerivAt_id y)
      exact hB0.comp_hasDerivAt y hy
    have hBint : IntervalIntegrable (fun y : ℝ ↦ fderiv ℝ B (p.1, y) (0, 1))
        MeasureTheory.volume 0 p.2 :=
      Continuous.intervalIntegrable
        (((hB.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).continuous.comp
          (continuous_const.prodMk continuous_id)).clm_apply continuous_const) 0 p.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hBy y) hBint
    have hint_eq : (∫ y in (0 : ℝ)..p.2, fderiv ℝ (fun r : ℝ ↦ g (p.1 + r, y)) 0 1) =
        B (p.1, p.2) - B (p.1, 0) := by
      simp_rw [hderiv_y]
      simpa [smul_eq_mul, ← hint (p.1, _)] using hftc
    rw [hint_eq] at hfd
    have hd2 : HasDerivAt (fun r : ℝ ↦ paramInt2D g 0 (p.1 + r, p.2))
        (B (p.1, p.2) - B (p.1, 0)) 0 :=
      hfd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by simp [paramInt2D])
    have htot := hd1.add hd2
    have hval : B (p.1, 0) + (B (p.1, p.2) - B (p.1, 0)) = B p := by ring
    rw [hval] at htot
    refine htot.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    have hp_eq : p + r • (1, 0) = (p.1 + r, p.2) := by ext <;> simp
    dsimp only
    rw [hp_eq]
    rfl
  · refine fderiv_line_eq (hφ.differentiable (by simp) p) (0, 1) ?_
    have hg_slice : ContDiff ℝ ∞ (fun y : ℝ ↦ g (p.1, y)) :=
      hg.comp (contDiff_const.prodMk contDiff_id)
    have hcomp := (by simpa using integral_hasDerivAt_of_contDiff hg_slice 0 p.2 :
      HasDerivAt _ _ (p.2 + 0)).comp 0 (by simpa using (hasDerivAt_id (0 : ℝ)).const_add p.2)
    have htot := (hasDerivAt_const (0 : ℝ) (∫ s in (0 : ℝ)..p.1, b₀ s)).add hcomp
    have hval : 0 + g (p.1, p.2) * 1 = 2 * C p := by simp [g]
    rw [hval] at htot
    refine htot.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    have hp_eq : p + r • (0, 1) = (p.1, p.2 + r) := by ext <;> simp
    dsimp only
    rw [hp_eq]
    simp [φ, paramInt2D]

/-- Case 5 converse / integrability sufficiency (`main.tex:632`): if
$B, C : \mathbb{R}^2 \to \mathbb{R}$ are smooth and satisfy $\partial_x B = 2\,\partial_t C$,
then there exists $\varphi \in C^\infty(\mathbb{R}^2)$ with $d\varphi = B\,dt + 2C\,dx$, and
$\mu(t,x) = e^{-\varphi(t,x)}$ is a Jacobi multiplier for
$F(t,x,v) = A(t,x) + B(t,x)v + C(t,x)v^2$. -/
theorem txOnlyMultiplier_of_integrableQuadVelForce {U : Opens SpaceTime2D}
    (A B C : ℝ × ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C)
    (hint : ∀ p : ℝ × ℝ, fderiv ℝ B p (0, 1) = 2 * fderiv ℝ C p (1, 0)) :
    let F : U → ℝ := fun u ↦ A (u.1.1, u.1.2.1) + B (u.1.1, u.1.2.1) * u.1.2.2 +
      C (u.1.1, u.1.2.1) * u.1.2.2 ^ 2
    have hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F :=
      (((hA.comp (contDiff_fst.prodMk contDiff_snd.fst)).add
        ((hB.comp (contDiff_fst.prodMk contDiff_snd.fst)).mul contDiff_snd.snd)).add
        ((hC.comp (contDiff_fst.prodMk contDiff_snd.fst)).mul
          (contDiff_snd.snd.pow 2))).contMDiff.comp (contMDiff_subtype_val (U := U))
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      (∀ p : ℝ × ℝ, fderiv ℝ φ p (1, 0) = B p) ∧
      (∀ p : ℝ × ℝ, fderiv ℝ φ p (0, 1) = 2 * C p) ∧
      IsJacobiMultiplier (sodeVectorField F hF) (fun u ↦ Real.exp (-φ (u.1.1, u.1.2.1))) := by
  intro F hF
  rcases exists_potential_of_txIntegrability B C hB hC hint with ⟨φ, hφ, hφt, hφx⟩
  refine ⟨φ, hφ, hφt, hφx, ?_⟩
  let μ₀ : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-φ p)
  have hμ₀ : ContDiff ℝ ∞ μ₀ := Real.contDiff_exp.comp hφ.neg
  refine (isJacobiMultiplier_sode_txOnly_iff F hF μ₀ hμ₀ (fun p ↦ Real.exp_pos _)).mpr fun u ↦ ?_
  have hlog : (fun q ↦ Real.log (μ₀ q)) = fun q ↦ -φ q := funext fun q ↦ Real.log_exp _
  have hfd_neg (p : ℝ × ℝ) : fderiv ℝ (fun q ↦ -φ q) p = -fderiv ℝ φ p :=
    (hφ.differentiable (by simp) p).hasFDerivAt.neg.fderiv
  have hA_s : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun w : U ↦ A (w.1.1, w.1.2.1)) :=
    (hA.comp (contDiff_fst.prodMk contDiff_snd.fst)).contMDiff.comp
      (contMDiff_subtype_val (U := U))
  have hB_s : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun w : U ↦ B (w.1.1, w.1.2.1)) :=
    (hB.comp (contDiff_fst.prodMk contDiff_snd.fst)).contMDiff.comp
      (contMDiff_subtype_val (U := U))
  have hC_s : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun w : U ↦ C (w.1.1, w.1.2.1)) :=
    (hC.comp (contDiff_fst.prodMk contDiff_snd.fst)).contMDiff.comp
      (contMDiff_subtype_val (U := U))
  have hv_s : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun w : U ↦ w.1.2.2) :=
    contDiff_snd.snd.contMDiff.comp (contMDiff_subtype_val (U := U))
  have hv1 : dyPartOn (fun w : U ↦ w.1.2.2) u = 1 := by
    simpa using (partials_of_vFn id contDiff_id u).2.2
  have hF_eq : F = fun w : U ↦
      (A (w.1.1, w.1.2.1) + B (w.1.1, w.1.2.1) * w.1.2.2) +
        C (w.1.1, w.1.2.1) * (w.1.2.2 * w.1.2.2) := by
    funext w; simp [F, sq]
  rw [hF_eq,
    dyPartOn_add (f := fun w : U ↦ A (w.1.1, w.1.2.1) + B (w.1.1, w.1.2.1) * w.1.2.2)
      (g := fun w : U ↦ C (w.1.1, w.1.2.1) * (w.1.2.2 * w.1.2.2))
      (hA_s.add (hB_s.mul hv_s)) (hC_s.mul (hv_s.mul hv_s)) u,
    dyPartOn_add (f := fun w : U ↦ A (w.1.1, w.1.2.1))
      (g := fun w : U ↦ B (w.1.1, w.1.2.1) * w.1.2.2) hA_s (hB_s.mul hv_s) u,
    dyPartOn_mul hB_s hv_s u,
    dyPartOn_mul (f := fun w : U ↦ C (w.1.1, w.1.2.1)) (g := fun w : U ↦ w.1.2.2 * w.1.2.2)
      hC_s (hv_s.mul hv_s) u,
    dyPartOn_mul hv_s hv_s u,
    (partials_of_txFn A hA u).2.2, (partials_of_txFn B hB u).2.2,
    (partials_of_txFn C hC u).2.2, hv1]
  dsimp only
  rw [hlog, hfd_neg]
  simp only [neg_apply, hφt, hφx]
  ring

/-! ### Case 6: Separable Multiplier $\mu = a(t)b(v)$ (`main.tex:634–644`) -/

/-- Case 6 PDE characterization (`main.tex:636`): for nonvanishing smooth functions $a(t) \neq 0$
and $b(v) \neq 0$, $\mu(t,v) = a(t)b(v)$ is a Jacobi multiplier for $\Gamma$ iff
$\partial_v(b(v)\,F(t,x,v)) = A(t)\,b(v)$ where $A(t) = -\dot a(t)/a(t)$. -/
theorem isJacobiMultiplier_sode_separable_iff {U : Opens SpaceTime2D} (F : U → ℝ)
    (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F) (a b : ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hane : ∀ t : ℝ, a t ≠ 0) (hbne : ∀ v : ℝ, b v ≠ 0) :
    let A : ℝ → ℝ := fun t ↦ -deriv a t / a t
    IsJacobiMultiplier (sodeVectorField F hF) (fun u ↦ a u.1.1 * b u.1.2.2) ↔
      ∀ u : U, dyPartOn (fun w ↦ b w.1.2.2 * F w) u = A u.1.1 * b u.1.2.2 := by
  intro A
  let ha_f : U → ℝ := fun u ↦ a u.1.1
  let hb_f : U → ℝ := fun u ↦ b u.1.2.2
  have ha_s : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ ha_f :=
    (ha.comp contDiff_fst).contMDiff.comp (contMDiff_subtype_val (U := U))
  have hb_s : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ hb_f :=
    (hb.comp contDiff_snd.snd).contMDiff.comp (contMDiff_subtype_val (U := U))
  have hab_s : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun w : U ↦ ha_f w * hb_f w) :=
    ha_s.mul hb_s
  change IsJacobiMultiplier (sodeVectorField F hF) (fun u ↦ ha_f u * hb_f u) ↔ _
  rw [isJacobiMultiplier_sodeVectorField_iff F hF _ hab_s
    (fun u ↦ mul_ne_zero (hane u.1.1) (hbne u.1.2.2))]
  refine forall_congr' fun u ↦ ?_
  have hdt : dtPartOn (fun w : U ↦ ha_f w * hb_f w) u = deriv a u.1.1 * b u.1.2.2 := by
    rw [dtPartOn_apply, dirPartOn_mul_local ha_s hb_s eT u, ← dtPartOn_apply, ← dtPartOn_apply,
      (partials_of_tFn a ha u).1, (partials_of_vFn b hb u).1]
    simp only [ha_f, hb_f]; ring
  have hdx : dxPartOn (fun w : U ↦ ha_f w * hb_f w) u = 0 := by
    rw [dxPartOn_apply, dirPartOn_mul_local ha_s hb_s eX u, ← dxPartOn_apply, ← dxPartOn_apply,
      (partials_of_tFn a ha u).2.1, (partials_of_vFn b hb u).2.1]
    simp only [ha_f, hb_f]; ring
  rw [hdt, hdx, dyPartOn_mul ha_s hb_s u, dyPartOn_mul hb_s hF u,
    (partials_of_tFn a ha u).2.2, (partials_of_vFn b hb u).2.2, mul_zero, add_zero]
  simp only [ha_f, hb_f]
  have hat := hane u.1.1
  dsimp only [A]
  constructor
  · intro h
    have h' : a u.1.1 * (b u.1.2.2 * dyPartOn F u + deriv b u.1.2.2 * F u -
        (-deriv a u.1.1 / a u.1.1) * b u.1.2.2) = 0 := by
      calc a u.1.1 * (b u.1.2.2 * dyPartOn F u + deriv b u.1.2.2 * F u -
              (-deriv a u.1.1 / a u.1.1) * b u.1.2.2)
          = deriv a u.1.1 * b u.1.2.2 + F u * (a u.1.1 * deriv b u.1.2.2 + 0 * b u.1.2.2) +
              a u.1.1 * b u.1.2.2 * dyPartOn F u := by field_simp [hat]; ring
        _ = 0 := h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hat)
  · intro h
    calc deriv a u.1.1 * b u.1.2.2 + F u * (a u.1.1 * deriv b u.1.2.2 + 0 * b u.1.2.2) +
            a u.1.1 * b u.1.2.2 * dyPartOn F u
        = a u.1.1 * (b u.1.2.2 * dyPartOn F u + deriv b u.1.2.2 * F u -
            (-deriv a u.1.1 / a u.1.1) * b u.1.2.2) := by field_simp [hat]; ring
      _ = 0 := by rw [h, sub_self, mul_zero]

/-- Case 6 integrated force representation (`(\ref{fa(t)b(v)})`, `main.tex:641`): on a
`v₀`-vertically convex open set `U`, a separable Jacobi multiplier $\mu(t,v) = a(t)b(v)$ forces
$F(t,x,v) = B(v)(b(v_0)F(t,x,v_0) + A(t)\int_{v_0}^v dz/B(z))$ where $A = -\dot a/a$ and
$B = 1/b$. -/
theorem force_of_separable_multiplier {U : Opens SpaceTime2D} {v₀ : ℝ} (hv : IsVConvex U v₀)
    (F : U → ℝ) (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F) (a b : ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hane : ∀ t : ℝ, a t ≠ 0) (hbne : ∀ v : ℝ, b v ≠ 0)
    (hmu : IsJacobiMultiplier (sodeVectorField F hF) (fun u ↦ a u.1.1 * b u.1.2.2)) (u : U) :
    let A : ℝ → ℝ := fun t ↦ -deriv a t / a t
    let B : ℝ → ℝ := fun v ↦ 1 / b v
    F u = B u.1.2.2 * (b v₀ * extendByZeroFn F (u.1.1, u.1.2.1, v₀) +
      A u.1.1 * ∫ z in v₀..u.1.2.2, (1 / B z)) := by
  intro A B
  have hb_s : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun w : U ↦ b w.1.2.2) :=
    (hb.comp contDiff_snd.snd).contMDiff.comp (contMDiff_subtype_val (U := U))
  have hdy := (isJacobiMultiplier_sode_separable_iff F hF a b ha hb hane hbne).mp hmu
  have hint := integral_dyPartOn_congr hv (hb_s.mul hF)
    (h := fun p : SpaceTime2D ↦ A p.1 * b p.2.2) hdy u
  simp only [Pi.mul_apply, extendByZeroFn_of_mem _ (isVConvex_mem_v0 hv u)] at hint ⊢
  have hB_inv : (fun z : ℝ ↦ 1 / B z) = b := funext fun z ↦ one_div_one_div (b z)
  have hsol : b u.1.2.2 * F u = b v₀ * F ⟨(u.1.1, u.1.2.1, v₀), isVConvex_mem_v0 hv u⟩ +
      A u.1.1 * ∫ z in v₀..u.1.2.2, (1 / B z) := by
    rw [hB_inv, ← intervalIntegral.integral_const_mul, ← hint]
    ring
  dsimp only [B]
  rw [one_div_mul_eq_div, eq_div_iff (hbne u.1.2.2), mul_comm (F u), hsol]

/-- Case 6 sufficiency (`(\ref{fa(t)b(v)})`, `main.tex:641`): for any smooth force
$F(t,x,v) = B(v)(\varphi(t,x) + A(t)\int_{v_0}^v dz/B(z))$ with $A = -\dot a/a$ and $B = 1/b$,
$\mu(t,v) = a(t)b(v)$ is a Jacobi multiplier. -/
theorem separableMultiplier_of_force {U : Opens SpaceTime2D} (a b : ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hane : ∀ t : ℝ, a t ≠ 0) (hbne : ∀ v : ℝ, b v ≠ 0)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (v₀ : ℝ) :
    let A : ℝ → ℝ := fun t ↦ -deriv a t / a t
    let B : ℝ → ℝ := fun v ↦ 1 / b v
    let F : U → ℝ := fun u ↦
      B u.1.2.2 * (φ (u.1.1, u.1.2.1) + A u.1.1 * ∫ z in v₀..u.1.2.2, (1 / B z))
    have hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F := by
      have hA : ContDiff ℝ ∞ A := (contDiff_deriv ha).neg.div ha hane
      have hB : ContDiff ℝ ∞ B := contDiff_const.div hb hbne
      have hB_inv : (fun z : ℝ ↦ 1 / B z) = b := funext fun z ↦ one_div_one_div (b z)
      have hI : ContDiff ℝ ∞ (fun v ↦ ∫ z in v₀..v, (1 / B z)) := by
        rw [hB_inv]; exact contDiff_primitive hb v₀
      exact ((hB.comp contDiff_snd.snd).mul
        ((hφ.comp (contDiff_fst.prodMk contDiff_snd.fst)).add
          ((hA.comp contDiff_fst).mul (hI.comp contDiff_snd.snd)))).contMDiff.comp
        (contMDiff_subtype_val (U := U))
    IsJacobiMultiplier (sodeVectorField F hF) (fun u ↦ a u.1.1 * b u.1.2.2) := by
  intro A B F hF
  refine (isJacobiMultiplier_sode_separable_iff F hF a b ha hb hane hbne).mpr fun u ↦ ?_
  have hB_inv : (fun z : ℝ ↦ 1 / B z) = b := funext fun z ↦ one_div_one_div (b z)
  have heq : (fun w : U ↦ b w.1.2.2 * F w) =
      fun w : U ↦ φ (w.1.1, w.1.2.1) + A w.1.1 * ∫ s in v₀..w.1.2.2, b s := by
    funext w; dsimp only [F, B]; rw [hB_inv]; field_simp [hbne w.1.2.2]
  have hA : ContDiff ℝ ∞ A := (contDiff_deriv ha).neg.div ha hane
  have hI : ContDiff ℝ ∞ (fun v ↦ ∫ z in v₀..v, b z) := contDiff_primitive hb v₀
  have hφ_s : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun w : U ↦ φ (w.1.1, w.1.2.1)) :=
    (hφ.comp (contDiff_fst.prodMk contDiff_snd.fst)).contMDiff.comp
      (contMDiff_subtype_val (U := U))
  have hA_s : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun w : U ↦ A w.1.1) :=
    (hA.comp contDiff_fst).contMDiff.comp (contMDiff_subtype_val (U := U))
  have hI_s : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun w : U ↦ ∫ z in v₀..w.1.2.2, b z) :=
    (hI.comp contDiff_snd.snd).contMDiff.comp (contMDiff_subtype_val (U := U))
  rw [heq, dyPartOn_add (f := fun w : U ↦ φ (w.1.1, w.1.2.1))
    (g := fun w : U ↦ A w.1.1 * ∫ s in v₀..w.1.2.2, b s) hφ_s (hA_s.mul hI_s) u,
    dyPartOn_mul hA_s hI_s u, (partials_of_txFn φ hφ u).2.2,
    (partials_of_tFn A hA u).2.2, (partials_of_vFn (fun v ↦ ∫ z in v₀..v, b z) hI u).2.2]
  have hd_int : deriv (fun v ↦ ∫ z in v₀..v, b z) u.1.2.2 = b u.1.2.2 :=
    (integral_hasDerivAt_of_contDiff hb v₀ u.1.2.2).deriv
  rw [hd_int]
  ring

/-! ### Non-Degenerate Joint-Hypothesis Witness for `IsVConvex` and `IsJacobiMultiplier` -/

/-- Non-trivial open half-space $\{ (t, x, v) \in \mathbb{R} \times \mathbb{R}^2 \mid x > 0 \}$,
which is strictly smaller than $\mathbb{R} \times \mathbb{R}^2$ (`⊤`) and vertically star-convex
in velocity around every $v_0 \in \mathbb{R}$. -/
def posHalfSpace : Opens SpaceTime2D where
  carrier := {p : SpaceTime2D | 0 < p.2.1}
  is_open' := isOpen_lt continuous_const continuous_snd.fst

/-- `posHalfSpace` is vertically star-convex around every $v_0 \in \mathbb{R}$. -/
theorem isVConvex_posHalfSpace (v₀ : ℝ) : IsVConvex posHalfSpace v₀ := by
  intro p hp _ _
  exact hp

/-- Unconditional non-degenerate joint-hypothesis witness showing that `IsVConvex` and
`IsJacobiMultiplier` hold simultaneously on the non-`⊤` open domain `posHalfSpace` with
base velocity $v_0 = 1$, non-constant multiplier $\mu(t,x,v) = e^{2t}$, and damped linear force
$F(t,x,v) = -2v - x$, and instantiating `force_of_timeOnly_multiplier`. -/
theorem inverseMultiplierForces_nonvacuous_witness :
    posHalfSpace ≠ ⊤ ∧
    Nonempty posHalfSpace ∧
    IsVConvex posHalfSpace 1 ∧
    ∃ (F : posHalfSpace → ℝ) (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F),
      (∀ u : posHalfSpace, F u = -2 * u.1.2.2 - u.1.2.1) ∧
      IsJacobiMultiplier (sodeVectorField F hF) (fun u ↦ Real.exp (2 * u.1.1)) ∧
      ∀ u : posHalfSpace,
        F u = (-deriv (fun s ↦ Real.log (Real.exp (2 * s))) u.1.1) * (u.1.2.2 - 1) +
          extendByZeroFn F (u.1.1, u.1.2.1, 1) := by
  have hne_top : posHalfSpace ≠ ⊤ := by
    intro htop
    have hmem : ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) ∈ (posHalfSpace : Set SpaceTime2D) := by
      rw [htop]
      trivial
    change (0 : ℝ) < (-1 : ℝ) at hmem
    linarith
  have hnonempty : Nonempty posHalfSpace := ⟨⟨(0, 1, 0), by change (0 : ℝ) < 1; norm_num⟩⟩
  let k : ℝ → ℝ := fun _ ↦ -2
  let φ : ℝ × ℝ → ℝ := fun p ↦ -p.2
  have hk : ContDiff ℝ ∞ k := contDiff_const
  have hφ : ContDiff ℝ ∞ φ := contDiff_snd.neg
  let F : posHalfSpace → ℝ := fun u ↦ k u.1.1 * u.1.2.2 + φ (u.1.1, u.1.2.1)
  have hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F :=
    ((hk.comp contDiff_fst).mul contDiff_snd.snd).add
      (hφ.comp (contDiff_fst.prodMk contDiff_snd.fst)) |>.contMDiff.comp
      (contMDiff_subtype_val (U := posHalfSpace))
  have hmu_base := timeOnlyMultiplier_of_linearVelForce (U := posHalfSpace) k hk φ hφ 0
  have hmu_eq :
      (fun u : posHalfSpace ↦ Real.exp (-∫ s in (0 : ℝ)..u.1.1, k s)) =
      (fun u : posHalfSpace ↦ Real.exp (2 * u.1.1)) := by
    funext u
    simp only [k, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring_nf
  have hmu : IsJacobiMultiplier (sodeVectorField F hF) (fun u ↦ Real.exp (2 * u.1.1)) := by
    simpa [F, hmu_eq] using hmu_base
  refine ⟨hne_top, hnonempty, isVConvex_posHalfSpace 1, F, hF, ?_, hmu, ?_⟩
  · intro u
    simp [F, k, φ]
    ring
  · intro u
    exact force_of_timeOnly_multiplier (hv := isVConvex_posHalfSpace 1) F hF
      (fun t ↦ Real.exp (2 * t)) ((contDiff_const.mul contDiff_id).exp)
      (fun t ↦ Real.exp_pos (2 * t)) hmu u

end Papers.arxiv_2211_14264
