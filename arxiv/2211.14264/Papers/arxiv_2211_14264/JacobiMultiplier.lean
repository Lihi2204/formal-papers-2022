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
public import TauCeti.Geometry.Manifold.DifferentialForm.Poincare
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# The Inverse Problem for First-Order Systems and Jacobi Multipliers

This module formalizes Section 4 of Cariñena and Fernández-Núñez (`arXiv:2211.14264v1`),
developing the geometric theory of Jacobi multipliers on open subsets $U \subseteq \mathbb{R}
\times \mathbb{R}^2$ and solving the local and global inverse problems for non-autonomous
first-order ODE systems $\dot{x} = X(t,x,y)$, $\dot{y} = Y(t,x,y)$ via affine-in-velocities
Lagrangians.

## Main declarations

* `Papers.arxiv_2211_14264.VectorField3D.div3D`: divergence $\mathrm{div}\,V = \partial_t V_t +
  \partial_x V_x + \partial_y V_y$ (`(\ref{gvf})`–`(\ref{jm})`) and $\mathcal{L}_V\Omega =
  (\mathrm{div}\,V)\,\Omega$.
* `Papers.arxiv_2211_14264.IsJacobiMultiplier`: Definition 1 (`main.tex:288–290`) characterizing
  a Jacobi multiplier $\mu$ via closedness of $\beta_V = \mu\,i(V)\Omega$, together with
  equivalences $\mathcal{L}_V(\mu\Omega) = 0$, $\mathcal{L}_{\mu V}\Omega = 0$,
  $\mathrm{div}(\mu V) = 0$ (`(\ref{jm})`), $V(\mu) + \mu\,\mathrm{div}\,V = 0$ (`(\ref{jmeq})`),
  $V(\log\mu) + \mathrm{div}\,V = 0$ (`(\ref{logmu})`), and Properties 1–3 (`main.tex:336–356`,
  including `exists_firstIntegral_mul_of_isJacobiMultiplier`).
* `Papers.arxiv_2211_14264.nonAutonomousField`, `sodeVectorField`, and `BetaGammaPDE`:
  suspended vector fields $\Gamma = \partial_t + X\partial_x + Y\partial_y$ (`(\ref{nfode})`) and
  $\Gamma = \partial_t + v\partial_x + F(t,x,v)\partial_v$ (`(\ref{mech})`, `(\ref{muforce})`),
  and linear PDE system `(\ref{myH})` for $d\lambda = \mu\,i(\Gamma)\Omega$.
* `Papers.arxiv_2211_14264.exists_jacobiMultiplier_of_affineLagrangian`,
  `exists_local_affineLagrangian_of_jacobiMultiplier`,
  `exists_affineLagrangian_of_jacobiMultiplier_of_starConvex`,
  `exists_affineLagrangian_iff_exists_jacobiMultiplier_of_starConvex`, and
  `exists_affineLagrangian_iff_exists_jacobiMultiplier`: Theorem 1 (`main.tex:389–396`),
  establishing local and global existence of a regular affine Lagrangian from a Jacobi multiplier.
* `Papers.arxiv_2211_14264.exists_gaugeTransform_of_eq_mextDeriv_of_starConvex` and
  `non_gauge_equivalent_of_nonconstant_firstIntegral`: global gauge equivalence for equal
  $d\lambda' = d\lambda$ on star-convex opens and non-gauge-equivalence up to non-constant first
  integrals $f$ with $d\lambda' = f\,d\lambda \neq d\lambda$ (`main.tex:399–405`).

## Source correspondence

* Section 4 (`main.tex:278–432`) and equations `(\ref{mech})`–`(\ref{muforce})`
  (`main.tex:451–460`), Definition 1, Properties 1–3, Theorem 1, and equations
  `(\ref{jm})`–`(\ref{myH})`.
-/

public section

noncomputable section

open Set Filter TopologicalSpace TauCeti
open scoped Manifold Topology ContDiff

namespace Papers.arxiv_2211_14264

/-! ### Private Euclidean Form-Extension Helpers on Open Subsets -/

private def extendRoughFormByZero {U : Opens SpaceTime2D} {m : ℕ}
    (φ : RoughForm 𝓘(ℝ, SpaceTime2D) U ℝ m) (p : SpaceTime2D) :
    SpaceTime2D [⋀^Fin m]→L[ℝ] ℝ := by
  classical
  exact if hp : p ∈ U then φ ⟨p, hp⟩ else 0

private lemma extendRoughFormByZero_of_mem {U : Opens SpaceTime2D} {m : ℕ}
    (φ : RoughForm 𝓘(ℝ, SpaceTime2D) U ℝ m) {p : SpaceTime2D} (hp : p ∈ U) :
    extendRoughFormByZero φ p = φ ⟨p, hp⟩ := by
  classical
  simp [extendRoughFormByZero, hp]
  rfl

private lemma inChartAt_eventuallyEq_extendRoughFormByZero {U : Opens SpaceTime2D} {m : ℕ}
    (φ : RoughForm 𝓘(ℝ, SpaceTime2D) U ℝ m) (u : U) :
    φ.inChartAt u =ᶠ[𝓝 u.1] extendRoughFormByZero φ := by
  have hsub := subtype_val_chartAt_symm_eventuallyEq u
  filter_upwards [U.isOpen.mem_nhds u.2, hsub, hsub.eventually_nhds] with p hp hsp hsub_p
  have hp' : p ∈ U := hp
  have hidx : (extChartAt 𝓘(ℝ, SpaceTime2D) u).symm p = ⟨p, hp'⟩ := Subtype.ext hsp
  ext w
  have hmf (z : SpaceTime2D) : (mfderivWithin 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, SpaceTime2D)
      (extChartAt 𝓘(ℝ, SpaceTime2D) u).symm (range 𝓘(ℝ, SpaceTime2D)) p) z = z := by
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
  have harg : (fun i : Fin m ↦ mfderivWithin 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, SpaceTime2D)
      (extChartAt 𝓘(ℝ, SpaceTime2D) u).symm (range 𝓘(ℝ, SpaceTime2D)) p (w i)) = w := by
    ext i; exact hmf _
  rw [harg, hidx, extendRoughFormByZero_of_mem φ hp']
  rfl

private lemma contDiffOn_extendRoughFormByZero {U : Opens SpaceTime2D} {m : ℕ}
    (φ : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ m) :
    ContDiffOn ℝ ∞ (extendRoughFormByZero φ.1) (U : Set SpaceTime2D) := by
  intro p hp
  let u : U := ⟨p, hp⟩
  have hsec := (Bundle.contMDiffAt_section_iff u).mp (φ.contMDiff u)
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt] at hsec
  simp only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at hsec
  have hpt : (extChartAt 𝓘(ℝ, SpaceTime2D) u) u = p := rfl
  rw [hpt] at hsec
  have htriv := RoughForm.trivializationAt_snd_eventuallyEq_inChartAt φ.1 u
  simp only [modelWithCornersSelf_coe, range_id, nhdsWithin_univ] at htriv
  have hchart : ContDiffAt ℝ ∞ (RoughForm.inChartAt φ.1 u) p :=
    hsec.congr_of_eventuallyEq htriv.symm
  exact (hchart.congr_of_eventuallyEq
    (inChartAt_eventuallyEq_extendRoughFormByZero φ.1 u).symm).contDiffWithinAt

private lemma mextDeriv_eq_extDeriv_extendRoughFormByZero {U : Opens SpaceTime2D} {m : ℕ}
    (φ : RoughForm 𝓘(ℝ, SpaceTime2D) U ℝ m) (u : U) :
    mextDeriv φ u = extDeriv (extendRoughFormByZero φ) u.1 := by
  simp only [mextDeriv_def, modelWithCornersSelf_coe, range_id, extDerivWithin_univ]
  have hpt : (extChartAt 𝓘(ℝ, SpaceTime2D) u) u = u.1 := rfl
  rw [hpt, (inChartAt_eventuallyEq_extendRoughFormByZero φ u).extDeriv_eq]

private def smoothFormOfContDiffOn {U : Opens SpaceTime2D} {m : ℕ}
    (α : SpaceTime2D → SpaceTime2D [⋀^Fin m]→L[ℝ] ℝ)
    (hα : ContDiffOn ℝ ∞ α (U : Set SpaceTime2D)) : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ m :=
  let φ : RoughForm 𝓘(ℝ, SpaceTime2D) U ℝ m := fun u ↦ α u.1
  have hφ : IsSmoothForm 𝓘(ℝ, SpaceTime2D) ∞ φ := by
    refine IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun u ↦ ?_
    have heq : φ.inChartAt u =ᶠ[𝓝 u.1] α := by
      refine (inChartAt_eventuallyEq_extendRoughFormByZero φ u).trans ?_
      filter_upwards [U.isOpen.mem_nhds u.2] with p hp
      exact extendRoughFormByZero_of_mem φ hp
    exact ((hα.contDiffAt (U.isOpen.mem_nhds u.2)).congr_of_eventuallyEq heq).contDiffWithinAt
  ⟨φ, hφ.mem_smoothBundleForms⟩

private lemma mextDeriv_smoothFormOfContDiffOn {U : Opens SpaceTime2D} {m : ℕ}
    (α : SpaceTime2D → SpaceTime2D [⋀^Fin m]→L[ℝ] ℝ)
    (hα : ContDiffOn ℝ ∞ α (U : Set SpaceTime2D)) (u : U) :
    mextDeriv (smoothFormOfContDiffOn α hα).1 u = extDeriv α u.1 := by
  rw [mextDeriv_eq_extDeriv_extendRoughFormByZero]
  have heq : extendRoughFormByZero (smoothFormOfContDiffOn α hα).1 =ᶠ[𝓝 u.1] α := by
    filter_upwards [U.isOpen.mem_nhds u.2] with p hp
    rw [extendRoughFormByZero_of_mem _ hp]
    rfl
  exact heq.extDeriv_eq

private lemma eval_smoothForm_contMDiff {U : Opens SpaceTime2D}
    (ψ : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 1) (w : SpaceTime2D) :
    ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u : U ↦ ψ.1 u ![w]) := by
  intro u
  have h1 : ContDiffAt ℝ ∞ (fun p : SpaceTime2D ↦ extendRoughFormByZero ψ.1 p ![w]) u.1 :=
    ((ContinuousAlternatingMap.apply ℝ SpaceTime2D ℝ (![w] : Fin 1 →
      SpaceTime2D)).contDiff.contDiffAt
      ).comp u.1 ((contDiffOn_extendRoughFormByZero ψ).contDiffAt (U.isOpen.mem_nhds u.2))
  have h2 : (fun v : U ↦ extendRoughFormByZero ψ.1 v.1 ![w]) = fun v : U ↦ ψ.1 v ![w] :=
    funext fun v ↦ congrFun (congrArg DFunLike.coe (extendRoughFormByZero_of_mem ψ.1 v.2)) ![w]
  rw [← h2]
  exact h1.contMDiffAt.comp u (contMDiff_subtype_val (U := U) u)

private lemma vectorField3D_ext {U : Opens SpaceTime2D} {V W : VectorField3D U}
    (ht : ∀ u, V.vt u = W.vt u) (hx : ∀ u, V.vx u = W.vx u) (hy : ∀ u, V.vy u = W.vy u) :
    V = W := by
  cases V
  cases W
  simp only [VectorField3D.mk.injEq]
  exact ⟨funext ht, funext hx, funext hy⟩

/-! ### Subsection 4.1: Theory of Jacobi Multipliers -/

/-- Divergence $\mathrm{div}\,V = \partial_t V_t + \partial_x V_x + \partial_y V_y$ of a smooth
vector field `V` on an open subset `U : Opens SpaceTime2D` (`main.tex:311`). -/
def VectorField3D.div3D {U : Opens SpaceTime2D} (V : VectorField3D U) (u : U) : ℝ :=
  dtPartOn V.vt u + dxPartOn V.vx u + dyPartOn V.vy u

@[simp]
lemma VectorField3D.div3D_apply {U : Opens SpaceTime2D} (V : VectorField3D U) (u : U) :
    V.div3D u = dtPartOn V.vt u + dxPartOn V.vx u + dyPartOn V.vy u := by
  rw [VectorField3D.div3D]

/-- Smoothness of $\mathrm{div}\,V$. -/
lemma VectorField3D.div3D_smooth {U : Opens SpaceTime2D} (V : VectorField3D U) :
    ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ V.div3D :=
  ((contMDiff_dtPartOn V.vt_smooth).add (contMDiff_dxPartOn V.vx_smooth)).add
    (contMDiff_dyPartOn V.vy_smooth)

private lemma dirPartOn_mul {U : Opens SpaceTime2D} {f g : U → ℝ}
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
  rw [heq.fderiv_eq, hmul]
  simp [extendByZeroFn_of_mem, u.2]
  ring

/-- Product rule $\mathrm{div}(fV) = f\,\mathrm{div}\,V + V(f)$ (`main.tex:321–324`). -/
theorem VectorField3D.div3D_smulFn {U : Opens SpaceTime2D} (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f) (V : VectorField3D U) (u : U) :
    (V.smulFn f hf).div3D u = f u * V.div3D u + V.applyFn f u := by
  have hvt : (V.smulFn f hf).vt = fun w ↦ f w * V.vt w :=
    funext fun w ↦ VectorField3D.smulFn_vt f hf V w
  have hvx : (V.smulFn f hf).vx = fun w ↦ f w * V.vx w :=
    funext fun w ↦ VectorField3D.smulFn_vx f hf V w
  have hvy : (V.smulFn f hf).vy = fun w ↦ f w * V.vy w :=
    funext fun w ↦ VectorField3D.smulFn_vy f hf V w
  simp only [VectorField3D.div3D_apply, hvt, hvx, hvy, dtPartOn_apply, dxPartOn_apply,
    dyPartOn_apply, VectorField3D.applyFn_apply, dirPartOn_mul hf V.vt_smooth,
    dirPartOn_mul hf V.vx_smooth, dirPartOn_mul hf V.vy_smooth]
  ring

/-- Exterior derivative $d(i(V)\Omega) = (\mathrm{div}\,V)\,\Omega$ on `U`. -/
theorem mextDeriv_interior_volumeForm3D {U : Opens SpaceTime2D} (V : VectorField3D U) :
    mextDeriv (RoughForm.interior V.toSection (volumeForm3D U).1) =
      (smulSmoothForm V.div3D V.div3D_smooth (volumeForm3D U)).1 := by
  funext u
  ext v
  let Ω₀ : SpaceTime2D → SpaceTime2D [⋀^Fin (1 + 1)]→L[ℝ] ℝ := fun p ↦
    extendByZeroFn V.vt p • ContinuousAlternatingMap.wedge dxCLM dyCLM -
      extendByZeroFn V.vx p • ContinuousAlternatingMap.wedge dtCLM dyCLM +
      extendByZeroFn V.vy p • ContinuousAlternatingMap.wedge dtCLM dxCLM
  have hΩ₀_eval (p : SpaceTime2D) (w₀ w₁ : SpaceTime2D) :
      Ω₀ p ![w₀, w₁] =
        extendByZeroFn V.vt p * (w₀.2.1 * w₁.2.2 - w₁.2.1 * w₀.2.2) -
        w₀.1 * (extendByZeroFn V.vx p * w₁.2.2 - w₁.2.1 * extendByZeroFn V.vy p) +
        w₁.1 * (extendByZeroFn V.vx p * w₀.2.2 - w₀.2.1 * extendByZeroFn V.vy p) := by
    simp only [Ω₀, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ContinuousAlternatingMap.wedge_apply_one_one, dtCLM_apply, dxCLM_apply, dyCLM_apply,
      Matrix.cons_val_zero]
    ring
  have heq : extendRoughFormByZero (RoughForm.interior V.toSection (volumeForm3D U).1) =ᶠ[𝓝 u.1]
      Ω₀ := by
    filter_upwards [U.isOpen.mem_nhds u.2] with p hp
    ext w
    have hw : w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
    rw [hw, extendRoughFormByZero_of_mem _ hp]
    let u' : U := ⟨p, hp⟩
    let w' : Fin 2 → TangentSpace 𝓘(ℝ, SpaceTime2D) u' := ![w 0, w 1]
    change (RoughForm.interior V.toSection (volumeForm3D U).1 u') w' = Ω₀ p ![w 0, w 1]
    rw [interior_volumeForm3D_apply, hΩ₀_eval]
    simp [u', w', extendByZeroFn_of_mem _ hp]
  have hΩ₀_diff : DifferentiableAt ℝ Ω₀ u.1 := by
    have hvt := (contDiffAt_extendByZeroFn V.vt_smooth u).differentiableAt (by simp)
    have hvx := (contDiffAt_extendByZeroFn V.vx_smooth u).differentiableAt (by simp)
    have hvy := (contDiffAt_extendByZeroFn V.vy_smooth u).differentiableAt (by simp)
    exact ((hvt.smul_const _).sub (hvx.smul_const _)).add (hvy.smul_const _)
  have hderiv (z w₀ w₁ : SpaceTime2D) :
      fderiv ℝ Ω₀ u.1 z ![w₀, w₁] =
        (z.1 * dtPartOn V.vt u + z.2.1 * dxPartOn V.vt u + z.2.2 * dyPartOn V.vt u) *
          (w₀.2.1 * w₁.2.2 - w₁.2.1 * w₀.2.2) -
        w₀.1 * ((z.1 * dtPartOn V.vx u + z.2.1 * dxPartOn V.vx u + z.2.2 * dyPartOn V.vx u) *
          w₁.2.2 - w₁.2.1 *
          (z.1 * dtPartOn V.vy u + z.2.1 * dxPartOn V.vy u + z.2.2 * dyPartOn V.vy u)) +
        w₁.1 * ((z.1 * dtPartOn V.vx u + z.2.1 * dxPartOn V.vx u + z.2.2 * dyPartOn V.vx u) *
          w₀.2.2 - w₀.2.1 *
          (z.1 * dtPartOn V.vy u + z.2.1 * dxPartOn V.vy u + z.2.2 * dyPartOn V.vy u)) := by
    have h1 := fderiv_continuousAlternatingMap_apply_const_apply hΩ₀_diff ![w₀, w₁] z
    simp_rw [hΩ₀_eval] at h1
    have hvt := ((contDiffAt_extendByZeroFn V.vt_smooth u).differentiableAt (by simp)).hasFDerivAt
    have hvx := ((contDiffAt_extendByZeroFn V.vx_smooth u).differentiableAt (by simp)).hasFDerivAt
    have hvy := ((contDiffAt_extendByZeroFn V.vy_smooth u).differentiableAt (by simp)).hasFDerivAt
    have htot := ((hvt.mul_const (w₀.2.1 * w₁.2.2 - w₁.2.1 * w₀.2.2)).sub
      (((hvx.mul_const w₁.2.2).sub (hvy.const_mul w₁.2.1)).const_mul w₀.1)).add
      (((hvx.mul_const w₀.2.2).sub (hvy.const_mul w₀.2.1)).const_mul w₁.1)
    have htotz :
        fderiv ℝ (fun y ↦
          extendByZeroFn V.vt y * (w₀.2.1 * w₁.2.2 - w₁.2.1 * w₀.2.2) -
          w₀.1 * (extendByZeroFn V.vx y * w₁.2.2 - w₁.2.1 * extendByZeroFn V.vy y) +
          w₁.1 * (extendByZeroFn V.vx y * w₀.2.2 - w₀.2.1 * extendByZeroFn V.vy y)) u.1 z =
        ((w₀.2.1 * w₁.2.2 - w₁.2.1 * w₀.2.2) • fderiv ℝ (extendByZeroFn V.vt) u.1 -
          w₀.1 • (w₁.2.2 • fderiv ℝ (extendByZeroFn V.vx) u.1 -
            w₁.2.1 • fderiv ℝ (extendByZeroFn V.vy) u.1) +
          w₁.1 • (w₀.2.2 • fderiv ℝ (extendByZeroFn V.vx) u.1 -
            w₀.2.1 • fderiv ℝ (extendByZeroFn V.vy) u.1)) z :=
      congrFun (congrArg DFunLike.coe htot.fderiv) z
    rw [← h1, htotz]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul,
      fderiv_spaceTime2D_apply (extendByZeroFn V.vt) u.1,
      fderiv_spaceTime2D_apply (extendByZeroFn V.vx) u.1,
      fderiv_spaceTime2D_apply (extendByZeroFn V.vy) u.1,
      dtPartOn_apply, dxPartOn_apply, dyPartOn_apply, eT_eq, eX_eq, eY_eq]
    ring
  rw [mextDeriv_eq_extDeriv_extendRoughFormByZero, heq.extDeriv_eq, extDeriv]
  let v' : Fin (2 + 1) → SpaceTime2D := v
  change (ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ Ω₀ u.1)) v' =
    (smulSmoothForm V.div3D V.div3D_smooth (volumeForm3D U)).1 u v
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three]
  have hr0 : (0 : Fin (2 + 1)).removeNth v' = ![v' 1, v' 2] := by funext i; fin_cases i <;> rfl
  have hr1 : (1 : Fin (2 + 1)).removeNth v' = ![v' 0, v' 2] := by funext i; fin_cases i <;> rfl
  have hr2 : (2 : Fin (2 + 1)).removeNth v' = ![v' 0, v' 1] := by funext i; fin_cases i <;> rfl
  simp only [Fin.val_zero, pow_zero, one_smul, hr0, Fin.val_one, pow_one, neg_smul, hr1,
    Fin.val_two, even_two, Even.neg_pow, hr2, smulSmoothForm_apply, volumeForm3D_apply,
    VectorField3D.div3D_apply]
  rw [hderiv, hderiv, hderiv]
  simp only [v']
  ring

/-- Defining identity $\mathcal{L}_V\Omega = (\mathrm{div}\,V)\,\Omega$ (`main.tex:301`). -/
theorem mlieDerivForm_volumeForm3D {U : Opens SpaceTime2D} (V : VectorField3D U) :
    mlieDerivForm V.toSection (volumeForm3D U).1 =
      (smulSmoothForm V.div3D V.div3D_smooth (volumeForm3D U)).1 := by
  have hcartan := TauCeti.SmoothForm.mlieDerivForm_eq_mextDeriv_interior
    (V.contMDiff_section_iff.mdifferentiable (by simp))
    ((volumeForm3D U).isClosed_of_finrank_le (by simp))
  rw [hcartan, mextDeriv_interior_volumeForm3D]

/-- Definition 1 (`main.tex:288–290`): a smooth nonvanishing function $\mu \in C^\infty(U)$ is a
*Jacobi multiplier* for $V \in \mathfrak{X}(U)$ with respect to $\Omega = dt \wedge dx \wedge dy$
if the 2-form $\beta_V = \mu\,i(V)\Omega$ is closed. -/
structure IsJacobiMultiplier {U : Opens SpaceTime2D} (V : VectorField3D U) (mu : U → ℝ) : Prop where
  smooth : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ mu
  nonvanishing : ∀ u : U, mu u ≠ 0
  closed : mextDeriv (fun u ↦ mu u • RoughForm.interior V.toSection (volumeForm3D U).1 u) = 0

private lemma smul_interior_volumeForm3D_eq {U : Opens SpaceTime2D} (V : VectorField3D U)
    (mu : U → ℝ) (hmu : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ mu) :
    (fun u ↦ mu u • RoughForm.interior V.toSection (volumeForm3D U).1 u) =
      RoughForm.interior (V.smulFn mu hmu).toSection (volumeForm3D U).1 := by
  funext u
  ext w
  simp [RoughForm.interior_apply, VectorField3D.smulFn_vt, VectorField3D.smulFn_vx,
    VectorField3D.smulFn_vy, VectorField3D.toSection_apply, volumeForm3D_apply]
  ring

private lemma smulSmoothForm_volumeForm3D_eq_zero_iff {U : Opens SpaceTime2D} {g : U → ℝ}
    (hg : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ g) :
    (smulSmoothForm g hg (volumeForm3D U)).1 = 0 ↔ ∀ u : U, g u = 0 := by
  constructor
  · intro h0 u
    let v : Fin 3 → TangentSpace 𝓘(ℝ, SpaceTime2D) u := ![eT, eX, eY]
    have hv0 : v 0 = (1, 0, 0) := eT_eq
    have hv1 : v 1 = (0, 1, 0) := eX_eq
    have hv2 : v 2 = (0, 0, 1) := eY_eq
    have hev := DFunLike.congr_fun (congrFun h0 u) v
    rw [smulSmoothForm_apply, volumeForm3D_apply, hv0, hv1, hv2] at hev
    change _ = (0 : ℝ) at hev
    norm_num at hev
    exact hev
  · intro hg0
    funext u
    ext v
    simp [smulSmoothForm_apply, hg0 u]

/-- Closedness of $\beta_V = \mu\,i(V)\Omega$ is equivalent to $\mathcal{L}_V(\mu\Omega) = 0$,
$\mathcal{L}_{\mu V}\Omega = 0$, $\mathrm{div}(\mu V) = 0$ (`(\ref{jm})`), and
$V(\mu) + \mu\,\mathrm{div}\,V = 0$ (`(\ref{jmeq})`) (`main.tex:293–334`). -/
theorem isJacobiMultiplier_equivalences {U : Opens SpaceTime2D} (V : VectorField3D U)
    (mu : U → ℝ) (hmu : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ mu) (hne : ∀ u : U, mu u ≠ 0) :
    List.TFAE [
      IsJacobiMultiplier V mu,
      mlieDerivForm V.toSection (smulSmoothForm mu hmu (volumeForm3D U)).1 = 0,
      mlieDerivForm (V.smulFn mu hmu).toSection (volumeForm3D U).1 = 0,
      ∀ u : U, (V.smulFn mu hmu).div3D u = 0,
      ∀ u : U, V.applyFn mu u + mu u * V.div3D u = 0
    ] := by
  have h1 : IsJacobiMultiplier V mu ↔
      mlieDerivForm (V.smulFn mu hmu).toSection (volumeForm3D U).1 = 0 := by
    have hcartan := TauCeti.SmoothForm.mlieDerivForm_eq_mextDeriv_interior
      ((V.smulFn mu hmu).contMDiff_section_iff.mdifferentiable (by simp))
      ((volumeForm3D U).isClosed_of_finrank_le (by simp))
    rw [hcartan, ← smul_interior_volumeForm3D_eq V mu hmu]
    exact ⟨fun h ↦ h.closed, fun hc ↦ ⟨hmu, hne, hc⟩⟩
  have h2 : mlieDerivForm V.toSection (smulSmoothForm mu hmu (volumeForm3D U)).1 = 0 ↔
      mlieDerivForm (V.smulFn mu hmu).toSection (volumeForm3D U).1 = 0 := by
    have hc1 := TauCeti.SmoothForm.mlieDerivForm_eq_mextDeriv_interior
      (V.contMDiff_section_iff.mdifferentiable (by simp))
      ((smulSmoothForm mu hmu (volumeForm3D U)).isClosed_of_finrank_le (by simp))
    have hc2 := TauCeti.SmoothForm.mlieDerivForm_eq_mextDeriv_interior
      ((V.smulFn mu hmu).contMDiff_section_iff.mdifferentiable (by simp))
      ((volumeForm3D U).isClosed_of_finrank_le (by simp))
    have hint : RoughForm.interior V.toSection (smulSmoothForm mu hmu (volumeForm3D U)).1 =
        RoughForm.interior (V.smulFn mu hmu).toSection (volumeForm3D U).1 := by
      rw [← smul_interior_volumeForm3D_eq V mu hmu]
      funext u; ext w
      simp [RoughForm.interior_apply, smulSmoothForm_apply]
    rw [hc1, hc2, hint]
  have h3 : mlieDerivForm (V.smulFn mu hmu).toSection (volumeForm3D U).1 = 0 ↔
      ∀ u : U, (V.smulFn mu hmu).div3D u = 0 := by
    rw [mlieDerivForm_volumeForm3D, smulSmoothForm_volumeForm3D_eq_zero_iff]
  have h4 : (∀ u : U, (V.smulFn mu hmu).div3D u = 0) ↔
      ∀ u : U, V.applyFn mu u + mu u * V.div3D u = 0 := by
    simp only [VectorField3D.div3D_smulFn, add_comm]
  tfae_have 1 ↔ 3 := h1
  tfae_have 2 ↔ 3 := h2
  tfae_have 3 ↔ 4 := h3
  tfae_have 4 ↔ 5 := h4
  tfae_finish

/-- When $V_t = 1$, $\mu$ is a Jacobi multiplier iff $\partial_t\mu + \partial_x(\mu V_x) +
\partial_y(\mu V_y) = 0$ (`(\ref{mun})`, `main.tex:313–318`). -/
theorem isJacobiMultiplier_iff_dtPartOn_add_div_eq_zero {U : Opens SpaceTime2D}
    (V : VectorField3D U) (hvt : ∀ u : U, V.vt u = 1) (mu : U → ℝ)
    (hmu : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ mu) (hne : ∀ u : U, mu u ≠ 0) :
    IsJacobiMultiplier V mu ↔
      ∀ u : U, dtPartOn mu u + dxPartOn (fun w ↦ mu w * V.vx w) u +
        dyPartOn (fun w ↦ mu w * V.vy w) u = 0 := by
  have h14 := (isJacobiMultiplier_equivalences V mu hmu hne).out 1 4
  rw [h14]
  have heq : (fun w : U ↦ (V.smulFn mu hmu).vt w) = mu := by
    funext w
    simp [VectorField3D.smulFn_vt, hvt w]
  have hvx : (fun w : U ↦ (V.smulFn mu hmu).vx w) = fun w ↦ mu w * V.vx w :=
    funext fun w ↦ VectorField3D.smulFn_vx mu hmu V w
  have hvy : (fun w : U ↦ (V.smulFn mu hmu).vy w) = fun w ↦ mu w * V.vy w :=
    funext fun w ↦ VectorField3D.smulFn_vy mu hmu V w
  simp only [VectorField3D.div3D_apply, heq, hvx, hvy]

/-- Logarithmic form (`(\ref{logmu})`, `main.tex:331–334`): for positive $\mu > 0$, $\mu$ is a
Jacobi multiplier for $V$ iff $V(\log\mu) + \mathrm{div}\,V = 0$. -/
theorem isJacobiMultiplier_iff_applyFn_log_add_div3D_eq_zero {U : Opens SpaceTime2D}
    (V : VectorField3D U) (mu : U → ℝ) (hmu : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ mu)
    (hpos : ∀ u : U, 0 < mu u) :
    IsJacobiMultiplier V mu ↔
      ∀ u : U, V.applyFn (fun w ↦ Real.log (mu w)) u + V.div3D u = 0 := by
  have hne : ∀ u : U, mu u ≠ 0 := fun u ↦ (hpos u).ne'
  have h15 := (isJacobiMultiplier_equivalences V mu hmu hne).out 1 5
  rw [h15]
  have hlog_dir (v : SpaceTime2D) (u : U) :
      fderiv ℝ (extendByZeroFn (fun w ↦ Real.log (mu w))) u.1 v =
        (mu u)⁻¹ * fderiv ℝ (extendByZeroFn mu) u.1 v := by
    have heq : extendByZeroFn (fun w ↦ Real.log (mu w)) =ᶠ[𝓝 u.1]
        Real.log ∘ extendByZeroFn mu := by
      filter_upwards [U.isOpen.mem_nhds u.2] with p hp
      have hp' : p ∈ U := hp
      simp [Function.comp_apply, extendByZeroFn_of_mem, hp']
    have hdm := ((contDiffAt_extendByZeroFn hmu u).differentiableAt (by simp)).hasFDerivAt
    have hdl : HasDerivAt Real.log (extendByZeroFn mu u.1)⁻¹ (extendByZeroFn mu u.1) :=
      Real.hasDerivAt_log (by rw [extendByZeroFn_of_mem _ u.2]; exact hne u)
    rw [heq.fderiv_eq, (hdl.comp_hasFDerivAt u.1 hdm).fderiv]
    simp
  have hlog_V (u : U) :
      V.applyFn (fun w ↦ Real.log (mu w)) u = (mu u)⁻¹ * V.applyFn mu u := by
    simp only [VectorField3D.applyFn_apply, dtPartOn_apply, dxPartOn_apply, dyPartOn_apply,
      hlog_dir]
    ring
  refine forall_congr' fun u ↦ ?_
  rw [hlog_V u]
  have hmu_ne := hne u
  constructor
  · intro h
    calc (mu u)⁻¹ * V.applyFn mu u + V.div3D u
        = (mu u)⁻¹ * (V.applyFn mu u + mu u * V.div3D u) := by field_simp [hmu_ne]
      _ = 0 := by rw [h, mul_zero]
  · intro h
    calc V.applyFn mu u + mu u * V.div3D u
        = mu u * ((mu u)⁻¹ * V.applyFn mu u + V.div3D u) := by field_simp [hmu_ne]
      _ = 0 := by rw [h, mul_zero]

/-- Property 1 (`main.tex:338`): for a divergence-free vector field ($\mathrm{div}\,V = 0$), a
smooth nonvanishing function $\mu$ is a Jacobi multiplier iff it is a first integral
($V(\mu) = 0$). -/
theorem isJacobiMultiplier_iff_firstIntegral_of_div3D_eq_zero {U : Opens SpaceTime2D}
    (V : VectorField3D U) (hdiv : ∀ u : U, V.div3D u = 0) (mu : U → ℝ)
    (hmu : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ mu) (hne : ∀ u : U, mu u ≠ 0) :
    IsJacobiMultiplier V mu ↔ ∀ u : U, V.applyFn mu u = 0 := by
  have h15 := (isJacobiMultiplier_equivalences V mu hmu hne).out 1 5
  rw [h15]
  simp only [hdiv, mul_zero, add_zero]

/-- Property 2 (`main.tex:340–342`): if $\mu$ is a Jacobi multiplier for $V$ and $f \in C^\infty(U)$
is nonvanishing, then $f\mu$ is a Jacobi multiplier for $V$ iff $V(f) = 0$, and
$\beta_{V, f\mu} = f\,\beta_{V,\mu}$. -/
theorem isJacobiMultiplier_mul_iff {U : Opens SpaceTime2D} (V : VectorField3D U) {mu : U → ℝ}
    (hmu : IsJacobiMultiplier V mu) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f) (hfne : ∀ u : U, f u ≠ 0) :
    (IsJacobiMultiplier V (fun u ↦ f u * mu u) ↔ ∀ u : U, V.applyFn f u = 0) ∧
      (fun u ↦ (f u * mu u) • RoughForm.interior V.toSection (volumeForm3D U).1 u) =
        fun u ↦ f u • (mu u • RoughForm.interior V.toSection (volumeForm3D U).1 u) := by
  refine ⟨?_, by funext u; rw [mul_smul]⟩
  have hprod_smooth : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u ↦ f u * mu u) :=
    hf.mul hmu.smooth
  have hprod_ne : ∀ u : U, f u * mu u ≠ 0 := fun u ↦ mul_ne_zero (hfne u) (hmu.nonvanishing u)
  have h15 := (isJacobiMultiplier_equivalences V _ hprod_smooth hprod_ne).out 1 5
  rw [h15]
  have hmu_eq := ((isJacobiMultiplier_equivalences V mu hmu.smooth hmu.nonvanishing).out 1 5).mp hmu
  have hVmul (u : U) :
      V.applyFn (fun w ↦ f w * mu w) u + f u * mu u * V.div3D u =
        V.applyFn f u * mu u := by
    simp only [VectorField3D.applyFn_apply, dtPartOn_apply, dxPartOn_apply, dyPartOn_apply,
      dirPartOn_mul hf hmu.smooth]
    have hmuu := hmu_eq u
    simp only [VectorField3D.applyFn_apply, dtPartOn_apply, dxPartOn_apply, dyPartOn_apply] at hmuu
    linear_combination f u * hmuu
  refine forall_congr' fun u ↦ ?_
  rw [hVmul u]
  exact mul_eq_zero_iff_right (hmu.nonvanishing u)

/-- Property 2 (quotient direction, `main.tex:340–342`): every two Jacobi multipliers $\mu$ and
$\mu'$ of $V$ are related by $\mu' = f\,\mu$, where $f = \mu'/\mu$ is a smooth nonvanishing
first integral of $V$ ($V(f) = 0$), and $\beta_{V,\mu'} = f\,\beta_{V,\mu}$. -/
theorem exists_firstIntegral_mul_of_isJacobiMultiplier {U : Opens SpaceTime2D} (V : VectorField3D U)
    {mu mu' : U → ℝ} (hmu : IsJacobiMultiplier V mu) (hmu' : IsJacobiMultiplier V mu') :
    ∃ (f : U → ℝ), ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ u : U, f u ≠ 0) ∧
      (∀ u : U, mu' u = f u * mu u) ∧ (∀ u : U, V.applyFn f u = 0) ∧
      (fun u ↦ mu' u • RoughForm.interior V.toSection (volumeForm3D U).1 u) =
        fun u ↦ f u • (mu u • RoughForm.interior V.toSection (volumeForm3D U).1 u) := by
  let f : U → ℝ := fun u ↦ mu' u / mu u
  have hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f := by
    have heq : f = fun u ↦ mu' u * (mu u)⁻¹ := funext fun u ↦ div_eq_mul_inv _ _
    rw [heq]
    exact fun u ↦ (hmu'.smooth u).mul ((hmu.smooth u).inv₀ (hmu.nonvanishing u))
  have hfne : ∀ u : U, f u ≠ 0 := fun u ↦ div_ne_zero (hmu'.nonvanishing u) (hmu.nonvanishing u)
  have hrel : ∀ u : U, mu' u = f u * mu u := fun u ↦
    (div_mul_cancel₀ (mu' u) (hmu.nonvanishing u)).symm
  have hmul_jm : IsJacobiMultiplier V (fun u ↦ f u * mu u) := by
    have hfun : (fun u ↦ f u * mu u) = mu' := funext fun u ↦ (hrel u).symm
    rwa [hfun]
  have hfi : ∀ u : U, V.applyFn f u = 0 :=
    ((isJacobiMultiplier_mul_iff V hmu f hf hfne).1).mp hmul_jm
  refine ⟨f, hf, hfne, hrel, hfi, ?_⟩
  funext u
  rw [hrel u, mul_smul]

/-- Property 3 (`main.tex:344`): if $R \in C^\infty(U)$ satisfies $V(R) = \mathrm{div}\,V$, then
$\mu = e^{-R}$ is a Jacobi multiplier for $V$. -/
theorem isJacobiMultiplier_exp_neg {U : Opens SpaceTime2D} (V : VectorField3D U) (R : U → ℝ)
    (hR : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ R) (hVR : ∀ u : U, V.applyFn R u = V.div3D u) :
    IsJacobiMultiplier V (fun u ↦ Real.exp (-R u)) := by
  have hexp_smooth : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u ↦ Real.exp (-R u)) :=
    Real.contDiff_exp.contMDiff.comp hR.neg
  have hexp_ne : ∀ u : U, Real.exp (-R u) ≠ 0 := fun u ↦ Real.exp_ne_zero _
  have h15 := (isJacobiMultiplier_equivalences V _ hexp_smooth hexp_ne).out 1 5
  rw [h15]
  intro u
  have hexp_dir (v : SpaceTime2D) :
      fderiv ℝ (extendByZeroFn (fun w ↦ Real.exp (-R w))) u.1 v =
        -Real.exp (-R u) * fderiv ℝ (extendByZeroFn R) u.1 v := by
    have heq : extendByZeroFn (fun w ↦ Real.exp (-R w)) =ᶠ[𝓝 u.1]
        fun p ↦ Real.exp ((-extendByZeroFn R) p) := by
      filter_upwards [U.isOpen.mem_nhds u.2] with p hp
      have hp' : p ∈ U := hp
      simp [Pi.neg_apply, extendByZeroFn_of_mem, hp']
    have hdR := ((contDiffAt_extendByZeroFn hR u).differentiableAt (by simp)).hasFDerivAt
    rw [heq.fderiv_eq, (hdR.neg.exp).fderiv]
    simp
  have hVu := hVR u
  simp only [VectorField3D.applyFn_apply, dtPartOn_apply, dxPartOn_apply, dyPartOn_apply,
    hexp_dir] at hVu ⊢
  calc V.vt u * (-Real.exp (-R u) * fderiv ℝ (extendByZeroFn R) u.1 eT) +
      V.vx u * (-Real.exp (-R u) * fderiv ℝ (extendByZeroFn R) u.1 eX) +
      V.vy u * (-Real.exp (-R u) * fderiv ℝ (extendByZeroFn R) u.1 eY) +
      Real.exp (-R u) * V.div3D u
      = Real.exp (-R u) * (-(V.vt u * fderiv ℝ (extendByZeroFn R) u.1 eT +
          V.vx u * fderiv ℝ (extendByZeroFn R) u.1 eX +
          V.vy u * fderiv ℝ (extendByZeroFn R) u.1 eY) + V.div3D u) := by ring
    _ = 0 := by rw [hVu]; ring

/-- Property 3 specialization (`main.tex:345–347`): if $V_t = 1$ and $\mathrm{div}\,V(t,x,y) =
\nu(t)$ for a smooth $\nu : \mathbb{R} \to \mathbb{R}$, then
$\mu(t) = \exp(-\int_{t_0}^t \nu(s)\,ds)$ is a Jacobi multiplier for $V$. -/
theorem isJacobiMultiplier_exp_neg_integral {U : Opens SpaceTime2D} (V : VectorField3D U)
    (hvt : ∀ u : U, V.vt u = 1) (nu : ℝ → ℝ) (hnu : ContDiff ℝ ∞ nu)
    (hdiv : ∀ u : U, V.div3D u = nu u.1.1) (t₀ : ℝ) :
    IsJacobiMultiplier V (fun u ↦ Real.exp (-∫ s in t₀..u.1.1, nu s)) := by
  let F : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, nu s
  have hF_deriv (t : ℝ) : HasDerivAt F (nu t) t :=
    intervalIntegral.integral_hasDerivAt_right (hnu.continuous.intervalIntegrable t₀ t)
      (hnu.continuous.stronglyMeasurableAtFilter _ _) hnu.continuous.continuousAt
  have hF_smooth : ContDiff ℝ ∞ F := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t ↦ (hF_deriv t).differentiableAt, ?_⟩
    have hderiv_eq : deriv F = nu := funext fun t ↦ (hF_deriv t).deriv
    rw [hderiv_eq]
    exact hnu
  let R : U → ℝ := fun u ↦ F u.1.1
  have hR_smooth : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ R :=
    (hF_smooth.comp contDiff_fst).contMDiff.comp (contMDiff_subtype_val (U := U))
  refine isJacobiMultiplier_exp_neg V R hR_smooth fun u ↦ ?_
  have hF_fderiv : HasFDerivAt (fun p : SpaceTime2D ↦ F p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (nu u.1.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) u.1 :=
    (hF_deriv u.1.1).hasFDerivAt.comp u.1 (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  rw [VectorField3D.applyFn_apply,
    dtPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hF_fderiv,
    dxPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hF_fderiv,
    dyPartOn_eq_of_hasFDerivAt (fun _ _ ↦ rfl) hF_fderiv, hvt u, hdiv u]
  simp [eT_eq, eX_eq, eY_eq]

/-- Additional properties of $\alpha_V = i(V)\Omega$ and $\beta_V = \mu\,i(V)\Omega$
(`main.tex:349–356`):
1. $i(V)\alpha_V = 0$ and $i(V)\beta_V = 0$ (so $\beta_V$ is an absolute integral invariant when
   $\mu$ is a Jacobi multiplier);
2. When $V_t = 1$, $\Omega = dt \wedge \alpha_V$, $\mathcal{L}_V\Omega = d\alpha_V$, and
   $\mathcal{L}_V\alpha_V = (\mathrm{div}\,V)\,\alpha_V$. -/
theorem interior_and_lieDeriv_alphaForm {U : Opens SpaceTime2D} (V : VectorField3D U)
    (mu : U → ℝ) :
    RoughForm.interior V.toSection (RoughForm.interior V.toSection (volumeForm3D U).1) = 0 ∧
    RoughForm.interior V.toSection
      (fun u ↦ mu u • RoughForm.interior V.toSection (volumeForm3D U).1 u) = 0 ∧
    ((∀ u : U, V.vt u = 1) →
      (volumeForm3D U).1 =
        RoughForm.wedge (dtForm U).1 (RoughForm.interior V.toSection (volumeForm3D U).1)) ∧
    mlieDerivForm V.toSection (volumeForm3D U).1 =
      mextDeriv (RoughForm.interior V.toSection (volumeForm3D U).1) ∧
    mlieDerivForm V.toSection (RoughForm.interior V.toSection (volumeForm3D U).1) =
      fun u ↦ V.div3D u • RoughForm.interior V.toSection (volumeForm3D U).1 u := by
  refine ⟨RoughForm.interior_self V.toSection (volumeForm3D U).1, ?_, ?_, ?_, ?_⟩
  · funext u; ext w
    have h0 := DFunLike.congr_fun
      (congrFun (RoughForm.interior_self V.toSection (volumeForm3D U).1) u) w
    simp only [RoughForm.interior_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      mul_eq_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero] at h0 ⊢
    exact Or.inr h0
  · intro hvt
    funext u; ext v
    rw [RoughForm.wedge_apply]
    have hperm : ∀ σ : Equiv.Perm (Fin 3),
        Equiv.Perm.sign σ •
          ((dtForm U).1 u (fun i ↦ v (σ (Fin.castAdd (1 + 1) i))) *
            (RoughForm.interior V.toSection (volumeForm3D U).1) u
              (fun j ↦ v (σ (Fin.natAdd 1 j)))) =
        Equiv.Perm.sign σ •
          ((v (σ 0)).1 *
            (1 * ((v (σ 1)).2.1 * (v (σ 2)).2.2 - (v (σ 2)).2.1 * (v (σ 1)).2.2) -
             (v (σ 1)).1 * (V.vx u * (v (σ 2)).2.2 - (v (σ 2)).2.1 * V.vy u) +
             (v (σ 2)).1 * (V.vx u * (v (σ 1)).2.2 - (v (σ 1)).2.1 * V.vy u))) := by
      intro σ
      congr 1
      have h2 : (RoughForm.interior V.toSection (volumeForm3D U).1) u
          (fun j : Fin 2 ↦ v (σ (Fin.natAdd 1 j))) =
          (RoughForm.interior V.toSection (volumeForm3D U).1) u ![v (σ 1), v (σ 2)] := by
        congr 1; ext j; fin_cases j <;> rfl
      have hcast : Fin.castAdd (1 + 1) (0 : Fin 1) = 0 := rfl
      rw [h2, interior_volumeForm3D_apply, dtForm_apply, hvt u, hcast]
      rfl
    rw [Finset.sum_congr rfl fun σ _ ↦ hperm σ]
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
        {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
          Equiv.swap 0 1 * Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 0 1} := by decide
    have hσ (σ : Equiv.Perm (Fin 3)) (s : ℤ) (a b c : Fin 3)
        (hs : Equiv.Perm.sign σ = s) (h0 : σ 0 = a) (h1 : σ 1 = b) (h2 : σ 2 = c) :
        Equiv.Perm.sign σ •
          ((v (σ 0)).1 *
            (1 * ((v (σ 1)).2.1 * (v (σ 2)).2.2 - (v (σ 2)).2.1 * (v (σ 1)).2.2) -
             (v (σ 1)).1 * (V.vx u * (v (σ 2)).2.2 - (v (σ 2)).2.1 * V.vy u) +
             (v (σ 2)).1 * (V.vx u * (v (σ 1)).2.2 - (v (σ 1)).2.1 * V.vy u))) =
        (s : ℝ) *
          ((v a).1 *
            (1 * ((v b).2.1 * (v c).2.2 - (v c).2.1 * (v b).2.2) -
             (v b).1 * (V.vx u * (v c).2.2 - (v c).2.1 * V.vy u) +
             (v c).1 * (V.vx u * (v b).2.2 - (v b).2.1 * V.vy u))) := by
      rw [Units.smul_def, hs, h0, h1, h2, zsmul_eq_mul]
    rw [huniv]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    rw [hσ 1 1 0 1 2 (by decide) (by decide) (by decide) (by decide),
      hσ (Equiv.swap 0 1) (-1) 1 0 2 (by decide) (by decide) (by decide) (by decide),
      hσ (Equiv.swap 0 2) (-1) 2 1 0 (by decide) (by decide) (by decide) (by decide),
      hσ (Equiv.swap 1 2) (-1) 0 2 1 (by decide) (by decide) (by decide) (by decide),
      hσ (Equiv.swap 0 1 * Equiv.swap 0 2) 1 2 0 1 (by decide) (by decide) (by decide) (by decide),
      hσ (Equiv.swap 0 2 * Equiv.swap 0 1) 1 1 2 0 (by decide) (by decide) (by decide) (by decide)]
    simp only [volumeForm3D_apply, Nat.factorial_succ, Nat.factorial_zero, Fin.isValue]
    norm_num
    ring
  · exact TauCeti.SmoothForm.mlieDerivForm_eq_mextDeriv_interior
      (V.contMDiff_section_iff.mdifferentiable (by simp))
      ((volumeForm3D U).isClosed_of_finrank_le (by simp))
  · let α : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 2 :=
      ⟨RoughForm.interior V.toSection (volumeForm3D U).1,
        ((volumeForm3D U).isSmoothForm.interior V.contMDiff_section_iff).mem_smoothBundleForms⟩
    have hcartan := TauCeti.SmoothForm.mlieDerivForm_eq_interior_mextDeriv_add (φ := α)
      (V.contMDiff_section_iff.mdifferentiable (by simp))
    change mlieDerivForm V.toSection α.1 = _
    rw [hcartan, RoughForm.interior_self, mextDeriv_zero, add_zero,
      mextDeriv_interior_volumeForm3D]
    funext u; ext w
    simp [RoughForm.interior_apply, smulSmoothForm_apply]

/-! ### Subsection 4.2: The Inverse Problem on $\mathbb{R}^2$ -/

/-- The suspended vector field $\Gamma = \partial_t + X(t,x,y)\partial_x + Y(t,x,y)\partial_y$
associated to a non-autonomous first-order system $\dot{x} = X(t,x,y)$, $\dot{y} = Y(t,x,y)$
(equations `(\ref{ec2})`–`(\ref{nfode})`). -/
def nonAutonomousField {U : Opens SpaceTime2D} (X Y : U → ℝ)
    (hX : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ X)
    (hY : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ Y) : VectorField3D U where
  vt _ := 1
  vx := X
  vy := Y
  vt_smooth := contMDiff_const
  vx_smooth := hX
  vy_smooth := hY

/-- The suspended vector field $\Gamma = \partial_t + v\,\partial_x + F(t,x,v)\,\partial_v$
associated to a second-order differential equation $\ddot{x} = F(t,x,\dot{x})$ on `U`
(`(\ref{mech})`, `main.tex:453`), identifying coordinates `(t, x, y)` with `(t, x, v)`. -/
def sodeVectorField {U : Opens SpaceTime2D} (F : U → ℝ)
    (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F) : VectorField3D U where
  vt _ := 1
  vx u := u.1.2.2
  vy := F
  vt_smooth := contMDiff_const
  vx_smooth := contDiff_snd.snd.contMDiff.comp (contMDiff_subtype_val (U := U))
  vy_smooth := hF

@[simp]
lemma sodeVectorField_vt {U : Opens SpaceTime2D} (F : U → ℝ)
    (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F) (u : U) :
    (sodeVectorField F hF).vt u = 1 := by
  rw [sodeVectorField]

@[simp]
lemma sodeVectorField_vx {U : Opens SpaceTime2D} (F : U → ℝ)
    (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F) (u : U) :
    (sodeVectorField F hF).vx u = u.1.2.2 := by
  rw [sodeVectorField]

@[simp]
lemma sodeVectorField_vy {U : Opens SpaceTime2D} (F : U → ℝ)
    (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F) (u : U) :
    (sodeVectorField F hF).vy u = F u := by
  rw [sodeVectorField]

/-- Divergence $\mathrm{div}\,\Gamma = \partial_v F$ of a second-order ODE vector field
(`main.tex:456`). -/
theorem sodeVectorField_div3D {U : Opens SpaceTime2D} (F : U → ℝ)
    (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F) (u : U) :
    (sodeVectorField F hF).div3D u = dyPartOn F u := by
  have h1 : dtPartOn (sodeVectorField F hF).vt u = 0 := by
    rw [dtPartOn_eq_of_hasFDerivAt (G := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
      (hasFDerivAt_const (1 : ℝ) u.1)]
    simp
  have h2 : dxPartOn (sodeVectorField F hF).vx u = 0 := by
    rw [dxPartOn_eq_of_hasFDerivAt (G := fun p : SpaceTime2D ↦ p.2.2) (fun _ _ ↦ rfl)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt]
    simp [eX_eq]
  have hvy : (sodeVectorField F hF).vy = F := funext fun w ↦ sodeVectorField_vy F hF w
  simp only [VectorField3D.div3D_apply, h1, h2, hvy, zero_add]

/-- Logarithmic Jacobi multiplier PDE `(\ref{muforce})` (`main.tex:458–459`): for a positive
smooth function $\mu > 0$, $\mu$ is a Jacobi multiplier for $\Gamma = \partial_t + v\,\partial_x +
F(t,x,v)\,\partial_v$ if and only if $\Gamma(\log\mu) + \partial_v F = 0$. -/
theorem sode_isJacobiMultiplier_iff_log {U : Opens SpaceTime2D} (F : U → ℝ)
    (hF : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ F) (mu : U → ℝ)
    (hmu : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ mu) (hpos : ∀ u : U, 0 < mu u) :
    IsJacobiMultiplier (sodeVectorField F hF) mu ↔
      ∀ u : U, (sodeVectorField F hF).applyFn (fun w ↦ Real.log (mu w)) u + dyPartOn F u = 0 := by
  rw [isJacobiMultiplier_iff_applyFn_log_add_div3D_eq_zero _ _ hmu hpos]
  simp only [sodeVectorField_div3D]

/-- The linear PDE system `(\ref{myH})` (`main.tex:420–426`) characterizing $d\lambda =
\mu\,i(\Gamma)\Omega$: $\partial_x m_y - \partial_y m_x = \mu$,
$\partial_t m_x - \partial_x H = \mu Y$, $\partial_t m_y - \partial_y H = -\mu X$. -/
def BetaGammaPDE (U : Opens SpaceTime2D) (X Y mu mx my H : U → ℝ) : Prop :=
  ∀ u : U,
    dxPartOn my u - dyPartOn mx u = mu u ∧
    dtPartOn mx u - dxPartOn H u = mu u * Y u ∧
    dtPartOn my u - dyPartOn H u = -mu u * X u

lemma betaGammaPDE_def {U : Opens SpaceTime2D} {X Y mu mx my H : U → ℝ} :
    BetaGammaPDE U X Y mu mx my H ↔
      ∀ u : U,
        dxPartOn my u - dyPartOn mx u = mu u ∧
        dtPartOn mx u - dxPartOn H u = mu u * Y u ∧
        dtPartOn my u - dyPartOn H u = -mu u * X u := by
  rw [BetaGammaPDE]

/-- Smooth 1-form $\lambda = m_x\,dx + m_y\,dy + H\,dt$ built from coefficient functions
`(mx, my, H)` on `U` (`(\ref{1flambda})`). -/
def oneFormOfCoeffs (U : Opens SpaceTime2D) (mx my H : U → ℝ)
    (hmx : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ mx)
    (hmy : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ my)
    (hH : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ H) : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 1 :=
  smulSmoothForm mx hmx (dxForm U) + smulSmoothForm my hmy (dyForm U) +
    smulSmoothForm H hH (dtForm U)

private lemma coeffs_eq_of_oneForm_eq_gaugeTransform {U : Opens SpaceTime2D}
    (L L' : AffineLagrangian2D U) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f)
    (h1f : L'.oneForm = L.oneForm + dSmoothFn f hf) :
    (∀ u, L'.mx u = L.mx u + dxPartOn f u) ∧
    (∀ u, L'.my u = L.my u + dyPartOn f u) ∧
    (∀ u, L'.H u = L.H u + dtPartOn f u) := by
  have heq : L'.oneForm = (L.gaugeTransform f hf).oneForm := by
    rw [(L.gaugeTransform_invariance f hf).1, h1f]
  have heval (u : U) (vx vy : ℝ) :
      L'.mx u * vx + L'.my u * vy + L'.H u =
        (L.mx u + dxPartOn f u) * vx + (L.my u + dyPartOn f u) * vy + (L.H u + dtPartOn f u) := by
    have h0 := DFunLike.congr_fun (congrArg (fun φ : SmoothForm 𝓘(ℝ,
      SpaceTime2D) U ℝ 1 ↦ φ.1 u) heq)
      ![AffineLagrangian2D.totalTimeVector vx vy u]
    rw [L'.oneForm_apply_totalTimeVector, (L.gaugeTransform f hf).oneForm_apply_totalTimeVector,
      L'.eval_def, (L.gaugeTransform f hf).eval_def,
      L.gaugeTransform_mx, L.gaugeTransform_my, L.gaugeTransform_H] at h0
    exact h0
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_⟩
  · have h0 := heval u 0 0
    have h1 := heval u 1 0
    linarith
  · have h0 := heval u 0 0
    have h2 := heval u 0 1
    linarith
  · have h0 := heval u 0 0
    linarith

private lemma smoothForm_one_eq_oneFormOfCoeffs {U : Opens SpaceTime2D}
    (ψ : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 1) :
    oneFormOfCoeffs U (fun u ↦ ψ.1 u ![eX]) (fun u ↦ ψ.1 u ![eY]) (fun u ↦ ψ.1 u ![eT])
      (eval_smoothForm_contMDiff ψ eX) (eval_smoothForm_contMDiff ψ eY)
      (eval_smoothForm_contMDiff ψ eT) = ψ := by
  ext u w
  have hw : w = ![w 0] := by ext i; fin_cases i; rfl
  let L₁ : TangentSpace 𝓘(ℝ, SpaceTime2D) u →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ
      (TangentSpace 𝓘(ℝ, SpaceTime2D) u) ℝ (0 : Fin 1)).symm (ψ.1 u)
  have hL₁ (a : TangentSpace 𝓘(ℝ, SpaceTime2D) u) : ψ.1 u ![a] = L₁ a := by
    have ha : (![a] : Fin 1 → TangentSpace 𝓘(ℝ, SpaceTime2D) u) = fun _ ↦ a := by
      ext i; fin_cases i; rfl
    rw [ha, ← ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply]
  let z₀ : TangentSpace 𝓘(ℝ, SpaceTime2D) u := (w 0 : SpaceTime2D)
  let t₀ : TangentSpace 𝓘(ℝ, SpaceTime2D) u := eT
  let x₀ : TangentSpace 𝓘(ℝ, SpaceTime2D) u := eX
  let y₀ : TangentSpace 𝓘(ℝ, SpaceTime2D) u := eY
  have hlin : ψ.1 u ![z₀] =
      (w 0).1 * ψ.1 u ![eT] + (w 0).2.1 * ψ.1 u ![eX] + (w 0).2.2 * ψ.1 u ![eY] := by
    rw [hL₁ z₀, hL₁ t₀, hL₁ x₀, hL₁ y₀]
    have hz_sum : z₀ = (w 0).1 • t₀ + (w 0).2.1 • x₀ + (w 0).2.2 • y₀ :=
      spaceTime2D_eq_sum_basis (w 0 : SpaceTime2D)
    rw [hz_sum, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
  rw [hw]
  change (oneFormOfCoeffs U (fun u ↦ ψ.1 u ![eX]) (fun u ↦ ψ.1 u ![eY]) (fun u ↦ ψ.1 u ![eT])
    (eval_smoothForm_contMDiff ψ eX) (eval_smoothForm_contMDiff ψ eY)
    (eval_smoothForm_contMDiff ψ eT)).1 u ![z₀] = ψ.1 u ![z₀]
  rw [hlin]
  simp only [oneFormOfCoeffs, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, smulSmoothForm_apply, dxForm_apply, dyForm_apply,
    dtForm_apply, Matrix.cons_val_zero]
  ring

private lemma mextDeriv_oneFormOfCoeffs_coord {U : Opens SpaceTime2D} (mx my H : U → ℝ)
    (hmx : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ mx)
    (hmy : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ my)
    (hH : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ H)
    (u : U) (w₀ w₁ : TangentSpace 𝓘(ℝ, SpaceTime2D) u) :
    mextDeriv (oneFormOfCoeffs U mx my H hmx hmy hH).1 u ![w₀, w₁] =
      (dtPartOn mx u - dxPartOn H u) * (w₀.1 * w₁.2.1 - w₁.1 * w₀.2.1) +
      (dtPartOn my u - dyPartOn H u) * (w₀.1 * w₁.2.2 - w₁.1 * w₀.2.2) +
      (dxPartOn my u - dyPartOn mx u) * (w₀.2.1 * w₁.2.2 - w₁.2.1 * w₀.2.2) := by
  have heq : extendRoughFormByZero (oneFormOfCoeffs U mx my H hmx hmy hH).1 =ᶠ[𝓝 u.1]
      fun p : SpaceTime2D ↦
        extendByZeroFn mx p • dxCLM + extendByZeroFn my p • dyCLM +
          extendByZeroFn H p • dtCLM := by
    filter_upwards [U.isOpen.mem_nhds u.2] with p hp
    ext w
    rw [extendRoughFormByZero_of_mem _ hp]
    let u' : U := ⟨p, hp⟩
    let w' : Fin 1 → TangentSpace 𝓘(ℝ, SpaceTime2D) u' := w
    change (smulSmoothForm mx hmx (dxForm U) + smulSmoothForm my hmy (dyForm U) +
      smulSmoothForm H hH (dtForm U)).1 u' w' = _
    simp only [SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      smulSmoothForm_apply, dxForm_apply, dyForm_apply, dtForm_apply,
      extendByZeroFn_of_mem _ hp, dxCLM_apply, dyCLM_apply, dtCLM_apply]
    simp only [u', w']
  rw [mextDeriv_eq_extDeriv_extendRoughFormByZero, heq.extDeriv_eq]
  let v₀ : SpaceTime2D := w₀
  let v₁ : SpaceTime2D := w₁
  change (extDeriv (fun p : SpaceTime2D ↦
      extendByZeroFn mx p • dxCLM + extendByZeroFn my p • dyCLM +
        extendByZeroFn H p • dtCLM) u.1) ![v₀, v₁] =
    (dtPartOn mx u - dxPartOn H u) * (v₀.1 * v₁.2.1 - v₁.1 * v₀.2.1) +
    (dtPartOn my u - dyPartOn H u) * (v₀.1 * v₁.2.2 - v₁.1 * v₀.2.2) +
    (dxPartOn my u - dyPartOn mx u) * (v₀.2.1 * v₁.2.2 - v₁.2.1 * v₀.2.2)
  rw [extDeriv_apply_pair]
  have hfderiv (w : SpaceTime2D) :
      fderiv ℝ (fun p : SpaceTime2D ↦
        extendByZeroFn mx p • dxCLM + extendByZeroFn my p • dyCLM +
          extendByZeroFn H p • dtCLM) u.1 w =
      fderiv ℝ (extendByZeroFn mx) u.1 w • dxCLM +
        fderiv ℝ (extendByZeroFn my) u.1 w • dyCLM +
        fderiv ℝ (extendByZeroFn H) u.1 w • dtCLM := by
    have hdmx := ((contDiffAt_extendByZeroFn hmx u).differentiableAt (by simp)).hasFDerivAt
    have hdmy := ((contDiffAt_extendByZeroFn hmy u).differentiableAt (by simp)).hasFDerivAt
    have hdH := ((contDiffAt_extendByZeroFn hH u).differentiableAt (by simp)).hasFDerivAt
    have htot := ((hdmx.smul_const dxCLM).add (hdmy.smul_const dyCLM)).add (hdH.smul_const dtCLM)
    exact congrFun (congrArg DFunLike.coe htot.fderiv) w
  simp only [hfderiv, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, dxCLM_apply, dyCLM_apply, dtCLM_apply,
    fderiv_spaceTime2D_apply (extendByZeroFn mx) u.1,
    fderiv_spaceTime2D_apply (extendByZeroFn my) u.1,
    fderiv_spaceTime2D_apply (extendByZeroFn H) u.1,
    dtPartOn_apply, dxPartOn_apply, dyPartOn_apply, eT_eq, eX_eq, eY_eq]
  ring

private lemma mextDeriv_oneForm_eq_mextDeriv_oneFormOfCoeffs {U : Opens SpaceTime2D}
    (L : AffineLagrangian2D U) :
    mextDeriv L.oneForm.1 =
      mextDeriv (oneFormOfCoeffs U L.mx L.my L.H L.mx_smooth L.my_smooth L.H_smooth).1 := by
  funext u; ext w
  have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
  rw [hw, L.mextDeriv_oneForm, mextDeriv_oneFormOfCoeffs_coord, ← L.mu_def, ← L.wx_def, ← L.wy_def]
  simp only [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    smulSmoothForm_apply, SmoothForm.coe_wedge, RoughForm.wedge_apply_one_one, dtForm_apply,
    dxForm_apply, dyForm_apply, Matrix.cons_val_zero]

/-- Equivalence between $d\lambda = \mu\,i(\Gamma)\Omega$ and the linear PDE system `(\ref{myH})`
(`main.tex:418–426`). -/
theorem mextDeriv_oneForm_eq_betaGamma_iff {U : Opens SpaceTime2D} (mx my H : U → ℝ)
    (hmx : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ mx)
    (hmy : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ my)
    (hH : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ H)
    (X Y mu : U → ℝ) (hX : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ X)
    (hY : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ Y) :
    mextDeriv (oneFormOfCoeffs U mx my H hmx hmy hH).1 =
      (fun u ↦ mu u • RoughForm.interior (nonAutonomousField X Y hX hY).toSection
        (volumeForm3D U).1 u) ↔
    BetaGammaPDE U X Y mu mx my H := by
  constructor
  · intro heq u
    let eTu : TangentSpace 𝓘(ℝ, SpaceTime2D) u := eT
    let eXu : TangentSpace 𝓘(ℝ, SpaceTime2D) u := eX
    let eYu : TangentSpace 𝓘(ℝ, SpaceTime2D) u := eY
    have h01 := DFunLike.congr_fun (congrFun heq u) ![eTu, eXu]
    have h02 := DFunLike.congr_fun (congrFun heq u) ![eTu, eYu]
    have h12 := DFunLike.congr_fun (congrFun heq u) ![eXu, eYu]
    rw [mextDeriv_oneFormOfCoeffs_coord] at h01 h02 h12
    simp only [eTu, eXu, eYu, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      interior_volumeForm3D_apply, nonAutonomousField, eT_eq, eX_eq, eY_eq] at h01 h02 h12
    norm_num at h01 h02 h12
    simp only [dtPartOn_apply, dxPartOn_apply, dyPartOn_apply]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · intro hpde
    funext u; ext w
    have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
    rw [hw, mextDeriv_oneFormOfCoeffs_coord]
    obtain ⟨h1, h2, h3⟩ := hpde u
    rw [h1, h2, h3]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, interior_volumeForm3D_apply,
      nonAutonomousField, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- When $\mu \neq 0$, a solution $(m_x, m_y, H)$ of `BetaGammaPDE` satisfies the normal-form ODEs
$\dot{x} = X$, $\dot{y} = Y$ and the Euler–Lagrange equations `L.EulerLagrangeEqAt u (X u) (Y u)`
for `L : AffineLagrangian2D U`. -/
theorem eulerLagrangeEqAt_of_betaGammaPDE {U : Opens SpaceTime2D} (L : AffineLagrangian2D U)
    (X Y mu : U → ℝ) (hpde : BetaGammaPDE U X Y mu L.mx L.my L.H) (hne : ∀ u : U, mu u ≠ 0) :
    (∀ u : U, dxPartOn L.my u - dyPartOn L.mx u ≠ 0) ∧
    (∀ u : U,
      X u = -(dtPartOn L.my u - dyPartOn L.H u) / (dxPartOn L.my u - dyPartOn L.mx u) ∧
      Y u = (dtPartOn L.mx u - dxPartOn L.H u) / (dxPartOn L.my u - dyPartOn L.mx u)) ∧
    (∀ u : U, L.EulerLagrangeEqAt u (X u) (Y u)) := by
  refine ⟨fun u ↦ (hpde u).1 ▸ hne u, fun u ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hpde u
    have hmuu := hne u
    refine ⟨?_, ?_⟩
    · rw [h1, h3]; field_simp [hmuu]
    · rw [h1, h2]; field_simp [hmuu]
  · let t₀ : ℝ := u.1.1
    let x : ℝ → ℝ := fun s ↦ u.1.2.1 + X u * (s - t₀)
    let y : ℝ → ℝ := fun s ↦ u.1.2.2 + Y u * (s - t₀)
    have hx_deriv : HasDerivAt x (X u) t₀ := by
      simpa [x] using ((hasDerivAt_id t₀).sub_const t₀).const_mul (X u) |>.const_add u.1.2.1
    have hy_deriv : HasDerivAt y (Y u) t₀ := by
      simpa [y] using ((hasDerivAt_id t₀).sub_const t₀).const_mul (Y u) |>.const_add u.1.2.2
    have hx_eq : deriv x t₀ = X u := hx_deriv.deriv
    have hy_eq : deriv y t₀ = Y u := hy_deriv.deriv
    have hu_eq : (t₀, x t₀, y t₀) = u.1 := by simp [t₀, x, y]
    have hu_mem : (t₀, x t₀, y t₀) ∈ U := hu_eq ▸ u.2
    have hsub : (⟨(t₀, x t₀, y t₀), hu_mem⟩ : U) = u := Subtype.ext hu_eq
    have hγ : HasDerivAt (fun s : ℝ ↦ ((s, x s, y s) : SpaceTime2D)) (1, X u, Y u) t₀ :=
      (hasDerivAt_id t₀).prodMk (hx_deriv.prodMk hy_deriv)
    have hmx_tot : deriv (fun s ↦ extendByZeroFn L.mx (s, x s, y s)) t₀ =
        dtPartOn L.mx u + dxPartOn L.mx u * X u + dyPartOn L.mx u * Y u := by
      have hd := (hu_eq.symm ▸ ((contDiffAt_extendByZeroFn L.mx_smooth u).differentiableAt
        (by simp)).hasFDerivAt).comp_hasDerivAt t₀ hγ
      change deriv (extendByZeroFn L.mx ∘ fun s ↦ (s, x s, y s)) t₀ = _
      rw [hd.deriv, hu_eq, fderiv_spaceTime2D_apply]
      simp only [dtPartOn_apply, dxPartOn_apply, dyPartOn_apply, dtPart_apply, dxPart_apply,
        dyPart_apply]
      ring
    have hmy_tot : deriv (fun s ↦ extendByZeroFn L.my (s, x s, y s)) t₀ =
        dtPartOn L.my u + dxPartOn L.my u * X u + dyPartOn L.my u * Y u := by
      have hd := (hu_eq.symm ▸ ((contDiffAt_extendByZeroFn L.my_smooth u).differentiableAt
        (by simp)).hasFDerivAt).comp_hasDerivAt t₀ hγ
      change deriv (extendByZeroFn L.my ∘ fun s ↦ (s, x s, y s)) t₀ = _
      rw [hd.deriv, hu_eq, fderiv_spaceTime2D_apply]
      simp only [dtPartOn_apply, dxPartOn_apply, dyPartOn_apply, dtPart_apply, dxPart_apply,
        dyPart_apply]
      ring
    have hiff := L.variational_eulerLagrange_iff x y t₀ (hx_eq ▸ hx_deriv) (hy_eq ▸ hy_deriv) hu_mem
    rw [hx_eq, hy_eq, hsub, hmx_tot, hmy_tot] at hiff
    dsimp only at hiff
    refine hiff.mp ?_
    obtain ⟨h1, h2, h3⟩ := hpde u
    have ha : dxPartOn L.my u * Y u - dyPartOn L.mx u * Y u = mu u * Y u := by
      rw [← sub_mul, h1]
    have hb : dxPartOn L.my u * X u - dyPartOn L.mx u * X u = mu u * X u := by
      rw [← sub_mul, h1]
    constructor <;> linarith

/-- Theorem 1 (forward direction, `main.tex:389–394`): if a regular affine Lagrangian $L$ on `U`
has dynamical field $\Gamma = \partial_t + X\partial_x + Y\partial_y$, then its regularity
factor $\mu = \partial_x m_y - \partial_y m_x$ is a Jacobi multiplier for $\Gamma$ with
$d\lambda = \mu\,i(\Gamma)\Omega$. -/
theorem exists_jacobiMultiplier_of_affineLagrangian {U : Opens SpaceTime2D}
    (L : AffineLagrangian2D U) (hreg : L.IsRegular)
    (X Y : U → ℝ) (hX : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ X)
    (hY : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ Y)
    (hdyn : L.dynamicalField hreg = nonAutonomousField X Y hX hY) :
    IsJacobiMultiplier (nonAutonomousField X Y hX hY) L.mu ∧
      mextDeriv L.oneForm.1 =
        fun u ↦ L.mu u • RoughForm.interior (nonAutonomousField X Y hX hY).toSection
          (volumeForm3D U).1 u := by
  have heq : (fun u ↦ L.mu u • RoughForm.interior (nonAutonomousField X Y hX hY).toSection
      (volumeForm3D U).1 u) = mextDeriv L.oneForm.1 := by
    rw [← hdyn]
    exact L.mu_smul_interior_volumeForm3D hreg
  refine ⟨⟨L.mu_smooth, L.isRegular_def.mp hreg, ?_⟩, heq.symm⟩
  rw [heq, SmoothForm.mextDeriv_mextDeriv]

private lemma exists_smoothForm_one_of_mextDeriv_eq_zero_of_starConvex {U : Opens SpaceTime2D}
    {p₀ : SpaceTime2D} (hp₀ : p₀ ∈ U) (hstar : StarConvex ℝ p₀ (U : Set SpaceTime2D))
    (β : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 2) (hβ : mextDeriv β.1 = 0) :
    ∃ ψ : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 1, mextDeriv ψ.1 = β.1 := by
  have _ := hp₀
  have hclosed : ∀ y ∈ (U : Set SpaceTime2D), extDeriv (extendRoughFormByZero β.1) y = 0 := by
    intro y hy
    rw [← mextDeriv_eq_extDeriv_extendRoughFormByZero β.1 ⟨y, hy⟩, hβ]
    rfl
  obtain ⟨α, hα, _, hdα⟩ := hstar.exists_contDiffOn_forall_extDeriv_eq U.isOpen
    (le_top : (1 : ℕ∞) ≤ ⊤) (contDiffOn_extendRoughFormByZero β) hclosed
  refine ⟨smoothFormOfContDiffOn α hα, ?_⟩
  funext u
  rw [mextDeriv_smoothFormOfContDiffOn, hdα u.1 u.2, extendRoughFormByZero_of_mem _ u.2]

private lemma exists_smoothFn_of_mextDeriv_eq_zero_of_starConvex {U : Opens SpaceTime2D}
    {p₀ : SpaceTime2D} (hp₀ : p₀ ∈ U) (hstar : StarConvex ℝ p₀ (U : Set SpaceTime2D))
    (η : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 1) (hη : mextDeriv η.1 = 0) :
    ∃ (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f), dSmoothFn f hf = η := by
  have _ := hp₀
  have hclosed : ∀ y ∈ (U : Set SpaceTime2D), extDeriv (extendRoughFormByZero η.1) y = 0 := by
    intro y hy
    rw [← mextDeriv_eq_extDeriv_extendRoughFormByZero η.1 ⟨y, hy⟩, hη]
    rfl
  obtain ⟨α, hα, _, hdα⟩ := hstar.exists_contDiffOn_forall_extDeriv_eq U.isOpen
    (le_top : (1 : ℕ∞) ≤ ⊤) (contDiffOn_extendRoughFormByZero η) hclosed
  let f : U → ℝ := fun u ↦ α u.1 ![]
  have hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f := by
    intro u
    have h1 : ContDiffAt ℝ ∞ (fun p : SpaceTime2D ↦ α p ![]) u.1 :=
      ((ContinuousAlternatingMap.apply ℝ SpaceTime2D ℝ (![] : Fin 0 →
        SpaceTime2D)).contDiff.contDiffAt
        ).comp u.1 (hα.contDiffAt (U.isOpen.mem_nhds u.2))
    exact h1.contMDiffAt.comp u (contMDiff_subtype_val (U := U) u)
  refine ⟨f, hf, ?_⟩
  ext u v
  let w₀ : SpaceTime2D := v 0
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv]
  have heq : extendByZeroFn f =ᶠ[𝓝 u.1] fun p : SpaceTime2D ↦ α p ![] := by
    filter_upwards [U.isOpen.mem_nhds u.2] with p hp
    rw [extendByZeroFn_of_mem _ hp]
  have hdiff : DifferentiableAt ℝ α u.1 :=
    (hα.contDiffAt (U.isOpen.mem_nhds u.2)).differentiableAt (by simp)
  have h1 : (dSmoothFn f hf).1 u ![v 0] = fderiv ℝ (fun p : SpaceTime2D ↦ α p ![]) u.1 w₀ := by
    simp only [dSmoothFn_apply, dtPartOn_apply, dxPartOn_apply, dyPartOn_apply, heq.fderiv_eq,
      fderiv_spaceTime2D_apply (fun p : SpaceTime2D ↦ α p ![]) u.1 w₀,
      dtPart_apply, dxPart_apply, dyPart_apply, w₀]
    rfl
  have h2 : extDeriv α u.1 ![w₀] = fderiv ℝ (fun p : SpaceTime2D ↦ α p ![]) u.1 w₀ := by
    rw [extDeriv_apply hdiff, Fin.sum_univ_one]
    have hrem : (fun x : SpaceTime2D ↦ (α x) (Fin.removeNth (0 : Fin 1) ![w₀])) =
        fun p : SpaceTime2D ↦ α p ![] := by
      funext x; congr 1
    rw [hrem]
    simp
  rw [h1, ← h2, hdα u.1 u.2, extendRoughFormByZero_of_mem _ u.2]
  rfl

/-- Theorem 1 (global converse on star-convex open domains, `main.tex:389–396`): if $\mu$ is a
Jacobi multiplier for $\Gamma = \partial_t + X\partial_x + Y\partial_y$ on a star-convex open
subset $U \subseteq \mathbb{R}\times\mathbb{R}^2$, then there exists a global regular affine
Lagrangian $L$ on $U$ with dynamical field $\Gamma$, regularity factor $\mu$, and
$d\lambda = \mu\,i(\Gamma)\Omega$. -/
theorem exists_affineLagrangian_of_jacobiMultiplier_of_starConvex {U : Opens SpaceTime2D}
    {p₀ : SpaceTime2D} (hp₀ : p₀ ∈ U) (hstar : StarConvex ℝ p₀ (U : Set SpaceTime2D))
    (X Y : U → ℝ) (hX : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ X)
    (hY : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ Y) (mu : U → ℝ)
    (hmu : IsJacobiMultiplier (nonAutonomousField X Y hX hY) mu) :
    ∃ (L : AffineLagrangian2D U) (hreg : L.IsRegular),
      L.dynamicalField hreg = nonAutonomousField X Y hX hY ∧
      L.mu = mu ∧
      mextDeriv L.oneForm.1 =
        fun u ↦ mu u • RoughForm.interior (nonAutonomousField X Y hX hY).toSection
          (volumeForm3D U).1 u := by
  let Γ := nonAutonomousField X Y hX hY
  let α : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 2 :=
    ⟨RoughForm.interior Γ.toSection (volumeForm3D U).1,
      ((volumeForm3D U).isSmoothForm.interior Γ.contMDiff_section_iff).mem_smoothBundleForms⟩
  let β : SmoothForm 𝓘(ℝ, SpaceTime2D) U ℝ 2 := smulSmoothForm mu hmu.smooth α
  have hβ1 : β.1 = fun u ↦ mu u • RoughForm.interior Γ.toSection (volumeForm3D U).1 u := by
    funext u; ext w
    simp [β, α, smulSmoothForm_apply]
  obtain ⟨ψ, hdψ⟩ := exists_smoothForm_one_of_mextDeriv_eq_zero_of_starConvex hp₀ hstar β
    (hβ1 ▸ hmu.closed)
  let L : AffineLagrangian2D U := {
    mx := fun u ↦ ψ.1 u ![eX]
    my := fun u ↦ ψ.1 u ![eY]
    H := fun u ↦ ψ.1 u ![eT]
    mx_smooth := eval_smoothForm_contMDiff ψ eX
    my_smooth := eval_smoothForm_contMDiff ψ eY
    H_smooth := eval_smoothForm_contMDiff ψ eT
  }
  have hdL : mextDeriv L.oneForm.1 =
      fun u ↦ mu u • RoughForm.interior (nonAutonomousField X Y hX hY).toSection
        (volumeForm3D U).1 u := by
    rw [mextDeriv_oneForm_eq_mextDeriv_oneFormOfCoeffs L]
    have h1f : oneFormOfCoeffs U L.mx L.my L.H L.mx_smooth L.my_smooth L.H_smooth = ψ :=
      smoothForm_one_eq_oneFormOfCoeffs ψ
    rw [h1f, hdψ, hβ1]
  have hpde := (mextDeriv_oneForm_eq_betaGamma_iff L.mx L.my L.H L.mx_smooth L.my_smooth L.H_smooth
    X Y mu hX hY).mp (mextDeriv_oneForm_eq_mextDeriv_oneFormOfCoeffs L ▸ hdL)
  have hmu_eq : L.mu = mu := funext fun u ↦ (L.mu_def u).trans (hpde u).1
  have hreg : L.IsRegular := L.isRegular_def.mpr fun u ↦ (hmu_eq ▸ hmu.nonvanishing) u
  obtain ⟨_, hxy, _⟩ := eulerLagrangeEqAt_of_betaGammaPDE L X Y mu hpde hmu.nonvanishing
  have hdyn : L.dynamicalField hreg = nonAutonomousField X Y hX hY :=
    vectorField3D_ext (fun u ↦ L.dynamicalField_vt hreg u)
      (fun u ↦ by
        rw [L.dynamicalField_vx, L.wy_def, L.mu_def]
        exact (hxy u).1.symm)
      (fun u ↦ by
        rw [L.dynamicalField_vy, L.wx_def, L.mu_def]
        exact (hxy u).2.symm)
  exact ⟨L, hreg, hdyn, hmu_eq, hdL⟩

/-- Theorem 1 (local converse, `main.tex:389–396`): if $\mu$ is a Jacobi multiplier for
$\Gamma = \partial_t + X\partial_x + Y\partial_y$ on `U`, then around every point $u_0 \in U$
there exist an open neighborhood $V \subseteq U$ and an affine Lagrangian $L$ on $V$ solving
`BetaGammaPDE` with factor $\mu|_V$, satisfying $d\lambda = \mu|_V\,i(\Gamma|_V)\Omega$ and the
Euler–Lagrange equations `L.EulerLagrangeEqAt v (X v) (Y v)` everywhere on $V$. -/
theorem exists_local_affineLagrangian_of_jacobiMultiplier {U : Opens SpaceTime2D}
    (X Y : U → ℝ) (hX : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ X)
    (hY : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ Y) (mu : U → ℝ)
    (hmu : IsJacobiMultiplier (nonAutonomousField X Y hX hY) mu) (u₀ : U) :
    ∃ (V : Opens SpaceTime2D) (hVU : V ≤ U), u₀.1 ∈ V ∧
      ∃ L : AffineLagrangian2D V,
        let ι : V → U := fun v ↦ ⟨v.1, hVU v.2⟩
        have hι : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, SpaceTime2D) ∞ ι := by
          intro v
          rw [contMDiffAt_iff]
          refine ⟨(continuousAt_subtype_val (x := v)).codRestrict (fun v : V ↦ hVU v.2), ?_⟩
          exact (contMDiffAt_iff.mp (contMDiff_subtype_val (U := V) v)).2
        BetaGammaPDE V (X ∘ ι) (Y ∘ ι) (mu ∘ ι) L.mx L.my L.H ∧
        (∀ v : V, dxPartOn L.my v - dyPartOn L.mx v ≠ 0) ∧
        mextDeriv (oneFormOfCoeffs V L.mx L.my L.H L.mx_smooth L.my_smooth L.H_smooth).1 =
          (fun v : V ↦ mu (ι v) • RoughForm.interior
            (nonAutonomousField (X ∘ ι) (Y ∘ ι) (hX.comp hι) (hY.comp hι)).toSection
            (volumeForm3D V).1 v) ∧
        (∀ v : V, L.EulerLagrangeEqAt v (X (ι v)) (Y (ι v))) := by
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp U.isOpen u₀.1 u₀.2
  let V : Opens SpaceTime2D := ⟨Metric.ball u₀.1 r, Metric.isOpen_ball⟩
  have hVU : V ≤ U := hr_sub
  have hu₀V : u₀.1 ∈ V := Metric.mem_ball_self hr
  let ι : V → U := fun v ↦ ⟨v.1, hVU v.2⟩
  have hι : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, SpaceTime2D) ∞ ι := by
    intro v
    rw [contMDiffAt_iff]
    refine ⟨(continuousAt_subtype_val (x := v)).codRestrict (fun v : V ↦ hVU v.2), ?_⟩
    exact (contMDiffAt_iff.mp (contMDiff_subtype_val (U := V) v)).2
  have hmuV : IsJacobiMultiplier
      (nonAutonomousField (X ∘ ι) (Y ∘ ι) (hX.comp hι) (hY.comp hι)) (mu ∘ ι) := by
    refine ⟨hmu.smooth.comp hι, fun v ↦ hmu.nonvanishing (ι v), ?_⟩
    funext v
    rw [mextDeriv_eq_extDeriv_extendRoughFormByZero]
    have heq : extendRoughFormByZero (fun w : V ↦ (mu ∘ ι) w •
          RoughForm.interior
            (nonAutonomousField (X ∘ ι) (Y ∘ ι) (hX.comp hι) (hY.comp hι)).toSection
            (volumeForm3D V).1 w) =ᶠ[𝓝 v.1]
        extendRoughFormByZero (fun u : U ↦ mu u •
          RoughForm.interior (nonAutonomousField X Y hX hY).toSection (volumeForm3D U).1 u) := by
      filter_upwards [V.isOpen.mem_nhds v.2] with p hp
      rw [extendRoughFormByZero_of_mem _ hp, extendRoughFormByZero_of_mem _ (hVU hp)]
      ext w
      have hw : w = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
      rw [hw]
      change (mu ⟨p, hVU hp⟩ •
          RoughForm.interior
            (nonAutonomousField (X ∘ ι) (Y ∘ ι) (hX.comp hι) (hY.comp hι)).toSection
            (volumeForm3D V).1 ⟨p, hp⟩) ![w 0, w 1] =
        (mu ⟨p, hVU hp⟩ •
          RoughForm.interior (nonAutonomousField X Y hX hY).toSection
            (volumeForm3D U).1 ⟨p, hVU hp⟩) ![w 0, w 1]
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, interior_volumeForm3D_apply,
        nonAutonomousField, Function.comp_apply]
      rfl
    rw [heq.extDeriv_eq, ← mextDeriv_eq_extDeriv_extendRoughFormByZero _ (ι v), hmu.closed]
    rfl
  obtain ⟨L, _, _, _, hdL⟩ := exists_affineLagrangian_of_jacobiMultiplier_of_starConvex hu₀V
    ((convex_ball u₀.1 r).starConvex hu₀V) (X ∘ ι) (Y ∘ ι) (hX.comp hι) (hY.comp hι)
    (mu ∘ ι) hmuV
  have hL_deriv : mextDeriv (oneFormOfCoeffs V L.mx L.my L.H L.mx_smooth L.my_smooth L.H_smooth).1 =
      fun v : V ↦ mu (ι v) • RoughForm.interior
        (nonAutonomousField (X ∘ ι) (Y ∘ ι) (hX.comp hι) (hY.comp hι)).toSection
        (volumeForm3D V).1 v := by
    rw [← mextDeriv_oneForm_eq_mextDeriv_oneFormOfCoeffs L, hdL]
    rfl
  have hpde := (mextDeriv_oneForm_eq_betaGamma_iff L.mx L.my L.H L.mx_smooth L.my_smooth L.H_smooth
    (X ∘ ι) (Y ∘ ι) (mu ∘ ι) (hX.comp hι) (hY.comp hι)).mp hL_deriv
  obtain ⟨hneV, _, helV⟩ := eulerLagrangeEqAt_of_betaGammaPDE L (X ∘ ι) (Y ∘ ι) (mu ∘ ι) hpde
    fun v ↦ hmu.nonvanishing (ι v)
  exact ⟨V, hVU, hu₀V, L, hpde, hneV, hL_deriv, helV⟩

/-- Theorem 1 (`main.tex:389–396`) on star-convex open domains: on a star-convex open subset
$U \subseteq \mathbb{R}\times\mathbb{R}^2$, a regular affine-in-velocities Lagrangian $L$ with
dynamical vector field $\Gamma = \partial_t + X\partial_x + Y\partial_y$ exists if and only if
$\Gamma$ admits a Jacobi multiplier $\mu$ on $U$, in which case $d\lambda =
  \mu\,i(\Gamma)\Omega$. -/
theorem exists_affineLagrangian_iff_exists_jacobiMultiplier_of_starConvex {U : Opens SpaceTime2D}
    {p₀ : SpaceTime2D} (hp₀ : p₀ ∈ U) (hstar : StarConvex ℝ p₀ (U : Set SpaceTime2D))
    (X Y : U → ℝ) (hX : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ X)
    (hY : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ Y) :
    (∃ (L : AffineLagrangian2D U) (hreg : L.IsRegular),
      L.dynamicalField hreg = nonAutonomousField X Y hX hY ∧
      mextDeriv L.oneForm.1 =
        fun u ↦ L.mu u • RoughForm.interior (nonAutonomousField X Y hX hY).toSection
          (volumeForm3D U).1 u) ↔
    (∃ mu : U → ℝ, IsJacobiMultiplier (nonAutonomousField X Y hX hY) mu) := by
  constructor
  · rintro ⟨L, hreg, hdyn, _⟩
    exact ⟨L.mu, (exists_jacobiMultiplier_of_affineLagrangian L hreg X Y hX hY hdyn).1⟩
  · rintro ⟨mu, hmu⟩
    obtain ⟨L, hreg, hdyn, hmu_eq, hd⟩ :=
      exists_affineLagrangian_of_jacobiMultiplier_of_starConvex hp₀ hstar X Y hX hY mu hmu
    exact ⟨L, hreg, hdyn, hmu_eq ▸ hd⟩

/-- Theorem 1 on $\mathbb{R} \times \mathbb{R}^2$ (`main.tex:389–392`): given a smooth
non-autonomous first-order vector field $\Gamma = \partial_t + X\partial_x + Y\partial_y$ on
$\mathbb{R} \times \mathbb{R}^2$, there exists a regular affine-in-velocities Lagrangian $L$
with dynamical field $\Gamma$ if and only if $\Gamma$ admits a Jacobi multiplier $\mu$ with
respect to $\Omega = dt \wedge dx \wedge dy$, in which case $d\lambda = \mu\,i(\Gamma)\Omega$. -/
theorem exists_affineLagrangian_iff_exists_jacobiMultiplier
    (X Y : (⊤ : Opens SpaceTime2D) → ℝ)
    (hX : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ X)
    (hY : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ Y) :
    (∃ (L : AffineLagrangian2D (⊤ : Opens SpaceTime2D)) (hreg : L.IsRegular),
      L.dynamicalField hreg = nonAutonomousField X Y hX hY ∧
      mextDeriv L.oneForm.1 =
        fun u ↦ L.mu u • RoughForm.interior (nonAutonomousField X Y hX hY).toSection
          (volumeForm3D (⊤ : Opens SpaceTime2D)).1 u) ↔
    (∃ mu : (⊤ : Opens SpaceTime2D) → ℝ,
      IsJacobiMultiplier (nonAutonomousField X Y hX hY) mu) :=
  exists_affineLagrangian_iff_exists_jacobiMultiplier_of_starConvex
    (p₀ := (0, 0, 0)) trivial (starConvex_univ _) X Y hX hY

/-- Global gauge equivalence on star-convex open domains (`main.tex:399–401, 431`): if two
affine Lagrangians $L, L'$ on a star-convex open subset $U \subseteq \mathbb{R}\times\mathbb{R}^2$
satisfy $d\lambda' = d\lambda$, then $\lambda' = \lambda + df$ for a smooth function
$f \in C^\infty(U)$, so $L'$ is obtained from $L$ by a gauge transformation. -/
theorem exists_gaugeTransform_of_eq_mextDeriv_of_starConvex {U : Opens SpaceTime2D}
    {p₀ : SpaceTime2D} (hp₀ : p₀ ∈ U) (hstar : StarConvex ℝ p₀ (U : Set SpaceTime2D))
    (L L' : AffineLagrangian2D U) (hd : mextDeriv L'.oneForm.1 = mextDeriv L.oneForm.1) :
    ∃ (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f),
      L'.oneForm = L.oneForm + dSmoothFn f hf ∧
      (∀ u, L'.mx u = L.mx u + dxPartOn f u) ∧
      (∀ u, L'.my u = L.my u + dyPartOn f u) ∧
      (∀ u, L'.H u = L.H u + dtPartOn f u) := by
  have hclosed : mextDeriv (L'.oneForm - L.oneForm).1 = 0 := by
    rw [← mextDerivₗ_apply 𝓘(ℝ, SpaceTime2D) 1 (L'.oneForm - L.oneForm), map_sub,
      sub_eq_add_neg, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm,
      mextDerivₗ_apply, mextDerivₗ_apply, hd, add_neg_cancel]
  obtain ⟨f, hf, hdiff⟩ := exists_smoothFn_of_mextDeriv_eq_zero_of_starConvex hp₀ hstar
    (L'.oneForm - L.oneForm) hclosed
  have h1f : L'.oneForm = L.oneForm + dSmoothFn f hf :=
    (sub_eq_iff_eq_add.mp hdiff.symm).trans (add_comm _ _)
  obtain ⟨hmx, hmy, hH⟩ := coeffs_eq_of_oneForm_eq_gaugeTransform L L' f hf h1f
  exact ⟨f, hf, h1f, hmx, hmy, hH⟩

/-- Non-uniqueness up to non-constant first integrals (`main.tex:399–405`): if two regular affine
Lagrangians $L$ and $L'$ on `U` share the same dynamical field $\Gamma = \partial_t + X\partial_x +
Y\partial_y$ and have $\mu' = f\,\mu$, then $f$ is a first integral of $\Gamma$, $d\lambda' =
f\,d\lambda$, and when $df \neq 0$ the Lagrangians are not gauge-equivalent ($d\lambda' \neq
d\lambda$). -/
theorem non_gauge_equivalent_of_nonconstant_firstIntegral {U : Opens SpaceTime2D}
    (L L' : AffineLagrangian2D U) (hreg : L.IsRegular) (hreg' : L'.IsRegular)
    (X Y : U → ℝ) (hX : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ X)
    (hY : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ Y)
    (hdyn : L.dynamicalField hreg = nonAutonomousField X Y hX hY)
    (hdyn' : L'.dynamicalField hreg' = nonAutonomousField X Y hX hY)
    (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ f)
    (hmu_rel : L'.mu = fun u ↦ f u * L.mu u) :
    (∀ u : U, (nonAutonomousField X Y hX hY).applyFn f u = 0) ∧
    (mextDeriv L'.oneForm.1 = fun u ↦ f u • mextDeriv L.oneForm.1 u) ∧
    (dSmoothFn f hf ≠ 0 →
      mextDeriv L'.oneForm.1 ≠ mextDeriv L.oneForm.1 ∧
      ¬ ∃ (g : U → ℝ) (hg : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ g),
        L'.oneForm = L.oneForm + dSmoothFn g hg) := by
  have hne : ∀ u : U, L.mu u ≠ 0 := L.isRegular_def.mp hreg
  have hne' : ∀ u : U, L'.mu u ≠ 0 := L'.isRegular_def.mp hreg'
  obtain ⟨hjm, hdl⟩ := exists_jacobiMultiplier_of_affineLagrangian L hreg X Y hX hY hdyn
  obtain ⟨hjm', hdl'⟩ := exists_jacobiMultiplier_of_affineLagrangian L' hreg' X Y hX hY hdyn'
  have hfne : ∀ u : U, f u ≠ 0 := by
    intro u hfu
    have h0 := hne' u
    rw [hmu_rel] at h0
    dsimp only at h0
    rw [hfu, zero_mul] at h0
    exact h0 rfl
  have hjm'_rw : IsJacobiMultiplier (nonAutonomousField X Y hX hY) (fun u ↦ f u * L.mu u) := by
    rwa [← hmu_rel]
  have hfi : ∀ u : U, (nonAutonomousField X Y hX hY).applyFn f u = 0 :=
    ((isJacobiMultiplier_mul_iff (nonAutonomousField X Y hX hY) hjm f hf hfne).1).mp hjm'_rw
  have hdl_rel : mextDeriv L'.oneForm.1 = fun u ↦ f u • mextDeriv L.oneForm.1 u := by
    rw [hdl', hdl, hmu_rel]
    funext u; rw [mul_smul]
  refine ⟨hfi, hdl_rel, fun hdf ↦ ?_⟩
  have hne_one : ∃ u : U, f u ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hdf
    ext u v
    have heq : extendByZeroFn f =ᶠ[𝓝 u.1] fun _ : SpaceTime2D ↦ (1 : ℝ) := by
      filter_upwards [U.isOpen.mem_nhds u.2] with p hp
      rw [extendByZeroFn_of_mem _ hp, hall ⟨p, hp⟩]
    simp [dSmoothFn_apply, dtPartOn_apply, dxPartOn_apply, dyPartOn_apply, heq.fderiv_eq]
  obtain ⟨u, hfu⟩ := hne_one
  have hdl_ne : mextDeriv L'.oneForm.1 ≠ mextDeriv L.oneForm.1 := by
    intro heq
    have hev := DFunLike.congr_fun (congrFun heq u) ![eX, eY]
    rw [hdl_rel, hdl] at hev
    change f u * (L.mu u * RoughForm.interior (nonAutonomousField X Y hX hY).toSection
        (volumeForm3D U).1 u ![eX, eY]) =
      L.mu u * RoughForm.interior (nonAutonomousField X Y hX hY).toSection
        (volumeForm3D U).1 u ![eX, eY] at hev
    simp only [interior_volumeForm3D_apply, nonAutonomousField, eX_eq, eY_eq] at hev
    norm_num at hev
    exact hfu (mul_right_cancel₀ (hne u) (hev.trans (one_mul (L.mu u)).symm))
  refine ⟨hdl_ne, ?_⟩
  rintro ⟨g, hg, hgauge⟩
  apply hdl_ne
  have hinv := (L.gaugeTransform_invariance g hg).2.2.2.2.2
  have h1f : (L.gaugeTransform g hg).oneForm = L'.oneForm := by
    rw [(L.gaugeTransform_invariance g hg).1, hgauge]
  rw [← h1f, hinv]

/-! ### Unconditional Non-Vacuity Witness -/

/-- Smoothness of the damped harmonic oscillator force $F(t,x,v) = -\omega^2 x - 2bv$. -/
lemma dampedOscillatorForce_smooth (b omega : ℝ) :
    ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞
      (fun u : (⊤ : Opens SpaceTime2D) ↦ -omega ^ 2 * u.1.2.1 - 2 * b * u.1.2.2) := by
  have hx : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u : (⊤ : Opens SpaceTime2D) ↦ u.1.2.1) :=
    contDiff_snd.fst.contMDiff.comp (contMDiff_subtype_val (U := ⊤))
  have hy : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ (fun u : (⊤ : Opens SpaceTime2D) ↦ u.1.2.2) :=
    contDiff_snd.snd.contMDiff.comp (contMDiff_subtype_val (U := ⊤))
  exact (contMDiff_const.mul hx).sub (contMDiff_const.mul hy)

/-- Unconditional non-vacuity witness on $\mathbb{R} \times \mathbb{R}^2$: the damped harmonic
oscillator Lagrangian `dampedOscillatorLagrangian b omega` has regularity factor
$\mu(t,x,v) = e^{2bt}$ (non-constant whenever $b \neq 0$), its dynamical vector field is the
damped oscillator SODE field $\Gamma = \partial_t + v\,\partial_x + (-\omega^2 x -
2bv)\,\partial_v$,
and $\mu(t,x,v) = e^{2bt}$ is a Jacobi multiplier for $\Gamma$ witnessing global Theorem 1. -/
theorem dampedOscillator_isJacobiMultiplier_witness (b omega : ℝ) :
    let U := (⊤ : Opens SpaceTime2D)
    let L := dampedOscillatorLagrangian b omega
    let hreg := dampedOscillatorLagrangian_isRegular b omega
    let F : U → ℝ := fun u ↦ -omega ^ 2 * u.1.2.1 - 2 * b * u.1.2.2
    let hF := dampedOscillatorForce_smooth b omega
    let mu : U → ℝ := fun u ↦ Real.exp (2 * b * u.1.1)
    L.mu = mu ∧
    L.dynamicalField hreg = sodeVectorField F hF ∧
    IsJacobiMultiplier (sodeVectorField F hF) mu ∧
    (b ≠ 0 → mu ⟨(1, 0, 0), trivial⟩ ≠ mu ⟨(0, 0, 0), trivial⟩) := by
  let U := (⊤ : Opens SpaceTime2D)
  let L := dampedOscillatorLagrangian b omega
  let hreg := dampedOscillatorLagrangian_isRegular b omega
  let F : U → ℝ := fun u ↦ -omega ^ 2 * u.1.2.1 - 2 * b * u.1.2.2
  let hF := dampedOscillatorForce_smooth b omega
  let mu : U → ℝ := fun u ↦ Real.exp (2 * b * u.1.1)
  let tCLM : SpaceTime2D →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let xCLM : SpaceTime2D →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let vCLM : SpaceTime2D →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hmx_hd (u : U) :=
    (((tCLM.hasFDerivAt (x := u.1)).const_mul (2 * b)).exp.neg).mul (vCLM.hasFDerivAt (x := u.1))
  have hH_hd (u : U) :=
    (((tCLM.hasFDerivAt (x := u.1)).const_mul (2 * b)).exp).mul
      ((((vCLM.hasFDerivAt (x := u.1)).pow 2).add
        (((xCLM.hasFDerivAt (x := u.1)).pow 2).const_mul (omega ^ 2))).mul_const ((2 : ℝ)⁻¹))
  have hmu_eq (u : U) : L.mu u = mu u := by
    rw [L.mu_def,
      dxPartOn_eq_of_hasFDerivAt (G := fun _ ↦ (0 : ℝ))
        (fun p hp ↦ dampedOscillatorLagrangian_my b omega ⟨p, hp⟩)
        (hasFDerivAt_const (0 : ℝ) u.1),
      dyPartOn_eq_of_hasFDerivAt (G := fun p : SpaceTime2D ↦ -Real.exp (2 * b * p.1) * p.2.2)
        (fun p hp ↦ dampedOscillatorLagrangian_mx b omega ⟨p, hp⟩) (hmx_hd u)]
    simp [mu, tCLM, vCLM, eX_eq, eY_eq]
  have hwx_eq (u : U) : L.wx u = mu u * F u := by
    rw [L.wx_def,
      dtPartOn_eq_of_hasFDerivAt (G := fun p : SpaceTime2D ↦ -Real.exp (2 * b * p.1) * p.2.2)
        (fun p hp ↦ dampedOscillatorLagrangian_mx b omega ⟨p, hp⟩) (hmx_hd u),
      dxPartOn_eq_of_hasFDerivAt
        (G := fun p : SpaceTime2D ↦
          Real.exp (2 * b * p.1) * ((p.2.2 ^ 2 + omega ^ 2 * p.2.1 ^ 2) * (2 : ℝ)⁻¹))
        (fun p hp ↦ by rw [dampedOscillatorLagrangian_H b omega ⟨p, hp⟩, div_eq_mul_inv])
        (hH_hd u)]
    simp [tCLM, xCLM, vCLM, eT_eq, eX_eq, mu, F]
    ring
  have hwy_eq (u : U) : L.wy u = -mu u * u.1.2.2 := by
    rw [L.wy_def,
      dtPartOn_eq_of_hasFDerivAt (G := fun _ ↦ (0 : ℝ))
        (fun p hp ↦ dampedOscillatorLagrangian_my b omega ⟨p, hp⟩)
        (hasFDerivAt_const (0 : ℝ) u.1),
      dyPartOn_eq_of_hasFDerivAt
        (G := fun p : SpaceTime2D ↦
          Real.exp (2 * b * p.1) * ((p.2.2 ^ 2 + omega ^ 2 * p.2.1 ^ 2) * (2 : ℝ)⁻¹))
        (fun p hp ↦ by rw [dampedOscillatorLagrangian_H b omega ⟨p, hp⟩, div_eq_mul_inv])
        (hH_hd u)]
    simp [tCLM, xCLM, vCLM, eT_eq, eY_eq, mu]
  have hdyn : L.dynamicalField hreg = sodeVectorField F hF := by
    refine vectorField3D_ext (fun u ↦ L.dynamicalField_vt hreg u) (fun u ↦ ?_) (fun u ↦ ?_)
    · have hmuu := (L.isRegular_def.mp hreg) u
      rw [hmu_eq u] at hmuu
      rw [L.dynamicalField_vx, hwy_eq u, hmu_eq u, sodeVectorField_vx]
      field_simp [hmuu]
    · have hmuu := (L.isRegular_def.mp hreg) u
      rw [hmu_eq u] at hmuu
      rw [L.dynamicalField_vy, hwx_eq u, hmu_eq u, sodeVectorField_vy]
      field_simp [hmuu]
  let X : U → ℝ := fun u ↦ u.1.2.2
  have hX : ContMDiff 𝓘(ℝ, SpaceTime2D) 𝓘(ℝ, ℝ) ∞ X :=
    contDiff_snd.snd.contMDiff.comp (contMDiff_subtype_val (U := U))
  have hsode_eq : sodeVectorField F hF = nonAutonomousField X F hX hF := rfl
  have hjm_L := (exists_jacobiMultiplier_of_affineLagrangian L hreg X F hX hF
    (hdyn.trans hsode_eq)).1
  have hjm : IsJacobiMultiplier (sodeVectorField F hF) mu := by
    have hfun : L.mu = mu := funext hmu_eq
    rwa [hsode_eq, ← hfun]
  refine ⟨funext hmu_eq, hdyn, hjm, fun hb hne_eq ↦ hb ?_⟩
  dsimp only [mu] at hne_eq
  simp only [mul_one, mul_zero, Real.exp_zero, Real.exp_eq_one_iff, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or] at hne_eq
  exact hne_eq

end Papers.arxiv_2211_14264
