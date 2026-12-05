module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Yuan Xu, "Positive definite
   functions on a regular domain", arXiv:2204.05696v3, https://arxiv.org/abs/2204.05696, DOI:
   https://doi.org/10.1093/imanum/drae074. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05696.ConicSurfacePDF

import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Probability.Distributions.Dirichlet.Density
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Chebyshev Weight, Orthogonal Polynomials, and Reproducing Kernels on the Conic Surface

Formalizes Section 4.4 (second part) of Buhmann and Xu, *Positive definite functions on a regular
domain* (`arXiv:2204.05696v3`, `main.tex`), under
standard Lean axioms, publicly re-exporting Section 4.4(a)--(c) from
`Papers.«arxiv-2204.05696».ConicSurfacePDF`, and formalizing $w_{-1}$, the Chebyshev probability
measure on $\mathbb{V}_0^3$ and its base-disk Lebesgue density correspondence,
$\mathcal{V}_n(\mathbb{V}_0^3)$, the counterexamples to Eq. (4.8) and
$\mathsf{P}_1^{+,+}$, and the repaired reproducing kernel addition formula.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2204.05696»`:
* `conicChebyshevWeight`, `conicChebyshevWeight_pos_on_Ioo`,
  `conicChebyshevWeight_singular_at_endpoints`, `conicChebyshevWeight_snd_eq_norm`,
  `norm_self_mem_conicSurface`, `diskToConicSurface`, `conicChebyshevMeasure`,
  `map_fst_conicChebyshevMeasure`, `integral_conicChebyshevMeasure_eq_weighted_volume`,
  `integral_conicChebyshevMeasure_eq_setIntegral`, `conicSurfaceBaseMeasure`,
  `conicChebyshevMeasure_eq_withDensity`, `conicEvalLM`, `conicPolySubmodule`,
  `conicOrthoPolySubmodule`.
* `conicBranchKernel`, `paperConicReprodKernel`,
  `conicSurface_paperAdditionKernel_counterexample`, `not_posSemidef_conicBranchPlusPlus_one`.
* `conicReprodKernel`, `conicReprodKernel_eq_two_branch`, `syncReflect`,
  `conicReprodKernel_comp_sphereTo`, `isReproducingKernelOn_conicReprodKernel`,
  `isWeightedReproducingKernelOn_conicReprodKernel`, `posSemidef_conicReprodKernel`.

## Source correspondence

* `main.tex` (`arXiv:2204.05696v3`), Section 4.4, Eq. (4.8): `conicChebyshevWeight`,
  `conicChebyshevMeasure`, `conicChebyshevWeight_snd_eq_norm`, `map_fst_conicChebyshevMeasure`,
  `integral_conicChebyshevMeasure_eq_weighted_volume`, `conicChebyshevMeasure_eq_withDensity`,
  `conicOrthoPolySubmodule`, `conicReprodKernel`, `isReproducingKernelOn_conicReprodKernel`,
  `isWeightedReproducingKernelOn_conicReprodKernel`, `posSemidef_conicReprodKernel` (see
  `README.md` for formalization notes on Eq. (4.8)).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix MvPolynomial Nat Polynomial RealInnerProductSpace Topology

namespace Papers.arxiv_2204_05696

open InnerProductSpace Matrix MeasureTheory

/-! ### Section 4.4(d): Chebyshev weight, orthogonal polynomials, and reproducing kernel -/

section ConicSurfaceReproducingKernel

/-- Chebyshev weight $w_{-1}(t) = t^{-1}(1 - t)^{-1/2}$ on $\mathbb{V}_0^{d+1}$. -/
def conicChebyshevWeight (t : ℝ) : ℝ := t⁻¹ * (1 - t) ^ (-(1 / 2 : ℝ))
theorem conicChebyshevWeight_def (t : ℝ) :
    conicChebyshevWeight t = t⁻¹ * (1 - t) ^ (-(1 / 2 : ℝ)) := by rfl
@[simp, grind =] theorem conicChebyshevWeight_apply (t : ℝ) :
    conicChebyshevWeight t = t⁻¹ * (1 - t) ^ (-(1 / 2 : ℝ)) := by rfl
theorem conicChebyshevWeight_pos_on_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < conicChebyshevWeight t :=
  mul_pos (inv_pos.mpr ht.1) (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)

/-- Boundary and growth behavior of $w_{-1}(t) = t^{-1}(1 - t)^{-1/2}$: it vanishes at the
endpoints $t = 0, 1$ under real-division totalization and is unbounded on $(0, 1)$. -/
theorem conicChebyshevWeight_singular_at_endpoints :
    conicChebyshevWeight 0 = 0 ∧ conicChebyshevWeight 1 = 0 ∧
      ∀ M : ℝ, ∃ t ∈ Ioo (0 : ℝ) 1, M < conicChebyshevWeight t := by
  refine ⟨by simp, by simp, fun M ↦ ?_⟩
  let t : ℝ := min (1 / 2 : ℝ) (1 / (max M 1 + 1))
  have ht0 : 0 < t := lt_min (by norm_num) (one_div_pos.mpr (by linarith [le_max_right M 1]))
  have h1sub_pos : 0 < 1 - t := by linarith [min_le_left (1 / 2 : ℝ) (1 / (max M 1 + 1))]
  have hrpow_ge : (1 : ℝ) ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg h1sub_pos.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos h1sub_pos _)).mpr
      (Real.rpow_le_one h1sub_pos.le (by linarith) (by norm_num))
  have h2 : max M 1 + 1 ≤ t⁻¹ := (le_inv_comm₀ (by linarith [le_max_right M 1]) ht0).mpr
    (by change t ≤ (max M 1 + 1)⁻¹; rw [← one_div]; exact min_le_right _ _)
  exact ⟨t, ⟨ht0, by linarith [min_le_left (1 / 2 : ℝ) (1 / (max M 1 + 1))]⟩,
    lt_of_lt_of_le (by linarith [le_max_left M 1])
      (le_mul_of_one_le_right (inv_nonneg.mpr ht0.le) hrpow_ge)⟩

/-- Normalized Chebyshev probability measure on $\mathbb{V}_0^3$ induced by pushing forward
`uniformSphereMeasure` along `sphereToConicSurface`. -/
def conicChebyshevMeasure : Measure (conicSurface 2) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map sphereToConicSurface
theorem conicChebyshevMeasure_def : conicChebyshevMeasure =
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
      sphereToConicSurface := by rfl
instance instIsProbabilityMeasureConicChebyshevMeasure :
    IsProbabilityMeasure conicChebyshevMeasure :=
  ⟨by rw [conicChebyshevMeasure_def, Measure.map_apply
    continuous_sphereToConicSurface.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- On the conic surface $\mathbb{V}_0^{d+1}$, $\|x\| = t$, so $w_{-1}(t) = w_{-1}(\|x\|)$. -/
theorem conicChebyshevWeight_snd_eq_norm {d : ℕ} (p : conicSurface d) :
    conicChebyshevWeight p.1.2 = conicChebyshevWeight ‖p.1.1‖ := by rw [p.2.1]

/-- Every point `x` in $\mathbb{B}^d$ lifts to `(x, ‖x‖) ∈ conicSurface d`. -/
theorem norm_self_mem_conicSurface {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) : (x, ‖x‖) ∈ conicSurface d :=
  ⟨rfl, norm_nonneg x, mem_closedBall_zero_iff.mp hx⟩

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private lemma conicChebyshevWeight_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ conicChebyshevWeight t :=
  mul_nonneg (inv_nonneg.mpr ht0) (Real.rpow_nonneg (sub_nonneg.mpr ht1) _)
private lemma measurable_conicChebyshevWeight : Measurable conicChebyshevWeight := by
  rw [funext conicChebyshevWeight_def]
  exact measurable_id.inv.mul ((measurable_const.sub measurable_id).pow_const _)
private lemma norm_sq_fin_two (u : E2) : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
  have h := EuclideanSpace.norm_sq_eq u; rw [Fin.sum_univ_two] at h
  simpa [Real.norm_eq_abs, sq_abs] using h.symm
private lemma det_clm_fin_two (L : E2 →L[ℝ] E2) :
    L.det = L (WithLp.toLp 2 ![1, 0]) 0 * L (WithLp.toLp 2 ![0, 1]) 1 -
      L (WithLp.toLp 2 ![0, 1]) 0 * L (WithLp.toLp 2 ![1, 0]) 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  change LinearMap.det (L : E2 →ₗ[ℝ] E2) = _; rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h0 : (b 0 : E2) = WithLp.toLp 2 ![1, 0] := by ext i; fin_cases i <;> simp [b]
  have h1 : (b 1 : E2) = WithLp.toLp 2 ![0, 1] := by ext i; fin_cases i <;> simp [b]
  simp [LinearMap.toMatrix_apply, h0, h1, b]
private lemma volume_coord_zero_eq_zero (i : Fin 2) :
    (volume : Measure E2) {u | u i = 0} = 0 := by
  refine Measure.addHaar_submodule volume (LinearMap.ker (EuclideanSpace.proj i).toLinearMap) ?_
  intro htop; have : EuclideanSpace.single i (1 : ℝ) ∈
      LinearMap.ker (EuclideanSpace.proj i).toLinearMap := by rw [htop]; trivial
  simp at this
private lemma mul_sq_rpow_neg_half {a : ℝ} (ha : 0 < a) : a * (a ^ 2) ^ (-(1 / 2 : ℝ)) = 1 := by
  rw [← Real.rpow_two a, ← Real.rpow_mul ha.le, show (2 : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num,
    Real.rpow_neg_one, mul_inv_cancel₀ ha.ne']
private def coordFlipIso {n : ℕ} (s : Fin n → Bool) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun u := WithLp.toLp 2 fun i ↦ (if s i then (-1 : ℝ) else 1) * u i
  invFun u := WithLp.toLp 2 fun i ↦ (if s i then (-1 : ℝ) else 1) * u i
  left_inv u := by ext i; by_cases h : s i <;> simp [h]
  right_inv u := by ext i; by_cases h : s i <;> simp [h]
  map_add' u v := by ext i; by_cases h : s i <;> simp [h, mul_add]
  map_smul' c u := by ext i; by_cases h : s i <;> simp [h, mul_left_comm]
  norm_map' u := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : s i <;> simp [h]
@[simp] private lemma coordFlipIso_apply_apply {n : ℕ} (s : Fin n → Bool)
    (u : EuclideanSpace ℝ (Fin n)) : coordFlipIso s (coordFlipIso s u) = u :=
  (coordFlipIso s).left_inv u
private def sphereProjTwo (ξ : sphere (0 : E3) 1) : E2 := WithLp.toLp 2 ![(ξ : E3) 0, (ξ : E3) 1]
private lemma continuous_sphereProjTwo : Continuous sphereProjTwo :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i <;> exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).comp
      continuous_subtype_val)
private def coordSqE2 (u : E2) : E2 := WithLp.toLp 2 ![u 0 ^ 2, u 1 ^ 2]
private lemma continuous_coordSqE2 : Continuous coordSqE2 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i <;> exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) _).pow 2)
private lemma map_signFlip_sphereProjTwo (s₀ s₁ : Bool) :
    ((TauCeti.Probability.uniformSphereMeasure E3).map sphereProjTwo).map
      (coordFlipIso ![s₀, s₁]) =
    (TauCeti.Probability.uniformSphereMeasure E3).map sphereProjTwo := by
  let f3 := coordFlipIso ![s₀, s₁, false]
  have hcomp : (coordFlipIso ![s₀, s₁] : _ → _) ∘ sphereProjTwo =
      sphereProjTwo ∘ Subtype.map f3 (fun x hx ↦ (f3.map_mem_unitSphere_iff x).mpr hx) := by
    ext ξ i; fin_cases i <;> rfl
  rw [Measure.map_map (coordFlipIso ![s₀, s₁]).continuous.measurable
      continuous_sphereProjTwo.measurable, hcomp, ← Measure.map_map
      continuous_sphereProjTwo.measurable (f3.continuous.measurable.subtype_map _),
    f3.map_uniformSphereMeasure]
private def fderivCoordSq (u : E2) : E2 →L[ℝ] E2 := LinearMap.toContinuousLinearMap
  { toFun := fun w ↦ WithLp.toLp 2 ![2 * u 0 * w 0, 2 * u 1 * w 1]
    map_add' := fun a b ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp <;> ring }
private lemma hasFDerivAt_coordSqE2 (u : E2) : HasFDerivAt coordSqE2 (fderivCoordSq u) u := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  let c (i : Fin 2) : E2 →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  have hpi : HasFDerivAt (fun v : E2 ↦ ![v 0 ^ 2, v 1 ^ 2])
      (ContinuousLinearMap.pi ![(2 • c 0 u ^ 1) • c 0, (2 • c 1 u ^ 1) • c 1]) u := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i <;> exact ((c _).hasFDerivAt (x := u)).pow 2
  exact (e.symm.hasFDerivAt.comp u hpi).congr_fderiv
    (by ext w i; fin_cases i <;> simp [fderivCoordSq, c, e])
private abbrev flip2 (p : Bool × Bool) : E2 ≃ₗᵢ[ℝ] E2 := coordFlipIso ![p.1, p.2]
private def QppSet : Set E2 := {u | 0 < u 0 ∧ 0 < u 1 ∧ ‖u‖ < 1}
private def Δ₂Set : Set E2 := {y | 0 < y 0 ∧ 0 < y 1 ∧ y 0 + y 1 < 1}
private lemma isOpen_QppSet : IsOpen QppSet :=
  (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
    ((isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).inter
      (isOpen_lt continuous_norm continuous_const))
private lemma fderiv_det_coordSqE2 (u : E2) : (fderivCoordSq u).det = 4 * u 0 * u 1 := by
  rw [det_clm_fin_two]; simp [fderivCoordSq]; ring
private def invSqDensity (u : E2) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / (2 * Real.pi)) * (1 - ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ)))
private lemma measurable_invSqDensity : Measurable invSqDensity :=
  (measurable_const.mul ((measurable_const.sub
    (continuous_norm.measurable.pow_const 2)).pow_const _)).ennreal_ofReal
private lemma map_coordSqE2_sphereProjTwo :
    (((TauCeti.Probability.uniformSphereMeasure E3).map sphereProjTwo).map coordSqE2) =
      (volume.restrict Δ₂Set).withDensity (fun y ↦ ENNReal.ofReal ((1 / (2 * Real.pi)) *
        y 0 ^ (-(1 / 2 : ℝ)) * y 1 ^ (-(1 / 2 : ℝ)) * (1 - y 0 - y 1) ^ (-(1 / 2 : ℝ)))) ∧
      (((TauCeti.Probability.uniformSphereMeasure E3).map sphereProjTwo).map coordSqE2)
        Δ₂Set = 1 := by
  let a : Fin 3 → ℝ := fun _ ↦ 1 / 2; have ha : ∀ i : Fin 3, 0 < a i := fun _ ↦ by norm_num
  let projE3 : E3 → E2 := fun p ↦ WithLp.toLp 2 ![p 0, p 1]
  have hprojE3_cont : Continuous projE3 := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ by fin_cases i <;> exact PiLp.continuous_apply 2 _ _)
  let sq3 : sphere (0 : E3) 1 → E3 := fun ξ ↦ WithLp.toLp 2 fun i ↦ ((ξ : E3) i) ^ 2
  have hsq3_cont : Continuous sq3 := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).pow 2)
  let eSub2 : {i : Fin 3 // i ≠ 2} ≃ Fin 2 :=
    { toFun := fun j ↦ ⟨j.1.1, by have := j.1.2; have := j.2; omega⟩
      invFun := fun k ↦ ⟨⟨k.1, by omega⟩, fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  let eChart : ({i : Fin 3 // i ≠ 2} → ℝ) ≃ᵐ E2 :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) eSub2).trans
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp_eChart : MeasurePreserving eChart volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp
      (measurePreserving_piCongrLeft (fun _ : Fin 2 ↦ (volume : Measure ℝ)) eSub2)
  have hpush : ((TauCeti.Probability.uniformSphereMeasure E3).map sphereProjTwo).map coordSqE2 =
      ((volume : Measure ({i : Fin 3 // i ≠ 2} → ℝ)).withDensity
        (TauCeti.Probability.dirichletChartPDF a 2)).map eChart := by
    have hcomp_rhs : projE3 ∘ TauCeti.Probability.dirichletChart (2 : Fin 3) = eChart := by
      ext x i; fin_cases i <;>
        exact (TauCeti.Probability.dirichletChart_apply_of_ne _ _ (by decide)).trans
          (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 ↦ ℝ) eSub2 x _).symm
    rw [Measure.map_map continuous_coordSqE2.measurable continuous_sphereProjTwo.measurable,
      show coordSqE2 ∘ sphereProjTwo = projE3 ∘ sq3 by ext ξ i; fin_cases i <;> rfl,
      ← Measure.map_map hprojE3_cont.measurable hsq3_cont.measurable,
      TauCeti.Probability.map_sq_uniformSphereMeasure,
      TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF ha 2,
      Measure.map_map hprojE3_cont.measurable TauCeti.Probability.measurable_dirichletChart,
      hcomp_rhs]
  have hsymm_val (y : E2) (k : Fin 2) : eChart.symm y (eSub2.symm k) = y k := by
    rw [← MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin 2 ↦ ℝ) eSub2
        (eChart.symm y) (eSub2.symm k), eSub2.apply_symm_apply]
    exact congrArg (fun z : E2 ↦ z k) (eChart.apply_symm_apply y)
  have hreg_iff (y : E2) :
      eChart.symm y ∈ TauCeti.Probability.dirichletChartRegion (2 : Fin 3) ↔ y ∈ Δ₂Set := by
    have hfa : (∀ j : {i : Fin 3 // i ≠ 2}, 0 < eChart.symm y j) ↔ 0 < y 0 ∧ 0 < y 1 := by
      rw [← hsymm_val y 0, ← hsymm_val y 1]
      exact ⟨fun h ↦ ⟨h _, h _⟩, fun ⟨h0, h1⟩ j ↦ by
        rw [← eSub2.symm_apply_apply j]; rcases Fin.eq_zero_or_eq_succ (eSub2 j) with hj | ⟨k, hj⟩
        · rw [hj]; exact h0
        · rw [hj, Fin.eq_zero k]; exact h1⟩
    rw [TauCeti.Probability.mem_dirichletChartRegion_iff, hfa, ← eSub2.symm.sum_comp,
      Fin.sum_univ_two, hsymm_val y 0, hsymm_val y 1, and_assoc]; rfl
  have hGamma :
      Real.Gamma (∑ i : Fin 3, a i) / ∏ i : Fin 3, Real.Gamma (a i) = 1 / (2 * Real.pi) := by
    rw [show (∑ i : Fin 3, a i) = (1 / 2 : ℝ) + 1 by norm_num [a],
      show (∏ i : Fin 3, Real.Gamma (a i)) = Real.Gamma (1 / 2) * Real.Gamma (1 / 2) ^ 2 by
        rw [Fin.prod_univ_three]; dsimp only [a]; ring,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_pos.le]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hS_open : IsOpen Δ₂Set :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      ((isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).inter
        (isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).add
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)) continuous_const))
  refine ⟨Measure.ext fun s hs ↦ ?_, ?_⟩
  · rw [hpush, Measure.map_apply eChart.measurable hs, withDensity_apply _ (eChart.measurable hs),
      withDensity_apply _ hs, Measure.restrict_restrict hs,
      ← hmp_eChart.symm.setLIntegral_comp_preimage_emb eChart.symm.measurableEmbedding
        (TauCeti.Probability.dirichletChartPDF a 2) (eChart ⁻¹' s),
      show eChart.symm ⁻¹' (eChart ⁻¹' s) = s by ext y; simp]
    conv_lhs => rw [(inter_union_sdiff s Δ₂Set).symm]
    rw [lintegral_union (hs.diff hS_open.measurableSet) disjoint_inf_sdiff,
      (setLIntegral_congr_fun (hs.diff hS_open.measurableSet) fun y hy ↦
        TauCeti.Probability.dirichletChartPDF_of_notMem a (mt (hreg_iff y).mp hy.2)).trans
        lintegral_zero, add_zero]
    refine setLIntegral_congr_fun (hs.inter hS_open.measurableSet) fun y hy ↦ ?_
    rw [TauCeti.Probability.dirichletChartPDF_of_mem a ((hreg_iff y).mpr hy.2), hGamma,
      ← eSub2.symm.prod_comp, Fin.prod_univ_two, ← eSub2.symm.sum_comp, Fin.sum_univ_two,
      hsymm_val y 0, hsymm_val y 1]; dsimp only [a]; norm_num; ring_nf
  · rw [hpush, Measure.map_apply eChart.measurable hS_open.measurableSet,
      withDensity_apply _ (eChart.measurable hS_open.measurableSet),
      show eChart ⁻¹' Δ₂Set = TauCeti.Probability.dirichletChartRegion 2 by
        ext x; rw [mem_preimage, ← hreg_iff (eChart x), eChart.symm_apply_apply]]
    have hzero : ∫⁻ x in (TauCeti.Probability.dirichletChartRegion 2)ᶜ,
        TauCeti.Probability.dirichletChartPDF a 2 x ∂volume = 0 :=
      (setLIntegral_congr_fun (TauCeti.Probability.measurableSet_dirichletChartRegion 2).compl
        fun x hx ↦ TauCeti.Probability.dirichletChartPDF_of_notMem a hx).trans lintegral_zero
    rw [← add_zero (∫⁻ x in TauCeti.Probability.dirichletChartRegion 2, _), ← hzero,
      lintegral_add_compl _ (TauCeti.Probability.measurableSet_dirichletChartRegion 2),
      TauCeti.Probability.lintegral_dirichletChartPDF_eq_one ha 2]
private lemma map_sphereProjTwo_uniformSphereMeasure :
    (TauCeti.Probability.uniformSphereMeasure E3).map sphereProjTwo =
      (volume.restrict (ball (0 : E2) 1)).withDensity invSqDensity := by
  let ν₀ := (TauCeti.Probability.uniformSphereMeasure E3).map sphereProjTwo
  have hinj_Qpp : InjOn coordSqE2 QppSet := fun u hu v hv huv ↦ by
    ext i; fin_cases i
    · simpa [coordSqE2, Real.sqrt_sq hu.1.le, Real.sqrt_sq hv.1.le] using
        congrArg (fun z : E2 ↦ √(z 0)) huv
    · simpa [coordSqE2, Real.sqrt_sq hu.2.1.le, Real.sqrt_sq hv.2.1.le] using
        congrArg (fun z : E2 ↦ √(z 1)) huv
  have himg_Qpp : coordSqE2 '' QppSet = Δ₂Set := by
    ext y; constructor
    · rintro ⟨u, ⟨hu0, hu1, _⟩, rfl⟩; exact ⟨sq_pos_of_pos hu0, sq_pos_of_pos hu1,
        by change u 0 ^ 2 + u 1 ^ 2 < 1; rw [norm_sq_fin_two]; nlinarith [norm_nonneg u]⟩
    · rintro ⟨hy0, hy1, hysum⟩
      refine ⟨WithLp.toLp 2 ![√(y 0), √(y 1)], ⟨Real.sqrt_pos.mpr hy0, Real.sqrt_pos.mpr hy1, ?_⟩,
        by ext i; fin_cases i <;> simp [coordSqE2, Real.sq_sqrt hy0.le, Real.sq_sqrt hy1.le]⟩
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt hy0.le, Real.sq_sqrt hy1.le]
      exact (Real.sqrt_lt_sqrt (by positivity) hysum).trans_eq Real.sqrt_one
  obtain ⟨hmap_sq, hprob_sq⟩ := map_coordSqE2_sphereProjTwo
  have hdisj_quad {t : Set E2} (htQ : t ⊆ QppSet) :
      Pairwise fun p q : Bool × Bool ↦ Disjoint (flip2 p ⁻¹' t) (flip2 q ⁻¹' t) := by
    intro ⟨s₀, s₁⟩ ⟨r₀, r₁⟩ hpq; rw [Set.disjoint_left]; intro v hvp hvq
    have hp := htQ hvp; have hq := htQ hvq
    cases s₀ <;> cases s₁ <;> cases r₀ <;> cases r₁ <;> simp_all [flip2, coordFlipIso, QppSet] <;>
      linarith
  have hpre_img {t : Set E2} (htQ : t ⊆ QppSet) :
      coordSqE2 ⁻¹' (coordSqE2 '' t) = ⋃ p : Bool × Bool, flip2 p ⁻¹' t := by
    ext v; simp only [mem_preimage, mem_image, mem_iUnion]; constructor
    · rintro ⟨u, hut, huv⟩; obtain ⟨hu0, hu1, -⟩ := htQ hut
      have ha0 : |v 0| = u 0 := by
        simpa [coordSqE2, Real.sqrt_sq_eq_abs, Real.sqrt_sq hu0.le] using
          congrArg (fun z : E2 ↦ √(z 0)) huv.symm
      have ha1 : |v 1| = u 1 := by
        simpa [coordSqE2, Real.sqrt_sq_eq_abs, Real.sqrt_sq hu1.le] using
          congrArg (fun z : E2 ↦ √(z 1)) huv.symm
      refine ⟨(decide (v 0 < 0), decide (v 1 < 0)), ?_⟩
      suffices flip2 (decide (v 0 < 0), decide (v 1 < 0)) v = u by rwa [this]
      ext i; fin_cases i
      · change (if decide (v 0 < 0) then (-1 : ℝ) else 1) * v 0 = u 0
        rcases lt_or_ge (v 0) 0 with h | h <;> simp [h, ← ha0, abs_of_neg, abs_of_nonneg]
      · change (if decide (v 1 < 0) then (-1 : ℝ) else 1) * v 1 = u 1
        rcases lt_or_ge (v 1) 0 with h | h <;> simp [h, ← ha1, abs_of_neg, abs_of_nonneg]
    · rintro ⟨⟨s₀, s₁⟩, hv⟩; refine ⟨flip2 (s₀, s₁) v, hv, ?_⟩
      ext i; fin_cases i <;> cases s₀ <;> cases s₁ <;> simp [coordSqE2, flip2, coordFlipIso]
  have hon_Qpp {t : Set E2} (ht : MeasurableSet t) (htQ : t ⊆ QppSet) :
      ν₀ t = ∫⁻ u in t, invSqDensity u ∂volume := by
    have himg_meas : MeasurableSet (coordSqE2 '' t) := measurable_image_of_fderivWithin ht
      (fun u _ ↦ (hasFDerivAt_coordSqE2 u).hasFDerivWithinAt) (hinj_Qpp.mono htQ)
    have h4 : 4 * ν₀ t = (ν₀.map coordSqE2) (coordSqE2 '' t) := by
      rw [Measure.map_apply continuous_coordSqE2.measurable himg_meas, hpre_img htQ,
        measure_iUnion (hdisj_quad htQ) fun p ↦ (flip2 p).continuous.measurable ht, tsum_fintype]
      have hfl (p : Bool × Bool) : ν₀ (flip2 p ⁻¹' t) = ν₀ t := by
        rw [← Measure.map_apply (flip2 p).continuous.measurable ht, map_signFlip_sphereProjTwo]
      simp_rw [hfl]; simp only [Fintype.sum_prod_type, Fintype.sum_bool]; ring
    rw [hmap_sq, withDensity_apply _ himg_meas, Measure.restrict_restrict himg_meas,
      inter_eq_self_of_subset_left ((image_mono htQ).trans himg_Qpp.le),
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ht
        (fun u _ ↦ (hasFDerivAt_coordSqE2 u).hasFDerivWithinAt) (hinj_Qpp.mono htQ)] at h4
    have h4' : 4 * ν₀ t = 4 * ∫⁻ u in t, invSqDensity u ∂volume := by
      rw [h4, ← lintegral_const_mul 4 measurable_invSqDensity]
      refine setLIntegral_congr_fun ht fun u hu ↦ ?_
      obtain ⟨hu0, hu1, -⟩ := htQ hu; rw [fderiv_det_coordSqE2 u, abs_of_nonneg (by positivity)]
      dsimp only [invSqDensity, coordSqE2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show 1 - u 0 ^ 2 - u 1 ^ 2 = 1 - ‖u‖ ^ 2 by linarith [norm_sq_fin_two u],
        ← ENNReal.ofReal_mul (by positivity), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [show (4 * u 0 * u 1) * ((1 / (2 * Real.pi)) * (u 0 ^ 2) ^ (-(1 / 2 : ℝ)) *
          (u 1 ^ 2) ^ (-(1 / 2 : ℝ)) * (1 - ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ))) = 4 * (1 / (2 * Real.pi)) *
          (u 0 * (u 0 ^ 2) ^ (-(1 / 2 : ℝ))) * (u 1 * (u 1 ^ 2) ^ (-(1 / 2 : ℝ))) *
          (1 - ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ)) by ring,
        mul_sq_rpow_neg_half hu0, mul_sq_rpow_neg_half hu1]; ring
    exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp h4'
  let Uall : Set E2 := ⋃ p : Bool × Bool, flip2 p ⁻¹' QppSet
  have hUall_meas : MeasurableSet Uall :=
    MeasurableSet.iUnion fun p ↦ (flip2 p).continuous.measurable isOpen_QppSet.measurableSet
  have hν₀_prob : IsProbabilityMeasure ν₀ :=
    ⟨by rw [Measure.map_apply continuous_sphereProjTwo.measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hν₀_compl : ν₀ Uallᶜ = 0 := by
    have hS_m : MeasurableSet Δ₂Set := himg_Qpp ▸ measurable_image_of_fderivWithin
      isOpen_QppSet.measurableSet (fun u _ ↦ (hasFDerivAt_coordSqE2 u).hasFDerivWithinAt) hinj_Qpp
    have hU1 : ν₀ Uall = 1 := by
      rw [show Uall = coordSqE2 ⁻¹' Δ₂Set by rw [← himg_Qpp, hpre_img Subset.rfl],
        ← Measure.map_apply continuous_coordSqE2.measurable hS_m, hprob_sq]
    rw [measure_compl hUall_meas (measure_ne_top ν₀ Uall), measure_univ, hU1, tsub_self]
  have hvol_compl : (volume.restrict (ball (0 : E2) 1)) Uallᶜ = 0 := by
    rw [Measure.restrict_apply hUall_meas.compl]
    refine measure_mono_null (fun u ⟨hu_not, hu_ball⟩ ↦ ?_)
      (measure_union_null (volume_coord_zero_eq_zero 0) (volume_coord_zero_eq_zero 1))
    by_contra hne; rw [mem_union, not_or] at hne; apply hu_not
    simp only [Uall, mem_iUnion, mem_preimage]
    refine ⟨(decide (u 0 < 0), decide (u 1 < 0)), ?_, ?_,
      by rw [(flip2 _).norm_map]; exact mem_ball_zero_iff.mp hu_ball⟩
    · change 0 < (if decide (u 0 < 0) then (-1 : ℝ) else 1) * u 0
      rcases lt_or_gt_of_ne hne.1 with h0 | h0 <;> simp [h0, h0.not_gt]
    · change 0 < (if decide (u 1 < 0) then (-1 : ℝ) else 1) * u 1
      rcases lt_or_gt_of_ne hne.2 with h1 | h1 <;> simp [h1, h1.not_gt]
  refine Measure.ext fun s hs ↦ ?_
  let μ_rhs := (volume.restrict (ball (0 : E2) 1)).withDensity invSqDensity
  have hpart : s = (⋃ p : Bool × Bool, s ∩ (flip2 p ⁻¹' QppSet)) ∪ (s ∩ Uallᶜ) := by
    rw [← inter_iUnion]; exact (inter_union_compl s Uall).symm
  have hdisj_s : Pairwise fun p q : Bool × Bool ↦
      Disjoint (s ∩ (flip2 p ⁻¹' QppSet)) (s ∩ (flip2 q ⁻¹' QppSet)) :=
    fun p q hpq ↦ (hdisj_quad Subset.rfl hpq).mono inter_subset_right inter_subset_right
  have hmeas_p (p : Bool × Bool) : MeasurableSet (s ∩ (flip2 p ⁻¹' QppSet)) :=
    hs.inter ((flip2 p).continuous.measurable isOpen_QppSet.measurableSet)
  have hdisj_c : Disjoint (⋃ p : Bool × Bool, s ∩ (flip2 p ⁻¹' QppSet)) (s ∩ Uallᶜ) :=
    Set.disjoint_left.mpr fun _ hu huc ↦ by
      obtain ⟨p, -, hup⟩ := mem_iUnion.mp hu; exact huc.2 (mem_iUnion.mpr ⟨p, hup⟩)
  have hlhs : ν₀ s = ∑ p : Bool × Bool, ν₀ (s ∩ (flip2 p ⁻¹' QppSet)) := by
    conv_lhs => rw [hpart]
    rw [measure_union hdisj_c (hs.inter hUall_meas.compl),
      measure_mono_null inter_subset_right hν₀_compl, add_zero, measure_iUnion hdisj_s hmeas_p,
      tsum_fintype]
  have hrhs : μ_rhs s = ∑ p : Bool × Bool, μ_rhs (s ∩ (flip2 p ⁻¹' QppSet)) := by
    conv_lhs => rw [hpart]
    rw [measure_union hdisj_c (hs.inter hUall_meas.compl), withDensity_apply _ (hs.inter
      hUall_meas.compl), setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_right
      hvol_compl), add_zero, measure_iUnion hdisj_s hmeas_p, tsum_fintype]
  rw [hlhs, hrhs]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hpre_eq : flip2 p ⁻¹' (s ∩ (flip2 p ⁻¹' QppSet)) = (flip2 p ⁻¹' s) ∩ QppSet := by
    ext u; simp only [flip2, mem_preimage, mem_inter_iff, coordFlipIso_apply_apply]
  have ht_meas : MeasurableSet ((flip2 p ⁻¹' s) ∩ QppSet) :=
    ((flip2 p).continuous.measurable hs).inter isOpen_QppSet.measurableSet
  have hsub_ball : s ∩ (flip2 p ⁻¹' QppSet) ⊆ ball (0 : E2) 1 := fun u hu ↦ by
    rw [mem_ball_zero_iff, ← (flip2 p).norm_map]; exact hu.2.2.2
  rw [show ν₀ (s ∩ (flip2 p ⁻¹' QppSet)) = ν₀ ((flip2 p ⁻¹' s) ∩ QppSet) by rw [← hpre_eq,
      ← Measure.map_apply (flip2 p).continuous.measurable (hmeas_p p),
      map_signFlip_sphereProjTwo],
    hon_Qpp ht_meas inter_subset_right, withDensity_apply _ (hmeas_p p),
    Measure.restrict_restrict (hmeas_p p), inter_eq_self_of_subset_left hsub_ball,
    ← (flip2 p).measurePreserving.setLIntegral_comp_preimage_emb
      (flip2 p).toHomeomorph.measurableEmbedding invSqDensity (s ∩ (flip2 p ⁻¹' QppSet)), hpre_eq]
  exact setLIntegral_congr_fun ht_meas fun u _ ↦ by
    dsimp only [invSqDensity]; rw [(flip2 p).norm_map]

private def conicSqMap (u : E2) : E2 := WithLp.toLp 2 ![u 1 ^ 2 - u 0 ^ 2, 2 * u 0 * u 1]
private lemma continuous_conicSqMap : Continuous conicSqMap :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 2).sub
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2)
    · exact (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).mul
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
private lemma norm_conicSqMap (u : E2) : ‖conicSqMap u‖ = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [conicSqMap, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [show (u 1 ^ 2 - u 0 ^ 2) ^ 2 + (2 * u 0 * u 1) ^ 2 = (u 0 ^ 2 + u 1 ^ 2) ^ 2 by ring,
    norm_sq_fin_two, Real.sqrt_sq (sq_nonneg ‖u‖)]
private def fderivConicSq (u : E2) : E2 →L[ℝ] E2 := LinearMap.toContinuousLinearMap
  { toFun := fun w ↦ WithLp.toLp 2
      ![-2 * u 0 * w 0 + 2 * u 1 * w 1, 2 * u 1 * w 0 + 2 * u 0 * w 1]
    map_add' := fun a b ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp <;> ring }
private lemma hasFDerivAt_conicSqMap (u : E2) : HasFDerivAt conicSqMap (fderivConicSq u) u := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)
  let c (i : Fin 2) : E2 →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  have hpi : HasFDerivAt (fun v : E2 ↦ ![v 1 ^ 2 - v 0 ^ 2, 2 * v 0 * v 1])
      (ContinuousLinearMap.pi ![(2 • c 1 u ^ 1) • c 1 - (2 • c 0 u ^ 1) • c 0,
        (2 * c 0 u) • c 1 + c 1 u • (2 : ℝ) • c 0]) u := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact (((c 1).hasFDerivAt (x := u)).pow 2).sub (((c 0).hasFDerivAt (x := u)).pow 2)
    · exact (((c 0).hasFDerivAt (x := u)).const_mul (2 : ℝ)).mul ((c 1).hasFDerivAt (x := u))
  exact (e.symm.hasFDerivAt.comp u hpi).congr_fderiv
    (by ext w i; fin_cases i <;> simp [fderivConicSq, c, e] <;> ring)

/-- Under the quadratic map $\mathbb{S}^2 \to \mathbb{V}_0^3$ followed by base projection
$(x, t) \mapsto x \in \mathbb{B}^2$, the conic Chebyshev probability measure equals Lebesgue
measure on $\mathbb{B}^2$ weighted by $\frac{1}{4\pi} w_{-1}(\|x\|)$. -/
theorem map_fst_conicChebyshevMeasure :
    conicChebyshevMeasure.map (fun p : conicSurface 2 ↦ p.1.1) =
      (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).withDensity (fun x ↦
        ENNReal.ofReal ((1 / (4 * Real.pi)) * conicChebyshevWeight ‖x‖)) := by
  let w₂ : E2 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((1 / (4 * Real.pi)) * conicChebyshevWeight ‖x‖)
  let ν₁ : Measure E2 := (volume.restrict (ball (0 : E2) 1)).withDensity invSqDensity
  have hfst_m : Measurable (fun p : conicSurface 2 ↦ p.1.1) :=
    (continuous_fst.comp continuous_subtype_val).measurable
  have hfun : (fun p : conicSurface 2 ↦ p.1.1) ∘ sphereToConicSurface =
      conicSqMap ∘ sphereProjTwo := by ext ξ i; fin_cases i <;> simp [conicSqMap, sphereProjTwo]
  rw [conicChebyshevMeasure_def, Measure.map_map hfst_m
      continuous_sphereToConicSurface.measurable, hfun,
    ← Measure.map_map continuous_conicSqMap.measurable continuous_sphereProjTwo.measurable,
    map_sphereProjTwo_uniformSphereMeasure]
  let Hpos : Set E2 := {u | 0 < u 1 ∧ ‖u‖ < 1}
  have hHpos_open : IsOpen Hpos :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).inter
      (isOpen_lt continuous_norm continuous_const)
  have hinj_Hpos : InjOn conicSqMap Hpos := fun u hu v hv huv ↦ by
    have h1 := congrArg (fun z : E2 ↦ z 1) huv; have h0 := congrArg (fun z : E2 ↦ z 0) huv
    have hn : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by rw [← norm_conicSqMap, ← norm_conicSqMap, huv]
    dsimp only [conicSqMap] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hu1 : u 1 = v 1 := by
      rw [← Real.sqrt_sq hu.1.le, ← Real.sqrt_sq hv.1.le]
      exact congrArg Real.sqrt (by linarith [norm_sq_fin_two u, norm_sq_fin_two v])
    have hu0 : u 0 = v 0 := by rw [hu1] at h1; exact mul_right_cancel₀ hv.1.ne' (by linarith)
    ext i; fin_cases i <;> [exact hu0; exact hu1]
  have hdet_sq (u : E2) : |(fderiv ℝ conicSqMap u).det| = 4 * ‖u‖ ^ 2 := by
    have hd : (fderivConicSq u).det = -(4 * (u 0 ^ 2 + u 1 ^ 2)) := by
      rw [det_clm_fin_two]; simp [fderivConicSq]; ring
    rw [(hasFDerivAt_conicSqMap u).fderiv, hd, norm_sq_fin_two, abs_neg,
      abs_of_nonneg (by positivity)]
  have himg_sub : conicSqMap '' Hpos ⊆ closedBall (0 : E2) 1 := by
    rintro _ ⟨u, hu, rfl⟩; rw [mem_closedBall_zero_iff, norm_conicSqMap]
    nlinarith [norm_nonneg u, hu.2]
  have hdiff_null : volume (closedBall (0 : E2) 1 \ (conicSqMap '' Hpos)) = 0 := by
    refine measure_mono_null (fun x ⟨hx_cb, hx_not⟩ ↦ ?_) (measure_union_null
      (Measure.addHaar_sphere volume (0 : E2) 1) (volume_coord_zero_eq_zero 1))
    by_contra hne; rw [mem_union, not_or] at hne; obtain ⟨hx_nsph, hx1_ne⟩ := hne
    have hx_lt1 : ‖x‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx_cb)
      (by rwa [mem_sphere_zero_iff_norm] at hx_nsph)
    let p : conicSurface 2 := ⟨(x, ‖x‖), norm_self_mem_conicSurface hx_cb⟩
    let u := sphereProjTwo (conicLiftSphere p).1
    have hsq_u : conicSqMap u = x := (congrFun hfun (conicLiftSphere p).1).symm.trans
      (congrArg (fun q : conicSurface 2 ↦ q.1.1) (sphereToConicSurface_conicLiftSphere p))
    have hu_norm : ‖u‖ < 1 := by
      have hns : ‖u‖ ^ 2 = ‖x‖ := by rw [← norm_conicSqMap, hsq_u]
      nlinarith [norm_nonneg u]
    have hu1_ne : u 1 ≠ 0 := fun hu10 ↦ hx1_ne (by
      rw [Set.mem_ofPred_eq]
      simpa [conicSqMap, hu10] using (congrArg (fun z : E2 ↦ z 1) hsq_u).symm)
    exact hx_not ⟨u, ⟨lt_of_le_of_ne ((conicLiftSphere p).2 1 (by simp)) hu1_ne.symm, hu_norm⟩,
      hsq_u⟩
  let negIso : E2 ≃ₗᵢ[ℝ] E2 := coordFlipIso ![true, true]
  have hsq_neg (u : E2) : conicSqMap (negIso u) = conicSqMap u := by
    ext i; fin_cases i <;> simp [conicSqMap, negIso, coordFlipIso]
  refine Measure.ext fun s hs ↦ ?_; let t : Set E2 := conicSqMap ⁻¹' s ∩ Hpos
  have ht_meas : MeasurableSet t := (continuous_conicSqMap.measurable hs).inter
    hHpos_open.measurableSet
  have hν₁_split : (ν₁.map conicSqMap) s = 2 * ∫⁻ u in t, invSqDensity u ∂volume := by
    rw [Measure.map_apply continuous_conicSqMap.measurable hs,
      withDensity_apply _ (continuous_conicSqMap.measurable hs),
      Measure.restrict_restrict (continuous_conicSqMap.measurable hs)]
    let A : Set E2 := conicSqMap ⁻¹' s ∩ ball (0 : E2) 1
    let Aneg : Set E2 := conicSqMap ⁻¹' s ∩ (negIso ⁻¹' Hpos)
    have hAneg_meas : MeasurableSet Aneg := (continuous_conicSqMap.measurable hs).inter
      (negIso.continuous.measurable hHpos_open.measurableSet)
    have hsub_u : t ∪ Aneg ⊆ A := fun u hu ↦ hu.elim (fun h ↦ ⟨h.1, mem_ball_zero_iff.mpr h.2.2⟩)
      (fun h ↦ ⟨h.1, mem_ball_zero_iff.mpr (by rw [← negIso.norm_map]; exact h.2.2)⟩)
    have hdisj_pn : Disjoint t Aneg := Set.disjoint_left.mpr fun u hup hun ↦ by
      have h1 : 0 < u 1 := hup.2.1; have h2 : 0 < (negIso u) 1 := hun.2.1
      have : (negIso u) 1 = -u 1 := by simp [negIso, coordFlipIso]
      linarith
    have hAzero_null : volume (A \ (t ∪ Aneg)) = 0 := by
      refine measure_mono_null (fun u ⟨⟨hus, hub⟩, hunot⟩ ↦ ?_) (volume_coord_zero_eq_zero 1)
      by_contra hu1; rcases lt_or_gt_of_ne hu1 with hneg | hpos
      · refine hunot (Or.inr ⟨hus, ?_, by rw [negIso.norm_map]; exact mem_ball_zero_iff.mp hub⟩)
        change 0 < (-1 : ℝ) * u 1; linarith
      · exact hunot (Or.inl ⟨hus, hpos, mem_ball_zero_iff.mp hub⟩)
    have hint_neg : ∫⁻ a in Aneg, invSqDensity a ∂volume = ∫⁻ u in t, invSqDensity u ∂volume := by
      rw [← negIso.measurePreserving.setLIntegral_comp_preimage_emb
          negIso.toHomeomorph.measurableEmbedding invSqDensity Aneg, show negIso ⁻¹' Aneg = t by
          ext u; simp only [Aneg, t, negIso, mem_preimage, mem_inter_iff, hsq_neg u,
            coordFlipIso_apply_apply]]
      exact setLIntegral_congr_fun ht_meas fun u _ ↦ by
        dsimp only [invSqDensity]; rw [negIso.norm_map]
    change ∫⁻ u in A, invSqDensity u ∂volume = 2 * ∫⁻ u in t, invSqDensity u ∂volume
    rw [(Set.union_sdiff_cancel hsub_u).symm,
      lintegral_union (((continuous_conicSqMap.measurable hs).inter
        isOpen_ball.measurableSet).diff (ht_meas.union hAneg_meas)) disjoint_sdiff_self_right,
      setLIntegral_measure_zero _ _ hAzero_null, add_zero, lintegral_union hAneg_meas hdisj_pn,
      hint_neg, ← two_mul]
  change (ν₁.map conicSqMap) s = _
  rw [hν₁_split, withDensity_apply _ hs, Measure.restrict_restrict hs]
  have himg_t : conicSqMap '' t = s ∩ (conicSqMap '' Hpos) := by
    ext x; simp only [t, mem_image, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨u, ⟨hus, huH⟩, hux⟩ ↦ ⟨hux ▸ hus, u, huH, hux⟩,
      fun ⟨hxs, u, huH, hux⟩ ↦ ⟨u, ⟨hux.symm ▸ hxs, huH⟩, hux⟩⟩
  have himg_H_meas : MeasurableSet (conicSqMap '' Hpos) := measurable_image_of_fderivWithin
    hHpos_open.measurableSet (fun u _ ↦ (hasFDerivAt_conicSqMap u).hasFDerivWithinAt) hinj_Hpos
  have hcb_split : s ∩ closedBall (0 : E2) 1 =
      (s ∩ (conicSqMap '' Hpos)) ∪ (s ∩ (closedBall (0 : E2) 1 \ (conicSqMap '' Hpos))) := by
    ext x; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨hxs, hx⟩ ↦ by by_cases h : x ∈ conicSqMap '' Hpos <;> simp [hxs, hx, h],
      fun h ↦ h.elim (fun ⟨a, b⟩ ↦ ⟨a, himg_sub b⟩) fun ⟨a, b, _⟩ ↦ ⟨a, b⟩⟩
  have hdisj_cb : Disjoint (s ∩ (conicSqMap '' Hpos))
      (s ∩ (closedBall (0 : E2) 1 \ (conicSqMap '' Hpos))) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2.2 hx1.2
  rw [hcb_split, lintegral_union (hs.inter (isClosed_closedBall.measurableSet.diff himg_H_meas))
      hdisj_cb, setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_right hdiff_null),
    add_zero, ← himg_t, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ht_meas (fun u _ ↦
      (hasFDerivAt_conicSqMap u).hasFDerivWithinAt) (hinj_Hpos.mono inter_subset_right),
    ← lintegral_const_mul 2 measurable_invSqDensity]
  refine setLIntegral_congr_fun ht_meas fun u hu ↦ ?_
  have hu_norm_pos : 0 < ‖u‖ ^ 2 := by
    linarith [norm_sq_fin_two u, sq_nonneg (u 0), sq_pos_of_pos hu.2.1]
  have h1sub : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u, hu.2.2]
  rw [← (hasFDerivAt_conicSqMap u).fderiv, hdet_sq u]; dsimp only [w₂, invSqDensity]
  have h2mul (r : ℝ) : (2 : ℝ≥0∞) * ENNReal.ofReal r = ENNReal.ofReal (2 * r) := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
  rw [h2mul _, norm_conicSqMap, conicChebyshevWeight_def, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [show (4 * ‖u‖ ^ 2) * ((1 / (4 * Real.pi)) *
      ((‖u‖ ^ 2)⁻¹ * (1 - ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ)))) = (‖u‖ ^ 2 * (‖u‖ ^ 2)⁻¹) *
        (2 * ((1 / (2 * Real.pi)) * (1 - ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ)))) by ring,
    mul_inv_cancel₀ hu_norm_pos.ne', one_mul]

/-- Continuous radial section $\mathbb{R}^d \to \mathbb{V}_0^{d+1}$ sending $x \in \mathbb{B}^d$
to $(x, \|x\|)$ and radially retracting exterior vectors onto the rim. -/
def diskToConicSurface (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : conicSurface d :=
  let y : EuclideanSpace ℝ (Fin d) := (max (1 : ℝ) ‖x‖)⁻¹ • x
  ⟨(y, ‖y‖), norm_self_mem_conicSurface (by
    rw [mem_closedBall_zero_iff]; dsimp only [y]
    have hm : 0 < max (1 : ℝ) ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
    exact (inv_mul_le_iff₀ hm).mpr (by linarith [le_max_right (1 : ℝ) ‖x‖]))⟩

theorem diskToConicSurface_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (diskToConicSurface d x : EuclideanSpace ℝ (Fin d) × ℝ) =
      ((max (1 : ℝ) ‖x‖)⁻¹ • x, ‖(max (1 : ℝ) ‖x‖)⁻¹ • x‖) := by rfl
@[simp, grind =] theorem diskToConicSurface_of_mem {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    diskToConicSurface d x = ⟨(x, ‖x‖), norm_self_mem_conicSurface hx⟩ := by
  apply Subtype.ext; rw [diskToConicSurface_def, max_eq_left (mem_closedBall_zero_iff.mp hx),
    inv_one, one_smul]
private lemma continuous_diskToConicSurface (d : ℕ) : Continuous (diskToConicSurface d) :=
  let hy : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (max (1 : ℝ) ‖x‖)⁻¹ • x) :=
    ((continuous_const.max continuous_norm).inv₀ fun _ ↦
      (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul continuous_id
  (hy.prodMk hy.norm).subtype_mk _
private lemma diskToConicSurface_fst {d : ℕ} (p : conicSurface d) :
    diskToConicSurface d p.1.1 = p := by
  rw [diskToConicSurface_of_mem (mem_closedBall_zero_iff.mpr (p.2.1.symm ▸ p.2.2.2))]
  exact Subtype.ext (Prod.ext rfl p.2.1)

/-- Integral representation of `conicChebyshevMeasure` via `conicChebyshevWeight` over the
base disk $\mathbb{B}^2$. -/
theorem integral_conicChebyshevMeasure_eq_weighted_volume
    {g : conicSurface 2 → ℝ} (hg : Continuous g) :
    ∫ p, g p ∂conicChebyshevMeasure =
      ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ((1 / (4 * Real.pi)) * conicChebyshevWeight ‖x‖) * g (diskToConicSurface 2 x) := by
  have hfst_m : Measurable (fun p : conicSurface 2 ↦ p.1.1) :=
    (continuous_fst.comp continuous_subtype_val).measurable
  have hsec : (conicChebyshevMeasure.map (fun p : conicSurface 2 ↦ p.1.1)).map
      (diskToConicSurface 2) = conicChebyshevMeasure := by
    rw [Measure.map_map (continuous_diskToConicSurface 2).measurable hfst_m,
      show diskToConicSurface 2 ∘ (fun p : conicSurface 2 ↦ p.1.1) = id from
        funext diskToConicSurface_fst, Measure.map_id]
  have hw_meas : Measurable (fun x : E2 ↦
      ENNReal.ofReal ((1 / (4 * Real.pi)) * conicChebyshevWeight ‖x‖)) :=
    (measurable_const.mul (measurable_conicChebyshevWeight.comp
      continuous_norm.measurable)).ennreal_ofReal
  conv_lhs => rw [← hsec]
  rw [integral_map (continuous_diskToConicSurface 2).measurable.aemeasurable
      hg.aestronglyMeasurable, map_fst_conicChebyshevMeasure,
    integral_withDensity_eq_integral_toReal_smul hw_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun isClosed_closedBall.measurableSet fun x hx ↦ ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity)
    (conicChebyshevWeight_nonneg (norm_nonneg _) (mem_closedBall_zero_iff.mp hx))), smul_eq_mul]

/-- Ambient set-integral representation of `conicChebyshevMeasure` via `conicChebyshevWeight`
over the closed unit disk $\mathbb{B}^2 \subset \mathbb{R}^2$. -/
theorem integral_conicChebyshevMeasure_eq_setIntegral
    {g : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (hg : ContinuousOn g (conicSurface 2)) :
    ∫ p, g p.1 ∂conicChebyshevMeasure =
      ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ((1 / (4 * Real.pi)) * conicChebyshevWeight ‖x‖) * g (x, ‖x‖) := by
  rw [integral_conicChebyshevMeasure_eq_weighted_volume (g := fun p ↦ g p.1)
    (hg.comp_continuous continuous_subtype_val fun p ↦ p.2)]
  exact setIntegral_congr_fun isClosed_closedBall.measurableSet fun x hx ↦ by
    rw [diskToConicSurface_of_mem hx]

/-- Unweighted base-disk projection measure on $\mathbb{V}_0^3$, pushing forward Lebesgue
volume restricted to $\mathbb{B}^2$ along `diskToConicSurface 2`. -/
def conicSurfaceBaseMeasure : Measure (conicSurface 2) :=
  (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).map (diskToConicSurface 2)
theorem conicSurfaceBaseMeasure_def : conicSurfaceBaseMeasure =
    (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).map
      (diskToConicSurface 2) := by rfl

/-- On $\mathbb{V}_0^3$, `conicChebyshevMeasure` equals `conicSurfaceBaseMeasure` weighted by
$\frac{1}{4\pi} w_{-1}(t)$. -/
theorem conicChebyshevMeasure_eq_withDensity :
    conicChebyshevMeasure = conicSurfaceBaseMeasure.withDensity
      (fun p ↦ ENNReal.ofReal ((1 / (4 * Real.pi)) * conicChebyshevWeight p.1.2)) := by
  have hw_meas : Measurable (fun p : conicSurface 2 ↦
      ENNReal.ofReal ((1 / (4 * Real.pi)) * conicChebyshevWeight p.1.2)) :=
    (measurable_const.mul (measurable_conicChebyshevWeight.comp
      (continuous_snd.comp continuous_subtype_val).measurable)).ennreal_ofReal
  have hfst_m : Measurable (fun p : conicSurface 2 ↦ p.1.1) :=
    (continuous_fst.comp continuous_subtype_val).measurable
  refine Measure.ext fun s hs ↦ ?_
  have hsec : conicChebyshevMeasure s = (conicChebyshevMeasure.map
      (fun p : conicSurface 2 ↦ p.1.1)) (diskToConicSurface 2 ⁻¹' s) := by
    rw [Measure.map_apply hfst_m ((continuous_diskToConicSurface 2).measurable hs)]
    congr 1; ext p; simp [diskToConicSurface_fst]
  rw [hsec, map_fst_conicChebyshevMeasure,
    withDensity_apply _ ((continuous_diskToConicSurface 2).measurable hs),
    withDensity_apply _ hs, conicSurfaceBaseMeasure_def,
    setLIntegral_map hs hw_meas (continuous_diskToConicSurface 2).measurable,
    Measure.restrict_restrict ((continuous_diskToConicSurface 2).measurable hs)]
  exact setLIntegral_congr_fun
    (((continuous_diskToConicSurface 2).measurable hs).inter isClosed_closedBall.measurableSet)
    fun x hx ↦ by rw [diskToConicSurface_of_mem hx.2]

/-- Linear evaluation map restricting `MvPolynomial (Fin 3) ℝ` to `conicSurface 2`. -/
def conicEvalLM : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] (conicSurface 2 → ℝ) where
  toFun P p := MvPolynomial.eval ![p.1.1 0, p.1.1 1, p.1.2] P
  map_add' P Q := by ext p; simp
  map_smul' c P := by ext p; simp
@[simp] theorem conicEvalLM_apply (P : MvPolynomial (Fin 3) ℝ) (p : conicSurface 2) :
    conicEvalLM P p = MvPolynomial.eval ![p.1.1 0, p.1.1 1, p.1.2] P := by rfl

/-- Submodule $\mathcal{P}_n(\mathbb{V}_0^3)$ of polynomials of total degree $\le n$ restricted to
$\mathbb{V}_0^3$. -/
def conicPolySubmodule (n : ℕ) : Submodule ℝ (conicSurface 2 → ℝ) :=
  (MvPolynomial.restrictTotalDegree (Fin 3) ℝ n).map conicEvalLM
theorem conicPolySubmodule_def (n : ℕ) : conicPolySubmodule n =
    (MvPolynomial.restrictTotalDegree (Fin 3) ℝ n).map conicEvalLM := by rfl
@[simp, grind =] theorem mem_conicPolySubmodule_iff {n : ℕ} {Q : conicSurface 2 → ℝ} :
    Q ∈ conicPolySubmodule n ↔ ∃ P : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ n ∧
      ∀ p : conicSurface 2, Q p = MvPolynomial.eval ![p.1.1 0, p.1.1 1, p.1.2] P := by
  rw [conicPolySubmodule_def, Submodule.mem_map]
  exact ⟨fun ⟨P, hP, hPQ⟩ ↦ ⟨P, (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hP,
      fun p ↦ (congrFun hPQ p).symm⟩,
    fun ⟨P, hP, hPQ⟩ ↦ ⟨P, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hP,
      funext fun p ↦ (hPQ p).symm⟩⟩

private lemma continuous_of_mem_conicPolySubmodule {n : ℕ} {Q : conicSurface 2 → ℝ}
    (hQ : Q ∈ conicPolySubmodule n) : Continuous Q := by
  obtain ⟨P, _, hPQ⟩ := mem_conicPolySubmodule_iff.mp hQ; rw [funext hPQ]
  refine (continuous_mvPolynomial_eval_pi P).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
      (continuous_fst.comp continuous_subtype_val)
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
      (continuous_fst.comp continuous_subtype_val)
  · exact continuous_snd.comp continuous_subtype_val
private lemma int_conic {f : conicSurface 2 → ℝ} (hf : Continuous f) :
    Integrable f conicChebyshevMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private lemma int_sph {f : sphere (0 : E3) 1 → ℝ} (hf : Continuous f) :
    Integrable f (TauCeti.Probability.uniformSphereMeasure E3) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private lemma unitSphereEquiv_mp (L : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving L.unitSphereEquiv (TauCeti.Probability.uniformSphereMeasure E3)
      (TauCeti.Probability.uniformSphereMeasure E3) ∧ MeasurableEmbedding L.unitSphereEquiv := by
  refine ⟨⟨L.isometry_unitSphereEquiv.continuous.measurable, ?_⟩,
    L.isometry_unitSphereEquiv.continuous.measurableEmbedding L.unitSphereEquiv.injective⟩
  rw [show ⇑L.unitSphereEquiv = Subtype.map L fun x hx ↦ (L.map_mem_unitSphere_iff x).mpr hx
    from funext fun η ↦ Subtype.ext (L.coe_unitSphereEquiv_apply η)]
  exact L.map_uniformSphereMeasure

/-- Orthogonal polynomial space $\mathcal{V}_n(\mathbb{V}_0^3)$ with respect to
`conicChebyshevMeasure`. -/
def conicOrthoPolySubmodule (n : ℕ) : Submodule ℝ (conicSurface 2 → ℝ) where
  carrier := {Q | Q ∈ conicPolySubmodule n ∧
    ∀ m < n, ∀ R ∈ conicPolySubmodule m, ∫ p, Q p * R p ∂conicChebyshevMeasure = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ _ _ ↦ by simp⟩
  add_mem' {Q₁ Q₂} h₁ h₂ := ⟨Submodule.add_mem _ h₁.1 h₂.1, fun m hm R hR ↦ by
    change ∫ p, (Q₁ p + Q₂ p) * R p ∂conicChebyshevMeasure = 0
    rw [show (fun p ↦ (Q₁ p + Q₂ p) * R p) = fun p ↦ Q₁ p * R p + Q₂ p * R p from
        funext fun _ ↦ add_mul _ _ _,
      integral_add (f := fun p ↦ Q₁ p * R p) (g := fun p ↦ Q₂ p * R p)
        (int_conic ((continuous_of_mem_conicPolySubmodule h₁.1).mul
          (continuous_of_mem_conicPolySubmodule hR)))
        (int_conic ((continuous_of_mem_conicPolySubmodule h₂.1).mul
          (continuous_of_mem_conicPolySubmodule hR))),
      h₁.2 m hm R hR, h₂.2 m hm R hR, add_zero]⟩
  smul_mem' c {Q} hQ := ⟨Submodule.smul_mem _ c hQ.1, fun m hm R hR ↦ by
    change ∫ p, (c * Q p) * R p ∂conicChebyshevMeasure = 0
    simp_rw [mul_assoc]; rw [integral_const_mul, hQ.2 m hm R hR, mul_zero]⟩
theorem conicOrthoPolySubmodule_def (n : ℕ) :
    (conicOrthoPolySubmodule n : Set (conicSurface 2 → ℝ)) =
      {Q | Q ∈ conicPolySubmodule n ∧ ∀ m < n, ∀ R ∈ conicPolySubmodule m,
        ∫ p, Q p * R p ∂conicChebyshevMeasure = 0} := by rfl
@[simp, grind =] theorem mem_conicOrthoPolySubmodule_iff {n : ℕ} {Q : conicSurface 2 → ℝ} :
    Q ∈ conicOrthoPolySubmodule n ↔ Q ∈ conicPolySubmodule n ∧
      ∀ m < n, ∀ R ∈ conicPolySubmodule m, ∫ p, Q p * R p ∂conicChebyshevMeasure = 0 := by rfl

/-- One of the 4 branch kernels $\mathsf{P}_n^{\pm,\pm}$ on $\mathbb{V}_0^3$ with the signs
outside the square root and degree `2 * n`. -/
def conicBranchKernel (n : ℕ) (s₁ s₂ : Bool) (p q : conicSurface 2) : ℝ :=
  (scaledGegenbauerPoly ℝ (1 / 2 : ℝ) (2 * n)).eval
    ((if s₁ then (-1 : ℝ) else 1) * Real.sqrt ((p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2) +
      (if s₂ then (-1 : ℝ) else 1) * (Real.sqrt (1 - p.1.2) * Real.sqrt (1 - q.1.2)))
theorem conicBranchKernel_def (n : ℕ) (s₁ s₂ : Bool) (p q : conicSurface 2) :
    conicBranchKernel n s₁ s₂ p q = (scaledGegenbauerPoly ℝ (1 / 2 : ℝ) (2 * n)).eval
      ((if s₁ then (-1 : ℝ) else 1) * Real.sqrt ((p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2) +
        (if s₂ then (-1 : ℝ) else 1) * (Real.sqrt (1 - p.1.2) * Real.sqrt (1 - q.1.2))) := by rfl
@[simp, grind =] theorem conicBranchKernel_apply (n : ℕ) (s₁ s₂ : Bool) (p q : conicSurface 2) :
    conicBranchKernel n s₁ s₂ p q = (scaledGegenbauerPoly ℝ (1 / 2 : ℝ) (2 * n)).eval
      ((if s₁ then (-1 : ℝ) else 1) * Real.sqrt ((p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2) +
        (if s₂ then (-1 : ℝ) else 1) * (Real.sqrt (1 - p.1.2) * Real.sqrt (1 - q.1.2))) := by rfl

/-- Candidate reproducing kernel with $\pm$ placed inside the square root. -/
def paperConicReprodKernel (n : ℕ) (p q : conicSurface 2) : ℝ :=
  (1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool,
    (scaledGegenbauerPoly ℝ (1 / 2 : ℝ) (2 * n)).eval
      (Real.sqrt ((p.1.2 * q.1.2 + (if s₁ then (-1 : ℝ) else 1) * ⟪p.1.1, q.1.1⟫) / 2) +
        (if s₂ then (-1 : ℝ) else 1) * (Real.sqrt (1 - p.1.2) * Real.sqrt (1 - q.1.2)))
theorem paperConicReprodKernel_def (n : ℕ) (p q : conicSurface 2) : paperConicReprodKernel n p q =
    (1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool,
      (scaledGegenbauerPoly ℝ (1 / 2 : ℝ) (2 * n)).eval
        (Real.sqrt ((p.1.2 * q.1.2 + (if s₁ then (-1 : ℝ) else 1) * ⟪p.1.1, q.1.1⟫) / 2) +
          (if s₂ then (-1 : ℝ) else 1) *
            (Real.sqrt (1 - p.1.2) * Real.sqrt (1 - q.1.2))) := by rfl
@[simp, grind =] theorem paperConicReprodKernel_apply (n : ℕ) (p q : conicSurface 2) :
    paperConicReprodKernel n p q = (1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool,
      (scaledGegenbauerPoly ℝ (1 / 2 : ℝ) (2 * n)).eval
        (Real.sqrt ((p.1.2 * q.1.2 + (if s₁ then (-1 : ℝ) else 1) * ⟪p.1.1, q.1.1⟫) / 2) +
          (if s₂ then (-1 : ℝ) else 1) *
            (Real.sqrt (1 - p.1.2) * Real.sqrt (1 - q.1.2))) := by rfl

private def swapZeroOneIso : E3 ≃ₗᵢ[ℝ] E3 where
  toFun v := WithLp.toLp 2 ![v 1, v 0, v 2]; invFun v := WithLp.toLp 2 ![v 1, v 0, v 2]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]; congr 1
    change v 1 ^ 2 + v 0 ^ 2 + v 2 ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2; ring
private lemma integral_mul_fst_zero_eq_zero_of_swap_inv {g : conicSurface 2 → ℝ}
    (hg_cont : Continuous g)
    (hg_inv : ∀ η : sphere (0 : E3) 1,
      g (sphereToConicSurface (swapZeroOneIso.unitSphereEquiv η)) = g (sphereToConicSurface η)) :
    ∫ p, p.1.1 0 * g p ∂conicChebyshevMeasure = 0 := by
  let Q0 : conicSurface 2 → ℝ := fun p ↦ p.1.1 0
  have hcont : Continuous (fun p ↦ Q0 p * g p) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
      (continuous_fst.comp continuous_subtype_val)).mul hg_cont
  change ∫ p, Q0 p * g p ∂conicChebyshevMeasure = 0
  rw [conicChebyshevMeasure_def,
    integral_map continuous_sphereToConicSurface.measurable.aemeasurable
      hcont.aestronglyMeasurable]
  obtain ⟨hmp, hemb⟩ := unitSphereEquiv_mp swapZeroOneIso
  have hflip : ∫ η, Q0 (sphereToConicSurface η) * g (sphereToConicSurface η)
        ∂TauCeti.Probability.uniformSphereMeasure E3 =
      ∫ η, -(Q0 (sphereToConicSurface η) * g (sphereToConicSurface η))
        ∂TauCeti.Probability.uniformSphereMeasure E3 := by
    conv_lhs => rw [← hmp.integral_comp hemb]
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_); dsimp only [Function.comp_apply]
    rw [hg_inv η]
    have h0 : (swapZeroOneIso.unitSphereEquiv η : E3) 0 = (η : E3) 1 := by
      rw [swapZeroOneIso.coe_unitSphereEquiv_apply η]; rfl
    have h1 : (swapZeroOneIso.unitSphereEquiv η : E3) 1 = (η : E3) 0 := by
      rw [swapZeroOneIso.coe_unitSphereEquiv_apply η]; rfl
    simp only [Q0, coe_sphereToConicSurface_fst_zero, h0, h1]; ring
  rw [integral_neg] at hflip; linarith

/-- **Counterexample to the literal inner-$\pm$ kernel**: at `n = 1`, `Q(x, t) = x 0` lies in
`conicOrthoPolySubmodule 1`, yet `paperConicReprodKernel 1` integrates against it to
`0 ≠ 1 = Q p₀` and therefore fails `IsReproducingKernelOn`. -/
theorem conicSurface_paperAdditionKernel_counterexample :
    let Q : conicSurface 2 → ℝ := fun p ↦ p.1.1 0
    let p₀ : conicSurface 2 := ⟨(WithLp.toLp 2 ![1, 0], 1),
      ⟨by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num, by norm_num⟩⟩
    Q ∈ conicOrthoPolySubmodule 1 ∧ Q p₀ = 1 ∧
      ∫ q, paperConicReprodKernel 1 p₀ q * Q q ∂conicChebyshevMeasure = 0 ∧
      ∫ q, paperConicReprodKernel 1 p₀ q * Q q ∂conicChebyshevMeasure ≠ Q p₀ ∧
      ¬ IsReproducingKernelOn (conicOrthoPolySubmodule 1) conicChebyshevMeasure
        (paperConicReprodKernel 1) := by
  intro Q p₀
  have hQ_poly : Q ∈ conicPolySubmodule 1 :=
    mem_conicPolySubmodule_iff.mpr ⟨MvPolynomial.X 0, by simp, fun p ↦ by simp [Q]⟩
  have hQ_orth : Q ∈ conicOrthoPolySubmodule 1 := by
    refine mem_conicOrthoPolySubmodule_iff.mpr ⟨hQ_poly, fun m hm R hR ↦ ?_⟩
    obtain rfl : m = 0 := by omega
    obtain ⟨P, hP_deg, hPR⟩ := mem_conicPolySubmodule_iff.mp hR
    have hP0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hP_deg)
    let c : ℝ := P.coeff 0
    have hRc : R = fun _ ↦ c := funext fun p ↦ by rw [hPR p, hP0, MvPolynomial.eval_C]
    rw [hRc]; exact integral_mul_fst_zero_eq_zero_of_swap_inv continuous_const fun _ ↦ rfl
  have hQp0 : Q p₀ = 1 := rfl
  have hK_eval (q : conicSurface 2) :
      paperConicReprodKernel 1 p₀ q = (15 / 4 : ℝ) * q.1.2 - 5 / 2 := by
    rw [paperConicReprodKernel_apply]
    have hZ2 (u : ℝ) : (scaledGegenbauerPoly ℝ (1 / 2 : ℝ) (2 * 1)).eval u =
        (15 / 2 : ℝ) * u ^ 2 - 5 / 2 := by
      rw [eval_scaledGegenbauerPoly, Polynomial.gegenbauerPoly_half_two]
      simp [Polynomial.eval_sub, Polynomial.eval_mul]; norm_num; ring
    have hin : ⟪p₀.1.1, q.1.1⟫ = q.1.1 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p₀]
    simp_rw [hZ2, show p₀.1.2 = 1 from rfl, hin]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, sub_self,
      Real.sqrt_zero, zero_mul, mul_zero, add_zero, one_mul, neg_one_mul]
    rw [show q.1.2 + -q.1.1 0 = q.1.2 - q.1.1 0 by ring,
      Real.sq_sqrt (div_nonneg (conicSurface_snd_add_nonneg q) (by norm_num)),
      Real.sq_sqrt (div_nonneg (conicSurface_snd_sub_nonneg q) (by norm_num))]; ring
  have hint_zero : ∫ q, paperConicReprodKernel 1 p₀ q * Q q ∂conicChebyshevMeasure = 0 := by
    rw [show (fun q : conicSurface 2 ↦ paperConicReprodKernel 1 p₀ q * Q q) =
      fun q ↦ q.1.1 0 * ((15 / 4 : ℝ) * q.1.2 - 5 / 2) by ext q; rw [hK_eval q]; dsimp [Q]; ring]
    refine integral_mul_fst_zero_eq_zero_of_swap_inv
      ((continuous_const.mul (continuous_snd.comp continuous_subtype_val)).sub continuous_const)
      fun η ↦ ?_
    have h2 : ((swapZeroOneIso.unitSphereEquiv η : E3) 2) = (η : E3) 2 := by
      rw [swapZeroOneIso.coe_unitSphereEquiv_apply η]; rfl
    simp only [coe_sphereToConicSurface_snd, h2]
  refine ⟨hQ_orth, hQp0, hint_zero, by rw [hint_zero, hQp0]; norm_num, fun hrep ↦ ?_⟩
  have h0 := hrep.integral_mul hQ_orth p₀; rw [hint_zero, hQp0] at h0; norm_num at h0

/-- **Non-PSD counterexample for $\mathsf{P}_1^{+,+}$**: `conicBranchKernel 1 false false` is not
positive semidefinite on full $\mathbb{V}_0^3$. -/
theorem not_posSemidef_conicBranchPlusPlus_one :
    ¬ Matrix.PosSemidef (conicBranchKernel 1 false false) := by
  intro hpsd
  have hval (p q : conicSurface 2) : conicBranchKernel 1 false false p q =
      5 * (Polynomial.gegenbauerPoly ℝ (1 / 2) 2).eval (conicSurfaceCosDist 2 p q) := by
    rw [conicBranchKernel_apply]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul,
      eval_scaledGegenbauerPoly, conicSurfaceCosDist_def]; norm_num
  refine not_isPosDefOnDomain_conicSurface_legendre_two
    ((isPosDefOnDomain_iff_sum_nonneg (conicSurfaceCosDist_symm 2)).mpr
      ⟨(Polynomial.gegenbauerPoly ℝ (1 / 2) 2).continuous.continuousOn, fun N x _ c ↦ ?_⟩)
  have hsum := ((TauCeti.posSemidef_iff_finite_sum).mp hpsd).2 (ι := Fin N) x c
  simp only [star_trivial, hval] at hsum
  have hfac : ∑ i : Fin N, ∑ j : Fin N, c i * (5 * (Polynomial.gegenbauerPoly ℝ (1 / 2) 2).eval
        (conicSurfaceCosDist 2 (x i) (x j))) * c j =
      5 * ∑ i : Fin N, ∑ j : Fin N, c i * (Polynomial.gegenbauerPoly ℝ (1 / 2) 2).eval
        (conicSurfaceCosDist 2 (x i) (x j)) * c j := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfac] at hsum; linarith

/-- Repaired reproducing kernel $\mathsf{P}_n(w_{-1}; p, q)$ of $\mathcal{V}_n(\mathbb{V}_0^3)$
defined by averaging `conicBranchKernel n s₁ s₂` over all 4 sign choices `(s₁, s₂) ∈ Bool × Bool`.
-/
def conicReprodKernel (n : ℕ) (p q : conicSurface 2) : ℝ :=
  (1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool, conicBranchKernel n s₁ s₂ p q
theorem conicReprodKernel_def (n : ℕ) (p q : conicSurface 2) : conicReprodKernel n p q =
    (1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool, conicBranchKernel n s₁ s₂ p q := by rfl
@[simp, grind =] theorem conicReprodKernel_apply (n : ℕ) (p q : conicSurface 2) :
    conicReprodKernel n p q =
      (1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool, conicBranchKernel n s₁ s₂ p q := by rfl

/-- Equivalent 2-branch form of `conicReprodKernel` using evenness of $Z_{2n}^{1/2}$. -/
theorem conicReprodKernel_eq_two_branch (n : ℕ) (p q : conicSurface 2) :
    conicReprodKernel n p q = (1 / 2 : ℝ) *
      ((scaledGegenbauerPoly ℝ (1 / 2 : ℝ) (2 * n)).eval
          (Real.sqrt ((p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2) +
            Real.sqrt (1 - p.1.2) * Real.sqrt (1 - q.1.2)) +
        (scaledGegenbauerPoly ℝ (1 / 2 : ℝ) (2 * n)).eval
          (Real.sqrt ((p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2) -
            Real.sqrt (1 - p.1.2) * Real.sqrt (1 - q.1.2))) := by
  have hev (u : ℝ) : (scaledGegenbauerPoly ℝ (1 / 2 : ℝ) (2 * n)).eval (-u) =
      (scaledGegenbauerPoly ℝ (1 / 2 : ℝ) (2 * n)).eval u := by
    rw [scaledGegenbauerPoly_eval_neg, (even_two_mul n).neg_one_pow, one_mul]
  rw [conicReprodKernel_apply]; simp only [Fintype.sum_bool, conicBranchKernel_apply, ↓reduceIte,
    Bool.false_eq_true, one_mul, neg_one_mul]
  set r1 := Real.sqrt ((p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2)
  set r2 := Real.sqrt (1 - p.1.2) * Real.sqrt (1 - q.1.2)
  rw [show -r1 + r2 = -(r1 - r2) by ring, show -r1 + -r2 = -(r1 + r2) by ring,
    show r1 + -r2 = r1 - r2 by ring, hev (r1 - r2), hev (r1 + r2)]; ring

/-- Synchronous reflection $(\pm \xi_0, \pm \xi_1, \pm \xi_2)$ on $\mathbb{R}^3$. -/
def syncReflect (s₁ s₂ : Bool) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(if s₁ then (-1 : ℝ) else 1) * v 0,
    (if s₁ then (-1 : ℝ) else 1) * v 1, (if s₂ then (-1 : ℝ) else 1) * v 2]
theorem syncReflect_def (s₁ s₂ : Bool) (v : EuclideanSpace ℝ (Fin 3)) :
    syncReflect s₁ s₂ v = WithLp.toLp 2 ![(if s₁ then (-1 : ℝ) else 1) * v 0,
      (if s₁ then (-1 : ℝ) else 1) * v 1, (if s₂ then (-1 : ℝ) else 1) * v 2] := by rfl
@[simp] theorem syncReflect_apply_zero (s₁ s₂ : Bool) (v : EuclideanSpace ℝ (Fin 3)) :
    syncReflect s₁ s₂ v 0 = (if s₁ then (-1 : ℝ) else 1) * v 0 := by rfl
@[simp] theorem syncReflect_apply_one (s₁ s₂ : Bool) (v : EuclideanSpace ℝ (Fin 3)) :
    syncReflect s₁ s₂ v 1 = (if s₁ then (-1 : ℝ) else 1) * v 1 := by rfl
@[simp] theorem syncReflect_apply_two (s₁ s₂ : Bool) (v : EuclideanSpace ℝ (Fin 3)) :
    syncReflect s₁ s₂ v 2 = (if s₂ then (-1 : ℝ) else 1) * v 2 := by rfl

private abbrev syncReflectIso (s₁ s₂ : Bool) : E3 ≃ₗᵢ[ℝ] E3 := coordFlipIso ![s₁, s₁, s₂]
private lemma coe_syncReflectIso_unitSphere (s₁ s₂ : Bool) (η : sphere (0 : E3) 1) :
    ((syncReflectIso s₁ s₂).unitSphereEquiv η : E3) = syncReflect s₁ s₂ (η : E3) :=
  ((syncReflectIso s₁ s₂).coe_unitSphereEquiv_apply η).trans (by ext i; fin_cases i <;> rfl)
private lemma conicReprodKernel_symm (n : ℕ) (p q : conicSurface 2) :
    conicReprodKernel n p q = conicReprodKernel n q p := by
  rw [conicReprodKernel_eq_two_branch, conicReprodKernel_eq_two_branch, mul_comm p.1.2 q.1.2,
    real_inner_comm, mul_comm (Real.sqrt (1 - p.1.2))]

/-- Spherical lift of `conicReprodKernel n` via synchronous reflections `syncReflect s₁ s₂`. -/
theorem conicReprodKernel_comp_sphereTo (n : ℕ)
    (ξ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    conicReprodKernel n (sphereToConicSurface ξ) (sphereToConicSurface η) =
      (1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool,
        (scaledGegenbauerPoly ℝ (1 / 2 : ℝ) (2 * n)).eval
          ⟪(ξ : EuclideanSpace ℝ (Fin 3)),
            syncReflect s₁ s₂ (η : EuclideanSpace ℝ (Fin 3))⟫ := by
  let a : ℝ := (ξ : E3) 0 * (η : E3) 0 + (ξ : E3) 1 * (η : E3) 1
  let b : ℝ := (ξ : E3) 2 * (η : E3) 2
  have h1 := sphere_three_norm_sq ξ; have h2 := sphere_three_norm_sq η
  have hsqrt1 : Real.sqrt (((sphereToConicSurface ξ).1.2 * (sphereToConicSurface η).1.2 +
      ⟪(sphereToConicSurface ξ).1.1, (sphereToConicSurface η).1.1⟫) / 2) = |a| := by
    rw [show ((sphereToConicSurface ξ).1.2 * (sphereToConicSurface η).1.2 +
        ⟪(sphereToConicSurface ξ).1.1, (sphereToConicSurface η).1.1⟫) / 2 = a ^ 2 by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [coe_sphereToConicSurface_snd, coe_sphereToConicSurface_fst_zero,
        coe_sphereToConicSurface_fst_one, RCLike.inner_apply, conj_trivial]
      rw [show 1 - ((ξ : E3) 2) ^ 2 = ((ξ : E3) 0) ^ 2 + ((ξ : E3) 1) ^ 2 by linarith,
        show 1 - ((η : E3) 2) ^ 2 = ((η : E3) 0) ^ 2 + ((η : E3) 1) ^ 2 by linarith]
      dsimp only [a]; ring, Real.sqrt_sq_eq_abs]
  have hsqrt2 : Real.sqrt (1 - (sphereToConicSurface ξ).1.2) *
      Real.sqrt (1 - (sphereToConicSurface η).1.2) = |b| := by
    simp only [coe_sphereToConicSurface_snd, sub_sub_cancel, Real.sqrt_sq_eq_abs, ← abs_mul]; rfl
  have hin (s₁ s₂ : Bool) : ⟪(ξ : E3), syncReflect s₁ s₂ (η : E3)⟫ =
      (if s₁ then (-1 : ℝ) else 1) * a + (if s₂ then (-1 : ℝ) else 1) * b := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [syncReflect_apply_zero, syncReflect_apply_one, syncReflect_apply_two,
      RCLike.inner_apply, conj_trivial]; dsimp only [a, b]; ring
  rw [conicReprodKernel_apply]; congr 1; simp_rw [conicBranchKernel_apply, hsqrt1, hsqrt2, hin]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
    rw [ha, hb] <;> ring_nf

private lemma totalDegree_lin_le (c0 c1 c2 c3 : ℝ) :
    (MvPolynomial.C c0 + MvPolynomial.C c1 * MvPolynomial.X 0 +
      MvPolynomial.C c2 * MvPolynomial.X 1 +
      MvPolynomial.C c3 * MvPolynomial.X (2 : Fin 3)).totalDegree ≤ 1 := by
  have hCX (c : ℝ) (i : Fin 3) : (MvPolynomial.C c * MvPolynomial.X i).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
    (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (hCX _ 0)))
      (hCX _ 1))) (hCX _ 2))
private lemma totalDegree_C_mul_le {n : ℕ} (c : ℝ) {A : MvPolynomial (Fin 3) ℝ}
    (hA : A.totalDegree ≤ n) : (MvPolynomial.C c * A).totalDegree ≤ n :=
  (MvPolynomial.totalDegree_mul _ _).trans
    (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hA)
private lemma totalDegree_mul_pow_le {a b k : ℕ} {A B : MvPolynomial (Fin 3) ℝ}
    (hA : A.totalDegree ≤ a) (hB : B.totalDegree ≤ b) :
    (A * B ^ k).totalDegree ≤ a + k * b :=
  (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hA
    ((MvPolynomial.totalDegree_pow _ k).trans (Nat.mul_le_mul_left k hB)))

private lemma conicReprodKernel_slice_mem_poly (n : ℕ) (q : conicSurface 2) :
    (fun p ↦ conicReprodKernel n p q) ∈ conicPolySubmodule n := by
  let Z := scaledGegenbauerPoly ℝ (1 / 2 : ℝ) (2 * n)
  obtain ⟨g, hg_deg, hg_eval⟩ := exists_even_pow_decomp (p := Z)
    (by rw [scaledGegenbauerPoly_comp_neg_X, (even_two_mul n).neg_one_pow, one_smul])
  have hg_le : g.natDegree ≤ n := by
    have hZ : Z.natDegree ≤ 2 * n := natDegree_scaledGegenbauerPoly_le ℝ (1 / 2 : ℝ) (2 * n)
    omega
  obtain ⟨R, hR_deg, hR_eval⟩ := exists_mvPolynomial_half_add_sub g
  let A : MvPolynomial (Fin 3) ℝ := MvPolynomial.C (1 - q.1.2) +
    MvPolynomial.C (q.1.1 0 / 2) * MvPolynomial.X 0 +
    MvPolynomial.C (q.1.1 1 / 2) * MvPolynomial.X 1 +
    MvPolynomial.C (q.1.2 / 2 - (1 - q.1.2)) * MvPolynomial.X 2
  let Lq : MvPolynomial (Fin 3) ℝ := MvPolynomial.C 0 +
    MvPolynomial.C (q.1.1 0) * MvPolynomial.X 0 +
    MvPolynomial.C (q.1.1 1) * MvPolynomial.X 1 + MvPolynomial.C q.1.2 * MvPolynomial.X 2
  let B2 : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C (2 * (1 - q.1.2)) * (1 - MvPolynomial.X 2) * Lq
  have hB2_deg : B2.totalDegree ≤ 2 := (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add (totalDegree_C_mul_le _ ((MvPolynomial.totalDegree_sub _ _).trans
      (max_le (by simp) (by simp)))) (totalDegree_lin_le _ _ _ _))
  let P : MvPolynomial (Fin 3) ℝ :=
    ∑ s ∈ R.support, MvPolynomial.C (R.coeff s) * A ^ s 0 * B2 ^ s 1
  refine mem_conicPolySubmodule_iff.mpr ⟨P, (MvPolynomial.totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun s hs ↦ ?_), fun p ↦ ?_⟩
  · have hs_le : s 0 + 2 * s 1 ≤ n := (hR_deg s hs).trans hg_le
    exact (totalDegree_mul_pow_le (totalDegree_mul_pow_le (MvPolynomial.totalDegree_C _).le
      (totalDegree_lin_le _ _ _ _)) hB2_deg).trans (by omega)
  · let a1 : ℝ := (p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2 + (1 - p.1.2) * (1 - q.1.2)
    let b1 : ℝ := 2 * Real.sqrt ((p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2) *
      (Real.sqrt (1 - p.1.2) * Real.sqrt (1 - q.1.2))
    have hin : ⟪p.1.1, q.1.1⟫ = p.1.1 0 * q.1.1 0 + p.1.1 1 * q.1.1 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
    have hA_ev : MvPolynomial.eval ![p.1.1 0, p.1.1 1, p.1.2] A = a1 := by
      dsimp only [A, a1]; simp [hin]; ring
    have hB_ev : MvPolynomial.eval ![p.1.1 0, p.1.1 1, p.1.2] B2 = b1 ^ 2 := by
      dsimp only [B2, Lq, b1]
      simp only [map_mul, map_sub, map_add, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [mul_pow, mul_pow, Real.sq_sqrt (conicSurface_rad_add_nonneg p q), mul_pow,
        Real.sq_sqrt (conicSurface_one_sub_snd_nonneg p),
        Real.sq_sqrt (conicSurface_one_sub_snd_nonneg q), hin]; ring
    have hpm (ε : ℝ) : (Real.sqrt ((p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2) +
          ε * (Real.sqrt (1 - p.1.2) * Real.sqrt (1 - q.1.2))) ^ 2 =
        (p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2 + ε ^ 2 * ((1 - p.1.2) * (1 - q.1.2)) + ε * b1 := by
      dsimp only [b1]
      linear_combination Real.sq_sqrt (conicSurface_rad_add_nonneg p q) +
        ε ^ 2 * (1 - q.1.2) * Real.sq_sqrt (conicSurface_one_sub_snd_nonneg p) +
        ε ^ 2 * Real.sqrt (1 - p.1.2) ^ 2 * Real.sq_sqrt (conicSurface_one_sub_snd_nonneg q)
    rw [conicReprodKernel_eq_two_branch, hg_eval, hg_eval,
      show (Real.sqrt ((p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2) +
          Real.sqrt (1 - p.1.2) * Real.sqrt (1 - q.1.2)) ^ 2 = a1 + b1 by simpa [a1] using hpm 1,
      show (Real.sqrt ((p.1.2 * q.1.2 + ⟪p.1.1, q.1.1⟫) / 2) -
          Real.sqrt (1 - p.1.2) * Real.sqrt (1 - q.1.2)) ^ 2 = a1 - b1 by
        simpa [a1, sub_eq_add_neg] using hpm (-1)]
    have hR := hR_eval a1 b1; rw [MvPolynomial.eval_eq'] at hR
    simp only [P, map_sum, map_mul, map_pow, MvPolynomial.eval_C, hA_ev, hB_ev]
    rw [show (1 / 2 : ℝ) * (g.eval (a1 + b1) + g.eval (a1 - b1)) =
        (g.eval (a1 + b1) + g.eval (a1 - b1)) / 2 by ring, hR]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc]
private lemma sphereToConicSurface_syncReflect (s₁ s₂ : Bool) (η : sphere (0 : E3) 1) :
    sphereToConicSurface ((syncReflectIso s₁ s₂).unitSphereEquiv η) = sphereToConicSurface η := by
  have hcoe (i : Fin 3) : ((syncReflectIso s₁ s₂).unitSphereEquiv η : E3) i =
      syncReflect s₁ s₂ (η : E3) i :=
    congrArg (fun v : E3 ↦ v i) (coe_syncReflectIso_unitSphere _ _ _)
  apply Subtype.ext; apply Prod.ext
  · ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, coe_sphereToConicSurface_fst_zero,
      coe_sphereToConicSurface_fst_one, hcoe 0, hcoe 1, syncReflect_apply_zero,
      syncReflect_apply_one, mul_pow] <;> cases s₁ <;> simp
  · simp only [coe_sphereToConicSurface_snd, hcoe 2, syncReflect_apply_two, mul_pow]
    cases s₂ <;> simp
private lemma exists_poly_fourFold_syncAvg (m : ℕ) (p : MvPolynomial (Fin 3) ℝ)
    (hp : p.totalDegree ≤ 2 * m + 1) :
    ∃ R : MvPolynomial (Fin 3) ℝ, R.totalDegree ≤ m ∧
      ∀ η : sphere (0 : E3) 1, (1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool,
          MvPolynomial.eval (syncReflect s₁ s₂ (η : E3)) p =
        MvPolynomial.eval ![(sphereToConicSurface η).1.1 0, (sphereToConicSurface η).1.1 1,
          (sphereToConicSurface η).1.2] R := by
  classical
  let Xsub := MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.X (2 : Fin 3) - MvPolynomial.X 0)
  let Xadd := MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.X (2 : Fin 3) + MvPolynomial.X 0)
  let Xhalf1 := MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X (1 : Fin 3)
  let Xone : MvPolynomial (Fin 3) ℝ := 1 - MvPolynomial.X 2
  have hXs : Xsub.totalDegree ≤ 1 :=
    totalDegree_C_mul_le _ ((MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp)))
  have hXa : Xadd.totalDegree ≤ 1 :=
    totalDegree_C_mul_le _ ((MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp)))
  have hXh : Xhalf1.totalDegree ≤ 1 := totalDegree_C_mul_le _ (by simp)
  have hXo : Xone.totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans (by simp)
  let term (s : Fin 3 →₀ ℕ) : MvPolynomial (Fin 3) ℝ :=
    if Even (s 0 + s 1) ∧ Even (s 2) then
      (if Even (s 0) then MvPolynomial.C (p.coeff s) else MvPolynomial.C (p.coeff s) * Xhalf1) *
        Xsub ^ (s 0 / 2) * Xadd ^ (s 1 / 2) * Xone ^ (s 2 / 2)
    else 0
  refine ⟨∑ s ∈ p.support, term s, (MvPolynomial.totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun s hs ↦ ?_), fun η ↦ ?_⟩
  · dsimp only [term]; by_cases hpar : Even (s 0 + s 1) ∧ Even (s 2)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpar h]
      have hs_le : s 0 + s 1 + s 2 ≤ 2 * m + 1 := by
        have h1 : s.sum (fun _ e ↦ e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hs
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at h1; omega
      by_cases hev0 : Even (s 0)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hev0 h]; rcases hpar.1.add hpar.2 with ⟨k, hk⟩
        exact (totalDegree_mul_pow_le (totalDegree_mul_pow_le (totalDegree_mul_pow_le
          (MvPolynomial.totalDegree_C _).le hXs) hXa) hXo).trans (by omega)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hev0]
        rcases Nat.not_even_iff_odd.mp hev0 with ⟨j, hj⟩
        rcases hpar.1 with ⟨r, hr⟩; rcases hpar.2 with ⟨l, hl⟩
        exact (totalDegree_mul_pow_le (totalDegree_mul_pow_le (totalDegree_mul_pow_le
          (totalDegree_C_mul_le _ hXh) hXs) hXa) hXo).trans (by omega)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpar, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  · have hns := sphere_three_norm_sq η
    let v : Fin 3 → ℝ := ![(sphereToConicSurface η).1.1 0, (sphereToConicSurface η).1.1 1,
      (sphereToConicSurface η).1.2]
    have hv_sub : MvPolynomial.eval v Xsub = ((η : E3) 0) ^ 2 := by simp [Xsub, v]; linarith
    have hv_add : MvPolynomial.eval v Xadd = ((η : E3) 1) ^ 2 := by simp [Xadd, v]; linarith
    have hv_h1 : MvPolynomial.eval v Xhalf1 = (η : E3) 0 * (η : E3) 1 := by simp [Xhalf1, v]; ring
    have hv_one : MvPolynomial.eval v Xone = ((η : E3) 2) ^ 2 := by simp [Xone, v]
    let T : Bool → Bool → (Fin 3 →₀ ℕ) → ℝ := fun s₁ s₂ s ↦ p.coeff s *
      ((if s₁ then (-1 : ℝ) else 1) ^ (s 0 + s 1) * (if s₂ then (-1 : ℝ) else 1) ^ (s 2) *
        ((η : E3) 0 ^ s 0 * (η : E3) 1 ^ s 1 * (η : E3) 2 ^ s 2))
    have hev_p (s₁ s₂ : Bool) : MvPolynomial.eval (syncReflect s₁ s₂ (η : E3)) p =
        ∑ s ∈ p.support, T s₁ s₂ s := by
      rw [MvPolynomial.eval_eq']; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Fin.prod_univ_three]
      simp only [T, syncReflect_apply_zero, syncReflect_apply_one, syncReflect_apply_two, mul_pow]
      rw [pow_add]; ring
    simp_rw [hev_p]
    calc (1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool, ∑ s ∈ p.support, T s₁ s₂ s
        = (1 / 4 : ℝ) * ∑ s ∈ p.support, ∑ s₁ : Bool, ∑ s₂ : Bool, T s₁ s₂ s := by
          congr 1; exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ s ∈ p.support, MvPolynomial.eval v (term s) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_; dsimp only [term]
          by_cases hpar : Even (s 0 + s 1) ∧ Even (s 2)
          · simp only [T, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_pow]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hpar h, hpar.1.neg_one_pow, hpar.2.neg_one_pow]
            by_cases hev0 : Even (s 0)
            · have hev1 : Even (s 1) := by
                rcases hev0 with ⟨j, hj⟩; rcases hpar.1 with ⟨r, hr⟩; exact ⟨r - j, by omega⟩
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hev0 h]
              simp only [map_mul, map_pow, MvPolynomial.eval_C, hv_sub, hv_add, hv_one, ← pow_mul,
                Nat.two_mul_div_two_of_even hev0, Nat.two_mul_div_two_of_even hev1,
                Nat.two_mul_div_two_of_even hpar.2]; ring
            · rcases Nat.not_even_iff_odd.mp hev0 with ⟨j, hj⟩
              rcases hpar.1 with ⟨r, hr⟩; rcases hpar.2 with ⟨l, hl⟩
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hev0]
              simp only [map_mul, map_pow, MvPolynomial.eval_C, hv_sub, hv_add, hv_h1, hv_one,
                ← pow_mul]
              rw [show s 0 / 2 = j by omega, show s 1 / 2 = r - j - 1 by omega,
                show s 2 / 2 = l by omega, hj, show s 1 = 2 * (r - j - 1) + 1 by omega, hl,
                pow_add, pow_add, pow_one, pow_one]; ring
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpar, map_zero,
              show (1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool, T s₁ s₂ s = (1 / 4 : ℝ) * p.coeff s *
                  ((η : E3) 0 ^ s 0 * (η : E3) 1 ^ s 1 * (η : E3) 2 ^ s 2) *
                  (((-1 : ℝ) ^ (s 0 + s 1) + 1) * ((-1 : ℝ) ^ s 2 + 1)) by
                simp only [T, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_pow]; ring,
              show ((-1 : ℝ) ^ (s 0 + s 1) + 1) * ((-1 : ℝ) ^ s 2 + 1) = 0 by
                rcases not_and_or.mp hpar with h1 | h2 <;>
                  [rw [(Nat.not_even_iff_odd.mp h1).neg_one_pow];
                    rw [(Nat.not_even_iff_odd.mp h2).neg_one_pow]] <;> ring, mul_zero]
      _ = MvPolynomial.eval v (∑ s ∈ p.support, term s) := by rw [map_sum]
private lemma exists_spherePoly_of_conicPoly {m : ℕ} {Q : conicSurface 2 → ℝ}
    (hQ : Q ∈ conicPolySubmodule m) :
    ∃ P' : MvPolynomial (Fin 3) ℝ, P'.totalDegree ≤ 2 * m ∧
      ∀ η : sphere (0 : E3) 1, MvPolynomial.sphereEval P' η = Q (sphereToConicSurface η) := by
  obtain ⟨P, hP_deg, hPQ⟩ := mem_conicPolySubmodule_iff.mp hQ
  let q0 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2
  let q1 : MvPolynomial (Fin 3) ℝ := MvPolynomial.C 2 * MvPolynomial.X 0 * MvPolynomial.X 1
  let q2 : MvPolynomial (Fin 3) ℝ := 1 - MvPolynomial.X 2 ^ 2
  have hd_pow (i : Fin 3) : (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simp)
  have hd0 : q0.totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (hd_pow 1) (hd_pow 0))
  have hd1 : q1.totalDegree ≤ 2 := (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
    (totalDegree_C_mul_le _ (MvPolynomial.totalDegree_X (0 : Fin 3)).le)
    (MvPolynomial.totalDegree_X (1 : Fin 3)).le)
  have hd2 : q2.totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (hd_pow 2))
  let P' : MvPolynomial (Fin 3) ℝ :=
    ∑ s ∈ P.support, MvPolynomial.C (P.coeff s) * q0 ^ s 0 * q1 ^ s 1 * q2 ^ s 2
  refine ⟨P', (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_),
    fun η ↦ ?_⟩
  · have hs_le : s 0 + s 1 + s 2 ≤ m := by
      have h1 : s.sum (fun _ e ↦ e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at h1; exact h1.trans hP_deg
    exact (totalDegree_mul_pow_le (totalDegree_mul_pow_le (totalDegree_mul_pow_le
      (MvPolynomial.totalDegree_C _).le hd0) hd1) hd2).trans (by omega)
  · rw [MvPolynomial.sphereEval_apply, hPQ]; conv_rhs => rw [MvPolynomial.eval_eq']
    simp only [P', q0, q1, q2, map_sum, map_mul, map_pow, map_sub, map_one,
      MvPolynomial.eval_C, MvPolynomial.eval_X, coe_sphereToConicSurface_fst_zero,
      coe_sphereToConicSurface_fst_one, coe_sphereToConicSurface_snd]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
private lemma integral_conic_eq_sphere {f : conicSurface 2 → ℝ} (hf : Continuous f) :
    ∫ p, f p ∂conicChebyshevMeasure =
      ∫ η : sphere (0 : E3) 1, f (sphereToConicSurface η)
        ∂TauCeti.Probability.uniformSphereMeasure E3 :=
  conicChebyshevMeasure_def ▸ integral_map continuous_sphereToConicSurface.measurable.aemeasurable
    hf.aestronglyMeasurable
private lemma integral_sphere_syncAvg (F : C(sphere (0 : E3) 1, ℝ))
    (f : Bool → Bool → sphere (0 : E3) 1 → ℝ) (hf : ∀ s₁ s₂, Continuous (f s₁ s₂)) :
    (1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool,
        ∫ η : sphere (0 : E3) 1, f s₁ s₂ η * F η ∂TauCeti.Probability.uniformSphereMeasure E3 =
      ∫ η : sphere (0 : E3) 1,
        ((1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool, f s₁ s₂ η) * F η
          ∂TauCeti.Probability.uniformSphereMeasure E3 := by
  have hi (s₁ s₂ : Bool) : Integrable (fun η ↦ f s₁ s₂ η * F η)
      (TauCeti.Probability.uniformSphereMeasure E3) := int_sph ((hf s₁ s₂).mul F.continuous)
  simp_rw [← integral_finsetSum Finset.univ fun s₂ _ ↦ hi _ s₂]
  rw [← integral_finsetSum Finset.univ fun s₁ _ ↦
    integrable_finsetSum Finset.univ fun s₂ _ ↦ hi s₁ s₂, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun η ↦ by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc])
private lemma integral_harm_sum_mul {N : ℕ} (H : C(sphere (0 : E3) 1, ℝ))
    (Yfam : ℕ → C(sphere (0 : E3) 1, ℝ)) :
    ∫ η : sphere (0 : E3) 1, H η * (∑ k ∈ Finset.range N, Yfam k) η
        ∂TauCeti.Probability.uniformSphereMeasure E3 =
      ∑ k ∈ Finset.range N, ∫ η : sphere (0 : E3) 1, H η * Yfam k η
        ∂TauCeti.Probability.uniformSphereMeasure E3 := by
  rw [show (fun η : sphere (0 : E3) 1 ↦ H η * (∑ k ∈ Finset.range N, Yfam k) η) =
      fun η ↦ ∑ k ∈ Finset.range N, H η * Yfam k η from funext fun _ ↦ by
        simp [ContinuousMap.coe_sum, Finset.sum_apply, Finset.mul_sum]]
  exact integral_finsetSum (Finset.range N) fun k _ ↦
    int_sph (H.continuous.mul (Yfam k).continuous)
private lemma sphereEval_comp_conic_mem_harmonic {n : ℕ} {Q : conicSurface 2 → ℝ}
    (hQ : Q ∈ conicOrthoPolySubmodule n) :
    ∃ Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) (2 * n),
      ∀ η : sphere (0 : E3) 1, Y η = Q (sphereToConicSurface η) := by
  let S2 := sphere (0 : E3) 1; let μS := TauCeti.Probability.uniformSphereMeasure E3
  have : μS.IsOpenPosMeasure := MvPolynomial.instIsOpenPosMeasureUniformSphereMeasure
  obtain ⟨hQ_poly, hQ_ortho⟩ := mem_conicOrthoPolySubmodule_iff.mp hQ
  obtain ⟨P', hP'_deg, hP'_eval⟩ := exists_spherePoly_of_conicPoly hQ_poly
  obtain ⟨Yfam, hYfam_mem, hYfam_sum⟩ := sphereEval_mem_le_exists_sum
    (MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule hP'_deg)
  have hortho_lt (k : ℕ) (hk : k < 2 * n) (H : C(S2, ℝ))
      (hH : H ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) k) :
      ∫ η : S2, MvPolynomial.sphereEval P' η * H η ∂μS = 0 := by
    obtain ⟨p, hp, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hH
    obtain ⟨Rpoly, hR_deg, hR_ev⟩ := exists_poly_fourFold_syncAvg (n - 1) p
      ((MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1.totalDegree_le.trans (by omega))
    let U (s₁ s₂ : Bool) : S2 → S2 := (syncReflectIso s₁ s₂).unitSphereEquiv
    have hflip (s₁ s₂ : Bool) :
        ∫ η : S2, MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p η ∂μS =
          ∫ η : S2, MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p (U s₁ s₂ η) ∂μS := by
      obtain ⟨hmp, hemb⟩ := unitSphereEquiv_mp (syncReflectIso s₁ s₂)
      conv_lhs => rw [← hmp.integral_comp hemb]
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_); dsimp only [Function.comp_apply]
      rw [hP'_eval, sphereToConicSurface_syncReflect, ← hP'_eval]
    have h4 : ∫ η : S2, MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p η ∂μS =
        (1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool,
          ∫ η : S2, MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p (U s₁ s₂ η) ∂μS := by
      simp_rw [← hflip]; simp only [Fintype.sum_bool]; ring
    have hswap : (1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool,
          ∫ η : S2, MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p (U s₁ s₂ η) ∂μS =
        ∫ η : S2, Q (sphereToConicSurface η) * MvPolynomial.eval
          ![(sphereToConicSurface η).1.1 0, (sphereToConicSurface η).1.1 1,
            (sphereToConicSurface η).1.2] Rpoly ∂μS := by
      have hi (s₁ s₂ : Bool) : Continuous (fun η : S2 ↦ MvPolynomial.sphereEval p (U s₁ s₂ η)) :=
        (MvPolynomial.sphereEval p).continuous.comp
          (syncReflectIso s₁ s₂).isometry_unitSphereEquiv.continuous
      simp_rw [mul_comm (MvPolynomial.sphereEval P' _)]
      rw [integral_sphere_syncAvg (MvPolynomial.sphereEval P') _ hi]
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      have heq_s (s₁ s₂ : Bool) : MvPolynomial.sphereEval p (U s₁ s₂ η) =
          MvPolynomial.eval (syncReflect s₁ s₂ (η : E3)) p := by
        rw [MvPolynomial.sphereEval_apply]
        exact congrArg (fun v : Fin 3 → ℝ ↦ MvPolynomial.eval v p)
          (funext fun i ↦ congrArg (fun v : E3 ↦ v i) (coe_syncReflectIso_unitSphere s₁ s₂ η))
      simp_rw [heq_s]; rw [hR_ev η, hP'_eval, mul_comm]
    let R : conicSurface 2 → ℝ := fun q ↦ MvPolynomial.eval ![q.1.1 0, q.1.1 1, q.1.2] Rpoly
    have hR_mem : R ∈ conicPolySubmodule (n - 1) :=
      mem_conicPolySubmodule_iff.mpr ⟨Rpoly, hR_deg, fun _ ↦ rfl⟩
    rw [h4, hswap, ← integral_conic_eq_sphere (f := fun q ↦ Q q * R q)
      ((continuous_of_mem_conicPolySubmodule hQ_poly).mul
        (continuous_of_mem_conicPolySubmodule hR_mem))]
    exact hQ_ortho (n - 1) (by omega) R hR_mem
  have hY_zero : ∀ k ∈ Finset.range (2 * n + 1), k ≠ 2 * n → Yfam k = 0 := fun k hk hkn ↦ by
    have hk_le : k ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h0 := hortho_lt k (lt_of_le_of_ne hk_le hkn) (Yfam k) (hYfam_mem k hk_le)
    rw [hYfam_sum, show (fun η : S2 ↦ (∑ j ∈ Finset.range (2 * n + 1), Yfam j) η * Yfam k η) =
        fun η ↦ Yfam k η * (∑ j ∈ Finset.range (2 * n + 1), Yfam j) η from
          funext fun _ ↦ mul_comm _ _, integral_harm_sum_mul] at h0
    rw [Finset.sum_eq_single k (fun j hj hjk ↦ ?_) (fun hn ↦ False.elim (hn hk))] at h0
    · refine ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μS
        ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_ |>.trans (map_zero _).symm)
      rwa [← MvPolynomial.coe_sphericalHarmonicEquivLp_apply k ⟨Yfam k, hYfam_mem k hk_le⟩,
        ← Submodule.coe_inner, MvPolynomial.inner_sphericalHarmonicEquivLp_eq_integral]
    · obtain ⟨pj, hpj, hpj_eq⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
        (hYfam_mem j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      obtain ⟨pk, hpk, hpk_eq⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
        (hYfam_mem k hk_le)
      rw [← hpj_eq, ← hpk_eq, integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)]
      exact MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hpj hpk hjk
  refine ⟨Yfam (2 * n), hYfam_mem (2 * n) le_rfl, fun η ↦ ?_⟩
  rw [← hP'_eval η, hYfam_sum, ContinuousMap.coe_sum, Finset.sum_apply]
  exact (Finset.sum_eq_single (f := fun k ↦ (Yfam k) η) (2 * n)
    (fun k hk hkn ↦ by rw [hY_zero k hk hkn, ContinuousMap.zero_apply])
    (fun hn ↦ False.elim (hn (Finset.mem_range.mpr (Nat.lt_succ_self _))))).symm

private lemma conicReprodKernel_sphere_zonal (n : ℕ) (ξ η : sphere (0 : E3) 1) :
    conicReprodKernel n (sphereToConicSurface ξ) (sphereToConicSurface η) =
      (1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool,
        (MvPolynomial.zonalHarmonic (2 * n) ((syncReflectIso s₁ s₂).unitSphereEquiv ξ) :
          C(sphere (0 : E3) 1, ℝ)) η := by
  rw [conicReprodKernel_comp_sphereTo]
  have hterm (s₁ s₂ : Bool) : (scaledGegenbauerPoly ℝ (1 / 2 : ℝ) (2 * n)).eval
        ⟪(ξ : E3), syncReflect s₁ s₂ (η : E3)⟫ =
      (MvPolynomial.zonalHarmonic (2 * n) ((syncReflectIso s₁ s₂).unitSphereEquiv ξ) :
        C(sphere (0 : E3) 1, ℝ)) η := by
    rw [zonalHarmonic_eq_eval_scaledGegenbauerPoly (by omega : 2 ≤ 2) (2 * n) _ η,
      show (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 by norm_num]; congr 1
    have hcoe (i : Fin 3) : ((syncReflectIso s₁ s₂).unitSphereEquiv ξ : E3) i =
        syncReflect s₁ s₂ (ξ : E3) i :=
      congrArg (fun v : E3 ↦ v i) (coe_syncReflectIso_unitSphere s₁ s₂ ξ)
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [hcoe 0, hcoe 1, hcoe 2, syncReflect_apply_zero, syncReflect_apply_one,
      syncReflect_apply_two, RCLike.inner_apply, conj_trivial]; ring
  simp_rw [hterm]
/-- **Repaired reproducing kernel addition formula on $\mathbb{V}_0^3$**: `conicReprodKernel n`
is the reproducing kernel of `conicOrthoPolySubmodule n` with respect to `conicChebyshevMeasure`.
-/
theorem isReproducingKernelOn_conicReprodKernel (n : ℕ) :
    IsReproducingKernelOn (conicOrthoPolySubmodule n) conicChebyshevMeasure
      (conicReprodKernel n) := by
  let S2 := sphere (0 : E3) 1; let μS := TauCeti.Probability.uniformSphereMeasure E3
  have hK_right (p : conicSurface 2) : Continuous (fun q ↦ conicReprodKernel n p q) := by
    simpa only [conicReprodKernel_symm n p] using
      continuous_of_mem_conicPolySubmodule (conicReprodKernel_slice_mem_poly n p)
  rw [isReproducingKernelOn_def]
  refine ⟨conicReprodKernel_symm n, fun q ↦ ?_, fun Q hQ p ↦
    int_conic ((hK_right p).mul (continuous_of_mem_conicPolySubmodule
      (mem_conicOrthoPolySubmodule_iff.mp hQ).1)), fun Q hQ p ↦ ?_⟩
  · refine mem_conicOrthoPolySubmodule_iff.mpr ⟨conicReprodKernel_slice_mem_poly n q,
      fun m hm R hR ↦ ?_⟩
    obtain ⟨η₀, rfl⟩ : ∃ η₀ : S2, sphereToConicSurface η₀ = q :=
      ⟨(conicLiftSphere q).1, sphereToConicSurface_conicLiftSphere q⟩
    obtain ⟨P', hP'_deg, hP'_eval⟩ := exists_spherePoly_of_conicPoly hR
    rw [integral_conic_eq_sphere
      (f := fun p ↦ conicReprodKernel n p (sphereToConicSurface η₀) * R p)
      ((continuous_of_mem_conicPolySubmodule (conicReprodKernel_slice_mem_poly n _)).mul
        (continuous_of_mem_conicPolySubmodule hR))]
    have hrew : (fun η : S2 ↦ conicReprodKernel n (sphereToConicSurface η)
          (sphereToConicSurface η₀) * R (sphereToConicSurface η)) =
        fun η ↦ ((1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool, (MvPolynomial.zonalHarmonic (2 * n)
          ((syncReflectIso s₁ s₂).unitSphereEquiv η₀) : C(S2, ℝ)) η) *
          MvPolynomial.sphereEval P' η := by
      ext η; rw [conicReprodKernel_symm, conicReprodKernel_sphere_zonal, ← hP'_eval η]
    obtain ⟨Yfam, hYfam_mem, hYfam_sum⟩ := sphereEval_mem_le_exists_sum
      (MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule hP'_deg)
    have hz_orth (ζ : S2) : ∫ η : S2, (MvPolynomial.zonalHarmonic (2 * n) ζ : C(S2, ℝ)) η *
        MvPolynomial.sphereEval P' η ∂μS = 0 := by
      rw [hYfam_sum, integral_harm_sum_mul]; refine Finset.sum_eq_zero fun k hk ↦ ?_
      obtain ⟨pz, hpz, hpz_eq⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
        (MvPolynomial.zonalHarmonic (2 * n) ζ).2
      obtain ⟨pk, hpk, hpk_eq⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
        (hYfam_mem k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      rw [← hpz_eq, ← hpk_eq]
      exact MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hpz hpk
        (by have := Finset.mem_range.mp hk; omega)
    rw [hrew, ← integral_sphere_syncAvg (MvPolynomial.sphereEval P')
      (fun s₁ s₂ (η : S2) ↦ (MvPolynomial.zonalHarmonic (2 * n)
        ((syncReflectIso s₁ s₂).unitSphereEquiv η₀) : C(S2, ℝ)) η)
      fun s₁ s₂ ↦ (MvPolynomial.zonalHarmonic (2 * n) _).1.continuous]
    change (1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool, ∫ η : S2, (MvPolynomial.zonalHarmonic (2 * n)
      ((syncReflectIso s₁ s₂).unitSphereEquiv η₀) : C(S2, ℝ)) η * MvPolynomial.sphereEval P' η ∂μS
      = 0
    simp_rw [hz_orth]; simp
  · obtain ⟨Y, hY, hYQ⟩ := sphereEval_comp_conic_mem_harmonic hQ
    obtain ⟨ξ₀, rfl⟩ : ∃ ξ₀ : S2, sphereToConicSurface ξ₀ = p :=
      ⟨(conicLiftSphere p).1, sphereToConicSurface_conicLiftSphere p⟩
    rw [integral_conic_eq_sphere
      (f := fun y ↦ conicReprodKernel n (sphereToConicSurface ξ₀) y * Q y)
      ((hK_right _).mul (continuous_of_mem_conicPolySubmodule
        (mem_conicOrthoPolySubmodule_iff.mp hQ).1))]
    have hrew : (fun η : S2 ↦ conicReprodKernel n (sphereToConicSurface ξ₀)
          (sphereToConicSurface η) * Q (sphereToConicSurface η)) =
        fun η ↦ ((1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool, (MvPolynomial.zonalHarmonic (2 * n)
          ((syncReflectIso s₁ s₂).unitSphereEquiv ξ₀) : C(S2, ℝ)) η) * Y η := by
      ext η; rw [conicReprodKernel_sphere_zonal, ← hYQ η]
    rw [hrew, ← integral_sphere_syncAvg Y
      (fun s₁ s₂ (η : S2) ↦ (MvPolynomial.zonalHarmonic (2 * n)
        ((syncReflectIso s₁ s₂).unitSphereEquiv ξ₀) : C(S2, ℝ)) η)
      fun s₁ s₂ ↦ (MvPolynomial.zonalHarmonic (2 * n) _).1.continuous]
    have hterm (s₁ s₂ : Bool) : ∫ η : S2, (MvPolynomial.zonalHarmonic (2 * n)
          ((syncReflectIso s₁ s₂).unitSphereEquiv ξ₀) : C(S2, ℝ)) η * Y η ∂μS =
        Q (sphereToConicSurface ξ₀) := by
      rw [MvPolynomial.integral_zonalHarmonic_mul (2 * n) _ ⟨Y, hY⟩]
      exact (hYQ _).trans (congrArg Q (sphereToConicSurface_syncReflect s₁ s₂ ξ₀))
    change (1 / 4 : ℝ) * ∑ s₁ : Bool, ∑ s₂ : Bool, ∫ η : S2, (MvPolynomial.zonalHarmonic (2 * n)
      ((syncReflectIso s₁ s₂).unitSphereEquiv ξ₀) : C(S2, ℝ)) η * Y η ∂μS = _
    simp_rw [hterm]; simp only [Fintype.sum_bool]; ring

/-- Weighted reproducing kernel addition formula on $\mathbb{V}_0^3$ with explicit weight
$\frac{1}{4\pi} w_{-1}(t)$ against `conicSurfaceBaseMeasure`. -/
theorem isWeightedReproducingKernelOn_conicReprodKernel (n : ℕ) :
    IsWeightedReproducingKernelOn (conicOrthoPolySubmodule n) conicSurfaceBaseMeasure
      (fun p ↦ (1 / (4 * Real.pi)) * conicChebyshevWeight p.1.2) (conicReprodKernel n) := by
  have hw_meas :
      Measurable (fun p : conicSurface 2 ↦ (1 / (4 * Real.pi)) * conicChebyshevWeight p.1.2) :=
    measurable_const.mul (measurable_conicChebyshevWeight.comp
      (continuous_snd.comp continuous_subtype_val).measurable)
  rw [isWeightedReproducingKernelOn_iff_withDensity hw_meas
      (fun p ↦ mul_nonneg (by positivity) (conicChebyshevWeight_nonneg p.2.2.1 p.2.2.2)),
    ← conicChebyshevMeasure_eq_withDensity]
  exact isReproducingKernelOn_conicReprodKernel n

/-- Positive semidefiniteness of the repaired reproducing kernel `conicReprodKernel n`. -/
theorem posSemidef_conicReprodKernel (n : ℕ) : Matrix.PosSemidef (conicReprodKernel n) :=
  (isReproducingKernelOn_conicReprodKernel n).posSemidef

end ConicSurfaceReproducingKernel
end Papers.arxiv_2204_05696
end
