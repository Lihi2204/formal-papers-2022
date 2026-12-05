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

public import Papers.arxiv_2204_05696.UnitBallPDF
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Dirichlet.Density
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Chebyshev Weight, Orthogonal Polynomials, and Reproducing Kernels on $\mathbb{B}^d$

Formalizes the second part of Section 4.1 (Chebyshev weight $W_0$, Lebesgue density correspondence
with normalized spherical projection measure, Chebyshev orthogonal polynomials
$\mathcal{V}_n(\mathbb{B}^d)$, and the reproducing kernel addition formula together with single-arm
integral identities and non-polynomiality) of Buhmann and Xu, *Positive definite functions on a
regular domain* (`arXiv:2204.05696v3`, `main.tex`),
under standard Lean axioms, re-exporting all Section 4.1(a)--(b) geometry and
$\Phi$/$\mathrm{S}\Phi$ results from `Papers.«arxiv-2204.05696».UnitBallPDF`.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2204.05696»`:

* `unitBallChebyshevWeight`, `unitBallChebyshevMeasure`, `map_coe_unitBallChebyshevMeasure`.
* `unitBallPolySubmodule`, `unitBallOrthoPolySubmodule`,
  `eval_neg_of_mem_unitBallOrthoPolySubmodule`.
* `unitBallKernelPlus`, `unitBallKernelMinus`, `unitBallReprodKernel`,
  `unitBallReprodKernel_comp_sphereToBall`,
  `isReproducingKernelOn_unitBallReprodKernel`,
  `isWeightedReproducingKernelOn_unitBallReprodKernel`,
  `integral_unitBallKernelPlus_mul_eq`,
  `integral_unitBallKernelMinus_mul_eq`,
  `unitBallKernelPlus_one_notMem_unitBallPolySubmodule`.

## Source correspondence

* `main.tex` (`arXiv:2204.05696v3`), Section 4.1, Eq. (4.2).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix MvPolynomial Nat Polynomial RealInnerProductSpace Topology

namespace Papers.arxiv_2204_05696

open InnerProductSpace Matrix MeasureTheory

/-! ### Section 4.1(c): Chebyshev Orthogonal Polynomials $\mathcal{V}_n(\mathbb{B}^d)$ and Kernel -/

section UnitBallReproducingKernel

private lemma one_sub_norm_sq_nonneg {d : ℕ} (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    0 ≤ 1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
  nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin d))]

/-- Chebyshev weight function $W_0(x) = 1 / \sqrt{1 - \|x\|^2}$ on $\mathbb{B}^d$. -/
def unitBallChebyshevWeight (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 / Real.sqrt (1 - ‖x‖ ^ 2)

theorem unitBallChebyshevWeight_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    unitBallChebyshevWeight d x = 1 / Real.sqrt (1 - ‖x‖ ^ 2) := by rfl

@[simp, grind =]
theorem unitBallChebyshevWeight_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    unitBallChebyshevWeight d x = 1 / Real.sqrt (1 - ‖x‖ ^ 2) := by rfl

/-- Normalized Chebyshev probability measure on $\mathbb{B}^d$. -/
def unitBallChebyshevMeasure (d : ℕ) :
    Measure (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))).map (sphereToBall d)

theorem unitBallChebyshevMeasure_def (d : ℕ) :
    unitBallChebyshevMeasure d =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))).map
        (sphereToBall d) := by rfl

instance instIsProbabilityMeasureUnitBallChebyshevMeasure (d : ℕ) :
    IsProbabilityMeasure (unitBallChebyshevMeasure d) := by
  rw [unitBallChebyshevMeasure_def]
  infer_instance

private def finNeLastEquiv (d : ℕ) : {i : Fin (d + 1) // i ≠ Fin.last d} ≃ Fin d where
  toFun j := ⟨j.1.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.1.isLt) fun h ↦ j.2 (Fin.ext h)⟩
  invFun k := ⟨Fin.castSucc k, (Fin.castSucc_lt_last k).ne⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl

private lemma castSucc_finNeLastEquiv (d : ℕ) (j : {i : Fin (d + 1) // i ≠ Fin.last d}) :
    Fin.castSucc (finNeLastEquiv d j) = j.1 :=
  Fin.ext rfl

private def sqChartMap (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    {i : Fin (d + 1) // i ≠ Fin.last d} → ℝ :=
  fun j ↦ (x (finNeLastEquiv d j)) ^ 2

private lemma continuous_sqChartMap (d : ℕ) : Continuous (sqChartMap d) :=
  continuous_pi fun j ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) (finNeLastEquiv d j)).pow 2

private lemma sum_sqChartMap (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : {i : Fin (d + 1) // i ≠ Fin.last d}, sqChartMap d x j = ‖x‖ ^ 2 := by
  have hx := EuclideanSpace.norm_sq_eq x
  simp only [Real.norm_eq_abs, sq_abs] at hx
  rw [hx]
  exact Equiv.sum_comp (finNeLastEquiv d) fun k : Fin d ↦ (x k) ^ 2

private def orthantSignFlip (d : ℕ) (ε : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 fun k : Fin d ↦ (if ε k then (-1 : ℝ) else 1) * x k
  invFun x := WithLp.toLp 2 fun k : Fin d ↦ (if ε k then (-1 : ℝ) else 1) * x k
  left_inv x := by
    ext k; change (if ε k then (-1 : ℝ) else 1) * ((if ε k then (-1 : ℝ) else 1) * x k) = x k
    cases ε k <;> simp
  right_inv x := by
    ext k; change (if ε k then (-1 : ℝ) else 1) * ((if ε k then (-1 : ℝ) else 1) * x k) = x k
    cases ε k <;> simp
  map_add' x y := by
    ext k; change (if ε k then (-1 : ℝ) else 1) * (x k + y k) =
      (if ε k then (-1 : ℝ) else 1) * x k + (if ε k then (-1 : ℝ) else 1) * y k
    ring
  map_smul' c x := by
    ext k; change (if ε k then (-1 : ℝ) else 1) * (c * x k) =
      c * ((if ε k then (-1 : ℝ) else 1) * x k)
    ring
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change |(if ε k then (-1 : ℝ) else 1) * x k| ^ 2 = |x k| ^ 2
    cases ε k <;> simp

private def orthantSignFlipSphere (d : ℕ) (ε : Fin d → Bool) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun v := WithLp.toLp 2 (Fin.snoc
    (fun k : Fin d ↦ (if ε k then (-1 : ℝ) else 1) * v (Fin.castSucc k)) (v (Fin.last d)))
  invFun v := WithLp.toLp 2 (Fin.snoc
    (fun k : Fin d ↦ (if ε k then (-1 : ℝ) else 1) * v (Fin.castSucc k)) (v (Fin.last d)))
  left_inv v := by
    ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]; cases ε k <;> simp
  right_inv v := by
    ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]; cases ε k <;> simp
  map_add' u v := by
    ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc, PiLp.add_apply]; ring
  map_smul' c v := by
    ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  norm_map' v := by
    change ‖WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin (d + 1) ↦ ℝ)
      (fun k : Fin d ↦ (if ε k then (-1 : ℝ) else 1) * v (Fin.castSucc k))
      (v (Fin.last d)))‖ = ‖v‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, Real.norm_eq_abs]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
    cases ε k <;> simp

private lemma map_sqChartMap_coe_unitBallChebyshevMeasure (d : ℕ) :
    ((unitBallChebyshevMeasure d).map Subtype.val).map (sqChartMap d) =
      (volume : Measure ({i : Fin (d + 1) // i ≠ Fin.last d} → ℝ)).withDensity
        (TauCeti.Probability.dirichletChartPDF (fun _ : Fin (d + 1) ↦ (1 / 2 : ℝ))
          (Fin.last d)) := by
  let Idx := {i : Fin (d + 1) // i ≠ Fin.last d}
  let sqSph : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun u ↦ WithLp.toLp 2 fun i : Fin (d + 1) ↦ (u.1 i) ^ 2
  let projChart : EuclideanSpace ℝ (Fin (d + 1)) → (Idx → ℝ) := fun p j ↦ p j.1
  have hsqSph_meas : Measurable sqSph :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) i).comp
        continuous_subtype_val).pow 2)).measurable
  have hproj_meas : Measurable projChart :=
    (continuous_pi fun j : Idx ↦
      PiLp.continuous_apply 2 (fun _ : Fin (d + 1) ↦ ℝ) j.1).measurable
  have hcomp : (sqChartMap d ∘ Subtype.val) ∘ sphereToBall d = projChart ∘ sqSph := by
    ext ξ j
    dsimp only [Function.comp_apply, sqChartMap, projChart, sqSph]
    rw [coe_sphereToBall_apply, castSucc_finNeLastEquiv]
  have hha : ∀ _ : Fin (d + 1), (0 : ℝ) < 1 / 2 := fun _ ↦ by norm_num
  rw [unitBallChebyshevMeasure_def,
    Measure.map_map (continuous_sqChartMap d).measurable measurable_subtype_coe,
    Measure.map_map ((continuous_sqChartMap d).measurable.comp measurable_subtype_coe)
      (continuous_sphereToBall d).measurable,
    hcomp, ← Measure.map_map hproj_meas hsqSph_meas,
    TauCeti.Probability.map_sq_uniformSphereMeasure,
    TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF hha (Fin.last d),
    Measure.map_map hproj_meas TauCeti.Probability.measurable_dirichletChart]
  have hid : projChart ∘ TauCeti.Probability.dirichletChart (Fin.last d) = id := by
    ext x j
    exact TauCeti.Probability.dirichletChart_apply_coe (Fin.last d) x j
  rw [hid, Measure.map_id]

private lemma map_sq_restrict_Ioo :
    ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).map (fun t : ℝ ↦ t ^ 2) =
      (volume : Measure ℝ).withDensity (fun y : ℝ ↦
        if y ∈ Ioo (0 : ℝ) 1 then ENNReal.ofReal ((2 : ℝ)⁻¹ * y ^ (-1 / 2 : ℝ)) else 0) := by
  let f : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ * y ^ (-1 / 2 : ℝ))
  have himg : (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext y; simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨t, ⟨ht0, ht1⟩, hty⟩ ↦ ⟨hty ▸ sq_pos_of_pos ht0, hty ▸ by nlinarith⟩,
      fun ⟨hy0, hy1⟩ ↦ ⟨Real.sqrt y, ⟨Real.sqrt_pos.mpr hy0, ?_⟩, Real.sq_sqrt hy0.le⟩⟩
    calc Real.sqrt y < Real.sqrt 1 := Real.sqrt_lt_sqrt hy0.le hy1
      _ = 1 := Real.sqrt_one
  have hinj : InjOn (fun t : ℝ ↦ t ^ 2) (Ioo (0 : ℝ) 1) :=
    (pow_left_strictMonoOn₀ two_ne_zero).injOn.mono fun _ ht ↦ ht.1.le
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ ↦ u ^ 2) (2 * t) (Ioo (0 : ℝ) 1) t :=
    fun t _ ↦ (by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t)
      |>.hasDerivWithinAt
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul (f := f) measurableSet_Ioo
    hderiv hinj
  have hone : ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).withDensity
      (fun t ↦ ENNReal.ofReal |2 * t| * f (t ^ 2)) =
      (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1) := by
    have hae : (fun t : ℝ ↦ ENNReal.ofReal |2 * t| * f (t ^ 2)) =ᵐ[
        (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)] 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht0 : 0 < t := ht.1
      dsimp only [f, Pi.one_apply]
      rw [abs_of_pos (by linarith : 0 < 2 * t),
        ← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le,
        show ((2 : ℕ) : ℝ) * (-1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
        ← ENNReal.ofReal_mul (by linarith)]
      have hmul : (2 * t) * (2⁻¹ * t⁻¹) = 1 := by field_simp [ht0.ne']
      rw [hmul, ENNReal.ofReal_one]
    rw [withDensity_congr_ae hae, withDensity_one]
  rw [← hone, hcov, himg, ← withDensity_indicator measurableSet_Ioo]
  congr 1; ext y; by_cases hy : y ∈ Ioo (0 : ℝ) 1 <;> simp [hy, f]

private lemma dirichletConstant_half_eq_roundSphereVolume (d : ℕ) :
    Real.Gamma (∑ _ : Fin (d + 1), (1 / 2 : ℝ)) /
        ∏ _ : Fin (d + 1), Real.Gamma (1 / 2) =
      2 / TauCeti.roundSphereVolume d := by
  have hsum : (∑ _ : Fin (d + 1), (1 / 2 : ℝ)) = ((d : ℝ) + 1) / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hprod : (∏ _ : Fin (d + 1), Real.Gamma (1 / 2)) = Real.pi ^ (((d : ℝ) + 1) / 2) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.Gamma_one_half_eq,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; push_cast; ring
  rw [hsum, hprod, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have hpi : (0 : ℝ) < Real.pi ^ (((d : ℝ) + 1) / 2) :=
    Real.rpow_pos_of_pos Real.pi_pos _
  have hG : (0 : ℝ) < Real.Gamma (((d : ℝ) + 1) / 2) :=
    Real.Gamma_pos_of_pos (by positivity)
  field_simp [hpi.ne', hG.ne']

/-- Under the hemisphere-to-ball projection, the uniform sphere probability measure pushes
forward to Lebesgue measure on $\mathbb{B}^d$ weighted by $(2 / \omega_d) W_0(x)$. -/
theorem map_coe_unitBallChebyshevMeasure {d : ℕ} (hd : 1 ≤ d) :
    (unitBallChebyshevMeasure d).map Subtype.val =
      (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).withDensity (fun x ↦
        ENNReal.ofReal ((2 / TauCeti.roundSphereVolume d) * unitBallChebyshevWeight d x)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Idx := {i : Fin (d + 1) // i ≠ Fin.last d}
  let μ₁ : Measure E := (unitBallChebyshevMeasure d).map Subtype.val
  let wE : E → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((2 / TauCeti.roundSphereVolume d) * unitBallChebyshevWeight d x)
  let μ₂ : Measure E := (volume.restrict (closedBall (0 : E) 1)).withDensity wE
  change μ₁ = μ₂
  have _instNontriv : Nontrivial E := by
    refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ ?_⟩
    have h0 := congrArg (fun v : E ↦ v ⟨0, hd⟩) h
    simp at h0
  have hwE_meas : Measurable wE := by
    refine Measurable.ennreal_ofReal (measurable_const.mul ?_)
    exact measurable_const.div (Real.continuous_sqrt.measurable.comp
      (measurable_const.sub (continuous_norm.measurable.pow_const 2)))
  have hball_eq : (volume : Measure E).restrict (closedBall (0 : E) 1) =
      (volume : Measure E).restrict (ball (0 : E) 1) := by
    refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
    · rw [closedBall_sdiff_ball]
      exact Measure.addHaar_sphere (volume : Measure E) (0 : E) 1
    · rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]
  -- Step 1: Orthant sign-flip invariance of μ₁ and μ₂
  have hμ₁_flip (ε : Fin d → Bool) : μ₁.map (orthantSignFlip d ε) = μ₁ := by
    let LS := orthantSignFlipSphere d ε
    have hcomm : (orthantSignFlip d ε ∘ Subtype.val) ∘ sphereToBall d =
        (Subtype.val ∘ sphereToBall d) ∘
          Subtype.map LS (fun x hx ↦ (LS.map_mem_unitSphere_iff x).mpr hx) := by
      ext ξ k
      dsimp only [Function.comp_apply]
      have h1 : (orthantSignFlip d ε (sphereToBall d ξ : E)) k =
          (if ε k then (-1 : ℝ) else 1) * (sphereToBall d ξ : E) k := rfl
      rw [h1, coe_sphereToBall_apply, coe_sphereToBall_apply]
      change (if ε k then (-1 : ℝ) else 1) * (ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.castSucc k) =
        (LS (ξ : EuclideanSpace ℝ (Fin (d + 1)))) (Fin.castSucc k)
      exact (Fin.snoc_castSucc (α := fun _ : Fin (d + 1) ↦ ℝ)
        ((ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d))
        (fun j : Fin d ↦ (if ε j then (-1 : ℝ) else 1) *
          (ξ : EuclideanSpace ℝ (Fin (d + 1))) (Fin.castSucc j)) k).symm
    dsimp only [μ₁]
    rw [unitBallChebyshevMeasure_def,
      Measure.map_map (orthantSignFlip d ε).continuous.measurable measurable_subtype_coe,
      Measure.map_map ((orthantSignFlip d ε).continuous.measurable.comp measurable_subtype_coe)
        (continuous_sphereToBall d).measurable,
      hcomm, ← Measure.map_map (measurable_subtype_coe.comp (continuous_sphereToBall d).measurable)
        (LS.continuous.measurable.subtype_map _),
      LS.map_uniformSphereMeasure,
      ← Measure.map_map measurable_subtype_coe (continuous_sphereToBall d).measurable]
  have hμ₂_flip (ε : Fin d → Bool) : μ₂.map (orthantSignFlip d ε) = μ₂ := by
    let L := orthantSignFlip d ε
    let Le := L.toHomeomorph.toMeasurableEquiv
    have hcoe : (⇑L : E → E) = ⇑Le := rfl
    have hpre_cb : L ⁻¹' closedBall (0 : E) 1 = closedBall (0 : E) 1 := by
      ext x; simp only [mem_preimage, mem_closedBall_zero_iff, L.norm_map]
    have hmap_rest : ((volume : Measure E).restrict (closedBall (0 : E) 1)).map Le =
        (volume : Measure E).restrict (closedBall (0 : E) 1) := by
      ext A hA
      rw [Measure.map_apply Le.measurable hA, Measure.restrict_apply (Le.measurable hA),
        Measure.restrict_apply hA, ← hcoe]
      conv_lhs => rw [← hpre_cb, ← preimage_inter]
      exact L.measurePreserving.measure_preimage
        ((hA.inter isClosed_closedBall.measurableSet).nullMeasurableSet)
    have hw_sym : (fun y : E ↦ wE (Le.symm y)) = wE := by
      ext y; dsimp only [wE, unitBallChebyshevWeight]
      have hn : ‖Le.symm y‖ = ‖y‖ := L.symm.norm_map y
      rw [hn]
    dsimp only [μ₂]
    rw [hcoe, MeasurableEquiv.map_withDensity, hmap_rest, hw_sym]
  -- Step 2: Coordinate hyperplanes have measure 0 under μ₁ and μ₂
  let N : Set E := {x : E | ∃ k : Fin d, x k = 0}
  have hN_meas : MeasurableSet N := by
    have hEq : N = ⋃ k : Fin d, {x : E | x k = 0} := by ext x; simp [N]
    rw [hEq]
    exact MeasurableSet.iUnion fun k ↦ measurableSet_eq_fun
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable measurable_const
  have hμ₁_N : μ₁ N = 0 := by
    let Z : Set (Idx → ℝ) := {y | ∃ j : Idx, y j ≤ 0}
    have hZ_meas : MeasurableSet Z := by
      have hEq : Z = ⋃ j : Idx, {y : Idx → ℝ | y j ≤ 0} := by ext y; simp [Z]
      rw [hEq]
      exact MeasurableSet.iUnion fun j ↦
        measurableSet_le (measurable_pi_apply j) measurable_const
    have hpre_Z : sqChartMap d ⁻¹' Z = N := by
      ext x; simp only [mem_preimage, Z, N]
      refine ⟨fun ⟨j, hj⟩ ↦ ⟨finNeLastEquiv d j, ?_⟩, fun ⟨k, hk⟩ ↦
        ⟨(finNeLastEquiv d).symm k, ?_⟩⟩
      · dsimp only [sqChartMap] at hj
        nlinarith [sq_nonneg (x (finNeLastEquiv d j))]
      · dsimp only [sqChartMap]
        rw [(finNeLastEquiv d).apply_symm_apply, hk]; norm_num
    rw [← hpre_Z, ← Measure.map_apply (continuous_sqChartMap d).measurable hZ_meas,
      map_sqChartMap_coe_unitBallChebyshevMeasure, withDensity_apply _ hZ_meas]
    have hzero : ∀ y ∈ Z,
        TauCeti.Probability.dirichletChartPDF (fun _ : Fin (d + 1) ↦ (1 / 2 : ℝ))
          (Fin.last d) y = 0 := fun y ⟨j, hj⟩ ↦
      TauCeti.Probability.dirichletChartPDF_of_notMem _ fun hmem ↦
        not_lt_of_ge hj ((TauCeti.Probability.mem_dirichletChartRegion_iff.mp hmem).1 j)
    rw [setLIntegral_congr_fun hZ_meas (fun y hy ↦ hzero y hy), lintegral_zero]
  have hμ₂_N : μ₂ N = 0 := by
    have hvol_N : (volume : Measure E) N = 0 := by
      let Hsub (k : Fin d) : Submodule ℝ E :=
        LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) k).toLinearMap
      have hEq : N = ⋃ k : Fin d, (Hsub k : Set E) := by
        ext x; simp only [N, Hsub, mem_ofPred_eq, mem_iUnion, SetLike.mem_coe, LinearMap.mem_ker]
        rfl
      rw [hEq]
      refine measure_iUnion_null fun k ↦ Measure.addHaar_submodule volume (Hsub k) fun htop ↦ ?_
      have hmem : EuclideanSpace.single k (1 : ℝ) ∈ Hsub k := htop.symm ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hmem
      change (EuclideanSpace.single k (1 : ℝ) : E) k = 0 at hmem
      simp at hmem
    have hrest_N : (volume : Measure E).restrict (closedBall (0 : E) 1) N = 0 := by
      rw [Measure.restrict_apply hN_meas]
      exact measure_mono_null inter_subset_left hvol_N
    exact withDensity_absolutelyContinuous _ _ hrest_N
  -- Step 3: Identify (μ₁.restrict O_+).map sqChartMap and (μ₂.restrict O_+).map sqChartMap
  let O : (Fin d → Bool) → Set E := fun ε ↦
    {x : E | ∀ k : Fin d, 0 < (if ε k then (-1 : ℝ) else 1) * x k}
  let Opos : Set E := O (fun _ ↦ false)
  have hO_meas (ε : Fin d → Bool) : MeasurableSet (O ε) := by
    have hEq : O ε = ⋂ k : Fin d,
        {x : E | 0 < (if ε k then (-1 : ℝ) else 1) * x k} := by ext x; simp [O]
    rw [hEq]
    exact MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const
      (measurable_const.mul (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable)
  have hOpos_eq : Opos = {x : E | ∀ k : Fin d, 0 < x k} := by
    ext x; simp [Opos, O]
  have hO_disj : Pairwise fun ε₁ ε₂ : Fin d → Bool ↦ Disjoint (O ε₁) (O ε₂) := by
    intro ε₁ ε₂ hne
    rw [Set.disjoint_left]
    intro x h1 h2
    apply hne; ext k
    have hk1 := h1 k; have hk2 := h2 k
    cases hε1 : ε₁ k <;> cases hε2 : ε₂ k <;> simp_all <;> linarith
  have hO_union : (⋃ ε : Fin d → Bool, O ε) = Nᶜ := by
    ext x; simp only [mem_iUnion, mem_compl_iff, N, O, mem_ofPred_eq, not_exists]
    refine ⟨fun ⟨ε, hε⟩ k hk ↦ ?_, fun hx ↦ ⟨fun k ↦ decide (x k < 0), fun k ↦ ?_⟩⟩
    · have := hε k; rw [hk, mul_zero] at this; exact lt_irrefl 0 this
    · rcases lt_trichotomy (x k) 0 with hlt | heq | hgt
      · simp [hlt]
      · exact absurd heq (hx k)
      · have hnot : ¬ x k < 0 := not_lt.mpr hgt.le
        simp [hnot, hgt]
  have hO_preimage (ε : Fin d → Bool) : orthantSignFlip d ε ⁻¹' O ε = Opos := by
    ext x; simp only [mem_preimage, Opos, O, ↓reduceIte, Bool.false_eq_true, one_mul]
    refine forall_congr' fun k ↦ ?_
    change 0 < (if ε k then (-1 : ℝ) else 1) * ((if ε k then (-1 : ℝ) else 1) * x k) ↔ 0 < x k
    cases ε k <;> simp
  have hμ₁_Opos_map :
      (2 : ℝ≥0∞) ^ d • ((μ₁.restrict Opos).map (sqChartMap d)) = μ₁.map (sqChartMap d) := by
    ext B hB
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (continuous_sqChartMap d).measurable hB,
      Measure.map_apply (continuous_sqChartMap d).measurable hB,
      Measure.restrict_apply ((continuous_sqChartMap d).measurable hB)]
    have hpre_split : μ₁ (sqChartMap d ⁻¹' B) =
        μ₁ ((sqChartMap d ⁻¹' B) ∩ Nᶜ) := by
      have hunion : sqChartMap d ⁻¹' B =
          ((sqChartMap d ⁻¹' B) ∩ Nᶜ) ∪ ((sqChartMap d ⁻¹' B) ∩ N) := by
        rw [← inter_union_distrib_left, compl_union_self, inter_univ]
      conv_lhs => rw [hunion]
      rw [measure_union (Disjoint.mono inter_subset_right inter_subset_right
          disjoint_compl_left) (((continuous_sqChartMap d).measurable hB).inter hN_meas),
        measure_mono_null inter_subset_right hμ₁_N, add_zero]
    rw [hpre_split, ← hO_union, inter_iUnion,
      measure_iUnion (fun ε₁ ε₂ hne ↦ (hO_disj hne).mono inter_subset_right inter_subset_right)
        (fun ε ↦ ((continuous_sqChartMap d).measurable hB).inter (hO_meas ε))]
    have hterm (ε : Fin d → Bool) :
        μ₁ ((sqChartMap d ⁻¹' B) ∩ O ε) = μ₁ ((sqChartMap d ⁻¹' B) ∩ Opos) := by
      conv_lhs => rw [← hμ₁_flip ε]
      rw [Measure.map_apply (orthantSignFlip d ε).continuous.measurable
        (((continuous_sqChartMap d).measurable hB).inter (hO_meas ε)), preimage_inter, hO_preimage]
      have hsq_comp : sqChartMap d ∘ orthantSignFlip d ε = sqChartMap d := by
        ext x j
        change ((if ε (finNeLastEquiv d j) then (-1 : ℝ) else 1) *
          x (finNeLastEquiv d j)) ^ 2 = (x (finNeLastEquiv d j)) ^ 2
        cases ε (finNeLastEquiv d j) <;> simp
      rw [← preimage_comp, hsq_comp]
    rw [tsum_fintype]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  -- Step 4: Compute (μ₂.restrict Opos).map (sqChartMap d) via Measure.pi on Ioo 0 1
  have hμ₂_Opos_map :
      (2 : ℝ≥0∞) ^ d • ((μ₂.restrict Opos).map (sqChartMap d)) = μ₁.map (sqChartMap d) := by
    let CubeE : Set E := {x : E | ∀ k : Fin d, x k ∈ Ioo (0 : ℝ) 1}
    let CubeIdx : Set (Idx → ℝ) := Set.univ.pi fun _ : Idx ↦ Ioo (0 : ℝ) 1
    have hCubeE_meas : MeasurableSet CubeE := by
      have hEq : CubeE = ⋂ k : Fin d, (fun x : E ↦ x k) ⁻¹' Ioo (0 : ℝ) 1 := by
        ext x; simp [CubeE]
      rw [hEq]
      exact MeasurableSet.iInter fun k ↦
        measurableSet_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable
    have hOpos_inter_ball : ball (0 : E) 1 ∩ Opos = ball (0 : E) 1 ∩ CubeE := by
      ext x; simp only [mem_inter_iff, mem_ball_zero_iff, hOpos_eq, CubeE, mem_ofPred_eq, mem_Ioo]
      refine and_congr_right fun hx_lt ↦ ⟨fun hx_pos k ↦ ⟨hx_pos k, ?_⟩,
        fun hx_cube k ↦ (hx_cube k).1⟩
      have hxsq := EuclideanSpace.norm_sq_eq x
      simp only [Real.norm_eq_abs, sq_abs] at hxsq
      have hle : (x k) ^ 2 ≤ ∑ i : Fin d, (x i) ^ 2 :=
        Finset.single_le_sum (fun i _ ↦ sq_nonneg (x i)) (Finset.mem_univ k)
      have hnorm2 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
      have hxk2 : (x k) ^ 2 < 1 := by linarith
      nlinarith [hx_pos k]
    let gBall : (Idx → ℝ) → ℝ≥0∞ := fun y ↦
      if ∑ j : Idx, y j < 1 then
        ENNReal.ofReal ((2 / TauCeti.roundSphereVolume d) * (1 - ∑ j : Idx, y j) ^ (-1 / 2 : ℝ))
      else 0
    have hgBall_meas : Measurable gBall := by
      have hsum_m : Measurable (fun y : Idx → ℝ ↦ ∑ j : Idx, y j) :=
        Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
      exact Measurable.ite (measurableSet_lt hsum_m measurable_const)
        (Measurable.ennreal_ofReal (measurable_const.mul
          ((measurable_const.sub hsum_m).pow_const (-1 / 2 : ℝ)))) measurable_const
    have hμ₂_Opos_eq : μ₂.restrict Opos =
        ((volume : Measure E).restrict CubeE).withDensity (gBall ∘ sqChartMap d) := by
      dsimp only [μ₂]
      rw [hball_eq, restrict_withDensity (hO_meas _), Measure.restrict_restrict (hO_meas _),
        inter_comm Opos, hOpos_inter_ball,
        ← Measure.restrict_restrict isOpen_ball.measurableSet,
        ← withDensity_indicator isOpen_ball.measurableSet]
      congr 1; ext x
      have hx_ball : x ∈ ball (0 : E) 1 ↔ ∑ j : Idx, sqChartMap d x j < 1 := by
        rw [mem_ball_zero_iff, sum_sqChartMap]
        exact ⟨fun h ↦ by nlinarith [norm_nonneg x], fun h ↦ by nlinarith [norm_nonneg x]⟩
      by_cases hx : x ∈ ball (0 : E) 1
      · have hsum_lt : ∑ j : Idx, sqChartMap d x j < 1 := hx_ball.mp hx
        rw [indicator_of_mem hx]
        dsimp only [Function.comp_apply, gBall, wE, unitBallChebyshevWeight]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hsum_lt h, sum_sqChartMap]
        have hpos : 0 < 1 - ‖x‖ ^ 2 := by rw [← sum_sqChartMap]; linarith
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le,
          ← Real.sqrt_eq_rpow, one_div]
      · have hsum_nlt : ¬ ∑ j : Idx, sqChartMap d x j < 1 := mt hx_ball.mpr hx
        rw [indicator_of_notMem hx]
        dsimp only [Function.comp_apply, gBall]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsum_nlt]
    let eIdx : E ≃ᵐ (Idx → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.trans
        (MeasurableEquiv.arrowCongr' (finNeLastEquiv d).symm (MeasurableEquiv.refl ℝ))
    have heIdx_mp : MeasurePreserving eIdx volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).trans
        (volume_preserving_arrowCongr' (finNeLastEquiv d).symm (MeasurableEquiv.refl ℝ)
          (MeasurePreserving.id volume))
    have heIdx_apply (x : E) (j : Idx) : eIdx x j = x (finNeLastEquiv d j) := by
      change (MeasurableEquiv.refl ℝ)
        (((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm x) ((finNeLastEquiv d).symm.symm j)) = _
      simp
    have heIdx_pre : eIdx ⁻¹' CubeIdx = CubeE := by
      ext x; simp only [mem_preimage, CubeIdx, mem_univ_pi, CubeE, mem_ofPred_eq, heIdx_apply]
      exact ⟨fun h k ↦ by simpa using h ((finNeLastEquiv d).symm k), fun h j ↦ h _⟩
    have hsq_factor : sqChartMap d = (fun z : Idx → ℝ ↦ fun j : Idx ↦ (z j) ^ 2) ∘ eIdx := by
      ext x j; simp [sqChartMap, heIdx_apply]
    have hmap_CubeE : ((volume : Measure E).restrict CubeE).map eIdx =
        (volume : Measure (Idx → ℝ)).restrict CubeIdx := by
      ext A hA
      rw [Measure.map_apply eIdx.measurable hA, Measure.restrict_apply (eIdx.measurable hA),
        ← heIdx_pre, ← preimage_inter,
        heIdx_mp.measure_preimage ((hA.inter (MeasurableSet.univ_pi fun _ ↦
          measurableSet_Ioo)).nullMeasurableSet),
        Measure.restrict_apply hA]
    let f1 : ℝ → ℝ≥0∞ := fun t ↦
      if t ∈ Ioo (0 : ℝ) 1 then ENNReal.ofReal ((2 : ℝ)⁻¹ * t ^ (-1 / 2 : ℝ)) else 0
    have hf1_meas : Measurable f1 :=
      Measurable.ite measurableSet_Ioo
        (Measurable.ennreal_ofReal (measurable_const.mul (measurable_id.pow_const (-1 / 2 : ℝ))))
        measurable_const
    have _instFin1 : IsFiniteMeasure ((volume : Measure ℝ).withDensity f1) := by
      have heq : (volume : Measure ℝ).withDensity f1 =
          ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).map (fun t : ℝ ↦ t ^ 2) :=
        map_sq_restrict_Ioo.symm
      rw [heq]
      have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      exact Measure.isFiniteMeasure_map _ _
    have hmap_sq_Cube : ((volume : Measure E).restrict CubeE).map (sqChartMap d) =
        (volume : Measure (Idx → ℝ)).withDensity (fun y ↦ ∏ j : Idx, f1 (y j)) := by
      have hmeas_sqPi : Measurable (fun z : Idx → ℝ ↦ fun j : Idx ↦ (z j) ^ 2) :=
        Measurable.of_eval fun j ↦ (measurable_pi_apply j).pow_const 2
      rw [hsq_factor, ← Measure.map_map hmeas_sqPi eIdx.measurable, hmap_CubeE]
      change ((Measure.pi fun _ : Idx ↦ (volume : Measure ℝ)).restrict CubeIdx).map
          (fun z : Idx → ℝ ↦ fun j : Idx ↦ (z j) ^ 2) =
        (Measure.pi fun _ : Idx ↦ (volume : Measure ℝ)).withDensity (fun y ↦ ∏ j : Idx, f1 (y j))
      rw [Measure.restrict_pi_pi,
        Measure.pi_map_pi (f := fun (_ : Idx) (t : ℝ) ↦ t ^ 2)
          (fun _ ↦ (measurable_id.pow_const 2).aemeasurable)]
      simp_rw [map_sq_restrict_Ioo]
      exact TauCeti.pi_withDensity (fun _ : Idx ↦ (volume : Measure ℝ)) fun _ ↦ hf1_meas
    have hprod_meas : Measurable (fun y : Idx → ℝ ↦ ∏ j : Idx, f1 (y j)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦ hf1_meas.comp (measurable_pi_apply j)
    rw [hμ₂_Opos_eq, Measure.map_withDensity_comp (continuous_sqChartMap d).measurable hgBall_meas,
      hmap_sq_Cube, ← withDensity_mul _ hprod_meas hgBall_meas,
      map_sqChartMap_coe_unitBallChebyshevMeasure,
      ← withDensity_smul _ (hprod_meas.mul hgBall_meas)]
    congr 1; ext y
    have hcard_Idx : Fintype.card Idx = d := Fintype.card_congr (finNeLastEquiv d) |>.trans
      (Fintype.card_fin d)
    by_cases hreg : y ∈ TauCeti.Probability.dirichletChartRegion (Fin.last d)
    · obtain ⟨hy_pos, hy_sum⟩ := TauCeti.Probability.mem_dirichletChartRegion_iff.mp hreg
      have hy_Ioo : ∀ j : Idx, y j ∈ Ioo (0 : ℝ) 1 := fun j ↦ ⟨hy_pos j, by
        have hle := Finset.single_le_sum (fun k _ ↦ (hy_pos k).le) (Finset.mem_univ j)
        linarith⟩
      have hf1_prod : (∏ j : Idx, f1 (y j)) =
          ENNReal.ofReal ((2 : ℝ)⁻¹ ^ d * ∏ j : Idx, (y j) ^ (-1 / 2 : ℝ)) := by
        have h1 : (∏ j : Idx, f1 (y j)) =
            ∏ j : Idx, ENNReal.ofReal ((2 : ℝ)⁻¹ * (y j) ^ (-1 / 2 : ℝ)) :=
          Finset.prod_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hy_Ioo j) h
        rw [h1, ← ENNReal.ofReal_prod_of_nonneg
            (fun j _ ↦ mul_nonneg (by norm_num) (Real.rpow_nonneg (hy_pos j).le _)),
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard_Idx]
      dsimp only [gBall, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      rw [hf1_prod, ite_eq_left_iff.mpr fun h ↦ absurd hy_sum h,
        TauCeti.Probability.dirichletChartPDF_of_mem _ hreg,
        dirichletConstant_half_eq_roundSphereVolume d]
      rw [show (1 / 2 : ℝ) - 1 = (-1 / 2 : ℝ) by norm_num]
      have h2pow : ((2 : ℝ≥0∞) ^ d) = ENNReal.ofReal ((2 : ℝ) ^ d) := by
        rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      have h1_nn : 0 ≤ (2 : ℝ)⁻¹ ^ d * ∏ j : Idx, (y j) ^ (-1 / 2 : ℝ) := by
        refine mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦ ?_)
        exact Real.rpow_nonneg (hy_pos j).le _
      have h2_nn : 0 ≤ (2 / TauCeti.roundSphereVolume d) *
          (1 - ∑ j : Idx, y j) ^ (-1 / 2 : ℝ) := by
        have hvol := TauCeti.roundSphereVolume_pos d
        have hsub : 0 ≤ 1 - ∑ j : Idx, y j := by linarith
        exact mul_nonneg (by positivity) (Real.rpow_nonneg hsub _)
      rw [h2pow, ← ENNReal.ofReal_mul h1_nn, ← ENNReal.ofReal_mul (pow_nonneg zero_le_two d)]
      congr 1
      have hcancel : (2 : ℝ) ^ d * (2 : ℝ)⁻¹ ^ d = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      linear_combination
        ((2 / TauCeti.roundSphereVolume d) * (∏ j : Idx, (y j) ^ (-1 / 2 : ℝ)) *
          (1 - ∑ j : Idx, y j) ^ (-1 / 2 : ℝ)) * hcancel
    · rw [Pi.smul_apply, Pi.mul_apply, TauCeti.Probability.dirichletChartPDF_of_notMem _ hreg,
        smul_eq_mul]
      rw [TauCeti.Probability.mem_dirichletChartRegion_iff] at hreg
      by_cases hsum : ∑ j : Idx, y j < 1
      · have hnotpos : ∃ j : Idx, ¬ 0 < y j := by
          by_contra hall; push Not at hall; exact hreg ⟨hall, hsum⟩
        obtain ⟨j₀, hj₀⟩ := hnotpos
        have hf0 : f1 (y j₀) = 0 := ite_eq_right_iff.mpr fun hmem ↦ absurd hmem.1 hj₀
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hf0, zero_mul, mul_zero]
      · dsimp only [gBall]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsum, mul_zero, mul_zero]
  -- Step 5: Recover μ₁.restrict Opos = μ₂.restrict Opos via sqrt left-inverse, then extend to E
  have hmap_Opos_eq : (μ₁.restrict Opos).map (sqChartMap d) =
      (μ₂.restrict Opos).map (sqChartMap d) := by
    ext B hB
    have heq := congrArg (fun ν : Measure (Idx → ℝ) ↦ ν B) (hμ₁_Opos_map.trans hμ₂_Opos_map.symm)
    simp only [smul_apply, smul_eq_mul] at heq
    have hne0 : (2 : ℝ≥0∞) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    have hne_top : (2 : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    exact (ENNReal.mul_right_inj hne0 hne_top).mp heq
  let sqrtMap : (Idx → ℝ) → E := fun y ↦
    WithLp.toLp 2 fun k : Fin d ↦ Real.sqrt (y ((finNeLastEquiv d).symm k))
  have hsqrt_meas : Measurable sqrtMap :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k : Fin d ↦
      Real.continuous_sqrt.comp (continuous_apply ((finNeLastEquiv d).symm k)))).measurable
  have hleft_inv : ∀ x ∈ Opos, sqrtMap (sqChartMap d x) = x := fun x hx ↦ by
    rw [hOpos_eq] at hx
    ext k
    change Real.sqrt ((x (finNeLastEquiv d ((finNeLastEquiv d).symm k))) ^ 2) = x k
    rw [(finNeLastEquiv d).apply_symm_apply, Real.sqrt_sq (hx k).le]
  have hOpos_meas_eq : μ₁.restrict Opos = μ₂.restrict Opos := by
    ext A hA
    have hinter (ν : Measure E) :
        ν.restrict Opos A = ((ν.restrict Opos).map (sqChartMap d)) (sqrtMap ⁻¹' A) := by
      rw [Measure.map_apply (continuous_sqChartMap d).measurable (hsqrt_meas hA),
        Measure.restrict_apply hA,
        Measure.restrict_apply ((continuous_sqChartMap d).measurable (hsqrt_meas hA))]
      congr 1; ext x; simp only [mem_inter_iff, mem_preimage]
      exact and_congr_left fun hx ↦ by rw [hleft_inv x hx]
    rw [hinter μ₁, hmap_Opos_eq, ← hinter μ₂]
  ext A hA
  have hsplit (ν : Measure E) (hN : ν N = 0)
      (hflip : ∀ ε : Fin d → Bool, ν.map (orthantSignFlip d ε) = ν) :
      ν A = ∑ ε : Fin d → Bool, (ν.restrict Opos) (orthantSignFlip d ε ⁻¹' A) := by
    have hunion : A = (A ∩ Nᶜ) ∪ (A ∩ N) := by
      rw [← inter_union_distrib_left, compl_union_self, inter_univ]
    have hAN : ν A = ν (A ∩ Nᶜ) := by
      conv_lhs => rw [hunion]
      rw [measure_union (Disjoint.mono inter_subset_right inter_subset_right
          disjoint_compl_left) (hA.inter hN_meas),
        measure_mono_null inter_subset_right hN, add_zero]
    rw [hAN, ← hO_union, inter_iUnion,
      measure_iUnion (fun ε₁ ε₂ hne ↦ (hO_disj hne).mono inter_subset_right inter_subset_right)
        (fun ε ↦ hA.inter (hO_meas ε)),
      tsum_fintype]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    conv_lhs => rw [← hflip ε]
    rw [Measure.map_apply (orthantSignFlip d ε).continuous.measurable (hA.inter (hO_meas ε)),
      preimage_inter, hO_preimage,
      Measure.restrict_apply ((orthantSignFlip d ε).continuous.measurable hA)]
  rw [hsplit μ₁ hμ₁_N hμ₁_flip, hOpos_meas_eq, ← hsplit μ₂ hμ₂_N hμ₂_flip]

/-- Linear evaluation map restricting `MvPolynomial (Fin d) ℝ` to functions on $\mathbb{B}^d$. -/
def unitBallEvalLM (d : ℕ) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) where
  toFun P x := MvPolynomial.eval (x : EuclideanSpace ℝ (Fin d)) P
  map_add' P Q := by ext x; simp
  map_smul' c P := by ext x; simp

/-- Submodule of polynomials of total degree at most `n` restricted to $\mathbb{B}^d$. -/
def unitBallPolySubmodule (d n : ℕ) :
    Submodule ℝ (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) :=
  (MvPolynomial.restrictTotalDegree (Fin d) ℝ n).map (unitBallEvalLM d)

theorem unitBallPolySubmodule_def (d n : ℕ) :
    unitBallPolySubmodule d n =
      (MvPolynomial.restrictTotalDegree (Fin d) ℝ n).map (unitBallEvalLM d) := by rfl

@[simp, grind =]
theorem mem_unitBallPolySubmodule_iff {d n : ℕ}
    {Q : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ} :
    Q ∈ unitBallPolySubmodule d n ↔
      ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ n ∧
        ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
          Q x = MvPolynomial.eval (x : EuclideanSpace ℝ (Fin d)) P := by
  rw [unitBallPolySubmodule_def, Submodule.mem_map]
  refine ⟨fun ⟨P, hP, hPQ⟩ ↦
      ⟨P, (MvPolynomial.mem_restrictTotalDegree (σ := Fin d) (R := ℝ) (m := n) P).mp hP,
        fun x ↦ (congrFun hPQ x).symm⟩,
    fun ⟨P, hP, hPQ⟩ ↦
      ⟨P, (MvPolynomial.mem_restrictTotalDegree (σ := Fin d) (R := ℝ) (m := n) P).mpr hP,
        funext fun x ↦ (hPQ x).symm⟩⟩

private lemma continuous_of_mem_unitBallPolySubmodule {d n : ℕ}
    {Q : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ} (hQ : Q ∈ unitBallPolySubmodule d n) :
    Continuous Q := by
  obtain ⟨P, _, hPQ⟩ := mem_unitBallPolySubmodule_iff.mp hQ
  rw [funext hPQ]
  exact (continuous_mvPolynomial_eval_pi P).comp
    (continuous_pi fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
      continuous_subtype_val)

/-- Space $\mathcal{V}_n(\mathbb{B}^d)$ of Chebyshev orthogonal polynomials of degree `n`. -/
def unitBallOrthoPolySubmodule (d n : ℕ) :
    Submodule ℝ (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) where
  carrier := {Q | Q ∈ unitBallPolySubmodule d n ∧
    ∀ m < n, ∀ R ∈ unitBallPolySubmodule d m,
      ∫ y, Q y * R y ∂unitBallChebyshevMeasure d = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ _ _ ↦ by simp⟩
  add_mem' {Q₁ Q₂} h₁ h₂ := ⟨Submodule.add_mem _ h₁.1 h₂.1, fun m hm R hR ↦ by
    have hi₁ : Integrable (fun y ↦ Q₁ y * R y) (unitBallChebyshevMeasure d) :=
      ((continuous_of_mem_unitBallPolySubmodule h₁.1).mul
        (continuous_of_mem_unitBallPolySubmodule hR)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi₂ : Integrable (fun y ↦ Q₂ y * R y) (unitBallChebyshevMeasure d) :=
      ((continuous_of_mem_unitBallPolySubmodule h₂.1).mul
        (continuous_of_mem_unitBallPolySubmodule hR)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change ∫ y, (Q₁ y + Q₂ y) * R y ∂unitBallChebyshevMeasure d = 0
    simp_rw [add_mul]
    rw [integral_add hi₁ hi₂, h₁.2 m hm R hR, h₂.2 m hm R hR, add_zero]⟩
  smul_mem' c {Q} hQ := ⟨Submodule.smul_mem _ c hQ.1, fun m hm R hR ↦ by
    change ∫ y, (c * Q y) * R y ∂unitBallChebyshevMeasure d = 0
    simp_rw [mul_assoc]
    rw [integral_const_mul, hQ.2 m hm R hR, mul_zero]⟩

theorem unitBallOrthoPolySubmodule_def (d n : ℕ)
    (Q : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) :
    Q ∈ unitBallOrthoPolySubmodule d n ↔
      Q ∈ unitBallPolySubmodule d n ∧
        ∀ m < n, ∀ R ∈ unitBallPolySubmodule d m,
          ∫ y, Q y * R y ∂unitBallChebyshevMeasure d = 0 := by rfl

@[simp, grind =]
theorem mem_unitBallOrthoPolySubmodule_iff {d n : ℕ}
    {Q : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ} :
    Q ∈ unitBallOrthoPolySubmodule d n ↔
      Q ∈ unitBallPolySubmodule d n ∧
        ∀ m < n, ∀ R ∈ unitBallPolySubmodule d m,
          ∫ y, Q y * R y ∂unitBallChebyshevMeasure d = 0 := by rfl

/-- Upper-branch component $\mathsf{P}_n^+(W_0; x, y)$ on $\mathbb{B}^d$. -/
def unitBallKernelPlus (d n : ℕ)
    (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval (unitBallCosDist d x y)

theorem unitBallKernelPlus_def (d n : ℕ)
    (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    unitBallKernelPlus d n x y =
      (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval (unitBallCosDist d x y) := by rfl

@[simp, grind =]
theorem unitBallKernelPlus_apply (d n : ℕ)
    (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    unitBallKernelPlus d n x y =
      (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval (unitBallCosDist d x y) := by rfl

/-- Lower-branch component $\mathsf{P}_n^-(W_0; x, y)$ on $\mathbb{B}^d$. -/
def unitBallKernelMinus (d n : ℕ)
    (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval
    (⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ -
      Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) *
        Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2))

theorem unitBallKernelMinus_def (d n : ℕ)
    (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    unitBallKernelMinus d n x y =
      (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval
        (⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ -
          Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) *
            Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2)) := by rfl

@[simp, grind =]
theorem unitBallKernelMinus_apply (d n : ℕ)
    (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    unitBallKernelMinus d n x y =
      (scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval
        (⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ -
          Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) *
            Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2)) := by rfl

/-- Reproducing kernel $\mathsf{P}_n(W_0; x, y)$ of $\mathcal{V}_n(\mathbb{B}^d)$. -/
def unitBallReprodKernel (d n : ℕ)
    (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  (unitBallKernelPlus d n x y + unitBallKernelMinus d n x y) / 2

theorem unitBallReprodKernel_def (d n : ℕ)
    (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    unitBallReprodKernel d n x y =
      (unitBallKernelPlus d n x y + unitBallKernelMinus d n x y) / 2 := by rfl

@[simp, grind =]
theorem unitBallReprodKernel_apply (d n : ℕ)
    (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    unitBallReprodKernel d n x y =
      (unitBallKernelPlus d n x y + unitBallKernelMinus d n x y) / 2 := by rfl

private lemma unitBallReprodKernel_symm (d n : ℕ)
    (x y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    unitBallReprodKernel d n x y = unitBallReprodKernel d n y x := by
  rw [unitBallReprodKernel_def, unitBallReprodKernel_def, unitBallKernelPlus_def,
    unitBallKernelPlus_def, unitBallCosDist_symm, unitBallKernelMinus_def, unitBallKernelMinus_def,
    real_inner_comm, mul_comm (Real.sqrt _)]

/-- Pullback of `unitBallReprodKernel d n x` along `sphereToBall d` equals the average of the
degree-`n` zonal harmonics centered at the upper- and lower-hemisphere lifts of `x`. -/
theorem unitBallReprodKernel_comp_sphereToBall {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    unitBallReprodKernel d n x (sphereToBall d η) =
      ((MvPolynomial.zonalHarmonic n (unitBallEquivUpperHemisphere d x).1 : C(_, ℝ)) η +
        (MvPolynomial.zonalHarmonic n (unitBallEquivLowerHemisphere d x).1 : C(_, ℝ)) η) / 2 := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  rw [zonalHarmonic_eq_eval_scaledGegenbauerPoly hd n _ η,
    zonalHarmonic_eq_eval_scaledGegenbauerPoly hd n _ η,
    unitBallReprodKernel_def, unitBallKernelPlus_def, unitBallKernelMinus_def, unitBallCosDist_def]
  have hsqrt : Real.sqrt (1 - ‖(sphereToBall d η : EuclideanSpace ℝ (Fin d))‖ ^ 2) =
      |(η : E) (Fin.last d)| := by
    rw [norm_sphereToBall_sq, sub_sub_cancel, Real.sqrt_sq_eq_abs]
  have hin_plus : ⟪((unitBallEquivUpperHemisphere d x).1 : E), (η : E)⟫ =
      ⟪(x : EuclideanSpace ℝ (Fin d)), (sphereToBall d η : EuclideanSpace ℝ (Fin d))⟫ +
        Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) * (η : E) (Fin.last d) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [coe_unitBallEquivUpperHemisphere_apply_castSucc,
      coe_unitBallEquivUpperHemisphere_apply_last, coe_sphereToBall_apply,
      RCLike.inner_apply, conj_trivial]
    ring
  have hin_minus : ⟪((unitBallEquivLowerHemisphere d x).1 : E), (η : E)⟫ =
      ⟪(x : EuclideanSpace ℝ (Fin d)), (sphereToBall d η : EuclideanSpace ℝ (Fin d))⟫ -
        Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) * (η : E) (Fin.last d) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [coe_unitBallEquivLowerHemisphere_apply_castSucc,
      coe_unitBallEquivLowerHemisphere_apply_last, coe_sphereToBall_apply,
      RCLike.inner_apply, conj_trivial]
    ring
  rw [hsqrt, hin_plus, hin_minus]
  rcases abs_cases ((η : E) (Fin.last d)) with ⟨habs, _⟩ | ⟨habs, _⟩
  · rw [habs]
  · rw [habs]
    have h1 : ⟪(x : EuclideanSpace ℝ (Fin d)), (sphereToBall d η : EuclideanSpace ℝ (Fin d))⟫ +
        Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) * -(η : E) (Fin.last d) =
        ⟪(x : EuclideanSpace ℝ (Fin d)), (sphereToBall d η : EuclideanSpace ℝ (Fin d))⟫ -
          Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) * (η : E) (Fin.last d) := by ring
    have h2 : ⟪(x : EuclideanSpace ℝ (Fin d)), (sphereToBall d η : EuclideanSpace ℝ (Fin d))⟫ -
        Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) * -(η : E) (Fin.last d) =
        ⟪(x : EuclideanSpace ℝ (Fin d)), (sphereToBall d η : EuclideanSpace ℝ (Fin d))⟫ +
          Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) * (η : E) (Fin.last d) := by ring
    rw [h1, h2, add_comm ((scaledGegenbauerPoly _ _ _).eval _)]

private lemma unitBallReprodKernel_slice_mem_poly (d n : ℕ)
    (y : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (fun x ↦ unitBallReprodKernel d n x y) ∈ unitBallPolySubmodule d n := by
  let p := scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n
  have hp_deg : p.natDegree ≤ n := natDegree_scaledGegenbauerPoly_le _ _ n
  obtain ⟨R, hR_deg, hR_eval⟩ := exists_mvPolynomial_half_add_sub p
  let A : MvPolynomial (Fin d) ℝ :=
    ∑ i : Fin d, MvPolynomial.C ((y : EuclideanSpace ℝ (Fin d)) i) * MvPolynomial.X i
  let B : MvPolynomial (Fin d) ℝ :=
    MvPolynomial.C (1 - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2) *
      (1 - ∑ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ 2)
  have hA_deg : A.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]))
  have hB_deg : B.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦
      (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one]))
  let P : MvPolynomial (Fin d) ℝ :=
    ∑ s ∈ R.support, MvPolynomial.C (R.coeff s) * A ^ s 0 * B ^ s 1
  refine mem_unitBallPolySubmodule_iff.mpr ⟨P, ?_, fun x ↦ ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
    have hs_le : s 0 + 2 * s 1 ≤ n := (hR_deg s hs).trans hp_deg
    have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (R.coeff s)) (A ^ s 0)
    have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C (R.coeff s) * A ^ s 0) (B ^ s 1)
    rw [MvPolynomial.totalDegree_C, zero_add] at h1
    have hA_pow : (A ^ s 0).totalDegree ≤ s 0 :=
      (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hA_deg).trans (by omega))
    have hB_pow : (B ^ s 1).totalDegree ≤ 2 * s 1 :=
      (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hB_deg).trans (by omega))
    omega
  · have hA_ev : MvPolynomial.eval (x : EuclideanSpace ℝ (Fin d)) A =
        ⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ := by
      simp only [A, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, mul_comm]
    have hB_ev : MvPolynomial.eval (x : EuclideanSpace ℝ (Fin d)) B =
        (Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) *
          Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2)) ^ 2 := by
      have hx_sq := EuclideanSpace.norm_sq_eq (x : EuclideanSpace ℝ (Fin d))
      simp only [Real.norm_eq_abs, sq_abs] at hx_sq
      simp only [B, map_mul, map_sub, map_one, map_sum, map_pow, MvPolynomial.eval_C,
        MvPolynomial.eval_X, ← hx_sq, mul_pow, Real.sq_sqrt (one_sub_norm_sq_nonneg x),
        Real.sq_sqrt (one_sub_norm_sq_nonneg y)]
      ring
    rw [unitBallReprodKernel_def, unitBallKernelPlus_def, unitBallKernelMinus_def,
      unitBallCosDist_def, hR_eval, MvPolynomial.eval_eq']
    simp only [P, map_sum, map_mul, map_pow, MvPolynomial.eval_C, hA_ev, hB_ev]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, mul_assoc]

private def flipLastLinearIsometry (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun v := WithLp.toLp 2 (Fin.snoc (fun i : Fin d ↦ v (Fin.castSucc i)) (-v (Fin.last d)))
  invFun v := WithLp.toLp 2 (Fin.snoc (fun i : Fin d ↦ v (Fin.castSucc i)) (-v (Fin.last d)))
  left_inv v := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
      simp [Fin.snoc_last, Fin.snoc_castSucc]
  right_inv v := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
      simp [Fin.snoc_last, Fin.snoc_castSucc]
  map_add' u v := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Fin.snoc_last]; ring
    · simp [Fin.snoc_castSucc]
  map_smul' c v := by
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc]
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    simp

private lemma sphereEval_comp_sphereToBall_mem_harmonic {d n : ℕ}
    {Q : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hQ : Q ∈ unitBallOrthoPolySubmodule d n) :
    ∃ Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) n,
      ∀ η : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, Y η = Q (sphereToBall d η) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  let μS := TauCeti.Probability.uniformSphereMeasure E
  have : μS.IsOpenPosMeasure := MvPolynomial.instIsOpenPosMeasureUniformSphereMeasure
  obtain ⟨hQ_poly, hQ_ortho⟩ := mem_unitBallOrthoPolySubmodule_iff.mp hQ
  obtain ⟨P, hP_deg, hPQ⟩ := mem_unitBallPolySubmodule_iff.mp hQ_poly
  let P' : MvPolynomial (Fin (d + 1)) ℝ := MvPolynomial.rename Fin.castSucc P
  have hP'_deg : P'.totalDegree ≤ n := (MvPolynomial.totalDegree_rename_le _ _).trans hP_deg
  have hP'_eval (η : S) : MvPolynomial.sphereEval P' η = Q (sphereToBall d η) := by
    rw [hPQ, MvPolynomial.sphereEval_apply, MvPolynomial.eval_rename]
    exact congrArg (fun v ↦ MvPolynomial.eval v P)
      (funext fun i ↦ (coe_sphereToBall_apply d η i).symm)
  obtain ⟨Yfam, hYfam_mem, hYfam_sum⟩ := sphereEval_mem_le_exists_sum
    (MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule hP'_deg)
  have hortho_lt (m : ℕ) (hm : m < n)
      (H : C(S, ℝ)) (hH : H ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) m) :
      ∫ η : S, MvPolynomial.sphereEval P' η * H η ∂μS = 0 := by
    obtain ⟨p, hp, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hH
    have hp_deg : p.totalDegree ≤ m :=
      (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1.totalDegree_le
    let S_last : MvPolynomial (Fin d) ℝ :=
      1 - ∑ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ 2
    have hS_deg : S_last.totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
        ((MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦
          (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one]))))
    obtain ⟨q, hq_deg, hq_ev⟩ :=
      exists_mvPolynomial_even_last_subst d m S_last hS_deg p hp_deg
    let U := flipLastLinearIsometry d
    let Umap : S → S := Subtype.map U (fun x hx ↦ U.map_mem_unitSphere_iff x |>.mpr hx)
    have hUmap_eq (η : S) : Umap η = U.unitSphereEquiv η :=
      Subtype.ext (LinearIsometryEquiv.coe_unitSphereEquiv_apply U η).symm
    have hmp : MeasurePreserving Umap μS μS :=
      ⟨U.continuous.measurable.subtype_map _, U.map_uniformSphereMeasure⟩
    have hUmap_emb : MeasurableEmbedding Umap := by
      have hcoe : Umap = ⇑U.unitSphereEquiv := funext hUmap_eq
      rw [hcoe]
      exact U.isometry_unitSphereEquiv.continuous.measurableEmbedding
        U.unitSphereEquiv.injective
    have hU_ball (η : S) : sphereToBall d (Umap η) = sphereToBall d η := by
      ext i
      rw [coe_sphereToBall_apply, coe_sphereToBall_apply]
      change (U (η : E)) (Fin.castSucc i) = (η : E) (Fin.castSucc i)
      exact Fin.snoc_castSucc (α := fun _ : Fin (d + 1) ↦ ℝ) (-(η : E) (Fin.last d))
        (fun j : Fin d ↦ (η : E) (Fin.castSucc j)) i
    have hflip_int : ∫ η : S, MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p η ∂μS =
        ∫ η : S, MvPolynomial.sphereEval P' η *
          MvPolynomial.sphereEval p (Umap η) ∂μS := by
      conv_lhs => rw [← hmp.integral_comp hUmap_emb]
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [hP'_eval, hU_ball, ← hP'_eval]
    have heven_eq (η : S) :
        (MvPolynomial.sphereEval p η + MvPolynomial.sphereEval p (Umap η)) / 2 =
          MvPolynomial.eval (sphereToBall d η : EuclideanSpace ℝ (Fin d)) q := by
      have hz : ((η : E) (Fin.last d)) ^ 2 =
          MvPolynomial.eval (sphereToBall d η : EuclideanSpace ℝ (Fin d)) S_last := by
        have hsq := norm_sphereToBall_sq d η
        have hnorm := EuclideanSpace.norm_sq_eq (sphereToBall d η : EuclideanSpace ℝ (Fin d))
        simp only [Real.norm_eq_abs, sq_abs] at hnorm
        simp only [S_last, map_sub, map_one, map_sum, map_pow, MvPolynomial.eval_X, ← hnorm]
        linarith
      have hsnoc1 : Fin.snoc (fun i : Fin d ↦ (sphereToBall d η : EuclideanSpace ℝ (Fin d)) i)
          ((η : E) (Fin.last d)) = fun i ↦ (η : E) i := by
        ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i
      have hsnoc2 : Fin.snoc (fun i : Fin d ↦ (sphereToBall d η : EuclideanSpace ℝ (Fin d)) i)
          (-((η : E) (Fin.last d))) = fun i ↦ (Umap η : E) i := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Fin.snoc_last]
          change -((η : E) (Fin.last d)) = (U (η : E)) (Fin.last d)
          exact (Fin.snoc_last (α := fun _ : Fin (d + 1) ↦ ℝ) (-((η : E) (Fin.last d)))
            (fun j : Fin d ↦ (η : E) (Fin.castSucc j))).symm
        · simp only [Fin.snoc_castSucc, coe_sphereToBall_apply]
          change (η : E) (Fin.castSucc j) = (U (η : E)) (Fin.castSucc j)
          exact (Fin.snoc_castSucc (α := fun _ : Fin (d + 1) ↦ ℝ) (-((η : E) (Fin.last d)))
            (fun i : Fin d ↦ (η : E) (Fin.castSucc i)) j).symm
      simpa only [hsnoc1, hsnoc2, MvPolynomial.sphereEval_apply] using
        hq_ev (fun i ↦ (sphereToBall d η : EuclideanSpace ℝ (Fin d)) i)
          ((η : E) (Fin.last d)) hz
    have havg : ∫ η : S, MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p η ∂μS =
        ∫ η : S, Q (sphereToBall d η) *
          MvPolynomial.eval (sphereToBall d η : EuclideanSpace ℝ (Fin d)) q ∂μS := by
      have hUmap_cont : Continuous Umap := by
        have hcoe : Umap = ⇑U.unitSphereEquiv := funext hUmap_eq
        rw [hcoe]
        exact U.isometry_unitSphereEquiv.continuous
      have hi1 : Integrable (fun η : S ↦
          MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p η) μS :=
        ((MvPolynomial.sphereEval P').continuous.mul
          (MvPolynomial.sphereEval p).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun η : S ↦
          MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p (Umap η)) μS :=
        ((MvPolynomial.sphereEval P').continuous.mul
          ((MvPolynomial.sphereEval p).continuous.comp hUmap_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h2 : ∫ η : S, MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p η ∂μS =
          (∫ η : S, MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p η ∂μS +
            ∫ η : S, MvPolynomial.sphereEval P' η *
              MvPolynomial.sphereEval p (Umap η) ∂μS) / 2 := by
        rw [← hflip_int]; ring
      rw [h2, ← integral_add hi1 hi2, ← integral_div]
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      have hfac : (MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p η +
          MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p (Umap η)) / 2 =
          MvPolynomial.sphereEval P' η *
            ((MvPolynomial.sphereEval p η + MvPolynomial.sphereEval p (Umap η)) / 2) := by ring
      change (MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p η +
          MvPolynomial.sphereEval P' η * MvPolynomial.sphereEval p (Umap η)) / 2 = _
      rw [hfac, heven_eq η, hP'_eval]
    rw [havg]
    let R : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
      fun y ↦ MvPolynomial.eval (y : EuclideanSpace ℝ (Fin d)) q
    have hR_mem : R ∈ unitBallPolySubmodule d m :=
      mem_unitBallPolySubmodule_iff.mpr ⟨q, hq_deg, fun _ ↦ rfl⟩
    have hR_cont : Continuous (fun y ↦ Q y * R y) :=
      (continuous_of_mem_unitBallPolySubmodule hQ_poly).mul
        (continuous_of_mem_unitBallPolySubmodule hR_mem)
    change ∫ η : S, (fun y ↦ Q y * R y) (sphereToBall d η) ∂μS = 0
    rw [← integral_map (continuous_sphereToBall d).measurable.aemeasurable
        hR_cont.aestronglyMeasurable,
      ← unitBallChebyshevMeasure_def]
    exact hQ_ortho m hm R hR_mem
  have hY_zero : ∀ k ∈ Finset.range (n + 1), k ≠ n → Yfam k = 0 := by
    intro k hk hkn
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk_lt : k < n := lt_of_le_of_ne hk_le hkn
    have h0 := hortho_lt k hk_lt (Yfam k) (hYfam_mem k hk_le)
    rw [hYfam_sum] at h0
    have hsum_int : ∫ η : S, (∑ j ∈ Finset.range (n + 1), Yfam j) η * Yfam k η ∂μS =
        ∑ j ∈ Finset.range (n + 1), ∫ η : S, Yfam j η * Yfam k η ∂μS := by
      have hfun : (fun η : S ↦ (∑ j ∈ Finset.range (n + 1), Yfam j) η * Yfam k η) =
          fun η : S ↦ ∑ j ∈ Finset.range (n + 1), Yfam j η * Yfam k η := by
        ext η; simp [ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_mul]
      rw [hfun]
      exact integral_finsetSum _ fun j _ ↦
        ((Yfam j).continuous.mul (Yfam k).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [hsum_int, Finset.sum_eq_single k (fun j hj hjk ↦ ?_)
      (fun hnot ↦ False.elim (hnot hk))] at h0
    · have hlp0 : ContinuousMap.toLp 2 μS ℝ (Yfam k) = 0 := by
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        rw [← MvPolynomial.coe_sphericalHarmonicEquivLp_apply k ⟨Yfam k, hYfam_mem k hk_le⟩,
          ← Submodule.coe_inner, MvPolynomial.inner_sphericalHarmonicEquivLp_eq_integral]
        exact h0
      exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μS
        (hlp0.trans (map_zero _).symm)
    · rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
        (hYfam_mem j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) with ⟨pj, hpj, hpj_eq⟩
      rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (hYfam_mem k hk_le) with
        ⟨pk, hpk, hpk_eq⟩
      rw [← hpj_eq, ← hpk_eq]
      exact MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hpj hpk hjk
  refine ⟨Yfam n, hYfam_mem n le_rfl, fun η ↦ ?_⟩
  rw [← hP'_eval η, hYfam_sum, ContinuousMap.coe_sum, Finset.sum_apply,
    Finset.sum_eq_single n (fun k hk hkn ↦ by rw [hY_zero k hk hkn, ContinuousMap.zero_apply])
      (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self n))))]

/-- Parity of orthogonal polynomials on $\mathbb{B}^d$. -/
theorem eval_neg_of_mem_unitBallOrthoPolySubmodule {d n : ℕ}
    {Q : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hQ : Q ∈ unitBallOrthoPolySubmodule d n)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Q ⟨-(x : EuclideanSpace ℝ (Fin d)), by
      rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp x.2⟩ =
      (-1 : ℝ) ^ n * Q x := by
  obtain ⟨Y, hY, hYQ⟩ := sphereEval_comp_sphereToBall_mem_harmonic hQ
  obtain ⟨p, hp, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
  let ξ := (unitBallEquivUpperHemisphere d x).1
  have hneg_ball : sphereToBall d (-ξ) =
      ⟨-(x : EuclideanSpace ℝ (Fin d)), by
        rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp x.2⟩ := by
    ext i
    rw [coe_sphereToBall_apply]
    change ((-(ξ : EuclideanSpace ℝ (Fin (d + 1)))) :
        EuclideanSpace ℝ (Fin (d + 1))) (Fin.castSucc i) =
      -(x : EuclideanSpace ℝ (Fin d)) i
    rw [PiLp.neg_apply]
    simp [ξ]
  have hpos_ball : sphereToBall d ξ = x := by
    ext i
    rw [coe_sphereToBall_apply]
    exact coe_unitBallEquivUpperHemisphere_apply_castSucc d x i
  rw [← hneg_ball, ← hYQ (-ξ), ← hpos_ball, ← hYQ ξ, MvPolynomial.sphereEval_apply,
    MvPolynomial.sphereEval_apply]
  have hsmul : (fun i : Fin (d + 1) ↦ ((-ξ : sphere _ 1) : EuclideanSpace ℝ (Fin (d + 1))) i) =
      (-1 : ℝ) • fun i : Fin (d + 1) ↦ (ξ : EuclideanSpace ℝ (Fin (d + 1))) i := by
    ext i; simp
  have hhom := (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1
  rw [hsmul]
  exact hhom.eval_smul (-1) (fun i ↦ (ξ : EuclideanSpace ℝ (Fin (d + 1))) i)

/-- **Reproducing kernel addition formula on $\mathbb{B}^d$ (`2 ≤ d`)**. -/
theorem isReproducingKernelOn_unitBallReprodKernel {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    IsReproducingKernelOn (unitBallOrthoPolySubmodule d n)
      (unitBallChebyshevMeasure d) (unitBallReprodKernel d n) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let S := sphere (0 : E) 1
  let μS := TauCeti.Probability.uniformSphereMeasure E
  rw [isReproducingKernelOn_def]
  refine ⟨unitBallReprodKernel_symm d n, fun y ↦ ?_, fun Q hQ x ↦ ?_, fun Q hQ x ↦ ?_⟩
  · refine mem_unitBallOrthoPolySubmodule_iff.mpr ⟨unitBallReprodKernel_slice_mem_poly d n y,
      fun m hm R hR ↦ ?_⟩
    obtain ⟨P, hP_deg, hPR⟩ := mem_unitBallPolySubmodule_iff.mp hR
    let P' : MvPolynomial (Fin (d + 1)) ℝ := MvPolynomial.rename Fin.castSucc P
    have hP'_deg : P'.totalDegree ≤ m := (MvPolynomial.totalDegree_rename_le _ _).trans hP_deg
    have hcont : Continuous (fun z ↦ unitBallReprodKernel d n z y * R z) :=
      (continuous_of_mem_unitBallPolySubmodule (unitBallReprodKernel_slice_mem_poly d n y)).mul
        (continuous_of_mem_unitBallPolySubmodule hR)
    rw [unitBallChebyshevMeasure_def,
      integral_map (continuous_sphereToBall d).measurable.aemeasurable hcont.aestronglyMeasurable]
    have hrew : (fun η : S ↦ unitBallReprodKernel d n (sphereToBall d η) y *
          R (sphereToBall d η)) =
        fun η : S ↦ (((MvPolynomial.zonalHarmonic n (unitBallEquivUpperHemisphere d y).1 :
            C(S, ℝ)) η +
          (MvPolynomial.zonalHarmonic n (unitBallEquivLowerHemisphere d y).1 : C(S, ℝ)) η) / 2) *
          MvPolynomial.sphereEval P' η := by
      ext η
      rw [unitBallReprodKernel_symm, unitBallReprodKernel_comp_sphereToBall hd n y η, hPR,
        MvPolynomial.sphereEval_apply, MvPolynomial.eval_rename]
      congr 1
      exact congrArg (fun v ↦ MvPolynomial.eval v P)
        (funext fun i ↦ coe_sphereToBall_apply d η i)
    rw [hrew]
    obtain ⟨Yfam, hYfam_mem, hYfam_sum⟩ := sphereEval_mem_le_exists_sum
      (MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule hP'_deg)
    have hz_orth (ξ : S) :
        ∫ η : S, (MvPolynomial.zonalHarmonic n ξ : C(S, ℝ)) η *
          MvPolynomial.sphereEval P' η ∂μS = 0 := by
      rw [hYfam_sum]
      have hfun : (fun η : S ↦ (MvPolynomial.zonalHarmonic n ξ : C(S, ℝ)) η *
            (∑ k ∈ Finset.range (m + 1), Yfam k) η) =
          fun η : S ↦ ∑ k ∈ Finset.range (m + 1),
            (MvPolynomial.zonalHarmonic n ξ : C(S, ℝ)) η * Yfam k η := by
        ext η; simp [ContinuousMap.coe_sum, Finset.sum_apply, Finset.mul_sum]
      rw [hfun]
      have hint_sum := integral_finsetSum (Finset.range (m + 1)) (μ := μS)
        (f := fun k (η : S) ↦ (MvPolynomial.zonalHarmonic n ξ : C(S, ℝ)) η * Yfam k η) fun k _ ↦
        ((MvPolynomial.zonalHarmonic n ξ).1.continuous.mul
          (Yfam k).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [hint_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (MvPolynomial.zonalHarmonic n ξ).2
        with ⟨pz, hpz, hpz_eq⟩
      rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (hYfam_mem k hk_le)
        with ⟨pk, hpk, hpk_eq⟩
      rw [← hpz_eq, ← hpk_eq]
      exact MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hpz hpk
        (Nat.ne_of_gt (lt_of_le_of_lt hk_le hm))
    have hi_up : Integrable (fun η : S ↦
        (MvPolynomial.zonalHarmonic n (unitBallEquivUpperHemisphere d y).1 : C(S, ℝ)) η *
          MvPolynomial.sphereEval P' η) μS :=
      ((MvPolynomial.zonalHarmonic n _).1.continuous.mul
        (MvPolynomial.sphereEval P').continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_lo : Integrable (fun η : S ↦
        (MvPolynomial.zonalHarmonic n (unitBallEquivLowerHemisphere d y).1 : C(S, ℝ)) η *
          MvPolynomial.sphereEval P' η) μS :=
      ((MvPolynomial.zonalHarmonic n _).1.continuous.mul
        (MvPolynomial.sphereEval P').continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp_rw [div_mul_eq_mul_div, add_mul]
    rw [integral_div, integral_add hi_up hi_lo, hz_orth, hz_orth, add_zero, zero_div]
  · have hK_cont : Continuous (fun y ↦ unitBallReprodKernel d n x y) := by
      simpa only [unitBallReprodKernel_symm d n x] using
        continuous_of_mem_unitBallPolySubmodule (unitBallReprodKernel_slice_mem_poly d n x)
    exact (hK_cont.mul
      (continuous_of_mem_unitBallPolySubmodule hQ.1)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · obtain ⟨Y, hY, hYQ⟩ := sphereEval_comp_sphereToBall_mem_harmonic hQ
    have hK_cont : Continuous (fun y ↦ unitBallReprodKernel d n x y * Q y) := by
      have hc : Continuous (fun y ↦ unitBallReprodKernel d n x y) := by
        simpa only [unitBallReprodKernel_symm d n x] using
          continuous_of_mem_unitBallPolySubmodule (unitBallReprodKernel_slice_mem_poly d n x)
      exact hc.mul (continuous_of_mem_unitBallPolySubmodule hQ.1)
    rw [unitBallChebyshevMeasure_def,
      integral_map (continuous_sphereToBall d).measurable.aemeasurable
        hK_cont.aestronglyMeasurable]
    have hrew : (fun η : S ↦ unitBallReprodKernel d n x (sphereToBall d η) *
          Q (sphereToBall d η)) =
        fun η : S ↦ (((MvPolynomial.zonalHarmonic n (unitBallEquivUpperHemisphere d x).1 :
            C(S, ℝ)) η * Y η +
          (MvPolynomial.zonalHarmonic n (unitBallEquivLowerHemisphere d x).1 : C(S, ℝ)) η *
            Y η) / 2) := by
      ext η; rw [unitBallReprodKernel_comp_sphereToBall hd n x η, ← hYQ η]; ring
    have hi_up : Integrable (fun η : S ↦
        (MvPolynomial.zonalHarmonic n (unitBallEquivUpperHemisphere d x).1 : C(S, ℝ)) η *
          Y η) μS :=
      ((MvPolynomial.zonalHarmonic n _).1.continuous.mul
        Y.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi_lo : Integrable (fun η : S ↦
        (MvPolynomial.zonalHarmonic n (unitBallEquivLowerHemisphere d x).1 : C(S, ℝ)) η *
          Y η) μS :=
      ((MvPolynomial.zonalHarmonic n _).1.continuous.mul
        Y.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hrew, integral_div, integral_add hi_up hi_lo,
      MvPolynomial.integral_zonalHarmonic_mul n _ ⟨Y, hY⟩,
      MvPolynomial.integral_zonalHarmonic_mul n _ ⟨Y, hY⟩]
    change (Y _ + Y _) / 2 = Q x
    rw [hYQ, hYQ, ← unitBallEquivUpperHemisphere_symm_apply,
      (unitBallEquivUpperHemisphere d).symm_apply_apply,
      ← unitBallEquivLowerHemisphere_symm_apply,
      (unitBallEquivLowerHemisphere d).symm_apply_apply]
    ring

/-- Weighted reproducing-kernel formulation of the unit-ball addition formula with respect to
restricted Lebesgue measure on $\mathbb{B}^d$ and Chebyshev weight $(2 / \omega_d) W_0$. -/
theorem isWeightedReproducingKernelOn_unitBallReprodKernel {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    IsWeightedReproducingKernelOn (unitBallOrthoPolySubmodule d n)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).comap
        (Subtype.val : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → _))
      (fun x ↦ (2 / TauCeti.roundSphereVolume d) * unitBallChebyshevWeight d x)
      (unitBallReprodKernel d n) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B := closedBall (0 : E) 1
  let wE : E → ℝ := fun x ↦ (2 / TauCeti.roundSphereVolume d) * unitBallChebyshevWeight d x
  have hwE_meas : Measurable wE :=
    measurable_const.mul (measurable_const.div (Real.continuous_sqrt.measurable.comp
      (measurable_const.sub (continuous_norm.measurable.pow_const 2))))
  have hw_meas : Measurable (fun x : B ↦ wE x.1) := hwE_meas.comp measurable_subtype_coe
  have hw_nn : ∀ x : B, 0 ≤ wE x.1 := fun x ↦ by
    have hvol := TauCeti.roundSphereVolume_pos d
    dsimp only [wE, unitBallChebyshevWeight]
    positivity
  rw [isWeightedReproducingKernelOn_iff_withDensity hw_meas hw_nn]
  have hemb : MeasurableEmbedding (Subtype.val : B → E) :=
    MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
  have hmeas_eq :
      ((volume : Measure E).comap (Subtype.val : B → E)).withDensity
        (fun x : B ↦ ENNReal.ofReal (wE x.1)) =
      unitBallChebyshevMeasure d := by
    have hmap := hemb.map_withDensity_comp (μ := (volume : Measure E).comap (Subtype.val : B → E))
      (fun x : E ↦ ENNReal.ofReal (wE x))
    rw [hemb.map_comap, Subtype.range_coe, ← map_coe_unitBallChebyshevMeasure (by omega)] at hmap
    have hcomap := congrArg (Measure.comap (Subtype.val : B → E)) hmap
    rwa [hemb.comap_map, hemb.comap_map] at hcomap
  exact hmeas_eq ▸ isReproducingKernelOn_unitBallReprodKernel hd n

/-- Antipodal negation measurable equivalence $x \mapsto -x$ on $\mathbb{B}^d$. -/
def negBallMeasurableEquiv (d : ℕ) :
    closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ᵐ
      closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 where
  toFun x := ⟨-(x : EuclideanSpace ℝ (Fin d)), by
    rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp x.2⟩
  invFun x := ⟨-(x : EuclideanSpace ℝ (Fin d)), by
    rw [mem_closedBall_zero_iff, norm_neg]; exact mem_closedBall_zero_iff.mp x.2⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  measurable_toFun := continuous_subtype_val.neg.subtype_mk _ |>.measurable
  measurable_invFun := continuous_subtype_val.neg.subtype_mk _ |>.measurable

@[simp, grind =]
theorem coe_negBallMeasurableEquiv_apply (d : ℕ)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (negBallMeasurableEquiv d x : EuclideanSpace ℝ (Fin d)) = -(x : EuclideanSpace ℝ (Fin d)) := by
  rfl

theorem measurePreserving_negBall (d : ℕ) :
    MeasurePreserving (negBallMeasurableEquiv d)
      (unitBallChebyshevMeasure d) (unitBallChebyshevMeasure d) := by
  refine ⟨(negBallMeasurableEquiv d).measurable, ?_⟩
  let negL : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    LinearIsometryEquiv.neg ℝ
  have hmp_map := negL.map_uniformSphereMeasure
  rw [unitBallChebyshevMeasure_def,
    Measure.map_map (negBallMeasurableEquiv d).measurable (continuous_sphereToBall d).measurable]
  have hcomm : negBallMeasurableEquiv d ∘ sphereToBall d =
      sphereToBall d ∘ (Subtype.map negL fun _ hx ↦ by simpa using hx) := by
    ext ξ i
    dsimp only [Function.comp_apply]
    rw [coe_negBallMeasurableEquiv_apply, PiLp.neg_apply, coe_sphereToBall_apply,
      coe_sphereToBall_apply]
    rfl
  rw [hcomm, ← Measure.map_map (continuous_sphereToBall d).measurable
    (negL.continuous.measurable.subtype_map _), hmp_map]

private lemma continuous_unitBallKernelPlus_mul {d n : ℕ}
    {Q : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ} (hQ : Continuous Q)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Continuous (fun y ↦ unitBallKernelPlus d n x y * Q y) := by
  simp_rw [unitBallKernelPlus_def, unitBallCosDist_def]
  exact ((scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).continuous.comp
    ((continuous_const.inner continuous_subtype_val).add
      (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_subtype_val.norm.pow 2)))))).mul hQ

private lemma continuous_unitBallKernelMinus_mul {d n : ℕ}
    {Q : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ} (hQ : Continuous Q)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Continuous (fun y ↦ unitBallKernelMinus d n x y * Q y) :=
  ((scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).continuous.comp
    ((continuous_const.inner continuous_subtype_val).sub
      (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_subtype_val.norm.pow 2)))))).mul hQ

/-- **Upper-branch reproducing integral on $\mathbb{B}^d$ (`2 ≤ d`)**. -/
theorem integral_unitBallKernelPlus_mul_eq {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {Q : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hQ : Q ∈ unitBallOrthoPolySubmodule d n)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∫ y, unitBallKernelPlus d n x y * Q y ∂unitBallChebyshevMeasure d = Q x := by
  have hQc := continuous_of_mem_unitBallPolySubmodule hQ.1
  have hmp := measurePreserving_negBall d
  have heq_int : ∫ y, unitBallKernelPlus d n x y * Q y ∂unitBallChebyshevMeasure d =
      ∫ y, unitBallKernelMinus d n x y * Q y ∂unitBallChebyshevMeasure d := by
    rw [← hmp.integral_comp (negBallMeasurableEquiv d).measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [Function.comp_apply]
    have hQneg := eval_neg_of_mem_unitBallOrthoPolySubmodule hQ y
    change unitBallKernelPlus d n x ⟨-(y : EuclideanSpace ℝ (Fin d)), _⟩ *
      Q ⟨-(y : EuclideanSpace ℝ (Fin d)), _⟩ = _
    rw [hQneg, unitBallKernelPlus_def, unitBallCosDist_def, inner_neg_right, norm_neg,
      show -⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ +
          Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) *
            Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2) =
        -(⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ -
          Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) *
            Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2)) by ring,
      scaledGegenbauerPoly_eval_neg, unitBallKernelMinus_def]
    have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
    linear_combination
      ((scaledGegenbauerPoly ℝ (((d : ℝ) - 1) / 2) n).eval
        (⟪(x : EuclideanSpace ℝ (Fin d)), (y : EuclideanSpace ℝ (Fin d))⟫ -
          Real.sqrt (1 - ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) *
            Real.sqrt (1 - ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 2)) * Q y) * h1
  have hrep := (isReproducingKernelOn_unitBallReprodKernel hd n).integral_mul hQ x
  have havg : ∫ y, unitBallReprodKernel d n x y * Q y ∂unitBallChebyshevMeasure d =
      (∫ y, unitBallKernelPlus d n x y * Q y ∂unitBallChebyshevMeasure d +
        ∫ y, unitBallKernelMinus d n x y * Q y ∂unitBallChebyshevMeasure d) / 2 := by
    simp_rw [unitBallReprodKernel_def, div_mul_eq_mul_div, add_mul]
    rw [integral_div, integral_add
      ((continuous_unitBallKernelPlus_mul hQc x).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_unitBallKernelMinus_mul hQc x).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
  linarith

/-- **Lower-branch reproducing integral on $\mathbb{B}^d$ (`2 ≤ d`)**. -/
theorem integral_unitBallKernelMinus_mul_eq {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {Q : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hQ : Q ∈ unitBallOrthoPolySubmodule d n)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∫ y, unitBallKernelMinus d n x y * Q y ∂unitBallChebyshevMeasure d = Q x := by
  have hQc := continuous_of_mem_unitBallPolySubmodule hQ.1
  have hrep := (isReproducingKernelOn_unitBallReprodKernel hd n).integral_mul hQ x
  have hplus := integral_unitBallKernelPlus_mul_eq hd n hQ x
  simp_rw [unitBallReprodKernel_def, div_mul_eq_mul_div, add_mul] at hrep
  rw [integral_div, integral_add
     ((continuous_unitBallKernelPlus_mul hQc x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_unitBallKernelMinus_mul hQc x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), hplus] at hrep
  linarith

/-- **Non-polynomiality of `unitBallKernelPlus`** (`2 ≤ d`). -/
theorem unitBallKernelPlus_one_notMem_unitBallPolySubmodule {d : ℕ} (hd : 2 ≤ d) :
    (fun x : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ unitBallKernelPlus d 1 x 0) ∉
      unitBallPolySubmodule d 1 := by
  rintro hmem
  obtain ⟨P, hP_deg, hP_ev⟩ := mem_unitBallPolySubmodule_iff.mp hmem
  let i₀ : Fin d := ⟨0, by omega⟩
  let e₀ : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨EuclideanSpace.single i₀ (1 : ℝ), by rw [mem_closedBall_zero_iff, PiLp.norm_single]; norm_num⟩
  let me₀ : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨-EuclideanSpace.single i₀ (1 : ℝ), by
      rw [mem_closedBall_zero_iff, norm_neg, PiLp.norm_single]; norm_num⟩
  have haff : MvPolynomial.eval (e₀ : EuclideanSpace ℝ (Fin d)) P +
      MvPolynomial.eval (me₀ : EuclideanSpace ℝ (Fin d)) P =
      2 * MvPolynomial.eval (0 : EuclideanSpace ℝ (Fin d)) P := by
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', MvPolynomial.eval_eq',
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_le : (∑ i : Fin d, s i) ≤ 1 := by
      have h1 : s.sum (fun _ e ↦ e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hs
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h1
      exact h1.trans hP_deg
    by_cases hs0 : s = 0
    · subst hs0; simp; ring
    · obtain ⟨j, hj⟩ : ∃ j : Fin d, s j ≠ 0 := by
        by_contra! hall; exact hs0 (Finsupp.ext hall)
      have hprod0 : (∏ i : Fin d, (0 : EuclideanSpace ℝ (Fin d)) i ^ s i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
      have hsj1 : s j = 1 := by
        have hle := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (s i)) (Finset.mem_univ j)
        omega
      have hother : ∀ i : Fin d, i ≠ j → s i = 0 := fun i hij ↦ by
        have hpair : s i + s j ≤ ∑ k : Fin d, s k := by
          simpa [Finset.sum_pair hij] using
            Finset.sum_le_sum_of_subset (f := fun k ↦ s k) (Finset.subset_univ {i, j})
        omega
      have hprod_pos : (∏ i : Fin d, (e₀ : EuclideanSpace ℝ (Fin d)) i ^ s i) =
          (e₀ : EuclideanSpace ℝ (Fin d)) j := by
        rw [← Finset.prod_subset (s₁ := {j}) (Finset.subset_univ _)]
        · rw [Finset.prod_singleton, hsj1, pow_one]
        · intro i _ hi; rw [hother i (Finset.notMem_singleton.mp hi), pow_zero]
      have hprod_neg : (∏ i : Fin d, (me₀ : EuclideanSpace ℝ (Fin d)) i ^ s i) =
          -(e₀ : EuclideanSpace ℝ (Fin d)) j := by
        rw [← Finset.prod_subset (s₁ := {j}) (Finset.subset_univ _)]
        · rw [Finset.prod_singleton, hsj1, pow_one]; rfl
        · intro i _ hi; rw [hother i (Finset.notMem_singleton.mp hi), pow_zero]
      rw [hprod0, hprod_pos, hprod_neg]; ring
  have he₀_val : unitBallKernelPlus d 1 e₀ 0 = 0 := by
    rw [unitBallKernelPlus_def, unitBallCosDist_def]
    have hn : ‖(e₀ : EuclideanSpace ℝ (Fin d))‖ = 1 := by
      change ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1; rw [PiLp.norm_single]; norm_num
    simp [hn]
  have hme₀_val : unitBallKernelPlus d 1 me₀ 0 = 0 := by
    rw [unitBallKernelPlus_def, unitBallCosDist_def]
    have hn : ‖(me₀ : EuclideanSpace ℝ (Fin d))‖ = 1 := by
      change ‖-EuclideanSpace.single i₀ (1 : ℝ)‖ = 1; rw [norm_neg, PiLp.norm_single]; norm_num
    simp [hn]
  have h0_val : unitBallKernelPlus d 1 0 0 = (d : ℝ) + 1 := by
    have hd1 : (d : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    rw [unitBallKernelPlus_def, unitBallCosDist_self, eval_scaledGegenbauerPoly,
      Polynomial.gegenbauerPoly_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Nat.cast_one]
    field_simp [hd1]; ring
  have h1 := hP_ev e₀
  have h2 := hP_ev me₀
  have h3 := hP_ev 0
  have h0_coe : ((0 : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) : EuclideanSpace ℝ (Fin d)) =
      0 := rfl
  rw [he₀_val] at h1; rw [hme₀_val] at h2; rw [h0_val, h0_coe] at h3
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  linarith

end UnitBallReproducingKernel

end Papers.arxiv_2204_05696

end
