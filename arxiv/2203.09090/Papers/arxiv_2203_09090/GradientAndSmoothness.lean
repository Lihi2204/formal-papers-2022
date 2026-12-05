module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiao Wu, Seungnyun Kim, Byonghyo Shim,
   "Energy-Efficient Power Control and Beamforming for Reconfigurable Intelligent Surface-Aided
   Uplink IoT Networks", arXiv:2203.09090 (v1), https://arxiv.org/abs/2203.09090. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Papers.arxiv_2203_09090.ManifoldOperators
public import Papers.arxiv_2203_09090.SystemModel
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Euclidean and Riemannian Gradients, RCG Updates, Strong Wolfe, and Smoothness

Formalizes Section III-A–B, Algorithm 2, Section IV-A (Definition 3, Proposition 1), and
Appendix A of Wu–Kim–Shim (`arXiv:2203.09090v1`).

## Main declarations

- **Product manifold gradients & retraction tangent derivatives**: `mgradient_prod_separable`,
  `hasDerivAt_circleRetract_zero`, `hasDerivAt_obliqueRetract_zero`,
  `hasDerivAt_prodRetract_zero`, `mem_prodTangentSet_of_hasDerivAt_mem`.
- **Euclidean & Riemannian gradients, Appendix A quadratic form**: `beamCols`, `beamMatrix`,
  `risLagrangianProd`, `channelGainGradTheta`, `channelGainGradW`, `paperWirtingerGradTheta`,
  `paperWirtingerGradW`, `lagrangianGradTheta`, `lagrangianGradW`, `lagrangianGrad`,
  `hasDerivAt_channelGain_theta`, `hasDerivAt_channelGain_w`, `hasDerivAt_risLagrangianProd_add`,
  `riemannianGradTheta`, `riemannianGradW`, `riemannianGradL`, `riemannianGradL_mem`,
  `prodInner_riemannianGradL_eq`, `hasDerivAt_risLagrangianProd_prodRetract_zero`,
  `appendixAQuadraticB`, `appendixAQuadraticb`, `appendixAQuadraticConst`,
  `risLagrangianProd_eq_quadratic_theta`, `lagrangianGradTheta_eq_two_mul_quadratic`.
- **Algorithm 2, Fletcher–Reeves RCG & Strong Wolfe**: `prodToEuc`, `rcgBeta`,
  `rcgBeta_eq_norm_sq_div`, `rcgNextDir`, `rcgNextDir_mem`, `SatisfiesRiemannianStrongWolfe`,
  `satisfiesRiemannianStrongWolfe_iff_eq42`, `SatisfiesRiemannianStrongWolfe.satisfiesArmijo`,
  `IsRCGTrajectory`, `IsRCGTrajectory.mem_manifold`, `IsRCGTrajectory.mem_tangent`,
  `IsRCGTrajectory.eq_of_grad_eq_zero`.
- **Lower boundedness & Lipschitz smoothness (Proposition 1)**: `continuous_risLagrangianProd`,
  `risLagrangianProd_bddBelow`, `risLagrangianProd_explicit_lower_bound`,
  `continuous_riemannianGradL`, `lipschitz_riemannianGradL_on_manifold`,
  `riemannianGradL_prodRetract_lipschitz_uniform`, `proposition_1`.

## Source correspondence

- `bare_jrnl.tex`: Section III-A (Eq. (14), Def. 2), Section III-B (Lemma 5, Eqs. (28)–(35),
  (41), Algorithm 2), Section IV-A (Def. 3 Eqs. (40)–(42), Prop. 1 Eq. (43)), Appendix A.
-/

public section

namespace Papers.arxiv_2203_09090

open Complex Finset Matrix Metric
open scoped ComplexConjugate ContDiff Manifold Matrix Matrix.Norms.Frobenius
  RealInnerProductSpace TauCeti

noncomputable section

/-! ### 1. Product Riemannian Gradient and Retraction Curve Derivatives (Eq. (14), Def. 2) -/

section ProductGradientAndCurve

/-- On a Riemannian product `M₁ × M₂`, the Riemannian gradient of a separable objective
`fun p ↦ f₁ p.1 + f₂ p.2` decomposes into `(mgradient I₁ f₁ p.1, mgradient I₂ f₂ p.2)` via
`TauCeti.Manifold.tangentSpaceProdEquiv` (Eq. (14)). -/
theorem mgradient_prod_separable {E₁ E₂ H₁ H₂ M₁ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [IsManifold I₁ 1 M₁] [Bundle.RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [IsManifold I₂ 1 M₂] [Bundle.RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    {f₁ : M₁ → ℝ} {f₂ : M₂ → ℝ} (p : M₁ × M₂)
    (hf₁ : MDifferentiableAt I₁ 𝓘(ℝ) f₁ p.1) (hf₂ : MDifferentiableAt I₂ 𝓘(ℝ) f₂ p.2) :
    TauCeti.Manifold.tangentSpaceProdEquiv p
        (TauCeti.Manifold.mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p) =
      (TauCeti.Manifold.mgradient I₁ f₁ p.1, TauCeti.Manifold.mgradient I₂ f₂ p.2) := by
  have heq : TauCeti.Manifold.mgradient (I₁.prod I₂) (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) p =
      (TauCeti.Manifold.tangentSpaceProdEquiv p).symm
        (TauCeti.Manifold.mgradient I₁ f₁ p.1, TauCeti.Manifold.mgradient I₂ f₂ p.2) := by
    symm; rw [TauCeti.Manifold.eq_mgradient_iff]; intro v
    rw [TauCeti.Manifold.inner_tangentSpace_prod, ContinuousLinearEquiv.apply_symm_apply,
      TauCeti.Manifold.inner_mgradient, TauCeti.Manifold.inner_mgradient,
      show (fun q : M₁ × M₂ ↦ f₁ q.1 + f₂ q.2) = (f₁ ∘ Prod.fst) + (f₂ ∘ Prod.snd) from rfl,
      mvfderiv_add (hf₁.comp p mdifferentiableAt_fst) (hf₂.comp p mdifferentiableAt_snd),
      add_apply, TauCeti.mvfderiv_comp_fst_apply, TauCeti.mvfderiv_comp_snd_apply,
      TauCeti.Manifold.tangentSpaceProdEquiv_apply]
  rw [heq, ContinuousLinearEquiv.apply_symm_apply]

private lemma hasDerivAt_pi_apply {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ι → E} {v : ι → E} {t₀ : ℝ}
    (hf : ∀ i, HasDerivAt (fun t ↦ f t i) (v i) t₀) : HasDerivAt f v t₀ := by
  simpa using (hasFDerivAt_pi.mpr fun i ↦ (hf i).hasFDerivAt).hasDerivAt

private lemma hasDerivAt_inv_sqrt_one_add_sq_mul (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * c) : ℂ)) 0 0 := by
  have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 * c) 0 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).mul_const c).const_add 1
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2 * c)) 0 0 := by
    simpa using hpoly.sqrt (by norm_num : (1 + (0 : ℝ) ^ 2 * c) ≠ 0)
  simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hsqrt

private lemma hasDerivAt_matrix_of_entrywise {M K : ℕ}
    {f : ℝ → Matrix (Fin M) (Fin K) ℂ} {V : Matrix (Fin M) (Fin K) ℂ} {t₀ : ℝ}
    (hf : ∀ m k, HasDerivAt (fun t ↦ f t m k) (V m k) t₀) : HasDerivAt f V t₀ := by
  let L : (Fin M → Fin K → ℂ) →L[ℝ] Matrix (Fin M) (Fin K) ℂ :=
    (LinearMap.id : (Fin M → Fin K → ℂ) →ₗ[ℝ] Matrix (Fin M) (Fin K) ℂ).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt t₀ (hasDerivAt_pi_apply fun m ↦ hasDerivAt_pi_apply (hf m))

private lemma hasDerivAt_ofReal_zero : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := by
  simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id' 0)

/-- Derivative at `t = 0` of the circle retraction curve `t ↦ circleRetract θ (t • v)`
equals `v` (`bare_jrnl.tex:423`, Def. 2). -/
theorem hasDerivAt_circleRetract_zero {N : ℕ} {θ v : Fin N → ℂ}
    (hθ : θ ∈ ComplexCircleManifold N) (hv : v ∈ circleTangentSet θ) :
    HasDerivAt (fun t : ℝ ↦ circleRetract θ (t • v)) v 0 := by
  refine hasDerivAt_pi_apply fun n ↦ ?_
  have hfn : (fun t : ℝ ↦ circleRetract θ (t • v) n) =
      fun t : ℝ ↦ (θ n + (t : ℂ) * v n) / (Real.sqrt (1 + t ^ 2 * ‖v n‖ ^ 2) : ℂ) := by
    ext t; rw [circleRetract_apply]
    have htv : t • v ∈ circleTangentSet θ := (circleTangentSet_iff _ _).mpr fun j ↦ by
      rw [Pi.smul_apply, Complex.real_smul, mul_left_comm, Complex.re_ofReal_mul,
        (circleTangentSet_iff _ _).mp hv j, mul_zero]
    have hsq := norm_sq_add_tangent_circle hθ htv n
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsq
    have hnorm : ‖θ n + (t • v) n‖ = Real.sqrt (1 + t ^ 2 * ‖v n‖ ^ 2) := by
      rw [Pi.smul_apply, ← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [Pi.smul_apply, Complex.real_smul] at hnorm ⊢; rw [hnorm]
  rw [hfn]
  have hnum : HasDerivAt (fun t : ℝ ↦ θ n + (t : ℂ) * v n) (v n) 0 := by
    simpa using (hasDerivAt_ofReal_zero.mul_const (v n)).const_add (θ n)
  simpa using hnum.fun_div (hasDerivAt_inv_sqrt_one_add_sq_mul (‖v n‖ ^ 2))
    (by norm_num : (Real.sqrt (1 + (0 : ℝ) ^ 2 * ‖v n‖ ^ 2) : ℂ) ≠ 0)

/-- Derivative at `t = 0` of the oblique retraction curve `t ↦ obliqueRetract W (t • V)`
equals `V` (`bare_jrnl.tex:423`, Def. 2). -/
theorem hasDerivAt_obliqueRetract_zero {M K : ℕ} {W V : Matrix (Fin M) (Fin K) ℂ}
    (hW : W ∈ ComplexObliqueManifold M K) (hV : V ∈ obliqueTangentSet W) :
    HasDerivAt (fun t : ℝ ↦ obliqueRetract W (t • V)) V 0 := by
  refine hasDerivAt_matrix_of_entrywise fun m k ↦ ?_
  have hfn : (fun t : ℝ ↦ obliqueRetract W (t • V) m k) = fun t : ℝ ↦
      (W m k + (t : ℂ) * V m k) /
        (Real.sqrt (1 + t ^ 2 * ∑ m' : Fin M, Complex.normSq (V m' k)) : ℂ) := by
    ext t; rw [obliqueRetract_apply]
    have htV : t • V ∈ obliqueTangentSet W := (mem_obliqueTangentSet_iff _ _).mpr fun j ↦ by
      simp_rw [Matrix.smul_apply, Complex.real_smul, mul_left_comm, Complex.re_ofReal_mul,
        ← Finset.mul_sum, (mem_obliqueTangentSet_iff _ _).mp hV j, mul_zero]
    have hsm : ∑ m' : Fin M, Complex.normSq ((t • V) m' k) =
        t ^ 2 * ∑ m' : Fin M, Complex.normSq (V m' k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [Matrix.smul_apply, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, sq]
    rw [sum_normSq_col_add_tangent_oblique hW htV k, hsm]
    simp only [Matrix.smul_apply, Complex.real_smul]
  rw [hfn]
  have hnum : HasDerivAt (fun t : ℝ ↦ W m k + (t : ℂ) * V m k) (V m k) 0 := by
    simpa using (hasDerivAt_ofReal_zero.mul_const (V m k)).const_add (W m k)
  simpa using hnum.fun_div
    (hasDerivAt_inv_sqrt_one_add_sq_mul (∑ m' : Fin M, Complex.normSq (V m' k))) (by norm_num)

/-- Derivative at `t = 0` of the product retraction curve `t ↦ prodRetract θ W (t • v)`
equals `v` (`bare_jrnl.tex:423`, Def. 2). -/
theorem hasDerivAt_prodRetract_zero {N M K : ℕ}
    {θ : Fin N → ℂ} {W : Matrix (Fin M) (Fin K) ℂ}
    (hθ : θ ∈ ComplexCircleManifold N) (hW : W ∈ ComplexObliqueManifold M K)
    {v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} (hv : v ∈ prodTangentSet θ W) :
    HasDerivAt (fun t : ℝ ↦ prodRetract θ W (t • v)) v 0 := by
  rw [show (fun t : ℝ ↦ prodRetract θ W (t • v)) = fun t : ℝ ↦
    (circleRetract θ (t • v.1), obliqueRetract W (t • v.2)) by
      ext t <;> simp [prodRetract_fst, prodRetract_snd]]
  exact (hasDerivAt_circleRetract_zero hθ hv.1).prodMk (hasDerivAt_obliqueRetract_zero hW hv.2)

/-- Converse curve-tangent characterization (`bare_jrnl.tex:354`): every differentiable curve in
`ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K` through `(θ, W)` at `t = 0` has velocity
`v ∈ prodTangentSet θ W`. -/
theorem mem_prodTangentSet_of_hasDerivAt_mem {N M K : ℕ} {θ : Fin N → ℂ}
    {W : Matrix (Fin M) (Fin K) ℂ} {γ : ℝ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ}
    {v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} (hγ0 : γ 0 = (θ, W))
    (hγ_mem : ∀ᶠ t in nhds (0 : ℝ),
      γ t ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K)
    (hγ_deriv : HasDerivAt γ v 0) : v ∈ prodTangentSet θ W := by
  refine ⟨(circleTangentSet_iff _ _).mpr fun n ↦ ?_,
    (mem_obliqueTangentSet_iff _ _).mpr fun k ↦ ?_⟩
  · have hγ1 : HasDerivAt (fun t ↦ (γ t).1 n) (v.1 n) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) n).comp
        (ContinuousLinearMap.fst ℝ (Fin N → ℂ)
          (Matrix (Fin M) (Fin K) ℂ))).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
    have h0 : (γ 0).1 n = θ n := by rw [hγ0]
    have hf : HasFDerivAt (fun z : ℂ ↦ ‖z‖ ^ 2) ((2 : ℕ) • innerSL ℝ (θ n)) ((γ 0).1 n) :=
      h0.symm ▸ (hasStrictFDerivAt_norm_sq (θ n)).hasFDerivAt
    have hns := hf.comp_hasDerivAt 0 hγ1
    have hev : ((fun z : ℂ ↦ ‖z‖ ^ 2) ∘ fun t ↦ (γ t).1 n)
        =ᶠ[nhds (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hγ_mem] with t ht; rw [Function.comp_apply, ht.1 n, one_pow]
    have huniq := hns.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev)
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, Complex.inner,
      mul_comm (v.1 n)] at huniq; linarith
  · let colCLM : Matrix (Fin M) (Fin K) ℂ →L[ℝ] Fin M → ℂ :=
      ({ toFun := fun A m ↦ A m k, map_add' := fun _ _ ↦ rfl,
         map_smul' := fun _ _ ↦ rfl } :
        Matrix (Fin M) (Fin K) ℂ →ₗ[ℝ] Fin M → ℂ).toContinuousLinearMap
    have hγ2 (m : Fin M) : HasDerivAt (fun t ↦ (γ t).2 m k) (v.2 m k) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin M) (φ := fun _ ↦ ℂ) m).comp
        (colCLM.comp (ContinuousLinearMap.snd ℝ (Fin N → ℂ)
          (Matrix (Fin M) (Fin K) ℂ)))).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
    have hsum_d : HasDerivAt (fun t ↦ ∑ m : Fin M, ‖(γ t).2 m k‖ ^ 2)
        (∑ m : Fin M, (((2 : ℕ) • innerSL ℝ (W m k)) (v.2 m k))) 0 := by
      refine HasDerivAt.fun_sum fun m _ ↦ ?_
      have h0m : (γ 0).2 m k = W m k := by rw [hγ0]
      exact (h0m.symm ▸ (hasStrictFDerivAt_norm_sq (W m k)).hasFDerivAt :
        HasFDerivAt (fun z : ℂ ↦ ‖z‖ ^ 2) ((2 : ℕ) • innerSL ℝ (W m k))
          ((γ 0).2 m k)).comp_hasDerivAt 0 (hγ2 m)
    have hev : (fun t ↦ ∑ m : Fin M, ‖(γ t).2 m k‖ ^ 2) =ᶠ[nhds (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hγ_mem] with t ht
      simpa only [Complex.normSq_eq_norm_sq] using
        (mem_complexObliqueManifold_iff (γ t).2).mp ht.2 k
    have huniq := hsum_d.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev)
    have hinner : ∑ m : Fin M, (((2 : ℕ) • innerSL ℝ (W m k)) (v.2 m k)) =
        2 * ∑ m : Fin M, (starRingEnd ℂ (W m k) * v.2 m k).re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [nsmul_eq_mul, Complex.inner, mul_comm (v.2 m k)]; ring
    linarith [huniq, hinner]

end ProductGradientAndCurve

/-! ### 2. Exact Euclidean and Riemannian Gradients of `channelGain` and `risLagrangian` -/

section Gradients

/-- Column view converting a beamforming matrix `W ∈ ℂ^{M × K}` to column vectors
`k ↦ W · k`. -/
def beamCols {M K : ℕ} (W : Matrix (Fin M) (Fin K) ℂ) : Fin K → Fin M → ℂ :=
  fun k m ↦ W m k

/-- Definition of `beamCols`. -/
theorem beamCols_def {M K : ℕ} (W : Matrix (Fin M) (Fin K) ℂ) :
    beamCols W = fun k m ↦ W m k := by ext k m; rw [beamCols]

@[simp] theorem beamCols_apply {M K : ℕ} (W : Matrix (Fin M) (Fin K) ℂ) (k : Fin K)
    (m : Fin M) : beamCols W k m = W m k := by rw [beamCols]

@[simp] theorem beamCols_zero {M K : ℕ} :
    beamCols (0 : Matrix (Fin M) (Fin K) ℂ) = 0 := by ext k m; simp [beamCols_apply]

@[simp] theorem beamCols_add {M K : ℕ} (W₁ W₂ : Matrix (Fin M) (Fin K) ℂ) :
    beamCols (W₁ + W₂) = beamCols W₁ + beamCols W₂ := by ext k m; simp [beamCols_apply]

@[simp] theorem beamCols_smul {M K : ℕ} (c : ℝ) (W : Matrix (Fin M) (Fin K) ℂ) :
    beamCols (c • W) = c • beamCols W := by ext k m; simp [beamCols_apply]

/-- Matrix assembly from column vectors `w : Fin K → Fin M → ℂ`. -/
def beamMatrix {M K : ℕ} (w : Fin K → Fin M → ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun m k ↦ w k m

/-- Definition of `beamMatrix`. -/
theorem beamMatrix_def {M K : ℕ} (w : Fin K → Fin M → ℂ) :
    beamMatrix w = Matrix.of fun m k ↦ w k m := by rw [beamMatrix]

@[simp] theorem beamMatrix_apply {M K : ℕ} (w : Fin K → Fin M → ℂ) (m : Fin M) (k : Fin K) :
    beamMatrix w m k = w k m := by rw [beamMatrix, Matrix.of_apply]

@[simp] theorem beamCols_beamMatrix {M K : ℕ} (w : Fin K → Fin M → ℂ) :
    beamCols (beamMatrix w) = w := by ext k m; rw [beamCols_apply, beamMatrix_apply]

@[simp] theorem beamMatrix_beamCols {M K : ℕ} (W : Matrix (Fin M) (Fin K) ℂ) :
    beamMatrix (beamCols W) = W := by ext m k; rw [beamMatrix_apply, beamCols_apply]

/-- `beamInner` equals the sum of columnwise `phaseInner` products. -/
theorem beamInner_eq_sum_phaseInner {M K : ℕ} (W₁ W₂ : Matrix (Fin M) (Fin K) ℂ) :
    beamInner W₁ W₂ = ∑ k : Fin K, phaseInner (beamCols W₁ k) (beamCols W₂ k) := by
  rw [beamInner_eq_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [phaseInner_def]; simp_rw [beamCols_apply]

/-- Lagrangian objective `L(θ, W, λ)` written on the product carrier
`(Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ` (Eq. (19), (24)). -/
def risLagrangianProd {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ)
    (x : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : ℝ :=
  risLagrangian d G u σSq rMin p lmbd x.1 (beamCols x.2)

/-- Definition of `risLagrangianProd`. -/
theorem risLagrangianProd_def {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ)
    (x : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : risLagrangianProd d G u σSq rMin p lmbd x =
      risLagrangian d G u σSq rMin p lmbd x.1 (beamCols x.2) := by rw [risLagrangianProd]

@[simp] theorem risLagrangianProd_apply {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ) : risLagrangianProd d G u σSq rMin p lmbd
      (θ, W) = risLagrangian d G u σSq rMin p lmbd θ (beamCols W) := by rw [risLagrangianProd]

/-- Exact real Euclidean gradient of `channelGain d G u · w` with respect to `θ` (pairing via
`phaseInner`): `2 • (Hᴴ *ᵥ (Gᴴ *ᵥ ((wᴴ *ᵥ effectiveChannel d G u θ) • w)))`. -/
def channelGainGradTheta {M N : ℕ} (d : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u θ : Fin N → ℂ) (w : Fin M → ℂ) : Fin N → ℂ :=
  (2 : ℝ) • ((Matrix.diagonal u)ᴴ *ᵥ
    (Gᴴ *ᵥ ((∑ m : Fin M, starRingEnd ℂ (w m) * effectiveChannel d G u θ m) • w)))

/-- Definition of `channelGainGradTheta`. -/
theorem channelGainGradTheta_def {M N : ℕ} (d : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u θ : Fin N → ℂ) (w : Fin M → ℂ) :
    channelGainGradTheta d G u θ w = (2 : ℝ) • ((Matrix.diagonal u)ᴴ *ᵥ
      (Gᴴ *ᵥ ((∑ m : Fin M, starRingEnd ℂ (w m) * effectiveChannel d G u θ m) • w))) := by
  rw [channelGainGradTheta]

@[simp] theorem channelGainGradTheta_apply {M N : ℕ} (d : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u θ : Fin N → ℂ) (w : Fin M → ℂ) (n : Fin N) :
    channelGainGradTheta d G u θ w n =
      (2 : ℂ) * (starRingEnd ℂ (u n) *
        ∑ m : Fin M, starRingEnd ℂ (G m n) *
          ((star w ⬝ᵥ effectiveChannel d G u θ) * w m)) := by
  rw [channelGainGradTheta_def, Pi.smul_apply, Complex.real_smul,
    Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal]
  simp only [Pi.star_apply, Complex.star_def, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, Pi.smul_apply, smul_eq_mul]; rfl

/-- Exact real Euclidean gradient of `channelGain d G u θ ·` with respect to `w` (pairing via
`phaseInner`): `2 • ((effectiveChannel d G u θ)ᴴ *ᵥ w) • effectiveChannel d G u θ`. -/
def channelGainGradW {M N : ℕ} (d : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u θ : Fin N → ℂ) (w : Fin M → ℂ) : Fin M → ℂ :=
  (2 : ℝ) • ((∑ m : Fin M, starRingEnd ℂ (effectiveChannel d G u θ m) * w m) •
    effectiveChannel d G u θ)

/-- Definition of `channelGainGradW`. -/
theorem channelGainGradW_def {M N : ℕ} (d : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u θ : Fin N → ℂ) (w : Fin M → ℂ) : channelGainGradW d G u θ w = (2 : ℝ) •
      ((∑ m : Fin M, starRingEnd ℂ (effectiveChannel d G u θ m) * w m) •
        effectiveChannel d G u θ) := by rw [channelGainGradW]

@[simp] theorem channelGainGradW_apply {M N : ℕ} (d : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u θ : Fin N → ℂ) (w : Fin M → ℂ) (m : Fin M) :
    channelGainGradW d G u θ w m =
      (2 : ℂ) * ((star (effectiveChannel d G u θ) ⬝ᵥ w) *
        (d m + ∑ n : Fin N, G m n * (u n * θ n))) := by
  rw [channelGainGradW_def, Pi.smul_apply, Complex.real_smul, Pi.smul_apply, smul_eq_mul,
    ← effectiveChannel_apply d G u θ m]; rfl

/-- Source-literal Wirtinger expression for `∇_θ L` from Lemma 5 Eqs. (32)–(33) (omits the
factor of `2` relative to the real inner product `phaseInner`). -/
def paperWirtingerGradTheta {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ) (θ : Fin N → ℂ)
    (W : Matrix (Fin M) (Fin K) ℂ) : Fin N → ℂ :=
  ∑ k : Fin K, (lmbd k : ℝ) • (-(p k / ((2 : ℝ) ^ rMin k - 1)) • ((Matrix.diagonal (u k))ᴴ *ᵥ
    (Gᴴ *ᵥ ((∑ m : Fin M, starRingEnd ℂ (beamCols W k m) *
      effectiveChannel (d k) G (u k) θ m) • beamCols W k))) +
    ∑ j ∈ Finset.univ.erase k, (p j : ℝ) • ((Matrix.diagonal (u j))ᴴ *ᵥ (Gᴴ *ᵥ
      ((∑ m : Fin M, starRingEnd ℂ (beamCols W k m) *
        effectiveChannel (d j) G (u j) θ m) • beamCols W k))))

/-- Definition of `paperWirtingerGradTheta`. -/
theorem paperWirtingerGradTheta_def {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ) :
    paperWirtingerGradTheta d G u rMin p lmbd θ W = ∑ k : Fin K, (lmbd k : ℝ) •
      (-(p k / ((2 : ℝ) ^ rMin k - 1)) • ((Matrix.diagonal (u k))ᴴ *ᵥ (Gᴴ *ᵥ
        ((∑ m : Fin M, starRingEnd ℂ (beamCols W k m) *
          effectiveChannel (d k) G (u k) θ m) • beamCols W k))) +
        ∑ j ∈ Finset.univ.erase k, (p j : ℝ) • ((Matrix.diagonal (u j))ᴴ *ᵥ (Gᴴ *ᵥ
          ((∑ m : Fin M, starRingEnd ℂ (beamCols W k m) *
            effectiveChannel (d j) G (u j) θ m) • beamCols W k)))) := by
  rw [paperWirtingerGradTheta]

/-- Source-literal Wirtinger expression for `∇_W L` from Lemma 5 Eqs. (35), (41) (omits the
factor of `2` relative to the real Frobenius inner product `beamInner`). -/
def paperWirtingerGradW {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ) (θ : Fin N → ℂ)
    (W : Matrix (Fin M) (Fin K) ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  beamMatrix fun k : Fin K ↦ (lmbd k : ℝ) • (-(p k / ((2 : ℝ) ^ rMin k - 1)) • ((∑ m : Fin M,
    starRingEnd ℂ (effectiveChannel (d k) G (u k) θ m) * beamCols W k m) •
      effectiveChannel (d k) G (u k) θ) +
    ∑ j ∈ Finset.univ.erase k, (p j : ℝ) • ((∑ m : Fin M, starRingEnd ℂ
      (effectiveChannel (d j) G (u j) θ m) * beamCols W k m) •
      effectiveChannel (d j) G (u j) θ))

/-- Definition of `paperWirtingerGradW`. -/
theorem paperWirtingerGradW_def {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ) :
    paperWirtingerGradW d G u rMin p lmbd θ W = beamMatrix fun k : Fin K ↦ (lmbd k : ℝ) •
      (-(p k / ((2 : ℝ) ^ rMin k - 1)) • ((∑ m : Fin M, starRingEnd ℂ
        (effectiveChannel (d k) G (u k) θ m) * beamCols W k m) •
        effectiveChannel (d k) G (u k) θ) +
        ∑ j ∈ Finset.univ.erase k, (p j : ℝ) • ((∑ m : Fin M, starRingEnd ℂ
          (effectiveChannel (d j) G (u j) θ m) * beamCols W k m) •
          effectiveChannel (d j) G (u j) θ)) := by rw [paperWirtingerGradW]

/-- Exact real Euclidean `θ`-gradient of `risLagrangianProd` (Eqs. (32)–(33) with exact factor
of `2` wrt `phaseInner`). -/
def lagrangianGradTheta {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ) (θ : Fin N → ℂ)
    (W : Matrix (Fin M) (Fin K) ℂ) : Fin N → ℂ :=
  ∑ k : Fin K, (lmbd k : ℝ) • (-(p k / ((2 : ℝ) ^ rMin k - 1)) •
    channelGainGradTheta (d k) G (u k) θ (beamCols W k) +
    ∑ j ∈ Finset.univ.erase k, (p j : ℝ) • channelGainGradTheta (d j) G (u j) θ (beamCols W k))

/-- Definition of `lagrangianGradTheta`. -/
theorem lagrangianGradTheta_def {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ) :
    lagrangianGradTheta d G u rMin p lmbd θ W = ∑ k : Fin K, (lmbd k : ℝ) •
      (-(p k / ((2 : ℝ) ^ rMin k - 1)) • channelGainGradTheta (d k) G (u k) θ (beamCols W k) +
        ∑ j ∈ Finset.univ.erase k, (p j : ℝ) •
          channelGainGradTheta (d j) G (u j) θ (beamCols W k)) := by rw [lagrangianGradTheta]

/-- Exact real Euclidean `W`-gradient of `risLagrangianProd` (Eqs. (35), (41) with exact factor
of `2` wrt `beamInner`). -/
def lagrangianGradW {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ) (θ : Fin N → ℂ)
    (W : Matrix (Fin M) (Fin K) ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  beamMatrix fun k : Fin K ↦ (lmbd k : ℝ) • (-(p k / ((2 : ℝ) ^ rMin k - 1)) •
    channelGainGradW (d k) G (u k) θ (beamCols W k) +
    ∑ j ∈ Finset.univ.erase k, (p j : ℝ) • channelGainGradW (d j) G (u j) θ (beamCols W k))

/-- Definition of `lagrangianGradW`. -/
theorem lagrangianGradW_def {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ) (θ : Fin N → ℂ)
    (W : Matrix (Fin M) (Fin K) ℂ) :
    lagrangianGradW d G u rMin p lmbd θ W = beamMatrix fun k : Fin K ↦ (lmbd k : ℝ) •
      (-(p k / ((2 : ℝ) ^ rMin k - 1)) • channelGainGradW (d k) G (u k) θ (beamCols W k) +
        ∑ j ∈ Finset.univ.erase k, (p j : ℝ) •
          channelGainGradW (d j) G (u j) θ (beamCols W k)) := by rw [lagrangianGradW]

/-- Exact Euclidean gradient `(∇_θ L, ∇_W L)` of `risLagrangianProd` wrt `prodInner`. -/
def lagrangianGrad {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    (x : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ :=
  (lagrangianGradTheta d G u rMin p lmbd x.1 x.2, lagrangianGradW d G u rMin p lmbd x.1 x.2)

/-- Definition of `lagrangianGrad`. -/
theorem lagrangianGrad_def {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    (x : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    lagrangianGrad d G u rMin p lmbd x = (lagrangianGradTheta d G u rMin p lmbd x.1 x.2,
      lagrangianGradW d G u rMin p lmbd x.1 x.2) := by rw [lagrangianGrad]

@[simp] theorem lagrangianGrad_fst {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    (x : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : (lagrangianGrad d G u rMin p lmbd x).1 =
      lagrangianGradTheta d G u rMin p lmbd x.1 x.2 := by rw [lagrangianGrad]

@[simp] theorem lagrangianGrad_snd {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    (x : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : (lagrangianGrad d G u rMin p lmbd x).2 =
      lagrangianGradW d G u rMin p lmbd x.1 x.2 := by rw [lagrangianGrad]

/-- Exact factor-of-2 relation between the true real Euclidean `θ`-gradient and Lemma 5
Eqs. (32)–(33)'s Wirtinger formula. -/
theorem lagrangianGradTheta_eq_two_smul_paper {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ) :
    lagrangianGradTheta d G u rMin p lmbd θ W =
      (2 : ℝ) • paperWirtingerGradTheta d G u rMin p lmbd θ W := by
  rw [lagrangianGradTheta_def, paperWirtingerGradTheta_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [channelGainGradTheta_def, smul_comm _ (2 : ℝ),
    ← Finset.smul_sum, ← smul_add, smul_comm (lmbd k) (2 : ℝ)]

/-- Exact factor-of-2 relation between the true real Euclidean `W`-gradient and Lemma 5
Eqs. (35), (41)'s Wirtinger formula. -/
theorem lagrangianGradW_eq_two_smul_paper {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ) :
    lagrangianGradW d G u rMin p lmbd θ W =
      (2 : ℝ) • paperWirtingerGradW d G u rMin p lmbd θ W := by
  ext m k
  rw [lagrangianGradW_def, Matrix.smul_apply, paperWirtingerGradW_def, beamMatrix_apply,
    beamMatrix_apply, ← Pi.smul_apply (a := (2 : ℝ))]
  exact congrFun (by simp_rw [channelGainGradW_def, smul_comm _ (2 : ℝ),
    ← Finset.smul_sum, ← smul_add, smul_comm (lmbd k) (2 : ℝ)]) m

private lemma phaseInner_add_right {N : ℕ} (z w₁ w₂ : Fin N → ℂ) :
    phaseInner z (w₁ + w₂) = phaseInner z w₁ + phaseInner z w₂ := by
  simp only [phaseInner_def, Pi.add_apply, mul_add, Complex.add_re, Finset.sum_add_distrib]

private lemma phaseInner_smul_right {N : ℕ} (c : ℝ) (z w : Fin N → ℂ) :
    phaseInner z (c • w) = c * phaseInner z w := by
  simp only [phaseInner_def, Pi.smul_apply, Complex.real_smul, mul_left_comm,
    Complex.re_ofReal_mul, ← Finset.mul_sum]

private lemma phaseInner_add_left {N : ℕ} (z₁ z₂ w : Fin N → ℂ) :
    phaseInner (z₁ + z₂) w = phaseInner z₁ w + phaseInner z₂ w := by
  simp only [phaseInner_def, Pi.add_apply, map_add, add_mul, Complex.add_re,
    Finset.sum_add_distrib]

private lemma phaseInner_smul_left {N : ℕ} (c : ℝ) (z w : Fin N → ℂ) :
    phaseInner (c • z) w = c * phaseInner z w := by
  simp only [phaseInner_def, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
    mul_assoc, Complex.re_ofReal_mul, ← Finset.mul_sum]

private lemma phaseInner_sum_left {ι : Type*} {N : ℕ} (s : Finset ι) (f : ι → Fin N → ℂ)
    (w : Fin N → ℂ) : phaseInner (∑ i ∈ s, f i) w = ∑ i ∈ s, phaseInner (f i) w := by
  simp only [phaseInner_def, Finset.sum_apply, map_sum, Finset.sum_mul, Complex.re_sum]
  exact Finset.sum_comm

private def phaseInnerPairCLM {M N : ℕ} (g₁ : Fin N → ℂ) (g₂ : Fin M → ℂ) :
    (Fin N → ℂ) × (Fin M → ℂ) →L[ℝ] ℝ :=
  ({ toFun := fun v ↦ phaseInner g₁ v.1 + phaseInner g₂ v.2,
     map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, phaseInner_add_right]; ring,
     map_smul' := fun _ _ ↦ by
       simp only [Prod.smul_fst, Prod.smul_snd, phaseInner_smul_right, RingHom.id_apply]; ring } :
    (Fin N → ℂ) × (Fin M → ℂ) →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma phaseInnerPairCLM_apply {M N : ℕ} (g₁ : Fin N → ℂ) (g₂ : Fin M → ℂ)
    (v : (Fin N → ℂ) × (Fin M → ℂ)) :
    phaseInnerPairCLM g₁ g₂ v = phaseInner g₁ v.1 + phaseInner g₂ v.2 := rfl

private def prodInnerCLM {N M K : ℕ} (g : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    ((Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) →L[ℝ] ℝ :=
  ({ toFun := fun v ↦ prodInner g v
     map_add' := fun v₁ v₂ ↦ prodInner_add_right g v₁ v₂
     map_smul' := fun c v ↦ by rw [prodInner_smul_right, smul_eq_mul, RingHom.id_apply] } :
    ((Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma prodInnerCLM_apply {N M K : ℕ}
    (g v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : prodInnerCLM g v = prodInner g v := rfl

private lemma two_mul_re_conj_s_mul_theta {M N : ℕ} (d : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u θ v : Fin N → ℂ) (w : Fin M → ℂ) :
    let s : ℂ := ∑ m : Fin M, starRingEnd ℂ (w m) * effectiveChannel d G u θ m
    let ds : ℂ := ∑ m : Fin M, starRingEnd ℂ (w m) * ∑ n : Fin N, G m n * (u n * v n)
    2 * (starRingEnd ℂ s * ds).re = phaseInner (channelGainGradTheta d G u θ w) v := by
  intro s ds; rw [phaseInner_def]
  have hterm (n : Fin N) : (starRingEnd ℂ (channelGainGradTheta d G u θ w n) * v n).re =
      2 * (starRingEnd ℂ s *
        (∑ m : Fin M, starRingEnd ℂ (w m) * (G m n * (u n * v n)))).re := by
    rw [channelGainGradTheta_apply]
    simp only [map_mul, map_sum, Complex.conj_ofNat, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    have hdot : star w ⬝ᵥ effectiveChannel d G u θ = s := by simp [dotProduct, s]
    rw [hdot, show (2 : ℂ) = ((2 : ℝ) : ℂ) from by norm_num]
    have hmul : ((2 : ℝ) : ℂ) * (u n * ∑ m : Fin M,
        G m n * (starRingEnd ℂ s * starRingEnd ℂ (w m))) * v n = ((2 : ℝ) : ℂ) *
        (starRingEnd ℂ s * ∑ m : Fin M, starRingEnd ℂ (w m) * (G m n * (u n * v n))) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hmul, Complex.re_ofReal_mul]
  simp_rw [hterm, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]
  congr 2; congr 1; dsimp only [ds]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Finset.mul_sum]

private lemma two_mul_re_conj_s_mul_w {M N : ℕ} (d : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u θ : Fin N → ℂ) (w dw : Fin M → ℂ) :
    let s : ℂ := ∑ m : Fin M, starRingEnd ℂ (w m) * effectiveChannel d G u θ m
    let ds : ℂ := ∑ m : Fin M, starRingEnd ℂ (dw m) * effectiveChannel d G u θ m
    2 * (starRingEnd ℂ s * ds).re = phaseInner (channelGainGradW d G u θ w) dw := by
  intro s ds; rw [phaseInner_def]
  have hterm (m : Fin M) : (starRingEnd ℂ (channelGainGradW d G u θ w m) * dw m).re =
      2 * (starRingEnd ℂ s * (starRingEnd ℂ (dw m) * effectiveChannel d G u θ m)).re := by
    rw [channelGainGradW_apply, ← effectiveChannel_apply d G u θ m]
    have hdot : starRingEnd ℂ (star (effectiveChannel d G u θ) ⬝ᵥ w) = s := by
      simp [dotProduct, map_sum, map_mul, mul_comm, s]
    simp only [map_mul, Complex.conj_ofNat]
    rw [hdot, show (2 : ℂ) = ((2 : ℝ) : ℂ) from by norm_num]
    have hconj : (starRingEnd ℂ s * (starRingEnd ℂ (dw m) * effectiveChannel d G u θ m)).re =
        (s * (starRingEnd ℂ (effectiveChannel d G u θ m) * dw m)).re := by
      rw [← Complex.conj_re]; simp only [map_mul, Complex.conj_conj]; ring_nf
    rw [hconj, show ((2 : ℝ) : ℂ) * (s * starRingEnd ℂ (effectiveChannel d G u θ m)) * dw m =
        ((2 : ℝ) : ℂ) * (s * (starRingEnd ℂ (effectiveChannel d G u θ m) * dw m)) by ring,
      Complex.re_ofReal_mul]
  simp_rw [hterm, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]; rfl

private lemma hasFDerivAt_channelGain {M N : ℕ} (d : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u θ : Fin N → ℂ) (w : Fin M → ℂ) :
    HasFDerivAt (fun x : (Fin N → ℂ) × (Fin M → ℂ) ↦ channelGain d G u x.1 x.2)
      (phaseInnerPairCLM (channelGainGradTheta d G u θ w) (channelGainGradW d G u θ w))
      (θ, w) := by
  let pθ (n : Fin N) := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ)
    n).comp (ContinuousLinearMap.fst ℝ (Fin N → ℂ) (Fin M → ℂ))
  let pw (m : Fin M) := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin M) (φ := fun _ ↦ ℂ)
    m).comp (ContinuousLinearMap.snd ℝ (Fin N → ℂ) (Fin M → ℂ))
  let effM (m : Fin M) (x : (Fin N → ℂ) × (Fin M → ℂ)) : ℂ :=
    d m + ∑ n : Fin N, G m n * (u n * x.1 n)
  let effML (m : Fin M) := ∑ n : Fin N, (G m n * u n) • pθ n
  have heff (m : Fin M) : HasFDerivAt (effM m) (effML m) (θ, w) :=
    (show (fun x ↦ d m + effML m x) = effM m by ext x; simp [effM, effML, pθ, mul_assoc]) ▸
      (effML m).hasFDerivAt.const_add (d m)
  let s (x : (Fin N → ℂ) × (Fin M → ℂ)) : ℂ :=
    ∑ m : Fin M, starRingEnd ℂ (x.2 m) * effectiveChannel d G u x.1 m
  let sL : (Fin N → ℂ) × (Fin M → ℂ) →L[ℝ] ℂ := ∑ m : Fin M, (starRingEnd ℂ (w m) • effML m +
    effectiveChannel d G u θ m • ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (pw m)))
  have hs_fderiv : HasFDerivAt s sL (θ, w) := by
    rw [show s = fun x ↦ ∑ m : Fin M, ((Complex.conjCLE : ℂ →L[ℝ] ℂ) (pw m x)) * effM m x from
      funext fun x ↦ Finset.sum_congr rfl fun m _ ↦ by simp [pw, effM, effectiveChannel_apply]]
    refine HasFDerivAt.fun_sum fun m _ ↦ ?_
    have hw_m : HasFDerivAt (fun x ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ) (pw m x))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (pw m)) (θ, w) :=
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (pw m)).hasFDerivAt
    have hmul := hw_m.mul (heff m)
    have h2 : effM m (θ, w) = effectiveChannel d G u θ m := by simp [effM, effectiveChannel_apply]
    change HasFDerivAt _ _ (θ, w) at hmul
    rw [show (Complex.conjCLE : ℂ →L[ℝ] ℂ) (pw m (θ, w)) = starRingEnd ℂ (w m) from rfl, h2]
      at hmul
    convert hmul using 1
  have hnorm : HasFDerivAt (fun x ↦ ‖s x‖ ^ 2) ((2 • innerSL ℝ (s (θ, w))).comp sL) (θ, w) :=
    ((hasStrictFDerivAt_norm_sq (s (θ, w))).hasFDerivAt).comp (θ, w) hs_fderiv
  rw [show (fun x : (Fin N → ℂ) × (Fin M → ℂ) ↦ ‖s x‖ ^ 2) = fun x ↦ channelGain d G u x.1 x.2
    by ext x; rw [channelGain_def, Complex.normSq_eq_norm_sq]] at hnorm
  convert hnorm using 1; refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [phaseInnerPairCLM_apply, ContinuousLinearMap.comp_apply, smul_apply,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  have hsL_v : sL v = (∑ m : Fin M, starRingEnd ℂ (w m) * ∑ n : Fin N, G m n * (u n * v.1 n)) +
      (∑ m : Fin M, starRingEnd ℂ (v.2 m) * effectiveChannel d G u θ m) := by
    simp only [sL, sum_apply, add_apply, smul_apply, smul_eq_mul, effML, pθ, pw,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply, Finset.sum_add_distrib]
    refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
      (Finset.sum_congr rfl fun m _ ↦ by ring)
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hsL_v, inner_add_right, Complex.inner, Complex.inner]; simp only [mul_add]
  have ht1 := two_mul_re_conj_s_mul_theta d G u θ v.1 w
  have ht2 := two_mul_re_conj_s_mul_w d G u θ w v.2
  dsimp only at ht1 ht2
  have hs_eq : ∑ m : Fin M, starRingEnd ℂ (w m) * effectiveChannel d G u θ m = s (θ, w) := rfl
  rw [hs_eq] at ht1 ht2; rw [mul_comm (starRingEnd ℂ (s (θ, w)))] at ht1 ht2; linarith

/-- Directional derivative of `channelGain` with respect to `θ` at `t = 0`. -/
theorem hasDerivAt_channelGain_theta {M N : ℕ} (d : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u θ v : Fin N → ℂ) (w : Fin M → ℂ) :
    HasDerivAt (fun t : ℝ ↦ channelGain d G u (θ + t • v) w)
      (phaseInner (channelGainGradTheta d G u θ w) v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ θ + t • v) ((1 : ℝ) • v) 0 :=
    HasDerivAt.const_add θ ((hasDerivAt_id' (0 : ℝ)).smul_const v)
  rw [one_smul] at h1
  have hline : HasDerivAt (fun t : ℝ ↦ (θ + t • v, w)) (v, (0 : Fin M → ℂ)) 0 :=
    h1.prodMk (hasDerivAt_const (0 : ℝ) w)
  have hf : HasFDerivAt (fun x : (Fin N → ℂ) × (Fin M → ℂ) ↦ channelGain d G u x.1 x.2)
      (phaseInnerPairCLM (channelGainGradTheta d G u θ w) (channelGainGradW d G u θ w))
      (θ + (0 : ℝ) • v, w) := by rw [zero_smul, add_zero]; exact hasFDerivAt_channelGain d G u θ w
  simpa [Function.comp_def, phaseInnerPairCLM_apply, phaseInner_def] using
    hf.comp_hasDerivAt 0 hline

/-- Directional derivative of `channelGain` with respect to `w` at `t = 0`. -/
theorem hasDerivAt_channelGain_w {M N : ℕ} (d : Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u θ : Fin N → ℂ) (w v : Fin M → ℂ) :
    HasDerivAt (fun t : ℝ ↦ channelGain d G u θ (w + t • v))
      (phaseInner (channelGainGradW d G u θ w) v) 0 := by
  have h2 : HasDerivAt (fun t : ℝ ↦ w + t • v) ((1 : ℝ) • v) 0 :=
    HasDerivAt.const_add w ((hasDerivAt_id' (0 : ℝ)).smul_const v)
  rw [one_smul] at h2
  have hline : HasDerivAt (fun t : ℝ ↦ (θ, w + t • v)) ((0 : Fin N → ℂ), v) 0 :=
    (hasDerivAt_const (0 : ℝ) θ).prodMk h2
  have hf : HasFDerivAt (fun x : (Fin N → ℂ) × (Fin M → ℂ) ↦ channelGain d G u x.1 x.2)
      (phaseInnerPairCLM (channelGainGradTheta d G u θ w) (channelGainGradW d G u θ w))
      (θ, w + (0 : ℝ) • v) := by rw [zero_smul, add_zero]; exact hasFDerivAt_channelGain d G u θ w
  simpa [Function.comp_def, phaseInnerPairCLM_apply, phaseInner_def] using
    hf.comp_hasDerivAt 0 hline

private lemma hasFDerivAt_risLagrangianProd {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ)
    (x : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    HasFDerivAt (risLagrangianProd d G u σSq rMin p lmbd)
      (prodInnerCLM (lagrangianGrad d G u rMin p lmbd x)) x := by
  let colMap (k : Fin K) :
      ((Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) →L[ℝ] (Fin N → ℂ) × (Fin M → ℂ) :=
    ({ toFun := fun y ↦ (y.1, beamCols y.2 k)
       map_add' := fun _ _ ↦ by ext <;> simp [beamCols_apply]
       map_smul' := fun _ _ ↦ by ext <;> simp [beamCols_apply] } :
      ((Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) →ₗ[ℝ]
        (Fin N → ℂ) × (Fin M → ℂ)).toContinuousLinearMap
  have hgain (j k : Fin K) : HasFDerivAt (fun y : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ ↦
      channelGain (d j) G (u j) y.1 (beamCols y.2 k))
      ((phaseInnerPairCLM (channelGainGradTheta (d j) G (u j) x.1 (beamCols x.2 k))
        (channelGainGradW (d j) G (u j) x.1 (beamCols x.2 k))).comp (colMap k)) x := by
    change HasFDerivAt
      ((fun z : (Fin N → ℂ) × (Fin M → ℂ) ↦ channelGain (d j) G (u j) z.1 z.2) ∘ colMap k) _ x
    exact (hasFDerivAt_channelGain (d j) G (u j) x.1 (beamCols x.2 k)).comp x
      (colMap k).hasFDerivAt
  let gradL : ((Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) →L[ℝ] ℝ :=
    ∑ k : Fin K, lmbd k • ((-(p k / ((2 : ℝ) ^ rMin k - 1))) •
        ((phaseInnerPairCLM (channelGainGradTheta (d k) G (u k) x.1 (beamCols x.2 k))
          (channelGainGradW (d k) G (u k) x.1 (beamCols x.2 k))).comp (colMap k)) +
      ∑ j ∈ Finset.univ.erase k, p j •
        ((phaseInnerPairCLM (channelGainGradTheta (d j) G (u j) x.1 (beamCols x.2 k))
          (channelGainGradW (d j) G (u j) x.1 (beamCols x.2 k))).comp (colMap k)))
  have hsum : HasFDerivAt (risLagrangianProd d G u σSq rMin p lmbd) gradL x := by
    rw [show risLagrangianProd d G u σSq rMin p lmbd =
        fun y : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ ↦
          ∑ k : Fin K, lmbd k * (-(p k / ((2 : ℝ) ^ rMin k - 1)) *
              channelGain (d k) G (u k) y.1 (beamCols y.2 k) +
            (∑ j ∈ Finset.univ.erase k, p j *
              channelGain (d j) G (u j) y.1 (beamCols y.2 k)) + σSq k) from
      funext fun y ↦ by rw [risLagrangianProd_def, risLagrangian_apply]]
    exact HasFDerivAt.fun_sum fun k _ ↦ (((hgain k k).const_mul
      (-(p k / ((2 : ℝ) ^ rMin k - 1)))).add (HasFDerivAt.fun_sum fun j _ ↦
        (hgain j k).const_mul (p j)) |>.add_const (σSq k)).const_mul (lmbd k)
  convert hsum using 1; refine ContinuousLinearMap.ext fun D ↦ ?_
  simp only [prodInnerCLM_apply, phaseInnerPairCLM_apply, gradL, sum_apply, smul_apply,
    add_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  rw [prodInner_def, lagrangianGrad_fst, lagrangianGrad_snd, lagrangianGradTheta_def,
    lagrangianGradW_def, beamInner_eq_sum_phaseInner, beamCols_beamMatrix, phaseInner_sum_left]
  simp_rw [phaseInner_smul_left, phaseInner_add_left, phaseInner_sum_left, phaseInner_smul_left]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcol1 : (colMap k D).1 = D.1 := rfl
  have hcol2 : (colMap k D).2 = beamCols D.2 k := rfl
  rw [hcol1, hcol2]; simp only [mul_add, neg_mul, Finset.mul_sum]; ring_nf
  rw [add_assoc, ← Finset.sum_add_distrib]

/-- Directional derivative of `risLagrangianProd` along `x + t • D` at `t = 0` equals
`prodInner (lagrangianGrad ... x) D`. -/
theorem hasDerivAt_risLagrangianProd_add {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ)
    (x D : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    HasDerivAt (fun t : ℝ ↦ risLagrangianProd d G u σSq rMin p lmbd (x + t • D))
      (prodInner (lagrangianGrad d G u rMin p lmbd x) D) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • D) ((1 : ℝ) • D) 0 :=
    HasDerivAt.const_add x ((hasDerivAt_id' (0 : ℝ)).smul_const D)
  rw [one_smul] at hline
  have hf : HasFDerivAt (risLagrangianProd d G u σSq rMin p lmbd)
      (prodInnerCLM (lagrangianGrad d G u rMin p lmbd x)) (x + (0 : ℝ) • D) := by
    rw [zero_smul, add_zero]; exact hasFDerivAt_risLagrangianProd d G u σSq rMin p lmbd x
  convert hf.comp_hasDerivAt 0 hline using 1 <;> rfl

/-- Riemannian `θ`-gradient of `L` on `ComplexCircleManifold N` (Eq. (31)). -/
def riemannianGradTheta {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ) (θ : Fin N → ℂ)
    (W : Matrix (Fin M) (Fin K) ℂ) : Fin N → ℂ :=
  circleProj θ (lagrangianGradTheta d G u rMin p lmbd θ W)

/-- Definition of `riemannianGradTheta`. -/
theorem riemannianGradTheta_def {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ) :
    riemannianGradTheta d G u rMin p lmbd θ W =
      circleProj θ (lagrangianGradTheta d G u rMin p lmbd θ W) := by rw [riemannianGradTheta]

@[simp] theorem riemannianGradTheta_apply {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ) (n : Fin N) :
    riemannianGradTheta d G u rMin p lmbd θ W n =
      lagrangianGradTheta d G u rMin p lmbd θ W n -
        (((starRingEnd ℂ (θ n) * lagrangianGradTheta d G u rMin p lmbd θ W n).re : ℝ) : ℂ) *
          θ n := by rw [riemannianGradTheta_def, circleProj_apply]

/-- Riemannian `W`-gradient of `L` on `ComplexObliqueManifold M K` (Eq. (34)). -/
def riemannianGradW {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ) (θ : Fin N → ℂ)
    (W : Matrix (Fin M) (Fin K) ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  obliqueProj W (lagrangianGradW d G u rMin p lmbd θ W)

/-- Definition of `riemannianGradW`. -/
theorem riemannianGradW_def {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ) : riemannianGradW d G u rMin p lmbd θ W =
      obliqueProj W (lagrangianGradW d G u rMin p lmbd θ W) := by rw [riemannianGradW]

@[simp] theorem riemannianGradW_apply {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ) (m : Fin M) (k : Fin K) :
    riemannianGradW d G u rMin p lmbd θ W m k =
      lagrangianGradW d G u rMin p lmbd θ W m k -
        W m k * ((∑ m' : Fin M,
          (starRingEnd ℂ (W m' k) * lagrangianGradW d G u rMin p lmbd θ W m' k).re : ℝ) : ℂ) := by
  rw [riemannianGradW_def, obliqueProj_apply]

/-- Product Riemannian gradient `grad_M L(Σ) = P_{T_Σ M}(∇_Σ L(Σ))` (Lemma 5 Eq. (30)). -/
def riemannianGradL {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    (x : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ :=
  prodProj x.1 x.2 (lagrangianGrad d G u rMin p lmbd x)

/-- Definition of `riemannianGradL`. -/
theorem riemannianGradL_def {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    (x : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : riemannianGradL d G u rMin p lmbd x =
      prodProj x.1 x.2 (lagrangianGrad d G u rMin p lmbd x) := by rw [riemannianGradL]

@[simp] theorem riemannianGradL_fst {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    (x : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : (riemannianGradL d G u rMin p lmbd x).1 =
      riemannianGradTheta d G u rMin p lmbd x.1 x.2 := by
  rw [riemannianGradL_def, prodProj_fst, lagrangianGrad_fst, riemannianGradTheta_def]

@[simp] theorem riemannianGradL_snd {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    (x : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : (riemannianGradL d G u rMin p lmbd x).2 =
      riemannianGradW d G u rMin p lmbd x.1 x.2 := by
  rw [riemannianGradL_def, prodProj_snd, lagrangianGrad_snd, riemannianGradW_def]

/-- `riemannianGradL` lies in the tangent space `prodTangentSet x.1 x.2` whenever `x ∈ M`. -/
theorem riemannianGradL_mem {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    {x : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ}
    (hx : x ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K) :
    riemannianGradL d G u rMin p lmbd x ∈ prodTangentSet x.1 x.2 :=
  (prodProj_mem_and_orthogonal hx.1 hx.2 (lagrangianGrad d G u rMin p lmbd x)).1

/-- Pairing `riemannianGradL` with any tangent vector `D ∈ T_x M` agrees with the Euclidean
gradient pairing. -/
theorem prodInner_riemannianGradL_eq {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    {x D : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ}
    (hx : x ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K)
    (hD : D ∈ prodTangentSet x.1 x.2) :
    prodInner (riemannianGradL d G u rMin p lmbd x) D =
      prodInner (lagrangianGrad d G u rMin p lmbd x) D := by
  have horth := (prodProj_mem_and_orthogonal hx.1 hx.2
    (lagrangianGrad d G u rMin p lmbd x)).2 D hD
  rw [prodInner_sub_left, ← riemannianGradL_def] at horth; linarith

/-- Directional derivative of `risLagrangianProd` along the retraction curve
`t ↦ prodRetract x.1 x.2 (t • D)` at `t = 0` equals `prodInner (riemannianGradL ... x) D`. -/
theorem hasDerivAt_risLagrangianProd_prodRetract_zero {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ)
    {x D : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ}
    (hx : x ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K)
    (hD : D ∈ prodTangentSet x.1 x.2) :
    HasDerivAt (fun t : ℝ ↦ risLagrangianProd d G u σSq rMin p lmbd (prodRetract x.1 x.2 (t • D)))
      (prodInner (riemannianGradL d G u rMin p lmbd x) D) 0 := by
  have hf : HasFDerivAt (risLagrangianProd d G u σSq rMin p lmbd)
      (prodInnerCLM (lagrangianGrad d G u rMin p lmbd x)) (prodRetract x.1 x.2 ((0 : ℝ) • D)) := by
    rw [zero_smul, prodRetract_zero hx.1 hx.2]
    exact hasFDerivAt_risLagrangianProd d G u σSq rMin p lmbd x
  rw [prodInner_riemannianGradL_eq d G u rMin p lmbd hx hD]
  convert hf.comp_hasDerivAt 0 (hasDerivAt_prodRetract_zero hx.1 hx.2 hD) using 1 <;> rfl

/-- Quadratic matrix `B` in Appendix A Eqs. (58)–(59) for `L(θ) = θᴴ B θ + bᴴ θ + θᴴ b + c₀`. -/
def appendixAQuadraticB {K M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ)
    (rMin p lmbd : Fin K → ℝ) (W : Matrix (Fin M) (Fin K) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ k : Fin K, (lmbd k : ℂ) • (((-(p k / ((2 : ℝ) ^ rMin k - 1)) : ℝ) : ℂ) •
    Matrix.vecMulVec ((Matrix.diagonal (u k))ᴴ *ᵥ (Gᴴ *ᵥ beamCols W k))
      (star ((Matrix.diagonal (u k))ᴴ *ᵥ (Gᴴ *ᵥ beamCols W k))) +
    ∑ j ∈ Finset.univ.erase k, (p j : ℂ) • Matrix.vecMulVec
      ((Matrix.diagonal (u j))ᴴ *ᵥ (Gᴴ *ᵥ beamCols W k))
      (star ((Matrix.diagonal (u j))ᴴ *ᵥ (Gᴴ *ᵥ beamCols W k))))

/-- Definition of `appendixAQuadraticB`. -/
theorem appendixAQuadraticB_def {K M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ) (W : Matrix (Fin M) (Fin K) ℂ) :
    appendixAQuadraticB G u rMin p lmbd W = ∑ k : Fin K, (lmbd k : ℂ) •
      (((-(p k / ((2 : ℝ) ^ rMin k - 1)) : ℝ) : ℂ) •
        Matrix.vecMulVec ((Matrix.diagonal (u k))ᴴ *ᵥ (Gᴴ *ᵥ beamCols W k))
          (star ((Matrix.diagonal (u k))ᴴ *ᵥ (Gᴴ *ᵥ beamCols W k))) +
      ∑ j ∈ Finset.univ.erase k, (p j : ℂ) • Matrix.vecMulVec
        ((Matrix.diagonal (u j))ᴴ *ᵥ (Gᴴ *ᵥ beamCols W k))
        (star ((Matrix.diagonal (u j))ᴴ *ᵥ (Gᴴ *ᵥ beamCols W k)))) := by
  rw [appendixAQuadraticB]

/-- Linear vector `b` in Appendix A Eqs. (58)–(59) for `L(θ) = θᴴ B θ + bᴴ θ + θᴴ b + c₀`. -/
def appendixAQuadraticb {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ) (W : Matrix (Fin M) (Fin K) ℂ) :
    Fin N → ℂ :=
  ∑ k : Fin K, (lmbd k : ℂ) • (((-(p k / ((2 : ℝ) ^ rMin k - 1)) : ℝ) : ℂ) •
    ((∑ m : Fin M, starRingEnd ℂ (beamCols W k m) * d k m) •
      ((Matrix.diagonal (u k))ᴴ *ᵥ (Gᴴ *ᵥ beamCols W k))) +
    ∑ j ∈ Finset.univ.erase k, (p j : ℂ) •
      ((∑ m : Fin M, starRingEnd ℂ (beamCols W k m) * d j m) •
        ((Matrix.diagonal (u j))ᴴ *ᵥ (Gᴴ *ᵥ beamCols W k))))

/-- Definition of `appendixAQuadraticb`. -/
theorem appendixAQuadraticb_def {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    (W : Matrix (Fin M) (Fin K) ℂ) :
    appendixAQuadraticb d G u rMin p lmbd W = ∑ k : Fin K, (lmbd k : ℂ) •
      (((-(p k / ((2 : ℝ) ^ rMin k - 1)) : ℝ) : ℂ) •
        ((∑ m : Fin M, starRingEnd ℂ (beamCols W k m) * d k m) •
          ((Matrix.diagonal (u k))ᴴ *ᵥ (Gᴴ *ᵥ beamCols W k))) +
      ∑ j ∈ Finset.univ.erase k, (p j : ℂ) •
        ((∑ m : Fin M, starRingEnd ℂ (beamCols W k m) * d j m) •
          ((Matrix.diagonal (u j))ᴴ *ᵥ (Gᴴ *ᵥ beamCols W k)))) := by rw [appendixAQuadraticb]

/-- Constant term `c₀` in Appendix A Eq. (59) for `L(θ) = θᴴ B θ + bᴴ θ + θᴴ b + c₀`. -/
def appendixAQuadraticConst {K M : ℕ} (d : Fin K → Fin M → ℂ) (σSq rMin p lmbd : Fin K → ℝ)
    (W : Matrix (Fin M) (Fin K) ℂ) : ℝ :=
  ∑ k : Fin K, lmbd k * (-(p k / ((2 : ℝ) ^ rMin k - 1)) *
    Complex.normSq (∑ m : Fin M, starRingEnd ℂ (beamCols W k m) * d k m) +
    (∑ j ∈ Finset.univ.erase k, p j *
      Complex.normSq (∑ m : Fin M, starRingEnd ℂ (beamCols W k m) * d j m)) + σSq k)

/-- Definition of `appendixAQuadraticConst`. -/
theorem appendixAQuadraticConst_def {K M : ℕ} (d : Fin K → Fin M → ℂ)
    (σSq rMin p lmbd : Fin K → ℝ) (W : Matrix (Fin M) (Fin K) ℂ) :
    appendixAQuadraticConst d σSq rMin p lmbd W =
      ∑ k : Fin K, lmbd k * (-(p k / ((2 : ℝ) ^ rMin k - 1)) *
        Complex.normSq (∑ m : Fin M, starRingEnd ℂ (beamCols W k m) * d k m) +
        (∑ j ∈ Finset.univ.erase k, p j *
          Complex.normSq (∑ m : Fin M, starRingEnd ℂ (beamCols W k m) * d j m)) + σSq k) := by
  rw [appendixAQuadraticConst]

private lemma sum_conj_w_mul_effectiveChannel {M N : ℕ} (d : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u θ : Fin N → ℂ) (w : Fin M → ℂ) :
    ∑ m : Fin M, starRingEnd ℂ (w m) * effectiveChannel d G u θ m =
      (∑ m : Fin M, starRingEnd ℂ (w m) * d m) +
        star ((Matrix.diagonal u)ᴴ *ᵥ (Gᴴ *ᵥ w)) ⬝ᵥ θ := by
  simp only [effectiveChannel_apply, mul_add, Finset.sum_add_distrib]
  congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Pi.star_apply]; rw [Matrix.diagonal_conjTranspose, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply,
    Complex.star_def, map_mul, map_sum, Complex.conj_conj, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma channelGain_eq_quadratic_term {M N : ℕ} (d : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u θ : Fin N → ℂ) (w : Fin M → ℂ) :
    let a : Fin N → ℂ := (Matrix.diagonal u)ᴴ *ᵥ (Gᴴ *ᵥ w)
    let c : ℂ := ∑ m : Fin M, starRingEnd ℂ (w m) * d m
    (channelGain d G u θ w : ℂ) = star θ ⬝ᵥ (Matrix.vecMulVec a (star a) *ᵥ θ) +
      star (c • a) ⬝ᵥ θ + star θ ⬝ᵥ (c • a) + (Complex.normSq c : ℂ) := by
  intro a c
  rw [channelGain_def, sum_conj_w_mul_effectiveChannel d G u θ w, ← Complex.mul_conj, map_add]
  have hdot1 : star θ ⬝ᵥ (Matrix.vecMulVec a (star a) *ᵥ θ) =
      star (star a ⬝ᵥ θ) * (star a ⬝ᵥ θ) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul,
      Pi.star_apply, Complex.star_def, map_sum, map_mul, Complex.conj_conj]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hdot2 : star (c • a) ⬝ᵥ θ = starRingEnd ℂ c * (star a ⬝ᵥ θ) := by
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def, map_mul,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hdot3 : star θ ⬝ᵥ (c • a) = c * starRingEnd ℂ (star a ⬝ᵥ θ) := by
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def, map_sum,
      map_mul, Complex.conj_conj, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hdot1, hdot2, hdot3, ← Complex.mul_conj]; simp only [Complex.star_def]; ring

/-- Appendix A Eq. (59) quadratic expansion of `L(θ, W)` in `θ`. -/
theorem risLagrangianProd_eq_quadratic_theta {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ) :
    (risLagrangianProd d G u σSq rMin p lmbd (θ, W) : ℂ) =
      star θ ⬝ᵥ (appendixAQuadraticB G u rMin p lmbd W *ᵥ θ) +
        star (appendixAQuadraticb d G u rMin p lmbd W) ⬝ᵥ θ +
        star θ ⬝ᵥ appendixAQuadraticb d G u rMin p lmbd W +
        (appendixAQuadraticConst d σSq rMin p lmbd W : ℂ) := by
  rw [risLagrangianProd_apply, risLagrangian_apply, appendixAQuadraticB_def,
    appendixAQuadraticb_def, appendixAQuadraticConst_def]
  simp only [Matrix.sum_mulVec, dotProduct_sum, sum_dotProduct, star_sum, Matrix.smul_mulVec,
    dotProduct_smul, smul_dotProduct, star_smul, Complex.star_def, Complex.conj_ofReal,
    smul_eq_mul, Matrix.add_mulVec, dotProduct_add, add_dotProduct, star_add]
  push_cast; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hq (j : Fin K) := channelGain_eq_quadratic_term (d j) G (u j) θ (beamCols W k)
  dsimp only at hq; simp_rw [hq]; simp only [dotProduct_smul, star_smul, smul_dotProduct,
    smul_eq_mul, Complex.star_def, map_sum, mul_add, Finset.sum_add_distrib]; ring

/-- Exact relation between `lagrangianGradTheta` and Appendix A's quadratic derivative:
`lagrangianGradTheta = 2 • (B *ᵥ θ + b)`, showing Appendix A Eq. (61) omits the factor of `2`. -/
theorem lagrangianGradTheta_eq_two_mul_quadratic {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ)
    (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ) :
    lagrangianGradTheta d G u rMin p lmbd θ W =
      (2 : ℝ) • (appendixAQuadraticB G u rMin p lmbd W *ᵥ θ +
        appendixAQuadraticb d G u rMin p lmbd W) := by
  have hterm (j k : Fin K) :
      let a : Fin N → ℂ := (Matrix.diagonal (u j))ᴴ *ᵥ (Gᴴ *ᵥ beamCols W k)
      let c : ℂ := ∑ m : Fin M, starRingEnd ℂ (beamCols W k m) * d j m
      Matrix.vecMulVec a (star a) *ᵥ θ + c • a =
        (Matrix.diagonal (u j))ᴴ *ᵥ (Gᴴ *ᵥ ((∑ m : Fin M, starRingEnd ℂ (beamCols W k m) *
          effectiveChannel (d j) G (u j) θ m) • beamCols W k)) := by
    intro a c
    have hvec : Matrix.vecMulVec a (star a) *ᵥ θ = (star a ⬝ᵥ θ) • a := by
      ext n; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hvec, sum_conj_w_mul_effectiveChannel (d j) G (u j) θ (beamCols W k),
      add_comm c (star a ⬝ᵥ θ), add_smul]
    simp only [a, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [lagrangianGradTheta_eq_two_smul_paper]; congr 1
  rw [paperWirtingerGradTheta_def, appendixAQuadraticB_def, appendixAQuadraticb_def,
    Matrix.sum_mulVec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec, ← smul_add]
  have hcast : ∀ (r : ℝ) (z : Fin N → ℂ), (r : ℂ) • z = r • z := fun _ _ ↦ rfl
  simp only [hcast]; congr 1
  rw [add_add_add_comm, ← smul_add, ← Finset.sum_add_distrib]; simp_rw [← smul_add, hterm]

end Gradients

/-! ### 3. Algorithm 2, Fletcher–Reeves RCG Updates, and Strong Wolfe Conditions -/

section Algorithm2AndWolfe

/-- Canonical isometric embedding of `(Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ` into
`EuclideanSpace ℂ (Fin N ⊕ (Fin M × Fin K))` carrying the `prodInner` / `prodNorm` geometry. -/
def prodToEuc {N M K : ℕ} (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    EuclideanSpace ℂ (Fin N ⊕ (Fin M × Fin K)) :=
  WithLp.toLp 2 (Sum.elim u.1 (fun p ↦ u.2 p.1 p.2))

/-- Definition of `prodToEuc`. -/
theorem prodToEuc_def {N M K : ℕ} (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodToEuc u = WithLp.toLp 2 (Sum.elim u.1 (fun p ↦ u.2 p.1 p.2)) := by rw [prodToEuc]

@[simp] theorem prodToEuc_inl {N M K : ℕ} (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ)
    (n : Fin N) : prodToEuc u (Sum.inl n) = u.1 n := by rw [prodToEuc_def]; rfl

@[simp] theorem prodToEuc_inr {N M K : ℕ} (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ)
    (p : Fin M × Fin K) : prodToEuc u (Sum.inr p) = u.2 p.1 p.2 := by rw [prodToEuc_def]; rfl

/-- Additivity of `prodToEuc`. -/
theorem prodToEuc_add {N M K : ℕ} (u v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodToEuc (u + v) = prodToEuc u + prodToEuc v := by ext (n | ⟨m, k⟩) <;> simp

/-- Subtraction under `prodToEuc`. -/
theorem prodToEuc_sub {N M K : ℕ} (u v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodToEuc (u - v) = prodToEuc u - prodToEuc v := by ext (n | ⟨m, k⟩) <;> simp

/-- Real scalar compatibility of `prodToEuc`. -/
theorem prodToEuc_smul {N M K : ℕ} (c : ℝ) (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodToEuc (c • u) = c • prodToEuc u := by
  ext (n | ⟨m, k⟩) <;> simp [PiLp.smul_apply, Complex.real_smul]

/-- Real inner product compatibility of `prodToEuc` with `prodInner`. -/
theorem re_inner_prodToEuc {N M K : ℕ} (u v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    (inner ℂ (prodToEuc u) (prodToEuc v)).re = prodInner u v := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Complex.add_re,
    Complex.re_sum, Complex.re_sum, prodInner_def, phaseInner_def, beamInner_eq_sum]
  simp only [RCLike.inner_apply', prodToEuc_inl, prodToEuc_inr]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [Complex.re_sum]

/-- Squared Euclidean norm of `prodToEuc u` equals `prodNormSq u`. -/
theorem norm_sq_prodToEuc {N M K : ℕ} (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    ‖prodToEuc u‖ ^ 2 = prodNormSq u := by
  have hre := congrArg Complex.re (show ((‖prodToEuc u‖ ^ 2 : ℝ) : ℂ) = inner ℂ
    (prodToEuc u) (prodToEuc u) by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl)
  simp only [Complex.ofReal_re] at hre; rw [hre, re_inner_prodToEuc, prodNormSq_def]

/-- Euclidean norm of `prodToEuc u` equals `prodNorm u`. -/
theorem norm_prodToEuc {N M K : ℕ} (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    ‖prodToEuc u‖ = prodNorm u := by
  rw [prodNorm_def, ← norm_sq_prodToEuc, Real.sqrt_sq (norm_nonneg _)]

/-- Fletcher–Reeves conjugate gradient parameter `β_i = ‖g_i‖² / ‖g_{i-1}‖²`
(Eq. (28), Algorithm 2). -/
def rcgBeta {N M K : ℕ} (gPrev gCurr : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : ℝ :=
  prodNormSq gCurr / prodNormSq gPrev

/-- Definition of `rcgBeta`. -/
theorem rcgBeta_def {N M K : ℕ} (gPrev gCurr : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    rcgBeta gPrev gCurr = prodNormSq gCurr / prodNormSq gPrev := by rw [rcgBeta]

/-- `rcgBeta` is nonnegative. -/
theorem rcgBeta_nonneg {N M K : ℕ} (gPrev gCurr : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    0 ≤ rcgBeta gPrev gCurr := by
  rw [rcgBeta_def]; exact div_nonneg (prodNormSq_nonneg _) (prodNormSq_nonneg _)

@[simp] theorem rcgBeta_zero_right {N M K : ℕ} (gPrev : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    rcgBeta gPrev 0 = 0 := by rw [rcgBeta_def, (prodNormSq_eq_zero_iff 0).mpr rfl, zero_div]

/-- Fletcher–Reeves ratio expressed in `EuclideanSpace` norm via `prodToEuc`. -/
theorem rcgBeta_eq_norm_sq_div {N M K : ℕ}
    (gPrev gCurr : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    rcgBeta gPrev gCurr = ‖prodToEuc gCurr‖ ^ 2 / ‖prodToEuc gPrev‖ ^ 2 := by
  rw [rcgBeta_def, norm_sq_prodToEuc, norm_sq_prodToEuc]

/-- RCG conjugate search direction update
`D_i = -grad_M L(Σ_i) + β_i P_{T_{Σ_i} M}(D_{i-1})` (Eq. (28), Algorithm 2). -/
def rcgNextDir {N M K : ℕ} (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (gPrev gCurr DPrev : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ :=
  -gCurr + rcgBeta gPrev gCurr • prodProj θ W DPrev

/-- Definition of `rcgNextDir`. -/
theorem rcgNextDir_def {N M K : ℕ} (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (gPrev gCurr DPrev : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    rcgNextDir θ W gPrev gCurr DPrev = -gCurr + rcgBeta gPrev gCurr • prodProj θ W DPrev := by
  rw [rcgNextDir]

@[simp] theorem rcgNextDir_fst {N M K : ℕ} (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (gPrev gCurr DPrev : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    (rcgNextDir θ W gPrev gCurr DPrev).1 = -gCurr.1 + rcgBeta gPrev gCurr • circleProj θ DPrev.1 :=
  by rw [rcgNextDir_def, Prod.fst_add, Prod.fst_neg, Prod.smul_fst, prodProj_fst]

@[simp] theorem rcgNextDir_snd {N M K : ℕ} (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (gPrev gCurr DPrev : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    (rcgNextDir θ W gPrev gCurr DPrev).2 =
      -gCurr.2 + rcgBeta gPrev gCurr • obliqueProj W DPrev.2 := by
  rw [rcgNextDir_def, Prod.snd_add, Prod.snd_neg, Prod.smul_snd, prodProj_snd]

/-- `rcgNextDir` lies in `prodTangentSet θ W` whenever `(θ, W) ∈ M` and `gCurr ∈ T_{(θ,W)} M`. -/
theorem rcgNextDir_mem {N M K : ℕ} {θ : Fin N → ℂ} {W : Matrix (Fin M) (Fin K) ℂ}
    (hθ : θ ∈ ComplexCircleManifold N) (hW : W ∈ ComplexObliqueManifold M K)
    (gPrev : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ)
    {gCurr : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ}
    (hg : gCurr ∈ prodTangentSet θ W) (DPrev : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    rcgNextDir θ W gPrev gCurr DPrev ∈ prodTangentSet θ W := by
  rw [rcgNextDir_def, ← neg_one_smul ℝ gCurr]
  exact add_mem_prodTangentSet (smul_mem_prodTangentSet (-1) hg)
    (smul_mem_prodTangentSet _ (prodProj_mem_and_orthogonal hθ hW DPrev).1)

/-- Riemannian strong Wolfe line-search conditions at `(x, D)` with step size `α` and
parameters `(c₁, c₂)` (Definition 3 Eqs. (40)–(41)). -/
def SatisfiesRiemannianStrongWolfe {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ)
    (c₁ c₂ : ℝ) (x D : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) (α : ℝ) : Prop :=
  0 < α ∧ risLagrangianProd d G u σSq rMin p lmbd (prodRetract x.1 x.2 (α • D)) ≤
    risLagrangianProd d G u σSq rMin p lmbd x +
      c₁ * α * prodInner (riemannianGradL d G u rMin p lmbd x) D ∧
    |prodInner (riemannianGradL d G u rMin p lmbd (prodRetract x.1 x.2 (α • D)))
      (prodProj (prodRetract x.1 x.2 (α • D)).1 (prodRetract x.1 x.2 (α • D)).2 D)| ≤
      -c₂ * prodInner (riemannianGradL d G u rMin p lmbd x) D

/-- Definition of `SatisfiesRiemannianStrongWolfe`. -/
theorem satisfiesRiemannianStrongWolfe_def {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ)
    (c₁ c₂ : ℝ) (x D : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) (α : ℝ) :
    SatisfiesRiemannianStrongWolfe d G u σSq rMin p lmbd c₁ c₂ x D α ↔
      0 < α ∧ risLagrangianProd d G u σSq rMin p lmbd (prodRetract x.1 x.2 (α • D)) ≤
        risLagrangianProd d G u σSq rMin p lmbd x +
          c₁ * α * prodInner (riemannianGradL d G u rMin p lmbd x) D ∧
        |prodInner (riemannianGradL d G u rMin p lmbd (prodRetract x.1 x.2 (α • D)))
          (prodProj (prodRetract x.1 x.2 (α • D)).1 (prodRetract x.1 x.2 (α • D)).2 D)| ≤
          -c₂ * prodInner (riemannianGradL d G u rMin p lmbd x) D := by
  rw [SatisfiesRiemannianStrongWolfe]

@[simp] theorem satisfiesRiemannianStrongWolfe_iff {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ)
    (c₁ c₂ : ℝ) (x D : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) (α : ℝ) :
    SatisfiesRiemannianStrongWolfe d G u σSq rMin p lmbd c₁ c₂ x D α ↔
      0 < α ∧ risLagrangianProd d G u σSq rMin p lmbd (prodRetract x.1 x.2 (α • D)) ≤
        risLagrangianProd d G u σSq rMin p lmbd x +
          c₁ * α * prodInner (riemannianGradL d G u rMin p lmbd x) D ∧
        |prodInner (riemannianGradL d G u rMin p lmbd (prodRetract x.1 x.2 (α • D)))
          (prodProj (circleRetract x.1 (α • D.1)) (obliqueRetract x.2 (α • D.2)) D)| ≤
          -c₂ * prodInner (riemannianGradL d G u rMin p lmbd x) D := by
  rw [satisfiesRiemannianStrongWolfe_def, prodRetract_fst, prodRetract_snd,
    Prod.smul_fst, Prod.smul_snd]

/-- Equivalent form of Definition 3 dropping `prodProj` inside the curvature condition
(Eq. (42)). -/
theorem satisfiesRiemannianStrongWolfe_iff_eq42 {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ)
    {c₁ c₂ : ℝ} {x D : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {α : ℝ}
    (hx : x ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K)
    (hD : D ∈ prodTangentSet x.1 x.2) :
    SatisfiesRiemannianStrongWolfe d G u σSq rMin p lmbd c₁ c₂ x D α ↔
      0 < α ∧ risLagrangianProd d G u σSq rMin p lmbd (prodRetract x.1 x.2 (α • D)) ≤
        risLagrangianProd d G u σSq rMin p lmbd x +
          c₁ * α * prodInner (riemannianGradL d G u rMin p lmbd x) D ∧
        |prodInner (riemannianGradL d G u rMin p lmbd (prodRetract x.1 x.2 (α • D))) D| ≤
          -c₂ * prodInner (riemannianGradL d G u rMin p lmbd x) D := by
  let y := prodRetract x.1 x.2 (α • D)
  have hy := prodRetract_mem hx.1 hx.2 (smul_mem_prodTangentSet α hD)
  have horth := (prodProj_mem_and_orthogonal hy.1 hy.2 D).2
    (riemannianGradL d G u rMin p lmbd y) (riemannianGradL_mem d G u rMin p lmbd hy)
  rw [prodInner_comm, prodInner_sub_right] at horth; rw [satisfiesRiemannianStrongWolfe_def]
  change _ ↔ _ ∧ _ ∧ |prodInner (riemannianGradL d G u rMin p lmbd y) D| ≤ _
  rw [show prodInner (riemannianGradL d G u rMin p lmbd y) D =
    prodInner (riemannianGradL d G u rMin p lmbd y) (prodProj y.1 y.2 D) by linarith]

/-- Connection between Eq. (40) and `Optimization.SatisfiesArmijo` along `t ↦ R_x(t • D)`. -/
theorem SatisfiesRiemannianStrongWolfe.satisfiesArmijo {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ : ℝ} {x D : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {α : ℝ}
    (hx : x ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K)
    (hD : D ∈ prodTangentSet x.1 x.2)
    (hsw : SatisfiesRiemannianStrongWolfe d G u σSq rMin p lmbd c₁ c₂ x D α) :
    Optimization.SatisfiesArmijo (fun t : ℝ ↦
      risLagrangianProd d G u σSq rMin p lmbd (prodRetract x.1 x.2 (t • D))) c₁ α := by
  rw [Optimization.satisfiesArmijo_iff_of_hasDerivAt
    (hasDerivAt_risLagrangianProd_prodRetract_zero d G u σSq rMin p lmbd hx hD)]
  simp only [zero_smul, prodRetract_zero hx.1 hx.2]
  exact ⟨hsw.1, ((satisfiesRiemannianStrongWolfe_def ..).mp hsw).2.1⟩

/-- Algorithm 2 trajectory `(xSeq, DSeq, αSeq)` generated by the Riemannian conjugate gradient
updates Eqs. (28)–(29) with Fletcher–Reeves `β` and strong Wolfe line search (Def. 3). -/
structure IsRCGTrajectory {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ) (c₁ c₂ : ℝ)
    (xSeq DSeq : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) (αSeq : ℕ → ℝ) : Prop where
  init_mem : xSeq 0 ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K
  init_dir : DSeq 0 = -riemannianGradL d G u rMin p lmbd (xSeq 0)
  step_pt : ∀ i : ℕ, xSeq (i + 1) = prodRetract (xSeq i).1 (xSeq i).2 (αSeq i • DSeq i)
  step_dir : ∀ i : ℕ, DSeq (i + 1) = rcgNextDir (xSeq (i + 1)).1 (xSeq (i + 1)).2
    (riemannianGradL d G u rMin p lmbd (xSeq i))
    (riemannianGradL d G u rMin p lmbd (xSeq (i + 1))) (DSeq i)
  wolfe : ∀ i : ℕ,
    SatisfiesRiemannianStrongWolfe d G u σSq rMin p lmbd c₁ c₂ (xSeq i) (DSeq i) (αSeq i)

/-- Field characterization of `IsRCGTrajectory`. -/
theorem isRCGTrajectory_iff {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ) (c₁ c₂ : ℝ)
    (xSeq DSeq : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) (αSeq : ℕ → ℝ) :
    IsRCGTrajectory d G u σSq rMin p lmbd c₁ c₂ xSeq DSeq αSeq ↔
      xSeq 0 ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K ∧
      DSeq 0 = -riemannianGradL d G u rMin p lmbd (xSeq 0) ∧
      (∀ i : ℕ, xSeq (i + 1) = prodRetract (xSeq i).1 (xSeq i).2 (αSeq i • DSeq i)) ∧
      (∀ i : ℕ, DSeq (i + 1) = rcgNextDir (xSeq (i + 1)).1 (xSeq (i + 1)).2
        (riemannianGradL d G u rMin p lmbd (xSeq i))
        (riemannianGradL d G u rMin p lmbd (xSeq (i + 1))) (DSeq i)) ∧
      (∀ i : ℕ, SatisfiesRiemannianStrongWolfe d G u σSq rMin p lmbd c₁ c₂
        (xSeq i) (DSeq i) (αSeq i)) :=
  ⟨fun h ↦ ⟨h.init_mem, h.init_dir, h.step_pt, h.step_dir, h.wolfe⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

private lemma isRCGTrajectory_mem_and_tangent {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ : ℝ} {xSeq DSeq : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {αSeq : ℕ → ℝ}
    (h : IsRCGTrajectory d G u σSq rMin p lmbd c₁ c₂ xSeq DSeq αSeq) (i : ℕ) :
    xSeq i ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K ∧
      DSeq i ∈ prodTangentSet (xSeq i).1 (xSeq i).2 := by
  induction i with
  | zero =>
    refine ⟨h.init_mem, ?_⟩
    rw [h.init_dir, ← neg_one_smul ℝ _]
    exact smul_mem_prodTangentSet (-1) (riemannianGradL_mem d G u rMin p lmbd h.init_mem)
  | succ i ih =>
    have hx' := h.step_pt i ▸ prodRetract_mem ih.1.1 ih.1.2 (smul_mem_prodTangentSet _ ih.2)
    refine ⟨hx', h.step_dir i ▸
      rcgNextDir_mem hx'.1 hx'.2 _ (riemannianGradL_mem d G u rMin p lmbd hx') _⟩

/-- Every iterate `xSeq i` of an RCG trajectory stays on `M_θ × M_W`. -/
theorem IsRCGTrajectory.mem_manifold {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ : ℝ} {xSeq DSeq : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {αSeq : ℕ → ℝ}
    (h : IsRCGTrajectory d G u σSq rMin p lmbd c₁ c₂ xSeq DSeq αSeq) (i : ℕ) :
    xSeq i ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K :=
  (isRCGTrajectory_mem_and_tangent h i).1

/-- Every search direction `DSeq i` of an RCG trajectory lies in `T_{xSeq i} M`. -/
theorem IsRCGTrajectory.mem_tangent {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ : ℝ} {xSeq DSeq : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {αSeq : ℕ → ℝ}
    (h : IsRCGTrajectory d G u σSq rMin p lmbd c₁ c₂ xSeq DSeq αSeq) (i : ℕ) :
    DSeq i ∈ prodTangentSet (xSeq i).1 (xSeq i).2 :=
  (isRCGTrajectory_mem_and_tangent h i).2

/-- Stationarity absorption for an RCG trajectory: if `grad_M L(xSeq j) = 0`, then all
subsequent iterates remain fixed at `xSeq j` with zero Riemannian gradient. -/
theorem IsRCGTrajectory.eq_of_grad_eq_zero {K M N : ℕ} {d : Fin K → Fin M → ℂ}
    {G : Matrix (Fin M) (Fin N) ℂ} {u : Fin K → Fin N → ℂ} {σSq rMin p lmbd : Fin K → ℝ}
    {c₁ c₂ : ℝ} {xSeq DSeq : ℕ → (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} {αSeq : ℕ → ℝ}
    (h : IsRCGTrajectory d G u σSq rMin p lmbd c₁ c₂ xSeq DSeq αSeq) {j : ℕ}
    (hj : riemannianGradL d G u rMin p lmbd (xSeq j) = 0) :
    ∀ {k : ℕ}, j ≤ k → xSeq k = xSeq j ∧ riemannianGradL d G u rMin p lmbd (xSeq k) = 0 := by
  have hdir : ∀ i : ℕ, riemannianGradL d G u rMin p lmbd (xSeq i) = 0 → DSeq i = 0 := by
    rintro (_ | i) hi
    · rw [h.init_dir, hi, neg_zero]
    · rw [h.step_dir, hi, rcgNextDir_def, rcgBeta_zero_right, zero_smul, neg_zero, add_zero]
  have hshift (n : ℕ) :
      xSeq (j + n) = xSeq j ∧ riemannianGradL d G u rMin p lmbd (xSeq (j + n)) = 0 := by
    induction n with
    | zero => exact ⟨rfl, hj⟩
    | succ n ih =>
      have hx : xSeq (j + n + 1) = xSeq j := by
        rw [h.step_pt, hdir (j + n) ih.2, smul_zero,
          prodRetract_zero (h.mem_manifold (j + n)).1 (h.mem_manifold (j + n)).2, ih.1]
      exact ⟨hx, by rw [← add_assoc, hx, hj]⟩
  intro k hk; simpa only [Nat.add_sub_of_le hk] using hshift (k - j)

end Algorithm2AndWolfe

/-! ### 4. Lower Boundedness and Lipschitz Smoothness (Proposition 1, Eq. (43)) -/

section Proposition1

/-- Continuity of `risLagrangianProd` everywhere on `(Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ`. -/
theorem continuous_risLagrangianProd {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ) :
    Continuous (risLagrangianProd d G u σSq rMin p lmbd) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hasFDerivAt_risLagrangianProd d G u σSq rMin p lmbd x).continuousAt

/-- `risLagrangianProd` is bounded below on `ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K`
(Proposition 1, part 1). -/
theorem risLagrangianProd_bddBelow {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ) :
    ∃ L_star : ℝ, ∀ x ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K,
      L_star ≤ risLagrangianProd d G u σSq rMin p lmbd x := by
  rcases (ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K).eq_empty_or_nonempty with h | h
  · exact ⟨0, fun x hx ↦ by simp [h] at hx⟩
  · obtain ⟨_, _, hxMin⟩ := ((isCompact_complexCircleManifold N).prod
      (isCompact_complexObliqueManifold M K)).exists_isMinOn h
      (continuous_risLagrangianProd d G u σSq rMin p lmbd).continuousOn
    exact ⟨_, fun x hx ↦ hxMin hx⟩

/-- Explicit closed-form lower bound on `risLagrangianProd` over `M_θ × M_W`. -/
theorem risLagrangianProd_explicit_lower_bound {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ)
    {x : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ}
    (hx : x ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K) :
    (∑ k : Fin K, (-|lmbd k * (p k / ((2 : ℝ) ^ rMin k - 1))| *
        (∑ m : Fin M, (‖d k m‖ + ∑ n : Fin N, ‖G m n‖ * ‖u k n‖) ^ 2) -
      (∑ j ∈ Finset.univ.erase k, |lmbd k * p j| *
        (∑ m : Fin M, (‖d j m‖ + ∑ n : Fin N, ‖G m n‖ * ‖u j n‖) ^ 2)) +
      lmbd k * σSq k)) ≤
      risLagrangianProd d G u σSq rMin p lmbd x := by
  let B (j : Fin K) : ℝ := ∑ m : Fin M, (‖d j m‖ + ∑ n : Fin N, ‖G m n‖ * ‖u j n‖) ^ 2
  have hgain (j k : Fin K) : channelGain (d j) G (u j) x.1 (beamCols x.2 k) ≤ B j := by
    let w := WithLp.toLp 2 (beamCols x.2 k)
    rw [channelGain_eq_norm_sq_inner]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) w
      (WithLp.toLp 2 (effectiveChannel (d j) G (u j) x.1))
    have hw : ‖w‖ = 1 := (sq_eq_one_iff.mp (by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [w, beamCols_apply, Complex.normSq_eq_norm_sq] using
        (mem_complexObliqueManifold_iff x.2).mp hx.2 k)).resolve_right
      (by linarith [norm_nonneg w])
    rw [hw, one_mul] at hcs
    refine (pow_le_pow_left₀ (norm_nonneg _) hcs 2).trans ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    change ‖effectiveChannel (d j) G (u j) x.1 m‖ ≤ _
    rw [effectiveChannel_apply]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun n _ ↦ by rw [norm_mul, norm_mul, hx.1 n, mul_one])))
  have hterm_le (a g C : ℝ) (hg : 0 ≤ g) (hgC : g ≤ C) : -|a| * C ≤ a * g := by
    linarith [mul_le_mul_of_nonneg_left hgC (abs_nonneg a),
      mul_le_mul_of_nonneg_right (neg_abs_le a) hg]
  rw [risLagrangianProd_apply, risLagrangian_apply]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have h1 := hterm_le (-(lmbd k * (p k / ((2 : ℝ) ^ rMin k - 1))))
    (channelGain (d k) G (u k) x.1 (beamCols x.2 k)) (B k)
    (channelGain_nonneg _ _ _ _ _) (hgain k k)
  rw [abs_neg] at h1
  have h2 : -(∑ j ∈ Finset.univ.erase k, |lmbd k * p j| * B j) ≤ ∑ j ∈ Finset.univ.erase k,
      lmbd k * (p j * channelGain (d j) G (u j) x.1 (beamCols x.2 k)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
    linarith [hterm_le (lmbd k * p j) (channelGain (d j) G (u j) x.1 (beamCols x.2 k)) (B j)
      (channelGain_nonneg _ _ _ _ _) (hgain j k)]
  have h3 : lmbd k * (-(p k / ((2 : ℝ) ^ rMin k - 1)) *
        channelGain (d k) G (u k) x.1 (beamCols x.2 k) +
      (∑ j ∈ Finset.univ.erase k, p j * channelGain (d j) G (u j) x.1 (beamCols x.2 k)) +
      σSq k) = (-(lmbd k * (p k / ((2 : ℝ) ^ rMin k - 1)))) *
        channelGain (d k) G (u k) x.1 (beamCols x.2 k) + (∑ j ∈ Finset.univ.erase k,
        lmbd k * (p j * channelGain (d j) G (u j) x.1 (beamCols x.2 k))) + lmbd k * σSq k := by
    rw [mul_add, mul_add, Finset.mul_sum]; ring
  rw [h3]; dsimp only [B] at h1 h2; linarith

private lemma contDiff_riemannianGradL {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (riemannianGradL d G u rMin p lmbd) := by
  let E := (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ
  let pθ (n : Fin N) : E →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N)
    (φ := fun _ ↦ ℂ) n).comp (ContinuousLinearMap.fst ℝ (Fin N → ℂ) (Matrix (Fin M) (Fin K) ℂ))
  let pW (m : Fin M) (k : Fin K) : E →L[ℝ] ℂ :=
    ({ toFun := fun x ↦ x.2 m k, map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : E →ₗ[ℝ] ℂ).toContinuousLinearMap
  let pack : (Fin N → ℂ) × (Fin M → Fin K → ℂ) →L[ℝ] E :=
    ({ toFun := fun z ↦ (z.1, Matrix.of z.2), map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } :
      (Fin N → ℂ) × (Fin M → Fin K → ℂ) →ₗ[ℝ] E).toContinuousLinearMap
  have hconj {f : E → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hf
  have hre {f : E → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :=
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hf)
  have heff (j : Fin K) (m : Fin M) : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : E ↦ effectiveChannel (d j) G (u j) x.1 m) := by
    simp_rw [effectiveChannel_apply]; exact contDiff_const.add (ContDiff.sum fun n _ ↦
      contDiff_const.mul (contDiff_const.mul (pθ n).contDiff))
  have hgTheta (n : Fin N) :
      ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ lagrangianGradTheta d G u rMin p lmbd x.1 x.2 n) := by
    simp only [lagrangianGradTheta_def, Finset.sum_apply, Pi.smul_apply, Complex.real_smul,
      Pi.add_apply, channelGainGradTheta_apply, dotProduct, Pi.star_apply, Complex.star_def,
      beamCols_apply]
    exact ContDiff.sum fun k _ ↦ contDiff_const.mul ((contDiff_const.mul (contDiff_const.mul
      (contDiff_const.mul (ContDiff.sum fun m _ ↦ contDiff_const.mul ((ContDiff.sum fun m' _ ↦
        (hconj (pW m' k).contDiff).mul (heff k m')).mul (pW m k).contDiff))))).add
      (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_const.mul (contDiff_const.mul
        (ContDiff.sum fun m _ ↦ contDiff_const.mul ((ContDiff.sum fun m' _ ↦
          (hconj (pW m' k).contDiff).mul (heff j m')).mul (pW m k).contDiff))))))
  have hgW (m : Fin M) (k : Fin K) :
      ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ lagrangianGradW d G u rMin p lmbd x.1 x.2 m k) := by
    simp only [lagrangianGradW_def, beamMatrix_apply, Pi.smul_apply, Complex.real_smul,
      Pi.add_apply, Finset.sum_apply, channelGainGradW_apply, dotProduct, Pi.star_apply,
      Complex.star_def, beamCols_apply, ← effectiveChannel_apply]
    exact contDiff_const.mul ((contDiff_const.mul (contDiff_const.mul ((ContDiff.sum fun m' _ ↦
      (hconj (heff k m')).mul (pW m' k).contDiff).mul (heff k m)))).add
      (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_const.mul ((ContDiff.sum fun m' _ ↦
        (hconj (heff j m')).mul (pW m' k).contDiff).mul (heff j m)))))
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E ↦ (riemannianGradL d G u rMin p lmbd x).1) :=
    contDiff_pi.mpr fun n ↦ by
      simp_rw [riemannianGradL_fst, riemannianGradTheta_apply]
      exact (hgTheta n).sub ((hre ((hconj (pθ n).contDiff).mul (hgTheta n))).mul (pθ n).contDiff)
  have h2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun (x : E) (m : Fin M) (k : Fin K) ↦ (riemannianGradL d G u rMin p lmbd x).2 m k) :=
    contDiff_pi.mpr fun m ↦ contDiff_pi.mpr fun k ↦ by
      simp_rw [riemannianGradL_snd, riemannianGradW_apply, ← Complex.re_sum]
      exact (hgW m k).sub ((pW m k).contDiff.mul (hre (ContDiff.sum fun m' _ ↦
        (hconj (pW m' k).contDiff).mul (hgW m' k))))
  rw [show riemannianGradL d G u rMin p lmbd = pack ∘ fun x : E ↦ ((riemannianGradL d G u
      rMin p lmbd x).1, fun m k ↦ (riemannianGradL d G u rMin p lmbd x).2 m k) by
    ext x <;> rfl]; exact pack.contDiff.comp (h1.prodMk h2)

/-- Continuity of `riemannianGradL` on `(Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ`. -/
theorem continuous_riemannianGradL {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ) :
    Continuous (riemannianGradL d G u rMin p lmbd) :=
  (contDiff_riemannianGradL d G u rMin p lmbd).continuous

private lemma norm_le_prodNorm {N M K : ℕ} (y : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    ‖y‖ ≤ prodNorm y := by
  refine max_le (pi_norm_le_iff_of_nonneg (prodNorm_nonneg y) |>.mpr fun n ↦
    le_of_sq_le_sq ?_ (prodNorm_nonneg y)) (le_of_sq_le_sq ?_ (prodNorm_nonneg y))
  · rw [prodNorm_sq, prodNormSq_eq_sum]
    have hn : ‖y.1 n‖ ^ 2 ≤ ∑ n' : Fin N, Complex.normSq (y.1 n') := Complex.normSq_eq_norm_sq _ ▸
      Finset.single_le_sum (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ n)
    linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.univ) ↦
      Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ Complex.normSq_nonneg (y.2 m k)]
  · rw [prodNorm_sq, prodNormSq_def, prodInner_def, beamInner_self, phaseInner_self]
    linarith [Finset.sum_nonneg fun n (_ : n ∈ Finset.univ) ↦ Complex.normSq_nonneg (y.1 n)]

private lemma prodNorm_le_sqrt_mul_norm {N M K : ℕ}
    (y : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodNorm y ≤ Real.sqrt ((N : ℝ) + 1) * ‖y‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [prodNorm_sq, prodNormSq_def, prodInner_def, phaseInner_self, beamInner_self,
    mul_pow, Real.sq_sqrt (by positivity)]
  have hterm (n : Fin N) : Complex.normSq (y.1 n) ≤ ‖y‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm y.1 n).trans (le_max_left _ _)) 2
  have h1 : ∑ n : Fin N, Complex.normSq (y.1 n) ≤ (N : ℝ) * ‖y‖ ^ 2 := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun n _ ↦ hterm n
  have h2 : ‖y.2‖ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  linarith

/-- Global Lipschitz continuity of `riemannianGradL` on the compact manifold `M_θ × M_W`
with respect to `prodNorm`. -/
theorem lipschitz_riemannianGradL_on_manifold {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ) :
    ∃ K_lip > 0,
      ∀ x₁ ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K,
      ∀ x₂ ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K,
        prodNorm (riemannianGradL d G u rMin p lmbd x₁ - riemannianGradL d G u rMin p lmbd x₂) ≤
          K_lip * prodNorm (x₁ - x₂) := by
  let R : ℝ := max 1 (Real.sqrt K)
  have hsub : ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K ⊆ Metric.closedBall 0 R := by
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right]
    refine max_le (pi_norm_le_iff_of_nonneg (by positivity) |>.mpr fun n ↦
      (hx.1 n).symm ▸ le_max_left _ _) ?_
    have hW_sq : ‖x.2‖ ^ 2 = (K : ℝ) := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
      simp [(mem_complexObliqueManifold_iff x.2).mp hx.2]
    rw [← Real.sqrt_sq (norm_nonneg x.2), hW_sq]; exact le_max_right _ _
  obtain ⟨K₀, hK₀⟩ := (contDiff_riemannianGradL d G u rMin p lmbd).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  refine ⟨max 1 (Real.sqrt ((N : ℝ) + 1) * K₀), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hdist := hK₀.dist_le_mul x₁ (hsub hx₁) x₂ (hsub hx₂)
  rw [dist_eq_norm, dist_eq_norm] at hdist
  have h1 : Real.sqrt ((N : ℝ) + 1) * (K₀ * ‖x₁ - x₂‖) ≤
      (Real.sqrt ((N : ℝ) + 1) * K₀) * prodNorm (x₁ - x₂) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (norm_le_prodNorm _) (by positivity)
  exact (prodNorm_le_sqrt_mul_norm _).trans ((mul_le_mul_of_nonneg_left hdist
    (Real.sqrt_nonneg _)).trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (prodNorm_nonneg _))))

/-- Uniform Lipschitz bound along retractions for `riemannianGradL` (Proposition 1 Eq. (43),
uniform in `x ∈ M_θ × M_W`). -/
theorem riemannianGradL_prodRetract_lipschitz_uniform {K M N : ℕ} (d : Fin K → Fin M → ℂ)
    (G : Matrix (Fin M) (Fin N) ℂ) (u : Fin K → Fin N → ℂ) (rMin p lmbd : Fin K → ℝ) :
    ∃ K_lip > 0,
      ∀ x ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K,
      ∀ D ∈ prodTangentSet x.1 x.2,
        prodNorm (riemannianGradL d G u rMin p lmbd (prodRetract x.1 x.2 D) -
            riemannianGradL d G u rMin p lmbd (prodRetract x.1 x.2 0)) ≤
          K_lip * prodNorm D := by
  obtain ⟨K_lip, hK_pos, hLip⟩ := lipschitz_riemannianGradL_on_manifold d G u rMin p lmbd
  refine ⟨K_lip, hK_pos, fun x hx D hD ↦ ?_⟩
  rw [prodRetract_zero hx.1 hx.2]
  exact (hLip _ (prodRetract_mem hx.1 hx.2 hD) x hx).trans
    (mul_le_mul_of_nonneg_left (prodNorm_prodRetract_sub_le hx.1 hx.2 hD) hK_pos.le)

/-- **Proposition 1 (`bare_jrnl.tex:664-670`, Eq. (43))**: `risLagrangianProd` is bounded below
on `M_θ × M_W`, and for every `x ∈ M_θ × M_W`, `riemannianGradL` is Lipschitz continuous along the
retraction `D ↦ prodRetract x.1 x.2 D` at `0`. -/
theorem proposition_1 {K M N : ℕ} (d : Fin K → Fin M → ℂ) (G : Matrix (Fin M) (Fin N) ℂ)
    (u : Fin K → Fin N → ℂ) (σSq rMin p lmbd : Fin K → ℝ) :
    (∃ L_star : ℝ, ∀ x ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K,
        L_star ≤ risLagrangianProd d G u σSq rMin p lmbd x) ∧
      (∀ x ∈ ComplexCircleManifold N ×ˢ ComplexObliqueManifold M K,
        ∃ K_lip > 0, ∀ D ∈ prodTangentSet x.1 x.2,
          prodNorm (riemannianGradL d G u rMin p lmbd (prodRetract x.1 x.2 D) -
              riemannianGradL d G u rMin p lmbd (prodRetract x.1 x.2 0)) ≤
            K_lip * prodNorm D) := by
  obtain ⟨K_lip, hK_pos, hbound⟩ := riemannianGradL_prodRetract_lipschitz_uniform d G u rMin p lmbd
  exact ⟨risLagrangianProd_bddBelow d G u σSq rMin p lmbd,
    fun x hx ↦ ⟨K_lip, hK_pos, fun D hD ↦ hbound x hx D hD⟩⟩

end Proposition1

end

end Papers.arxiv_2203_09090
