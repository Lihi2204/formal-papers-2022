module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Bracci, Pavel Gumenyuk, "Shearing
   maps and a Runge map of the unit ball which does not embed into a Loewner chain with range
   $\mathbb C^n$", arXiv:2202.00483, https://arxiv.org/abs/2202.00483. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import PaperLib.Analysis.SeveralComplexVariables.Marty
import PaperLib.Analysis.SeveralComplexVariables.Zalcman
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.LocalNormalForm
import TauCeti.Analysis.Complex.Schwarz
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Osgood's Biholomorphism Theorem, Univalence Persistence, and Normal Families on $\mathbb{C}^n$

This module develops the foundational complex-analytic infrastructure on
`EuclideanSpace ℂ (Fin n)` required for the Loewner-chain, Runge-domain, and univalent-mapping
arguments of Bracci and Gumenyuk (`arXiv:2202.00483v1`), proved under standard Lean axioms:

1. **Osgood's Biholomorphism Theorem**: every injective holomorphic map
   `f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)` on an open set `U` has nonvanishing
   complex Jacobian determinant everywhere on `U`, upgrades its Fréchet derivative to a continuous
   `ℂ`-linear equivalence, has open image `f '' U`, and restricts to a biholomorphism
   `Complex.IsBiholomorphicOn f U (f '' U)` (giving the characterization of holomorphic
   automorphisms of $\mathbb{C}^n$ as bijective entire maps).
2. **Quantitative Local Covering and Persistence of Univalence**: a uniform quantitative inverse
   function theorem on balls for normalized holomorphic maps (`g 0 = 0`, `fderiv ℂ g 0 = id`)
   bounded on `Metric.closedBall 0 (R / 2)`, together with multivariate Hurwitz persistence of
   nonvanishing Jacobian determinant and injectivity under locally uniform convergence on open
   preconnected domains.
3. **Vector-Valued Montel Theorem and Polynomial Ball Approximation**: normal-family subsequence
   extraction for locally bounded sequences of holomorphic maps into `EuclideanSpace ℂ (Fin n)` via
   Cauchy derivative bounds and Arzelà--Ascoli, and uniform approximation of scalar holomorphic
   functions on `Metric.closedBall 0 r` (`0 < r < R`) by multivariate complex polynomials.

## Main declarations

* `Papers.arxiv_2202_00483.det_fderiv_ne_zero_of_injOn`,
  `Papers.arxiv_2202_00483.fderivEquivOfInjOn`,
  `Papers.arxiv_2202_00483.fderivEquivOfInjOn_apply`,
  `Papers.arxiv_2202_00483.coe_fderivEquivOfInjOn`,
  `Papers.arxiv_2202_00483.isOpen_image_of_injOn`,
  `Papers.arxiv_2202_00483.isBiholomorphicOn_of_injOn`,
  `Papers.arxiv_2202_00483.isBiholomorphicOn_univ_iff_differentiable_and_bijective`:
  Osgood's biholomorphism theorem and global automorphism characterization on
  `EuclideanSpace ℂ (Fin n)`.
* `Papers.arxiv_2202_00483.norm_sub_id_le_mul_sq_of_norm_le`,
  `Papers.arxiv_2202_00483.exists_ball_subset_image_of_norm_le`,
  `Papers.arxiv_2202_00483.injOn_of_tendstoLocallyUniformlyOn_of_det_ne_zero`:
  quadratic remainder bound, uniform ball covering for normalized maps, and Hurwitz persistence of
  univalence.
* `Papers.arxiv_2202_00483.exists_subseq_tendstoLocallyUniformlyOn_of_bounded`,
  `Papers.arxiv_2202_00483.exists_mvPolynomial_approx_on_closedBall`:
  vector-valued Montel theorem and Taylor polynomial approximation on Euclidean closed balls.

## Source correspondence

Foundational complex-analytic background invoked in Section 1 and Section 2 of
`main.tex` (biholomorphic equivalence of injective holomorphic maps,
characterization of $A_0(\mathbb{C}^n)$, Loewner-range exhaustion for normal Loewner chains,
Montel compactness, and polynomial approximation on balls).

## Formalization Notes

None.
-/

public section

open Filter Metric Set
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2202_00483

/-! ### Section 1: Osgood's Biholomorphism Theorem -/

section Osgood

private abbrev Euc (n : ℕ) := EuclideanSpace ℂ (Fin n)

private noncomputable def clmEquivOfDetNeZero {n : ℕ} (L : Euc n →L[ℂ] Euc n)
    (hdet : LinearMap.det L.toLinearMap ≠ 0) : Euc n ≃L[ℂ] Euc n :=
  (LinearMap.equivOfDetNeZero L.toLinearMap hdet).toContinuousLinearEquiv

private lemma det_ne_zero_of_ker_eq_bot {n : ℕ} {M : Euc n →ₗ[ℂ] Euc n}
    (hker : LinearMap.ker M = ⊥) : LinearMap.det M ≠ 0 := by
  have hinj : Function.Injective M := LinearMap.ker_eq_bot.mp hker
  let e : Euc n ≃ₗ[ℂ] Euc n :=
    LinearEquiv.ofBijective M ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hcomp : e.symm.toLinearMap.comp M = LinearMap.id := LinearMap.ext e.symm_apply_apply
  have hdet_mul : LinearMap.det e.symm.toLinearMap * LinearMap.det M = 1 := by
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  exact right_ne_zero_of_mul_eq_one hdet_mul

private lemma det_eq_zero_of_ker_ne_bot {n : ℕ} {M : Euc n →ₗ[ℂ] Euc n}
    (hker : LinearMap.ker M ≠ ⊥) : LinearMap.det M = 0 := by
  by_contra hdet
  exact hker ((Submodule.eq_bot_iff _).mpr fun v hv ↦
    (LinearMap.equivOfDetNeZero M hdet).injective (by simpa using (hv : M v = 0)))

private lemma analyticOnNhd_det_clm (n : ℕ) :
    AnalyticOnNhd ℂ (fun L : Euc n →L[ℂ] Euc n ↦ LinearMap.det L.toLinearMap) Set.univ := by
  let b := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  intro L₀ _
  have hentry : ∀ i j : Fin n,
      AnalyticAt ℂ (fun L : Euc n →L[ℂ] Euc n ↦ LinearMap.toMatrix b b L.toLinearMap i j) L₀ := by
    intro i j
    let clm_ij : (Euc n →L[ℂ] Euc n) →L[ℂ] ℂ :=
      (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℂ (Euc n) (b j))
    refine (clm_ij.analyticAt L₀).congr (Eventually.of_forall fun L ↦ ?_)
    simp [clm_ij, LinearMap.toMatrix_apply, b]
  have heq : (fun L : Euc n →L[ℂ] Euc n ↦ LinearMap.det L.toLinearMap) =
      fun L ↦ ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i ∈ (Finset.univ : Finset (Fin n)), LinearMap.toMatrix b b L.toLinearMap (σ i) i := by
    ext L
    rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ zsmul_eq_mul _ _
  rw [heq]
  exact Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦
    analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hentry (σ i) i)

private lemma analyticOnNhd_jacobianDet {n : ℕ} {U : Set (Euc n)} {f : Euc n → Euc n}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ (fun z ↦ LinearMap.det (fderiv ℂ f z).toLinearMap) U :=
  (analyticOnNhd_det_clm n).comp (hf.analyticOnNhd_of_finiteDimensional hU).fderiv (mapsTo_univ _ _)

private lemma exists_two_distinct_mem_ball {m : ℕ} (hm : 1 ≤ m) (c : Euc m) {r : ℝ} (hr : 0 < r) :
    ∃ z₁ ∈ ball c r, ∃ z₂ ∈ ball c r, z₁ ≠ z₂ := by
  let e₀ : Euc m := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let z₂ : Euc m := c + ((r / 2 : ℝ) : ℂ) • e₀
  refine ⟨c, mem_ball_self hr, z₂, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀_norm, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  · intro heq
    have hsub : ((r / 2 : ℝ) : ℂ) • e₀ = 0 :=
      add_left_cancel (a := c) (by simpa [z₂] using heq.symm)
    have hnorm := congrArg norm hsub
    rw [norm_smul, he₀_norm, mul_one, norm_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)] at hnorm
    linarith

private lemma deriv_ne_zero_of_injOn_complex {V : Set ℂ} {F : ℂ → ℂ}
    (hV : IsOpen V) (hF : DifferentiableOn ℂ F V) (hinj : Set.InjOn F V) {w₀ : ℂ} (hw₀ : w₀ ∈ V) :
    deriv F w₀ ≠ 0 := by
  have hFa : AnalyticAt ℂ F w₀ := hF.analyticAt (hV.mem_nhds hw₀)
  have hnot_top : analyticOrderAt (fun w ↦ F w - F w₀) w₀ ≠ ⊤ := by
    intro htop
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
      (Filter.inter_mem (analyticOrderAt_eq_top.mp htop) (hV.mem_nhds hw₀))
    let w₁ : ℂ := w₀ + ((r / 2 : ℝ) : ℂ)
    have hw₁_dist : dist w₁ w₀ < r := by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hw₁_spec := hball hw₁_dist
    have hw₁_ne : w₁ ≠ w₀ := fun heq ↦ by
      have hr2 : r / 2 = 0 := Complex.ofReal_eq_zero.mp
        (add_left_cancel (a := w₀) (by simpa [w₁] using heq))
      linarith
    exact hw₁_ne (hinj hw₁_spec.2 hw₀ (sub_eq_zero.mp hw₁_spec.1))
  lift analyticOrderAt (fun w ↦ F w - F w₀) w₀ to ℕ using hnot_top with m hm_eq
  have hm_ne_zero : m ≠ 0 := fun hm0 ↦
    (hFa.sub analyticAt_const).analyticOrderAt_ne_zero.mpr (sub_self _)
      (by change analyticOrderAt (fun w ↦ F w - F w₀) w₀ = 0; rw [← hm_eq, hm0]; rfl)
  by_contra hderiv0
  have hm_ne_one : m ≠ 1 := fun hm1 ↦
    ((hFa.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero).mp
      (by rw [← hm_eq, hm1]; rfl)) hderiv0
  have hm_ge_two : 2 ≤ m := by omega
  obtain ⟨e, hw₀_src, he0, he_sub, -, -, hpow⟩ :=
    hFa.exists_openPartialHomeomorph_sub_eq_pow (Nat.pos_of_ne_zero hm_ne_zero) hm_eq.symm
      (hV.mem_nhds hw₀)
  obtain ⟨δ, hδ, hball_tgt⟩ :=
    Metric.isOpen_iff.mp e.open_target 0 (he0 ▸ e.map_source hw₀_src)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hζ_norm : ‖ζ‖ = 1 := by
    have heq : (2 * Real.pi * Complex.I / (m : ℂ)) = ((2 * Real.pi / m : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show ζ = Complex.exp (((2 * Real.pi / m : ℝ) : ℂ) * Complex.I) from congrArg _ heq]
    exact Complex.norm_exp_ofReal_mul_I _
  have hζ_pow : ζ ^ m = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm_ne_zero)]
    exact Complex.exp_two_pi_mul_I
  have hζ_ne_one : ζ ≠ 1 := by
    intro h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    have hpi : (2 * (Real.pi : ℂ) * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero
    have hdiv : (((1 : ℝ) / (m : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
      apply mul_right_cancel₀ hpi
      calc (((1 : ℝ) / (m : ℝ) : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
          = 2 * Real.pi * Complex.I / m := by push_cast; ring
        _ = ((k : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by simpa using hk
    have hreal : (1 : ℝ) / (m : ℝ) = (k : ℝ) := Complex.ofReal_injective hdiv
    have hk_pos : 0 < k := Int.cast_pos.mp (by rw [← hreal]; positivity)
    have hk_lt : k < 1 := by
      have hlt1 : (k : ℝ) < 1 := by
        rw [← hreal, div_lt_one (by positivity)]; exact_mod_cast hm_ge_two
      exact_mod_cast hlt1
    omega
  let u₁ : ℂ := ((δ / 2 : ℝ) : ℂ)
  let u₂ : ℂ := ζ * u₁
  have hu₁_norm : ‖u₁‖ = δ / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
  have hu₁_tgt : u₁ ∈ e.target := hball_tgt (by rw [mem_ball_zero_iff, hu₁_norm]; linarith)
  have hu₂_tgt : u₂ ∈ e.target := hball_tgt (by
    rw [mem_ball_zero_iff, norm_mul, hζ_norm, one_mul, hu₁_norm]; linarith)
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu₁_norm; linarith
  have hu_ne : u₁ ≠ u₂ := fun heq ↦
    hζ_ne_one (mul_right_cancel₀ hu₁_ne (by simpa [u₂, one_mul] using heq.symm))
  have hz_ne : e.symm u₁ ≠ e.symm u₂ := fun heq ↦
    hu_ne (by rw [← e.right_inv hu₁_tgt, heq, e.right_inv hu₂_tgt])
  have hF_eq : F (e.symm u₁) = F (e.symm u₂) := by
    have h1 := hpow (e.symm u₁) (e.map_target hu₁_tgt)
    have h2 := hpow (e.symm u₂) (e.map_target hu₂_tgt)
    rw [e.right_inv hu₁_tgt] at h1
    rw [e.right_inv hu₂_tgt] at h2
    have hpow_eq : u₂ ^ m = u₁ ^ m := by rw [mul_pow, hζ_pow, one_mul]
    exact sub_left_injective (h1.trans (hpow_eq.symm.trans h2.symm))
  exact hz_ne (hinj (he_sub (e.map_target hu₁_tgt)) (he_sub (e.map_target hu₂_tgt)) hF_eq)

private lemma det_fderiv_ne_zero_dim_one {U : Set (Euc 1)} {f : Euc 1 → Euc 1}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : Set.InjOn f U)
    {z : Euc 1} (hz : z ∈ U) : LinearMap.det (fderiv ℂ f z).toLinearMap ≠ 0 := by
  let φ : Euc 1 ≃L[ℂ] ℂ :=
    (EuclideanSpace.equiv (Fin 1) ℂ).toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ)
  let V : Set ℂ := φ.symm ⁻¹' U
  let F : ℂ → ℂ := fun w ↦ φ (f (φ.symm w))
  have hV : IsOpen V := hU.preimage φ.symm.continuous
  have hF_diff : DifferentiableOn ℂ F V :=
    φ.differentiable.differentiableOn.comp
      (hf.comp φ.symm.differentiable.differentiableOn (mapsTo_preimage _ _)) (mapsTo_univ _ _)
  have hF_inj : Set.InjOn F V := fun w₁ hw₁ w₂ hw₂ heq ↦
    φ.symm.injective (hinj hw₁ hw₂ (φ.injective heq))
  have hderiv_ne : deriv F (φ z) ≠ 0 :=
    deriv_ne_zero_of_injOn_complex hV hF_diff hF_inj (by simp [V, hz])
  let M₁ : ℂ →L[ℂ] ℂ :=
    φ.toContinuousLinearMap.comp ((fderiv ℂ f z).comp φ.symm.toContinuousLinearMap)
  have hF_hasDeriv : HasFDerivAt F M₁ (φ z) := by
    have hf_at : HasFDerivAt f (fderiv ℂ f z) (φ.symm (φ z)) := by
      rw [φ.symm_apply_apply]
      exact (hf.differentiableAt (hU.mem_nhds hz)).hasFDerivAt
    exact φ.hasFDerivAt.comp (φ z) (hf_at.comp (φ z) φ.symm.hasFDerivAt)
  have hker : LinearMap.ker (fderiv ℂ f z).toLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hv' : fderiv ℂ f z v = 0 := hv
    have happly : M₁ (φ v) = 0 := by simp [M₁, hv']
    have hd1 : deriv F (φ z) = M₁ 1 := hF_hasDeriv.hasDerivAt.deriv
    have hsmul : φ v * deriv F (φ z) = 0 := by
      rw [hd1, ← smul_eq_mul, ← M₁.map_smul, smul_eq_mul, mul_one]
      exact happly
    exact φ.injective (by simpa using (mul_eq_zero.mp hsmul).resolve_right hderiv_ne)
  exact det_ne_zero_of_ker_eq_bot hker

private lemma linearEquiv_of_injective_prod {k m n : ℕ} (hkm : k + m = n)
    (T : (Euc k × Euc m) →ₗ[ℂ] Euc n) (hinj : Function.Injective T) :
    ∃ e : (Euc k × Euc m) ≃L[ℂ] Euc n, ∀ x, e x = T x := by
  have hfin : Module.finrank ℂ (Euc k × Euc m) = Module.finrank ℂ (Euc n) := by
    simp [Module.finrank_prod, hkm]
  have hbij : Function.Bijective T :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  exact ⟨(LinearEquiv.ofBijective T hbij).toContinuousLinearEquiv, fun _ ↦ rfl⟩

private lemma finrank_pos_of_ne_bot {n : ℕ} {S : Submodule ℂ (Euc n)} (hS : S ≠ ⊥) :
    1 ≤ Module.finrank ℂ S := by
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS
  exact Nat.succ_le_of_lt Module.finrank_pos

private lemma fderiv_eq_zero_of_det_eq_zero {n : ℕ}
    (ih : ∀ m < n, ∀ {V : Set (Euc m)} {g : Euc m → Euc m},
      IsOpen V → DifferentiableOn ℂ g V → Set.InjOn g V →
      ∀ {w}, w ∈ V → LinearMap.det (fderiv ℂ g w).toLinearMap ≠ 0)
    {U : Set (Euc n)} {f : Euc n → Euc n}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : Set.InjOn f U)
    {p : Euc n} (hp : p ∈ U) (hdet : LinearMap.det (fderiv ℂ f p).toLinearMap = 0) :
    fderiv ℂ f p = 0 := by
  by_contra hL_ne
  let L : Euc n →L[ℂ] Euc n := fderiv ℂ f p
  let R_sub : Submodule ℂ (Euc n) := LinearMap.range L.toLinearMap
  let K_sub : Submodule ℂ (Euc n) := LinearMap.ker L.toLinearMap
  let k : ℕ := Module.finrank ℂ R_sub
  have hR_ne_bot : R_sub ≠ ⊥ := fun hbot ↦ hL_ne <| ContinuousLinearMap.ext fun v ↦ by
    have hmem : L.toLinearMap v ∈ R_sub := LinearMap.mem_range_self _ v
    rwa [hbot, Submodule.mem_bot] at hmem
  have hk_pos : 1 ≤ k := finrank_pos_of_ne_bot hR_ne_bot
  have hK_pos : 1 ≤ Module.finrank ℂ K_sub :=
    finrank_pos_of_ne_bot fun hbot ↦ det_ne_zero_of_ker_eq_bot hbot hdet
  have hrn : k + Module.finrank ℂ K_sub = n := by
    simpa [k, R_sub, K_sub] using LinearMap.finrank_range_add_finrank_ker L.toLinearMap
  have hk_lt : k < n := by omega
  have hK_dim : Module.finrank ℂ K_sub = n - k := by omega
  obtain ⟨s_sec, hs_sec⟩ := LinearMap.exists_rightInverse_of_surjective
    L.toLinearMap.rangeRestrict L.toLinearMap.range_rangeRestrict
  obtain ⟨C_cod, hC_cod⟩ := Submodule.exists_isCompl R_sub
  have hC_dim : Module.finrank ℂ C_cod = n - k := by
    have hc := Submodule.finrank_add_eq_of_isCompl hC_cod
    simp only [finrank_euclideanSpace, Fintype.card_fin] at hc
    omega
  let e₁ : Euc k ≃ₗ[ℂ] R_sub := LinearEquiv.ofFinrankEq _ _ (by simp [k])
  let e₂ : Euc (n - k) ≃ₗ[ℂ] K_sub := LinearEquiv.ofFinrankEq _ _ (by simp [hK_dim])
  let e₃ : Euc (n - k) ≃ₗ[ℂ] C_cod := LinearEquiv.ofFinrankEq _ _ (by simp [hC_dim])
  let A_lin : (Euc k × Euc (n - k)) →ₗ[ℂ] Euc n :=
    (s_sec.comp e₁.toLinearMap).coprod (K_sub.subtype.comp e₂.toLinearMap)
  have hA_inj : Function.Injective A_lin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨u, v⟩ huv
    change s_sec (e₁ u) + (e₂ v : Euc n) = 0 at huv
    have hLu : L.toLinearMap (s_sec (e₁ u)) = (e₁ u : Euc n) :=
      congrArg Subtype.val (LinearMap.congr_fun hs_sec (e₁ u))
    have hL0 : (e₁ u : Euc n) = 0 := by
      have := congrArg L.toLinearMap huv
      rwa [map_add, map_zero, hLu, (e₂ v).2, add_zero] at this
    have hu0 : u = 0 := e₁.injective (Subtype.ext (by simpa using hL0))
    subst hu0
    simp only [map_zero, zero_add] at huv
    have hv0 : v = 0 := e₂.injective (Subtype.ext (by simpa using huv))
    subst hv0; rfl
  obtain ⟨A, hA_apply⟩ := linearEquiv_of_injective_prod (by omega : k + (n - k) = n) A_lin hA_inj
  let B_lin : (Euc k × Euc (n - k)) →ₗ[ℂ] Euc n :=
    (R_sub.subtype.comp e₁.toLinearMap).coprod (C_cod.subtype.comp e₃.toLinearMap)
  have hB_inj : Function.Injective B_lin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨u, w⟩ huw
    change (e₁ u : Euc n) + (e₃ w : Euc n) = 0 at huw
    have hmem : (e₁ u : Euc n) ∈ R_sub ⊓ C_cod :=
      ⟨(e₁ u).2, eq_neg_of_add_eq_zero_left huw ▸ C_cod.neg_mem (e₃ w).2⟩
    rw [hC_cod.inf_eq_bot, Submodule.mem_bot] at hmem
    have hu0 : u = 0 := e₁.injective (Subtype.ext (by simpa using hmem))
    subst hu0
    simp only [map_zero, Submodule.coe_zero, zero_add] at huw
    have hw0 : w = 0 := e₃.injective (Subtype.ext (by simpa using huw))
    subst hw0; rfl
  obtain ⟨B, hB_apply⟩ := linearEquiv_of_injective_prod (by omega : k + (n - k) = n) B_lin hB_inj
  have hBLA : ∀ x : Euc k × Euc (n - k), B.symm (L (A x)) = (x.1, 0) := by
    rintro ⟨u, v⟩
    apply B.injective
    rw [B.apply_symm_apply, hA_apply, hB_apply]
    change L.toLinearMap (s_sec (e₁ u) + (e₂ v : Euc n)) = (e₁ u : Euc n) + (e₃ 0 : Euc n)
    have hLu : L.toLinearMap (s_sec (e₁ u)) = (e₁ u : Euc n) :=
      congrArg Subtype.val (LinearMap.congr_fun hs_sec (e₁ u))
    rw [map_add, hLu, (e₂ v).2, map_zero, Submodule.coe_zero, add_zero]
  let W : Set (Euc k × Euc (n - k)) := (fun x ↦ p + A x) ⁻¹' U
  have hW_open : IsOpen W := hU.preimage (continuous_const.add A.continuous)
  have h0_W : (0 : Euc k × Euc (n - k)) ∈ W := by simp [W, hp]
  let g : Euc k × Euc (n - k) → Euc k × Euc (n - k) := fun x ↦ B.symm (f (p + A x) - f p)
  have hg_ana : AnalyticOnNhd ℂ g W := by
    have hf_ana := hf.analyticOnNhd_of_finiteDimensional hU
    intro x hx
    have h1 : AnalyticAt ℂ (fun y ↦ p + A y) x :=
      analyticAt_const.add (A.toContinuousLinearMap.analyticAt x)
    have h2 : AnalyticAt ℂ (fun y ↦ f (p + A y) - f p) x :=
      ((hf_ana (p + A x) hx).comp_of_eq h1 rfl).sub analyticAt_const
    exact (B.symm.toContinuousLinearMap.analyticAt _).comp_of_eq h2 rfl
  have hg_inj : Set.InjOn g W := fun x₁ hx₁ x₂ hx₂ heq ↦
    A.injective (add_left_cancel (hinj hx₁ hx₂ (sub_left_injective (B.symm.injective heq))))
  have hg0 : g 0 = 0 := by simp [g]
  have hg_fderiv0 : HasFDerivAt g ((ContinuousLinearMap.fst ℂ (Euc k) (Euc (n - k))).prod 0) 0 := by
    have h1 : HasFDerivAt (fun x ↦ p + A x) A.toContinuousLinearMap 0 := A.hasFDerivAt.const_add p
    have h2 : HasFDerivAt f L (p + A 0) := by
      simpa [L] using (hf.differentiableAt (hU.mem_nhds hp)).hasFDerivAt
    have h3 : HasFDerivAt (fun y ↦ B.symm (y - f p)) B.symm.toContinuousLinearMap (f (p + A 0)) :=
      B.symm.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const (f p))
    refine (h3.comp 0 (h2.comp 0 h1)).congr_fderiv (ContinuousLinearMap.ext fun x ↦ ?_)
    simp [hBLA x]
  let Ψ : Euc k × Euc (n - k) → Euc k × Euc (n - k) := fun x ↦ ((g x).1, x.2)
  have hΨ_ana : AnalyticAt ℂ Ψ (0 : Euc k × Euc (n - k)) := by
    have hfst : AnalyticAt ℂ (fun x ↦ (g x).1) (0 : Euc k × Euc (n - k)) :=
      ((ContinuousLinearMap.fst ℂ (Euc k) (Euc (n - k))).analyticAt (g 0)).comp_of_eq
        (hg_ana 0 h0_W) rfl
    have hsnd : AnalyticAt ℂ (fun x : Euc k × Euc (n - k) ↦ x.2) (0 : Euc k × Euc (n - k)) :=
      (ContinuousLinearMap.snd ℂ (Euc k) (Euc (n - k))).analyticAt (0 : Euc k × Euc (n - k))
    exact hfst.prod hsnd
  have hΨ_fderiv0 : fderiv ℂ Ψ 0 =
      (ContinuousLinearEquiv.refl ℂ (Euc k × Euc (n - k))).toContinuousLinearMap := by
    have hd : HasFDerivAt Ψ (ContinuousLinearMap.id ℂ _) 0 :=
      (((ContinuousLinearMap.fst ℂ _ _).hasFDerivAt.comp 0 hg_fderiv0).prodMk
        (ContinuousLinearMap.snd ℂ _ _).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp)
    exact hd.fderiv
  obtain ⟨Θ, hΘ_coe, h0_src, hΘ_sub, -, hΘ_symm_ana⟩ :=
    hΨ_ana.exists_openPartialHomeomorph hΨ_fderiv0 (hW_open.mem_nhds h0_W)
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ, hg0]
  have h0_tgt : (0 : Euc k × Euc (n - k)) ∈ Θ.target := by
    have := Θ.map_source h0_src; rwa [hΘ_coe, hΨ0] at this
  let V₂ : Set (Euc (n - k)) := (fun w ↦ ((0 : Euc k), w)) ⁻¹' Θ.target
  have hV₂_open : IsOpen V₂ := Θ.open_target.preimage (continuous_const.prodMk continuous_id)
  have h0_V₂ : (0 : Euc (n - k)) ∈ V₂ := h0_tgt
  let γ : Euc (n - k) → Euc k × Euc (n - k) := fun w ↦ Θ.symm (0, w)
  have hγ0 : γ 0 = 0 := by
    change Θ.symm 0 = 0
    have hΘ0 : Θ 0 = 0 := by rw [hΘ_coe, hΨ0]
    simpa [hΘ0] using Θ.left_inv h0_src
  have hγ_ana : AnalyticOnNhd ℂ γ V₂ := fun w hw ↦
    (hΘ_symm_ana (0, w) hw).comp_of_eq (AnalyticAt.prod analyticAt_const analyticAt_id) rfl
  have hγ_W : MapsTo γ V₂ W := fun w hw ↦ hΘ_sub (Θ.map_target hw)
  have hγ_spec : ∀ w ∈ V₂, (g (γ w)).1 = 0 ∧ (γ w).2 = w := by
    intro w hw
    have hright : Ψ (γ w) = (0, w) := by rw [← hΘ_coe]; exact Θ.right_inv hw
    exact ⟨congrArg Prod.fst hright, congrArg Prod.snd hright⟩
  let h_red : Euc (n - k) → Euc (n - k) :=
    ⇑(ContinuousLinearMap.snd ℂ (Euc k) (Euc (n - k))) ∘ g ∘ γ
  have hh_ana : AnalyticOnNhd ℂ h_red V₂ := fun w hw ↦
    ((ContinuousLinearMap.snd ℂ (Euc k) (Euc (n - k))).analyticAt ((g ∘ γ) w)).comp_of_eq
      ((hg_ana (γ w) (hγ_W hw)).comp_of_eq (hγ_ana w hw) rfl) rfl
  have hh_inj : Set.InjOn h_red V₂ := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hg_eq : g (γ w₁) = g (γ w₂) :=
      Prod.ext ((hγ_spec w₁ hw₁).1.trans (hγ_spec w₂ hw₂).1.symm) heq
    have hγ_eq : γ w₁ = γ w₂ := hg_inj (hγ_W hw₁) (hγ_W hw₂) hg_eq
    rw [← (hγ_spec w₁ hw₁).2, hγ_eq, (hγ_spec w₂ hw₂).2]
  have hdet_red_ne : LinearMap.det (fderiv ℂ h_red 0).toLinearMap ≠ 0 :=
    ih (n - k) (by omega) hV₂_open hh_ana.differentiableOn hh_inj h0_V₂
  have hfderiv_red_zero : fderiv ℂ h_red 0 = 0 := by
    have hγ_diff : HasFDerivAt γ (fderiv ℂ γ 0) 0 := (hγ_ana 0 h0_V₂).differentiableAt.hasFDerivAt
    have hg_at0 : HasFDerivAt g
        ((ContinuousLinearMap.fst ℂ (Euc k) (Euc (n - k))).prod 0) (γ 0) := by rwa [hγ0]
    have hh_has : HasFDerivAt h_red _ 0 :=
      (ContinuousLinearMap.snd ℂ (Euc k) (Euc (n - k))).hasFDerivAt.comp 0
        (hg_at0.comp 0 hγ_diff)
    rw [hh_has.fderiv]
    exact ContinuousLinearMap.ext fun _ ↦ by simp
  rw [hfderiv_red_zero] at hdet_red_ne
  have hv_ne : (EuclideanSpace.single ⟨0, by omega⟩ 1 : Euc (n - k)) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : Euc (n - k) ↦ x.ofLp ⟨0, by omega⟩) h0
    simp at this
  exact hdet_red_ne <| det_eq_zero_of_ker_ne_bot fun hbot ↦
    hv_ne ((Submodule.eq_bot_iff _).mp hbot _ (by simp))

private noncomputable def dirDeriv {n : ℕ} (v : Euc n) (g : Euc n → ℂ) (z : Euc n) : ℂ :=
  fderiv ℂ g z v

private lemma analyticOnNhd_iterate_dirDeriv {n : ℕ} (v : Euc n) {B : Set (Euc n)} :
    ∀ (m : ℕ) {g : Euc n → ℂ}, AnalyticOnNhd ℂ g B → AnalyticOnNhd ℂ ((dirDeriv v)^[m] g) B
  | 0, _, hg => hg
  | m + 1, _, hg => by
    rw [Function.iterate_succ_apply]
    exact analyticOnNhd_iterate_dirDeriv v m
      (((ContinuousLinearMap.apply ℂ ℂ v).analyticOnNhd Set.univ).comp hg.fderiv (mapsTo_univ _ _))

private lemma iteratedDeriv_slice_eq_iterate_dirDeriv {n : ℕ} (v : Euc n)
    {B : Set (Euc n)} (hB : IsOpen B) :
    ∀ (m : ℕ) {g : Euc n → ℂ}, AnalyticOnNhd ℂ g B → ∀ {z : Euc n}, z ∈ B →
      iteratedDeriv m (fun t : ℂ ↦ g (z + t • v)) 0 = ((dirDeriv v)^[m] g) z
  | 0, _, _, _, _ => by simp
  | m + 1, g, hg, z, hz => by
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hmem0 : (fun t : ℂ ↦ z + t • v) ⁻¹' B ∈ 𝓝 (0 : ℂ) :=
      (hB.preimage (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds
        (by simpa using hz)
    have hev : deriv (fun t : ℂ ↦ g (z + t • v)) =ᶠ[𝓝 0]
        fun t : ℂ ↦ dirDeriv v g (z + t • v) := by
      filter_upwards [hmem0] with t ht
      have hline : HasDerivAt (fun s : ℂ ↦ z + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add z
      exact ((hg (z + t • v) ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t hline).deriv
    rw [Filter.EventuallyEq.iteratedDeriv_eq m hev]
    exact iteratedDeriv_slice_eq_iterate_dirDeriv v hB m
      (((ContinuousLinearMap.apply ℂ ℂ v).analyticOnNhd Set.univ).comp hg.fderiv (mapsTo_univ _ _))
      hz

private lemma exists_iteratedDeriv_ne_zero_of_differentiableOn_ball {R : ℝ} {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball 0 R)) (h0 : φ 0 = 0)
    {t₁ : ℂ} (ht₁ : t₁ ∈ ball (0 : ℂ) R) (hne : φ t₁ ≠ 0) :
    ∃ m : ℕ, 1 ≤ m ∧ iteratedDeriv m φ 0 ≠ 0 := by
  by_contra hall
  push Not at hall
  have hall0 : ∀ m : ℕ, iteratedDeriv m φ 0 = 0 := fun m ↦ by
    rcases m with _ | m
    · simpa using h0
    · exact hall (m + 1) (Nat.succ_pos m)
  have htaylor := Complex.taylorSeries_eq_on_ball' ht₁ hφ
  simp only [hall0, mul_zero, zero_mul, tsum_zero] at htaylor
  exact hne htaylor.symm

private lemma tendstoLocallyUniformlyOn_slice_nhds {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E]
    {δ r : ℝ} (hδ : 0 < δ) {F : E × ℂ → ℂ}
    (hcont : ContinuousOn F (ball (0 : E) δ ×ˢ ball (0 : ℂ) r)) :
    TendstoLocallyUniformlyOn (fun x t ↦ F (x, t)) (fun t ↦ F (0, t))
      (𝓝 (0 : E)) (ball (0 : ℂ) r) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hK_sub hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let C_x : Set E := closedBall 0 (δ / 2)
  have hCx_sub : C_x ⊆ ball 0 δ := closedBall_subset_ball (half_lt_self hδ)
  have huc : UniformContinuousOn F (C_x ×ˢ K) :=
    ((isCompact_closedBall (0 : E) (δ / 2)).prod hK).uniformContinuousOn_of_continuous
      (hcont.mono (prod_mono hCx_sub hK_sub))
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [ball_mem_nhds (0 : E) (lt_min (half_pos hδ) hη)] with x hx t ht
  have hx_C : x ∈ C_x := mem_closedBall.mpr ((mem_ball.mp hx).le.trans (min_le_left _ _))
  refine hη_uc (0, t) ⟨mem_closedBall_self (half_pos hδ).le, ht⟩ (x, t) ⟨hx_C, ht⟩ ?_
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
  exact (mem_ball.mp hx).trans_le (min_le_right _ _)

private lemma det_fderiv_ne_zero_aux :
    ∀ (n : ℕ) (U : Set (Euc n)) (f : Euc n → Euc n),
      IsOpen U → DifferentiableOn ℂ f U → Set.InjOn f U →
      ∀ (z : Euc n), z ∈ U → LinearMap.det (fderiv ℂ f z).toLinearMap ≠ 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ih' : ∀ m < n, ∀ {V : Set (Euc m)} {g : Euc m → Euc m},
        IsOpen V → DifferentiableOn ℂ g V → Set.InjOn g V →
        ∀ {w}, w ∈ V → LinearMap.det (fderiv ℂ g w).toLinearMap ≠ 0 :=
      fun m hm {V} {g} hV hg hginj {w} hw ↦ ih m hm V g hV hg hginj w hw
    match n with
    | 0 =>
      intro _ f _ _ _ z _
      rw [Subsingleton.elim (fderiv ℂ f z).toLinearMap LinearMap.id, LinearMap.det_id]
      exact one_ne_zero
    | 1 =>
      intro U f hU hf hinj z hz
      exact det_fderiv_ne_zero_dim_one hU hf hinj hz
    | m + 2 =>
      set d := m + 2
      intro U f hU hf hinj z hz
      let J : Euc d → ℂ := fun w ↦ LinearMap.det (fderiv ℂ f w).toLinearMap
      by_contra hJz
      change J z = 0 at hJz
      obtain ⟨R, hR, hB_sub⟩ := Metric.isOpen_iff.mp hU z hz
      let B : Set (Euc d) := ball z R
      have hJ_ana : AnalyticOnNhd ℂ J B := (analyticOnNhd_jacobianDet hU hf).mono hB_sub
      have hvanish_fderiv : ∀ p ∈ B, J p = 0 → fderiv ℂ f p = 0 := fun p hp hJp ↦
        fderiv_eq_zero_of_det_eq_zero ih' hU hf hinj (hB_sub hp) hJp
      have hJ_not_zero : ∃ z₁ ∈ B, J z₁ ≠ 0 := by
        by_contra hall_zero
        push Not at hall_zero
        obtain ⟨w₁, hw₁, w₂, hw₂, hw_ne⟩ := exists_two_distinct_mem_ball (by omega : 1 ≤ d) z hR
        have hconst := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z R).isPreconnected
          (hf.mono hB_sub) (fun {p} hp ↦ hvanish_fderiv p hp (hall_zero p hp)) hw₁ hw₂
        exact hw_ne (hinj (hB_sub hw₁) (hB_sub hw₂) hconst)
      obtain ⟨z₁, hz₁_B, hJz₁⟩ := hJ_not_zero
      let v₀ : Euc d := z₁ - z
      have hv₀_ne : v₀ ≠ 0 := sub_ne_zero.mpr fun heq ↦ hJz₁ (heq ▸ hJz)
      have hr₁_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
      have hr₁_lt : ‖v₀‖ < R := by simpa [B, v₀, mem_ball, dist_eq_norm] using hz₁_B
      have hline_maps : MapsTo (fun t : ℂ ↦ z + t • v₀) (ball 0 (R / ‖v₀‖)) B := fun t ht ↦ by
        rw [mem_ball_zero_iff, lt_div_iff₀ hr₁_pos] at ht
        rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      have h1_ball : (1 : ℂ) ∈ ball 0 (R / ‖v₀‖) := by
        rwa [mem_ball_zero_iff, norm_one, one_lt_div hr₁_pos]
      obtain ⟨m₀, hm₀_ge, hm₀_ne⟩ := exists_iteratedDeriv_ne_zero_of_differentiableOn_ball
        (hJ_ana.differentiableOn.comp
          ((differentiable_id.smul_const v₀).const_add z).differentiableOn hline_maps)
        (by simpa using hJz) h1_ball (by simpa [v₀] using hJz₁)
      let P_ord (k : ℕ) : Prop :=
        1 ≤ k ∧ ∃ q ∈ B, J q = 0 ∧ iteratedDeriv k (fun t : ℂ ↦ J (q + t • v₀)) 0 ≠ 0
      have hex_ord : ∃ k, P_ord k := ⟨m₀, hm₀_ge, z, mem_ball_self hR, hJz, hm₀_ne⟩
      let μ : ℕ := Nat.find hex_ord
      obtain ⟨hμ_ge, qstar, hqstar_B, hJqstar, hμ_ne⟩ := Nat.find_spec hex_ord
      have hmin_zero : ∀ q ∈ B, J q = 0 → ∀ k < μ,
          iteratedDeriv k (fun t : ℂ ↦ J (q + t • v₀)) 0 = 0 := by
        intro q hqB hJq k hk_lt
        rcases k with _ | k
        · simpa using hJq
        · by_contra hk_ne
          exact Nat.find_min hex_ord hk_lt ⟨Nat.succ_pos k, q, hqB, hJq, hk_ne⟩
      let H : Euc d → ℂ := (dirDeriv v₀)^[μ - 1] J
      have hH_ana : AnalyticOnNhd ℂ H B := analyticOnNhd_iterate_dirDeriv v₀ (μ - 1) hJ_ana
      have hH_of_J : ∀ q ∈ B, J q = 0 → H q = 0 := fun q hqB hJq ↦ by
        dsimp only [H]
        rw [← iteratedDeriv_slice_eq_iterate_dirDeriv v₀ isOpen_ball (μ - 1) hJ_ana hqB]
        exact hmin_zero q hqB hJq (μ - 1) (by omega)
      have hHqstar : H qstar = 0 := hH_of_J qstar hqstar_B hJqstar
      have hH_deriv_ne : deriv (fun t : ℂ ↦ H (qstar + t • v₀)) 0 ≠ 0 := by
        rw [← iteratedDeriv_one,
          iteratedDeriv_slice_eq_iterate_dirDeriv v₀ isOpen_ball 1 hH_ana hqstar_B]
        have hiter : ((dirDeriv v₀)^[1] H) qstar = ((dirDeriv v₀)^[μ] J) qstar := by
          dsimp only [H]
          rw [Function.iterate_one, ← Function.iterate_succ_apply' (dirDeriv v₀) (μ - 1) J,
            show (μ - 1).succ = μ by omega]
        rw [hiter, ← iteratedDeriv_slice_eq_iterate_dirDeriv v₀ isOpen_ball μ hJ_ana hqstar_B]
        exact hμ_ne
      let L_v₀ : Submodule ℂ (Euc d) := Submodule.span ℂ {v₀}
      obtain ⟨W_sub, hW_compl⟩ := Submodule.exists_isCompl L_v₀
      have hW_dim : Module.finrank ℂ W_sub = d - 1 := by
        have hc := Submodule.finrank_add_eq_of_isCompl hW_compl
        rw [finrank_span_singleton hv₀_ne, finrank_euclideanSpace, Fintype.card_fin] at hc
        omega
      let e' : Euc (d - 1) ≃L[ℂ] W_sub :=
        (LinearEquiv.ofFinrankEq (Euc (d - 1)) W_sub (by simp [hW_dim])).toContinuousLinearEquiv
      let A_coord : (Euc (d - 1) × ℂ) →L[ℂ] Euc d :=
        (W_sub.subtypeL.comp e'.toContinuousLinearMap).coprod
          (ContinuousLinearMap.toSpanSingleton ℂ v₀)
      let Ψ_coord : Euc (d - 1) × ℂ → Euc d := fun x ↦ qstar + A_coord x
      have hΨ_coord_apply : ∀ z' t, Ψ_coord (z', t) = qstar + (e' z' : Euc d) + t • v₀ :=
        fun z' t ↦ by simp [Ψ_coord, A_coord, add_assoc]
      have hΨ_coord_zero : Ψ_coord (0, 0) = qstar := by rw [hΨ_coord_apply]; simp
      have hΨ_fst_inj : ∀ {z₁' z₂' : Euc (d - 1)} {t₁ t₂ : ℂ},
          Ψ_coord (z₁', t₁) = Ψ_coord (z₂', t₂) → z₁' = z₂' := by
        intro z₁' z₂' t₁ t₂ heq
        have hsub : (e' (z₁' - z₂') : Euc d) = (t₂ - t₁) • v₀ := by
          have h1 : (e' z₁' : Euc d) + t₁ • v₀ = (e' z₂' : Euc d) + t₂ • v₀ :=
            add_left_cancel (by simpa only [hΨ_coord_apply, add_assoc] using heq)
          rw [map_sub, Submodule.coe_sub, sub_eq_iff_eq_add, eq_sub_of_add_eq h1, sub_smul]
          abel
        have hmem : (e' (z₁' - z₂') : Euc d) ∈ W_sub ⊓ L_v₀ :=
          ⟨(e' (z₁' - z₂')).2, hsub ▸ Submodule.smul_mem L_v₀ (t₂ - t₁)
            (Submodule.subset_span (mem_singleton v₀))⟩
        rw [hW_compl.symm.inf_eq_bot, Submodule.mem_bot] at hmem
        exact sub_eq_zero.mp (e'.injective (Subtype.ext (by simpa using hmem)))
      let H_tilde : Euc (d - 1) × ℂ → ℂ := H ∘ Ψ_coord
      have hH_tilde_ana : AnalyticAt ℂ H_tilde (0, 0) :=
        (hH_ana qstar hqstar_B).comp_of_eq
          (analyticAt_const.add (A_coord.analyticAt (0, 0))) hΨ_coord_zero
      have hH_tilde_zero : H_tilde (0, 0) = 0 := by simp [H_tilde, hΨ_coord_zero, hHqstar]
      have hH_tilde_deriv : deriv (fun t : ℂ ↦ H_tilde (0, t)) 0 ≠ 0 := by
        have hfun : (fun t : ℂ ↦ H_tilde (0, t)) = fun t : ℂ ↦ H (qstar + t • v₀) := by
          ext t; simp [H_tilde, hΨ_coord_apply]
        rwa [hfun]
      obtain ⟨φ, hφ_ana, _, -, hev_iff⟩ :=
        hH_tilde_ana.exists_analyticAt_eventually_eq_zero_iff hH_tilde_zero hH_tilde_deriv
      have hΨ_cont : Continuous Ψ_coord := continuous_const.add A_coord.continuous
      have hB_pre : Ψ_coord ⁻¹' B ∈ 𝓝 ((0 : Euc (d - 1)), (0 : ℂ)) :=
        (isOpen_ball.preimage hΨ_cont).mem_nhds
          (by rw [Set.mem_preimage, hΨ_coord_zero]; exact hqstar_B)
      obtain ⟨ρ, hρ, hρ_spec⟩ := Metric.eventually_nhds_iff.mp (Filter.inter_mem hB_pre hev_iff)
      have hprod_ball : ∀ {z' : Euc (d - 1)} {t : ℂ},
          z' ∈ ball 0 ρ → t ∈ ball 0 ρ → dist (z', t) (0, 0) < ρ := fun hz' ht ↦ by
        rw [Prod.dist_eq]; exact max_lt (by simpa using hz') (by simpa using ht)
      let J_tilde : Euc (d - 1) × ℂ → ℂ := J ∘ Ψ_coord
      have hJ_tilde_cont : ContinuousOn J_tilde (ball (0 : Euc (d - 1)) ρ ×ˢ ball (0 : ℂ) ρ) :=
        hJ_ana.continuousOn.comp (continuous_const.add A_coord.continuous).continuousOn
          fun x hx ↦ (hρ_spec (hprod_ball hx.1 hx.2)).1
      have hJ_slice_diff : ∀ᶠ z' in 𝓝 (0 : Euc (d - 1)),
          DifferentiableOn ℂ (fun t : ℂ ↦ J_tilde (z', t)) (ball 0 ρ) := by
        filter_upwards [ball_mem_nhds 0 hρ] with z' hz'
        exact hJ_ana.differentiableOn.comp
          (((A_coord.differentiable.comp
            ((differentiable_const z').prodMk differentiable_id)).const_add qstar).differentiableOn)
          fun t ht ↦ (hρ_spec (hprod_ball hz' ht)).1
      have hJ0_nc : ¬ ∀ t ∈ ball (0 : ℂ) ρ, J_tilde (0, t) = 0 := by
        intro hall_t
        have hev_t : (fun t : ℂ ↦ J (qstar + t • v₀)) =ᶠ[𝓝 0] 0 := by
          filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with t ht
          simpa [J_tilde, hΨ_coord_apply] using hall_t t ht
        exact hμ_ne (by rw [Filter.EventuallyEq.iteratedDeriv_eq μ hev_t]; simp)
      have hev_hurwitz := Complex.hurwitz_eventually_exists_eq_zero isOpen_ball
        (convex_ball (0 : ℂ) ρ).isPreconnected hJ_slice_diff
        (tendstoLocallyUniformlyOn_slice_nhds hρ hJ_tilde_cont)
        (mem_ball_self hρ) (by simp [J_tilde, hΨ_coord_zero, hJqstar]) hJ0_nc hρ
      have hev_all : ∀ᶠ z' in 𝓝 (0 : Euc (d - 1)),
          AnalyticAt ℂ φ z' ∧ Ψ_coord (z', φ z') ∈ B ∧ J (Ψ_coord (z', φ z')) = 0 := by
        filter_upwards [ball_mem_nhds 0 hρ, hφ_ana.eventually_analyticAt, hev_hurwitz]
          with z' hz' hφz' ⟨t₀, ⟨ht₀_ball, _⟩, hJt₀⟩
        have hpt := hρ_spec (hprod_ball hz' ht₀_ball)
        have hφ_eq : φ z' = t₀ := hpt.2.mp (hH_of_J _ hpt.1 hJt₀)
        exact hφ_eq ▸ ⟨hφz', hpt.1, hJt₀⟩
      obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp hev_all
      let B' : Set (Euc (d - 1)) := ball 0 δ
      let Φ : Euc (d - 1) → Euc d := fun z' ↦ Ψ_coord (z', φ z')
      have hΦ_diff : DifferentiableOn ℂ Φ B' := fun z' hz' ↦
        ((A_coord.differentiableAt.comp z'
          (differentiableAt_id.prodMk
            (hδ_spec (by simpa [B'] using hz')).1.differentiableAt)).const_add
          qstar).differentiableWithinAt
      have hΦ_maps : MapsTo Φ B' B := fun z' hz' ↦ (hδ_spec (by simpa [B'] using hz')).2.1
      have hfΦ_fderiv_zero : ∀ z' ∈ B', fderiv ℂ (f ∘ Φ) z' = 0 := by
        intro z' hz'
        have hdf0 := hvanish_fderiv (Φ z') (hΦ_maps hz') (hδ_spec (by simpa [B'] using hz')).2.2
        have hf_at := hf.differentiableAt (hU.mem_nhds (hB_sub (hΦ_maps hz')))
        have hΦ_at := hΦ_diff.differentiableAt (isOpen_ball.mem_nhds hz')
        rw [(hf_at.hasFDerivAt.comp z' hΦ_at.hasFDerivAt).fderiv, hdf0,
          ContinuousLinearMap.zero_comp]
      obtain ⟨z₁', hz₁', z₂', hz₂', hz'_ne⟩ :=
        exists_two_distinct_mem_ball (by omega : 1 ≤ d - 1) 0 hδ
      have hconst := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball 0 δ).isPreconnected
        (hf.comp hΦ_diff (hΦ_maps.mono_right hB_sub))
        (fun {z'} hz' ↦ hfΦ_fderiv_zero z' hz') hz₁' hz₂'
      exact hz'_ne (hΨ_fst_inj (hinj (hB_sub (hΦ_maps hz₁')) (hB_sub (hΦ_maps hz₂')) hconst))

/-- **Osgood's Jacobian Theorem**: if `f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)` is
complex differentiable and injective on an open set `U`, then its complex Fréchet derivative at
every point `z ∈ U` has nonvanishing determinant. -/
theorem det_fderiv_ne_zero_of_injOn {n : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : Set.InjOn f U)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) :
    LinearMap.det (fderiv ℂ f z).toLinearMap ≠ 0 :=
  det_fderiv_ne_zero_aux n U f hU hf hinj z hz

/-- Upgrade `fderiv ℂ f z` of an injective holomorphic map on an open set `U` at `z ∈ U` to a
continuous `ℂ`-linear equivalence `EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n)`. -/
noncomputable def fderivEquivOfInjOn {n : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : Set.InjOn f U)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) :
    EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
  clmEquivOfDetNeZero (fderiv ℂ f z) (det_fderiv_ne_zero_of_injOn hU hf hinj hz)

/-- Pointwise evaluation of `fderivEquivOfInjOn` agrees with `fderiv ℂ f z`. -/
@[simp, grind =]
theorem fderivEquivOfInjOn_apply {n : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : Set.InjOn f U)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) (v : EuclideanSpace ℂ (Fin n)) :
    fderivEquivOfInjOn hU hf hinj hz v = fderiv ℂ f z v := by
  rw [fderivEquivOfInjOn, clmEquivOfDetNeZero]
  rfl

/-- Coercion of `fderivEquivOfInjOn` to a continuous `ℂ`-linear map is `fderiv ℂ f z`. -/
@[simp]
theorem coe_fderivEquivOfInjOn {n : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : Set.InjOn f U)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ U) :
    (fderivEquivOfInjOn hU hf hinj hz :
      EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) = fderiv ℂ f z := by
  ext v
  simp

/-- An injective holomorphic map `f` on an open subset `U ⊆ EuclideanSpace ℂ (Fin n)` has open
image `f '' U`. -/
theorem isOpen_image_of_injOn {n : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : Set.InjOn f U) :
    IsOpen (f '' U) :=
  IsOpen.image_of_continuousOn_of_injOn
    (E := EuclideanSpace ℂ (Fin n)) (F := EuclideanSpace ℂ (Fin n)) hU hf.continuousOn hinj rfl

/-- **Osgood's Biholomorphism Theorem**: every injective complex-differentiable map on an open
subset `U ⊆ EuclideanSpace ℂ (Fin n)` is biholomorphic onto its image `f '' U`. -/
theorem isBiholomorphicOn_of_injOn {n : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : Set.InjOn f U) :
    Complex.IsBiholomorphicOn f U (f '' U) := by
  let g : Euc n → Euc n := Function.invFunOn f U
  have hleft : LeftInvOn g f U := hinj.leftInvOn_invFunOn
  have hright : RightInvOn g f (f '' U) := fun _ hw ↦ Function.invFunOn_eq hw
  have hg_diff : DifferentiableOn ℂ g (f '' U) := by
    rintro _ ⟨z, hz, rfl⟩
    have hf_ana : AnalyticAt ℂ f z := (hf.analyticOnNhd_of_finiteDimensional hU) z hz
    obtain ⟨Θ, hΘ_coe, hz_src, hΘ_sub, -, hΘ_symm_ana⟩ :=
      hf_ana.exists_openPartialHomeomorph (coe_fderivEquivOfInjOn hU hf hinj hz).symm
        (hU.mem_nhds hz)
    have hfz_tgt : f z ∈ Θ.target := by have := Θ.map_source hz_src; rwa [hΘ_coe] at this
    have hev : g =ᶠ[𝓝 (f z)] Θ.symm := by
      filter_upwards [Θ.open_target.mem_nhds hfz_tgt] with y hy
      have hy_src : Θ.symm y ∈ U := hΘ_sub (Θ.map_target hy)
      have hfy : f (Θ.symm y) = y := by rw [← hΘ_coe]; exact Θ.right_inv hy
      exact (congrArg g hfy.symm).trans (hleft hy_src)
    exact ((hΘ_symm_ana (f z) hfz_tgt).differentiableAt.congr_of_eventuallyEq
      hev).differentiableWithinAt
  exact Complex.isBiholomorphicOn_iff.mpr ⟨hf, hinj.bijOn_image, g, hg_diff, hleft, hright⟩

/-- Global holomorphic automorphisms of `EuclideanSpace ℂ (Fin n)` are precisely the bijective
entire maps. -/
theorem isBiholomorphicOn_univ_iff_differentiable_and_bijective {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} :
    Complex.IsBiholomorphicOn f Set.univ Set.univ ↔
      Differentiable ℂ f ∧ Function.Bijective f := by
  constructor
  · intro h
    obtain ⟨hf, hbij, -⟩ := Complex.isBiholomorphicOn_iff.mp h
    exact ⟨differentiableOn_univ.mp hf, bijOn_univ.mp hbij⟩
  · rintro ⟨hf, hbij⟩
    have himg : f '' Set.univ = Set.univ := by rw [image_univ, hbij.surjective.range_eq]
    conv_rhs => rw [← himg]
    exact isBiholomorphicOn_of_injOn isOpen_univ hf.differentiableOn hbij.injective.injOn

end Osgood

/-! ### Section 2: Quantitative Local Covering and Persistence of Univalence -/

section QuantitativeAndPersistence

private abbrev Euc' (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- **Quadratic remainder bound for normalized holomorphic maps**: if `g` is holomorphic on
`Metric.ball 0 R` (`0 < r < R`) with `g 0 = 0`, `fderiv ℂ g 0 = id`, and `‖g w‖ ≤ M` on
`Metric.closedBall 0 r`, then `‖g w - w‖ ≤ 4 * (M + r) / r ^ 2 * ‖w‖ ^ 2` on
`Metric.closedBall 0 (r / 2)`. -/
theorem norm_sub_id_le_mul_sq_of_norm_le {n : ℕ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R)
    {g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hg0 : g 0 = 0)
    (hgd0 : fderiv ℂ g 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)))
    (hM : ∀ w ∈ Metric.closedBall 0 r, ‖g w‖ ≤ M) :
    ∀ w ∈ Metric.closedBall 0 (r / 2), ‖g w - w‖ ≤ 4 * (M + r) / r ^ 2 * ‖w‖ ^ 2 := by
  have hM0 : 0 ≤ M := by
    have h0 := hM 0 (mem_closedBall_self hr.le); rwa [hg0, norm_zero] at h0
  intro w hw
  by_cases hw0 : w = 0
  · simp [hw0, hg0]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hw_le_r : ‖w‖ ≤ r := (mem_closedBall_zero_iff.mp hw).trans (half_le_self hr.le)
  let u : EuclideanSpace ℂ (Fin n) := ((‖w‖ : ℂ)⁻¹) • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw_pos,
      inv_mul_cancel₀ hw_pos.ne']
  let φ : ℂ → EuclideanSpace ℂ (Fin n) := fun ζ ↦ g (ζ • u) - ζ • u
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) R) := by
    have hmaps : MapsTo (fun ζ : ℂ ↦ ζ • u) (ball (0 : ℂ) R) (ball 0 R) := fun ζ hζ ↦ by
      rw [mem_ball_zero_iff, norm_smul, hu_norm, mul_one]; exact mem_ball_zero_iff.mp hζ
    exact (hg.comp (differentiable_id.smul_const u).differentiableOn hmaps).sub
      (differentiable_id.smul_const u).differentiableOn
  have hφ_ana : AnalyticOnNhd ℂ φ (closedBall (0 : ℂ) r) :=
    (hφ_diff.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball hrR)
  have hφ0 : φ 0 = 0 := by simp [φ, hg0]
  have hφ_deriv0 : deriv φ 0 = 0 := by
    have hg_at0 : HasFDerivAt g (ContinuousLinearMap.id ℂ _) ((0 : ℂ) • u) := by
      rw [zero_smul]
      exact hgd0 ▸
        (hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self (hr.trans hrR)))).hasFDerivAt
    have hline : HasDerivAt (fun ζ : ℂ ↦ ζ • u) u (0 : ℂ) := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const u
    have hcomp : HasDerivAt (fun ζ : ℂ ↦ g (ζ • u)) u (0 : ℂ) := by
      simpa only [Function.comp_def, ContinuousLinearMap.id_apply] using
        HasFDerivAt.comp_hasDerivAt (0 : ℂ) hg_at0 hline
    exact (hcomp.sub hline).deriv.trans (sub_self u)
  have hord : (2 : ℕ∞) ≤ analyticOrderAt φ 0 := by
    have hφ0_ana : AnalyticAt ℂ φ 0 := hφ_ana 0 (mem_closedBall_self hr.le)
    have hne0 : analyticOrderAt φ 0 ≠ 0 := hφ0_ana.analyticOrderAt_ne_zero.mpr hφ0
    have hne1 : analyticOrderAt φ 0 ≠ 1 := fun h1 ↦
      ((hφ0_ana.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero).mp
        (by simpa [hφ0] using h1)) hφ_deriv0
    by_cases htop : analyticOrderAt φ 0 = ⊤
    · simp [htop]
    · lift analyticOrderAt φ 0 to ℕ using htop with k
      have hk0 : k ≠ 0 := by rintro rfl; exact hne0 rfl
      have hk1 : k ≠ 1 := by rintro rfl; exact hne1 rfl
      exact_mod_cast (show 2 ≤ k by omega)
  have hbound_sph : ∀ ζ ∈ sphere (0 : ℂ) r, ‖φ ζ‖ ≤ M + r := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = r := mem_sphere_zero_iff_norm.mp hζ
    have hζu : ζ • u ∈ closedBall 0 r := by
      rw [mem_closedBall_zero_iff, norm_smul, hζ_norm, hu_norm, mul_one]
    calc ‖φ ζ‖ ≤ ‖g (ζ • u)‖ + ‖ζ • u‖ := norm_sub_le _ _
      _ ≤ M + r := add_le_add (hM _ hζu) (by rw [norm_smul, hζ_norm, hu_norm, mul_one])
  have hschwarz := TauCeti.norm_le_mul_prod_div_pow (c := 0) (T := r) (M := M + r)
    (s := ({0} : Finset ℂ)) (k := fun _ ↦ 2) hφ_ana
    (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact hord)
    (fun x hx ↦ by rw [Finset.mem_coe, Finset.mem_singleton] at hx; rw [hx]; exact mem_ball_self hr)
    hbound_sph (z := (‖w‖ : ℂ))
    (by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
      exact hw_le_r)
  have hφ_eval : φ (‖w‖ : ℂ) = g w - w := by
    have hwu : ((‖w‖ : ℂ)) • u = w := by
      dsimp [u]
      rw [← Complex.ofReal_inv, Complex.coe_smul, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
    exact congrArg₂ (· - ·) (congrArg g hwu) hwu
  rw [hφ_eval, Finset.prod_singleton, sub_zero, sub_zero, norm_zero, sub_zero,
    Complex.norm_real, Real.norm_of_nonneg hw_pos.le, div_pow] at hschwarz
  calc ‖g w - w‖ ≤ (M + r) * (‖w‖ ^ 2 / r ^ 2) := hschwarz
    _ = 1 * ((M + r) / r ^ 2 * ‖w‖ ^ 2) := by ring
    _ ≤ 4 * ((M + r) / r ^ 2 * ‖w‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 4 * (M + r) / r ^ 2 * ‖w‖ ^ 2 := by ring

private lemma norm_fderiv_real_le_complex {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {z : E} (hf : DifferentiableAt ℂ f z) :
    DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ ‖fderiv ℂ f z‖ := by
  have hfR : HasFDerivAt f ((fderiv ℂ f z).restrictScalars ℝ) z := hf.hasFDerivAt.restrictScalars ℝ
  exact ⟨hfR.differentiableAt, hfR.fderiv ▸
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ (fderiv ℂ f z).le_opNorm v⟩

/-- **Uniform Quantitative Inverse Function Theorem for Normalized Holomorphic Maps**: given
`R > 0` and `M ≥ 0`, there exists `δ > 0` depending only on `R` and `M` such that for every
dimension `n` and every holomorphic map `g` on `Metric.ball 0 R` with `g 0 = 0`,
`fderiv ℂ g 0 = id`, and `‖g z‖ ≤ M` on `Metric.closedBall 0 (R / 2)`, the image
`g '' Metric.ball 0 (R / 2)` contains `Metric.ball 0 δ`. -/
theorem exists_ball_subset_image_of_norm_le {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) :
    ∃ δ > 0, ∀ {n : ℕ} {g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)},
      DifferentiableOn ℂ g (Metric.ball 0 R) →
      g 0 = 0 →
      fderiv ℂ g 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) →
      (∀ z ∈ Metric.closedBall 0 (R / 2), ‖g z‖ ≤ M) →
      Metric.ball 0 δ ⊆ g '' Metric.ball 0 (R / 2) := by
  let r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  let C : ℝ := 4 * (M + r) / r ^ 2
  have hC_pos : 0 < C :=
    div_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hM hr)) (sq_pos_of_pos hr)
  let ρ : ℝ := min (r / 6) (1 / (36 * C))
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  refine ⟨ρ / 2, half_pos hρ_pos, ?_⟩
  intro n g hg hg0 hgd0 hMg y hy
  let ψ : Euc' n → Euc' n := fun z ↦ g z - z
  have hψ0 : ψ 0 = 0 := by simp [ψ, hg0]
  have hquad := norm_sub_id_le_mul_sq_of_norm_le hr hrR hg hg0 hgd0 hMg
  have hψ_diff_ball : DifferentiableOn ℂ ψ (ball 0 R) := hg.sub differentiableOn_id
  have h2ρ_lt_R : 2 * ρ < R := by have : ρ ≤ r / 6 := min_le_left _ _; linarith
  have hfderiv_bound : ∀ x ∈ ball (0 : Euc' n) (2 * ρ),
      DifferentiableAt ℝ ψ x ∧ ‖fderiv ℝ ψ x‖ ≤ (1 / 2 : ℝ) := by
    intro x hx
    obtain ⟨hψR, hnorm_le⟩ := norm_fderiv_real_le_complex
      (hψ_diff_ball.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball h2ρ_lt_R.le hx)))
    refine ⟨hψR, hnorm_le.trans ?_⟩
    have hsub_r2 : ball x ρ ⊆ closedBall 0 (r / 2) := fun w hw ↦ by
      rw [mem_closedBall_zero_iff]
      have hw_x : ‖w - x‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hw
      have hx_0 : ‖x‖ < 2 * ρ := mem_ball_zero_iff.mp hx
      have hρ_le : ρ ≤ r / 6 := min_le_left _ _
      calc ‖w‖ = ‖(w - x) + x‖ := by congr 1; abel
        _ ≤ ‖w - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ r / 2 := by linarith
    have hcauchy := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
      (hψ_diff_ball.mono (hsub_r2.trans (closedBall_subset_ball (by linarith))))
      hρ_pos (M := 9 * C * ρ ^ 2) fun w hw ↦ by
        have hw_3ρ : ‖w‖ ≤ 3 * ρ := by
          have hw_x : ‖w - x‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hw
          have hx_0 : ‖x‖ < 2 * ρ := mem_ball_zero_iff.mp hx
          calc ‖w‖ = ‖(w - x) + x‖ := by congr 1; abel
            _ ≤ ‖w - x‖ + ‖x‖ := norm_add_le _ _
            _ ≤ 3 * ρ := by linarith
        calc ‖ψ w‖ ≤ C * ‖w‖ ^ 2 := hquad w (hsub_r2 hw)
          _ ≤ C * (3 * ρ) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw_3ρ 2) hC_pos.le
          _ = 9 * C * ρ ^ 2 := by ring
    calc ‖fderiv ℂ ψ x‖ ≤ 2 * (9 * C * ρ ^ 2) / ρ := hcauchy
      _ = 18 * C * ρ := by field_simp [hρ_pos.ne']; ring
      _ ≤ 18 * C * (1 / (36 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = 1 / 2 := by field_simp [hC_pos.ne']; ring
  have hlip : ∀ z₁ ∈ closedBall (0 : Euc' n) ρ, ∀ z₂ ∈ closedBall (0 : Euc' n) ρ,
      ‖ψ z₁ - ψ z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := fun z₁ hz₁ z₂ hz₂ ↦ by
    have hcb_sub : closedBall (0 : Euc' n) ρ ⊆ ball 0 (2 * ρ) :=
      closedBall_subset_ball (by linarith)
    exact (convex_ball (0 : Euc' n) (2 * ρ)).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ (hfderiv_bound x hx).1) (fun x hx ↦ (hfderiv_bound x hx).2)
      (hcb_sub hz₂) (hcb_sub hz₁)
  let S := closedBall (0 : Euc' n) ρ
  have hS_ne : Nonempty S := ⟨⟨0, mem_closedBall_self hρ_pos.le⟩⟩
  have hS_comp : CompleteSpace S := isClosed_closedBall.completeSpace_coe
  have hmaps_T : ∀ z : S, y - ψ z.1 ∈ S := fun z ↦ by
    rw [mem_closedBall_zero_iff]
    have h1 := hlip z.1 z.2 0 (mem_closedBall_self hρ_pos.le)
    rw [hψ0, sub_zero, sub_zero] at h1
    have hz_le : ‖z.1‖ ≤ ρ := mem_closedBall_zero_iff.mp z.2
    have hy_lt : ‖y‖ < ρ / 2 := mem_ball_zero_iff.mp hy
    calc ‖y - ψ z.1‖ ≤ ‖y‖ + ‖ψ z.1‖ := norm_sub_le _ _
      _ ≤ ρ := by linarith
  let T : S → S := fun z ↦ ⟨y - ψ z.1, hmaps_T z⟩
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
      show (y - ψ z₁.1) - (y - ψ z₂.1) = ψ z₂.1 - ψ z₁.1 by abel]
    simpa [norm_sub_rev] using hlip z₂.1 z₂.2 z₁.1 z₁.2
  let z_fix : S := hcontr.fixedPoint T
  have hfix : y - ψ z_fix.1 = z_fix.1 := congrArg Subtype.val hcontr.fixedPoint_isFixedPt
  have hgz : g z_fix.1 = y := calc
    g z_fix.1 = ψ z_fix.1 + z_fix.1 := by dsimp [ψ]; abel
    _ = ψ z_fix.1 + (y - ψ z_fix.1) := congrArg (ψ z_fix.1 + ·) hfix.symm
    _ = y := by abel
  have hz_ball : z_fix.1 ∈ ball 0 r := by
    rw [mem_ball_zero_iff]
    have hz_ρ : ‖z_fix.1‖ ≤ ρ := mem_closedBall_zero_iff.mp z_fix.2
    have hρ_le : ρ ≤ r / 6 := min_le_left _ _
    linarith
  exact ⟨z_fix.1, hz_ball, hgz⟩

private lemma tendstoLocallyUniformlyOn_comp_continuous {E F G : Type*}
    [NormedAddCommGroup E] [LocallyCompactSpace E]
    [NormedAddCommGroup F] [ProperSpace F] [MetricSpace G]
    {U : Set E} (hU : IsOpen U) {H_seq : ℕ → E → F} {H_lim : E → F}
    (hH_lim_cont : ContinuousOn H_lim U)
    (hconv : TendstoLocallyUniformlyOn H_seq H_lim atTop U) {Φ : F → G} (hΦ : Continuous Φ) :
    TendstoLocallyUniformlyOn (fun k ↦ Φ ∘ H_seq k) (Φ ∘ H_lim) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv K hKU hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hH_lim_cont.mono hKU)
  let M : ℝ := max B 0 + 1
  have huc : UniformContinuousOn Φ (closedBall (0 : F) M) :=
    (isCompact_closedBall (0 : F) M).uniformContinuousOn_of_continuous hΦ.continuousOn
  have hlim_mem : ∀ z ∈ K, H_lim z ∈ closedBall (0 : F) M := fun z hz ↦ by
    rw [mem_closedBall_zero_iff]; have := hB z hz; linarith [le_max_left B 0]
  have hev_mem : ∀ᶠ k in atTop, ∀ z ∈ K, H_seq k z ∈ closedBall (0 : F) M := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif 1 one_pos] with k hk z hz
    rw [mem_closedBall_zero_iff]
    have hd : ‖H_lim z - H_seq k z‖ < 1 := by simpa [dist_eq_norm] using hk z hz
    have hB_z := hB z hz
    calc ‖H_seq k z‖ = ‖H_lim z - (H_lim z - H_seq k z)‖ := by congr 1; abel
      _ ≤ ‖H_lim z‖ + ‖H_lim z - H_seq k z‖ := norm_sub_le _ _
      _ ≤ M := by linarith [le_max_left B 0]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif δ hδ, hev_mem] with k hk hmem z hz
  exact hδ_uc (H_lim z) (hlim_mem z hz) (H_seq k z) (hmem z hz) (hk z hz)

private lemma eventually_exists_mem_closedBall_eq_of_det_ne_zero {n : ℕ}
    {U : Set (Euc' n)} (hU : IsOpen U) {h : ℕ → Euc' n → Euc' n} {g : Euc' n → Euc' n}
    (hh_diff : ∀ k, DifferentiableOn ℂ (h k) U) (hg_diff : DifferentiableOn ℂ g U)
    (hconv : TendstoLocallyUniformlyOn h g atTop U) {a : Euc' n} (ha : a ∈ U)
    (hdet : LinearMap.det (fderiv ℂ g a).toLinearMap ≠ 0) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ ρ > 0, ρ < R₀ ∧ closedBall a ρ ⊆ U ∧
      ∀ᶠ k in atTop, ∃ w ∈ closedBall a ρ, h k w = g a := by
  let L := clmEquivOfDetNeZero (fderiv ℂ g a) hdet
  have hL_apply : (L : Euc' n →L[ℂ] Euc' n) = fderiv ℂ g a := by ext v; rfl
  let η : ℝ := 1 / (4 * (‖L.symm.toContinuousLinearMap‖ + 1))
  have hη_pos : 0 < η := by positivity
  have hcont_at : ContinuousAt (fderiv ℂ g) a :=
    (hg_diff.analyticOnNhd_of_finiteDimensional hU).fderiv.continuousOn.continuousAt
      (hU.mem_nhds ha)
  obtain ⟨r₁, hr₁, hr₁_spec⟩ := Metric.eventually_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds ha) (hcont_at.eventually (ball_mem_nhds (fderiv ℂ g a) hη_pos)))
  let ρ : ℝ := min (r₁ / 3) (R₀ / 2)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_lt : ρ < R₀ := (min_le_right _ _).trans_lt (half_lt_self hR₀)
  have h2ρ_sub : closedBall a (2 * ρ) ⊆ U := fun z hz ↦ by
    have hle : dist z a ≤ 2 * ρ := mem_closedBall.mp hz
    have hρ_r1 : ρ ≤ r₁ / 3 := min_le_left _ _
    exact (hr₁_spec (by linarith)).1
  have hcb_sub : closedBall a ρ ⊆ U := (closedBall_subset_closedBall (by linarith)).trans h2ρ_sub
  have hfderiv_conv : TendstoUniformlyOn (fun k ↦ fderiv ℂ (h k)) (fderiv ℂ g) atTop
      (closedBall a (2 * ρ)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp
      (Complex.tendstoLocallyUniformlyOn_fderiv hU (Eventually.of_forall hh_diff) hconv)
      (closedBall a (2 * ρ)) h2ρ_sub (isCompact_closedBall a (2 * ρ))
  have hpt_small : ∀ᶠ k in atTop, ‖L.symm (h k a - g a)‖ < ρ / 2 := by
    have hcont_pt : Continuous (fun w ↦ ‖L.symm (w - g a)‖) :=
      (L.symm.continuous.comp (continuous_id.sub continuous_const)).norm
    have hc := (hcont_pt.tendsto (g a)).comp (hconv.tendsto_at ha)
    rw [Function.comp_def, sub_self, map_zero, norm_zero] at hc
    exact hc.eventually (gt_mem_nhds (half_pos hρ_pos))
  refine ⟨ρ, hρ_pos, hρ_lt, hcb_sub, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hfderiv_conv η hη_pos, hpt_small]
    with k hk_fd hk_pt
  let T_fn : Euc' n → Euc' n := fun z ↦ z - L.symm (h k z - g a)
  have hT_fderiv : ∀ z ∈ ball a (2 * ρ),
      DifferentiableAt ℝ T_fn z ∧ ‖fderiv ℝ T_fn z‖ ≤ (1 / 2 : ℝ) := by
    intro z hz
    have hhk_at := (hh_diff k).differentiableAt (hU.mem_nhds (h2ρ_sub (ball_subset_closedBall hz)))
    have hT_has : HasFDerivAt T_fn
        (ContinuousLinearMap.id ℂ _ - L.symm.toContinuousLinearMap.comp (fderiv ℂ (h k) z)) z :=
      (hasFDerivAt_id z).sub (L.symm.hasFDerivAt.comp z (hhk_at.hasFDerivAt.sub_const (g a)))
    obtain ⟨hTR, hnormR⟩ := norm_fderiv_real_le_complex hT_has.differentiableAt
    refine ⟨hTR, hnormR.trans ?_⟩
    rw [hT_has.fderiv]
    have hid_eq : ContinuousLinearMap.id ℂ (Euc' n) -
        L.symm.toContinuousLinearMap.comp (fderiv ℂ (h k) z) =
        L.symm.toContinuousLinearMap.comp (fderiv ℂ g a - fderiv ℂ (h k) z) := by
      ext v; simp [← hL_apply]
    rw [hid_eq]
    have hdist1 : ‖fderiv ℂ g z - fderiv ℂ g a‖ < η := by
      have hz_2ρ : dist z a < 2 * ρ := mem_ball.mp hz
      have hρ_r1 : ρ ≤ r₁ / 3 := min_le_left _ _
      simpa [dist_eq_norm] using (hr₁_spec (by linarith)).2
    have hdist2 : ‖fderiv ℂ g z - fderiv ℂ (h k) z‖ < η := by
      simpa [dist_eq_norm] using hk_fd z (ball_subset_closedBall hz)
    have hsum_norm : ‖fderiv ℂ g a - fderiv ℂ (h k) z‖ ≤ 2 * η := calc
      ‖fderiv ℂ g a - fderiv ℂ (h k) z‖
          = ‖(fderiv ℂ g z - fderiv ℂ (h k) z) - (fderiv ℂ g z - fderiv ℂ g a)‖ := by congr 1; abel
      _ ≤ ‖fderiv ℂ g z - fderiv ℂ (h k) z‖ + ‖fderiv ℂ g z - fderiv ℂ g a‖ := norm_sub_le _ _
      _ ≤ 2 * η := by linarith
    have hden_pos : 0 < ‖L.symm.toContinuousLinearMap‖ + 1 := by positivity
    calc ‖L.symm.toContinuousLinearMap.comp (fderiv ℂ g a - fderiv ℂ (h k) z)‖
        ≤ ‖L.symm.toContinuousLinearMap‖ * ‖fderiv ℂ g a - fderiv ℂ (h k) z‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖L.symm.toContinuousLinearMap‖ + 1) * (2 * η) :=
          mul_le_mul (by linarith) hsum_norm (norm_nonneg _) hden_pos.le
      _ = 1 / 2 := by dsimp [η]; field_simp [hden_pos.ne']; ring
  have hlip : ∀ z₁ ∈ closedBall a ρ, ∀ z₂ ∈ closedBall a ρ,
      ‖T_fn z₁ - T_fn z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := fun z₁ hz₁ z₂ hz₂ ↦ by
    have hsub_ball : closedBall a ρ ⊆ ball a (2 * ρ) := closedBall_subset_ball (by linarith)
    exact (convex_ball a (2 * ρ)).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx ↦ (hT_fderiv x hx).1) (fun x hx ↦ (hT_fderiv x hx).2)
      (hsub_ball hz₂) (hsub_ball hz₁)
  let S := closedBall a ρ
  have hS_ne : Nonempty S := ⟨⟨a, mem_closedBall_self hρ_pos.le⟩⟩
  have hS_comp : CompleteSpace S := isClosed_closedBall.completeSpace_coe
  have hmaps_S : ∀ z : S, T_fn z.1 ∈ S := fun z ↦ by
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hlip z.1 z.2 a (mem_closedBall_self hρ_pos.le)
    have hz_ρ : ‖z.1 - a‖ ≤ ρ := by rw [← dist_eq_norm]; exact mem_closedBall.mp z.2
    have hTa : T_fn a - a = -L.symm (h k a - g a) := by simp [T_fn]
    calc ‖T_fn z.1 - a‖ = ‖(T_fn z.1 - T_fn a) + (T_fn a - a)‖ := by congr 1; abel
      _ ≤ ‖T_fn z.1 - T_fn a‖ + ‖T_fn a - a‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ρ + ‖L.symm (h k a - g a)‖ := by rw [hTa, norm_neg]; linarith
      _ ≤ ρ := by linarith
  let T : S → S := fun z ↦ ⟨T_fn z.1, hmaps_S z⟩
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using hlip z₁.1 z₁.2 z₂.1 z₂.2
  let w_fix : S := hcontr.fixedPoint T
  have hfix : T_fn w_fix.1 = w_fix.1 := congrArg Subtype.val hcontr.fixedPoint_isFixedPt
  have hzero : L.symm (h k w_fix.1 - g a) = 0 := sub_eq_self.mp hfix
  exact ⟨w_fix.1, w_fix.2, sub_eq_zero.mp (L.symm.map_eq_zero_iff.mp hzero)⟩

/-- **Persistence of Univalence under Locally Uniform Convergence**: if
`U ⊆ EuclideanSpace ℂ (Fin n)` is open and preconnected, `h k` are injective holomorphic maps on
`U` converging locally uniformly on `U` to `g`, and `fderiv ℂ g z₀` has nonvanishing determinant
at some point `z₀ ∈ U`, then `fderiv ℂ g` has nonvanishing determinant everywhere on `U` and `g`
is injective on `U`. -/
theorem injOn_of_tendstoLocallyUniformlyOn_of_det_ne_zero {n : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))}
    {h : ℕ → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hU : IsOpen U) (hconn : IsPreconnected U)
    (hh : ∀ k, DifferentiableOn ℂ (h k) U ∧ Set.InjOn (h k) U)
    (hconv : TendstoLocallyUniformlyOn h g Filter.atTop U)
    (hdet₀ : ∃ z₀ ∈ U, LinearMap.det (fderiv ℂ g z₀).toLinearMap ≠ 0) :
    (∀ z ∈ U, LinearMap.det (fderiv ℂ g z).toLinearMap ≠ 0) ∧ Set.InjOn g U := by
  have hh_diff : ∀ k, DifferentiableOn ℂ (h k) U := fun k ↦ (hh k).1
  have hh_inj : ∀ k, Set.InjOn (h k) U := fun k ↦ (hh k).2
  have hg_diff : DifferentiableOn ℂ g U :=
    Complex.tendstoLocallyUniformlyOn_differentiableOn hconv (Eventually.of_forall hh_diff) hU
  let J_seq : ℕ → Euc' n → ℂ := fun k z ↦ LinearMap.det (fderiv ℂ (h k) z).toLinearMap
  let J_lim : Euc' n → ℂ := fun z ↦ LinearMap.det (fderiv ℂ g z).toLinearMap
  have hJ_seq_diff : ∀ᶠ k in atTop, DifferentiableOn ℂ (J_seq k) U :=
    Eventually.of_forall fun k ↦ (analyticOnNhd_jacobianDet hU (hh_diff k)).differentiableOn
  have hJ_conv : TendstoLocallyUniformlyOn J_seq J_lim atTop U :=
    tendstoLocallyUniformlyOn_comp_continuous hU
      (hg_diff.analyticOnNhd_of_finiteDimensional hU).fderiv.continuousOn
      (Complex.tendstoLocallyUniformlyOn_fderiv hU (Eventually.of_forall hh_diff) hconv)
      (continuousOn_univ.mp (analyticOnNhd_det_clm n).continuousOn)
  have hJ_seq_nz : ∃ᶠ k in atTop, ∀ z ∈ U, J_seq k z ≠ 0 :=
    Frequently.of_forall fun k z hz ↦ det_fderiv_ne_zero_of_injOn hU (hh_diff k) (hh_inj k) hz
  obtain ⟨z₀, hz₀, hJz₀⟩ := hdet₀
  have hdet_all : ∀ z ∈ U, LinearMap.det (fderiv ℂ g z).toLinearMap ≠ 0 :=
    (Complex.hurwitz_forall_ne_or_forall_eq_zero hU hconn hJ_seq_diff hJ_conv
      hJ_seq_nz).resolve_right fun hall0 ↦ hJz₀ (hall0 z₀ hz₀)
  refine ⟨hdet_all, fun z₁ hz₁ z₂ hz₂ hgz ↦ ?_⟩
  by_contra hne
  have hd_pos : 0 < dist z₁ z₂ / 2 := half_pos (dist_pos.mpr hne)
  obtain ⟨ρ₁, _, hρ₁_lt, hcb₁, hev₁⟩ := eventually_exists_mem_closedBall_eq_of_det_ne_zero
    hU hh_diff hg_diff hconv hz₁ (hdet_all z₁ hz₁) hd_pos
  obtain ⟨ρ₂, _, hρ₂_lt, hcb₂, hev₂⟩ := eventually_exists_mem_closedBall_eq_of_det_ne_zero
    hU hh_diff hg_diff hconv hz₂ (hdet_all z₂ hz₂) hd_pos
  obtain ⟨k, ⟨w₁, hw₁, hkw₁⟩, ⟨w₂, hw₂, hkw₂⟩⟩ := (hev₁.and hev₂).exists
  have hw_eq : w₁ = w₂ := hh_inj k (hcb₁ hw₁) (hcb₂ hw₂) (hkw₁.trans (hgz.trans hkw₂.symm))
  have htri : dist z₁ z₂ ≤ dist w₁ z₁ + dist w₂ z₂ := by
    rw [dist_comm w₁ z₁, hw_eq]; exact dist_triangle z₁ w₂ z₂
  linarith [mem_closedBall.mp hw₁, mem_closedBall.mp hw₂]

end QuantitativeAndPersistence

/-! ### Section 3: Vector-Valued Montel Theorem and Polynomial Ball Approximation -/

section MontelAndPolynomialApprox

private lemma equicontinuousOn_of_bounded {n : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {h : ℕ → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hh : ∀ k, DifferentiableOn ℂ (h k) U)
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ k, ∀ z ∈ K, ‖h k z‖ ≤ M) :
    EquicontinuousOn h U := by
  intro z₀ hz₀
  refine EquicontinuousAt.equicontinuousWithinAt ?_ U
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  have hcb_sub : closedBall z₀ (3 * r / 4) ⊆ U :=
    (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨M₀, hM₀⟩ := hbd (closedBall z₀ (3 * r / 4)) hcb_sub
    (isCompact_closedBall z₀ (3 * r / 4))
  let M : ℝ := max M₀ 0
  refine Metric.equicontinuousAt_of_continuity_modulus
    (fun z ↦ (8 * M / r) * dist z₀ z) ?_ h ?_
  · have hcont : Continuous (fun z : EuclideanSpace ℂ (Fin n) ↦ (8 * M / r) * dist z₀ z) :=
      continuous_const.mul (continuous_const.dist continuous_id)
    simpa using hcont.tendsto z₀
  · filter_upwards [ball_mem_nhds z₀ (half_pos hr)] with z hz k
    have hdiffR : ∀ x ∈ ball z₀ (r / 2), DifferentiableAt ℝ (h k) x := fun x hx ↦
      (norm_fderiv_real_le_complex
        ((hh k).differentiableAt (hU.mem_nhds (hball (ball_subset_ball (by linarith) hx))))).1
    have hnormR : ∀ x ∈ ball z₀ (r / 2), ‖fderiv ℝ (h k) x‖ ≤ 8 * M / r := by
      intro x hx
      have hx_U : x ∈ U := hball (ball_subset_ball (by linarith) hx)
      have hnorm_le := (norm_fderiv_real_le_complex
        ((hh k).differentiableAt (hU.mem_nhds hx_U))).2
      have hsub_x : ball x (r / 4) ⊆ closedBall z₀ (3 * r / 4) := fun y hy ↦ by
        rw [mem_closedBall]
        linarith [dist_triangle y x z₀, mem_ball.mp hy, mem_ball.mp hx]
      have hcauchy := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
        ((hh k).mono (hsub_x.trans hcb_sub)) (by positivity : 0 < r / 4)
        (M := M) fun y hy ↦ (hM₀ k y (hsub_x hy)).trans (le_max_left M₀ 0)
      calc ‖fderiv ℝ (h k) x‖ ≤ ‖fderiv ℂ (h k) x‖ := hnorm_le
        _ ≤ 2 * M / (r / 4) := hcauchy
        _ = 8 * M / r := by ring
    have hmv := (convex_ball z₀ (r / 2)).norm_image_sub_le_of_norm_fderiv_le
      hdiffR hnormR hz (mem_ball_self (half_pos hr))
    simpa [dist_eq_norm, norm_sub_rev] using hmv

/-- **Vector-Valued Montel Theorem**: every locally bounded sequence of holomorphic maps
`h k : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)` on an open set `U` admits a strictly
monotone subsequence converging locally uniformly on `U` to a holomorphic map `g`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_of_bounded {n : ℕ}
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {h : ℕ → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hh : ∀ k, DifferentiableOn ℂ (h k) U)
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ k, ∀ z ∈ K, ‖h k z‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n),
        DifferentiableOn ℂ g U ∧
        TendstoLocallyUniformlyOn (fun k ↦ h (φ k)) g Filter.atTop U := by
  classical
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  let F_map : ℕ → C(U, EuclideanSpace ℂ (Fin n)) := fun k ↦
    ⟨U.domRestrict (h k), (hh k).continuousOn.domRestrict⟩
  have heq : Equicontinuous fun k ↦ ⇑(F_map k) :=
    (equicontinuous_restrict_iff h).mpr (equicontinuousOn_of_bounded hU hh hbd)
  have hcpt : IsCompact (closure (range F_map)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous heq fun x ↦ by
      obtain ⟨M, hM⟩ := hbd {x.1} (singleton_subset_iff.mpr x.2) isCompact_singleton
      exact ⟨closedBall 0 M, isCompact_closedBall 0 M,
        fun k ↦ mem_closedBall_zero_iff.mpr (hM k x.1 (mem_singleton x.1))⟩
  obtain ⟨g₀, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := F_map) fun k ↦ subset_closure ⟨k, rfl⟩
  let g : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
    fun z ↦ if hz : z ∈ U then g₀ ⟨z, hz⟩ else 0
  have hg_res : (g ∘ (Subtype.val : U → EuclideanSpace ℂ (Fin n))) = fun x : U ↦ g₀ x :=
    funext fun x ↦ by simp [g, x.2]
  have hconv : TendstoLocallyUniformlyOn (fun k ↦ h (φ k)) g atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe, hg_res]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim
  exact ⟨φ, hφ, g,
    Complex.tendstoLocallyUniformlyOn_differentiableOn hconv
      (Eventually.of_forall fun k ↦ hh (φ k)) hU, hconv⟩

private noncomputable def homogMvPoly {n : ℕ}
    (p : FormalMultilinearSeries ℂ (EuclideanSpace ℂ (Fin n)) ℂ) (k : ℕ) :
    MvPolynomial (Fin n) ℂ :=
  ∑ a : Fin k → Fin n,
    MvPolynomial.C (p k (fun j ↦ EuclideanSpace.basisFun (Fin n) ℂ (a j))) *
      ∏ j : Fin k, MvPolynomial.X (a j)

private lemma eval_homogMvPoly {n : ℕ}
    (p : FormalMultilinearSeries ℂ (EuclideanSpace ℂ (Fin n)) ℂ) (k : ℕ)
    (z : EuclideanSpace ℂ (Fin n)) :
    MvPolynomial.eval (WithLp.ofLp z) (homogMvPoly p k) = p k (fun _ ↦ z) := by
  have hz_sum : z = ∑ i : Fin n, z.ofLp i • EuclideanSpace.basisFun (Fin n) ℂ i := by
    simpa using ((EuclideanSpace.basisFun (Fin n) ℂ).sum_repr z).symm
  conv_rhs => rw [hz_sum]
  rw [ContinuousMultilinearMap.map_sum, homogMvPoly, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [(p k).map_smul_univ, smul_eq_mul, mul_comm, map_mul, MvPolynomial.eval_C, map_prod]
  simp

private lemma norm_cauchyPowerSeries_le_mul_inv_pow {f : ℂ → ℂ} {q : ℝ≥0} {M : ℝ}
    (hf_cont : ContinuousOn f (closedBall 0 q))
    (hM : ∀ ζ ∈ closedBall (0 : ℂ) q, ‖f ζ‖ ≤ M) (k : ℕ) :
    ‖cauchyPowerSeries f 0 q k (fun _ ↦ 1)‖ ≤ M * (q : ℝ)⁻¹ ^ k := by
  have hop : ‖cauchyPowerSeries f 0 q k (fun _ ↦ 1)‖ ≤ ‖cauchyPowerSeries f 0 q k‖ := by simp
  refine hop.trans ((norm_cauchyPowerSeries_le f 0 q k).trans ?_)
  rw [abs_of_nonneg (NNReal.coe_nonneg q)]
  have hint : ∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap 0 q θ)‖ ≤
      ∫ _ : ℝ in 0..2 * Real.pi, M :=
    intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((hf_cont.comp_continuous (continuous_circleMap 0 q) fun θ ↦
        sphere_subset_closedBall (circleMap_mem_sphere 0 q.2 θ)).norm.intervalIntegrable
        _ _) intervalIntegrable_const
      fun θ _ ↦ hM _ (sphere_subset_closedBall (circleMap_mem_sphere 0 q.2 θ))
  calc ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap 0 q θ)‖) * (q : ℝ)⁻¹ ^ k
      ≤ ((2 * Real.pi)⁻¹ * ∫ _ : ℝ in 0..2 * Real.pi, M) * (q : ℝ)⁻¹ ^ k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr Real.two_pi_pos.le)) (by positivity)
    _ = M * (q : ℝ)⁻¹ ^ k := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
          inv_mul_cancel_left₀ Real.two_pi_pos.ne']

/-- **Polynomial Approximation on Closed Euclidean Balls**: if `0 < r < R` and
`h : EuclideanSpace ℂ (Fin n) → ℂ` is complex differentiable on `Metric.ball 0 R`, then for every
`ε > 0` there exists a multivariate polynomial `P : MvPolynomial (Fin n) ℂ` uniformly approximating
`h` within `ε` on `Metric.closedBall 0 r`. -/
theorem exists_mvPolynomial_approx_on_closedBall {n : ℕ} {r R ε : ℝ}
    (hr : 0 < r) (hrR : r < R)
    {h : EuclideanSpace ℂ (Fin n) → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R)) (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin n) ℂ,
      ∀ z ∈ Metric.closedBall 0 r, ‖MvPolynomial.eval (WithLp.ofLp z) P - h z‖ < ε := by
  let ρ : ℝ := (r + R) / 2
  have hrρ : r < ρ := by dsimp [ρ]; linarith
  have hρR : ρ < R := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := hr.trans hrρ
  let q : ℝ≥0 := ⟨ρ / r, div_nonneg hρ_pos.le hr.le⟩
  have hq_coe : (q : ℝ) = ρ / r := rfl
  have hq_gt_one : (1 : ℝ) < q := by rw [hq_coe, one_lt_div hr]; exact hrρ
  have hq_pos : (0 : ℝ≥0) < q := by exact_mod_cast (zero_lt_one.trans hq_gt_one)
  have hcb_ρ : closedBall (0 : EuclideanSpace ℂ (Fin n)) ρ ⊆ ball 0 R :=
    closedBall_subset_ball hρR
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) ρ).exists_bound_of_continuousOn
      (hh.continuousOn.mono hcb_ρ)
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  obtain ⟨p, hp⟩ := (hh.analyticOnNhd_of_finiteDimensional isOpen_ball) 0
    (mem_ball_self (hr.trans hrR))
  have hpointwise : ∀ z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) r,
      HasSum (fun k ↦ p k (fun _ ↦ z)) (h z) ∧
        ∀ k, ‖p k (fun _ ↦ z)‖ ≤ M * (r / ρ) ^ k := by
    intro z hz
    let u_z : ℂ →L[ℂ] EuclideanSpace ℂ (Fin n) := ContinuousLinearMap.toSpanSingleton ℂ z
    have hu_maps : MapsTo u_z (closedBall (0 : ℂ) q)
        (closedBall (0 : EuclideanSpace ℂ (Fin n)) ρ) := fun ζ hζ ↦ by
      rw [mem_closedBall_zero_iff] at hζ hz ⊢
      calc ‖u_z ζ‖ = ‖ζ‖ * ‖z‖ := by simp [u_z, norm_smul]
        _ ≤ (ρ / r) * r := mul_le_mul hζ hz (norm_nonneg _) (div_nonneg hρ_pos.le hr.le)
        _ = ρ := div_mul_cancel₀ ρ hr.ne'
    have hg_diff : DifferentiableOn ℂ (h ∘ u_z) (closedBall (0 : ℂ) q) :=
      (hh.mono hcb_ρ).comp u_z.differentiable.differentiableOn hu_maps
    have hcauchy : HasFPowerSeriesOnBall (h ∘ u_z) (cauchyPowerSeries (h ∘ u_z) 0 q) 0 q :=
      hg_diff.hasFPowerSeriesOnBall hq_pos
    have hp_comp : HasFPowerSeriesAt (h ∘ u_z) (p.compContinuousLinearMap u_z) 0 := by
      have hp0 : HasFPowerSeriesAt h p (u_z 0) := by simpa using hp
      exact hp0.compContinuousLinearMap
    have hseries_eq : cauchyPowerSeries (h ∘ u_z) 0 q = p.compContinuousLinearMap u_z :=
      hcauchy.hasFPowerSeriesAt.eq_formalMultilinearSeries hp_comp
    have hterm_eq : ∀ k, cauchyPowerSeries (h ∘ u_z) 0 q k (fun _ ↦ 1) = p k (fun _ ↦ z) := by
      intro k
      rw [hseries_eq, FormalMultilinearSeries.compContinuousLinearMap_apply]
      congr 1
      ext _
      simp [u_z]
    have h1_eball : (1 : ℂ) ∈ Metric.eball 0 q := by
      rw [Metric.mem_eball, edist_zero_right]
      simpa using ENNReal.one_lt_coe_iff.mpr hq_gt_one
    have hsum := hcauchy.hasSum h1_eball
    simp only [hterm_eq, Function.comp_apply, zero_add, u_z,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hsum
    refine ⟨hsum, fun k ↦ ?_⟩
    rw [← hterm_eq k]
    have hbound := norm_cauchyPowerSeries_le_mul_inv_pow hg_diff.continuousOn
      (fun ζ hζ ↦ (hM₀ (u_z ζ) (hu_maps hζ)).trans (le_max_left M₀ 0)) k
    rwa [hq_coe, inv_div] at hbound
  let θ_rat : ℝ := r / ρ
  have hθ_pos : 0 < θ_rat := div_pos hr hρ_pos
  have hθ_lt_one : θ_rat < 1 := (div_lt_one hρ_pos).mpr hrρ
  have h1_sub_pos : 0 < 1 - θ_rat := sub_pos.mpr hθ_lt_one
  let C_tail : ℝ := (M + 1) / (1 - θ_rat)
  have hC_tail_pos : 0 < C_tail := div_pos (by positivity) h1_sub_pos
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hC_tail_pos) hθ_lt_one
  refine ⟨∑ k ∈ Finset.range N, homogMvPoly p k, fun z hz ↦ ?_⟩
  obtain ⟨hsum_z, hbound_z⟩ := hpointwise z hz
  have heval_sum : MvPolynomial.eval (WithLp.ofLp z) (∑ k ∈ Finset.range N, homogMvPoly p k) =
      ∑ k ∈ Finset.range N, p k (fun _ ↦ z) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ eval_homogMvPoly p k z
  have htail_sum : HasSum (fun k ↦ p (k + N) (fun _ ↦ z))
      (h z - ∑ k ∈ Finset.range N, p k (fun _ ↦ z)) :=
    (hasSum_nat_add_iff' N).mpr hsum_z
  have hmaj_sum : HasSum (fun k ↦ M * θ_rat ^ (k + N)) (M * θ_rat ^ N * (1 - θ_rat)⁻¹) :=
    ((hasSum_geometric_of_lt_one hθ_pos.le hθ_lt_one).mul_left (M * θ_rat ^ N)).congr_fun
      fun k ↦ by rw [pow_add]; ring
  have hnorm_summable : Summable (fun k ↦ ‖p (k + N) (fun _ ↦ z)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hbound_z (k + N)) hmaj_sum.summable
  rw [heval_sum, norm_sub_rev, ← htail_sum.tsum_eq]
  calc ‖∑' k, p (k + N) (fun _ ↦ z)‖
      ≤ ∑' k, ‖p (k + N) (fun _ ↦ z)‖ := norm_tsum_le_tsum_norm hnorm_summable
    _ ≤ ∑' k, M * θ_rat ^ (k + N) :=
        hnorm_summable.tsum_le_tsum (fun k ↦ hbound_z (k + N)) hmaj_sum.summable
    _ = M * θ_rat ^ N / (1 - θ_rat) := by rw [hmaj_sum.tsum_eq, div_eq_mul_inv]
    _ ≤ C_tail * θ_rat ^ N := by
        dsimp [C_tail]; rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hθ_pos.le N)) h1_sub_pos.le
    _ < ε := (lt_div_iff₀' hC_tail_pos).mp hN

end MontelAndPolynomialApprox

end Papers.arxiv_2202_00483
