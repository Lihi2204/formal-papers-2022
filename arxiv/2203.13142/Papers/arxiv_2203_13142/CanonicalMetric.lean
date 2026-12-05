module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carlet, Francisco Hernández Iglesias,
   "Infinite-dimensional Dubrovin-Frobenius manifolds and the Stokes phenomenon",
   arXiv:2203.13142 (v1), https://arxiv.org/abs/2203.13142. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13142.CanonicalCoordinates
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# The 2D Toda Metric in Canonical Coordinates

This module formalizes the diagonal form of the 2D Toda Dubrovin-Frobenius metric `η` in the
canonical coordinate representation `Ψ : T_{λ̂} M ≃ₗ[ℂ] ℋ(S¹) ⊕ ℂ^n ⊕ ℂ^{n̄}` at generic points
with simple interior critical points under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_13142.canonicalMetric`: the diagonal bilinear form `η̃` on
  `PsiCodomain pt` (Eq. (3.100)).
* `Papers.arxiv_2203_13142.todaMetric_canonicalPsiInv`: pullback identity
  `η(Ψ⁻¹ X, Ψ⁻¹ Y) = η̃(X, Y)` (Proposition 3.12 / `coro:metriccanonical`).
* `Papers.arxiv_2203_13142.todaMetric_canonicalPsi`: equivalent pushforward identity
  `η(X, Y) = η̃(Ψ X, Ψ Y)`.

## Source correspondence

* `Stokes2DToda-20220324f.tex` (`arXiv:2203.13142v1`), §3.5, Proposition 3.12
  (`coro:metriccanonical`, lines 779–885, `eqn:tildeetaincanonical`–`eqn:tildemetric2`).

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2203_13142

open Complex Filter Metric Set TauCeti Topology TopologicalSpace
open scoped Real ENNReal

/-! ### Diagonal canonical metric `η̃` (Eq. (3.100)) -/

/-- The diagonal bilinear metric `η̃` in canonical coordinates on `ℋ(S¹) ⊕ ℂ^n ⊕ ℂ^{n̄}`. -/
def canonicalMetric (pt : WCoordM0) : PsiCodomain pt →ₗ[ℂ] PsiCodomain pt →ₗ[ℂ] ℂ where
  toFun X :=
    { toFun := fun Y ↦
        -circleInt (divCircle (derivCircle pt.w * coordZInv ^ 2 * X.1 * Y.1)
            (derivCircle (wCoordLambda pt.toWCoordPoint) *
              derivCircle (wCoordBarLambda pt.toWCoordPoint))) -
          ∑ i ∈ (finite_lambdaCritSet pt).toFinset.attach,
            (i.1 ^ 2 * deriv (deriv (evalLambda pt)) i.1)⁻¹ *
              X.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩ *
              Y.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩ +
          ∑ j ∈ (finite_barLambdaCritSet pt).toFinset.attach,
            (j.1 ^ 2 * deriv (deriv (evalBarLambda pt)) j.1)⁻¹ *
              X.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩ *
              Y.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩
      map_add' := fun Y₁ Y₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_divCircle, map_add,
          Finset.sum_add_distrib]
        ring
      map_smul' := fun c Y ↦ by
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          mul_smul_comm, smul_divCircle, map_smul]
        have h1 :
            (∑ i ∈ (finite_lambdaCritSet pt).toFinset.attach,
              (i.1 ^ 2 * deriv (deriv (evalLambda pt)) i.1)⁻¹ *
                X.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩ *
                (c * Y.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩)) =
            ∑ i ∈ (finite_lambdaCritSet pt).toFinset.attach,
              c * ((i.1 ^ 2 * deriv (deriv (evalLambda pt)) i.1)⁻¹ *
                X.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩ *
                Y.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        have h2 :
            (∑ j ∈ (finite_barLambdaCritSet pt).toFinset.attach,
              (j.1 ^ 2 * deriv (deriv (evalBarLambda pt)) j.1)⁻¹ *
                X.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩ *
                (c * Y.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩)) =
            ∑ j ∈ (finite_barLambdaCritSet pt).toFinset.attach,
              c * ((j.1 ^ 2 * deriv (deriv (evalBarLambda pt)) j.1)⁻¹ *
                X.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩ *
                Y.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1, h2, ← Finset.mul_sum, ← Finset.mul_sum]; ring }
  map_add' X₁ X₂ := LinearMap.ext fun Y ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, add_mul, add_divCircle, map_add,
      Finset.sum_add_distrib]
    ring
  map_smul' c X := LinearMap.ext fun Y ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_smul_comm,
      smul_mul_assoc, smul_divCircle, map_smul]
    have h1 :
        (∑ i ∈ (finite_lambdaCritSet pt).toFinset.attach,
          (i.1 ^ 2 * deriv (deriv (evalLambda pt)) i.1)⁻¹ *
            (c * X.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩) *
            Y.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩) =
        ∑ i ∈ (finite_lambdaCritSet pt).toFinset.attach,
          c * ((i.1 ^ 2 * deriv (deriv (evalLambda pt)) i.1)⁻¹ *
            X.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩ *
            Y.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 :
        (∑ j ∈ (finite_barLambdaCritSet pt).toFinset.attach,
          (j.1 ^ 2 * deriv (deriv (evalBarLambda pt)) j.1)⁻¹ *
            (c * X.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩) *
            Y.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩) =
        ∑ j ∈ (finite_barLambdaCritSet pt).toFinset.attach,
          c * ((j.1 ^ 2 * deriv (deriv (evalBarLambda pt)) j.1)⁻¹ *
            X.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩ *
            Y.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2, ← Finset.mul_sum, ← Finset.mul_sum]; ring

@[simp] theorem canonicalMetric_apply (pt : WCoordM0) (X Y : PsiCodomain pt) :
    canonicalMetric pt X Y =
      -circleInt (divCircle (derivCircle pt.w * coordZInv ^ 2 * X.1 * Y.1)
          (derivCircle (wCoordLambda pt.toWCoordPoint) *
            derivCircle (wCoordBarLambda pt.toWCoordPoint))) -
        ∑ i ∈ (finite_lambdaCritSet pt).toFinset.attach,
          (i.1 ^ 2 * deriv (deriv (evalLambda pt)) i.1)⁻¹ *
            X.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩ *
            Y.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩ +
        ∑ j ∈ (finite_barLambdaCritSet pt).toFinset.attach,
          (j.1 ^ 2 * deriv (deriv (evalBarLambda pt)) j.1)⁻¹ *
            X.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩ *
            Y.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩ := (rfl)

/-- Symmetry of the canonical metric `η̃`. -/
theorem canonicalMetric_symm (pt : WCoordM0) (X Y : PsiCodomain pt) :
    canonicalMetric pt X Y = canonicalMetric pt Y X := by
  simp only [canonicalMetric_apply]
  rw [mul_right_comm (derivCircle pt.w * coordZInv ^ 2) X.1 Y.1]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Inverse image of continuous vectors `(X₀, 0, 0)` under `Ψ⁻¹` -/

private lemma derivLambda_add_bar (pt : WCoordM0) :
    derivCircle (wCoordLambda pt.toWCoordPoint) +
      derivCircle (wCoordBarLambda pt.toWCoordPoint) = derivCircle pt.w := by
  have hw := todaW_wCoordToManifold pt.toWCoordPoint
  rw [todaW_def, todaLambda_wCoordToManifold, todaBarLambda_wCoordToManifold] at hw
  rw [← map_add, hw]

private lemma derivLambda_nonvanishing (pt : WCoordM0) :
    IsNonvanishingOnCircle (derivCircle (wCoordLambda pt.toWCoordPoint)) :=
  isNonvanishingOnCircle_iff.mpr fun z hz ↦ by
    simpa [todaLambda_wCoordToManifold] using
      (condT5_iff.mp (isInM0_iff.mp pt.isInM0).2.2.2.2 z hz).1

private lemma derivBarLambda_nonvanishing (pt : WCoordM0) :
    IsNonvanishingOnCircle (derivCircle (wCoordBarLambda pt.toWCoordPoint)) :=
  isNonvanishingOnCircle_iff.mpr fun z hz ↦ by
    simpa [todaBarLambda_wCoordToManifold] using
      (condT5_iff.mp (isInM0_iff.mp pt.isInM0).2.2.2.2 z hz).2

private lemma derivLambda_mul_derivBarLambda_nonvanishing (pt : WCoordM0) :
    IsNonvanishingOnCircle (derivCircle (wCoordLambda pt.toWCoordPoint) *
      derivCircle (wCoordBarLambda pt.toWCoordPoint)) :=
  isNonvanishingOnCircle_iff.mpr fun z hz ↦ by
    rw [evalCircle_mul]
    exact mul_ne_zero (isNonvanishingOnCircle_iff.mp (derivLambda_nonvanishing pt) z hz)
      (isNonvanishingOnCircle_iff.mp (derivBarLambda_nonvanishing pt) z hz)

private lemma derivCircle_w_mul_canonicalPsi_fst (pt : WCoordM0) (X : TodaWTangent) :
    derivCircle pt.w * (canonicalPsi pt X).1 =
      derivCircle (wCoordLambda pt.toWCoordPoint) * ((pairToWTangentEquiv pt.u).symm X).2.1 -
        derivCircle (wCoordBarLambda pt.toWCoordPoint) *
          ((pairToWTangentEquiv pt.u).symm X).1.1 := by
  have hdw := derivLambda_add_bar pt
  have hsig : (derivCircle (wCoordLambda pt.toWCoordPoint) +
      derivCircle (wCoordBarLambda pt.toWCoordPoint)) * wCoordSigma pt =
      derivCircle (wCoordLambda pt.toWCoordPoint) := by
    rw [hdw, wCoordSigma_def, todaSigma_def, todaLambda_wCoordToManifold, todaW_wCoordToManifold]
    exact mul_divCircle_cancel _ (derivW_nonvanishing pt)
  have hxm : ((pairToWTangentEquiv pt.u).symm X).1.1 =
      X.1 - ((pairToWTangentEquiv pt.u).symm X).2.1 := by
    have h := projGe_add_projLe_sub_one 1 X.1; simp only [sub_self] at h
    rw [pairToWTangentEquiv_symm_fst, pairToWTangentEquiv_symm_snd]; linear_combination h
  have hpsi : (canonicalPsi pt X).1 =
      (wCoordSigma pt - 1) * X.1 + ((pairToWTangentEquiv pt.u).symm X).2.1 := by
    rw [canonicalPsi_fst, pairToWTangentEquiv_symm_snd]; abel
  rw [hpsi, hxm, ← hdw]; linear_combination X.1 * hsig

private lemma analyticOnNhd_deriv_of {s : Set ℂ} {φ : ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ s) :
    AnalyticOnNhd ℂ (deriv φ) s := by
  have ho := isOpen_analyticAt ℂ φ
  have hd : DifferentiableOn ℂ φ {z : ℂ | AnalyticAt ℂ φ z} :=
    fun _ hz ↦ hz.differentiableAt.differentiableWithinAt
  exact ((hd.deriv ho).analyticOnNhd ho).mono hφ

private lemma isPreconnected_polar {I : Set ℝ} (hI : IsPreconnected I) :
    IsPreconnected ((fun q : ℝ × ℝ ↦ (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) ''
      (I ×ˢ univ)) := (hI.prod isPreconnected_univ).image _ (by fun_prop)

private lemma isPreconnected_exterior : IsPreconnected {z : ℂ | 1 ≤ ‖z‖} := by
  rw [show {z : ℂ | 1 ≤ ‖z‖} =
      (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ici 1 ×ˢ univ) from by
    ext z; refine ⟨fun hz ↦ ⟨(‖z‖, Complex.arg z), ⟨hz, trivial⟩, Complex.norm_mul_exp_arg_mul_I z⟩,
      fun ⟨⟨r, θ⟩, ⟨hr, _⟩, h⟩ ↦ ?_⟩
    subst h; simpa [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg (zero_le_one.trans hr)] using hr]
  exact isPreconnected_polar isPreconnected_Ici

private lemma isPreconnected_puncturedClosedUnitDisc : IsPreconnected (closedUnitDisc \ {0}) := by
  rw [show closedUnitDisc \ {0} =
      (fun q : ℝ × ℝ ↦ (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioc 0 1 ×ˢ univ) from by
    ext z; refine ⟨fun ⟨hzD, hz0⟩ ↦ ⟨(‖z‖, Complex.arg z),
      ⟨⟨norm_pos_iff.mpr hz0, mem_closedUnitDisc_iff.mp hzD⟩, trivial⟩,
      Complex.norm_mul_exp_arg_mul_I z⟩, fun ⟨⟨r, θ⟩, ⟨⟨hr0, hr1⟩, _⟩, h⟩ ↦ ?_⟩
    subst h; exact ⟨mem_closedUnitDisc_iff.mpr (by
      simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr0] using hr1),
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne') (Complex.exp_ne_zero _)⟩]
  exact isPreconnected_polar isPreconnected_Ioc

private lemma frequently_unitCircle_nhdsWithin_one : ∃ᶠ z in 𝓝[≠] (1 : ℂ), z ∈ unitCircle := by
  rw [Filter.frequently_iff]; intro U hU; obtain ⟨V, hVo, h1V, hVU⟩ := mem_nhdsWithin.mp hU
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp
    (((by fun_prop : ContinuousAt (fun t : ℝ ↦ Complex.exp (t * Complex.I)) 0).preimage_mem_nhds
      ((show Complex.exp ((0 : ℝ) * Complex.I) = 1 by simp) ▸ hVo.mem_nhds h1V)))
  let t : ℝ := min (δ / 2) (Real.pi / 2)
  have ht0 : 0 < t := lt_min (half_pos hδ) (half_pos Real.pi_pos)
  refine ⟨Complex.exp (t * Complex.I), hVU ⟨hb (mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ))), fun heq ↦ ?_⟩,
    mem_unitCircle_iff.mpr (Complex.norm_exp_ofReal_mul_I t)⟩
  have him := congrArg Complex.im heq
  rw [Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_I_im,
    Complex.sin_ofReal_re, zero_add, Complex.one_im] at him
  exact (Real.sin_pos_of_pos_of_lt_pi ht0
    ((min_le_right _ _).trans_lt (half_lt_self Real.pi_pos))).ne' him

private lemma derivLambda_mem_DInfty (pt : WCoordM0) :
    derivCircle (wCoordLambda pt.toWCoordPoint) ∈ holomorphicDInftySubalgebra := by
  rw [← Subalgebra.mem_toSubmodule, mem_holomorphicDInftySubmodule_iff]
  intro k hk
  rw [laurentCoeff_derivCircle,
    (mem_simplePoleDInftySubmodule_iff.mp (wCoordLambda_mem_simplePoleDInfty _)) (k + 1)
      (by omega), mul_zero]

private lemma projLe_mem_DInfty (q : HolomorphicCircle) :
    projLe 0 q ∈ holomorphicDInftySubalgebra := by
  rw [← Subalgebra.mem_toSubmodule, mem_holomorphicDInftySubmodule_iff]
  intro k hk
  rw [laurentCoeff_projLe, ite_eq_right_iff.mpr (by intro h; omega)]

private lemma neg_derivLambda_mul_projLe_mem (pt : WCoordM0) (q : HolomorphicCircle) :
    -derivCircle (wCoordLambda pt.toWCoordPoint) * projLe 0 q ∈ holomorphicDInftySubmodule := by
  rw [neg_mul]
  exact Submodule.neg_mem _
    (holomorphicDInftySubalgebra.mul_mem (derivLambda_mem_DInfty pt) (projLe_mem_DInfty q))

private lemma derivBarLambda_mul_projGe_mem (pt : WCoordM0) (q : HolomorphicCircle) :
    derivCircle (wCoordBarLambda pt.toWCoordPoint) * projGe 1 q ∈ poleD0Submodule := by
  rw [mem_poleD0Submodule_iff_coordZ_mul]
  have hfac : coordZ * (derivCircle (wCoordBarLambda pt.toWCoordPoint) * projGe 1 q) =
      (coordZ * (coordZ * derivCircle (wCoordBarLambda pt.toWCoordPoint))) *
        (coordZInv * projGe 1 q) :=
    evalCircle_ext fun z hz ↦ by
      simp only [evalCircle_mul, evalCircle_coordZ hz, evalCircle_coordZInv hz]
      field_simp [ne_zero_of_mem_unitCircle hz]
  rw [hfac]
  refine holomorphicD0Subalgebra.mul_mem
    (mem_holomorphicD0Subalgebra_iff.mpr fun k hk ↦ ?_)
    (mem_holomorphicD0Subalgebra_iff.mpr fun k hk ↦ ?_)
  · rw [laurentCoeff_coordZ_mul, laurentCoeff_coordZ_mul, laurentCoeff_derivCircle,
      (mem_poleD0Submodule_iff.mp (wCoordBarLambda_mem_poleD0 _)) (k - 1 - 1 + 1) (by omega),
      mul_zero]
  · rw [laurentCoeff_coordZInv_mul, laurentCoeff_projGe, ite_eq_right_iff.mpr (by intro h; omega)]

private lemma canonicalPsiInv_continuous (pt : WCoordM0) (hsim : SimpleCritPts pt)
    (X₀ : HolomorphicCircle) :
    let lam' := derivCircle (wCoordLambda pt.toWCoordPoint)
    let blam' := derivCircle (wCoordBarLambda pt.toWCoordPoint)
    let Q := divCircle (derivCircle pt.w * X₀) (lam' * blam')
    canonicalPsiInv pt hsim (X₀, 0, 0) =
      pairToWTangentEquiv pt.u
        (⟨-lam' * projLe 0 Q, neg_derivLambda_mul_projLe_mem pt Q⟩,
         ⟨blam' * projGe 1 Q, derivBarLambda_mul_projGe_mem pt Q⟩) := by
  intro lam' blam' Q
  let V : TodaWTangent := pairToWTangentEquiv pt.u
    (⟨-lam' * projLe 0 Q, neg_derivLambda_mul_projLe_mem pt Q⟩,
     ⟨blam' * projGe 1 Q, derivBarLambda_mul_projGe_mem pt Q⟩)
  have hPsi : canonicalPsi pt V = (X₀, 0, 0) := by
    refine Prod.ext ?_ (Prod.ext (funext fun ⟨k, hk⟩ ↦ ?_) (funext fun ⟨k, hk⟩ ↦ ?_))
    · have hsymm : (pairToWTangentEquiv pt.u).symm V =
          (⟨-lam' * projLe 0 Q, neg_derivLambda_mul_projLe_mem pt Q⟩,
           ⟨blam' * projGe 1 Q, derivBarLambda_mul_projGe_mem pt Q⟩) :=
        (pairToWTangentEquiv pt.u).symm_apply_apply _
      have hmul := derivCircle_w_mul_canonicalPsi_fst pt V
      rw [hsymm] at hmul
      have hproj : projGe 1 Q + projLe 0 Q = Q := by
        simpa using projGe_add_projLe_sub_one 1 Q
      have hrhs : lam' * (blam' * projGe 1 Q) - blam' * (-lam' * projLe 0 Q) =
          derivCircle pt.w * X₀ := by
        calc lam' * (blam' * projGe 1 Q) - blam' * (-lam' * projLe 0 Q)
            = (lam' * blam') * (projGe 1 Q + projLe 0 Q) := by ring
          _ = derivCircle pt.w * X₀ := by
              rw [hproj]
              exact mul_divCircle_cancel _ (derivLambda_mul_derivBarLambda_nonvanishing pt)
      rw [hrhs] at hmul
      refine evalCircle_ext fun z hz ↦ mul_left_cancel₀
        (isNonvanishingOnCircle_iff.mp (derivW_nonvanishing pt) z hz) ?_
      rw [← evalCircle_mul, ← evalCircle_mul]
      exact congrArg (fun g ↦ evalCircle g z) hmul
    · rw [canonicalPsi_snd_fst, duDiscrete_apply, dLambda_apply]
      simp only [V, LinearEquiv.symm_apply_apply, evalHolomorphicDInfty_apply, Pi.zero_apply]
      have heq :
          EqOn (evalSimplePoleDInftyFun
              ⟨-lam' * projLe 0 Q, holomorphicDInftySubmodule_le_simplePoleDInftySubmodule
                (neg_derivLambda_mul_projLe_mem pt Q)⟩)
            (fun z ↦ -deriv (evalLambda pt) z *
              evalSimplePoleDInftyFun ⟨projLe 0 Q,
                holomorphicDInftySubmodule_le_simplePoleDInftySubmodule (projLe_mem_DInfty Q)⟩ z)
            {z : ℂ | 1 ≤ ‖z‖} :=
        (analyticOnNhd_evalSimplePoleDInftyFun _).eqOn_of_preconnected_of_frequently_eq
          ((analyticOnNhd_deriv_of (analyticOnNhd_evalLambda pt)).neg.mul
            (analyticOnNhd_evalSimplePoleDInftyFun _))
          isPreconnected_exterior (by simp)
          (frequently_unitCircle_nhdsWithin_one.mono fun z hz ↦ by
            rw [evalSimplePoleDInftyFun_eq_evalCircle _ hz,
              evalSimplePoleDInftyFun_eq_evalCircle _ hz, deriv_evalLambda_eq_evalCircle pt hz,
              evalCircle_mul, evalCircle_neg])
      rw [heq (mem_lambdaCritSet_iff.mp hk).1]
      dsimp only
      rw [(mem_lambdaCritSet_iff.mp hk).2, neg_zero, zero_mul, neg_zero]
    · rw [canonicalPsi_snd_snd, dBarUDiscrete_apply, dBarLambda_apply]
      simp only [V, LinearEquiv.symm_apply_apply, evalPoleD0_apply, Pi.zero_apply]
      have hge_mem : projGe 1 Q ∈ poleD0Submodule :=
        mem_poleD0Submodule_iff.mpr fun m hm ↦ by
          rw [laurentCoeff_projGe, ite_eq_right_iff.mpr (by intro h; omega)]
      have heq :
          EqOn (evalPoleD0Fun ⟨blam' * projGe 1 Q, derivBarLambda_mul_projGe_mem pt Q⟩)
            (fun z ↦ deriv (evalBarLambda pt) z * evalPoleD0Fun ⟨projGe 1 Q, hge_mem⟩ z)
            (closedUnitDisc \ {0}) :=
        (analyticOnNhd_evalPoleD0Fun _).eqOn_of_preconnected_of_frequently_eq
          ((analyticOnNhd_deriv_of (analyticOnNhd_evalBarLambda pt)).mul
            (analyticOnNhd_evalPoleD0Fun _))
          isPreconnected_puncturedClosedUnitDisc
          ⟨unitCircle_subset_closedUnitDisc (mem_unitCircle_iff.mpr norm_one), one_ne_zero⟩
          (frequently_unitCircle_nhdsWithin_one.mono fun z hz ↦ by
            rw [evalPoleD0Fun_eq_evalCircle _ hz, evalPoleD0Fun_eq_evalCircle _ hz,
              deriv_evalBarLambda_eq_evalCircle pt hz, evalCircle_mul])
      rw [heq ⟨mem_closedUnitDisc_iff.mpr (mem_barLambdaCritSet_iff.mp hk).2.1,
        (mem_barLambdaCritSet_iff.mp hk).1⟩]
      dsimp only
      rw [(mem_barLambdaCritSet_iff.mp hk).2.2, zero_mul]
  rw [← hPsi, canonicalPsiInv_comp_canonicalPsi]

/-! ### Continuous-continuous metric block (Eqs. (3.103)–(3.111)) -/

private lemma derivBarLambda_eq_projGe_sub (pt : WCoordM0) :
    derivCircle (wCoordBarLambda pt.toWCoordPoint) =
      projGe 0 (derivCircle (wCoordBarLambda pt.toWCoordPoint)) -
        Complex.exp pt.u • coordZPow (-2) := laurentCoeff_ext fun k ↦ by
  simp only [map_sub, map_smul, laurentCoeff_projGe, laurentCoeff_coordZPow, smul_eq_mul]
  by_cases hk0 : 0 ≤ k
  · simp [hk0, show k ≠ -2 by omega]
  · by_cases hk1 : k = -1
    · subst hk1; simp [laurentCoeff_derivCircle]
    · by_cases hk2 : k = -2
      · subst hk2
        rw [laurentCoeff_derivCircle, show (-2 + 1 : ℤ) = -1 by omega,
          laurentCoeff_neg_one_wCoordBarLambda]
        simp
      · rw [laurentCoeff_derivCircle,
          (mem_poleD0Submodule_iff.mp (wCoordBarLambda_mem_poleD0 _)) (k + 1) (by omega),
          mul_zero]
        simp [hk0, hk2]

private lemma laurentCoeff_zero_derivBarLambda_mul_projGe (pt : WCoordM0) (q : HolomorphicCircle) :
    laurentCoeff 0 (derivCircle (wCoordBarLambda pt.toWCoordPoint) * projGe 1 q) =
      -Complex.exp pt.u * laurentCoeff 2 q := by
  rw [derivBarLambda_eq_projGe_sub pt, sub_mul, map_sub, smul_mul_assoc, map_smul,
    laurentCoeff_projGe_mul_projGe_eq_zero (by omega), laurentCoeff_coordZPow_mul,
    show (0 : ℤ) - -2 = 2 by omega, laurentCoeff_projGe, ite_eq_left_iff.mpr (by intro h; omega),
    smul_eq_mul]
  ring

private lemma laurentCoeff_neg_one_derivBarLambda_mul_projGe (pt : WCoordM0)
    (q : HolomorphicCircle) :
    laurentCoeff (-1) (derivCircle (wCoordBarLambda pt.toWCoordPoint) * projGe 1 q) =
      -Complex.exp pt.u * laurentCoeff 1 q := by
  rw [derivBarLambda_eq_projGe_sub pt, sub_mul, map_sub, smul_mul_assoc, map_smul,
    laurentCoeff_projGe_mul_projGe_eq_zero (by omega), laurentCoeff_coordZPow_mul,
    show (-1 : ℤ) - -2 = 1 by omega, laurentCoeff_projGe, ite_eq_left_iff.mpr (by intro h; omega),
    smul_eq_mul]
  ring

private lemma circleInt_derivLambda_mul_projLe (pt : WCoordM0) (q₁ q₂ : HolomorphicCircle) :
    circleInt (coordZPow (-2) *
      (derivCircle (wCoordLambda pt.toWCoordPoint) * projLe 0 q₁ * projLe 0 q₂)) = 0 := by
  rw [circleInt_eq_laurentCoeff_neg_one, laurentCoeff_coordZPow_mul,
    show (-1 : ℤ) - -2 = 1 by omega]
  exact mem_holomorphicDInftySubmodule_iff.mp
    (holomorphicDInftySubalgebra.mul_mem
      (holomorphicDInftySubalgebra.mul_mem (derivLambda_mem_DInfty pt) (projLe_mem_DInfty q₁))
      (projLe_mem_DInfty q₂)) 1 zero_lt_one

private lemma circleInt_derivBarLambda_mul_projGe (pt : WCoordM0) (q₁ q₂ : HolomorphicCircle) :
    circleInt (coordZPow (-2) *
      (derivCircle (wCoordBarLambda pt.toWCoordPoint) * projGe 1 q₁ * projGe 1 q₂)) =
      -Complex.exp pt.u * (laurentCoeff 1 q₁ * laurentCoeff 2 q₂ +
        laurentCoeff 2 q₁ * laurentCoeff 1 q₂) := by
  have hprod : projGe 2 (projGe 1 q₁ * projGe 1 q₂) = projGe 1 q₁ * projGe 1 q₂ :=
    laurentCoeff_ext fun k ↦ by
      rw [laurentCoeff_projGe]; split_ifs with hk
      · rfl
      · exact (laurentCoeff_projGe_mul_projGe_eq_zero (by omega) q₁ q₂).symm
  have hsplit : projGe 1 q₁ = laurentCoeff 1 q₁ • coordZPow 1 +
      laurentCoeff 2 q₁ • coordZPow 2 + projGe 3 q₁ := by
    have h1 := projGe_sub_projGe_add_one 1 q₁
    have h2 := projGe_sub_projGe_add_one 2 q₁
    norm_num at h1 h2
    rw [← coordZPow_one] at h1
    linear_combination h1 + h2
  have h3 : laurentCoeff 3 (projGe 1 q₁ * projGe 1 q₂) =
      laurentCoeff 1 q₁ * laurentCoeff 2 q₂ + laurentCoeff 2 q₁ * laurentCoeff 1 q₂ := by
    conv_lhs => rw [hsplit]
    rw [add_mul, add_mul, map_add, map_add, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul,
      laurentCoeff_coordZPow_mul, laurentCoeff_coordZPow_mul,
      show (3 : ℤ) - 1 = 2 by omega, show (3 : ℤ) - 2 = 1 by omega,
      laurentCoeff_projGe, laurentCoeff_projGe,
      ite_eq_left_iff.mpr (by intro h; omega), ite_eq_left_iff.mpr (by intro h; omega),
      laurentCoeff_projGe_mul_projGe_eq_zero (by omega), add_zero, smul_eq_mul, smul_eq_mul]
  rw [circleInt_eq_laurentCoeff_neg_one, laurentCoeff_coordZPow_mul,
    show (-1 : ℤ) - -2 = 1 by omega, derivBarLambda_eq_projGe_sub pt, mul_assoc, sub_mul, map_sub,
    smul_mul_assoc, map_smul, ← hprod, laurentCoeff_projGe_mul_projGe_eq_zero (by omega),
    hprod, laurentCoeff_coordZPow_mul, show (1 : ℤ) - -2 = 3 by omega, h3, smul_eq_mul]
  ring

private lemma todaMetric_canonicalPsiInv_continuous (pt : WCoordM0) (hsim : SimpleCritPts pt)
    (X₀ Y₀ : HolomorphicCircle) :
    todaMetric pt (canonicalPsiInv pt hsim (X₀, 0, 0)) (canonicalPsiInv pt hsim (Y₀, 0, 0)) =
      -circleInt (divCircle (derivCircle pt.w * coordZInv ^ 2 * X₀ * Y₀)
        (derivCircle (wCoordLambda pt.toWCoordPoint) *
          derivCircle (wCoordBarLambda pt.toWCoordPoint))) := by
  let lam' := derivCircle (wCoordLambda pt.toWCoordPoint)
  let blam' := derivCircle (wCoordBarLambda pt.toWCoordPoint)
  let Qx := divCircle (derivCircle pt.w * X₀) (lam' * blam')
  let Qy := divCircle (derivCircle pt.w * Y₀) (lam' * blam')
  rw [canonicalPsiInv_continuous pt hsim X₀, canonicalPsiInv_continuous pt hsim Y₀,
    pairToWTangentEquiv_apply, pairToWTangentEquiv_apply, todaMetric_apply]
  dsimp only
  have hdiv :
      divCircle ((-lam' * projLe 0 Qx + blam' * projGe 1 Qx) *
          (-lam' * projLe 0 Qy + blam' * projGe 1 Qy)) (coordZ ^ 2 * derivCircle pt.w) =
        coordZPow (-2) * (lam' * projLe 0 Qx * projLe 0 Qy) +
          coordZPow (-2) * (blam' * projGe 1 Qx * projGe 1 Qy) -
          divCircle (derivCircle pt.w * coordZInv ^ 2 * X₀ * Y₀) (lam' * blam') :=
    evalCircle_ext fun z hz ↦ by
      have hz0 := ne_zero_of_mem_unitCircle hz
      have hw0 := isNonvanishingOnCircle_iff.mp (derivW_nonvanishing pt) z hz
      have hl0 := isNonvanishingOnCircle_iff.mp (derivLambda_nonvanishing pt) z hz
      have hb0 := isNonvanishingOnCircle_iff.mp (derivBarLambda_nonvanishing pt) z hz
      have hdw : evalCircle (derivCircle pt.w) z = evalCircle lam' z + evalCircle blam' z := by
        simpa [lam', blam', evalCircle_add] using
          (congrArg (fun g ↦ evalCircle g z) (derivLambda_add_bar pt)).symm
      have hQx : evalCircle (projLe 0 Qx) z + evalCircle (projGe 1 Qx) z =
          evalCircle (derivCircle pt.w) z * evalCircle X₀ z /
            (evalCircle lam' z * evalCircle blam' z) := by
        have hp := congrArg (fun g ↦ evalCircle g z) (projGe_add_projLe_sub_one 1 Qx)
        simp only [sub_self, evalCircle_add] at hp
        rw [add_comm, hp, evalCircle_divCircle _ (derivLambda_mul_derivBarLambda_nonvanishing pt)
          hz, evalCircle_mul, evalCircle_mul]
      have hQy : evalCircle (projLe 0 Qy) z + evalCircle (projGe 1 Qy) z =
          evalCircle (derivCircle pt.w) z * evalCircle Y₀ z /
            (evalCircle lam' z * evalCircle blam' z) := by
        have hp := congrArg (fun g ↦ evalCircle g z) (projGe_add_projLe_sub_one 1 Qy)
        simp only [sub_self, evalCircle_add] at hp
        rw [add_comm, hp, evalCircle_divCircle _ (derivLambda_mul_derivBarLambda_nonvanishing pt)
          hz, evalCircle_mul, evalCircle_mul]
      rw [evalCircle_divCircle _ (coordZ_sq_mul_derivW_nonvanishing pt) hz, evalCircle_sub,
        evalCircle_add, evalCircle_divCircle _ (derivLambda_mul_derivBarLambda_nonvanishing pt) hz]
      simp only [evalCircle_mul, evalCircle_add, evalCircle_neg, evalCircle_pow _ _ hz,
        evalCircle_coordZ hz, evalCircle_coordZInv hz, evalCircle_coordZPow _ hz]
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
      have hpx : evalCircle (projGe 1 Qx) z =
          evalCircle (derivCircle pt.w) z * evalCircle X₀ z /
            (evalCircle lam' z * evalCircle blam' z) - evalCircle (projLe 0 Qx) z :=
        eq_sub_of_add_eq' hQx
      have hpy : evalCircle (projGe 1 Qy) z =
          evalCircle (derivCircle pt.w) z * evalCircle Y₀ z /
            (evalCircle lam' z * evalCircle blam' z) - evalCircle (projLe 0 Qy) z :=
        eq_sub_of_add_eq' hQy
      rw [hpx, hpy]
      dsimp only [lam', blam'] at hdw ⊢
      field_simp [hz0, hw0, hl0, hb0]
      rw [hdw]; ring
  have hexp : Complex.exp (-pt.u) * Complex.exp pt.u = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [hdiv, map_sub, map_add, circleInt_derivLambda_mul_projLe,
    circleInt_derivBarLambda_mul_projGe, laurentCoeff_zero_derivBarLambda_mul_projGe,
    laurentCoeff_neg_one_derivBarLambda_mul_projGe, laurentCoeff_zero_derivBarLambda_mul_projGe,
    laurentCoeff_neg_one_derivBarLambda_mul_projGe]
  linear_combination
    (Complex.exp pt.u * laurentCoeff 2 Qx * laurentCoeff 1 Qy +
      Complex.exp pt.u * laurentCoeff 1 Qx * laurentCoeff 2 Qy) * hexp

/-! ### Discrete blocks, decomposition, and main pullback theorem -/

private lemma todaMetric_canonicalPsiInv_singleDiscrete (pt : WCoordM0) (hsim : SimpleCritPts pt)
    {i : ℂ} (hi : i ∈ lambdaCritSet pt) (c : ℂ) (Y : PsiCodomain pt) :
    todaMetric pt (canonicalPsiInv pt hsim (0, Function.update 0 ⟨i, hi⟩ c, 0))
        (canonicalPsiInv pt hsim Y) =
      -(i ^ 2 * deriv (deriv (evalLambda pt)) i)⁻¹ * c * Y.2.1 ⟨i, hi⟩ := by
  rw [canonicalPsiInv_singleDiscrete pt hsim hi c, map_smul, LinearMap.smul_apply, smul_eq_mul,
    ← metricToCotangent_def, metricToCotangent_duDiscreteRep,
    ← canonicalPsi_snd_fst pt (canonicalPsiInv pt hsim Y) ⟨i, hi⟩,
    canonicalPsi_comp_canonicalPsiInv]

private lemma todaMetric_canonicalPsiInv_singleBarDiscrete (pt : WCoordM0)
    (hsim : SimpleCritPts pt) {j : ℂ} (hj : j ∈ barLambdaCritSet pt) (c : ℂ)
    (Y : PsiCodomain pt) :
    todaMetric pt (canonicalPsiInv pt hsim (0, 0, Function.update 0 ⟨j, hj⟩ c))
        (canonicalPsiInv pt hsim Y) =
      (j ^ 2 * deriv (deriv (evalBarLambda pt)) j)⁻¹ * c * Y.2.2 ⟨j, hj⟩ := by
  rw [canonicalPsiInv_singleBarDiscrete pt hsim hj c, map_smul, LinearMap.smul_apply, smul_eq_mul,
    ← metricToCotangent_def, metricToCotangent_dBarUDiscreteRep,
    ← canonicalPsi_snd_snd pt (canonicalPsiInv pt hsim Y) ⟨j, hj⟩,
    canonicalPsi_comp_canonicalPsiInv]

private lemma psiCodomain_decomp (pt : WCoordM0) (X : PsiCodomain pt) :
    X = (X.1, 0, 0) +
      (∑ i ∈ (finite_lambdaCritSet pt).toFinset.attach,
        ((0, Function.update 0 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩
          (X.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩), 0) :
          PsiCodomain pt)) +
      (∑ j ∈ (finite_barLambdaCritSet pt).toFinset.attach,
        ((0, 0, Function.update 0 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩
          (X.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩)) :
          PsiCodomain pt)) := by
  refine Prod.ext ?_ (Prod.ext (funext fun ⟨k, hk⟩ ↦ ?_) (funext fun ⟨k, hk⟩ ↦ ?_))
  · simp [Prod.fst_sum]
  · simp only [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, Pi.add_apply,
      Finset.sum_apply, Pi.zero_apply, Finset.sum_const_zero, zero_add, add_zero]
    rw [Finset.sum_eq_single_of_mem ⟨k, (finite_lambdaCritSet pt).mem_toFinset.mpr hk⟩
      (Finset.mem_attach _ _) (fun i _ hne ↦ by
        have hne' : (⟨k, hk⟩ : lambdaCritSet pt) ≠
            ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩ :=
          fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : lambdaCritSet pt → ℂ) h.symm))
        simp [Function.update_of_ne hne'])]
    simp
  · simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, Pi.zero_apply,
      Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single_of_mem ⟨k, (finite_barLambdaCritSet pt).mem_toFinset.mpr hk⟩
      (Finset.mem_attach _ _) (fun j _ hne ↦ by
        have hne' : (⟨k, hk⟩ : barLambdaCritSet pt) ≠
            ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩ :=
          fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : barLambdaCritSet pt → ℂ) h.symm))
        simp [Function.update_of_ne hne'])]
    simp

/-- Diagonal form of the 2D Toda metric pulled back by `Ψ⁻¹`. -/
theorem todaMetric_canonicalPsiInv (pt : WCoordM0) (hsim : SimpleCritPts pt)
    (X Y : PsiCodomain pt) :
    todaMetric pt (canonicalPsiInv pt hsim X) (canonicalPsiInv pt hsim Y) =
      canonicalMetric pt X Y := by
  have hcont : todaMetric pt (canonicalPsiInv pt hsim (X.1, 0, 0)) (canonicalPsiInv pt hsim Y) =
      -circleInt (divCircle (derivCircle pt.w * coordZInv ^ 2 * X.1 * Y.1)
        (derivCircle (wCoordLambda pt.toWCoordPoint) *
          derivCircle (wCoordBarLambda pt.toWCoordPoint))) := by
    conv_lhs => rw [psiCodomain_decomp pt Y]
    simp only [map_add, map_sum]
    rw [todaMetric_canonicalPsiInv_continuous pt hsim X.1 Y.1,
      Finset.sum_eq_zero (fun i _ ↦ by
        rw [todaMetric_symm, todaMetric_canonicalPsiInv_singleDiscrete]
        simp),
      Finset.sum_eq_zero (fun j _ ↦ by
        rw [todaMetric_symm, todaMetric_canonicalPsiInv_singleBarDiscrete]
        simp),
      add_zero, add_zero]
  conv_lhs => rw [psiCodomain_decomp pt X]
  simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply]
  rw [hcont, canonicalMetric_apply]
  have hsum1 :
      (∑ i ∈ (finite_lambdaCritSet pt).toFinset.attach,
        todaMetric pt
          (canonicalPsiInv pt hsim
            (0, Function.update 0 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩
              (X.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩), 0))
          (canonicalPsiInv pt hsim Y)) =
      -∑ i ∈ (finite_lambdaCritSet pt).toFinset.attach,
        (i.1 ^ 2 * deriv (deriv (evalLambda pt)) i.1)⁻¹ *
          X.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩ *
          Y.2.1 ⟨i.1, (finite_lambdaCritSet pt).mem_toFinset.mp i.2⟩ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [todaMetric_canonicalPsiInv_singleDiscrete]; ring
  have hsum2 :
      (∑ j ∈ (finite_barLambdaCritSet pt).toFinset.attach,
        todaMetric pt
          (canonicalPsiInv pt hsim
            (0, 0, Function.update 0 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩
              (X.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩)))
          (canonicalPsiInv pt hsim Y)) =
      ∑ j ∈ (finite_barLambdaCritSet pt).toFinset.attach,
        (j.1 ^ 2 * deriv (deriv (evalBarLambda pt)) j.1)⁻¹ *
          X.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩ *
          Y.2.2 ⟨j.1, (finite_barLambdaCritSet pt).mem_toFinset.mp j.2⟩ :=
    Finset.sum_congr rfl fun j _ ↦ todaMetric_canonicalPsiInv_singleBarDiscrete pt hsim _ _ Y
  rw [hsum1, hsum2]; ring

/-- Equivalent pushforward form of the 2D Toda metric in canonical coordinates. -/
theorem todaMetric_canonicalPsi (pt : WCoordM0) (hsim : SimpleCritPts pt)
    (X Y : TodaWTangent) :
    todaMetric pt X Y = canonicalMetric pt (canonicalPsi pt X) (canonicalPsi pt Y) := by
  rw [← todaMetric_canonicalPsiInv pt hsim, canonicalPsiInv_comp_canonicalPsi,
    canonicalPsiInv_comp_canonicalPsi]

end Papers.arxiv_2203_13142
