/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, Zi Xu, "Simultaneous
   perturbation stochastic approximation: towards one-measurement per iteration",
   arXiv:2203.03075v1, https://arxiv.org/abs/2203.03075. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03075.AsymptoticNormality
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Probability Model for the Assumption 2 Replacement Counterexample

Constructs the 1-dimensional SPSA1-A model (`errataLogCoshF x = log (cosh (x 0))` on
`EuclideanSpace ℝ (Fin 1)` with rare-spike symmetric noise `±√(k+1)` of probability `1/(k+1)`)
used in `Papers/arxiv_2203_03075/ErrataAssump2Counterexample.lean` to show that replacing
Assumption 2' by Assumption 2 in Proposition 2 (,
`SPSA1-A-arxiv.tex`, L346) breaks both `(2 + δ)`-moment boundedness and Fabian's Lindeberg
condition `(2.2.3)` (`SPSA1-A-arxiv.tex`, L712) even when `E[(ε_k^+ - ε_k^-)² | ℱ_k] → 2` a.s.
and conditional noise variances are equicontinuous.

## Main declarations

* `Papers.arxiv_2203_03075.errataLogCoshF`, `Papers.arxiv_2203_03075.errataLogCoshFlow`:
  smooth `1`-Lipschitz coercive-flow potential `log (cosh (x 0))` and its explicit global
  negative-gradient flow `arsinh (exp (-t) * sinh (x 0))`.
* `Papers.arxiv_2203_03075.ErrataAssump2Omega`, `Papers.arxiv_2203_03075.errataAssump2P`,
  `Papers.arxiv_2203_03075.errataAssump2Filt`: infinite-product probability space and filtration.
* `Papers.arxiv_2203_03075.errataAssump2A`, `Papers.arxiv_2203_03075.errataAssump2C`,
  `Papers.arxiv_2203_03075.errataAssump2_isSpsa1AGainSchedule`: step and perturbation schedules
  (`a₀ = 1/2`, `c₀ = 1/2`, `α = 1`, `γ = 1/4`).
* `Papers.arxiv_2203_03075.errataAssump2EpsPlus`, `Papers.arxiv_2203_03075.errataAssump2Xi`,
  `Papers.arxiv_2203_03075.errataAssump2XHat`: rare-spike `L²`-bounded noise (`E[(ε_k^+)²] → 2`)
  and Algorithm 1 SPSA1-A iterates.

## Source correspondence

* Section 2.2, Assumption 2' (, L338–341), Proposition 2 (, L346),
  and Appendix D `(2.2.3)` (L710–722) in `SPSA1-A-arxiv.tex`
  (`arXiv:2203.03075v1`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2203_03075

/-! ### 1. Hyperbolic Potential `log (cosh (x 0))` and Explicit Global Gradient Flow -/

/-- Smooth `1`-Lipschitz convex objective `f(x) = log (cosh (x 0))` on `EuclideanSpace ℝ (Fin 1)`
with bounded derivatives of all orders and Hessian `1` at `0`. -/
@[expose] noncomputable def errataLogCoshF (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.log (Real.cosh (x 0))

/-- Definitional formula for `errataLogCoshF`. -/
lemma errataLogCoshF_def (x : EuclideanSpace ℝ (Fin 1)) :
    errataLogCoshF x = Real.log (Real.cosh (x 0)) :=
  rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `errataLogCoshF`. -/
theorem errataLogCoshF_contDiff : ContDiff ℝ ⊤ errataLogCoshF :=
  (Real.contDiff_cosh.log fun t ↦ (Real.cosh_pos t).ne').comp
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff

/-- Measurability of `errataLogCoshF`. -/
theorem errataLogCoshF_measurable : Measurable errataLogCoshF :=
  errataLogCoshF_contDiff.continuous.measurable

private lemma errataLogCoshF_hasGradientAt (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt errataLogCoshF (WithLp.toLp 2 ![Real.tanh (x 0)]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hc := (Real.hasDerivAt_log_cosh (x 0)).comp_hasFDerivAt x p.hasFDerivAt
  have hfn : errataLogCoshF = (fun t ↦ Real.log (Real.cosh t)) ∘ p := rfl
  have hclm : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
      (WithLp.toLp 2 ![Real.tanh (x 0)]) = Real.tanh (x 0) • p := by
    ext h; simp [p, PiLp.inner_apply]; ring
  rwa [hfn, hclm]

/-- Exact gradient `∇ errataLogCoshF x = WithLp.toLp 2 ![Real.tanh (x 0)]`. -/
theorem errataLogCoshF_gradient (x : EuclideanSpace ℝ (Fin 1)) :
    gradient errataLogCoshF x = WithLp.toLp 2 ![Real.tanh (x 0)] :=
  (errataLogCoshF_hasGradientAt x).gradient

/-- Hessian matrix `Optimization.hessianMatrix errataLogCoshF 0 = 1`. -/
theorem errataLogCoshF_hessian_zero :
    Optimization.hessianMatrix errataLogCoshF 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hgrad_fun : gradient errataLogCoshF = fun x ↦ WithLp.toLp 2 ![Real.tanh (x 0)] :=
    funext errataLogCoshF_gradient
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hfd_grad : HasFDerivAt (gradient errataLogCoshF)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) 0 := by
    rw [hgrad_fun]
    have h1 : HasDerivAt Real.tanh (1 : ℝ) (p (0 : EuclideanSpace ℝ (Fin 1))) := by
      have h0 : p (0 : EuclideanSpace ℝ (Fin 1)) = 0 := rfl
      simpa only [h0, Real.cosh_zero, one_pow, div_one] using Real.hasDerivAt_tanh 0
    have hcomp := h1.comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 1)) p.hasFDerivAt
    have hsmul : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin 1) ↦
          Real.tanh (p x) • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
        (((1 : ℝ) • p).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 0 :=
      hcomp.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 ![Real.tanh (x 0)]) =
        fun x ↦ Real.tanh (p x) • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      ext x i; fin_cases i; simp [p]
    have hclm : (((1 : ℝ) • p).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      ext v i; fin_cases i; simp [p]
    rwa [← hfun, hclm] at hsmul
  have hf_d2 : DifferentiableAt ℝ (fderiv ℝ errataLogCoshF) 0 := by
    have hfd_eq : fderiv ℝ errataLogCoshF =
        fun z ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)))
          (gradient errataLogCoshF z) := by
      ext z v
      rw [errataLogCoshF_gradient z]
      exact congrArg (· v) (errataLogCoshF_hasGradientAt z).hasFDerivAt.fderiv
    rw [hfd_eq]
    exact (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin 1))).toContinuousLinearMap.differentiableAt.comp
      0 hfd_grad.differentiableAt
  ext j k
  rw [Optimization.hessianMatrix_eq_fderiv_gradient hf_d2 j k, hfd_grad.fderiv]
  fin_cases j; fin_cases k; simp

private lemma abs_tanh_le_one (t : ℝ) : |Real.tanh t| ≤ 1 := by
  have h1 : Real.tanh t ^ 2 ≤ 1 := by
    have hsq := Real.one_sub_tanh_sq t
    have hpos : 0 ≤ 1 / Real.cosh t ^ 2 := by positivity
    linarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) zero_le_one)

/-- Global `1`-Lipschitz property of `errataLogCoshF`. -/
theorem errataLogCoshF_lipschitz : LipschitzWith 1 errataLogCoshF := by
  refine lipschitzWith_of_nnNorm_fderiv_le (errataLogCoshF_contDiff.differentiable (by simp))
    fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ ?_
  rw [(errataLogCoshF_hasGradientAt x).hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]
  simp only [Fin.isValue, Matrix.cons_val_zero, Real.norm_eq_abs, abs_mul, one_mul]
  calc |h 0| * |Real.tanh (x 0)| ≤ ‖h‖ * 1 :=
        mul_le_mul (PiLp.norm_apply_le h 0) (abs_tanh_le_one (x 0)) (abs_nonneg _) (norm_nonneg _)
    _ = ‖h‖ := mul_one _

/-- Nonnegativity and linear norm bound `0 ≤ errataLogCoshF x ≤ ‖x‖`. -/
theorem errataLogCoshF_nonneg_and_le_norm (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ errataLogCoshF x ∧ errataLogCoshF x ≤ ‖x‖ := by
  refine ⟨Real.log_nonneg (Real.one_le_cosh (x 0)), ?_⟩
  have h0 : errataLogCoshF 0 = 0 := by simp [errataLogCoshF]
  have hlip := errataLogCoshF_lipschitz.dist_le_mul x 0
  rw [NNReal.coe_one, one_mul, dist_zero_right, Real.dist_eq, h0, sub_zero] at hlip
  exact (le_abs_self _).trans hlip

/-- Radial monotonicity `0 ≤ x * (log (cosh (x + c)) - log (cosh (x - c)))` for `c ≥ 0`. -/
theorem errataLogCosh_mono_diff (x c : ℝ) (hc : 0 ≤ c) :
    0 ≤ x * (Real.log (Real.cosh (x + c)) - Real.log (Real.cosh (x - c))) := by
  have hcosh_mono : StrictMonoOn Real.cosh (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) Real.continuous_cosh.continuousOn fun t ht ↦ by
      rw [Real.deriv_cosh]; exact Real.sinh_pos_iff.mpr (by simpa using ht)
  have hcosh_abs : ∀ u : ℝ, Real.cosh u = Real.cosh |u| := fun u ↦ by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, Real.cosh_neg]
  by_cases hx : 0 ≤ x
  · have hle : |x - c| ≤ |x + c| := by
      rw [abs_of_nonneg (add_nonneg hx hc)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hc_le : Real.cosh (x - c) ≤ Real.cosh (x + c) := by
      rw [hcosh_abs (x - c), hcosh_abs (x + c)]
      exact hcosh_mono.monotoneOn (abs_nonneg _) (abs_nonneg _) hle
    exact mul_nonneg hx (sub_nonneg.mpr (Real.log_le_log (Real.cosh_pos _) hc_le))
  · have hxle : x ≤ 0 := le_of_not_ge hx
    have hle : |x + c| ≤ |x - c| := by
      rw [abs_of_nonpos (by linarith : x - c ≤ 0)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hc_le : Real.cosh (x + c) ≤ Real.cosh (x - c) := by
      rw [hcosh_abs (x + c), hcosh_abs (x - c)]
      exact hcosh_mono.monotoneOn (abs_nonneg _) (abs_nonneg _) hle
    exact mul_nonneg_of_nonpos_of_nonpos hxle
      (sub_nonpos.mpr (Real.log_le_log (Real.cosh_pos _) hc_le))

private noncomputable def errataLogCoshFlowMap (t : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![Real.arsinh (Real.exp (-t) * Real.sinh (y 0))]

/-- Global negative-gradient flow of `errataLogCoshF`:
`φ(t, y) = arsinh (exp (-t) * sinh (y 0))`. -/
noncomputable def errataLogCoshFlow : Flow ℝ (EuclideanSpace ℝ (Fin 1)) where
  toFun := errataLogCoshFlowMap
  cont' := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    exact Real.continuous_arsinh.comp
      ((Real.continuous_exp.comp continuous_fst.neg).mul
        (Real.continuous_sinh.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
          continuous_snd)))
  map_add' := fun t₁ t₂ y ↦ by
    dsimp only [errataLogCoshFlowMap]
    ext i; fin_cases i
    change Real.arsinh (Real.exp (-(t₁ + t₂)) * Real.sinh (y 0)) =
      Real.arsinh (Real.exp (-t₁) * Real.sinh (Real.arsinh (Real.exp (-t₂) * Real.sinh (y 0))))
    rw [Real.sinh_arsinh, neg_add, Real.exp_add, mul_assoc]
  map_zero' := fun y ↦ by
    dsimp only [errataLogCoshFlowMap]
    ext i; fin_cases i
    change Real.arsinh (Real.exp (-0) * Real.sinh (y 0)) = y 0
    simp

/-- Asymptotic stability of `0` under `errataLogCoshFlow`, with global basin
`Set.univ`. -/
theorem errataLogCosh_isAsymptoticallyStable_and_basin :
    IsAsymptoticallyStableEquilibrium errataLogCoshF errataLogCoshFlow 0 ∧
      Dynamics.Semigroup.basinOfAttraction errataLogCoshFlow
        ({0} : Set (EuclideanSpace ℝ (Fin 1))) = Set.univ := by
  have hderiv : ∀ (y : EuclideanSpace ℝ (Fin 1)) (s : ℝ),
      HasDerivAt (fun τ ↦ errataLogCoshFlow τ y) (-gradient errataLogCoshF (errataLogCoshFlow s y))
        s := fun y s ↦ by
    let u : ℝ → ℝ := fun τ ↦ Real.exp (-τ) * Real.sinh (y 0)
    have hu : HasDerivAt u (-u s) s := by
      have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-s)) s := by
        convert (hasDerivAt_id' s).neg.exp using 1; simp
      simpa only [u, neg_mul] using hexp.mul_const (Real.sinh (y 0))
    have hars : HasDerivAt (fun τ ↦ Real.arsinh (u τ))
        ((Real.sqrt (1 + u s ^ 2))⁻¹ * (-u s)) s := hu.arsinh
    have hc_ar := Real.cosh_arsinh (u s)
    have hs_ar := Real.sinh_arsinh (u s)
    have hars_eq : (Real.sqrt (1 + u s ^ 2))⁻¹ * (-u s) = -Real.tanh (Real.arsinh (u s)) := by
      rw [Real.tanh_eq_sinh_div_cosh, hc_ar, hs_ar]; ring
    rw [hars_eq] at hars
    have hvec : HasDerivAt
        (fun τ ↦ Real.arsinh (u τ) • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
        ((-Real.tanh (Real.arsinh (u s))) • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) s :=
      hars.smul_const _
    have hfun : (fun τ ↦ errataLogCoshFlow τ y) =
        fun τ ↦ Real.arsinh (u τ) • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      ext τ i; fin_cases i; simp [errataLogCoshFlow, errataLogCoshFlowMap, u]
    have hgrad : -gradient errataLogCoshF (errataLogCoshFlow s y) =
        (-Real.tanh (Real.arsinh (u s))) • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      rw [errataLogCoshF_gradient]
      ext i; fin_cases i; simp [errataLogCoshFlow, errataLogCoshFlowMap, u]
    rwa [hfun, hgrad]
  have htend : ∀ y : EuclideanSpace ℝ (Fin 1),
      Tendsto (fun t ↦ errataLogCoshFlow t y) atTop (𝓝 0) := fun y ↦ by
    have h0 : Tendsto (fun t : ℝ ↦ Real.arsinh (Real.exp (-t) * Real.sinh (y 0)))
        atTop (𝓝 (Real.arsinh 0)) := by
      refine Real.continuous_arsinh.continuousAt.tendsto.comp ?_
      simpa only [zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (Real.sinh (y 0))
    rw [Real.arsinh_zero] at h0
    have hvec : Tendsto
        (fun t ↦ Real.arsinh (Real.exp (-t) * Real.sinh (y 0)) •
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) atTop (𝓝 0) := by
      simpa only [zero_smul] using h0.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    exact hvec.congr fun t ↦ by ext i; fin_cases i; simp [errataLogCoshFlow, errataLogCoshFlowMap]
  have hlyap : ∀ ε > 0, ∃ δ > 0, ∀ y, dist y 0 < δ → ∀ t ≥ 0,
      dist (errataLogCoshFlow t y) 0 < ε := fun ε hε ↦ ⟨ε, hε, fun y hy t ht ↦ by
    rw [dist_zero_right] at hy ⊢
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have habs_le : |Real.exp (-t) * Real.sinh (y 0)| ≤ |Real.sinh (y 0)| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _) hexp_le
    have hars_abs : ∀ z : ℝ, |Real.arsinh z| = Real.arsinh |z| := fun z ↦ by
      rcases le_total 0 z with hz | hz
      · rw [abs_of_nonneg hz, abs_of_nonneg (Real.arsinh_nonneg_iff.mpr hz)]
      · rw [abs_of_nonpos hz, abs_of_nonpos (Real.arsinh_nonpos_iff.mpr hz), Real.arsinh_neg]
    have hnorm_le : ‖errataLogCoshFlow t y‖ ≤ ‖y‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      change |Real.arsinh (Real.exp (-t) * Real.sinh (y 0))| ≤ |y 0|
      rw [hars_abs, ← Real.arsinh_sinh |y 0|, Real.arsinh_le_arsinh, ← Real.abs_sinh]
      exact habs_le
    exact hnorm_le.trans_lt hy⟩
  refine ⟨⟨hderiv, hlyap, ⟨1, zero_lt_one, fun y _ ↦ htend y⟩⟩,
    Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  rw [Dynamics.Semigroup.mem_basinOfAttraction_iff_tendsto_infDist (Set.singleton_nonempty 0)]
  simpa only [Metric.infDist_singleton, ← tendsto_iff_dist_tendsto_zero] using htend y

/-! ### 2. Infinite-Product Probability Space with Rare-Spike `L²`-Bounded Noise -/

/-- Fiber cardinality at coordinate `p : ℕ × Fin 3`:
`(k, 0)` holds the Rademacher sign (`Fin 2`), `(k, 1)` holds the rare-spike noise (`Fin (2*(k+1))`),
and `(k, 2)` holds the tie-breaker coin (`Fin 2`) used when `ĝ_k = 0`. -/
@[expose] def errataFactorCard (p : ℕ × Fin 3) : ℕ :=
  if p.2 = 0 then 2 else if p.2 = 1 then 2 * (p.1 + 1) else 2

/-- Definitional formula for `errataFactorCard`. -/
lemma errataFactorCard_def (p : ℕ × Fin 3) :
    errataFactorCard p = if p.2 = 0 then 2 else if p.2 = 1 then 2 * (p.1 + 1) else 2 :=
  rfl

/-- Positivity of `errataFactorCard p` for every coordinate `p`. -/
lemma errataFactorCard_pos (p : ℕ × Fin 3) : 0 < errataFactorCard p := by
  dsimp only [errataFactorCard]; split_ifs <;> omega

private local instance instNeZeroErrataFactorCard (p : ℕ × Fin 3) :
    NeZero (errataFactorCard p) :=
  ⟨(errataFactorCard_pos p).ne'⟩

/-- Sample space `Π p : ℕ × Fin 3, Fin (errataFactorCard p)`. -/
abbrev ErrataAssump2Omega : Type :=
  ∀ p : ℕ × Fin 3, Fin (errataFactorCard p)

/-- Uniform coordinate probability measure at `p : ℕ × Fin 3`. -/
@[expose] noncomputable def errataCoordMeas (p : ℕ × Fin 3) : Measure (Fin (errataFactorCard p)) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (Fin (errataFactorCard p)))

/-- Definitional formula for `errataCoordMeas`. -/
lemma errataCoordMeas_def (p : ℕ × Fin 3) :
    errataCoordMeas p =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin (errataFactorCard p))) :=
  rfl

private local instance instIsProbabilityMeasureErrataCoord (p : ℕ × Fin 3) :
    IsProbabilityMeasure (errataCoordMeas p) := by
  rw [errataCoordMeas]; infer_instance

/-- Infinite-product probability measure for the Assumption 2 counterexample. -/
@[expose] noncomputable def errataAssump2P : Measure ErrataAssump2Omega :=
  Measure.infinitePi errataCoordMeas

/-- Definitional formula for `errataAssump2P`. -/
lemma errataAssump2P_def : errataAssump2P = Measure.infinitePi errataCoordMeas :=
  rfl

/-- `errataAssump2P` is a probability measure. -/
instance instIsProbabilityMeasureErrataAssump2P : IsProbabilityMeasure errataAssump2P := by
  rw [errataAssump2P]; infer_instance

/-- Coordinate evaluation projection on `ErrataAssump2Omega`. -/
@[expose] def errataAssump2Coord (p : ℕ × Fin 3) (ω : ErrataAssump2Omega) :
    Fin (errataFactorCard p) :=
  ω p

/-- Measurability of coordinate projection `ω ↦ ω p` on `ErrataAssump2Omega`. -/
lemma errata_pi_apply_meas (p : ℕ × Fin 3) :
    Measurable (fun ω : ErrataAssump2Omega ↦ ω p) :=
  measurable_pi_apply p

/-- Natural filtration `ℱ_k = σ({ω(m, r) : m < k})`. -/
@[expose] noncomputable def errataAssump2Filt :
    Filtration ℕ (inferInstance : MeasurableSpace ErrataAssump2Omega) where
  seq k := TauCeti.Probability.blockSigma errataAssump2Coord {p : ℕ × Fin 3 | p.1 < k}
  mono' _ _ h := TauCeti.Probability.blockSigma_mono fun _ hp ↦ lt_of_lt_of_le hp h
  le' _ := TauCeti.Probability.blockSigma_le _ fun p _ ↦ errata_pi_apply_meas p

/-- Step size `a_0 = 1/2`, `a_k = (1/2) / k` (`k ≥ 1`, `α = 1`). -/
@[expose] noncomputable def errataAssump2A (k : ℕ) : ℝ :=
  if k = 0 then (1 / 2 : ℝ) else (1 / 2 : ℝ) / (k : ℝ)

/-- Perturbation size `c_0 = 1/2`, `c_k = (1/2) / k^{1/4}` (`k ≥ 1`, `γ = 1/4`). -/
@[expose] noncomputable def errataAssump2C (k : ℕ) : ℝ :=
  if k = 0 then (1 / 2 : ℝ) else (1 / 2 : ℝ) / (k : ℝ) ^ (1 / 4 : ℝ)

/-- Positivity of `errataAssump2A k`. -/
lemma errataAssump2A_pos (k : ℕ) : 0 < errataAssump2A k := by
  by_cases hk : k = 0
  · rw [errataAssump2A, ite_eq_left hk]; norm_num
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [errataAssump2A, ite_eq_right hk]; positivity

/-- Positivity of `errataAssump2C k`. -/
lemma errataAssump2C_pos (k : ℕ) : 0 < errataAssump2C k := by
  by_cases hk : k = 0
  · rw [errataAssump2C, ite_eq_left hk]; norm_num
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [errataAssump2C, ite_eq_right hk]; positivity

/-- Evaluation of `errataAssump2A k` for `k ≥ 1`. -/
lemma errataAssump2A_of_pos {k : ℕ} (hk : 1 ≤ k) :
    errataAssump2A k = (1 / 2 : ℝ) / (k : ℝ) ^ (1 : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  simp [errataAssump2A, hk0]

/-- Evaluation of `errataAssump2C k` for `k ≥ 1`. -/
lemma errataAssump2C_of_pos {k : ℕ} (hk : 1 ≤ k) :
    errataAssump2C k = (1 / 2 : ℝ) / (k : ℝ) ^ (1 / 4 : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  simp [errataAssump2C, hk0]

/-- Upper bound `errataAssump2C k ≤ 1 / 2`. -/
lemma errataAssump2C_le_half (k : ℕ) : errataAssump2C k ≤ 1 / 2 := by
  by_cases hk : k = 0
  · simp [errataAssump2C, hk]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    rw [errataAssump2C, ite_eq_right hk]
    exact div_le_self (by norm_num) (Real.one_le_rpow hk1 (by norm_num))

/-- Assumption 1 (`IsSpsa1AGainSchedule`) for `(errataAssump2A, errataAssump2C)`. -/
theorem errataAssump2_isSpsa1AGainSchedule :
    IsSpsa1AGainSchedule errataAssump2A errataAssump2C := by
  refine ⟨errataAssump2A_pos, errataAssump2C_pos, ?_, ?_, ?_, ?_⟩
  · have hlim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (k : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
    refine hlim.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    have hk0 : k ≠ 0 := by omega
    rw [errataAssump2A, ite_eq_right hk0]; ring
  · intro hsum
    have hshift : Summable (fun k : ℕ ↦ errataAssump2A (k + 1)) :=
      (summable_nat_add_iff 1).mpr hsum
    have heq : (fun k : ℕ ↦ errataAssump2A (k + 1)) =
        fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) ^ (1 : ℝ)) := funext fun k ↦ by
      rw [errataAssump2A_of_pos (Nat.succ_pos k)]; ring
    rw [heq, summable_mul_left_iff (by norm_num)] at hshift
    have hns : ¬ Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ (1 : ℝ)) := by
      have hdiv := Real.summable_one_div_nat_rpow (p := (1 : ℝ))
      rw [← summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ (1 : ℝ)) 1] at hdiv
      exact mt hdiv.mp (by norm_num)
    exact hns hshift
  · have hlim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
    refine hlim.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    have hk0 : k ≠ 0 := by omega
    rw [errataAssump2C, ite_eq_right hk0, Real.rpow_neg (Nat.cast_nonneg k)]; ring
  · have hsum_p : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ (3 / 2 : ℝ)) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    rw [← summable_nat_add_iff 1] at hsum_p ⊢
    refine hsum_p.congr fun k ↦ ?_
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [errataAssump2A_of_pos (Nat.succ_pos k), errataAssump2C_of_pos (Nat.succ_pos k)]
    have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ (1 : ℝ) := Real.rpow_pos_of_pos hk_pos _
    have h2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hk_pos _
    have heq : (((1 / 2 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (1 : ℝ)) /
        ((1 / 2 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ))) ^ 2 =
        (((k + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (1 : ℝ)) ^ 2 := by
      congr 1; field_simp [h1.ne', h2.ne']
    rw [heq, ← Real.rpow_sub hk_pos, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hk_pos.le,
      one_div, ← Real.rpow_neg hk_pos.le]
    congr 1; norm_num

/-- Symmetric rare-spike noise value on `Fin (2 * (k + 1))`:
`0 ↦ +√(k + 1)`, `1 ↦ -√(k + 1)`, and `m ≥ 2 ↦ (-1)^m`. -/
@[expose] noncomputable def errataEpsVal (k m : ℕ) : ℝ :=
  if m = 0 then Real.sqrt (k + 1) else
    if m = 1 then -Real.sqrt (k + 1) else
      if Even m then 1 else -1

/-- Definitional formula for `errataEpsVal`. -/
lemma errataEpsVal_def (k m : ℕ) :
    errataEpsVal k m =
      if m = 0 then Real.sqrt (k + 1) else
        if m = 1 then -Real.sqrt (k + 1) else
          if Even m then 1 else -1 :=
  rfl

/-- Rare-spike additive measurement noise `ε_k^+` at coordinate `(k, 1)`. -/
@[expose] noncomputable def errataAssump2EpsPlus (k : ℕ) (ω : ErrataAssump2Omega) : ℝ :=
  errataEpsVal k (ω (k, 1)).val

/-- Definitional formula for `errataAssump2EpsPlus`. -/
lemma errataAssump2EpsPlus_def (k : ℕ) (ω : ErrataAssump2Omega) :
    errataAssump2EpsPlus k ω = errataEpsVal k (ω (k, 1)).val :=
  rfl

/-- Zero second measurement noise `ε_k^- = 0`. -/
@[expose] def errataAssump2EpsMinus (_ : ℕ) (_ : ErrataAssump2Omega) : ℝ := 0

/-- Definitional formula for `errataAssump2EpsMinus`. -/
@[simp] lemma errataAssump2EpsMinus_def (k : ℕ) (ω : ErrataAssump2Omega) :
    errataAssump2EpsMinus k ω = 0 :=
  rfl

/-- 1D Rademacher perturbation `ξ_k ∈ {-1, 1}` built from `(k, 0)`. -/
@[expose] noncomputable def errataAssump2Xi (k : ℕ) (ω : ErrataAssump2Omega) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![if (ω (k, 0)).val = 0 then (1 : ℝ) else -1]

/-- Definitional formula for `errataAssump2Xi`. -/
lemma errataAssump2Xi_def (k : ℕ) (ω : ErrataAssump2Omega) :
    errataAssump2Xi k ω = WithLp.toLp 2 ![if (ω (k, 0)).val = 0 then (1 : ℝ) else -1] :=
  rfl

/-- Deterministic 1D half-space tie-breaking selector in `{-1, 1}¹`. -/
@[expose] noncomputable def pickHalfSpace1 (v : EuclideanSpace ℝ (Fin 1)) (u : ℕ) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![if 0 < v 0 then 1 else if v 0 < 0 then -1 else if u = 0 then 1 else -1]

/-- Definitional formula for `pickHalfSpace1`. -/
lemma pickHalfSpace1_def (v : EuclideanSpace ℝ (Fin 1)) (u : ℕ) :
    pickHalfSpace1 v u =
      WithLp.toLp 2 ![if 0 < v 0 then 1 else if v 0 < 0 then -1 else if u = 0 then 1 else -1] :=
  rfl

/-- Gradient estimator `ĝ_k` along `errataAssump2XHat`. -/
@[expose] noncomputable def errataAssump2GHat (x : EuclideanSpace ℝ (Fin 1)) (k : ℕ)
    (ω : ErrataAssump2Omega) : EuclideanSpace ℝ (Fin 1) :=
  spsaGradEst
    (errataLogCoshF (x + errataAssump2C k • errataAssump2Xi k ω) + errataAssump2EpsPlus k ω)
    (errataLogCoshF (x - errataAssump2C k • errataAssump2Xi k ω) + errataAssump2EpsMinus k ω)
    (errataAssump2C k) (errataAssump2Xi k ω)

/-- Definitional formula for `errataAssump2GHat`. -/
lemma errataAssump2GHat_def (x : EuclideanSpace ℝ (Fin 1)) (k : ℕ) (ω : ErrataAssump2Omega) :
    errataAssump2GHat x k ω =
      spsaGradEst
        (errataLogCoshF (x + errataAssump2C k • errataAssump2Xi k ω) + errataAssump2EpsPlus k ω)
        (errataLogCoshF (x - errataAssump2C k • errataAssump2Xi k ω) + errataAssump2EpsMinus k ω)
        (errataAssump2C k) (errataAssump2Xi k ω) :=
  rfl

/-- SPSA1-A iterates `x̂_k` starting at `0` for the Assumption 2 counterexample. -/
@[expose] noncomputable def errataAssump2XHat : ℕ → ErrataAssump2Omega → EuclideanSpace ℝ (Fin 1)
  | 0 => fun _ ↦ 0
  | k + 1 => fun ω ↦
      let x := errataAssump2XHat k ω
      let g := errataAssump2GHat x k ω
      spsa1AStep x g (pickHalfSpace1 g (ω (k, 2)).val) (errataAssump2A k)

/-- Initial iterate `errataAssump2XHat 0 ω = 0`. -/
@[simp] lemma errataAssump2XHat_zero (ω : ErrataAssump2Omega) : errataAssump2XHat 0 ω = 0 :=
  rfl

/-- Recursive update for `errataAssump2XHat (k + 1)`. -/
lemma errataAssump2XHat_succ (k : ℕ) (ω : ErrataAssump2Omega) :
    errataAssump2XHat (k + 1) ω =
      spsa1AStep (errataAssump2XHat k ω) (errataAssump2GHat (errataAssump2XHat k ω) k ω)
        (pickHalfSpace1 (errataAssump2GHat (errataAssump2XHat k ω) k ω) (ω (k, 2)).val)
        (errataAssump2A k) :=
  rfl

/-- Gradient estimator `ĝ_k(x̂_k)` along `errataAssump2XHat`. -/
@[expose] noncomputable def errataAssump2GProcess (k : ℕ) (ω : ErrataAssump2Omega) :
    EuclideanSpace ℝ (Fin 1) :=
  errataAssump2GHat (errataAssump2XHat k ω) k ω

/-- Definitional formula for `errataAssump2GProcess`. -/
lemma errataAssump2GProcess_def (k : ℕ) (ω : ErrataAssump2Omega) :
    errataAssump2GProcess k ω = errataAssump2GHat (errataAssump2XHat k ω) k ω :=
  rfl

/-- Half-space draw `ξ̂_k` along `errataAssump2XHat`. -/
@[expose] noncomputable def errataAssump2XiHat (k : ℕ) (ω : ErrataAssump2Omega) :
    EuclideanSpace ℝ (Fin 1) :=
  pickHalfSpace1 (errataAssump2GProcess k ω) (ω (k, 2)).val

/-- Definitional formula for `errataAssump2XiHat`. -/
lemma errataAssump2XiHat_def (k : ℕ) (ω : ErrataAssump2Omega) :
    errataAssump2XiHat k ω = pickHalfSpace1 (errataAssump2GProcess k ω) (ω (k, 2)).val :=
  rfl

/-- Joint independence of all coordinates `errataAssump2Coord` under `errataAssump2P`. -/
lemma errataAssump2Coord_iIndepFun :
    ProbabilityTheory.iIndepFun errataAssump2Coord errataAssump2P :=
  ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id

private lemma errataEpsVal_tail_sum (k : ℕ) :
    ∑ m ∈ Finset.Ico 2 (2 * (k + 1)), errataEpsVal k m = 0 ∧
      ∑ m ∈ Finset.Ico 2 (2 * (k + 1)), errataEpsVal k m ^ 2 = 2 * (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Ico 2 (2 * (k + 1 + 1)) =
        insert (2 * k + 3) (insert (2 * k + 2) (Finset.Ico 2 (2 * (k + 1)))) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hm1 : 2 * k + 2 ∉ Finset.Ico 2 (2 * (k + 1)) := by simp; omega
    have hm2 : 2 * k + 3 ∉ insert (2 * k + 2) (Finset.Ico 2 (2 * (k + 1))) := by simp; omega
    have hev : errataEpsVal (k + 1) (2 * k + 2) = 1 := by
      have h1 : 2 * k + 2 ≠ 1 := by omega
      have he : Even (2 * k + 2) := ⟨k + 1, by ring⟩
      simp [errataEpsVal, h1, he]
    have hod : errataEpsVal (k + 1) (2 * k + 3) = -1 := by
      have h1 : 2 * k + 3 ≠ 1 := by omega
      have ho : ¬ Even (2 * k + 3) := by rintro ⟨r, hr⟩; omega
      simp [errataEpsVal, h1, ho]
    have hcong : ∀ m ∈ Finset.Ico 2 (2 * (k + 1)), errataEpsVal (k + 1) m = errataEpsVal k m :=
      fun m hm ↦ by
        have hlt : 2 ≤ m := (Finset.mem_Ico.mp hm).1
        have h0 : m ≠ 0 := by omega
        have h1 : m ≠ 1 := by omega
        simp [errataEpsVal, h0, h1]
    have hs1 : ∑ m ∈ Finset.Ico 2 (2 * (k + 1)), errataEpsVal (k + 1) m =
        ∑ m ∈ Finset.Ico 2 (2 * (k + 1)), errataEpsVal k m :=
      Finset.sum_congr rfl hcong
    have hs2 : ∑ m ∈ Finset.Ico 2 (2 * (k + 1)), errataEpsVal (k + 1) m ^ 2 =
        ∑ m ∈ Finset.Ico 2 (2 * (k + 1)), errataEpsVal k m ^ 2 :=
      Finset.sum_congr rfl fun m hm ↦ by rw [hcong m hm]
    rw [hsplit, Finset.sum_insert hm2, Finset.sum_insert hm1, Finset.sum_insert hm2,
      Finset.sum_insert hm1, hev, hod, hs1, hs2]
    constructor
    · linarith [ih.1]
    · push_cast; norm_num; linarith [ih.2]

private lemma errataEpsVal_fin_sums (k : ℕ) :
    ∑ m : Fin (errataFactorCard (k, 1)), errataEpsVal k m.val = 0 ∧
      ∑ m : Fin (errataFactorCard (k, 1)), errataEpsVal k m.val ^ 2 = 4 * (k : ℝ) + 2 := by
  have hcard : errataFactorCard (k, 1) = 2 * (k + 1) := by simp [errataFactorCard]
  have hrange : ∀ f : ℕ → ℝ,
      ∑ m : Fin (errataFactorCard (k, 1)), f m.val = ∑ m ∈ Finset.range (2 * (k + 1)), f m :=
    fun f ↦ (Fin.sum_univ_eq_sum_range f (errataFactorCard (k, 1))).trans (by rw [hcard])
  have hsplit : Finset.range (2 * (k + 1)) =
      insert 0 (insert 1 (Finset.Ico 2 (2 * (k + 1)))) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h01 : (0 : ℕ) ∉ insert (1 : ℕ) (Finset.Ico 2 (2 * (k + 1))) := by simp
  have h12 : (1 : ℕ) ∉ Finset.Ico 2 (2 * (k + 1)) := by simp
  have hv0 : errataEpsVal k 0 = Real.sqrt (k + 1) := by simp [errataEpsVal]
  have hv1 : errataEpsVal k 1 = -Real.sqrt (k + 1) := by simp [errataEpsVal]
  have hsq : Real.sqrt (k + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
  rw [hrange (errataEpsVal k), hrange (fun m ↦ errataEpsVal k m ^ 2), hsplit,
    Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_insert h01, Finset.sum_insert h12,
    hv0, hv1, (errataEpsVal_tail_sum k).1, (errataEpsVal_tail_sum k).2]
  constructor
  · ring
  · rw [neg_sq, hsq]; ring

/-- Expectation formula for any real-valued function of the `(k, 1)` rare-spike coordinate. -/
lemma errataEps_coord_integral (k : ℕ) (g : ℕ → ℝ) :
    ∫ ω, g (ω (k, 1)).val ∂errataAssump2P =
      (2 * ((k : ℝ) + 1))⁻¹ * ∑ m : Fin (errataFactorCard (k, 1)), g m.val := by
  have heval : errataAssump2P.map (fun ω : ErrataAssump2Omega ↦ ω (k, 1)) =
      errataCoordMeas (k, 1) := by
    rw [errataAssump2P]; exact Measure.infinitePi_map_eval errataCoordMeas (k, 1)
  have hcard : (Fintype.card (Fin (errataFactorCard (k, 1))) : ℝ) = 2 * ((k : ℝ) + 1) := by
    simp [errataFactorCard]
  have hm1 : AEMeasurable (fun ω : ErrataAssump2Omega ↦ ω (k, 1)) errataAssump2P :=
    (errata_pi_apply_meas (k, 1)).aemeasurable
  have hm2 : AEStronglyMeasurable (fun m : Fin (errataFactorCard (k, 1)) ↦ g m.val)
      (errataAssump2P.map fun ω : ErrataAssump2Omega ↦ ω (k, 1)) :=
    (Measurable.of_discrete : Measurable fun m : Fin (errataFactorCard (k, 1)) ↦
      g m.val).aestronglyMeasurable
  have hid : ∫ ω : ErrataAssump2Omega, g (ω (k, 1)).val ∂errataAssump2P =
      ∫ m : Fin (errataFactorCard (k, 1)), g m.val
        ∂(errataAssump2P.map fun ω : ErrataAssump2Omega ↦ ω (k, 1)) :=
    (integral_map hm1 hm2).symm
  rw [hid, heval, errataCoordMeas, TauCeti.Probability.integral_uniformOn_univ, hcard,
    smul_eq_mul]

/-- Exact mean `0` and second moment `2 - 1/(k + 1)` of `errataAssump2EpsPlus k`. -/
theorem errataEpsPlus_moments (k : ℕ) :
    ∫ ω, errataAssump2EpsPlus k ω ∂errataAssump2P = 0 ∧
      ∫ ω, errataAssump2EpsPlus k ω ^ 2 ∂errataAssump2P = 2 - 1 / ((k : ℝ) + 1) := by
  have h1 := errataEps_coord_integral k (errataEpsVal k)
  have h2 := errataEps_coord_integral k (fun m ↦ errataEpsVal k m ^ 2)
  change ∫ ω, errataAssump2EpsPlus k ω ∂errataAssump2P = _ at h1
  change ∫ ω, errataAssump2EpsPlus k ω ^ 2 ∂errataAssump2P = _ at h2
  rw [(errataEpsVal_fin_sums k).1, mul_zero] at h1
  rw [(errataEpsVal_fin_sums k).2] at h2
  refine ⟨h1, h2.trans ?_⟩
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk1]; ring

/-- 1D Rademacher law of `errataAssump2Xi k` under `errataAssump2P`. -/
theorem errataAssump2_xi_law (k : ℕ) :
    errataAssump2P.map (fun ω ↦ (errataAssump2Xi k ω).ofLp) = rademacherSignVecMeasure 1 := by
  classical
  let sgn : Fin (errataFactorCard (k, 0)) → ℝ := fun b ↦ if b.val = 0 then 1 else -1
  have hsgn_map : (errataCoordMeas (k, 0)).map sgn = TauCeti.Probability.rademacherMeasure := by
    rw [TauCeti.Probability.rademacherMeasure_eq]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (Measurable.of_discrete : Measurable sgn) hs, errataCoordMeas,
      ProbabilityTheory.uniformOn_univ]
    have hcard : errataFactorCard (k, 0) = 2 := by simp [errataFactorCard]
    have hcount : ∀ t : Finset (Fin (errataFactorCard (k, 0))),
        Measure.count (t : Set (Fin (errataFactorCard (k, 0)))) = (t.card : ℝ≥0∞) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a u ha ih =>
        rw [Finset.coe_insert, Set.insert_eq,
          measure_union (Set.disjoint_singleton_left.mpr ha) (Finset.measurableSet u),
          Measure.count_singleton, ih, Finset.card_insert_of_notMem ha, Nat.cast_add,
          Nat.cast_one, add_comm]
    let t : Finset (Fin (errataFactorCard (k, 0))) := Finset.univ.filter fun b ↦ sgn b ∈ s
    have ht : sgn ⁻¹' s = (t : Set _) := by ext b; simp [t]
    rw [ht, hcount t, Fintype.card_fin]
    have hdenom : ((errataFactorCard (k, 0) : ℕ) : ℝ≥0∞) = 2 := by rw [hcard]; norm_num
    rw [hdenom]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ hs]
    have hb0 : ∀ b : Fin (errataFactorCard (k, 0)), b.val = 0 ∨ b.val = 1 := fun b ↦ by omega
    by_cases h1 : (1 : ℝ) ∈ s <;> by_cases hm1 : (-1 : ℝ) ∈ s
    · have htu : t = Finset.univ := by
        ext b; simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        dsimp only [sgn]; split_ifs <;> assumption
      rw [htu, Finset.card_univ, Fintype.card_fin, hdenom, Set.indicator_of_mem h1,
        Set.indicator_of_mem hm1]
      norm_num; rw [ENNReal.div_self (by norm_num) (by norm_num), ← one_div, ENNReal.add_halves]
    · have htc : t.card = 1 := by
        have hteq : t = Finset.univ.filter fun b : Fin (errataFactorCard (k, 0)) ↦ b.val = 0 := by
          ext b; simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, sgn]
          split_ifs with hb <;> simp [hb, h1, hm1]
        rw [hteq]
        have heq : Finset.univ.filter (fun b : Fin (errataFactorCard (k, 0)) ↦ b.val = 0) =
            {⟨0, by rw [hcard]; omega⟩} := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
        rw [heq, Finset.card_singleton]
      rw [htc, Set.indicator_of_mem h1, Set.indicator_of_notMem hm1]
      norm_num [ENNReal.div_eq_inv_mul]
    · have htc : t.card = 1 := by
        have hteq : t = Finset.univ.filter fun b : Fin (errataFactorCard (k, 0)) ↦ b.val = 1 := by
          ext b; simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, sgn]
          rcases hb0 b with hb | hb <;> simp [hb, h1, hm1]
        rw [hteq]
        have heq : Finset.univ.filter (fun b : Fin (errataFactorCard (k, 0)) ↦ b.val = 1) =
            {⟨1, by rw [hcard]; omega⟩} := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
        rw [heq, Finset.card_singleton]
      rw [htc, Set.indicator_of_notMem h1, Set.indicator_of_mem hm1]
      norm_num [ENNReal.div_eq_inv_mul]
    · have hte : t = ∅ := by
        ext b; simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, sgn]
        split_ifs <;> assumption
      rw [hte, Finset.card_empty, Set.indicator_of_notMem h1, Set.indicator_of_notMem hm1]
      simp
  have heq : (fun ω : ErrataAssump2Omega ↦ (errataAssump2Xi k ω).ofLp) =
      (fun (r : ℝ) (_ : Fin 1) ↦ r) ∘ (sgn ∘ fun ω ↦ ω (k, 0)) := funext fun _ ↦ by
    ext i; fin_cases i; rfl
  have heval : errataAssump2P.map (fun ω : ErrataAssump2Omega ↦ ω (k, 0)) =
      errataCoordMeas (k, 0) := by
    rw [errataAssump2P]; exact Measure.infinitePi_map_eval errataCoordMeas (k, 0)
  have hm1 : Measurable (fun ω : ErrataAssump2Omega ↦ ω (k, 0)) := errata_pi_apply_meas (k, 0)
  have hm2 : Measurable sgn := Measurable.of_discrete
  have hm3 : Measurable (fun (r : ℝ) (_ : Fin 1) ↦ r) := measurable_pi_iff.mpr fun _ ↦ measurable_id
  rw [heq, ← Measure.map_map hm3 (hm2.comp hm1), ← Measure.map_map hm2 hm1, heval, hsgn_map,
    rademacherSignVecMeasure_def]
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hm3 (.univ_pi hs), Fin.prod_univ_one]
  congr 1; ext r; simp

end Papers.arxiv_2203_03075
