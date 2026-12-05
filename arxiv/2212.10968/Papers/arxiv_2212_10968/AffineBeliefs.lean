module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Marcos M. Vasconcelos, "Strategic
   multi-task coordination over regular networks of robots with limited computation and
   communication capabilities", arXiv:2212.10968 (v1), https://arxiv.org/abs/2212.10968.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10968.ConditionalPayoffs

/-!
# Affine-Strategy Neighbor Beliefs and Exact Best-Response Optimality

This module formalizes agent `i`'s conditional belief on neighbors playing affine coordination
strategies (Section IV-A, Equations (17)–(22)), the best-response inequalities for general and
homogeneous regular networks (Sections IV-B & IV-C, Equations (23)–(27)), and exact optimality of
`affineBestResponse` in `expectedPayoff` for `arXiv:2212.10968v1`, in Lean with standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2212_10968.GaussianGameParams.affineNoiseScale`,
  `affinePosteriorVarReal`, `affinePosteriorVar`, `affineBeliefArg`, `affineBeliefIntegral`,
  `affineBelief`: Noise scale, auxiliary posterior variance, standardized argument, 2D integral
  belief, and 1D Gaussian expectation belief.
* `Papers.arxiv_2212_10968.prob_affineStrategy_eq_task1_given_theta`,
  `neighborBelief_affineStrategy_eq_integral`, `posteriorMeasure_map_affineResidual`,
  `affineBeliefIntegral_eq_affineBelief`, `neighborBelief_affineStrategy_eq`,
  `affineBelief_eq_stdNormalCdf`: Exact equivalence between `neighborBelief`,
  `affineBeliefIntegral`, `affineBelief`, and `stdNormalCdf`.
* `Papers.arxiv_2212_10968.bestResponse_affine_ineq_iff`,
  `bestResponse_regular_homogeneous_iff`, `affineBestResponse`,
  `expectedPayoff_le_affineBestResponse`, `isBestResponseOn_affineBestResponse`: Best-response
  threshold characterizations and exact optimality in `expectedPayoff` /
  `GameTheory.IsBestResponseOn`.

## Source correspondence

* Section IV-A, Equations (17)–(22): `GaussianGameParams.affineNoiseScale`,
  `affinePosteriorVarReal`, `affinePosteriorVar`, `affineBeliefArg`, `affineBeliefIntegral`,
  `affineBelief`, `affineBeliefIntegral_eq_affineBelief`, `affineBelief_eq_stdNormalCdf`.
* Section IV-B, Equation (23): `bestResponse_affine_ineq_iff`, `affineBestResponse`,
  `expectedPayoff_le_affineBestResponse`.
* Section IV-C, Equations (24)–(27): `bestResponse_regular_homogeneous_iff`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology NNReal ENNReal BigOperators Matrix

namespace Papers.arxiv_2212_10968

namespace GaussianGameParams

/-- Noise scale `√((λ_1 * α_1)^2 + (λ_2 * α_2)^2)` of an opponent's affine coordination strategy
with weight vector `lam`. -/
def affineNoiseScale (P : GaussianGameParams) (lam : Fin 2 → ℝ) : ℝ :=
  √((lam 0 * P.α 0) ^ 2 + (lam 1 * P.α 1) ^ 2)

theorem affineNoiseScale_def (P : GaussianGameParams) (lam : Fin 2 → ℝ) :
    P.affineNoiseScale lam = √((lam 0 * P.α 0) ^ 2 + (lam 1 * P.α 1) ^ 2) := (rfl)

theorem affineNoiseScale_nonneg (P : GaussianGameParams) (lam : Fin 2 → ℝ) :
    0 ≤ P.affineNoiseScale lam := by
  rw [affineNoiseScale_def]
  exact Real.sqrt_nonneg _

@[simp]
theorem sq_affineNoiseScale (P : GaussianGameParams) (lam : Fin 2 → ℝ) :
    P.affineNoiseScale lam ^ 2 = (lam 0 * P.α 0) ^ 2 + (lam 1 * P.α 1) ^ 2 := by
  rw [affineNoiseScale_def]
  exact Real.sq_sqrt (by positivity)

theorem affineNoiseScale_pos_of_ne_zero (P : GaussianGameParams) {lam : Fin 2 → ℝ}
    (hlam : lam ≠ 0) : 0 < P.affineNoiseScale lam := by
  rw [affineNoiseScale_def, Real.sqrt_pos]
  have hne : lam 0 ≠ 0 ∨ lam 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hlam
    ext t
    fin_cases t <;> simp [h]
  rcases hne with h0 | h1
  · have : 0 < (lam 0 * P.α 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero h0 (P.hα 0).ne')
    linarith [sq_nonneg (lam 1 * P.α 1)]
  · have : 0 < (lam 1 * P.α 1) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero h1 (P.hα 1).ne')
    linarith [sq_nonneg (lam 0 * P.α 0)]

theorem affineNoiseScale_ne_zero_of_ne_zero (P : GaussianGameParams) {lam : Fin 2 → ℝ}
    (hlam : lam ≠ 0) : P.affineNoiseScale lam ≠ 0 :=
  (P.affineNoiseScale_pos_of_ne_zero hlam).ne'

/-- Variance `((λ_1 * σ̃_1)^2 + (λ_2 * σ̃_2)^2) / ((λ_1 * α_1)^2 + (λ_2 * α_2)^2)` of the auxiliary
Gaussian random variable `W_j` in the affine-strategy belief formula. -/
def affinePosteriorVarReal (P : GaussianGameParams) (lam : Fin 2 → ℝ) : ℝ :=
  ((lam 0 * P.posteriorStdDev 0) ^ 2 + (lam 1 * P.posteriorStdDev 1) ^ 2) /
    ((lam 0 * P.α 0) ^ 2 + (lam 1 * P.α 1) ^ 2)

theorem affinePosteriorVarReal_def (P : GaussianGameParams) (lam : Fin 2 → ℝ) :
    P.affinePosteriorVarReal lam =
      ((lam 0 * P.posteriorStdDev 0) ^ 2 + (lam 1 * P.posteriorStdDev 1) ^ 2) /
        ((lam 0 * P.α 0) ^ 2 + (lam 1 * P.α 1) ^ 2) := (rfl)

theorem affinePosteriorVarReal_nonneg (P : GaussianGameParams) (lam : Fin 2 → ℝ) :
    0 ≤ P.affinePosteriorVarReal lam := by
  rw [affinePosteriorVarReal_def]
  positivity

/-- Variance of `W_j` as a nonnegative real `ℝ≥0`. -/
def affinePosteriorVar (P : GaussianGameParams) (lam : Fin 2 → ℝ) : ℝ≥0 :=
  ⟨P.affinePosteriorVarReal lam, P.affinePosteriorVarReal_nonneg lam⟩

theorem affinePosteriorVar_def (P : GaussianGameParams) (lam : Fin 2 → ℝ) :
    P.affinePosteriorVar lam =
      ⟨P.affinePosteriorVarReal lam, P.affinePosteriorVarReal_nonneg lam⟩ := (rfl)

@[simp]
theorem coe_affinePosteriorVar (P : GaussianGameParams) (lam : Fin 2 → ℝ) :
    (P.affinePosteriorVar lam : ℝ) = P.affinePosteriorVarReal lam := (rfl)

/-- Standardized threshold shift
`(τ - d_1 * λ_1 * y_1 - d_2 * λ_2 * y_2) / √((λ_1 α_1)^2 + (λ_2 α_2)^2)`
in the affine-strategy belief formula. -/
def affineBeliefArg (P : GaussianGameParams) (lam : Fin 2 → ℝ) (τ : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  (τ - P.posteriorShrinkage 0 * lam 0 * y 0 - P.posteriorShrinkage 1 * lam 1 * y 1) /
    P.affineNoiseScale lam

theorem affineBeliefArg_def (P : GaussianGameParams) (lam : Fin 2 → ℝ) (τ : ℝ) (y : Fin 2 → ℝ) :
    P.affineBeliefArg lam τ y =
      (τ - P.posteriorShrinkage 0 * lam 0 * y 0 - P.posteriorShrinkage 1 * lam 1 * y 1) /
        P.affineNoiseScale lam := (rfl)

/-- 2D posterior integral representation of agent `i`'s belief `π_{ij}(y^{(i)})` that neighbor `j`
(using affine strategy `(lam, τ)`) selects `task1`. -/
def affineBeliefIntegral (P : GaussianGameParams) (lam : Fin 2 → ℝ) (τ : ℝ)
    (y : Fin 2 → ℝ) : ℝ :=
  ∫ θ, stdNormalCdf ((τ - (lam 0 * θ 0 + lam 1 * θ 1)) / P.affineNoiseScale lam)
    ∂P.posteriorMeasure y

theorem affineBeliefIntegral_def (P : GaussianGameParams) (lam : Fin 2 → ℝ) (τ : ℝ)
    (y : Fin 2 → ℝ) :
    P.affineBeliefIntegral lam τ y =
      ∫ θ, stdNormalCdf ((τ - (lam 0 * θ 0 + lam 1 * θ 1)) / P.affineNoiseScale lam)
        ∂P.posteriorMeasure y := (rfl)

/-- 1D Gaussian expectation representation `E[Φ(affineBeliefArg - W_j)]` of agent `i`'s belief
`π_{ij}(y^{(i)})` on the action of a neighbor `j` using affine strategy `(lam, τ)`. -/
def affineBelief (P : GaussianGameParams) (lam : Fin 2 → ℝ) (τ : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  ∫ w, stdNormalCdf (P.affineBeliefArg lam τ y - w)
    ∂gaussianReal 0 (P.affinePosteriorVar lam)

theorem affineBelief_def (P : GaussianGameParams) (lam : Fin 2 → ℝ) (τ : ℝ) (y : Fin 2 → ℝ) :
    P.affineBelief lam τ y =
      ∫ w, stdNormalCdf (P.affineBeliefArg lam τ y - w)
        ∂gaussianReal 0 (P.affinePosteriorVar lam) := (rfl)

end GaussianGameParams

/-- Conditional probability that an opponent using `affineStrategy lam τ` chooses `task1` given
task difficulties `Θ = θ`, evaluated under `P.noiseVecMeasure`. -/
theorem prob_affineStrategy_eq_task1_given_theta (P : GaussianGameParams) {lam : Fin 2 → ℝ}
    (hlam : lam ≠ 0) (τ : ℝ) (θ : Fin 2 → ℝ) :
    P.noiseVecMeasure.real
      {z : Fin 2 → ℝ | affineStrategy lam τ (fun t ↦ θ t + z t) = task1} =
      stdNormalCdf ((τ - (lam 0 * θ 0 + lam 1 * θ 1)) / P.affineNoiseScale lam) := by
  have hs : 0 < P.affineNoiseScale lam := P.affineNoiseScale_pos_of_ne_zero hlam
  have hlaw : (P.noiseVecMeasure.map
      (fun z : Fin 2 → ℝ ↦ (lam 0 / P.affineNoiseScale lam) * (z 0 - 0) +
        (lam 1 / P.affineNoiseScale lam) * (z 1 - 0))) = gaussianReal 0 1 := by
    rw [GaussianGameParams.noiseVecMeasure_def,
      pi_gaussianReal_map_centered_linear (fun _ ↦ 0) P.noiseVar
        (fun t ↦ lam t / P.affineNoiseScale lam)]
    congr 1
    apply Subtype.ext
    change (lam 0 / P.affineNoiseScale lam) ^ 2 * (P.noiseVar 0 : ℝ) +
      (lam 1 / P.affineNoiseScale lam) ^ 2 * (P.noiseVar 1 : ℝ) = ((1 : ℝ≥0) : ℝ)
    rw [GaussianGameParams.coe_noiseVar, GaussianGameParams.coe_noiseVar, NNReal.coe_one]
    have hsq : P.affineNoiseScale lam ^ 2 = (lam 0 * P.α 0) ^ 2 + (lam 1 * P.α 1) ^ 2 :=
      P.sq_affineNoiseScale lam
    have hs2 : P.affineNoiseScale lam ^ 2 ≠ 0 := (sq_pos_of_pos hs).ne'
    calc (lam 0 / P.affineNoiseScale lam) ^ 2 * P.α 0 ^ 2 +
          (lam 1 / P.affineNoiseScale lam) ^ 2 * P.α 1 ^ 2
        = ((lam 0 * P.α 0) ^ 2 + (lam 1 * P.α 1) ^ 2) / P.affineNoiseScale lam ^ 2 := by ring
      _ = P.affineNoiseScale lam ^ 2 / P.affineNoiseScale lam ^ 2 := by rw [hsq]
      _ = 1 := div_self hs2
  have hset : {z : Fin 2 → ℝ | affineStrategy lam τ (fun t ↦ θ t + z t) = task1} =
      (fun z : Fin 2 → ℝ ↦ (lam 0 / P.affineNoiseScale lam) * (z 0 - 0) +
        (lam 1 / P.affineNoiseScale lam) * (z 1 - 0)) ⁻¹'
        Iic ((τ - (lam 0 * θ 0 + lam 1 * θ 1)) / P.affineNoiseScale lam) := by
    ext z
    simp only [Set.mem_ofPred_eq, affineStrategy_eq_task1_iff, mem_preimage, mem_Iic, sub_zero]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_div_iff_of_pos_right hs]
    constructor <;> intro h <;> linarith
  rw [hset, ← map_measureReal_apply (by fun_prop) measurableSet_Iic, hlaw, ← cdf_eq_real,
    stdNormalCdf_def]

/-- Exact identification of `neighborBelief P (affineStrategy lam τ) y` with
`P.affineBeliefIntegral lam τ y`. -/
theorem neighborBelief_affineStrategy_eq_integral (P : GaussianGameParams) {lam : Fin 2 → ℝ}
    (hlam : lam ≠ 0) (τ : ℝ) (y : Fin 2 → ℝ) :
    neighborBelief P (affineStrategy lam τ) y = P.affineBeliefIntegral lam τ y := by
  rw [neighborBelief_def, GaussianGameParams.affineBeliefIntegral_def]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  exact prob_affineStrategy_eq_task1_given_theta P hlam τ θ

/-- Under the 2D posterior distribution `P.posteriorMeasure y`, the normalized posterior residual
has centered Gaussian law `N(0, affinePosteriorVar lam)`. -/
theorem posteriorMeasure_map_affineResidual (P : GaussianGameParams) (lam : Fin 2 → ℝ)
    (y : Fin 2 → ℝ) :
    (P.posteriorMeasure y).map
      (fun θ : Fin 2 → ℝ ↦
        (lam 0 / P.affineNoiseScale lam) * (θ 0 - P.posteriorMean 0 (y 0)) +
          (lam 1 / P.affineNoiseScale lam) * (θ 1 - P.posteriorMean 1 (y 1))) =
      gaussianReal 0 (P.affinePosteriorVar lam) := by
  rw [GaussianGameParams.posteriorMeasure_def,
    show (fun t ↦ P.posteriorCoordMeasure t (y t)) =
      fun t ↦ gaussianReal (P.posteriorMean t (y t)) (P.posteriorVar t) from
        funext fun t ↦ P.posteriorCoordMeasure_def t (y t),
    pi_gaussianReal_map_centered_linear (fun t ↦ P.posteriorMean t (y t)) P.posteriorVar
      (fun t ↦ lam t / P.affineNoiseScale lam)]
  congr 1
  apply Subtype.ext
  change (lam 0 / P.affineNoiseScale lam) ^ 2 * (P.posteriorVar 0 : ℝ) +
    (lam 1 / P.affineNoiseScale lam) ^ 2 * (P.posteriorVar 1 : ℝ) = (P.affinePosteriorVar lam : ℝ)
  rw [GaussianGameParams.coe_posteriorVar, GaussianGameParams.coe_posteriorVar,
    GaussianGameParams.coe_affinePosteriorVar, GaussianGameParams.affinePosteriorVarReal_def,
    ← P.sq_posteriorStdDev 0, ← P.sq_posteriorStdDev 1, ← P.sq_affineNoiseScale lam]
  ring

/-- **Fundamental Affine-Strategy Belief Reduction** (Equations (17)–(22)): the 2D posterior
integral belief `P.affineBeliefIntegral lam τ y` equals `P.affineBelief lam τ y`. -/
theorem affineBeliefIntegral_eq_affineBelief (P : GaussianGameParams) (lam : Fin 2 → ℝ)
    (τ : ℝ) (y : Fin 2 → ℝ) :
    P.affineBeliefIntegral lam τ y = P.affineBelief lam τ y := by
  rw [GaussianGameParams.affineBeliefIntegral_def, GaussianGameParams.affineBelief_def,
    ← posteriorMeasure_map_affineResidual P lam y, integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ congrArg stdNormalCdf ?_)
  simp only [GaussianGameParams.affineBeliefArg_def, GaussianGameParams.posteriorMean_def]
  ring

/-- Identification of `neighborBelief P (affineStrategy lam τ) y` with `P.affineBelief lam τ y`. -/
theorem neighborBelief_affineStrategy_eq (P : GaussianGameParams) {lam : Fin 2 → ℝ}
    (hlam : lam ≠ 0) (τ : ℝ) (y : Fin 2 → ℝ) :
    neighborBelief P (affineStrategy lam τ) y = P.affineBelief lam τ y :=
  (neighborBelief_affineStrategy_eq_integral P hlam τ y).trans
    (affineBeliefIntegral_eq_affineBelief P lam τ y)

/-- Closed-form Gaussian CDF evaluation of `P.affineBelief lam τ y`. -/
theorem affineBelief_eq_stdNormalCdf (P : GaussianGameParams) (lam : Fin 2 → ℝ)
    (τ : ℝ) (y : Fin 2 → ℝ) :
    P.affineBelief lam τ y =
      stdNormalCdf (P.affineBeliefArg lam τ y / √(1 + P.affinePosteriorVarReal lam)) := by
  rw [GaussianGameParams.affineBelief_def, integral_stdNormalCdf_sub_gaussianReal,
    GaussianGameParams.coe_affinePosteriorVar]

/-- Closed-form Gaussian CDF evaluation of `P.affineBeliefIntegral lam τ y`. -/
theorem affineBeliefIntegral_eq_stdNormalCdf (P : GaussianGameParams) (lam : Fin 2 → ℝ)
    (τ : ℝ) (y : Fin 2 → ℝ) :
    P.affineBeliefIntegral lam τ y =
      stdNormalCdf (P.affineBeliefArg lam τ y / √(1 + P.affinePosteriorVarReal lam)) :=
  (affineBeliefIntegral_eq_affineBelief P lam τ y).trans (affineBelief_eq_stdNormalCdf P lam τ y)

theorem affineBelief_pos (P : GaussianGameParams) (lam : Fin 2 → ℝ) (τ : ℝ) (y : Fin 2 → ℝ) :
    0 < P.affineBelief lam τ y := by
  rw [affineBelief_eq_stdNormalCdf]
  exact stdNormalCdf_pos _

theorem affineBelief_lt_one (P : GaussianGameParams) (lam : Fin 2 → ℝ) (τ : ℝ) (y : Fin 2 → ℝ) :
    P.affineBelief lam τ y < 1 := by
  rw [affineBelief_eq_stdNormalCdf]
  exact stdNormalCdf_lt_one _

@[fun_prop]
theorem measurable_affineBelief (P : GaussianGameParams) (lam : Fin 2 → ℝ) (τ : ℝ) :
    Measurable (P.affineBelief lam τ) := by
  have hfun : P.affineBelief lam τ =
      fun y ↦ stdNormalCdf (P.affineBeliefArg lam τ y / √(1 + P.affinePosteriorVarReal lam)) :=
    funext (affineBelief_eq_stdNormalCdf P lam τ)
  rw [hfun]
  refine measurable_stdNormalCdf.comp ?_
  simp only [GaussianGameParams.affineBeliefArg_def]
  fun_prop

/-- **Best Response to General Affine Profiles** (Equation (23)): when every neighbor `j ∈ N_i`
uses affine strategy `(lam j, τ j)`, choosing `task1` yields conditional expected utility at least
that of `task2` if and only if
`|N_i|/2 + (|N_i|^2/(2N)) (d_1 y_1 - d_2 y_2) ≤ ∑_{j ∈ N_i} P.affineBelief (lam j) (τ j) y`. -/
theorem bestResponse_affine_ineq_iff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : GaussianGameParams) {i : Fin N} (hdeg : 0 < G.degree i)
    (lam : Fin N → Fin 2 → ℝ) (τ : Fin N → ℝ) (y : Fin 2 → ℝ) :
    condExpectedUtilityTask2 G i (fun j ↦ P.affineBelief (lam j) (τ j) y)
        (fun t ↦ P.posteriorMean t (y t)) ≤
      condExpectedUtilityTask1 G i (fun j ↦ P.affineBelief (lam j) (τ j) y)
        (fun t ↦ P.posteriorMean t (y t)) ↔
      (G.degree i : ℝ) / 2 +
        (G.degree i : ℝ) ^ 2 / (2 * (N : ℝ)) *
          (P.posteriorShrinkage 0 * y 0 - P.posteriorShrinkage 1 * y 1) ≤
        ∑ j ∈ G.neighborFinset i, P.affineBelief (lam j) (τ j) y := by
  rw [condExpectedUtilityTask2_le_task1_iff G hdeg]
  simp_rw [GaussianGameParams.posteriorMean_def]

/-- **Best Response to Homogeneous Affine Profiles on Regular Graphs** (Equations (24)–(27)):
on a `K`-regular graph with `0 < K` and density `ρ = K / N`, choosing `task1` against homogeneous
affine strategies `(a, τ)` holds if and only if
`1 / 2 + (ρ / 2) * (d_1 y_1 - d_2 y_2) ≤ P.affineBelief a τ y`. -/
theorem bestResponse_regular_homogeneous_iff {N K : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree K) (hK : 0 < K)
    (P : GaussianGameParams) (i : Fin N) (a : Fin 2 → ℝ) (τ : ℝ) (y : Fin 2 → ℝ) :
    condExpectedUtilityTask2 G i (fun _ ↦ P.affineBelief a τ y)
        (fun t ↦ P.posteriorMean t (y t)) ≤
      condExpectedUtilityTask1 G i (fun _ ↦ P.affineBelief a τ y)
        (fun t ↦ P.posteriorMean t (y t)) ↔
      1 / 2 + (graphDensity N K / 2) *
        (P.posteriorShrinkage 0 * y 0 - P.posteriorShrinkage 1 * y 1) ≤
        P.affineBelief a τ y := by
  have hdeg : 0 < G.degree i := by rw [hreg i]; exact hK
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [bestResponse_affine_ineq_iff G P hdeg (fun _ ↦ a) (fun _ ↦ τ) y]
  simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hreg i, nsmul_eq_mul,
    graphDensity_def]
  have hfactor :
      (K : ℝ) / 2 + (K : ℝ) ^ 2 / (2 * (N : ℝ)) *
          (P.posteriorShrinkage 0 * y 0 - P.posteriorShrinkage 1 * y 1) =
        (K : ℝ) * (1 / 2 + ((K : ℝ) / (N : ℝ) / 2) *
          (P.posteriorShrinkage 0 * y 0 - P.posteriorShrinkage 1 * y 1)) := by
    ring
  rw [hfactor, mul_le_mul_iff_right₀ hKR]

/-- Exact measurable best-response policy of agent `i` against neighbors using affine strategies
`(lam j, τ j)`. -/
def affineBestResponse {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : GaussianGameParams) (i : Fin N) (lam : Fin N → Fin 2 → ℝ) (τ : Fin N → ℝ)
    (y : Fin 2 → ℝ) : TaskId :=
  if condExpectedUtilityTask2 G i (fun j ↦ P.affineBelief (lam j) (τ j) y)
      (fun t ↦ P.posteriorMean t (y t)) ≤
    condExpectedUtilityTask1 G i (fun j ↦ P.affineBelief (lam j) (τ j) y)
      (fun t ↦ P.posteriorMean t (y t)) then task1 else task2

theorem affineBestResponse_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : GaussianGameParams) (i : Fin N) (lam : Fin N → Fin 2 → ℝ) (τ : Fin N → ℝ)
    (y : Fin 2 → ℝ) :
    affineBestResponse G P i lam τ y =
      if condExpectedUtilityTask2 G i (fun j ↦ P.affineBelief (lam j) (τ j) y)
          (fun t ↦ P.posteriorMean t (y t)) ≤
        condExpectedUtilityTask1 G i (fun j ↦ P.affineBelief (lam j) (τ j) y)
          (fun t ↦ P.posteriorMean t (y t)) then task1 else task2 := (rfl)

@[fun_prop]
theorem measurable_affineBestResponse {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : GaussianGameParams) (i : Fin N) (lam : Fin N → Fin 2 → ℝ) (τ : Fin N → ℝ) :
    Measurable (affineBestResponse G P i lam τ) := by
  have hfun : affineBestResponse G P i lam τ = fun y ↦
      if condExpectedUtilityTask2 G i (fun j ↦ P.affineBelief (lam j) (τ j) y)
          (fun t ↦ P.posteriorMean t (y t)) ≤
        condExpectedUtilityTask1 G i (fun j ↦ P.affineBelief (lam j) (τ j) y)
          (fun t ↦ P.posteriorMean t (y t)) then task1 else task2 :=
    funext (affineBestResponse_def G P i lam τ)
  rw [hfun]
  refine Measurable.ite (measurableSet_le ?_ ?_) measurable_const measurable_const
  · simp only [condExpectedUtilityTask2_def, GaussianGameParams.posteriorMean_def]
    refine (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      measurable_const.sub (measurable_affineBelief P (lam j) (τ j)))).sub ?_
    exact measurable_const.mul ((measurable_const.mul (measurable_pi_apply 1)).div_const _)
  · simp only [condExpectedUtilityTask1_def, GaussianGameParams.posteriorMean_def]
    refine (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      measurable_affineBelief P (lam j) (τ j))).sub ?_
    exact measurable_const.mul ((measurable_const.mul (measurable_pi_apply 0)).div_const _)

/-- Exact optimality of `affineBestResponse G P i lam τ` in `expectedPayoff` against an affine
strategy profile `j ↦ affineStrategy (lam j) (τ j)` whenever neighbor weights are nonzero. -/
theorem expectedPayoff_le_affineBestResponse {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : GaussianGameParams) (i : Fin N)
    {lam : Fin N → Fin 2 → ℝ} (hlam : ∀ j ∈ G.neighborFinset i, lam j ≠ 0)
    (τ : Fin N → ℝ) {γ_i : Policy} (hγ_i : Measurable γ_i) :
    expectedPayoff G P i γ_i (fun j ↦ affineStrategy (lam j) (τ j)) ≤
      expectedPayoff G P i (affineBestResponse G P i lam τ)
        (fun j ↦ affineStrategy (lam j) (τ j)) := by
  let Γ : StrategyProfile N := fun j ↦ affineStrategy (lam j) (τ j)
  have hΓ : ∀ j ∈ G.neighborFinset i, Measurable (Γ j) :=
    fun j _ ↦ measurable_affineStrategy (lam j) (τ j)
  rw [expectedPayoff_eq_integral_obsMarginalMeasure G P i hγ_i hΓ,
    expectedPayoff_eq_integral_obsMarginalMeasure G P i
      (measurable_affineBestResponse G P i lam τ) hΓ]
  let u1 (y : Fin 2 → ℝ) :=
    condExpectedUtilityTask1 G i (fun j ↦ neighborBelief P (Γ j) y)
      (fun t ↦ P.posteriorMean t (y t))
  let u2 (y : Fin 2 → ℝ) :=
    condExpectedUtilityTask2 G i (fun j ↦ neighborBelief P (Γ j) y)
      (fun t ↦ P.posteriorMean t (y t))
  have hint1 := integrable_condExpectedUtilityTask1 G P i hΓ
  have hint2 := integrable_condExpectedUtilityTask2 G P i hΓ
  have hint_branch (ψ : Policy) (hψ : Measurable ψ) :
      Integrable (fun y ↦ if ψ y = task1 then u1 y else u2 y) P.obsMarginalMeasure := by
    change Integrable ({y : Fin 2 → ℝ | ψ y = task1}.piecewise u1 u2) P.obsMarginalMeasure
    exact Integrable.piecewise (hψ (measurableSet_singleton task1)).nullMeasurableSet
      hint1.integrableOn hint2.integrableOn
  refine integral_mono (hint_branch γ_i hγ_i)
    (hint_branch (affineBestResponse G P i lam τ) (measurable_affineBestResponse G P i lam τ))
    fun y ↦ ?_
  have hbel (j : Fin N) (hj : j ∈ G.neighborFinset i) :
      neighborBelief P (Γ j) y = P.affineBelief (lam j) (τ j) y :=
    neighborBelief_affineStrategy_eq P (hlam j hj) (τ j) y
  have hu1_eq : u1 y = condExpectedUtilityTask1 G i (fun j ↦ P.affineBelief (lam j) (τ j) y)
      (fun t ↦ P.posteriorMean t (y t)) := by
    simp only [u1, condExpectedUtilityTask1_def]
    congr 2
    exact Finset.sum_congr rfl hbel
  have hu2_eq : u2 y = condExpectedUtilityTask2 G i (fun j ↦ P.affineBelief (lam j) (τ j) y)
      (fun t ↦ P.posteriorMean t (y t)) := by
    simp only [u2, condExpectedUtilityTask2_def]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hbel j hj]
  rw [affineBestResponse_def, ← hu1_eq, ← hu2_eq]
  by_cases hcond : u2 y ≤ u1 y
  · simp only [hcond, ↓reduceIte]
    split_ifs <;> linarith
  · have hlt : u1 y < u2 y := not_le.mp hcond
    simp only [hcond, ↓reduceIte, task2_ne_task1]
    split_ifs <;> linarith

/-- Bridge identifying `affineBestResponse` as a constrained best response in
`GameTheory.IsBestResponseOn` over measurable policies. -/
theorem isBestResponseOn_affineBestResponse {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : GaussianGameParams) (i : Fin N)
    {lam : Fin N → Fin 2 → ℝ} (hlam : ∀ j ∈ G.neighborFinset i, lam j ≠ 0)
    (τ : Fin N → ℝ) :
    GameTheory.IsBestResponseOn (fun _ : Fin N ↦ {γ : Policy | Measurable γ})
      (fun k Γ' ↦ expectedPayoff G P k (Γ' k) Γ') i
      (fun j ↦ affineStrategy (lam j) (τ j)) (affineBestResponse G P i lam τ) := by
  rw [GameTheory.isBestResponseOn_iff]
  refine ⟨measurable_affineBestResponse G P i lam τ, fun γ hγ ↦ ?_⟩
  simpa only [Function.update_self, expectedPayoff_update_self] using
    expectedPayoff_le_affineBestResponse G P i hlam τ hγ

end Papers.arxiv_2212_10968
