module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayak Bhattacharjee, Vikash Kumar Dubey,
   Archan Mukhopadhyay, Sagar Chakraborty, "Periodic orbits in deterministic discrete-time
   evolutionary game dynamics: An information-theoretic perspective", arXiv:2210.00520 (v1),
   https://arxiv.org/abs/2210.00520, DOI: https://doi.org/10.1103/PhysRevE.107.064405. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2210_00520.OrbitDefs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fixed-Point Reductions, KL Divergence Bounds, and Local Asymptotic Stability

This module establishes the fixed-point theory of Section II of `arXiv:2210.00520v1`:

1. Map reductions between replicator, incentive, `q`-deformed replicator, and escort-incentive
   dynamics, simplex sum preservation, equivalence of stability criteria (`ESS`, `ISS`, `EISS`),
   and binary-simplex scalar reduction with iteration commutation.
2. Time derivative of the discrete Kullback–Leibler divergence along the continuous-time incentive
   dynamic and its strict negativity under the ISS inequality.
3. Discrete-time KL divergence change `Δ D_KL(x̂ ‖ x)` for arbitrary finite strategy sets via
   Jensen's inequality, showing that decreasing KL divergence implies the ISS (and ESS) inequality.
4. One-dimensional local asymptotic stability from the linear contraction criterion `|T'(x̂)| < 1`,
   the local restoring-sign property `(x̂ - x)(T x - x) > 0`, and the resulting implications from
   local asymptotic stability to `EISS`, `ISS`, and `ESS` for two-strategy games.

## Main declarations

- `Papers.arxiv_2210_00520.incentiveMap_replicatorIncentive`,
  `Papers.arxiv_2210_00520.escortIncentiveMap_id`,
  `Papers.arxiv_2210_00520.escortIncentiveMap_qReplicator`,
  `Papers.arxiv_2210_00520.qReplicatorMap_one`: evolutionary map reductions.
- `Papers.arxiv_2210_00520.sum_replicatorMap_eq_one`,
  `Papers.arxiv_2210_00520.sum_incentiveMap_eq_one`,
  `Papers.arxiv_2210_00520.sum_escortIncentiveMap_eq_one`: affine simplex preservation.
- `Papers.arxiv_2210_00520.isISS_replicatorIncentive_iff_isESS`,
  `Papers.arxiv_2210_00520.isEISS_id_iff_isISS`: reductions among `ESS`, `ISS`, and `EISS`.
- `Papers.arxiv_2210_00520.hasDerivAt_discreteKLDiv_incentive`,
  `Papers.arxiv_2210_00520.deriv_discreteKLDiv_incentive_neg_of_iss`: continuous-time KL
  derivative for incentive dynamics.
- `Papers.arxiv_2210_00520.klDivDiff_eq_neg_sum_log_ratio`,
  `Papers.arxiv_2210_00520.klDivDiff_incentive_eq`,
  `Papers.arxiv_2210_00520.klDivDiff_incentive_ge_neg_log`,
  `Papers.arxiv_2210_00520.iss_ineq_of_klDivDiff_neg`,
  `Papers.arxiv_2210_00520.ess_ineq_of_klDivDiff_replicator_neg`: discrete-time KL divergence
  bounds and implication to ISS / ESS.
- `Papers.arxiv_2210_00520.isLocallyAsymptoticallyStable_of_abs_deriv_lt_one`,
  `Papers.arxiv_2210_00520.mul_sub_pos_of_isLocallyAsymptoticallyStable`,
  `Papers.arxiv_2210_00520.isEISS_of_isLocallyAsymptoticallyStable_two`,
  `Papers.arxiv_2210_00520.isISS_of_isLocallyAsymptoticallyStable_two`,
  `Papers.arxiv_2210_00520.isESS_of_isLocallyAsymptoticallyStable_two`: one-dimensional local
  asymptotic stability and two-strategy EISS / ISS / ESS implications.

## Source correspondence

Source file: `pre_resub2.tex` (`arXiv:2210.00520v1`):
- Sec. II.A (Table , Eq. , Eq. ,
  Eq. , Eq. ).
- Sec. II.B (Eq. , Eq. , Table ,
  Eq. ).

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open ProbabilityTheory InformationTheory GameTheory Dynamics Filter Topology

namespace Papers.arxiv_2210_00520

section MapReductions

variable {ι : Type*}

/-- The incentive map with replicator incentive `φ_i(x) = x_i f_i(x)` coincides with the
discrete-time replicator map. -/
theorem incentiveMap_replicatorIncentive [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    incentiveMap (replicatorIncentive f) x = replicatorMap f x := by
  ext i
  simp only [incentiveMap_apply, replicatorIncentive_apply, replicatorMap_apply]
  ring

/-- For any probability distribution `x`, the escort-incentive map with identity escort `σ = id`
reduces to the incentive map. -/
theorem escortIncentiveMap_id [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) {x : ι → ℝ}
    (hx : IsProbDist x) :
    escortIncentiveMap φ id x = incentiveMap φ x := by
  ext i
  simp only [escortIncentiveMap_apply, escortDist_apply, id_eq, hx.sum_eq_one, div_one,
    incentiveMap_apply]

/-- The escort-incentive map with `q`-replicator incentive `φ_i(x) = x_i^q f_i(x)` and escort
`σ(u) = u^q` coincides with the `q`-deformed replicator map. -/
theorem escortIncentiveMap_qReplicator [Fintype ι] (q : ℝ) (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    escortIncentiveMap (qReplicatorIncentive q f) (fun u ↦ u ^ q) x = qReplicatorMap q f x := by
  ext i
  simp only [escortIncentiveMap_apply, qReplicatorIncentive_apply, escortDist_apply,
    qReplicatorMap_apply, qReplicatorMean_def]
  ring

/-- Setting `q = 1` in the `q`-deformed replicator map recovers the standard replicator map on
probability distributions. -/
theorem qReplicatorMap_one [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) {x : ι → ℝ}
    (hx : IsProbDist x) :
    qReplicatorMap 1 f x = replicatorMap f x := by
  ext i
  simp only [qReplicatorMap_apply, qReplicatorMean_def, Real.rpow_one, hx.sum_eq_one, div_one,
    replicatorMap_apply]

/-- The discrete-time incentive map preserves the hyperplane `∑_i x_i = 1`. -/
theorem sum_incentiveMap_eq_one [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) {x : ι → ℝ}
    (hx : ∑ i : ι, x i = 1) :
    ∑ i : ι, incentiveMap φ x i = 1 := by
  simp only [incentiveMap_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hx, one_mul]
  ring

/-- The discrete-time replicator map preserves the hyperplane `∑_i x_i = 1`. -/
theorem sum_replicatorMap_eq_one [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) {x : ι → ℝ}
    (hx : ∑ i : ι, x i = 1) :
    ∑ i : ι, replicatorMap f x i = 1 := by
  rw [← incentiveMap_replicatorIncentive]
  exact sum_incentiveMap_eq_one (replicatorIncentive f) hx

/-- The discrete-time escort-incentive map preserves `∑_i x_i = 1` whenever the escort normalizing
sum `∑_j σ(x_j)` is nonzero. -/
theorem sum_escortIncentiveMap_eq_one [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (σ : ℝ → ℝ)
    {x : ι → ℝ} (hx : ∑ i : ι, x i = 1) (hσ : ∑ j : ι, σ (x j) ≠ 0) :
    ∑ i : ι, escortIncentiveMap φ σ x i = 1 := by
  simp only [escortIncentiveMap_apply, escortDist_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, div_self hσ, hx, one_mul]
  ring

/-- ISS for the replicator incentive `φ_i(x) = x_i f_i(x)` is equivalent to ESS for `f`. -/
theorem isISS_replicatorIncentive_iff_isESS [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) (xHat : ι → ℝ) :
    IsISS (replicatorIncentive f) xHat ↔ IsESS f xHat := by
  rw [isISS_def, isESS_def]
  refine and_congr_right fun _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall_congr' fun x ↦ imp_congr_right fun hx ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hL :
      ∑ i : ι, xHat i * (replicatorIncentive f x i / x i) = ∑ i : ι, xHat i * f x i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [replicatorIncentive_apply, mul_div_cancel_left₀ _ (hx.ne_zero i)]
  have hR : ∑ i : ι, replicatorIncentive f x i = ∑ i : ι, x i * f x i := by
    simp only [replicatorIncentive_apply]
  rw [hL, hR]

/-- EISS with identity escort `σ = id` is equivalent to ISS. -/
theorem isEISS_id_iff_isISS [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) (xHat : ι → ℝ) :
    IsEISS φ id xHat ↔ IsISS φ xHat := by
  rw [isEISS_def, isISS_def]
  refine and_congr_right fun _ ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    forall_congr' fun x ↦ imp_congr_right fun hx ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hR : ∑ i : ι, x i * (φ x i / id (x i)) = ∑ i : ι, φ x i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [id_eq, mul_div_cancel₀ _ (hx.ne_zero i)]
  simp only [id_eq] at hR ⊢
  rw [hR]

/-- Multiplicative update representation `T_φ(x)_i = x_i (1 + (δ_φ)_i(x))` whenever `x_i ≠ 0`. -/
theorem incentiveMap_eq_mul_one_add_delta [Fintype ι] (φ : (ι → ℝ) → (ι → ℝ)) {x : ι → ℝ}
    {i : ι} (hxi : x i ≠ 0) :
    incentiveMap φ x i = x i * (1 + incentiveDelta φ x i) := by
  simp only [incentiveMap_apply, incentiveDelta_apply]
  field_simp [hxi]

/-- Distance between two binary probability vectors `binaryPrior a` and `binaryPrior b` equals
`|a - b|`. -/
theorem dist_binaryPrior (a b : ℝ) : dist (binaryPrior a) (binaryPrior b) = |a - b| := by
  refine le_antisymm ?_ ?_
  · rw [dist_pi_le_iff (abs_nonneg _)]
    intro i
    fin_cases i
    · simp [Real.dist_eq]
    · simp only [Fin.mk_one, binaryPrior_one, Real.dist_eq]
      have h : (1 - a) - (1 - b) = -(a - b) := by ring
      rw [h, abs_neg]
  · simpa [Real.dist_eq] using dist_le_pi_dist (binaryPrior a) (binaryPrior b) 0

/-- The two-strategy replicator map acts on `binaryPrior x` via `scalarReplicatorMap`. -/
theorem binaryPrior_scalarReplicatorMap (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : ℝ) :
    replicatorMap f (binaryPrior x) = binaryPrior (scalarReplicatorMap f x) := by
  rw [scalarReplicatorMap_def]
  exact eq_binaryPrior_of_sum_eq_one (sum_replicatorMap_eq_one f (sum_binaryPrior x))

/-- The two-strategy incentive map acts on `binaryPrior x` via `scalarIncentiveMap`. -/
theorem binaryPrior_scalarIncentiveMap (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : ℝ) :
    incentiveMap φ (binaryPrior x) = binaryPrior (scalarIncentiveMap φ x) := by
  rw [scalarIncentiveMap_def]
  exact eq_binaryPrior_of_sum_eq_one (sum_incentiveMap_eq_one φ (sum_binaryPrior x))

/-- The two-strategy escort-incentive map acts on `binaryPrior x` via `scalarEscortIncentiveMap`
whenever `σ x + σ (1 - x) ≠ 0`. -/
theorem binaryPrior_scalarEscortIncentiveMap (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (σ : ℝ → ℝ)
    {x : ℝ} (hσ : σ x + σ (1 - x) ≠ 0) :
    escortIncentiveMap φ σ (binaryPrior x) = binaryPrior (scalarEscortIncentiveMap φ σ x) := by
  have hsum : ∑ j : Fin 2, σ (binaryPrior x j) ≠ 0 := by
    simpa [Fin.sum_univ_two] using hσ
  rw [scalarEscortIncentiveMap_def]
  exact eq_binaryPrior_of_sum_eq_one (sum_escortIncentiveMap_eq_one φ σ (sum_binaryPrior x) hsum)

/-- Iteration of the two-strategy replicator map commutes with `binaryPrior`. -/
theorem replicatorMap_iterate_binaryPrior (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (k : ℕ) (x : ℝ) :
    (replicatorMap f)^[k] (binaryPrior x) = binaryPrior ((scalarReplicatorMap f)^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, binaryPrior_scalarReplicatorMap, ih]

/-- Iteration of the two-strategy incentive map commutes with `binaryPrior`. -/
theorem incentiveMap_iterate_binaryPrior (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (k : ℕ) (x : ℝ) :
    (incentiveMap φ)^[k] (binaryPrior x) = binaryPrior ((scalarIncentiveMap φ)^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, binaryPrior_scalarIncentiveMap, ih]

/-- The scalar incentive map for `replicatorIncentive f` equals `scalarReplicatorMap f`. -/
theorem scalarIncentiveMap_replicatorIncentive (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    scalarIncentiveMap (replicatorIncentive f) = scalarReplicatorMap f := by
  funext x
  simp only [scalarIncentiveMap_def, scalarReplicatorMap_def, incentiveMap_replicatorIncentive]

/-- The scalar escort-incentive map with identity escort `σ = id` equals `scalarIncentiveMap`. -/
theorem scalarEscortIncentiveMap_id (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    scalarEscortIncentiveMap φ id = scalarIncentiveMap φ := by
  funext x
  simp only [scalarEscortIncentiveMap_def, scalarIncentiveMap_def, escortIncentiveMap_apply,
    escortDist_apply, id_eq, sum_binaryPrior, div_one, incentiveMap_apply]

end MapReductions

section ContinuousKLDerivative

variable {ι : Type*}

/-- Time derivative of the discrete KL divergence `D_KL(x̂ ‖ x(t))` along a trajectory solving the
continuous-time incentive dynamic `ẋ_i(t) = φ_i(x(t)) - x_i(t) ∑_j φ_j(x(t))`. -/
theorem hasDerivAt_discreteKLDiv_incentive [Fintype ι] {φ : (ι → ℝ) → (ι → ℝ)}
    {x : ℝ → ι → ℝ} {xHat : ι → ℝ} {t : ℝ}
    (hx : ∀ i : ι, HasDerivAt (fun s ↦ x s i) (incentiveStep φ (x t) i) t)
    (hxt : IsInteriorProbDist (x t)) (hxHat : IsProbDist xHat) :
    HasDerivAt (fun s ↦ discreteKLDiv xHat (x s))
      (-(∑ i : ι, xHat i * (φ (x t) i / x t i) - ∑ i : ι, φ (x t) i)) t := by
  have hfun : (fun s ↦ discreteKLDiv xHat (x s)) =
      fun s ↦ ∑ i : ι, xHat i * Real.log (xHat i / x s i) := by
    funext s
    exact discreteKLDiv_eq_sum xHat (x s)
  rw [hfun]
  have hterm : ∀ i : ι,
      HasDerivAt (fun s ↦ xHat i * Real.log (xHat i / x s i))
        (-(xHat i * (incentiveStep φ (x t) i / x t i))) t := by
    intro i
    by_cases hi : xHat i = 0
    · simp only [hi, zero_mul, neg_zero]
      exact hasDerivAt_const t (0 : ℝ)
    · have hxt_ne : x t i ≠ 0 := hxt.ne_zero i
      have hdiv : HasDerivAt (fun s ↦ xHat i / x s i)
          (-(xHat i * incentiveStep φ (x t) i) / (x t i) ^ 2) t := by
        have h1 := ((hx i).inv hxt_ne).const_mul (xHat i)
        convert h1 using 1
        · funext s
          exact div_eq_mul_inv _ _
        · ring
      have hlog := hdiv.log (div_ne_zero hi hxt_ne)
      have hmul := hlog.const_mul (xHat i)
      convert hmul using 1
      field_simp [hi, hxt_ne]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  convert hsum using 1
  have hrew : ∑ i : ι, xHat i * (incentiveStep φ (x t) i / x t i) =
      ∑ i : ι, xHat i * (φ (x t) i / x t i) - ∑ i : ι, φ (x t) i := by
    calc
      ∑ i : ι, xHat i * (incentiveStep φ (x t) i / x t i)
          = ∑ i : ι, (xHat i * (φ (x t) i / x t i) - xHat i * ∑ j : ι, φ (x t) j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hne := hxt.ne_zero i
            simp only [incentiveStep_apply]
            field_simp [hne]
      _ = ∑ i : ι, xHat i * (φ (x t) i / x t i) -
            (∑ i : ι, xHat i) * ∑ j : ι, φ (x t) j := by
            rw [Finset.sum_sub_distrib, Finset.sum_mul]
      _ = ∑ i : ι, xHat i * (φ (x t) i / x t i) - ∑ i : ι, φ (x t) i := by
            rw [hxHat.sum_eq_one, one_mul]
  rw [Finset.sum_neg_distrib, hrew]

/-- Along the continuous-time incentive dynamic, the ISS inequality at `x(t)` implies that the time
derivative of `D_KL(x̂ ‖ x(t))` is strictly negative. -/
theorem deriv_discreteKLDiv_incentive_neg_of_iss [Fintype ι] {φ : (ι → ℝ) → (ι → ℝ)}
    {x : ℝ → ι → ℝ} {xHat : ι → ℝ} {t : ℝ}
    (hx : ∀ i : ι, HasDerivAt (fun s ↦ x s i) (incentiveStep φ (x t) i) t)
    (hxt : IsInteriorProbDist (x t)) (hxHat : IsProbDist xHat)
    (hiss : ∑ i : ι, xHat i * (φ (x t) i / x t i) > ∑ i : ι, φ (x t) i) :
    deriv (fun s ↦ discreteKLDiv xHat (x s)) t < 0 := by
  rw [(hasDerivAt_discreteKLDiv_incentive hx hxt hxHat).deriv]
  linarith

end ContinuousKLDerivative

section DiscreteKLBounds

variable {ι : Type*}

/-- Single-step discrete KL divergence change expressed as `-∑_i x̂_i log((T x)_i / x_i)` for
arbitrary finite strategy sets. -/
theorem klDivDiff_eq_neg_sum_log_ratio [Fintype ι] {T : (ι → ℝ) → (ι → ℝ)}
    {xHat x : ι → ℝ} (hx : IsInteriorProbDist x) (hTx : IsInteriorProbDist (T x)) :
    klDivDiff T xHat x = -∑ i : ι, xHat i * Real.log (T x i / x i) := by
  rw [klDivDiff_def, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : xHat i = 0
  · simp [hi]
  · rw [Real.log_div hi (hTx.ne_zero i), Real.log_div hi (hx.ne_zero i),
      Real.log_div (hTx.ne_zero i) (hx.ne_zero i)]
    ring

/-- Single-step discrete KL divergence change for the incentive map in terms of the relative update
factors `(δ_φ)_i(x)`. -/
theorem klDivDiff_incentive_eq [Fintype ι] {φ : (ι → ℝ) → (ι → ℝ)}
    {xHat x : ι → ℝ} (hx : IsInteriorProbDist x) (hTx : IsInteriorProbDist (incentiveMap φ x)) :
    klDivDiff (incentiveMap φ) xHat x =
      -∑ i : ι, xHat i * Real.log (1 + incentiveDelta φ x i) := by
  rw [klDivDiff_eq_neg_sum_log_ratio hx hTx]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [incentiveMap_eq_mul_one_add_delta φ (hx.ne_zero i), mul_div_cancel_left₀ _ (hx.ne_zero i)]

/-- Jensen lower bound on the discrete KL divergence change for the incentive map on an arbitrary
finite strategy set. -/
theorem klDivDiff_incentive_ge_neg_log [Fintype ι] {φ : (ι → ℝ) → (ι → ℝ)}
    {xHat x : ι → ℝ} (hxHat : IsProbDist xHat) (hx : IsInteriorProbDist x)
    (hTx : IsInteriorProbDist (incentiveMap φ x)) :
    klDivDiff (incentiveMap φ) xHat x ≥
      -Real.log (1 + ∑ i : ι, xHat i * incentiveDelta φ x i) := by
  rw [klDivDiff_incentive_eq hx hTx]
  have hpos : ∀ i ∈ (Finset.univ : Finset ι), 1 + incentiveDelta φ x i ∈ Set.Ioi (0 : ℝ) := by
    intro i _
    have hmul := incentiveMap_eq_mul_one_add_delta φ (hx.ne_zero i)
    have hq : 1 + incentiveDelta φ x i = incentiveMap φ x i / x i := by
      rw [hmul, mul_div_cancel_left₀ _ (hx.ne_zero i)]
    rw [Set.mem_Ioi, hq]
    exact div_pos (hTx.pos i) (hx.pos i)
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := xHat) (p := fun i ↦ 1 + incentiveDelta φ x i)
    (fun i _ ↦ hxHat.nonneg i) hxHat.sum_eq_one hpos
  have hsum : ∑ i : ι, xHat i * (1 + incentiveDelta φ x i) =
      1 + ∑ i : ι, xHat i * incentiveDelta φ x i := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, hxHat.sum_eq_one]
  simp only [smul_eq_mul] at hjensen
  rw [hsum] at hjensen
  exact neg_le_neg hjensen

/-- A strictly negative discrete-time KL divergence change under the incentive map implies the
pointwise ISS inequality. -/
theorem iss_ineq_of_klDivDiff_neg [Fintype ι] {φ : (ι → ℝ) → (ι → ℝ)}
    {xHat x : ι → ℝ} (hxHat : IsProbDist xHat) (hx : IsInteriorProbDist x)
    (hTx : IsInteriorProbDist (incentiveMap φ x))
    (hneg : klDivDiff (incentiveMap φ) xHat x < 0) :
    ∑ i : ι, xHat i * (φ x i / x i) > ∑ i : ι, φ x i := by
  have hge := klDivDiff_incentive_ge_neg_log hxHat hx hTx
  have hlog_pos : 0 < Real.log (1 + ∑ i : ι, xHat i * incentiveDelta φ x i) := by linarith
  have harg_pos : 0 < 1 + ∑ i : ι, xHat i * incentiveDelta φ x i := by
    have hrew : 1 + ∑ i : ι, xHat i * incentiveDelta φ x i =
        ∑ i : ι, xHat i * (incentiveMap φ x i / x i) := by
      calc
        1 + ∑ i : ι, xHat i * incentiveDelta φ x i
            = ∑ i : ι, xHat i * (1 + incentiveDelta φ x i) := by
              simp only [mul_add, mul_one, Finset.sum_add_distrib, hxHat.sum_eq_one]
        _ = ∑ i : ι, xHat i * (incentiveMap φ x i / x i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [incentiveMap_eq_mul_one_add_delta φ (hx.ne_zero i),
                mul_div_cancel_left₀ _ (hx.ne_zero i)]
    rw [hrew]
    obtain ⟨i₀, hi₀⟩ := hxHat.exists_pos
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hxHat.nonneg i)
      (div_nonneg (hTx.pos i).le (hx.pos i).le))
      ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (div_pos (hTx.pos i₀) (hx.pos i₀))⟩
  have hgt_one : 1 < 1 + ∑ i : ι, xHat i * incentiveDelta φ x i :=
    (Real.log_pos_iff harg_pos.le).mp hlog_pos
  have hsum_pos : 0 < ∑ i : ι, xHat i * incentiveDelta φ x i := by linarith
  have hdelta : ∑ i : ι, xHat i * incentiveDelta φ x i =
      ∑ i : ι, xHat i * (φ x i / x i) - ∑ i : ι, φ x i := by
    simp only [incentiveDelta_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hxHat.sum_eq_one, one_mul]
  linarith

/-- A strictly negative discrete-time KL divergence change under the replicator map implies the
pointwise ESS inequality. -/
theorem ess_ineq_of_klDivDiff_replicator_neg [Fintype ι] {f : (ι → ℝ) → (ι → ℝ)}
    {xHat x : ι → ℝ} (hxHat : IsProbDist xHat) (hx : IsInteriorProbDist x)
    (hTx : IsInteriorProbDist (replicatorMap f x))
    (hneg : klDivDiff (replicatorMap f) xHat x < 0) :
    ∑ i : ι, xHat i * f x i > ∑ i : ι, x i * f x i := by
  have hmap : replicatorMap f = incentiveMap (replicatorIncentive f) := by
    funext y
    exact (incentiveMap_replicatorIncentive f y).symm
  rw [hmap] at hTx hneg
  have hiss := iss_ineq_of_klDivDiff_neg hxHat hx hTx hneg
  have hL : ∑ i : ι, xHat i * (replicatorIncentive f x i / x i) = ∑ i : ι, xHat i * f x i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [replicatorIncentive_apply, mul_div_cancel_left₀ _ (hx.ne_zero i)]
  have hR : ∑ i : ι, replicatorIncentive f x i = ∑ i : ι, x i * f x i := by
    simp only [replicatorIncentive_apply]
  linarith

end DiscreteKLBounds

section LocalStabilityToISS

/-- A fixed point `xHat` of a one-dimensional map `T` with derivative `|T'(xHat)| < 1` is locally
asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_of_abs_deriv_lt_one {T : ℝ → ℝ} {xHat d : ℝ}
    (hfix : T xHat = xHat) (hderiv : HasDerivAt T d xHat) (hd : |d| < 1) :
    IsDiscreteLocallyAsymptoticallyStable T xHat := by
  rw [isDiscreteLocallyAsymptoticallyStable_iff_dist]
  set r : ℝ := (|d| + 1) / 2 with hr
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := by linarith [hr]
  have hc_pos : 0 < (1 - |d|) / 2 := by linarith
  have hbound : ∀ᶠ x in nhds xHat,
      ‖T x - T xHat - (x - xHat) • d‖ ≤ ((1 - |d|) / 2) * ‖x - xHat‖ :=
    (hasDerivAt_iff_isLittleO.mp hderiv).bound hc_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hbound
  have hcontr : ∀ x : ℝ, |x - xHat| < δ → |T x - xHat| ≤ r * |x - xHat| := by
    intro x hx
    have h1 := hδ (by simpa [Real.dist_eq] using hx)
    simp only [Real.norm_eq_abs, smul_eq_mul, hfix] at h1
    have htri : |T x - xHat| ≤ |T x - xHat - (x - xHat) * d| + |(x - xHat) * d| := by
      simpa only [sub_add_cancel] using
        abs_add_le (T x - xHat - (x - xHat) * d) ((x - xHat) * d)
    rw [abs_mul] at htri
    nlinarith [abs_nonneg (x - xHat), hr]
  have hiter : ∀ x : ℝ, |x - xHat| < δ → ∀ n : ℕ, |T^[n] x - xHat| ≤ r ^ n * |x - xHat| := by
    intro x hx n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hpow_le : r ^ n ≤ 1 := pow_le_one₀ hr_nonneg hr_lt_one.le
      have hlt : |T^[n] x - xHat| < δ := by
        calc
          |T^[n] x - xHat| ≤ r ^ n * |x - xHat| := ih
          _ ≤ 1 * |x - xHat| := mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
          _ = |x - xHat| := one_mul _
          _ < δ := hx
      calc
        |T (T^[n] x) - xHat| ≤ r * |T^[n] x - xHat| := hcontr _ hlt
        _ ≤ r * (r ^ n * |x - xHat|) := mul_le_mul_of_nonneg_left ih hr_nonneg
        _ = r ^ (n + 1) * |x - xHat| := by ring
  refine ⟨?_, ?_⟩
  · intro ε hε
    refine ⟨min δ ε, lt_min hδ_pos hε, fun x hx n ↦ ?_⟩
    rw [Real.dist_eq] at hx ⊢
    have hpow_le : r ^ n ≤ 1 := pow_le_one₀ hr_nonneg hr_lt_one.le
    calc
      |T^[n] x - xHat| ≤ r ^ n * |x - xHat| := hiter x (lt_of_lt_of_le hx (min_le_left _ _)) n
      _ ≤ 1 * |x - xHat| := mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
      _ = |x - xHat| := one_mul _
      _ < ε := lt_of_lt_of_le hx (min_le_right _ _)
  · refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    rw [Real.dist_eq] at hx
    have hlim : Tendsto (fun n : ℕ ↦ r ^ n * |x - xHat|) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one).mul_const |x - xHat|
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ by simpa [Real.dist_eq] using hiter x hx n) hlim

/-- Helper: a continuous function that never vanishes on an open interval `(a, b)` has constant
strict sign on `(a, b)`. -/
private lemma sign_const_on_Ioo {g : ℝ → ℝ} {a b u v : ℝ}
    (hcont : ContinuousOn g (Set.Ioo a b)) (hne : ∀ z ∈ Set.Ioo a b, g z ≠ 0)
    (hu : u ∈ Set.Ioo a b) (hv : v ∈ Set.Ioo a b) (hgu : 0 < g u) :
    0 < g v := by
  by_contra hle
  push Not at hle
  have hgv : g v < 0 := lt_of_le_of_ne hle (hne v hv)
  rcases le_total u v with huv | hvu
  · have hsub : Set.Icc u v ⊆ Set.Ioo a b :=
      fun z hz ↦ ⟨lt_of_lt_of_le hu.1 hz.1, lt_of_le_of_lt hz.2 hv.2⟩
    obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' huv (hcont.mono hsub) ⟨hgv.le, hgu.le⟩
    exact hne c (hsub hc) hgc
  · have hsub : Set.Icc v u ⊆ Set.Ioo a b :=
      fun z hz ↦ ⟨lt_of_lt_of_le hv.1 hz.1, lt_of_le_of_lt hz.2 hu.2⟩
    obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc hvu (hcont.mono hsub) ⟨hgv.le, hgu.le⟩
    exact hne c (hsub hc) hgc

/-- A locally asymptotically stable fixed point `xHat` of a locally continuous one-dimensional map
`T` satisfies the local restoring-sign inequality `(xHat - x) * (T x - x) > 0` on a deleted
neighborhood of `xHat`. -/
theorem mul_sub_pos_of_isLocallyAsymptoticallyStable {T : ℝ → ℝ} {xHat : ℝ}
    (hstab : IsDiscreteLocallyAsymptoticallyStable T xHat)
    (hcont : ∃ ρ > 0, ContinuousOn T (Set.Ioo (xHat - ρ) (xHat + ρ))) :
    ∃ δ > 0, ∀ x : ℝ, x ≠ xHat → |x - xHat| < δ → (xHat - x) * (T x - x) > 0 := by
  rw [isDiscreteLocallyAsymptoticallyStable_iff_dist] at hstab
  rcases hstab with ⟨hlyap_dist, ⟨δ₁, hδ₁_pos, hattr_dist⟩⟩
  have hlyap : ∀ ε > 0, ∃ η > 0, ∀ x : ℝ, |x - xHat| < η → ∀ n : ℕ, |T^[n] x - xHat| < ε := by
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := hlyap_dist ε hε
    exact ⟨η, hη_pos, fun x hx n ↦ by
      simpa [Real.dist_eq] using hη x (by simpa [Real.dist_eq] using hx) n⟩
  have hattr : ∀ x : ℝ, |x - xHat| < δ₁ → Tendsto (fun n ↦ T^[n] x) atTop (nhds xHat) := fun x hx ↦
    tendsto_iff_dist_tendsto_zero.mpr (hattr_dist x (by simpa [Real.dist_eq] using hx))
  rcases hcont with ⟨ρ, hρ_pos, hTcont⟩
  set δ : ℝ := min δ₁ ρ
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hρ_pos
  have hno_fix : ∀ x : ℝ, x ≠ xHat → |x - xHat| < δ → T x - x ≠ 0 := by
    intro x hne hlt hzero
    have hTx : T x = x := sub_eq_zero.mp hzero
    have hiter : ∀ n : ℕ, T^[n] x = x := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, hTx]
    have htend : Tendsto (fun _ : ℕ ↦ x) atTop (nhds xHat) := by
      simpa [hiter] using hattr x (lt_of_lt_of_le hlt (min_le_left _ _))
    exact hne (tendsto_nhds_unique tendsto_const_nhds htend)
  have hgcont : ContinuousOn (fun x ↦ T x - x) (Set.Ioo (xHat - δ) (xHat + δ)) := by
    refine (hTcont.mono fun x hx ↦ ?_).sub continuousOn_id
    have hle : δ ≤ ρ := min_le_right _ _
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hright : ∀ x ∈ Set.Ioo xHat (xHat + δ), T x - x < 0 := by
    intro x hx
    by_contra hnot
    push Not at hnot
    have hsub_Ioo : Set.Ioo xHat (xHat + δ) ⊆ Set.Ioo (xHat - δ) (xHat + δ) :=
      fun z hz ↦ ⟨by linarith [hz.1], hz.2⟩
    have hne_right : ∀ z ∈ Set.Ioo xHat (xHat + δ), T z - z ≠ 0 := fun z hz ↦
      hno_fix z (ne_of_gt hz.1) (abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    have hgx : 0 < T x - x := lt_of_le_of_ne hnot (hne_right x hx).symm
    have hall : ∀ y ∈ Set.Ioo xHat (xHat + δ), 0 < T y - y := fun y hy ↦
      sign_const_on_Ioo (g := fun z ↦ T z - z) (hgcont.mono hsub_Ioo) hne_right hx hy hgx
    obtain ⟨η, hη_pos, hη⟩ := hlyap δ hδ_pos
    set x₀ : ℝ := xHat + min η δ / 2 with hx₀
    have hx₀_gt : xHat < x₀ := by linarith [hx₀, lt_min hη_pos hδ_pos]
    have hx₀_abs_η : |x₀ - xHat| < η := by
      rw [abs_lt]
      constructor <;> linarith [hx₀, min_le_left η δ, lt_min hη_pos hδ_pos]
    have hx₀_abs_δ : |x₀ - xHat| < δ := by
      rw [abs_lt]
      constructor <;> linarith [hx₀, min_le_right η δ, lt_min hη_pos hδ_pos]
    have hmono : ∀ n : ℕ, x₀ ≤ T^[n] x₀ ∧ T^[n] x₀ < xHat + δ := by
      intro n
      induction n with
      | zero =>
        simp only [Function.iterate_zero, id_eq]
        exact ⟨le_rfl, by linarith [hx₀, min_le_right η δ, lt_min hη_pos hδ_pos]⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have hmem : T^[n] x₀ ∈ Set.Ioo xHat (xHat + δ) := ⟨lt_of_lt_of_le hx₀_gt ih.1, ih.2⟩
        have hstep : 0 < T (T^[n] x₀) - T^[n] x₀ := hall _ hmem
        have hbd : |T (T^[n] x₀) - xHat| < δ := by
          simpa [Function.iterate_succ_apply'] using hη x₀ hx₀_abs_η (n + 1)
        exact ⟨by linarith [ih.1], by linarith [(abs_lt.mp hbd).2]⟩
    have htend : Tendsto (fun n : ℕ ↦ T^[n] x₀) atTop (nhds xHat) :=
      hattr x₀ (lt_of_lt_of_le hx₀_abs_δ (min_le_left _ _))
    have hle : x₀ ≤ xHat := ge_of_tendsto htend (Eventually.of_forall fun n ↦ (hmono n).1)
    linarith
  have hleft : ∀ x ∈ Set.Ioo (xHat - δ) xHat, 0 < T x - x := by
    intro x hx
    by_contra hnot
    push Not at hnot
    have hsub_Ioo : Set.Ioo (xHat - δ) xHat ⊆ Set.Ioo (xHat - δ) (xHat + δ) :=
      fun z hz ↦ ⟨hz.1, by linarith [hz.2]⟩
    have hne_left : ∀ z ∈ Set.Ioo (xHat - δ) xHat, -(T z - z) ≠ 0 := fun z hz ↦
      neg_ne_zero.mpr (hno_fix z (ne_of_lt hz.2)
        (abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩))
    have hgx : 0 < -(T x - x) := neg_pos.mpr (lt_of_le_of_ne hnot (neg_ne_zero.mp (hne_left x hx)))
    have hall : ∀ y ∈ Set.Ioo (xHat - δ) xHat, T y - y < 0 := fun y hy ↦
      neg_pos.mp (sign_const_on_Ioo (g := fun z ↦ -(T z - z))
        (hgcont.mono hsub_Ioo).neg hne_left hx hy hgx)
    obtain ⟨η, hη_pos, hη⟩ := hlyap δ hδ_pos
    set x₀ : ℝ := xHat - min η δ / 2 with hx₀
    have hx₀_lt : x₀ < xHat := by linarith [hx₀, lt_min hη_pos hδ_pos]
    have hx₀_abs_η : |x₀ - xHat| < η := by
      rw [abs_lt]
      constructor <;> linarith [hx₀, min_le_left η δ, lt_min hη_pos hδ_pos]
    have hx₀_abs_δ : |x₀ - xHat| < δ := by
      rw [abs_lt]
      constructor <;> linarith [hx₀, min_le_right η δ, lt_min hη_pos hδ_pos]
    have hmono : ∀ n : ℕ, xHat - δ < T^[n] x₀ ∧ T^[n] x₀ ≤ x₀ := by
      intro n
      induction n with
      | zero =>
        simp only [Function.iterate_zero, id_eq]
        exact ⟨by linarith [hx₀, min_le_right η δ, lt_min hη_pos hδ_pos], le_rfl⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have hmem : T^[n] x₀ ∈ Set.Ioo (xHat - δ) xHat := ⟨ih.1, lt_of_le_of_lt ih.2 hx₀_lt⟩
        have hstep : T (T^[n] x₀) - T^[n] x₀ < 0 := hall _ hmem
        have hbd : |T (T^[n] x₀) - xHat| < δ := by
          simpa [Function.iterate_succ_apply'] using hη x₀ hx₀_abs_η (n + 1)
        exact ⟨by linarith [(abs_lt.mp hbd).1], by linarith [ih.2]⟩
    have htend : Tendsto (fun n : ℕ ↦ T^[n] x₀) atTop (nhds xHat) :=
      hattr x₀ (lt_of_lt_of_le hx₀_abs_δ (min_le_left _ _))
    have hle : xHat ≤ x₀ := le_of_tendsto htend (Eventually.of_forall fun n ↦ (hmono n).2)
    linarith
  refine ⟨δ, hδ_pos, fun x hne hlt ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt_x | hgt_x
  · have hmem : x ∈ Set.Ioo (xHat - δ) xHat := ⟨by linarith [(abs_lt.mp hlt).1], hlt_x⟩
    exact mul_pos (sub_pos.mpr hlt_x) (hleft x hmem)
  · have hmem : x ∈ Set.Ioo xHat (xHat + δ) := ⟨hgt_x, by linarith [(abs_lt.mp hlt).2]⟩
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hgt_x) (hright x hmem)

/-- For a two-strategy escort-incentive map with escort `σ` strictly positive on `(0, 1)`, any
locally asymptotically stable simplex fixed point `xHat ∈ [0, 1]` whose scalar map is locally
continuous satisfies the EISS condition at `binaryPrior xHat`. -/
theorem isEISS_of_isLocallyAsymptoticallyStable_two {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {σ : ℝ → ℝ} {xHat : ℝ} (hxHat : xHat ∈ Set.Icc (0 : ℝ) 1)
    (hσ : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < σ u)
    (hstab : IsDiscreteLocallyAsymptoticallyStable (scalarEscortIncentiveMap φ σ) xHat)
    (hcont : ∃ ρ > 0,
      ContinuousOn (scalarEscortIncentiveMap φ σ) (Set.Ioo (xHat - ρ) (xHat + ρ))) :
    IsEISS φ σ (binaryPrior xHat) := by
  obtain ⟨δ, hδ_pos, hsign⟩ := mul_sub_pos_of_isLocallyAsymptoticallyStable hstab hcont
  rw [isEISS_def]
  refine ⟨isProbDist_binaryPrior hxHat.1 hxHat.2, δ, hδ_pos, fun x hx hne hdist ↦ ?_⟩
  have hx_eq : x = binaryPrior (x 0) := eq_binaryPrior_of_sum_eq_one hx.sum_eq_one
  set y : ℝ := x 0
  have hy_mem : 0 < y ∧ y < 1 := isInteriorProbDist_binaryPrior_iff.mp (hx_eq ▸ hx)
  have hy_ne : y ≠ xHat := fun hy ↦ hne (by rw [hx_eq, hy])
  have hy_dist : |y - xHat| < δ := by
    rw [← dist_binaryPrior y xHat, ← hx_eq]
    exact hdist
  have hpos_prod : (xHat - y) * (scalarEscortIncentiveMap φ σ y - y) > 0 :=
    hsign y hy_ne hy_dist
  have hσ0 : 0 < σ y := hσ y ⟨hy_mem.1, hy_mem.2⟩
  have hσ1 : 0 < σ (1 - y) := hσ (1 - y) ⟨by linarith [hy_mem.2], by linarith [hy_mem.1]⟩
  have hσsum_pos : 0 < σ y + σ (1 - y) := add_pos hσ0 hσ1
  have hdiff :
      (∑ i : Fin 2, binaryPrior xHat i * (φ x i / σ (x i))) -
        (∑ i : Fin 2, x i * (φ x i / σ (x i))) =
      ((σ y + σ (1 - y)) / (σ y * σ (1 - y))) *
        ((xHat - y) * (scalarEscortIncentiveMap φ σ y - y)) := by
    rw [hx_eq, scalarEscortIncentiveMap_def, escortIncentiveMap_apply, escortDist_apply]
    simp only [Fin.sum_univ_two, binaryPrior_zero, binaryPrior_one]
    have h0 : σ y ≠ 0 := hσ0.ne'
    have h1 : σ (1 - y) ≠ 0 := hσ1.ne'
    have hsum : σ y + σ (1 - y) ≠ 0 := hσsum_pos.ne'
    field_simp [h0, h1, hsum]
    ring
  have hpos_diff : 0 < ((σ y + σ (1 - y)) / (σ y * σ (1 - y))) *
      ((xHat - y) * (scalarEscortIncentiveMap φ σ y - y)) :=
    mul_pos (div_pos hσsum_pos (mul_pos hσ0 hσ1)) hpos_prod
  linarith

/-- For a two-strategy incentive map, any locally asymptotically stable simplex fixed point
`xHat ∈ [0, 1]` whose scalar map is locally continuous satisfies the ISS condition at
`binaryPrior xHat`. -/
theorem isISS_of_isLocallyAsymptoticallyStable_two {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {xHat : ℝ}
    (hxHat : xHat ∈ Set.Icc (0 : ℝ) 1)
    (hstab : IsDiscreteLocallyAsymptoticallyStable (scalarIncentiveMap φ) xHat)
    (hcont : ∃ ρ > 0, ContinuousOn (scalarIncentiveMap φ) (Set.Ioo (xHat - ρ) (xHat + ρ))) :
    IsISS φ (binaryPrior xHat) := by
  rw [← isEISS_id_iff_isISS]
  rw [← scalarEscortIncentiveMap_id φ] at hstab hcont
  exact isEISS_of_isLocallyAsymptoticallyStable_two hxHat (fun _ hu ↦ hu.1) hstab hcont

/-- For a two-strategy replicator map, any locally asymptotically stable simplex fixed point
`xHat ∈ [0, 1]` whose scalar map is locally continuous satisfies the ESS condition at
`binaryPrior xHat`. -/
theorem isESS_of_isLocallyAsymptoticallyStable_two {f : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {xHat : ℝ}
    (hxHat : xHat ∈ Set.Icc (0 : ℝ) 1)
    (hstab : IsDiscreteLocallyAsymptoticallyStable (scalarReplicatorMap f) xHat)
    (hcont : ∃ ρ > 0, ContinuousOn (scalarReplicatorMap f) (Set.Ioo (xHat - ρ) (xHat + ρ))) :
    IsESS f (binaryPrior xHat) := by
  rw [← isISS_replicatorIncentive_iff_isESS]
  rw [← scalarIncentiveMap_replicatorIncentive f] at hstab hcont
  exact isISS_of_isLocallyAsymptoticallyStable_two hxHat hstab hcont

end LocalStabilityToISS

end Papers.arxiv_2210_00520

end
