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

public import Papers.arxiv_2210_00520.EscortDivergence
public import Papers.arxiv_2210_00520.PeriodicOrbits
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Concrete Game Examples, Unidirectionality, and Non-Vacuity Witnesses

This module constructs exact rational two-strategy matrix-game witnesses illustrating the main
phenomena of Sections II–IV and Appendix D of `arXiv:2210.00520v1`, and verifying that the
hypotheses of the main theorems are jointly inhabited on genuine forward-invariant evolutionary
maps:

1. A general one-dimensional linear instability criterion (`|T'(xHat)| > 1` implies
   `¬ IsDiscreteLocallyAsymptoticallyStable T xHat`).
2. Forward-invariance of the discrete logit incentive map (`incentiveMap (logitIncentive β f)`) on
   the open simplex for arbitrary finite strategy sets and payoff functions.
3. A globally forward-invariant symmetric anti-coordination game `A = (0, 2; 2, 0)` with a locally
   asymptotically stable interior fixed point `1/2` that is ESS/ISS/EISS with strictly decreasing
   KL divergence.
4. A globally forward-invariant symmetric game `A = (0, 16/3; 16/3, 0)` possessing both:
   - a locally asymptotically stable prime 2-period orbit `{1/4, 3/4}` (multiplier `1/9`) that is
     simultaneously an HO, an HSO, and a periodic ISO (joint witness for Propositions 1 and 2);
   - an unstable interior fixed point `1/2` (multiplier `-5/3`) that is nevertheless an ESS and an
     ISO of order `1`.
5. A globally forward-invariant symmetric game `A = (0, 25/4; 25/4, 0)` possessing an unstable
   prime 2-period orbit `{1/5, 4/5}` (multiplier `25/16`) that is not an HSO yet is still a
   periodic ISO (demonstrating unidirectionality and strict separation between HSO and ISO).
6. The Stag-Hunt game `A = (1, 0; 0, 1)` possessing an unstable interior fixed point `1/2`
   (multiplier `3/2`) that is neither an ESS nor an ISO of order `1` (Section IV).

## Source correspondence

Source file: `pre_resub2.tex` (`arXiv:2210.00520v1`):
- Sec. II.A (Table , logit map), Sec. III.B (,
  unidirectionality), Sec. III.C–D (, ,
  Eq. , Eq. ), Sec. IV (,
  Stag-Hunt example), and Appendix D.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open ProbabilityTheory InformationTheory PaperLib.InformationTheory Dynamics Filter Topology

namespace Papers.arxiv_2210_00520

section InstabilityAndLogit

/-- A fixed point `xHat` of a one-dimensional map `T` with derivative `|T'(xHat)| > 1` is not
locally asymptotically stable. -/
theorem not_isLocallyAsymptoticallyStable_of_one_lt_abs_deriv {T : ℝ → ℝ} {xHat d : ℝ}
    (hfix : T xHat = xHat) (hderiv : HasDerivAt T d xHat) (hd : 1 < |d|) :
    ¬ IsDiscreteLocallyAsymptoticallyStable T xHat := by
  intro hstab
  rw [isDiscreteLocallyAsymptoticallyStable_iff_dist] at hstab
  rcases hstab with ⟨hlyap_dist, _⟩
  have hlyap : ∀ ε > 0, ∃ η > 0, ∀ x : ℝ, |x - xHat| < η → ∀ n : ℕ, |T^[n] x - xHat| < ε := by
    intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := hlyap_dist ε hε
    exact ⟨η, hη_pos, fun x hx n ↦ by
      simpa [Real.dist_eq] using hη x (by simpa [Real.dist_eq] using hx) n⟩
  set r : ℝ := (|d| + 1) / 2 with hr
  have hr_gt_one : 1 < r := by linarith
  have hc_pos : 0 < (|d| - 1) / 2 := by linarith
  have hbound : ∀ᶠ x in nhds xHat,
      ‖T x - T xHat - (x - xHat) • d‖ ≤ ((|d| - 1) / 2) * ‖x - xHat‖ :=
    (hasDerivAt_iff_isLittleO.mp hderiv).bound hc_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hbound
  have hexp : ∀ x : ℝ, |x - xHat| < δ → r * |x - xHat| ≤ |T x - xHat| := by
    intro x hx
    have h1 := hδ (by simpa [Real.dist_eq] using hx)
    simp only [Real.norm_eq_abs, smul_eq_mul, hfix] at h1
    have htri : |(x - xHat) * d| ≤ |T x - xHat| + |T x - xHat - (x - xHat) * d| := by
      have hid : (x - xHat) * d = (T x - xHat) - (T x - xHat - (x - xHat) * d) := by ring
      calc
        |(x - xHat) * d| = |(T x - xHat) - (T x - xHat - (x - xHat) * d)| := congrArg abs hid
        _ ≤ |T x - xHat| + |T x - xHat - (x - xHat) * d| := abs_sub _ _
    rw [abs_mul] at htri
    nlinarith [abs_nonneg (x - xHat), hr]
  obtain ⟨η, hη_pos, hη⟩ := hlyap δ hδ_pos
  set x₀ : ℝ := xHat + min η δ / 2 with hx₀
  have hmin_pos : 0 < min η δ := lt_min hη_pos hδ_pos
  have hx₀_pos : 0 < |x₀ - xHat| := by
    rw [hx₀, add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith
  have hx₀_lt_η : |x₀ - xHat| < η := by
    rw [hx₀, add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith [min_le_left η δ]
  have hiter_ge : ∀ n : ℕ, r ^ n * |x₀ - xHat| ≤ |T^[n] x₀ - xHat| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hlt : |T^[n] x₀ - xHat| < δ := hη x₀ hx₀_lt_η n
      calc
        r ^ (n + 1) * |x₀ - xHat| = r * (r ^ n * |x₀ - xHat|) := by ring
        _ ≤ r * |T^[n] x₀ - xHat| := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ |T (T^[n] x₀) - xHat| := hexp _ hlt
  have hlim : Tendsto (fun n : ℕ ↦ r ^ n * |x₀ - xHat|) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr_gt_one).atTop_mul_const hx₀_pos
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp hlim δ).exists
  linarith [hiter_ge N, hη x₀ hx₀_lt_η N]

/-- The logit incentive vector is always an interior probability distribution on any nonempty
finite strategy set. -/
theorem isInteriorProbDist_logitIncentive {ι : Type*} [Fintype ι] [Nonempty ι] (β : ℝ)
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    IsInteriorProbDist (logitIncentive β f x) := by
  rw [logitIncentive_def, isInteriorProbDist_iff]
  exact ⟨isProbDist_temperedSoftmax β (f x), fun i ↦ temperedSoftmax_pos β (f x) i⟩

/-- The discrete-time incentive map with logit incentive simplifies to `logitIncentive β f x` and
is globally forward-invariant on the open probability simplex. -/
theorem incentiveMap_logitIncentive {ι : Type*} [Fintype ι] [Nonempty ι] (β : ℝ)
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    incentiveMap (logitIncentive β f) x = logitIncentive β f x ∧
      IsInteriorProbDist (incentiveMap (logitIncentive β f) x) := by
  have hdist := isInteriorProbDist_logitIncentive β f x
  have heq : incentiveMap (logitIncentive β f) x = logitIncentive β f x := by
    ext i
    simp only [incentiveMap_apply, hdist.sum_eq_one, mul_one, add_sub_cancel]
  exact ⟨heq, heq ▸ hdist⟩

end InstabilityAndLogit

section SymmetricGames

/-- Helper: explicit cubic formula for the scalar replicator map of the symmetric game
`A = (0, c; c, 0)`. -/
private lemma scalarReplicatorMap_symGame (c x : ℝ) :
    scalarReplicatorMap (payoffFitness (payoffMatrix2x2 0 c c 0)) x =
      x + c * x * (1 - x) * (1 - 2 * x) := by
  rw [scalarReplicatorMap_eq]
  simp only [payoffFitness_apply, Fin.sum_univ_two, payoffMatrix2x2_zero_zero,
    payoffMatrix2x2_zero_one, payoffMatrix2x2_one_zero, payoffMatrix2x2_one_one,
    binaryPrior_zero, binaryPrior_one]
  ring

/-- Helper: derivative of the scalar replicator map of `A = (0, c; c, 0)`. -/
private lemma hasDerivAt_scalarReplicatorMap_symGame (c x : ℝ) :
    HasDerivAt (scalarReplicatorMap (payoffFitness (payoffMatrix2x2 0 c c 0)))
      (1 + c * (1 - 6 * x + 6 * x ^ 2)) x := by
  have hfun : scalarReplicatorMap (payoffFitness (payoffMatrix2x2 0 c c 0)) =
      fun u : ℝ ↦ (1 + c) * u - 3 * c * u ^ 2 + 2 * c * u ^ 3 := by
    funext u
    rw [scalarReplicatorMap_symGame]
    ring
  rw [hfun]
  have h1 : HasDerivAt (fun u : ℝ ↦ (1 + c) * u) (1 + c) x := by
    simpa using (hasDerivAt_id x).const_mul (1 + c)
  have h2 : HasDerivAt (fun u : ℝ ↦ 3 * c * u ^ 2) (3 * c * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul (3 * c)
  have h3 : HasDerivAt (fun u : ℝ ↦ 2 * c * u ^ 3) (2 * c * (3 * x ^ 2)) x := by
    simpa using (hasDerivAt_pow 3 x).const_mul (2 * c)
  convert (h1.sub h2).add h3 using 1
  ring

/-- Helper: continuity of the scalar replicator map of `A = (0, c; c, 0)`. -/
private lemma continuous_scalarReplicatorMap_symGame (c : ℝ) :
    Continuous (scalarReplicatorMap (payoffFitness (payoffMatrix2x2 0 c c 0))) := by
  have hfun : scalarReplicatorMap (payoffFitness (payoffMatrix2x2 0 c c 0)) =
      fun u : ℝ ↦ u + c * u * (1 - u) * (1 - 2 * u) :=
    funext (scalarReplicatorMap_symGame c)
  rw [hfun]
  fun_prop

/-- Helper: global forward-invariance on the open simplex for `A = (0, c; c, 0)` when
`0 < c < 8`. -/
private lemma symGame_preserves_interior {c : ℝ} (hc0 : 0 < c) (hc8 : c < 8) :
    ∀ y : Fin 2 → ℝ, IsInteriorProbDist y →
      IsInteriorProbDist (replicatorMap (payoffFitness (payoffMatrix2x2 0 c c 0)) y) := by
  intro y hy
  have hy_eq : y = binaryPrior (y 0) := eq_binaryPrior_of_sum_eq_one hy.sum_eq_one
  have ⟨hy0, hy1⟩ := isInteriorProbDist_binaryPrior_iff.mp (hy_eq ▸ hy)
  rw [hy_eq, binaryPrior_scalarReplicatorMap, isInteriorProbDist_binaryPrior_iff,
    scalarReplicatorMap_symGame]
  have hquad1 : 0 < 1 + c * (1 - y 0) * (1 - 2 * y 0) := by
    have hsq : 0 ≤ (4 * y 0 - 3) ^ 2 := sq_nonneg _
    have hid : 1 + c * (1 - y 0) * (1 - 2 * y 0) =
        (8 - c) / 8 + c * (4 * y 0 - 3) ^ 2 / 8 := by ring
    rw [hid]
    nlinarith
  have hquad2 : 0 < 1 - c * y 0 * (1 - 2 * y 0) := by
    have hsq : 0 ≤ (4 * y 0 - 1) ^ 2 := sq_nonneg _
    have hid : 1 - c * y 0 * (1 - 2 * y 0) =
        (8 - c) / 8 + c * (4 * y 0 - 1) ^ 2 / 8 := by ring
    rw [hid]
    nlinarith
  constructor
  · have hfac : y 0 + c * y 0 * (1 - y 0) * (1 - 2 * y 0) =
        y 0 * (1 + c * (1 - y 0) * (1 - 2 * y 0)) := by ring
    rw [hfac]
    exact mul_pos hy0 hquad1
  · have hfac : 1 - (y 0 + c * y 0 * (1 - y 0) * (1 - 2 * y 0)) =
        (1 - y 0) * (1 - c * y 0 * (1 - 2 * y 0)) := by ring
    have hpos : 0 < 1 - (y 0 + c * y 0 * (1 - y 0) * (1 - 2 * y 0)) := by
      rw [hfac]
      exact mul_pos (sub_pos.mpr hy1) hquad2
    linarith

/-- Helper: `1/2` is an ESS of `A = (0, c; c, 0)` for every `c > 0`. -/
private lemma symGame_isESS_half {c : ℝ} (hc0 : 0 < c) :
    IsESS (payoffFitness (payoffMatrix2x2 0 c c 0)) (binaryPrior (1 / 2)) := by
  rw [isESS_def]
  refine ⟨isProbDist_binaryPrior (by norm_num) (by norm_num), 1, by norm_num, fun x hx hne _ ↦ ?_⟩
  have hx_eq : x = binaryPrior (x 0) := eq_binaryPrior_of_sum_eq_one hx.sum_eq_one
  have hx0_ne : x 0 ≠ 1 / 2 := fun h ↦ hne (by rw [hx_eq, h])
  rw [hx_eq]
  simp only [Fin.sum_univ_two, payoffFitness_apply, payoffMatrix2x2_zero_zero,
    payoffMatrix2x2_zero_one, payoffMatrix2x2_one_zero, payoffMatrix2x2_one_one,
    binaryPrior_zero, binaryPrior_one]
  have hdiff :
      (1 / 2 * (0 * x 0 + c * (1 - x 0)) + (1 - 1 / 2) * (c * x 0 + 0 * (1 - x 0))) -
        (x 0 * (0 * x 0 + c * (1 - x 0)) + (1 - x 0) * (c * x 0 + 0 * (1 - x 0))) =
      2 * c * (x 0 - 1 / 2) ^ 2 := by ring
  have hpos : 0 < 2 * c * (x 0 - 1 / 2) ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx0_ne))
  linarith

/-- Stable fixed-point witness (`A = (0, 2; 2, 0)`, `x̂ = 1/2`): globally forward-invariant,
locally asymptotically stable (derivative `0`), ESS/ISS/EISS, and strictly decreasing KL
divergence at `binaryPrior (1/4)`. -/
theorem witness_stable_fixed_point_symGame :
    let A := payoffMatrix2x2 0 2 2 0
    let f := payoffFitness A
    let xHat := binaryPrior (1 / 2)
    (∀ y : Fin 2 → ℝ, IsInteriorProbDist y → IsInteriorProbDist (replicatorMap f y)) ∧
      IsDiscreteLocallyAsymptoticallyStable (scalarReplicatorMap f) (1 / 2) ∧
      IsESS f xHat ∧
      IsISS (replicatorIncentive f) xHat ∧
      IsEISS (replicatorIncentive f) id xHat ∧
      klDivDiff (replicatorMap f) xHat (binaryPrior (1 / 4)) < 0 := by
  intro A f xHat
  have hinv := symGame_preserves_interior (c := 2) (by norm_num) (by norm_num)
  have hfix : scalarReplicatorMap f (1 / 2) = 1 / 2 := by
    rw [scalarReplicatorMap_symGame]; norm_num
  have hderiv : HasDerivAt (scalarReplicatorMap f) 0 (1 / 2) := by
    convert hasDerivAt_scalarReplicatorMap_symGame 2 (1 / 2) using 1; norm_num
  have hstab := isLocallyAsymptoticallyStable_of_abs_deriv_lt_one hfix hderiv (by norm_num)
  have hess := isESS_of_isLocallyAsymptoticallyStable_two ⟨by norm_num, by norm_num⟩ hstab
    ⟨1, by norm_num, (continuous_scalarReplicatorMap_symGame 2).continuousOn⟩
  have hiss := (isISS_replicatorIncentive_iff_isESS f xHat).mpr hess
  have heiss := (isEISS_id_iff_isISS (replicatorIncentive f) xHat).mpr hiss
  have hkl : klDivDiff (replicatorMap f) xHat (binaryPrior (1 / 4)) < 0 := by
    have hx : IsInteriorProbDist (binaryPrior (1 / 4)) :=
      isInteriorProbDist_binaryPrior_iff.mpr ⟨by norm_num, by norm_num⟩
    have hTx : replicatorMap f (binaryPrior (1 / 4)) = binaryPrior (7 / 16) := by
      rw [binaryPrior_scalarReplicatorMap, scalarReplicatorMap_symGame]
      congr 1; norm_num
    have hTx_int : IsInteriorProbDist (replicatorMap f (binaryPrior (1 / 4))) := hinv _ hx
    rw [klDivDiff_eq_neg_sum_log_ratio hx hTx_int, hTx, Fin.sum_univ_two]
    simp only [xHat, binaryPrior_zero, binaryPrior_one]
    have hnorm : (7 / 16 : ℝ) / (1 / 4) = 7 / 4 := by norm_num
    have hnorm2 : (1 - 7 / 16 : ℝ) / (1 - 1 / 4) = 3 / 4 := by norm_num
    rw [hnorm, hnorm2]
    have hcomb :
        (1 / 2 : ℝ) * Real.log (7 / 4) + (1 - 1 / 2) * Real.log (3 / 4) =
          (1 / 2 : ℝ) * Real.log (21 / 16) := by
      have hmul : Real.log (7 / 4) + Real.log (3 / 4) = Real.log (21 / 16) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      linarith
    have hlog_pos : 0 < Real.log (21 / 16) := Real.log_pos (by norm_num)
    linarith
  exact ⟨hinv, hstab, hess, hiss, heiss, hkl⟩

/-- Stable 2-period orbit witness (`A = (0, 16/3; 16/3, 0)`, orbit `{1/4, 3/4}`): globally
forward-invariant, locally asymptotically stable with multiplier `1/9`, prime 2-periodic,
and simultaneously an HO, an HSO, a periodic ISO, and positive `isoResidual` on a deleted
neighborhood. -/
theorem witness_stable_two_period_orbit :
    let A := payoffMatrix2x2 0 (16 / 3) (16 / 3) 0
    let f := payoffFitness A
    let a : ℝ := 1 / 4
    let b : ℝ := 3 / 4
    (∀ y : Fin 2 → ℝ, IsInteriorProbDist y → IsInteriorProbDist (replicatorMap f y)) ∧
      scalarReplicatorMap f a = b ∧
      scalarReplicatorMap f b = a ∧
      IsPrimePeriodicOrbit (replicatorMap f) 2 (binaryPrior a) ∧
      IsDiscreteLocallyAsymptoticallyStable ((scalarReplicatorMap f)^[2]) a ∧
      IsHSO f 2 (binaryPrior a) ∧
      IsHO f (fun k : Fin 2 ↦ (replicatorMap f)^[k.1] (binaryPrior a)) ∧
      IsPeriodicReplicatorISO f 2 (binaryPrior a) ∧
      (∃ δ > 0, ∀ x : Fin 2 → ℝ, IsInteriorProbDist x → x ≠ binaryPrior a →
        dist x (binaryPrior a) < δ →
        isoResidual (replicatorIncentive f) id 2 (binaryPrior a) x > 0) := by
  intro A f a b
  have hinv := symGame_preserves_interior (c := 16 / 3) (by norm_num) (by norm_num)
  have hTa : scalarReplicatorMap f a = b := by
    dsimp only [a, b]; rw [scalarReplicatorMap_symGame]; norm_num
  have hTb : scalarReplicatorMap f b = a := by
    dsimp only [a, b]; rw [scalarReplicatorMap_symGame]; norm_num
  have hper : scalarReplicatorMap f (scalarReplicatorMap f a) = a := by rw [hTa, hTb]
  have hne : scalarReplicatorMap f a ≠ a := by rw [hTa]; norm_num [a, b]
  have hprime := (two_period_orbit_interior (f := f) (a := a) ⟨by norm_num, by norm_num⟩
    (by rw [hTa]; exact ⟨by norm_num, by norm_num⟩) hper hne).2
  have hda : HasDerivAt (scalarReplicatorMap f) (1 / 3) a := by
    convert hasDerivAt_scalarReplicatorMap_symGame (16 / 3) a using 1; norm_num [a]
  have hdb : HasDerivAt (scalarReplicatorMap f) (1 / 3) (scalarReplicatorMap f a) := by
    rw [hTa]
    convert hasDerivAt_scalarReplicatorMap_symGame (16 / 3) b using 1; norm_num [b]
  have hd2 : HasDerivAt ((scalarReplicatorMap f)^[2]) (1 / 9) a := by
    have hcomp := hdb.comp a hda
    convert hcomp using 1
    · funext u; simp [Function.iterate_succ_apply']
    · norm_num
  have hfix2 : ((scalarReplicatorMap f)^[2]) a = a := by
    simpa [Function.iterate_succ_apply'] using hper
  have hstab := isLocallyAsymptoticallyStable_of_abs_deriv_lt_one hfix2 hd2 (by norm_num)
  have hcont : Continuous (scalarReplicatorMap f) := continuous_scalarReplicatorMap_symGame (16 / 3)
  have hcont2 : Continuous ((scalarReplicatorMap f)^[2]) := hcont.iterate 2
  have ha_int : IsInteriorProbDist (binaryPrior a) :=
    isInteriorProbDist_binaryPrior_iff.mpr ⟨by norm_num [a], by norm_num [a]⟩
  have hprob : ∀ k : Fin 2, IsProbDist ((replicatorMap f)^[k.1] (binaryPrior a)) := fun k ↦ by
    fin_cases k
    · exact ha_int.isProbDist
    · exact (hinv _ ha_int).isProbDist
  have hhso := isHSO_of_isLocallyAsymptoticallyStable hprime hprob hstab
    ⟨1, by norm_num, hcont2.continuousOn⟩
  have hho := (isHO_of_isHSO ha_int hhso hcont2.continuousAt).2
  have hiso := proposition1_of_proposition2 ⟨by norm_num [a], by norm_num [a]⟩
    (by rw [hTa]; exact ⟨by norm_num [b], by norm_num [b]⟩) hne
    hcont.continuousAt hcont.continuousAt hstab
  have hres : ∃ δ > 0, ∀ x : Fin 2 → ℝ, IsInteriorProbDist x → x ≠ binaryPrior a →
      dist x (binaryPrior a) < δ →
      isoResidual (replicatorIncentive f) id 2 (binaryPrior a) x > 0 := by
    have hrep_iso : IsReplicatorISO f 2 (binaryPrior a) := by
      have h0 := (isPeriodicReplicatorISO_def f 2 (binaryPrior a)).mp hiso |>.2 0 (by simp)
      simpa using h0
    have hinc_iso : IsIncentiveISO (replicatorIncentive f) 2 (binaryPrior a) :=
      (isIncentiveISO_replicatorIncentive_iff f 2 (binaryPrior a) hinv).mpr hrep_iso
    have hinv_inc : ∀ y : Fin 2 → ℝ, IsInteriorProbDist y →
        IsInteriorProbDist (incentiveMap (replicatorIncentive f) y) := fun y hy ↦ by
      rw [incentiveMap_replicatorIncentive]; exact hinv y hy
    have hesc_iso : IsEscortIncentiveISO (replicatorIncentive f) id 2 (binaryPrior a) :=
      (isEscortIncentiveISO_id_iff (replicatorIncentive f) 2 (binaryPrior a) hinv_inc).mpr hinc_iso
    obtain ⟨_, _, _, δ, hδ_pos, hδ⟩ := (isEscortIncentiveISO_def _ _ _ _).mp hesc_iso
    exact ⟨δ, hδ_pos, fun x hx hne_x hdist ↦
      (isoResidual_pos_iff _ _ _ _ _).mpr (hδ x hx hne_x hdist)⟩
  exact ⟨hinv, hTa, hTb, hprime, hstab, hhso, hho, hiso, hres⟩

/-- Unstable fixed point that is nevertheless an ESS and an ISO of order `1`
(`A = (0, 16/3; 16/3, 0)`, `x̂ = 1/2`, derivative `-5/3`), demonstrating the unidirectionality of
stability vs. ESS in the discrete-time replicator map. -/
theorem witness_unstable_fixed_point_is_ess :
    let A := payoffMatrix2x2 0 (16 / 3) (16 / 3) 0
    let f := payoffFitness A
    let xHat := binaryPrior (1 / 2)
    scalarReplicatorMap f (1 / 2) = 1 / 2 ∧
      ¬ IsDiscreteLocallyAsymptoticallyStable (scalarReplicatorMap f) (1 / 2) ∧
      IsESS f xHat ∧
      IsReplicatorISO f 1 xHat := by
  intro A f xHat
  have hfix : scalarReplicatorMap f (1 / 2) = 1 / 2 := by
    rw [scalarReplicatorMap_symGame]; norm_num
  have hderiv : HasDerivAt (scalarReplicatorMap f) (-5 / 3) (1 / 2) := by
    convert hasDerivAt_scalarReplicatorMap_symGame (16 / 3) (1 / 2) using 1; norm_num
  have hunstab := not_isLocallyAsymptoticallyStable_of_one_lt_abs_deriv hfix hderiv (by norm_num)
  have hess := symGame_isESS_half (c := 16 / 3) (by norm_num)
  have hiso := (isReplicatorISO_one_iff_isESS f xHat).mpr hess
  exact ⟨hfix, hunstab, hess, hiso⟩

/-- Unstable prime 2-period orbit (`A = (0, 25/4; 25/4, 0)`, orbit `{1/5, 4/5}`, multiplier
`25/16`) that is neither locally asymptotically stable nor an HSO, yet is still a periodic ISO
(illustrating Proposition 2 and strict separation between HSO and ISO). -/
theorem witness_unstable_two_period_orbit_is_iso_not_hso :
    let A := payoffMatrix2x2 0 (25 / 4) (25 / 4) 0
    let f := payoffFitness A
    let a : ℝ := 1 / 5
    let b : ℝ := 4 / 5
    (∀ y : Fin 2 → ℝ, IsInteriorProbDist y → IsInteriorProbDist (replicatorMap f y)) ∧
      scalarReplicatorMap f a = b ∧
      scalarReplicatorMap f b = a ∧
      IsPrimePeriodicOrbit (replicatorMap f) 2 (binaryPrior a) ∧
      ¬ IsDiscreteLocallyAsymptoticallyStable ((scalarReplicatorMap f)^[2]) a ∧
      ¬ IsHSO f 2 (binaryPrior a) ∧
      IsPeriodicReplicatorISO f 2 (binaryPrior a) := by
  intro A f a b
  have hinv := symGame_preserves_interior (c := 25 / 4) (by norm_num) (by norm_num)
  have hTa : scalarReplicatorMap f a = b := by
    dsimp only [a, b]; rw [scalarReplicatorMap_symGame]; norm_num
  have hTb : scalarReplicatorMap f b = a := by
    dsimp only [a, b]; rw [scalarReplicatorMap_symGame]; norm_num
  have hper : scalarReplicatorMap f (scalarReplicatorMap f a) = a := by rw [hTa, hTb]
  have hne : scalarReplicatorMap f a ≠ a := by rw [hTa]; norm_num [a, b]
  have hprime := (two_period_orbit_interior (f := f) (a := a) ⟨by norm_num, by norm_num⟩
    (by rw [hTa]; exact ⟨by norm_num, by norm_num⟩) hper hne).2
  have hda : HasDerivAt (scalarReplicatorMap f) (5 / 4) a := by
    convert hasDerivAt_scalarReplicatorMap_symGame (25 / 4) a using 1; norm_num [a]
  have hdb : HasDerivAt (scalarReplicatorMap f) (5 / 4) (scalarReplicatorMap f a) := by
    rw [hTa]
    convert hasDerivAt_scalarReplicatorMap_symGame (25 / 4) b using 1; norm_num [b]
  have hd2 : HasDerivAt ((scalarReplicatorMap f)^[2]) (25 / 16) a := by
    have hcomp := hdb.comp a hda
    convert hcomp using 1
    · funext u; simp [Function.iterate_succ_apply']
    · norm_num
  have hfix2 : ((scalarReplicatorMap f)^[2]) a = a := by
    simpa [Function.iterate_succ_apply'] using hper
  have hunstab := not_isLocallyAsymptoticallyStable_of_one_lt_abs_deriv hfix2 hd2 (by norm_num)
  have hnot_hso : ¬ IsHSO f 2 (binaryPrior a) := by
    intro hhso
    obtain ⟨_, _, _, δ, hδ_pos, hδ⟩ := (isHSO_def f 2 (binaryPrior a)).mp hhso
    have hbound : ∀ᶠ u in nhds a,
        ‖((scalarReplicatorMap f)^[2]) u - ((scalarReplicatorMap f)^[2]) a -
          (u - a) • (25 / 16 : ℝ)‖ ≤ (1 / 4 : ℝ) * ‖u - a‖ :=
      (hasDerivAt_iff_isLittleO.mp hd2).bound (by norm_num)
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp hbound
    set ε : ℝ := min (min δ ρ) (1 / 5) / 2 with hε
    have hε_pos : 0 < ε := by
      positivity [lt_min (lt_min hδ_pos hρ_pos) (by norm_num : (0 : ℝ) < 1 / 5)]
    set u : ℝ := a + ε with hu
    have ha_val : a = 1 / 5 := rfl
    have hu_int : IsInteriorProbDist (binaryPrior u) := by
      refine isInteriorProbDist_binaryPrior_iff.mpr ⟨?_, ?_⟩
      · rw [hu, ha_val]; linarith
      · have hε_le : ε ≤ 1 / 10 := by
          have h1 : min (min δ ρ) (1 / 5) ≤ 1 / 5 := min_le_right _ _
          linarith [hε]
        rw [hu, ha_val]; linarith
    have hu_ne : binaryPrior u ≠ binaryPrior a := fun h ↦ by
      have h0 : u = a := by simpa using congrFun h 0
      linarith [hu]
    have hu_dist_δ : dist (binaryPrior u) (binaryPrior a) < δ := by
      rw [dist_binaryPrior, show u - a = ε by linarith [hu], abs_of_pos hε_pos]
      have h1 : min (min δ ρ) (1 / 5) ≤ δ := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith [hε]
    have hu_dist_ρ : dist u a < ρ := by
      rw [Real.dist_eq, show u - a = ε by linarith [hu], abs_of_pos hε_pos]
      have h1 : min (min δ ρ) (1 / 5) ≤ ρ := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith [hε]
    have hgt := hδ (binaryPrior u) hu_int hu_ne hu_dist_δ
    have hdiff := hso_sum_eq_two_mul_diff f 2
      (isProbDist_binaryPrior (p := a) (by norm_num [a]) (by norm_num [a])) hu_int.isProbDist
    have hiter0 : ((replicatorMap f)^[2] (binaryPrior u)) 0 = ((scalarReplicatorMap f)^[2]) u := by
      rw [replicatorMap_iterate_binaryPrior, binaryPrior_zero]
    rw [binaryPrior_zero, binaryPrior_zero, hiter0] at hdiff
    have h1 := hρ hu_dist_ρ
    simp only [Real.norm_eq_abs, smul_eq_mul, hfix2, show u - a = ε by linarith [hu],
      abs_of_pos hε_pos] at h1
    have hstep_gt : ((scalarReplicatorMap f)^[2]) u - u > 0 := by
      have hlow := (abs_le.mp h1).1
      rw [show ((scalarReplicatorMap f)^[2]) u - u =
        (((scalarReplicatorMap f)^[2]) u - a - ε * (25 / 16)) + (9 / 16) * ε by rw [hu]; ring]
      linarith [hlow, hε_pos]
    have hprod_neg : 2 * (a - u) * (((scalarReplicatorMap f)^[2]) u - u) < 0 := by
      have hau : a - u = -ε := by rw [hu]; ring
      rw [hau]
      nlinarith
    linarith
  have hcont : Continuous (scalarReplicatorMap f) := continuous_scalarReplicatorMap_symGame (25 / 4)
  have hiso := proposition2_two_period_is_periodic_iso ⟨by norm_num [a], by norm_num [a]⟩
    (by rw [hTa]; exact ⟨by norm_num [b], by norm_num [b]⟩) hper hne
    hcont.continuousAt hcont.continuousAt
  exact ⟨hinv, hTa, hTb, hprime, hunstab, hnot_hso, hiso⟩

end SymmetricGames

section StagHunt

/-- Stag-Hunt game (`A = (1, 0; 0, 1)`, Section IV): globally forward-invariant on the open
simplex, with unstable interior fixed point `1/2` (derivative `3/2`) that is neither an ESS nor
an ISO of order `1`. -/
theorem witness_stag_hunt_unstable_fixed_point_not_ess :
    let A := payoffMatrix2x2 1 0 0 1
    let f := payoffFitness A
    let xHat := binaryPrior (1 / 2)
    (∀ y : Fin 2 → ℝ, IsInteriorProbDist y → IsInteriorProbDist (replicatorMap f y)) ∧
      scalarReplicatorMap f (1 / 2) = 1 / 2 ∧
      ¬ IsDiscreteLocallyAsymptoticallyStable (scalarReplicatorMap f) (1 / 2) ∧
      ¬ IsESS f xHat ∧
      ¬ IsReplicatorISO f 1 xHat := by
  intro A f xHat
  have hscalar : ∀ u : ℝ, scalarReplicatorMap f u = u ^ 2 * (3 - 2 * u) := fun u ↦ by
    rw [scalarReplicatorMap_eq]
    simp only [f, A, payoffFitness_apply, Fin.sum_univ_two, payoffMatrix2x2_zero_zero,
      payoffMatrix2x2_zero_one, payoffMatrix2x2_one_zero, payoffMatrix2x2_one_one,
      binaryPrior_zero, binaryPrior_one]
    ring
  have hinv : ∀ y : Fin 2 → ℝ, IsInteriorProbDist y → IsInteriorProbDist (replicatorMap f y) := by
    intro y hy
    have hy_eq : y = binaryPrior (y 0) := eq_binaryPrior_of_sum_eq_one hy.sum_eq_one
    have ⟨hy0, hy1⟩ := isInteriorProbDist_binaryPrior_iff.mp (hy_eq ▸ hy)
    rw [hy_eq, binaryPrior_scalarReplicatorMap, isInteriorProbDist_binaryPrior_iff, hscalar]
    constructor
    · nlinarith [sq_pos_of_pos hy0]
    · have hid : 1 - (y 0) ^ 2 * (3 - 2 * y 0) = (1 - y 0) ^ 2 * (1 + 2 * y 0) := by ring
      have hpos : 0 < (1 - y 0) ^ 2 * (1 + 2 * y 0) :=
        mul_pos (sq_pos_of_pos (sub_pos.mpr hy1)) (by linarith)
      linarith
  have hfix : scalarReplicatorMap f (1 / 2) = 1 / 2 := by rw [hscalar]; norm_num
  have hderiv : HasDerivAt (scalarReplicatorMap f) (3 / 2) (1 / 2) := by
    have hfun : scalarReplicatorMap f = fun u : ℝ ↦ 3 * u ^ 2 - 2 * u ^ 3 := by
      funext u; rw [hscalar]; ring
    rw [hfun]
    have h1 : HasDerivAt (fun u : ℝ ↦ 3 * u ^ 2) (3 * (2 * (1 / 2 : ℝ))) (1 / 2) := by
      simpa using (hasDerivAt_pow 2 (1 / 2 : ℝ)).const_mul 3
    have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u ^ 3) (2 * (3 * (1 / 2 : ℝ) ^ 2)) (1 / 2) := by
      simpa using (hasDerivAt_pow 3 (1 / 2 : ℝ)).const_mul 2
    convert h1.sub h2 using 1; norm_num
  have hunstab := not_isLocallyAsymptoticallyStable_of_one_lt_abs_deriv hfix hderiv (by norm_num)
  have hnot_ess : ¬ IsESS f xHat := by
    intro hess
    obtain ⟨_, δ, hδ_pos, hδ⟩ := (isESS_def f xHat).mp hess
    set ε : ℝ := min δ (1 / 2) / 2 with hε
    have hε_pos : 0 < ε := by positivity [lt_min hδ_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    set u : ℝ := 1 / 2 + ε with hu
    have hu_int : IsInteriorProbDist (binaryPrior u) := by
      refine isInteriorProbDist_binaryPrior_iff.mpr ⟨by linarith [hu], ?_⟩
      have hle : ε ≤ 1 / 4 := by linarith [hε, min_le_right δ (1 / 2)]
      linarith [hu]
    have hu_ne : binaryPrior u ≠ xHat := fun h ↦ by
      have h0 : u = 1 / 2 := by simpa [xHat] using congrFun h 0
      linarith [hu]
    have hu_dist : dist (binaryPrior u) xHat < δ := by
      dsimp only [xHat]
      rw [dist_binaryPrior, show u - 1 / 2 = ε by linarith [hu], abs_of_pos hε_pos]
      linarith [hε, min_le_left δ (1 / 2)]
    have hgt := hδ (binaryPrior u) hu_int hu_ne hu_dist
    simp only [xHat, f, A, Fin.sum_univ_two, payoffFitness_apply, payoffMatrix2x2_zero_zero,
      payoffMatrix2x2_zero_one, payoffMatrix2x2_one_zero, payoffMatrix2x2_one_one,
      binaryPrior_zero, binaryPrior_one] at hgt
    nlinarith [hu, sq_pos_of_pos hε_pos]
  have hnot_iso : ¬ IsReplicatorISO f 1 xHat := by
    rwa [isReplicatorISO_one_iff_isESS]
  exact ⟨hinv, hfix, hunstab, hnot_ess, hnot_iso⟩

end StagHunt

end Papers.arxiv_2210_00520

end
