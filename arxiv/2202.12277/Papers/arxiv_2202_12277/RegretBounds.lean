module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grand-Clément, Christian Kroer,
   "Solving Optimization Problems with Blackwell Approachability", arXiv:2202.12277,
   https://arxiv.org/abs/2202.12277, DOI: https://doi.org/10.1287/moor.2023.1376. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2202_12277.Algorithm
public import Papers.arxiv_2202_12277.FolkTheorem

/-!
# Weighted Regret Bounds, Polynomial-Averaging Convergence Rates, and Alternation Descent

Formalization of Sections 3.2–3.4 and Appendices B and D of Julien Grand-Clément and Christian
Kroer, *Solving optimization problems with Blackwell approachability* (`arXiv:2202.12277`), in
complete real inner product spaces `E` and `H₂`:

1. **Weighted regret via polar distance**: `weightedRegretMin_le_sqrt_two_mul_infDist_polar`,
   compact specialization, and maximizing-player counterparts.
2. **Weighted regret bounds for CBA**: repaired polar-distance bound, weighted/average regret
   bounds for both players, and `cbaAggregate`/`cbaDecision` specializations.
3. **Weighted regret bounds for CBA+ with decoupled weights**: polar-cone Abel summation, norm
   bound, weighted/average regret bounds for both players, and `cbapAggregate`/`cbapDecision` forms.
4. **Polynomial weights and duality-gap convergence**: Bernoulli power-sum bounds, weight-factor
   inequalities, explicit non-asymptotic rates, and `Asymptotics.IsBigO` bounds for `CBA`/`CBA+`.
5. **Alternation descent**: single-step bounds and nonpositive drift corollaries discharging `himp`
   in `alternating_folk_dualityGap_le_of_nonpos`.
6. **Concrete `[Nontrivial]` witnesses**: active witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.«arxiv-2202.12277».bddBelow_weightedInner_of_norm_le`,
  `bddAbove_weightedInner_of_norm_le`,
  `weightedRegretMax_eq_weightedRegretMin_neg`, `weightedRegretMin_le_sqrt_two_mul_infDist_polar`,
  `weightedRegretMin_le_sqrt_two_mul_infDist_polar_of_isCompact`,
  `weightedRegretMax_le_sqrt_two_mul_infDist_polar`,
  `weightedRegretMax_le_sqrt_two_mul_infDist_polar_of_isCompact`.
- `Papers.«arxiv-2202.12277».cba_infDist_polar_le`, `cba_weightedRegretMin_le`,
  `cba_avgWeightedRegretMin_le`,
  `cba_weightedRegretMax_le`, `cba_avgWeightedRegretMax_le`, `cbaAggregate_infDist_polar_le`,
  `cbaDecision_weightedRegretMin_le`, `cbaDecision_avgWeightedRegretMin_le`,
  `cbaDecision_weightedRegretMax_le`.
- `Papers.«arxiv-2202.12277».weight_ratio_mono_iff`, `cbap_coneLe_weighted_sum`, `cbap_norm_le`,
  `cbap_infDist_polar_eq_norm`, `cbap_weightedRegretMin_le`, `cbap_avgWeightedRegretMin_le`,
  `cbap_weightedRegretMax_le`, `cbap_avgWeightedRegretMax_le`, `cbapAggregate_norm_le`,
  `cbapDecision_weightedRegretMin_le`, `cbapDecision_avgWeightedRegretMin_le`,
  `cbapDecision_weightedRegretMax_le`.
- `Papers.«arxiv-2202.12277».pow_div_succ_le_sum_pow`, `sum_pow_le_add_pow`,
  `sqrt_sum_pow_sq_div_sum_pow_le`,
  `sqrt_sum_pow_sq_div_sum_pow_le_of_le`, `cbap_poly_weight_factor_le`,
  `cbap_poly_weight_factor_le_of_le`, `cba_poly_dualityGap_le`, `cba_poly_dualityGap_le_of_le`,
  `cba_poly_dualityGap_isBigO`, `cbap_poly_dualityGap_le`, `cbap_poly_dualityGap_le_of_le`,
  `cbap_poly_dualityGap_isBigO`.
- `Papers.«arxiv-2202.12277».cbap_alternation_strict_improvement`,
  `cbap_alternation_strict_improvement_supNorm`, `cba_alternation_strict_improvement`,
  `cba_alternation_strict_improvement_supNorm`, `cbap_alternation_drift_nonpos`,
  `cba_alternation_drift_nonpos`.
- `Papers.«arxiv-2202.12277».fin2_cba_avgWeightedRegretMin_witness`,
  `fin2_cbap_avgWeightedRegretMin_witness`,
  `fin2_cbap_poly_dualityGap_witness`, `fin2_cbap_alternation_strict_improvement_supNorm_witness`.

## Source correspondence

- `\label{th:cba-linear-averaging-both}`, `\label{th:cbap-linear-averaging-only-policy}`,
  `\label{th:folk-final}`, `\label{app:proof-folk-final}`,
  `\label{th:alternation-works-bilinear-case}`, `\label{app:proof-alternation-is-improving}`.
-/

@[expose] public section
namespace Papers.arxiv_2202_12277

/-! ### 1. Weighted regret bound via polar distance -/
section PolarRegret
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a set `X` bounded in norm by `κ`, `z ↦ ∑ t < T, w t * ⟪f t, z⟫_ℝ` is bounded below. -/
theorem bddBelow_weightedInner_of_norm_le {κ : ℝ} {X : Set E}
    (hκX : ∀ x ∈ X, ‖x‖ ≤ κ) (T : ℕ) (w : ℕ → ℝ) (f : ℕ → E) :
    BddBelow ((fun z : E ↦ ∑ t ∈ Finset.range T, w t * inner ℝ (f t) z) '' X) := by
  refine ⟨-(∑ t ∈ Finset.range T, |w t| * ‖f t‖ * κ), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have habs : |∑ t ∈ Finset.range T, w t * inner ℝ (f t) z| ≤
      ∑ t ∈ Finset.range T, |w t| * ‖f t‖ * κ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm (f t) z).trans
      (mul_le_mul_of_nonneg_left (hκX z hz) (norm_nonneg _))) (abs_nonneg _)
  exact (abs_le.mp habs).1

/-- On a set `Y` bounded in norm by `κ`, `z ↦ ∑ t < T, w t * ⟪g t, z⟫_ℝ` is bounded above. -/
theorem bddAbove_weightedInner_of_norm_le {κ : ℝ} {Y : Set E}
    (hκY : ∀ y ∈ Y, ‖y‖ ≤ κ) (T : ℕ) (w : ℕ → ℝ) (g : ℕ → E) :
    BddAbove ((fun z : E ↦ ∑ t ∈ Finset.range T, w t * inner ℝ (g t) z) '' Y) := by
  refine ⟨∑ t ∈ Finset.range T, |w t| * ‖g t‖ * κ, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_))
  intro t _; rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm (g t) z).trans
    (mul_le_mul_of_nonneg_left (hκY z hz) (norm_nonneg _))) (abs_nonneg _)

open Pointwise in
/-- The maximizing player's weighted regret for `g` equals the minimizing player's weighted regret
for `fun t ↦ -g t`. -/
theorem weightedRegretMax_eq_weightedRegretMin_neg (T : ℕ) (w : ℕ → ℝ) (Y : Set E)
    (g y : ℕ → E) :
    weightedRegretMax T w Y g y = weightedRegretMin T w Y (fun t ↦ -g t) y := by
  rw [weightedRegretMax_apply, weightedRegretMin_apply]
  have hsum_y : ∑ t ∈ Finset.range T, w t * inner ℝ (-g t) (y t) =
      -(∑ t ∈ Finset.range T, w t * inner ℝ (g t) (y t)) := by
    simp [inner_neg_left, Finset.sum_neg_distrib]
  have himg : ((fun z : E ↦ ∑ t ∈ Finset.range T, w t * inner ℝ (-g t) z) '' Y) =
      -((fun z : E ↦ ∑ t ∈ Finset.range T, w t * inner ℝ (g t) z) '' Y) := by
    ext r; simp only [Set.mem_image, Set.mem_neg, inner_neg_left, mul_neg, Finset.sum_neg_distrib]
    exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨z, hz, by linarith⟩, fun ⟨z, hz, h⟩ ↦ ⟨z, hz, by linarith⟩⟩
  rw [hsum_y, himg, Real.sInf_neg]; ring

variable [CompleteSpace E]

/-- **Polar-distance regret bound (minimizing player)**: for closed, bounded, convex, nonempty `X`
bounded in norm by `κ > 0`, `weightedRegretMin T w X f x ≤
√2 * κ * Metric.infDist (∑ t < T, w t • payoffVec κ (f t) (x t)) (C.polar : Set _)`. -/
theorem weightedRegretMin_le_sqrt_two_mul_infDist_polar {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (hX_ne : X.Nonempty) (hκX : ∀ x ∈ X, ‖x‖ ≤ κ) (T : ℕ) (w : ℕ → ℝ) (f x : ℕ → E) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    weightedRegretMin T w X f x ≤ Real.sqrt 2 * κ *
      Metric.infDist (∑ t ∈ Finset.range T, w t • payoffVec κ (f t) (x t)) (C.polar : Set _) := by
  intro C
  set U : WithLp 2 (ℝ × E) := ∑ t ∈ Finset.range T, w t • payoffVec κ (f t) (x t)
  have hreg : ∀ z ∈ X, (∑ t ∈ Finset.range T, w t * inner ℝ (f t) (x t)) -
      Real.sqrt 2 * κ * Metric.infDist U (C.polar : Set _) ≤
        ∑ t ∈ Finset.range T, w t * inner ℝ (f t) z := by
    intro z hz
    set kz : WithLp 2 (ℝ × E) := WithLp.toLp 2 (κ, z)
    have hkz_pos : 0 < ‖kz‖ := norm_pos_iff.mpr fun h0 ↦
      hκ.ne' <| by simpa [kz] using congrArg (fun p : WithLp 2 (ℝ × E) ↦ p.fst) h0
    set wVec : WithLp 2 (ℝ × E) := ‖kz‖⁻¹ • kz
    have hw_ball : wVec ∈ Metric.closedBall (0 : WithLp 2 (ℝ × E)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hkz_pos.le), inv_mul_cancel₀ hkz_pos.ne']
    have hbdd : BddAbove ((inner ℝ U ·) ''
        ((C : Set _) ∩ Metric.closedBall (0 : WithLp 2 (ℝ × E)) 1)) := by
      refine ⟨‖U‖, ?_⟩; rintro _ ⟨q, hq, rfl⟩
      exact (real_inner_le_norm U q).trans (mul_le_of_le_one_right (norm_nonneg U)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hq.2))
    have hw_cone : wVec ∈ C := by
      have hkz_mem : kz ∈ C := by
        simpa only [one_smul] using ProperCone.mem_liftedCone_kappa_smul zero_le_one hz
      exact C.smul_mem hkz_mem (inv_nonneg.mpr hkz_pos.le)
    have hinner_le : inner ℝ U wVec ≤ Metric.infDist U (C.polar : Set _) := by
      rw [C.infDist_polar_eq_sSup_inner_inter_closedBall U]
      exact le_csSup hbdd ⟨wVec, ⟨hw_cone, hw_ball⟩, rfl⟩
    have hinner_kz : inner ℝ U kz = (∑ t ∈ Finset.range T, w t * inner ℝ (f t) (x t)) -
        ∑ t ∈ Finset.range T, w t * inner ℝ (f t) z := by
      rw [sum_inner, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real, WithLp.prod_inner_apply]
      change w t * (inner ℝ (payoffVec κ (f t) (x t)).fst kz.fst +
        inner ℝ (payoffVec κ (f t) (x t)).snd kz.snd) = _
      rw [payoffVec_fst, payoffVec_snd, RCLike.inner_apply, RCLike.conj_to_real, inner_neg_left]
      have hkf : kz.fst = κ := rfl; have hks : kz.snd = z := rfl
      rw [hkf, hks, mul_div_cancel₀ _ hκ.ne']; ring
    have hmul_le : inner ℝ U kz ≤ ‖kz‖ * Metric.infDist U (C.polar : Set _) := by
      rw [inner_smul_right] at hinner_le
      have h := mul_le_mul_of_nonneg_left hinner_le hkz_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hkz_pos.ne', one_mul] at h
    have hscale : ‖kz‖ * Metric.infDist U (C.polar : Set _) ≤
        Real.sqrt 2 * κ * Metric.infDist U (C.polar : Set _) :=
      mul_le_mul_of_nonneg_right
        (ProperCone.norm_toLp_le_sqrt_two_mul_of_norm_le hκ.le (hκX z hz))
        Metric.infDist_nonneg
    linarith [hmul_le.trans hscale]
  have hinf : (∑ t ∈ Finset.range T, w t * inner ℝ (f t) (x t)) -
        Real.sqrt 2 * κ * Metric.infDist U (C.polar : Set _) ≤
      sInf ((fun z : E ↦ ∑ t ∈ Finset.range T, w t * inner ℝ (f t) z) '' X) :=
    le_csInf (hX_ne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hreg z hz)
  rw [weightedRegretMin_apply]; linarith

/-- Compact specialization of `weightedRegretMin_le_sqrt_two_mul_infDist_polar`. -/
theorem weightedRegretMin_le_sqrt_two_mul_infDist_polar_of_isCompact {κ : ℝ} {hκ : 0 < κ}
    {X : Set E} {hX_conv : Convex ℝ X} (hX_comp : IsCompact X) (hX_ne : X.Nonempty)
    (hκX : ∀ x ∈ X, ‖x‖ ≤ κ) (T : ℕ) (w : ℕ → ℝ) (f x : ℕ → E) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_comp.isClosed hX_comp.isBounded
    weightedRegretMin T w X f x ≤ Real.sqrt 2 * κ *
      Metric.infDist (∑ t ∈ Finset.range T, w t • payoffVec κ (f t) (x t)) (C.polar : Set _) :=
  weightedRegretMin_le_sqrt_two_mul_infDist_polar hX_ne hκX T w f x

/-- **Polar-distance regret bound (maximizing player)** via `fun t ↦ -g t`. -/
theorem weightedRegretMax_le_sqrt_two_mul_infDist_polar {κ : ℝ} {hκ : 0 < κ} {Y : Set E}
    {hY_conv : Convex ℝ Y} {hY_closed : IsClosed Y} {hY_bdd : Bornology.IsBounded Y}
    (hY_ne : Y.Nonempty) (hκY : ∀ y ∈ Y, ‖y‖ ≤ κ) (T : ℕ) (w : ℕ → ℝ) (g y : ℕ → E) :
    let C := ProperCone.liftedCone κ hκ hY_conv hY_closed hY_bdd
    weightedRegretMax T w Y g y ≤ Real.sqrt 2 * κ *
      Metric.infDist (∑ t ∈ Finset.range T, w t • payoffVec κ (-g t) (y t)) (C.polar : Set _) := by
  rw [weightedRegretMax_eq_weightedRegretMin_neg]
  exact weightedRegretMin_le_sqrt_two_mul_infDist_polar hY_ne hκY T w (fun t ↦ -g t) y

/-- Compact specialization of `weightedRegretMax_le_sqrt_two_mul_infDist_polar`. -/
theorem weightedRegretMax_le_sqrt_two_mul_infDist_polar_of_isCompact {κ : ℝ} {hκ : 0 < κ}
    {Y : Set E} {hY_conv : Convex ℝ Y} (hY_comp : IsCompact Y) (hY_ne : Y.Nonempty)
    (hκY : ∀ y ∈ Y, ‖y‖ ≤ κ) (T : ℕ) (w : ℕ → ℝ) (g y : ℕ → E) :
    let C := ProperCone.liftedCone κ hκ hY_conv hY_comp.isClosed hY_comp.isBounded
    weightedRegretMax T w Y g y ≤ Real.sqrt 2 * κ *
      Metric.infDist (∑ t ∈ Finset.range T, w t • payoffVec κ (-g t) (y t)) (C.polar : Set _) :=
  weightedRegretMax_le_sqrt_two_mul_infDist_polar hY_ne hκY T w g y
end PolarRegret
/-! ### 2. Weighted regret bounds for CBA -/
section CBARegret
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
section CBAMin
variable {κ L : ℝ} {hκ : 0 < κ} {X : Set E} {hX_conv : Convex ℝ X} {hX_closed : IsClosed X}
  {hX_bdd : Bornology.IsBounded X} {x₀ : E} (hx₀ : x₀ ∈ X) {x : ℕ → E} (hx0 : x 0 ∈ X)
  (hκX : ∀ z ∈ X, ‖z‖ ≤ κ) (hL : 0 ≤ L) {T : ℕ} (ω : ℕ → ℝ) (f : ℕ → E)
  (hf : ∀ t < T, ‖f t‖ ≤ L) (u : ℕ → WithLp 2 (ℝ × E)) (hu0 : u 0 = ω 0 • payoffVec κ (f 0) (x 0))
  (hx_succ : ∀ t, t + 1 < T → x (t + 1) =
    chooseDecisionCBA (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ (u t))
  (hu_succ : ∀ t, t + 1 < T →
    u (t + 1) = updatePayoffCBA κ (u t) (x (t + 1)) (f (t + 1)) (ω (t + 1)))
include hx₀ hx0 hκX hL hf hu0 hx_succ hu_succ
private lemma cba_trajectory_sum_and_dist_sq : ∀ k < T,
    u k = ∑ t ∈ Finset.range (k + 1), ω t • payoffVec κ (f t) (x t) ∧
      Metric.infDist (u k)
        ((ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd).polar : Set _) ^ 2 ≤
        2 * L ^ 2 * ∑ t ∈ Finset.range (k + 1), ω t ^ 2 := by
  set C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
  intro k hk; induction k with
  | zero =>
    refine ⟨by simp [hu0], ?_⟩
    have hv0_sq : ‖payoffVec κ (f 0) (x 0)‖ ^ 2 ≤ 2 * L ^ 2 := by
      have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
        (norm_payoffVec_le_sqrt_two_mul hκ hL (hκX _ hx0) (hf 0 hk))
      rwa [mul_pow, Real.sq_sqrt zero_le_two] at h
    have hsq0 : Metric.infDist (u 0) (C.polar : Set _) ^ 2 ≤ ‖u 0‖ ^ 2 :=
      (sq_le_sq₀ Metric.infDist_nonneg (norm_nonneg _)).mpr
        (by simpa [dist_zero_right] using Metric.infDist_le_dist_of_mem C.polar.zero_mem)
    have hnorm0 : ‖u 0‖ ^ 2 ≤ 2 * L ^ 2 * ω 0 ^ 2 := by
      rw [hu0, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; nlinarith [sq_nonneg (ω 0)]
    rw [Nat.zero_add, Finset.sum_range_one]; exact hsq0.trans hnorm0
  | succ k ih =>
    obtain ⟨ih_sum, ih_dist⟩ := ih (Nat.lt_of_succ_lt hk)
    refine ⟨by rw [Finset.sum_range_succ, ← ih_sum, hu_succ k hk, updatePayoffCBA_apply], ?_⟩
    have hstep := cba_infDist_polar_sq_step (hκ := hκ) (hX_conv := hX_conv)
      (hX_closed := hX_closed) (hX_bdd := hX_bdd) x₀ (u k) (f (k + 1)) (ω (k + 1))
    dsimp only at hstep; rw [← hx_succ k hk, ← hu_succ k hk] at hstep
    have hv_sq : ‖payoffVec κ (f (k + 1)) (x (k + 1))‖ ^ 2 ≤ 2 * L ^ 2 := by
      have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_payoffVec_le_sqrt_two_mul
        hκ hL (hκX _ (hx_succ k hk ▸ chooseDecisionCBA_mem hx₀ _)) (hf (k + 1) hk))
      rwa [mul_pow, Real.sq_sqrt zero_le_two] at h
    calc Metric.infDist (u (k + 1)) (C.polar : Set _) ^ 2
        ≤ Metric.infDist (u k) (C.polar : Set _) ^ 2 +
            ω (k + 1) ^ 2 * ‖payoffVec κ (f (k + 1)) (x (k + 1))‖ ^ 2 := hstep
      _ ≤ 2 * L ^ 2 * ∑ t ∈ Finset.range (k + 1), ω t ^ 2 + ω (k + 1) ^ 2 * (2 * L ^ 2) :=
        add_le_add ih_dist (mul_le_mul_of_nonneg_left hv_sq (sq_nonneg _))
      _ = 2 * L ^ 2 * ∑ t ∈ Finset.range (k + 2), ω t ^ 2 := by
        nth_rw 2 [Finset.sum_range_succ]; ring

/-- **Repaired polar-distance bound for CBA**. -/
theorem cba_infDist_polar_le (hT : 0 < T) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    Metric.infDist (u (T - 1)) (C.polar : Set _) ≤
      Real.sqrt 2 * L * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) := by
  intro C
  have hmem := (cba_trajectory_sum_and_dist_sq hx₀ hx0 hκX hL ω f hf u hu0 hx_succ hu_succ
    (T - 1) (Nat.sub_lt hT Nat.one_pos)).2
  rw [Nat.sub_add_cancel hT] at hmem
  refine (sq_le_sq₀ Metric.infDist_nonneg (by positivity)).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
    Real.sq_sqrt (Finset.sum_nonneg fun t _ ↦ sq_nonneg (ω t))]; linarith

/-- **Repaired weighted regret bound for CBA (minimizing player)**. -/
theorem cba_weightedRegretMin_le (hT : 0 < T) :
    weightedRegretMin T ω X f x ≤ 2 * κ * L * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) := by
  have hsum := (cba_trajectory_sum_and_dist_sq hx₀ hx0 hκX hL ω f hf u hu0 hx_succ hu_succ
    (T - 1) (Nat.sub_lt hT Nat.one_pos)).1
  rw [Nat.sub_add_cancel hT] at hsum
  have hpolar := weightedRegretMin_le_sqrt_two_mul_infDist_polar (hκ := hκ) (hX_conv := hX_conv)
    (hX_closed := hX_closed) (hX_bdd := hX_bdd) ⟨x₀, hx₀⟩ hκX T ω f x
  dsimp only at hpolar; rw [← hsum] at hpolar
  have hdist := cba_infDist_polar_le hx₀ hx0 hκX hL ω f hf u hu0 hx_succ hu_succ hT
  dsimp only at hdist
  refine hpolar.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq ?_)
  rw [show Real.sqrt 2 * κ * (Real.sqrt 2 * L * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2)) =
      (Real.sqrt 2 * Real.sqrt 2) * κ * L * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) by ring,
    Real.mul_self_sqrt zero_le_two]

/-- **Repaired average weighted regret bound for CBA (minimizing player)**. -/
theorem cba_avgWeightedRegretMin_le (hS : 0 < ∑ t ∈ Finset.range T, ω t) :
    weightedRegretMin T ω X f x / (∑ t ∈ Finset.range T, ω t) ≤
      2 * κ * L * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) / (∑ t ∈ Finset.range T, ω t) :=
  div_le_div_of_nonneg_right (cba_weightedRegretMin_le hx₀ hx0 hκX hL ω f hf u hu0 hx_succ
    hu_succ (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hS)) hS.le
end CBAMin
section CBAMax
variable {κ L : ℝ} {hκ : 0 < κ} {Y : Set E} {hY_conv : Convex ℝ Y} {hY_closed : IsClosed Y}
  {hY_bdd : Bornology.IsBounded Y} {y₀ : E} (hy₀ : y₀ ∈ Y) {y : ℕ → E} (hy0 : y 0 ∈ Y)
  (hκY : ∀ z ∈ Y, ‖z‖ ≤ κ) (hL : 0 ≤ L) {T : ℕ} (ω : ℕ → ℝ) (g : ℕ → E)
  (hg : ∀ t < T, ‖g t‖ ≤ L) (v : ℕ → WithLp 2 (ℝ × E)) (hv0 : v 0 = ω 0 • payoffVec κ (-g 0) (y 0))
  (hy_succ : ∀ t, t + 1 < T → y (t + 1) =
    chooseDecisionCBA (ProperCone.liftedCone κ hκ hY_conv hY_closed hY_bdd) κ y₀ (v t))
  (hv_succ : ∀ t, t + 1 < T →
    v (t + 1) = updatePayoffCBA κ (v t) (y (t + 1)) (-g (t + 1)) (ω (t + 1)))
include hy₀ hy0 hκY hL hg hv0 hy_succ hv_succ

/-- **Repaired weighted regret bound for CBA (maximizing player)** running on `fun t ↦ -g t`. -/
theorem cba_weightedRegretMax_le (hT : 0 < T) :
    weightedRegretMax T ω Y g y ≤ 2 * κ * L * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) := by
  rw [weightedRegretMax_eq_weightedRegretMin_neg]
  exact cba_weightedRegretMin_le hy₀ hy0 hκY hL ω (fun t ↦ -g t)
    (fun t ht ↦ by simpa only [norm_neg] using hg t ht) v hv0 hy_succ hv_succ hT

/-- **Repaired average weighted regret bound for CBA (maximizing player)**. -/
theorem cba_avgWeightedRegretMax_le (hS : 0 < ∑ t ∈ Finset.range T, ω t) :
    weightedRegretMax T ω Y g y / (∑ t ∈ Finset.range T, ω t) ≤
      2 * κ * L * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) / (∑ t ∈ Finset.range T, ω t) :=
  div_le_div_of_nonneg_right (cba_weightedRegretMax_le hy₀ hy0 hκY hL ω g hg v hv0 hy_succ hv_succ
    (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hS)) hS.le
end CBAMax
section CBASpec
variable {κ L : ℝ} {hκ : 0 < κ} {X : Set E} {hX_conv : Convex ℝ X} {hX_closed : IsClosed X}
  {hX_bdd : Bornology.IsBounded X} {x₀ : E} (hx₀ : x₀ ∈ X) (hκX : ∀ z ∈ X, ‖z‖ ≤ κ)
  (hL : 0 ≤ L) {T : ℕ} (ω : ℕ → ℝ) (loss : ℕ → E → E) (hloss : ∀ t < T, ‖loss t (cbaDecision
    (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ ω loss t)‖ ≤ L)
include hx₀ hκX hL hloss

/-- Specialization of `cba_infDist_polar_le` to `cbaAggregate` and `cbaDecision`. -/
theorem cbaAggregate_infDist_polar_le (hT : 0 < T) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    Metric.infDist (cbaAggregate C κ x₀ ω loss (T - 1)) (C.polar : Set _) ≤
      Real.sqrt 2 * L * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) := by
  intro C; exact cba_infDist_polar_le (x := cbaDecision C κ x₀ ω loss) hx₀ hx₀ hκX hL ω
    (fun t ↦ loss t (cbaDecision C κ x₀ ω loss t)) hloss (cbaAggregate C κ x₀ ω loss)
    (by rw [cbaAggregate_zero, cbaDecision_zero]) (fun t _ ↦ cbaDecision_succ C κ x₀ ω loss t)
    (fun t _ ↦ cbaAggregate_succ C κ x₀ ω loss t) hT

/-- Specialization of `cba_weightedRegretMin_le` to `cbaDecision`. -/
theorem cbaDecision_weightedRegretMin_le (hT : 0 < T) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    weightedRegretMin T ω X (fun t ↦ loss t (cbaDecision C κ x₀ ω loss t))
        (cbaDecision C κ x₀ ω loss) ≤ 2 * κ * L * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) := by
  intro C; exact cba_weightedRegretMin_le (x := cbaDecision C κ x₀ ω loss) hx₀ hx₀ hκX hL ω
    (fun t ↦ loss t (cbaDecision C κ x₀ ω loss t)) hloss (cbaAggregate C κ x₀ ω loss)
    (by rw [cbaAggregate_zero, cbaDecision_zero]) (fun t _ ↦ cbaDecision_succ C κ x₀ ω loss t)
    (fun t _ ↦ cbaAggregate_succ C κ x₀ ω loss t) hT

/-- Specialization of `cba_avgWeightedRegretMin_le` to `cbaDecision`. -/
theorem cbaDecision_avgWeightedRegretMin_le (hS : 0 < ∑ t ∈ Finset.range T, ω t) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    weightedRegretMin T ω X (fun t ↦ loss t (cbaDecision C κ x₀ ω loss t))
        (cbaDecision C κ x₀ ω loss) / (∑ t ∈ Finset.range T, ω t) ≤
      2 * κ * L * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) / (∑ t ∈ Finset.range T, ω t) :=
  div_le_div_of_nonneg_right (cbaDecision_weightedRegretMin_le hx₀ hκX hL ω loss hloss
    (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hS)) hS.le
end CBASpec
/-- Specialization of `cba_weightedRegretMax_le` to `cbaDecision` driven by negated gains. -/
theorem cbaDecision_weightedRegretMax_le {κ L : ℝ} {hκ : 0 < κ} {Y : Set E}
    {hY_conv : Convex ℝ Y} {hY_closed : IsClosed Y} {hY_bdd : Bornology.IsBounded Y}
    {y₀ : E} (hy₀ : y₀ ∈ Y) (hκY : ∀ z ∈ Y, ‖z‖ ≤ κ) (hL : 0 ≤ L) {T : ℕ} (hT : 0 < T)
    (ω : ℕ → ℝ) (gain : ℕ → E → E) (hgain : ∀ t < T, ‖gain t (cbaDecision
      (ProperCone.liftedCone κ hκ hY_conv hY_closed hY_bdd) κ y₀ ω (fun s z ↦ -gain s z) t)‖ ≤ L) :
    let C := ProperCone.liftedCone κ hκ hY_conv hY_closed hY_bdd
    let y := cbaDecision C κ y₀ ω (fun s z ↦ -gain s z)
    weightedRegretMax T ω Y (fun t ↦ gain t (y t)) y ≤
      2 * κ * L * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) := by
  intro C y
  exact cba_weightedRegretMax_le (y := y) hy₀ hy₀ hκY hL ω (fun t ↦ gain t (y t)) hgain
    (cbaAggregate C κ y₀ ω (fun s z ↦ -gain s z))
    (by dsimp only [y]; rw [cbaAggregate_zero, cbaDecision_zero])
    (fun t _ ↦ cbaDecision_succ C κ y₀ ω (fun s z ↦ -gain s z) t)
    (fun t _ ↦ cbaAggregate_succ C κ y₀ ω (fun s z ↦ -gain s z) t) hT
end CBARegret
/-! ### 3. Weighted regret bounds for CBA+ with decoupled weights -/
section CBApRegret
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Equivalence between `θ t / ω t ≤ θ (t + 1) / ω (t + 1)` and
`ω (t + 1) / ω t ≤ θ (t + 1) / θ t` when `0 < θ t`, `0 < ω t`, and `0 < ω (t + 1)`. -/
theorem weight_ratio_mono_iff {θ ω : ℕ → ℝ} {t : ℕ}
    (hθt : 0 < θ t) (hωt : 0 < ω t) (hωt1 : 0 < ω (t + 1)) :
    θ t / ω t ≤ θ (t + 1) / ω (t + 1) ↔ ω (t + 1) / ω t ≤ θ (t + 1) / θ t := by
  rw [div_le_div_iff₀ hωt hωt1, div_le_div_iff₀ hωt hθt]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Abel summation in the polar cone order for CBA+**: for a `CBA+` trajectory with repaired
projected initialization, `0 < ω t`, `0 ≤ θ t`, and `θ t / ω t ≤ θ (t + 1) / ω (t + 1)`,
`C.polar.ConeLe ((θ (T - 1) / ω (T - 1)) • u (T - 1)) (∑ t < T, θ t • payoffVec κ (f t) (x t))`. -/
theorem cbap_coneLe_weighted_sum {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (hκX : ∀ z ∈ X, ‖z‖ ≤ κ) {T : ℕ} (hT : 0 < T) (ω θ : ℕ → ℝ)
    (hω : ∀ t < T, 0 < ω t) (hθ : ∀ t < T, 0 ≤ θ t)
    (hmono : ∀ t, t + 1 < T → θ t / ω t ≤ θ (t + 1) / ω (t + 1)) (f x : ℕ → E)
    (u : ℕ → WithLp 2 (ℝ × E)) (hu0 : u 0 =
      (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd).proj (ω 0 • payoffVec κ (f 0) (x 0)))
    (hu_succ : ∀ t, t + 1 < T → u (t + 1) = updatePayoffCBAp
      (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ
      (u t) (x (t + 1)) (f (t + 1)) (ω (t + 1))) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    C.polar.ConeLe ((θ (T - 1) / ω (T - 1)) • u (T - 1))
      (∑ t ∈ Finset.range T, θ t • payoffVec κ (f t) (x t)) := by
  set C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
  suffices h : ∀ k < T, u k ∈ C ∧ C.polar.ConeLe ((θ k / ω k) • u k)
      (∑ t ∈ Finset.range (k + 1), θ t • payoffVec κ (f t) (x t)) by
    have hk := (h (T - 1) (Nat.sub_lt hT Nat.one_pos)).2; rwa [Nat.sub_add_cancel hT] at hk
  intro k hk; induction k with
  | zero =>
    refine ⟨hu0 ▸ C.proj_mem _, ?_⟩
    have hinit : C.polar.ConeLe (u 0) (ω 0 • payoffVec κ (f 0) (x 0)) :=
      hu0 ▸ cbap_polar_coneLe_init C (payoffVec κ (f 0) (x 0)) (ω 0)
    have hscaled := ProperCone.ConeLe.smul (div_nonneg (hθ 0 hk) (hω 0 hk).le) hinit
    rw [smul_smul, div_mul_cancel₀ _ (hω 0 hk).ne'] at hscaled
    rw [Nat.zero_add, Finset.sum_range_one]; exact hscaled
  | succ k ih =>
    obtain ⟨ih_mem, ih_le⟩ := ih (Nat.lt_of_succ_lt hk)
    refine ⟨hu_succ k hk ▸ updatePayoffCBAp_mem C κ _ _ _ _, ?_⟩
    have hstep : C.polar.ConeLe (u (k + 1) - u k)
        (ω (k + 1) • payoffVec κ (f (k + 1)) (x (k + 1))) := by
      rw [hu_succ k hk, updatePayoffCBAp_apply]
      exact cbap_polar_coneLe_step C (u k) (payoffVec κ (f (k + 1)) (x (k + 1))) (ω (k + 1))
    have hscaled := ProperCone.ConeLe.smul (div_nonneg (hθ (k + 1) hk) (hω (k + 1) hk).le) hstep
    rw [smul_smul, div_mul_cancel₀ _ (hω (k + 1) hk).ne'] at hscaled
    have hadd := ProperCone.ConeLe.add ih_le hscaled
    rw [← Finset.sum_range_succ, show (θ k / ω k) • u k +
      (θ (k + 1) / ω (k + 1)) • (u (k + 1) - u k) = (θ (k + 1) / ω (k + 1)) • u (k + 1) +
        (θ (k + 1) / ω (k + 1) - θ k / ω k) • (-u k) by module] at hadd
    exact ProperCone.ConeLe.of_add_mem_right
      (C.polar.smul_mem (ProperCone.neg_mem_polar_liftedCone_of_mem hκX ih_mem)
        (sub_nonneg.mpr (hmono k hk))) hadd
section CBApMin

variable {κ L : ℝ} {hκ : 0 < κ} {X : Set E} {hX_conv : Convex ℝ X} {hX_closed : IsClosed X}
  {hX_bdd : Bornology.IsBounded X} {x₀ : E} (hx₀ : x₀ ∈ X) {x : ℕ → E} (hx0 : x 0 ∈ X)
  (hκX : ∀ z ∈ X, ‖z‖ ≤ κ) (hL : 0 ≤ L) {T : ℕ} (ω : ℕ → ℝ) (f : ℕ → E)
  (hf : ∀ t < T, ‖f t‖ ≤ L) (u : ℕ → WithLp 2 (ℝ × E)) (hu0 : u 0 =
    (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd).proj (ω 0 • payoffVec κ (f 0) (x 0)))
  (hx_succ : ∀ t, t + 1 < T → x (t + 1) = chooseDecision κ x₀ (u t))
  (hu_succ : ∀ t, t + 1 < T → u (t + 1) = updatePayoffCBAp
    (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ
    (u t) (x (t + 1)) (f (t + 1)) (ω (t + 1)))

include hx₀ hx0 hκX hL hf hu0 hx_succ hu_succ
private lemma cbap_trajectory_mem_and_norm_sq :
    ∀ k < T, u k ∈ ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd ∧
      ‖u k‖ ^ 2 ≤ 2 * L ^ 2 * ∑ t ∈ Finset.range (k + 1), ω t ^ 2 := by
  set C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
  intro k hk; induction k with
  | zero =>
    refine ⟨hu0 ▸ C.proj_mem _, ?_⟩
    have hv0_sq : ‖payoffVec κ (f 0) (x 0)‖ ^ 2 ≤ 2 * L ^ 2 := by
      have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
        (norm_payoffVec_le_sqrt_two_mul hκ hL (hκX _ hx0) (hf 0 hk))
      rwa [mul_pow, Real.sq_sqrt zero_le_two] at h
    have hsq0 : ‖u 0‖ ^ 2 ≤ ‖ω 0 • payoffVec κ (f 0) (x 0)‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hu0 ▸ C.norm_proj_le_norm _)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsq0
    rw [Nat.zero_add, Finset.sum_range_one]; nlinarith [sq_nonneg (ω 0)]
  | succ k ih =>
    obtain ⟨ih_mem, ih_norm⟩ := ih (Nat.lt_of_succ_lt hk)
    refine ⟨hu_succ k hk ▸ updatePayoffCBAp_mem C κ _ _ _ _, ?_⟩
    have hstep := cbap_norm_sq_step x₀ ih_mem (f (k + 1)) (ω (k + 1))
    dsimp only at hstep; rw [← hx_succ k hk, ← hu_succ k hk] at hstep
    have hv_sq : ‖payoffVec κ (f (k + 1)) (x (k + 1))‖ ^ 2 ≤ 2 * L ^ 2 := by
      have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_payoffVec_le_sqrt_two_mul
        hκ hL (hκX _ (hx_succ k hk ▸ chooseDecision_mem_of_mem_liftedCone hx₀ ih_mem))
        (hf (k + 1) hk))
      rwa [mul_pow, Real.sq_sqrt zero_le_two] at h
    calc ‖u (k + 1)‖ ^ 2 ≤ ‖u k‖ ^ 2 + ω (k + 1) ^ 2 * ‖payoffVec κ (f (k + 1)) (x (k + 1))‖ ^ 2 :=
        hstep
      _ ≤ 2 * L ^ 2 * ∑ t ∈ Finset.range (k + 1), ω t ^ 2 + ω (k + 1) ^ 2 * (2 * L ^ 2) :=
        add_le_add ih_norm (mul_le_mul_of_nonneg_left hv_sq (sq_nonneg _))
      _ = 2 * L ^ 2 * ∑ t ∈ Finset.range (k + 2), ω t ^ 2 := by
        nth_rw 2 [Finset.sum_range_succ]; ring

/-- **Repaired aggregate norm bound for CBA+**: `‖u (T - 1)‖ ≤ √2 * L * √(∑ t < T, ω t ^ 2)`. -/
theorem cbap_norm_le (hT : 0 < T) :
    ‖u (T - 1)‖ ≤ Real.sqrt 2 * L * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) := by
  have hmem := (cbap_trajectory_mem_and_norm_sq hx₀ hx0 hκX hL ω f hf u hu0 hx_succ hu_succ
    (T - 1) (Nat.sub_lt hT Nat.one_pos)).2
  rw [Nat.sub_add_cancel hT] at hmem
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
    Real.sq_sqrt (Finset.sum_nonneg fun t _ ↦ sq_nonneg (ω t))]; linarith

/-- **Repaired decoupled weighted regret bound for CBA+ (minimizing player)**. -/
theorem cbap_weightedRegretMin_le (θ : ℕ → ℝ) (hω : ∀ t < T, 0 < ω t)
    (hθ : ∀ t < T, 0 ≤ θ t) (hmono : ∀ t, t + 1 < T → θ t / ω t ≤ θ (t + 1) / ω (t + 1))
    (hT : 0 < T) :
    weightedRegretMin T θ X f x ≤
      2 * κ * L * (θ (T - 1) / ω (T - 1)) * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) := by
  have hT1 : T - 1 < T := Nat.sub_lt hT Nat.one_pos
  have hcone := cbap_coneLe_weighted_sum hκX hT ω θ hω hθ hmono f x u hu0 hu_succ
  dsimp only at hcone
  have hdist_le : Metric.infDist (∑ t ∈ Finset.range T, θ t • payoffVec κ (f t) (x t))
      ((ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd).polar : Set _) ≤
      (θ (T - 1) / ω (T - 1)) * ‖u (T - 1)‖ :=
    (ProperCone.infDist_le_norm_of_coneLe hcone).trans_eq <| by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hθ (T - 1) hT1) (hω (T - 1) hT1).le)]
  have hpolar := weightedRegretMin_le_sqrt_two_mul_infDist_polar (hκ := hκ) (hX_conv := hX_conv)
    (hX_closed := hX_closed) (hX_bdd := hX_bdd) ⟨x₀, hx₀⟩ hκX T θ f x
  dsimp only at hpolar
  have hnorm := cbap_norm_le hx₀ hx0 hκX hL ω f hf u hu0 hx_succ hu_succ hT
  have hratio_nn : 0 ≤ θ (T - 1) / ω (T - 1) := div_nonneg (hθ (T - 1) hT1) (hω (T - 1) hT1).le
  refine hpolar.trans ((mul_le_mul_of_nonneg_left (hdist_le.trans
    (mul_le_mul_of_nonneg_left hnorm hratio_nn)) (by positivity)).trans_eq ?_)
  rw [show Real.sqrt 2 * κ * ((θ (T - 1) / ω (T - 1)) *
      (Real.sqrt 2 * L * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2))) =
      (Real.sqrt 2 * Real.sqrt 2) * κ * L * (θ (T - 1) / ω (T - 1)) *
        Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) by ring, Real.mul_self_sqrt zero_le_two]

/-- **Repaired decoupled average weighted regret bound for CBA+ (minimizing player)**. -/
theorem cbap_avgWeightedRegretMin_le (θ : ℕ → ℝ) (hω : ∀ t < T, 0 < ω t)
    (hθ : ∀ t < T, 0 ≤ θ t) (hS : 0 < ∑ t ∈ Finset.range T, θ t)
    (hmono : ∀ t, t + 1 < T → θ t / ω t ≤ θ (t + 1) / ω (t + 1)) :
    weightedRegretMin T θ X f x / (∑ t ∈ Finset.range T, θ t) ≤
      2 * κ * L * (θ (T - 1) / ω (T - 1)) * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) /
        (∑ t ∈ Finset.range T, θ t) :=
  div_le_div_of_nonneg_right (cbap_weightedRegretMin_le hx₀ hx0 hκX hL ω f hf u hu0 hx_succ
    hu_succ θ hω hθ hmono (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hS)) hS.le
end CBApMin
/-- For a `CBA+` trajectory with repaired initialization, `u (T - 1) ∈ C` and hence
`Metric.infDist (u (T - 1)) (C.polar : Set _) = ‖u (T - 1)‖`. -/
theorem cbap_infDist_polar_eq_norm {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    {T : ℕ} (hT : 0 < T) (ω : ℕ → ℝ) (f x : ℕ → E) (u : ℕ → WithLp 2 (ℝ × E)) (hu0 : u 0 =
      (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd).proj (ω 0 • payoffVec κ (f 0) (x 0)))
    (hu_succ : ∀ t, t + 1 < T → u (t + 1) = updatePayoffCBAp
      (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ
      (u t) (x (t + 1)) (f (t + 1)) (ω (t + 1))) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    Metric.infDist (u (T - 1)) (C.polar : Set _) = ‖u (T - 1)‖ := by
  intro C
  have hu_mem : u (T - 1) ∈ C := by
    rcases Nat.eq_zero_or_pos (T - 1) with h0 | hpos
    · rw [h0, hu0]; exact C.proj_mem _
    · have hk : (T - 2) + 1 = T - 1 := by omega
      rw [← hk, hu_succ (T - 2) (by omega)]; exact updatePayoffCBAp_mem C κ _ _ _ _
  exact C.infDist_polar_eq_norm_of_mem hu_mem
section CBApMax

variable {κ L : ℝ} {hκ : 0 < κ} {Y : Set E} {hY_conv : Convex ℝ Y} {hY_closed : IsClosed Y}
  {hY_bdd : Bornology.IsBounded Y} {y₀ : E} (hy₀ : y₀ ∈ Y) {y : ℕ → E} (hy0 : y 0 ∈ Y)
  (hκY : ∀ z ∈ Y, ‖z‖ ≤ κ) (hL : 0 ≤ L) {T : ℕ} (ω θ : ℕ → ℝ) (hω : ∀ t < T, 0 < ω t)
  (hθ : ∀ t < T, 0 ≤ θ t) (hmono : ∀ t, t + 1 < T → θ t / ω t ≤ θ (t + 1) / ω (t + 1))
  (g : ℕ → E) (hg : ∀ t < T, ‖g t‖ ≤ L) (v : ℕ → WithLp 2 (ℝ × E)) (hv0 : v 0 =
    (ProperCone.liftedCone κ hκ hY_conv hY_closed hY_bdd).proj (ω 0 • payoffVec κ (-g 0) (y 0)))
  (hy_succ : ∀ t, t + 1 < T → y (t + 1) = chooseDecision κ y₀ (v t))
  (hv_succ : ∀ t, t + 1 < T → v (t + 1) = updatePayoffCBAp
    (ProperCone.liftedCone κ hκ hY_conv hY_closed hY_bdd) κ
    (v t) (y (t + 1)) (-g (t + 1)) (ω (t + 1)))

include hy₀ hy0 hκY hL hω hθ hmono hg hv0 hy_succ hv_succ

/-- **Repaired decoupled weighted regret bound for CBA+ (maximizing player)**. -/
theorem cbap_weightedRegretMax_le (hT : 0 < T) :
    weightedRegretMax T θ Y g y ≤
      2 * κ * L * (θ (T - 1) / ω (T - 1)) * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) := by
  rw [weightedRegretMax_eq_weightedRegretMin_neg]
  exact cbap_weightedRegretMin_le hy₀ hy0 hκY hL ω (fun t ↦ -g t)
    (fun t ht ↦ by simpa only [norm_neg] using hg t ht) v hv0 hy_succ hv_succ θ hω hθ hmono hT

/-- **Repaired decoupled average weighted regret bound for CBA+ (maximizing player)**. -/
theorem cbap_avgWeightedRegretMax_le (hS : 0 < ∑ t ∈ Finset.range T, θ t) :
    weightedRegretMax T θ Y g y / (∑ t ∈ Finset.range T, θ t) ≤
      2 * κ * L * (θ (T - 1) / ω (T - 1)) * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) /
        (∑ t ∈ Finset.range T, θ t) :=
  div_le_div_of_nonneg_right (cbap_weightedRegretMax_le hy₀ hy0 hκY hL ω θ hω hθ hmono g hg v hv0
    hy_succ hv_succ (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hS)) hS.le
end CBApMax
section CBApSpec

variable {κ L : ℝ} {hκ : 0 < κ} {X : Set E} {hX_conv : Convex ℝ X} {hX_closed : IsClosed X}
  {hX_bdd : Bornology.IsBounded X} {x₀ : E} (hx₀ : x₀ ∈ X) (hκX : ∀ z ∈ X, ‖z‖ ≤ κ)
  (hL : 0 ≤ L) {T : ℕ} (ω : ℕ → ℝ) (loss : ℕ → E → E) (hloss : ∀ t < T, ‖loss t (cbapDecision
    (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ ω loss t)‖ ≤ L)

include hx₀ hκX hL hloss

/-- Specialization of `cbap_norm_le` to `cbapAggregate` and `cbapDecision`. -/
theorem cbapAggregate_norm_le (hT : 0 < T) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    ‖cbapAggregate C κ x₀ ω loss (T - 1)‖ ≤
      Real.sqrt 2 * L * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) := by
  intro C; exact cbap_norm_le (x := cbapDecision C κ x₀ ω loss) hx₀ hx₀ hκX hL ω
    (fun t ↦ loss t (cbapDecision C κ x₀ ω loss t)) hloss (cbapAggregate C κ x₀ ω loss)
    (by rw [cbapAggregate_zero, cbapDecision_zero]) (fun t _ ↦ cbapDecision_succ C κ x₀ ω loss t)
    (fun t _ ↦ cbapAggregate_succ C κ x₀ ω loss t) hT

/-- Specialization of `cbap_weightedRegretMin_le` to `cbapDecision`. -/
theorem cbapDecision_weightedRegretMin_le (θ : ℕ → ℝ) (hω : ∀ t < T, 0 < ω t)
    (hθ : ∀ t < T, 0 ≤ θ t) (hmono : ∀ t, t + 1 < T → θ t / ω t ≤ θ (t + 1) / ω (t + 1))
    (hT : 0 < T) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    weightedRegretMin T θ X (fun t ↦ loss t (cbapDecision C κ x₀ ω loss t))
        (cbapDecision C κ x₀ ω loss) ≤
      2 * κ * L * (θ (T - 1) / ω (T - 1)) * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) := by
  intro C; exact cbap_weightedRegretMin_le (x := cbapDecision C κ x₀ ω loss) hx₀ hx₀ hκX hL ω
    (fun t ↦ loss t (cbapDecision C κ x₀ ω loss t)) hloss (cbapAggregate C κ x₀ ω loss)
    (by rw [cbapAggregate_zero, cbapDecision_zero]) (fun t _ ↦ cbapDecision_succ C κ x₀ ω loss t)
    (fun t _ ↦ cbapAggregate_succ C κ x₀ ω loss t) θ hω hθ hmono hT

/-- Specialization of `cbap_avgWeightedRegretMin_le` to `cbapDecision`. -/
theorem cbapDecision_avgWeightedRegretMin_le (θ : ℕ → ℝ) (hω : ∀ t < T, 0 < ω t)
    (hθ : ∀ t < T, 0 ≤ θ t) (hS : 0 < ∑ t ∈ Finset.range T, θ t)
    (hmono : ∀ t, t + 1 < T → θ t / ω t ≤ θ (t + 1) / ω (t + 1)) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    weightedRegretMin T θ X (fun t ↦ loss t (cbapDecision C κ x₀ ω loss t))
        (cbapDecision C κ x₀ ω loss) / (∑ t ∈ Finset.range T, θ t) ≤
      2 * κ * L * (θ (T - 1) / ω (T - 1)) * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) /
        (∑ t ∈ Finset.range T, θ t) :=
  div_le_div_of_nonneg_right (cbapDecision_weightedRegretMin_le hx₀ hκX hL ω loss hloss θ hω hθ
    hmono (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hS)) hS.le
end CBApSpec
/-- Specialization of `cbap_weightedRegretMax_le` to `cbapDecision` driven by negated gains. -/
theorem cbapDecision_weightedRegretMax_le {κ L : ℝ} {hκ : 0 < κ} {Y : Set E}
    {hY_conv : Convex ℝ Y} {hY_closed : IsClosed Y} {hY_bdd : Bornology.IsBounded Y}
    {y₀ : E} (hy₀ : y₀ ∈ Y) (hκY : ∀ z ∈ Y, ‖z‖ ≤ κ) (hL : 0 ≤ L) {T : ℕ} (hT : 0 < T)
    (ω θ : ℕ → ℝ) (hω : ∀ t < T, 0 < ω t) (hθ : ∀ t < T, 0 ≤ θ t)
    (hmono : ∀ t, t + 1 < T → θ t / ω t ≤ θ (t + 1) / ω (t + 1)) (gain : ℕ → E → E)
    (hgain : ∀ t < T, ‖gain t (cbapDecision
      (ProperCone.liftedCone κ hκ hY_conv hY_closed hY_bdd) κ y₀ ω (fun s z ↦ -gain s z) t)‖ ≤ L) :
    let C := ProperCone.liftedCone κ hκ hY_conv hY_closed hY_bdd
    let y := cbapDecision C κ y₀ ω (fun s z ↦ -gain s z)
    weightedRegretMax T θ Y (fun t ↦ gain t (y t)) y ≤
      2 * κ * L * (θ (T - 1) / ω (T - 1)) * Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) := by
  intro C y
  exact cbap_weightedRegretMax_le (y := y) hy₀ hy₀ hκY hL ω θ hω hθ hmono (fun t ↦ gain t (y t))
    hgain (cbapAggregate C κ y₀ ω (fun s z ↦ -gain s z))
    (by dsimp only [C, y]; rw [cbapAggregate_zero, cbapDecision_zero])
    (fun t _ ↦ cbapDecision_succ C κ y₀ ω (fun s z ↦ -gain s z) t)
    (fun t _ ↦ cbapAggregate_succ C κ y₀ ω (fun s z ↦ -gain s z) t) hT
end CBApRegret
/-! ### 4. Polynomial weight sum bounds and saddle-point convergence rates -/
section PolynomialWeights
private lemma succ_pow_sub_pow_bounds (p k : ℕ) :
    (p + 1 : ℝ) * (k : ℝ) ^ p ≤ ((k + 1 : ℕ) : ℝ) ^ (p + 1) - (k : ℝ) ^ (p + 1) ∧
      ((k + 1 : ℕ) : ℝ) ^ (p + 1) - (k : ℝ) ^ (p + 1) ≤
        (p + 1 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ p := by
  have hgeom := geom_sum₂_mul ((k + 1 : ℕ) : ℝ) (k : ℝ) (p + 1)
  have hsub1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
  rw [hsub1, mul_one] at hgeom; rw [← hgeom]
  have hle_k : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  refine ⟨?_, ?_⟩
  · have hsum_lo : (p + 1 : ℝ) * (k : ℝ) ^ p = ∑ _i ∈ Finset.range (p + 1), (k : ℝ) ^ p := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    rw [hsum_lo]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc (k : ℝ) ^ p = (k : ℝ) ^ i * (k : ℝ) ^ (p - i) := by rw [← pow_add, Nat.add_sub_of_le hi_le]
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ i * (k : ℝ) ^ (p - i) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg k) hle_k i) (by positivity)
  · have hsum_hi : ∑ _i ∈ Finset.range (p + 1), ((k + 1 : ℕ) : ℝ) ^ p =
        (p + 1 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ p := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    refine (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq hsum_hi
    have hi_le : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc ((k + 1 : ℕ) : ℝ) ^ i * (k : ℝ) ^ (p + 1 - 1 - i)
        = ((k + 1 : ℕ) : ℝ) ^ i * (k : ℝ) ^ (p - i) := rfl
      _ ≤ ((k + 1 : ℕ) : ℝ) ^ i * ((k + 1 : ℕ) : ℝ) ^ (p - i) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg k) hle_k _) (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) ^ p := by rw [← pow_add, Nat.add_sub_of_le hi_le]

/-- Elementary lower bound on 1-indexed power sums:
`(T : ℝ) ^ (p + 1) / (p + 1 : ℝ) ≤ ∑ t ∈ Finset.range T, ((t + 1 : ℕ) : ℝ) ^ p`. -/
theorem pow_div_succ_le_sum_pow (p T : ℕ) :
    (T : ℝ) ^ (p + 1) / (p + 1 : ℝ) ≤ ∑ t ∈ Finset.range T, ((t + 1 : ℕ) : ℝ) ^ p := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hdiv : ((k + 1 : ℕ) : ℝ) ^ (p + 1) / (p + 1 : ℝ) - (k : ℝ) ^ (p + 1) / (p + 1 : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) ^ p := by
      rw [← sub_div, div_le_iff₀ (by positivity)]; linarith [(succ_pow_sub_pow_bounds p k).2]
    rw [Finset.sum_range_succ]; linarith

/-- Elementary upper bound on 1-indexed power sums:
`∑ t ∈ Finset.range T, ((t + 1 : ℕ) : ℝ) ^ p ≤ (T : ℝ) ^ (p + 1) / (p + 1 : ℝ) + (T : ℝ) ^ p`. -/
theorem sum_pow_le_add_pow (p T : ℕ) :
    ∑ t ∈ Finset.range T, ((t + 1 : ℕ) : ℝ) ^ p ≤
      (T : ℝ) ^ (p + 1) / (p + 1 : ℝ) + (T : ℝ) ^ p := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hdiv : (k : ℝ) ^ p ≤
        ((k + 1 : ℕ) : ℝ) ^ (p + 1) / (p + 1 : ℝ) - (k : ℝ) ^ (p + 1) / (p + 1 : ℝ) := by
      rw [← sub_div, le_div_iff₀ (by positivity)]; linarith [(succ_pow_sub_pow_bounds p k).1]
    rw [Finset.sum_range_succ]; linarith
private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
  rw [Real.sq_sqrt (add_nonneg ha hb), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
private lemma poly_factor_tail_le (p q : ℕ) {T : ℕ} (hT : p + 1 ≤ T) :
    (q + 1 : ℝ) / (Real.sqrt (2 * p + 1) * Real.sqrt T) + (q + 1 : ℝ) / T ≤
      2 * (q + 1 : ℝ) / (Real.sqrt (p + 1) * Real.sqrt T) := by
  have hT_real : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos p) hT)
  have hsqrt_T_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_real
  have hterm1 : (q + 1 : ℝ) / (Real.sqrt (2 * p + 1) * Real.sqrt T) ≤
      (q + 1 : ℝ) / (Real.sqrt (p + 1) * Real.sqrt T) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hsqrt_T_pos.le)
  have hprod_le_T : Real.sqrt (p + 1) * Real.sqrt T ≤ T :=
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hT))
      hsqrt_T_pos.le).trans_eq (Real.mul_self_sqrt hT_real.le)
  have hterm2 : (q + 1 : ℝ) / T ≤ (q + 1 : ℝ) / (Real.sqrt (p + 1) * Real.sqrt T) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_le_T
  refine (add_le_add hterm1 hterm2).trans_eq ?_; ring

/-- Non-asymptotic bound on the CBA+ decoupled polynomial weight factor for `ω t = (t + 1) ^ p`,
`θ t = (t + 1) ^ q`, and `0 < T`. -/
theorem cbap_poly_weight_factor_le (p q : ℕ) {T : ℕ} (hT : 0 < T) :
    (((T : ℝ) ^ q / (T : ℝ) ^ p) *
        Real.sqrt (∑ t ∈ Finset.range T, (((t + 1 : ℕ) : ℝ) ^ p) ^ 2) /
        (∑ t ∈ Finset.range T, ((t + 1 : ℕ) : ℝ) ^ q)) ≤
      (q + 1 : ℝ) / (Real.sqrt (2 * p + 1) * Real.sqrt T) + (q + 1 : ℝ) / T := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hsqrt2p1_pos : 0 < Real.sqrt (2 * p + 1) := Real.sqrt_pos.mpr (by positivity)
  have hnum_upper : ∑ t ∈ Finset.range T, (((t + 1 : ℕ) : ℝ) ^ p) ^ 2 ≤
      (T : ℝ) ^ (2 * p + 1) / (2 * p + 1 : ℝ) + (T : ℝ) ^ (2 * p) := by
    rw [Finset.sum_congr rfl fun t _ ↦ by rw [← pow_mul, mul_comm p 2]]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using sum_pow_le_add_pow (2 * p) T
  have hsqrt_num : Real.sqrt (∑ t ∈ Finset.range T, (((t + 1 : ℕ) : ℝ) ^ p) ^ 2) ≤
      (T : ℝ) ^ p * (Real.sqrt T / Real.sqrt (2 * p + 1) + 1) := by
    refine (Real.sqrt_le_sqrt hnum_upper).trans
      ((sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)).trans_eq ?_)
    have h1 : Real.sqrt ((T : ℝ) ^ (2 * p + 1) / (2 * p + 1 : ℝ)) =
        (T : ℝ) ^ p * (Real.sqrt T / Real.sqrt (2 * p + 1)) := by
      rw [Real.sqrt_div (by positivity), pow_succ, show 2 * p = p * 2 by ring, pow_mul,
        Real.sqrt_mul (sq_nonneg ((T : ℝ) ^ p)), Real.sqrt_sq (pow_nonneg hT_pos.le p),
        mul_div_assoc]
    have h2 : Real.sqrt ((T : ℝ) ^ (2 * p)) = (T : ℝ) ^ p := by
      rw [show 2 * p = p * 2 by ring, pow_mul, Real.sqrt_sq (pow_nonneg hT_pos.le p)]
    rw [h1, h2]; ring
  calc (((T : ℝ) ^ q / (T : ℝ) ^ p) *
        Real.sqrt (∑ t ∈ Finset.range T, (((t + 1 : ℕ) : ℝ) ^ p) ^ 2) /
        (∑ t ∈ Finset.range T, ((t + 1 : ℕ) : ℝ) ^ q))
      ≤ (((T : ℝ) ^ q / (T : ℝ) ^ p) *
          ((T : ℝ) ^ p * (Real.sqrt T / Real.sqrt (2 * p + 1) + 1))) /
          ((T : ℝ) ^ (q + 1) / (q + 1 : ℝ)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsqrt_num (by positivity))
          (by positivity) (pow_div_succ_le_sum_pow q T)
    _ = (q + 1 : ℝ) / (Real.sqrt (2 * p + 1) * Real.sqrt T) + (q + 1 : ℝ) / T := by
          have hTpow : (T : ℝ) ^ p ≠ 0 := (pow_pos hT_pos p).ne'
          have hTq : (T : ℝ) ^ q ≠ 0 := (pow_pos hT_pos q).ne'
          rw [pow_succ]; field_simp [hT_pos.ne', hTpow, hTq, hsqrtT_pos.ne', hsqrt2p1_pos.ne']
          rw [mul_add, Real.mul_self_sqrt hT_pos.le]

/-- Sharp `O((q + 1) / (√(p + 1) * √T))` bound on the CBA+ polynomial weight factor for
`p + 1 ≤ T`. -/
theorem cbap_poly_weight_factor_le_of_le (p q : ℕ) {T : ℕ} (hT : p + 1 ≤ T) :
    (((T : ℝ) ^ q / (T : ℝ) ^ p) *
        Real.sqrt (∑ t ∈ Finset.range T, (((t + 1 : ℕ) : ℝ) ^ p) ^ 2) /
        (∑ t ∈ Finset.range T, ((t + 1 : ℕ) : ℝ) ^ q)) ≤
      2 * (q + 1 : ℝ) / (Real.sqrt (p + 1) * Real.sqrt T) :=
  (cbap_poly_weight_factor_le p q (lt_of_lt_of_le (Nat.succ_pos p) hT)).trans
    (poly_factor_tail_le p q hT)

/-- Non-asymptotic bound on the CBA polynomial weight factor for `ω t = (t + 1) ^ p` and `0 < T`. -/
theorem sqrt_sum_pow_sq_div_sum_pow_le (p : ℕ) {T : ℕ} (hT : 0 < T) :
    Real.sqrt (∑ t ∈ Finset.range T, (((t + 1 : ℕ) : ℝ) ^ p) ^ 2) /
        (∑ t ∈ Finset.range T, ((t + 1 : ℕ) : ℝ) ^ p) ≤
      (p + 1 : ℝ) / (Real.sqrt (2 * p + 1) * Real.sqrt T) + (p + 1 : ℝ) / T := by
  have h := cbap_poly_weight_factor_le p p hT
  rwa [div_self (pow_pos (Nat.cast_pos.mpr hT) p).ne', one_mul] at h

/-- Sharp `O(√(p + 1) / √T)` bound on the CBA polynomial weight factor for `p + 1 ≤ T`. -/
theorem sqrt_sum_pow_sq_div_sum_pow_le_of_le (p : ℕ) {T : ℕ} (hT : p + 1 ≤ T) :
    Real.sqrt (∑ t ∈ Finset.range T, (((t + 1 : ℕ) : ℝ) ^ p) ^ 2) /
        (∑ t ∈ Finset.range T, ((t + 1 : ℕ) : ℝ) ^ p) ≤
      2 * Real.sqrt (p + 1) / Real.sqrt T := by
  have h := cbap_poly_weight_factor_le_of_le p p hT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos p) hT)
  have hsqrt_pos : 0 < Real.sqrt (p + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [div_self (pow_pos hT_pos p).ne', one_mul] at h
  refine h.trans_eq ?_
  have hsq : (p + 1 : ℝ) = Real.sqrt (p + 1) * Real.sqrt (p + 1) :=
    (Real.mul_self_sqrt (by positivity)).symm
  nth_rw 1 [hsq]; field_simp [hsqrt_pos.ne']
private lemma dualityGap_nonneg_of_weighted_subdiff {E H₂ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {T : ℕ} {w : ℕ → ℝ} {X : Set E} {Y : Set H₂} [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    {F : E → H₂ → ℝ} {κ L : ℝ} (hL : 0 ≤ L) (hX_conv : Convex ℝ X) (hY_conv : Convex ℝ Y)
    (hκX : ∀ x ∈ X, ‖x‖ ≤ κ) (hκY : ∀ y ∈ Y, ‖y‖ ≤ κ) (hw : ∀ t < T, 0 ≤ w t)
    (hS : 0 < ∑ t ∈ Finset.range T, w t) {x f : ℕ → E} {y g : ℕ → H₂}
    (hx : ∀ t < T, x t ∈ X) (hy : ∀ t < T, y t ∈ Y)
    (hconv : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ F x' y'))
    (hconc : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ F x' y'))
    (hsub_x : ∀ t < T, f t ∈ TauCeti.subdifferential (innerₗ E)
      (fun x' ↦ if x' ∈ X then (F x' (y t) : EReal) else ⊤) (x t))
    (hsub_y : ∀ t < T, -g t ∈ TauCeti.subdifferential (innerₗ H₂)
      (fun y' ↦ if y' ∈ Y then (-F (x t) y' : EReal) else ⊤) (y t))
    (hf : ∀ t < T, ‖f t‖ ≤ L) (hg : ∀ t < T, ‖g t‖ ≤ L) :
    0 ≤ dualityGap X Y F (weightedAverage T w x) (weightedAverage T w y) := by
  set S : ℝ := ∑ t ∈ Finset.range T, w t
  have hBddY : BddAbove ((fun y' ↦ F (weightedAverage T w x) y') '' Y) := by
    refine ⟨S⁻¹ * ∑ t ∈ Finset.range T, w t * (F (x t) (y t) + 2 * κ * L), ?_⟩
    rintro _ ⟨y', hy', rfl⟩
    refine (convexOn_map_weightedAverage_le (hconv y' hy') hw hS hx).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ ?_) (inv_nonneg.mpr hS.le))
    have htT : t < T := Finset.mem_range.mp ht
    have hsub := (neg_mem_subdifferential_ite_innerₗ_neg_iff (hy t htT)).1 (hsub_y t htT) y' hy'
    have hcs : inner ℝ (g t) (y' - y t) ≤ 2 * κ * L := (real_inner_le_norm _ _).trans
      ((mul_le_mul (hg t htT) ((norm_sub_le _ _).trans (add_le_add (hκY y' hy')
        (hκY _ (hy t htT)))) (norm_nonneg _) hL).trans_eq (by ring))
    exact mul_le_mul_of_nonneg_left (by linarith) (hw t htT)
  have hBddX : BddBelow ((fun x' ↦ F x' (weightedAverage T w y)) '' X) := by
    refine ⟨S⁻¹ * ∑ t ∈ Finset.range T, w t * (F (x t) (y t) - 2 * κ * L), ?_⟩
    rintro _ ⟨x', hx', rfl⟩
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦ ?_)
      (inv_nonneg.mpr hS.le)).trans (concaveOn_le_map_weightedAverage (hconc x' hx') hw hS hy)
    have htT : t < T := Finset.mem_range.mp ht
    have hsub := (mem_subdifferential_ite_innerₗ_iff (hx t htT)).1 (hsub_x t htT) x' hx'
    have hcs : -(2 * κ * L) ≤ inner ℝ (f t) (x' - x t) := by
      have hneg : -inner ℝ (f t) (x' - x t) ≤ 2 * κ * L := by
        rw [← inner_neg_right]
        exact (real_inner_le_norm _ _).trans ((mul_le_mul (hf t htT) ((norm_neg _).trans_le
          ((norm_sub_le _ _).trans (add_le_add (hκX x' hx') (hκX _ (hx t htT)))))
          (norm_nonneg _) hL).trans_eq (by ring))
      linarith
    exact mul_le_mul_of_nonneg_left (by linarith) (hw t htT)
  exact dualityGap_nonneg_of_mem (weightedAverage_mem_of_convex hX_conv hw hS hx)
    (weightedAverage_mem_of_convex hY_conv hw hS hy) hBddY hBddX
private lemma poly_weight_sum_pos (p : ℕ) {T : ℕ} (hT : 0 < T) :
    0 < ∑ t ∈ Finset.range T, ((t + 1 : ℕ) : ℝ) ^ p :=
  lt_of_lt_of_le (by positivity) (Finset.single_le_sum
    (f := fun t : ℕ ↦ ((t + 1 : ℕ) : ℝ) ^ p) (fun t _ ↦ by positivity) (Finset.mem_range.mpr hT))
section ConvergenceRates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
variable {κ L : ℝ} {hκ : 0 < κ} {X : Set E} {Y : Set H₂}
  {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
  {hY_conv : Convex ℝ Y} {hY_closed : IsClosed Y} {hY_bdd : Bornology.IsBounded Y}
  [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
  {x₀ : E} (hx₀ : x₀ ∈ X) {y₀ : H₂} (hy₀ : y₀ ∈ Y) (hκX : ∀ z ∈ X, ‖z‖ ≤ κ)
  (hκY : ∀ z ∈ Y, ‖z‖ ≤ κ) (hL : 0 ≤ L) {F : E → H₂ → ℝ}
  (hconv : ∀ y' ∈ Y, ConvexOn ℝ X (fun x' ↦ F x' y'))
  (hconc : ∀ x' ∈ X, ConcaveOn ℝ Y (fun y' ↦ F x' y'))
  {x f : ℕ → E} {y g : ℕ → H₂} (hx0 : x 0 ∈ X) (hy0 : y 0 ∈ Y)
  (u : ℕ → WithLp 2 (ℝ × E)) (v : ℕ → WithLp 2 (ℝ × H₂))
section CBAPolyRates
variable (p : ℕ) {T : ℕ}
  (hsub_x : ∀ t < T, f t ∈ TauCeti.subdifferential (innerₗ E)
    (fun x' ↦ if x' ∈ X then (F x' (y t) : EReal) else ⊤) (x t))
  (hsub_y : ∀ t < T, -g t ∈ TauCeti.subdifferential (innerₗ H₂)
    (fun y' ↦ if y' ∈ Y then (-F (x t) y' : EReal) else ⊤) (y t))
  (hf : ∀ t < T, ‖f t‖ ≤ L) (hg : ∀ t < T, ‖g t‖ ≤ L)
  (hu0 : u 0 = (((0 + 1 : ℕ) : ℝ) ^ p) • payoffVec κ (f 0) (x 0))
  (hx_succ : ∀ t, t + 1 < T → x (t + 1) =
    chooseDecisionCBA (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ (u t))
  (hu_succ : ∀ t, t + 1 < T → u (t + 1) =
    updatePayoffCBA κ (u t) (x (t + 1)) (f (t + 1)) (((t + 1 + 1 : ℕ) : ℝ) ^ p))
  (hv0 : v 0 = (((0 + 1 : ℕ) : ℝ) ^ p) • payoffVec κ (-g 0) (y 0))
  (hy_succ : ∀ t, t + 1 < T → y (t + 1) =
    chooseDecisionCBA (ProperCone.liftedCone κ hκ hY_conv hY_closed hY_bdd) κ y₀ (v t))
  (hv_succ : ∀ t, t + 1 < T → v (t + 1) =
    updatePayoffCBA κ (v t) (y (t + 1)) (-g (t + 1)) (((t + 1 + 1 : ℕ) : ℝ) ^ p))
include hx₀ hy₀ hκX hκY hL hconv hconc hx0 hy0 hsub_x hsub_y hf hg hu0 hx_succ hu_succ
  hv0 hy_succ hv_succ

/-- **Explicit non-asymptotic saddle-point convergence bound for CBA with polynomial weights**. -/
theorem cba_poly_dualityGap_le (hT : 0 < T) :
    let ω : ℕ → ℝ := fun t ↦ ((t + 1 : ℕ) : ℝ) ^ p
    dualityGap X Y F (weightedAverage T ω x) (weightedAverage T ω y) ≤
      4 * κ * L * ((p + 1 : ℝ) / (Real.sqrt (2 * p + 1) * Real.sqrt T) + (p + 1 : ℝ) / T) := by
  intro ω; have hS : 0 < ∑ t ∈ Finset.range T, ω t := poly_weight_sum_pos p hT
  have hx_mem : ∀ t < T, x t ∈ X := fun t ht ↦ by
    cases t with
    | zero => exact hx0
    | succ t => rw [hx_succ t ht]; exact chooseDecisionCBA_mem hx₀ _
  have hy_mem : ∀ t < T, y t ∈ Y := fun t ht ↦ by
    cases t with
    | zero => exact hy0
    | succ t => rw [hy_succ t ht]; exact chooseDecisionCBA_mem hy₀ _
  have hfolk := weighted_folk_dualityGap_le (fun t _ ↦ by dsimp [ω]; positivity) hS
    ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ hx_mem hy_mem hconv hconc hsub_x hsub_y
    (bddBelow_weightedInner_of_norm_le hκX T ω f) (bddAbove_weightedInner_of_norm_le hκY T ω g)
  have hmin := cba_avgWeightedRegretMin_le hx₀ hx0 hκX hL ω f hf u hu0 hx_succ hu_succ hS
  have hmax := cba_avgWeightedRegretMax_le hy₀ hy0 hκY hL ω g hg v hv0 hy_succ hv_succ hS
  have hreg_sum : (weightedRegretMin T ω X f x + weightedRegretMax T ω Y g y) /
        ∑ t ∈ Finset.range T, ω t ≤
      4 * κ * L * (Real.sqrt (∑ t ∈ Finset.range T, ω t ^ 2) / ∑ t ∈ Finset.range T, ω t) := by
    rw [add_div]; refine (add_le_add hmin hmax).trans_eq ?_; ring
  exact hfolk.trans (hreg_sum.trans
    (mul_le_mul_of_nonneg_left (sqrt_sum_pow_sq_div_sum_pow_le p hT) (by positivity)))

/-- **Non-asymptotic `O(κ L √(p + 1) / √T)` duality-gap bound for CBA** when `p + 1 ≤ T`. -/
theorem cba_poly_dualityGap_le_of_le (hT : p + 1 ≤ T) :
    let ω : ℕ → ℝ := fun t ↦ ((t + 1 : ℕ) : ℝ) ^ p
    dualityGap X Y F (weightedAverage T ω x) (weightedAverage T ω y) ≤
      8 * κ * L * Real.sqrt (p + 1) / Real.sqrt T := by
  have hbase := cba_poly_dualityGap_le hx₀ hy₀ hκX hκY hL hconv hconc hx0 hy0 u v p
    hsub_x hsub_y hf hg hu0 hx_succ hu_succ hv0 hy_succ hv_succ
    (lt_of_lt_of_le (Nat.succ_pos p) hT)
  dsimp only at hbase; have htail := poly_factor_tail_le p p hT
  have hsqrt_pos : 0 < Real.sqrt (p + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsq : (p + 1 : ℝ) = Real.sqrt (p + 1) * Real.sqrt (p + 1) :=
    (Real.mul_self_sqrt (by positivity)).symm
  rw [show 2 * (p + 1 : ℝ) / (Real.sqrt (p + 1) * Real.sqrt T) =
      2 * Real.sqrt (p + 1) / Real.sqrt T by nth_rw 1 [hsq]; field_simp [hsqrt_pos.ne']] at htail
  refine hbase.trans ((mul_le_mul_of_nonneg_left htail (by positivity)).trans_eq ?_); ring
end CBAPolyRates
include hx₀ hy₀ hκX hκY hL hconv hconc hx0 hy0 in
/-- **Asymptotic `Asymptotics.IsBigO` convergence rate for CBA with polynomial weights**. -/
theorem cba_poly_dualityGap_isBigO (p : ℕ)
    (hsub_x : ∀ t, f t ∈ TauCeti.subdifferential (innerₗ E)
      (fun x' ↦ if x' ∈ X then (F x' (y t) : EReal) else ⊤) (x t))
    (hsub_y : ∀ t, -g t ∈ TauCeti.subdifferential (innerₗ H₂)
      (fun y' ↦ if y' ∈ Y then (-F (x t) y' : EReal) else ⊤) (y t))
    (hf : ∀ t, ‖f t‖ ≤ L) (hg : ∀ t, ‖g t‖ ≤ L)
    (hu0 : u 0 = (((0 + 1 : ℕ) : ℝ) ^ p) • payoffVec κ (f 0) (x 0))
    (hx_succ : ∀ t, x (t + 1) =
      chooseDecisionCBA (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ (u t))
    (hu_succ : ∀ t, u (t + 1) =
      updatePayoffCBA κ (u t) (x (t + 1)) (f (t + 1)) (((t + 1 + 1 : ℕ) : ℝ) ^ p))
    (hv0 : v 0 = (((0 + 1 : ℕ) : ℝ) ^ p) • payoffVec κ (-g 0) (y 0))
    (hy_succ : ∀ t, y (t + 1) =
      chooseDecisionCBA (ProperCone.liftedCone κ hκ hY_conv hY_closed hY_bdd) κ y₀ (v t))
    (hv_succ : ∀ t, v (t + 1) =
      updatePayoffCBA κ (v t) (y (t + 1)) (-g (t + 1)) (((t + 1 + 1 : ℕ) : ℝ) ^ p)) :
    let ω : ℕ → ℝ := fun t ↦ ((t + 1 : ℕ) : ℝ) ^ p
    Asymptotics.IsBigO Filter.atTop
      (fun T : ℕ ↦ dualityGap X Y F (weightedAverage T ω x) (weightedAverage T ω y))
      (fun T : ℕ ↦ κ * L * Real.sqrt (p + 1) / Real.sqrt T) := by
  intro ω; refine Asymptotics.IsBigO.of_bound 8 (Filter.eventually_atTop.2 ⟨p + 1, fun T hT ↦ ?_⟩)
  have hx_mem : ∀ t < T, x t ∈ X := fun t _ ↦ by
    cases t with | zero => exact hx0 | succ t => rw [hx_succ t]; exact chooseDecisionCBA_mem hx₀ _
  have hy_mem : ∀ t < T, y t ∈ Y := fun t _ ↦ by
    cases t with | zero => exact hy0 | succ t => rw [hy_succ t]; exact chooseDecisionCBA_mem hy₀ _
  have hnonneg := dualityGap_nonneg_of_weighted_subdiff hL hX_conv hY_conv hκX hκY
    (fun t _ ↦ by positivity) (poly_weight_sum_pos p (lt_of_lt_of_le (Nat.succ_pos p) hT))
    hx_mem hy_mem hconv hconc (fun t _ ↦ hsub_x t) (fun t _ ↦ hsub_y t)
    (fun t _ ↦ hf t) (fun t _ ↦ hg t)
  have hle := cba_poly_dualityGap_le_of_le hx₀ hy₀ hκX hκY hL hconv hconc hx0 hy0 u v p
    (fun t _ ↦ hsub_x t) (fun t _ ↦ hsub_y t) (fun t _ ↦ hf t) (fun t _ ↦ hg t)
    hu0 (fun t _ ↦ hx_succ t) (fun t _ ↦ hu_succ t) hv0 (fun t _ ↦ hy_succ t)
    (fun t _ ↦ hv_succ t) hT
  rw [Real.norm_of_nonneg hnonneg,
    Real.norm_of_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _))]
  exact hle.trans_eq (by ring)
section CBApPolyRates
variable {p q : ℕ} (hpq : p ≤ q) {T : ℕ}
  (hsub_x : ∀ t < T, f t ∈ TauCeti.subdifferential (innerₗ E)
    (fun x' ↦ if x' ∈ X then (F x' (y t) : EReal) else ⊤) (x t))
  (hsub_y : ∀ t < T, -g t ∈ TauCeti.subdifferential (innerₗ H₂)
    (fun y' ↦ if y' ∈ Y then (-F (x t) y' : EReal) else ⊤) (y t))
  (hf : ∀ t < T, ‖f t‖ ≤ L) (hg : ∀ t < T, ‖g t‖ ≤ L)
  (hu0 : u 0 = (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd).proj
    ((((0 + 1 : ℕ) : ℝ) ^ p) • payoffVec κ (f 0) (x 0)))
  (hx_succ : ∀ t, t + 1 < T → x (t + 1) = chooseDecision κ x₀ (u t))
  (hu_succ : ∀ t, t + 1 < T → u (t + 1) =
    updatePayoffCBAp (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ
      (u t) (x (t + 1)) (f (t + 1)) (((t + 1 + 1 : ℕ) : ℝ) ^ p))
  (hv0 : v 0 = (ProperCone.liftedCone κ hκ hY_conv hY_closed hY_bdd).proj
    ((((0 + 1 : ℕ) : ℝ) ^ p) • payoffVec κ (-g 0) (y 0)))
  (hy_succ : ∀ t, t + 1 < T → y (t + 1) = chooseDecision κ y₀ (v t))
  (hv_succ : ∀ t, t + 1 < T → v (t + 1) =
    updatePayoffCBAp (ProperCone.liftedCone κ hκ hY_conv hY_closed hY_bdd) κ
      (v t) (y (t + 1)) (-g (t + 1)) (((t + 1 + 1 : ℕ) : ℝ) ^ p))
include hx₀ hy₀ hκX hκY hL hpq hconv hconc hx0 hy0 hsub_x hsub_y hf hg hu0 hx_succ hu_succ
  hv0 hy_succ hv_succ

/-- **Explicit non-asymptotic saddle-point convergence bound for CBA+ with polynomial weights**. -/
theorem cbap_poly_dualityGap_le (hT : 0 < T) :
    let θ : ℕ → ℝ := fun t ↦ ((t + 1 : ℕ) : ℝ) ^ q
    dualityGap X Y F (weightedAverage T θ x) (weightedAverage T θ y) ≤
      4 * κ * L * ((q + 1 : ℝ) / (Real.sqrt (2 * p + 1) * Real.sqrt T) + (q + 1 : ℝ) / T) := by
  intro θ; let ω : ℕ → ℝ := fun t ↦ ((t + 1 : ℕ) : ℝ) ^ p
  have hω : ∀ t < T, 0 < ω t := fun t _ ↦ by dsimp [ω]; positivity
  have hθ : ∀ t < T, 0 ≤ θ t := fun t _ ↦ by dsimp [θ]; positivity
  have hS : 0 < ∑ t ∈ Finset.range T, θ t := poly_weight_sum_pos q hT
  have hmono : ∀ t, t + 1 < T → θ t / ω t ≤ θ (t + 1) / ω (t + 1) := fun t _ ↦ by
    dsimp [θ, ω]
    rw [div_eq_mul_inv, div_eq_mul_inv, ← pow_sub₀ _ (by positivity) hpq,
      ← pow_sub₀ _ (by positivity) hpq]
    exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
  have hx_mem : ∀ t < T, x t ∈ X := fun t ht ↦ by
    cases t with | zero => exact hx0 | succ t =>
      rw [hx_succ t ht]; exact chooseDecision_mem_of_mem_liftedCone hx₀
        (cbap_trajectory_mem_and_norm_sq hx₀ hx0 hκX hL ω f hf u hu0 hx_succ hu_succ t
          (Nat.lt_of_succ_lt ht)).1
  have hy_mem : ∀ t < T, y t ∈ Y := fun t ht ↦ by
    cases t with | zero => exact hy0 | succ t =>
      rw [hy_succ t ht]; exact chooseDecision_mem_of_mem_liftedCone hy₀
        (cbap_trajectory_mem_and_norm_sq hy₀ hy0 hκY hL ω (fun s ↦ -g s)
          (fun s hs ↦ by simpa only [norm_neg] using hg s hs) v hv0 hy_succ hv_succ t
          (Nat.lt_of_succ_lt ht)).1
  have hfolk := weighted_folk_dualityGap_le hθ hS ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ hx_mem hy_mem hconv hconc
    hsub_x hsub_y (bddBelow_weightedInner_of_norm_le hκX T θ f)
    (bddAbove_weightedInner_of_norm_le hκY T θ g)
  have hmin := cbap_avgWeightedRegretMin_le hx₀ hx0 hκX hL ω f hf u hu0 hx_succ hu_succ θ hω
    hθ hS hmono
  have hmax := cbap_avgWeightedRegretMax_le hy₀ hy0 hκY hL ω θ hω hθ hmono g hg v hv0
    hy_succ hv_succ hS
  have hT_eq : (T - 1 + 1 : ℕ) = T := Nat.sub_add_cancel hT
  have hreg_sum : (weightedRegretMin T θ X f x + weightedRegretMax T θ Y g y) /
        ∑ t ∈ Finset.range T, θ t ≤ 4 * κ * L * ((((T : ℝ) ^ q / (T : ℝ) ^ p) *
        Real.sqrt (∑ t ∈ Finset.range T, (((t + 1 : ℕ) : ℝ) ^ p) ^ 2)) /
          (∑ t ∈ Finset.range T, ((t + 1 : ℕ) : ℝ) ^ q)) := by
    rw [add_div]; refine (add_le_add hmin hmax).trans_eq ?_; simp only [θ, ω, hT_eq]; ring
  exact hfolk.trans (hreg_sum.trans
    (mul_le_mul_of_nonneg_left (cbap_poly_weight_factor_le p q hT) (by positivity)))

/-- **Non-asymptotic `O(κ L (q + 1) / (√(p + 1) * √T))` duality-gap bound for CBA+**. -/
theorem cbap_poly_dualityGap_le_of_le (hT : p + 1 ≤ T) :
    let θ : ℕ → ℝ := fun t ↦ ((t + 1 : ℕ) : ℝ) ^ q
    dualityGap X Y F (weightedAverage T θ x) (weightedAverage T θ y) ≤
      8 * κ * L * (q + 1 : ℝ) / (Real.sqrt (p + 1) * Real.sqrt T) := by
  have hbase := cbap_poly_dualityGap_le hx₀ hy₀ hκX hκY hL hconv hconc hx0 hy0 u v hpq
    hsub_x hsub_y hf hg hu0 hx_succ hu_succ hv0 hy_succ hv_succ
    (lt_of_lt_of_le (Nat.succ_pos p) hT)
  dsimp only at hbase
  refine hbase.trans ((mul_le_mul_of_nonneg_left (poly_factor_tail_le p q hT)
    (by positivity)).trans_eq ?_); ring
end CBApPolyRates
include hx₀ hy₀ hκX hκY hL hconv hconc hx0 hy0 in
/-- **Asymptotic `Asymptotics.IsBigO` convergence rate for CBA+ with polynomial weights**. -/
theorem cbap_poly_dualityGap_isBigO {p q : ℕ} (hpq : p ≤ q)
    (hsub_x : ∀ t, f t ∈ TauCeti.subdifferential (innerₗ E)
      (fun x' ↦ if x' ∈ X then (F x' (y t) : EReal) else ⊤) (x t))
    (hsub_y : ∀ t, -g t ∈ TauCeti.subdifferential (innerₗ H₂)
      (fun y' ↦ if y' ∈ Y then (-F (x t) y' : EReal) else ⊤) (y t))
    (hf : ∀ t, ‖f t‖ ≤ L) (hg : ∀ t, ‖g t‖ ≤ L)
    (hu0 : u 0 = (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd).proj
      ((((0 + 1 : ℕ) : ℝ) ^ p) • payoffVec κ (f 0) (x 0)))
    (hx_succ : ∀ t, x (t + 1) = chooseDecision κ x₀ (u t))
    (hu_succ : ∀ t, u (t + 1) =
      updatePayoffCBAp (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ
        (u t) (x (t + 1)) (f (t + 1)) (((t + 1 + 1 : ℕ) : ℝ) ^ p))
    (hv0 : v 0 = (ProperCone.liftedCone κ hκ hY_conv hY_closed hY_bdd).proj
      ((((0 + 1 : ℕ) : ℝ) ^ p) • payoffVec κ (-g 0) (y 0)))
    (hy_succ : ∀ t, y (t + 1) = chooseDecision κ y₀ (v t))
    (hv_succ : ∀ t, v (t + 1) =
      updatePayoffCBAp (ProperCone.liftedCone κ hκ hY_conv hY_closed hY_bdd) κ
        (v t) (y (t + 1)) (-g (t + 1)) (((t + 1 + 1 : ℕ) : ℝ) ^ p)) :
    let θ : ℕ → ℝ := fun t ↦ ((t + 1 : ℕ) : ℝ) ^ q
    Asymptotics.IsBigO Filter.atTop
      (fun T : ℕ ↦ dualityGap X Y F (weightedAverage T θ x) (weightedAverage T θ y))
      (fun T : ℕ ↦ κ * L * (q + 1 : ℝ) / (Real.sqrt (p + 1) * Real.sqrt T)) := by
  intro θ; let ω : ℕ → ℝ := fun t ↦ ((t + 1 : ℕ) : ℝ) ^ p
  refine Asymptotics.IsBigO.of_bound 8 (Filter.eventually_atTop.2 ⟨p + 1, fun T hT ↦ ?_⟩)
  have hx_mem : ∀ t < T, x t ∈ X := fun t ht ↦ by
    cases t with | zero => exact hx0 | succ t =>
      rw [hx_succ t]; exact chooseDecision_mem_of_mem_liftedCone hx₀
        (cbap_trajectory_mem_and_norm_sq hx₀ hx0 hκX hL ω f (fun s _ ↦ hf s) u hu0
          (fun s _ ↦ hx_succ s) (fun s _ ↦ hu_succ s) t (Nat.lt_of_succ_lt ht)).1
  have hy_mem : ∀ t < T, y t ∈ Y := fun t ht ↦ by
    cases t with | zero => exact hy0 | succ t =>
      rw [hy_succ t]; exact chooseDecision_mem_of_mem_liftedCone hy₀
        (cbap_trajectory_mem_and_norm_sq hy₀ hy0 hκY hL ω (fun s ↦ -g s)
          (fun s _ ↦ by simpa only [norm_neg] using hg s) v hv0 (fun s _ ↦ hy_succ s)
          (fun s _ ↦ hv_succ s) t (Nat.lt_of_succ_lt ht)).1
  have hnonneg := dualityGap_nonneg_of_weighted_subdiff hL hX_conv hY_conv hκX hκY
    (fun t _ ↦ by positivity) (poly_weight_sum_pos q (lt_of_lt_of_le (Nat.succ_pos p) hT))
    hx_mem hy_mem hconv hconc (fun t _ ↦ hsub_x t) (fun t _ ↦ hsub_y t)
    (fun t _ ↦ hf t) (fun t _ ↦ hg t)
  have hle := cbap_poly_dualityGap_le_of_le hx₀ hy₀ hκX hκY hL hconv hconc hx0 hy0 u v hpq
    (fun t _ ↦ hsub_x t) (fun t _ ↦ hsub_y t) (fun t _ ↦ hf t) (fun t _ ↦ hg t)
    hu0 (fun t _ ↦ hx_succ t) (fun t _ ↦ hu_succ t)
    hv0 (fun t _ ↦ hy_succ t) (fun t _ ↦ hv_succ t) hT
  rw [Real.norm_of_nonneg hnonneg,
    Real.norm_of_nonneg (div_nonneg (by positivity)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))]
  exact hle.trans_eq (by ring)
end ConvergenceRates
end PolynomialWeights
/-! ### 5. Alternation strict improvement for linear-in-`x` objectives -/
section Alternation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {H₂ : Type*}

/-- **Single-step alternation improvement for CBA+** when `F (·, y t)` equals `inner ℝ (f t) ·`. -/
theorem cbap_alternation_strict_improvement {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) {F : E → H₂ → ℝ} {x f : ℕ → E} {y : ℕ → H₂}
    {u : ℕ → WithLp 2 (ℝ × E)} {ω : ℕ → ℝ} {t : ℕ} {uPrev : WithLp 2 (ℝ × E)}
    (huPrev : uPrev ∈ ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd)
    (hxt : x t = chooseDecision κ x₀ uPrev) (hut : u t = updatePayoffCBAp
      (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ uPrev (x t) (f t) (ω t))
    (hxt1 : x (t + 1) = chooseDecision κ x₀ (u t))
    (hlin : ∀ z, F z (y t) = inner ℝ (f t) z) (hω : 0 < ω t) :
    F (x (t + 1)) (y t) - F (x t) (y t) ≤ -(κ / (ω t * (u t).fst)) * ‖u t - uPrev‖ ^ 2 := by
  rw [hlin (x (t + 1)), hlin (x t), hxt1, hut, hxt]
  exact cbap_step_inner_improvement x₀ huPrev (f t) hω

/-- **Euclidean `ℓ_∞`-norm alternation improvement for CBA+** on `EuclideanSpace ℝ (Fin n)`. -/
theorem cbap_alternation_strict_improvement_supNorm {n : ℕ} {κ : ℝ} {hκ : 0 < κ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {hX_conv : Convex ℝ X} {hX_closed : IsClosed X}
    {hX_bdd : Bornology.IsBounded X} (hκX : ∀ z ∈ X, ‖z‖ ≤ κ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {F : EuclideanSpace ℝ (Fin n) → H₂ → ℝ}
    {x f : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → H₂}
    {u : ℕ → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))} {ω : ℕ → ℝ} {t : ℕ}
    {uPrev : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))}
    (huPrev : uPrev ∈ ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd)
    (hxt : x t = chooseDecision κ x₀ uPrev) (hut : u t = updatePayoffCBAp
      (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ uPrev (x t) (f t) (ω t))
    (hxt1 : x (t + 1) = chooseDecision κ x₀ (u t))
    (hlin : ∀ z, F z (y t) = inner ℝ (f t) z) (hω : 0 < ω t) :
    F (x (t + 1)) (y t) - F (x t) (y t) ≤
      -(κ / (ω t * max |(u t).fst| ‖WithLp.toLp ⊤ (WithLp.ofLp (u t).snd)‖)) *
        ‖u t - uPrev‖ ^ 2 := by
  have hu_mem : u t ∈ ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd := by
    rw [hut]; exact updatePayoffCBAp_mem _ κ _ _ _ _
  rw [supNorm_eq_fst_of_mem_liftedCone hκX hu_mem]
  exact cbap_alternation_strict_improvement x₀ huPrev hxt hut hxt1 hlin hω

/-- **Single-step alternation improvement for CBA** when `F (·, y t)` equals `inner ℝ (f t) ·`. -/
theorem cba_alternation_strict_improvement {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) {F : E → H₂ → ℝ} {x f : ℕ → E} {y : ℕ → H₂}
    {u : ℕ → WithLp 2 (ℝ × E)} {ω : ℕ → ℝ} {t : ℕ} (uPrev : WithLp 2 (ℝ × E))
    (hxt : x t = chooseDecisionCBA (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ uPrev)
    (hut : u t = updatePayoffCBA κ uPrev (x t) (f t) (ω t))
    (hxt1 : x (t + 1) =
      chooseDecisionCBA (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ (u t))
    (hlin : ∀ z, F z (y t) = inner ℝ (f t) z) (hω : 0 < ω t) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    F (x (t + 1)) (y t) - F (x t) (y t) ≤
      -(κ / (ω t * (C.proj (u t)).fst)) * ‖C.proj (u t) - C.proj uPrev‖ ^ 2 := by
  rw [hlin (x (t + 1)), hlin (x t), hxt1, hut, hxt]
  exact cba_step_inner_improvement x₀ uPrev (f t) hω

/-- **Euclidean `ℓ_∞`-norm alternation improvement for CBA** on `EuclideanSpace ℝ (Fin n)`. -/
theorem cba_alternation_strict_improvement_supNorm {n : ℕ} {κ : ℝ} {hκ : 0 < κ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {hX_conv : Convex ℝ X} {hX_closed : IsClosed X}
    {hX_bdd : Bornology.IsBounded X} (hκX : ∀ z ∈ X, ‖z‖ ≤ κ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {F : EuclideanSpace ℝ (Fin n) → H₂ → ℝ}
    {x f : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → H₂}
    {u : ℕ → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))} {ω : ℕ → ℝ} {t : ℕ}
    (uPrev : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))
    (hxt : x t = chooseDecisionCBA (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ uPrev)
    (hut : u t = updatePayoffCBA κ uPrev (x t) (f t) (ω t))
    (hxt1 : x (t + 1) =
      chooseDecisionCBA (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ (u t))
    (hlin : ∀ z, F z (y t) = inner ℝ (f t) z) (hω : 0 < ω t) :
    let C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
    F (x (t + 1)) (y t) - F (x t) (y t) ≤ -(κ / (ω t * max |(C.proj (u t)).fst|
      ‖WithLp.toLp ⊤ (WithLp.ofLp (C.proj (u t)).snd)‖)) * ‖C.proj (u t) - C.proj uPrev‖ ^ 2 := by
  intro C; rw [supNorm_eq_fst_of_mem_liftedCone hκX (C.proj_mem _)]
  exact cba_alternation_strict_improvement x₀ uPrev hxt hut hxt1 hlin hω

/-- **Nonpositive alternation drift for CBA+**, directly discharging `himp` in
`alternating_folk_dualityGap_le_of_nonpos`. -/
theorem cbap_alternation_drift_nonpos {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) {T : ℕ} {θ ω : ℕ → ℝ} (hθ : ∀ t < T, 0 ≤ θ (t + 1)) (hω : ∀ t < T, 0 < ω t)
    {F : E → H₂ → ℝ} {x f : ℕ → E} {y : ℕ → H₂} {u : ℕ → WithLp 2 (ℝ × E)}
    (hx0 : x 0 = x₀) (hu0 : u 0 = (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd).proj
      (ω 0 • payoffVec κ (f 0) (x 0)))
    (hx_succ : ∀ t < T, x (t + 1) = chooseDecision κ x₀ (u t))
    (hu_succ : ∀ t, t + 1 < T → u (t + 1) = updatePayoffCBAp
      (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ
      (u t) (x (t + 1)) (f (t + 1)) (ω (t + 1)))
    (hlin : ∀ t < T, ∀ z, F z (y t) = inner ℝ (f t) z) :
    ∑ t ∈ Finset.range T, θ (t + 1) * (F (x (t + 1)) (y t) - F (x t) (y t)) ≤ 0 := by
  set C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
  have hu_mem : ∀ t < T, u t ∈ C := fun t ht ↦ by
    cases t with | zero => rw [hu0]; exact C.proj_mem _ | succ t =>
      rw [hu_succ t ht]; exact updatePayoffCBAp_mem C κ _ _ _ _
  refine Finset.sum_nonpos fun t ht ↦ ?_
  have htT : t < T := Finset.mem_range.mp ht
  have hstep_le : F (x (t + 1)) (y t) - F (x t) (y t) ≤ 0 := by
    have hnonpos : -(κ / (ω t * (u t).fst)) * ‖u t - (if t = 0 then 0 else u (t - 1))‖ ^ 2 ≤ 0 := by
      have hcoef : 0 ≤ κ / (ω t * (u t).fst) := div_nonneg hκ.le (mul_nonneg (hω t htT).le
        (ProperCone.fst_nonneg_of_mem_liftedCone (hu_mem t htT)))
      linarith [mul_nonneg hcoef (sq_nonneg ‖u t - (if t = 0 then 0 else u (t - 1))‖)]
    cases t with
    | zero =>
      have hxt0 : x 0 = chooseDecision κ x₀ (0 : WithLp 2 (ℝ × E)) := by
        rw [chooseDecision_of_fst_eq_zero rfl, hx0]
      have hut0 : u 0 = updatePayoffCBAp C κ 0 (x 0) (f 0) (ω 0) := by
        rw [updatePayoffCBAp_apply, zero_add, hu0]
      exact (cbap_alternation_strict_improvement x₀ C.zero_mem hxt0 hut0
        (hx_succ 0 htT) (hlin 0 htT) (hω 0 htT)).trans (by simpa using hnonpos)
    | succ k =>
      exact (cbap_alternation_strict_improvement x₀ (hu_mem k (Nat.lt_of_succ_lt htT))
        (hx_succ k (Nat.lt_of_succ_lt htT)) (hu_succ k htT) (hx_succ (k + 1) htT)
        (hlin (k + 1) htT) (hω (k + 1) htT)).trans (by simpa using hnonpos)
  exact mul_nonpos_of_nonneg_of_nonpos (hθ t htT) hstep_le

/-- **Nonpositive alternation drift for CBA**, directly discharging `himp` in
`alternating_folk_dualityGap_le_of_nonpos`. -/
theorem cba_alternation_drift_nonpos {κ : ℝ} {hκ : 0 < κ} {X : Set E}
    {hX_conv : Convex ℝ X} {hX_closed : IsClosed X} {hX_bdd : Bornology.IsBounded X}
    (x₀ : E) {T : ℕ} {θ ω : ℕ → ℝ} (hθ : ∀ t < T, 0 ≤ θ (t + 1)) (hω : ∀ t < T, 0 < ω t)
    {F : E → H₂ → ℝ} {x f : ℕ → E} {y : ℕ → H₂} {u : ℕ → WithLp 2 (ℝ × E)}
    (hx0 : x 0 = x₀) (hu0 : u 0 = ω 0 • payoffVec κ (f 0) (x 0))
    (hx_succ : ∀ t < T, x (t + 1) =
      chooseDecisionCBA (ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd) κ x₀ (u t))
    (hu_succ : ∀ t, t + 1 < T →
      u (t + 1) = updatePayoffCBA κ (u t) (x (t + 1)) (f (t + 1)) (ω (t + 1)))
    (hlin : ∀ t < T, ∀ z, F z (y t) = inner ℝ (f t) z) :
    ∑ t ∈ Finset.range T, θ (t + 1) * (F (x (t + 1)) (y t) - F (x t) (y t)) ≤ 0 := by
  set C := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
  refine Finset.sum_nonpos fun t ht ↦ ?_
  have htT : t < T := Finset.mem_range.mp ht
  have hstep_le : F (x (t + 1)) (y t) - F (x t) (y t) ≤ 0 := by
    have hnonpos : -(κ / (ω t * (C.proj (u t)).fst)) *
        ‖C.proj (u t) - C.proj (if t = 0 then 0 else u (t - 1))‖ ^ 2 ≤ 0 := by
      have hcoef : 0 ≤ κ / (ω t * (C.proj (u t)).fst) := div_nonneg hκ.le
        (mul_nonneg (hω t htT).le (ProperCone.fst_nonneg_of_mem_liftedCone (C.proj_mem _)))
      linarith [mul_nonneg hcoef
        (sq_nonneg ‖C.proj (u t) - C.proj (if t = 0 then 0 else u (t - 1))‖)]
    cases t with
    | zero =>
      have hxt0 : x 0 = chooseDecisionCBA C κ x₀ (0 : WithLp 2 (ℝ × E)) := by
        rw [chooseDecisionCBA_apply, C.proj_zero, chooseDecision_of_fst_eq_zero rfl, hx0]
      have hut0 : u 0 = updatePayoffCBA κ 0 (x 0) (f 0) (ω 0) := by
        rw [updatePayoffCBA_apply, zero_add, hu0]
      exact (cba_alternation_strict_improvement x₀ 0 hxt0 hut0
        (hx_succ 0 htT) (hlin 0 htT) (hω 0 htT)).trans (by simpa using hnonpos)
    | succ k =>
      exact (cba_alternation_strict_improvement x₀ (u k) (hx_succ k (Nat.lt_of_succ_lt htT))
        (hu_succ k htT) (hx_succ (k + 1) htT) (hlin (k + 1) htT) (hω (k + 1) htT)).trans
        (by simpa using hnonpos)
  exact mul_nonpos_of_nonneg_of_nonpos (hθ t htT) hstep_le
end Alternation
/-! ### 6. Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` -/
section Witnesses
private lemma norm_fin2_e0 : ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
private lemma e0_mem_closedBall_fin2 :
    (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_fin2_e0]
private lemma neg_e0_mem_closedBall_fin2 :
    (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
private lemma sInf_inner_closedBall_e0 {c : ℝ} (hc : 0 ≤ c) :
    sInf ((fun z : EuclideanSpace ℝ (Fin 2) ↦ c * inner ℝ (!₂[1, 0]) z) ''
      Metric.closedBall 0 1) = -c := by
  let negE0 : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
  have hval : c * inner ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) negE0 = -c := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [negE0]
  have hle : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      -c ≤ c * inner ℝ (!₂[1, 0]) z := by
    intro z hz; rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hcs := abs_real_inner_le_norm (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) z
    rw [norm_fin2_e0, one_mul] at hcs; have hz1 := (abs_le.mp (hcs.trans hz)).1; nlinarith
  exact le_antisymm (csInf_le ⟨-c, by rintro _ ⟨z, hz, rfl⟩; exact hle z hz⟩
    ⟨negE0, neg_e0_mem_closedBall_fin2, hval⟩) (le_csInf
    ⟨-c, negE0, neg_e0_mem_closedBall_fin2, hval⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hle z hz))
private lemma payoff_e0_mem_cone :
    payoffVec 1 (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] ∈
      ProperCone.liftedCone 1 zero_lt_one (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        Metric.isClosed_closedBall Metric.isBounded_closedBall := by
  have hi : inner ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_fin2_e0, one_pow]
  refine ProperCone.mem_liftedCone_iff.mpr (Or.inr
    ⟨by rw [payoffVec_fst, hi, div_one]; exact one_pos,
    by rw [payoffVec_fst, payoffVec_snd, hi, div_one, div_one, one_smul, Metric.mem_closedBall,
      dist_zero_right, norm_neg, norm_fin2_e0]⟩)
private lemma payoff_e0_eq :
    payoffVec 1 (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] =
      WithLp.toLp 2 ((1 : ℝ), (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))) := by
  have hi : inner ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_fin2_e0, one_pow]
  refine (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin 2))).injective (Prod.ext ?_ ?_)
  · change (payoffVec 1 (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0]).fst = 1
    rw [payoffVec_fst, hi, div_one]
  · ext i; fin_cases i <;> simp
private lemma regret_fin2_e0 (w : ℕ → ℝ) (hw0 : 0 ≤ w 0 + w 1) (x : ℕ → EuclideanSpace ℝ (Fin 2))
    (hx0 : x 0 = !₂[1, 0]) (hx1 : x 1 = !₂[-1, 0]) :
    weightedRegretMin 2 w (Metric.closedBall 0 1) (fun _ ↦ !₂[1, 0]) x = 2 * w 0 := by
  rw [weightedRegretMin_apply, Finset.sum_range_succ, Finset.sum_range_one]
  have hsum_z : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ∑ t ∈ Finset.range 2, w t * inner ℝ (!₂[1, 0]) z) =
      fun z ↦ (w 0 + w 1) * inner ℝ (!₂[1, 0]) z := by
    ext z; rw [Finset.sum_range_succ, Finset.sum_range_one]; ring
  have hi0 : inner ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) (!₂[1, 0]) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_fin2_e0, one_pow]
  have hi1 : inner ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) (!₂[-1, 0]) = -1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  rw [hsum_z, sInf_inner_closedBall_e0 hw0, hx0, hx1, hi0, hi1]; ring

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` exercising
`cba_avgWeightedRegretMin_le`. -/
theorem fin2_cba_avgWeightedRegretMin_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let C := ProperCone.liftedCone 1 zero_lt_one
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      Metric.isClosed_closedBall Metric.isBounded_closedBall
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let ω : ℕ → ℝ := fun _ ↦ 1
    let loss : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ !₂[1, 0]
    let x := cbaDecision C 1 x₀ ω loss
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ x 1 = !₂[-1, 0] ∧
      weightedRegretMin 2 ω X (fun _ ↦ !₂[1, 0]) x / (∑ t ∈ Finset.range 2, ω t) = 1 ∧
      weightedRegretMin 2 ω X (fun _ ↦ !₂[1, 0]) x / (∑ t ∈ Finset.range 2, ω t) ≤
        2 * 1 * 1 * Real.sqrt (∑ t ∈ Finset.range 2, ω t ^ 2) / (∑ t ∈ Finset.range 2, ω t) := by
  intro X C x₀ ω loss x
  have hu0 : cbaAggregate C 1 x₀ ω loss 0 =
      payoffVec 1 (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] := by
    rw [cbaAggregate_zero, one_smul]
  have hx1 : x 1 = !₂[-1, 0] := by
    change chooseDecisionCBA C 1 x₀ (cbaAggregate C 1 x₀ ω loss 0) = !₂[-1, 0]
    rw [chooseDecisionCBA_apply, hu0, C.proj_of_mem payoff_e0_mem_cone, payoff_e0_eq,
      chooseDecision_of_fst_ne_zero (by simp)]; simp
  have hS : ∑ t ∈ Finset.range 2, ω t = 2 := by simp [ω]
  have hR : weightedRegretMin 2 ω X (fun _ ↦ !₂[1, 0]) x = 2 := by
    simpa [ω] using regret_fin2_e0 ω (by simp [ω]) x (cbaDecision_zero C 1 x₀ ω loss) hx1
  have hbound := cbaDecision_avgWeightedRegretMin_le (hκ := zero_lt_one)
    (hX_conv := convex_closedBall 0 1) (hX_closed := Metric.isClosed_closedBall)
    (hX_bdd := Metric.isBounded_closedBall) e0_mem_closedBall_fin2
    (fun z hz ↦ by rwa [Metric.mem_closedBall, dist_zero_right] at hz)
    zero_le_one ω loss (fun _ _ ↦ by simp [loss, norm_fin2_e0]) (T := 2) (by simp [ω])
  dsimp only at hbound
  exact ⟨inferInstance, hx1, by rw [hR, hS]; norm_num, hbound⟩

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` exercising
`cbap_avgWeightedRegretMin_le`. -/
theorem fin2_cbap_avgWeightedRegretMin_witness :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let C := ProperCone.liftedCone 1 zero_lt_one
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      Metric.isClosed_closedBall Metric.isBounded_closedBall
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let ω : ℕ → ℝ := fun _ ↦ 1
    let θ : ℕ → ℝ := fun t ↦ ((t + 1 : ℕ) : ℝ)
    let loss : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ !₂[1, 0]
    let x := cbapDecision C 1 x₀ ω loss
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ x 1 = !₂[-1, 0] ∧
      weightedRegretMin 2 θ X (fun _ ↦ !₂[1, 0]) x / (∑ t ∈ Finset.range 2, θ t) = 2 / 3 ∧
      weightedRegretMin 2 θ X (fun _ ↦ !₂[1, 0]) x / (∑ t ∈ Finset.range 2, θ t) ≤
        2 * 1 * 1 * (θ 1 / ω 1) * Real.sqrt (∑ t ∈ Finset.range 2, ω t ^ 2) /
          (∑ t ∈ Finset.range 2, θ t) := by
  intro X C x₀ ω θ loss x
  have hu0 : cbapAggregate C 1 x₀ ω loss 0 =
      WithLp.toLp 2 ((1 : ℝ), (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))) := by
    rw [cbapAggregate_zero, show ω 0 = 1 from rfl, one_smul,
      show loss 0 x₀ = !₂[1, 0] from rfl, C.proj_of_mem payoff_e0_mem_cone, payoff_e0_eq]
  have hx1 : x 1 = !₂[-1, 0] := by
    change chooseDecision 1 x₀ (cbapAggregate C 1 x₀ ω loss 0) = !₂[-1, 0]
    rw [hu0, chooseDecision_of_fst_ne_zero (by simp)]; simp
  have hS : ∑ t ∈ Finset.range 2, θ t = 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [θ]; norm_num
  have hR : weightedRegretMin 2 θ X (fun _ ↦ !₂[1, 0]) x = 2 := by
    simpa [θ] using regret_fin2_e0 θ (by simp [θ]; norm_num) x
      (cbapDecision_zero C 1 x₀ ω loss) hx1
  have hbound := cbapDecision_avgWeightedRegretMin_le (hκ := zero_lt_one)
    (hX_conv := convex_closedBall 0 1) (hX_closed := Metric.isClosed_closedBall)
    (hX_bdd := Metric.isBounded_closedBall) e0_mem_closedBall_fin2
    (fun z hz ↦ by rwa [Metric.mem_closedBall, dist_zero_right] at hz)
    zero_le_one (T := 2) ω loss (fun _ _ ↦ by simp [loss, norm_fin2_e0]) θ
    (fun _ _ ↦ by simp [ω]) (fun t _ ↦ by dsimp only [θ]; positivity)
    (by rw [hS]; norm_num) (fun t _ ↦ by simp [ω, θ])
  dsimp only at hbound
  exact ⟨inferInstance, hx1, by rw [hR, hS], hbound⟩

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` exercising
`cbap_poly_dualityGap_le_of_le` for `F a b = inner ℝ a b` on `closedBall 0 1`. -/
theorem fin2_cbap_poly_dualityGap_witness :
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun a b ↦ inner ℝ a b
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t = 0 then !₂[1, 0] else !₂[-1, 0]
    let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 0]
    let θ : ℕ → ℝ := fun t ↦ ((t + 1 : ℕ) : ℝ) ^ (1 : ℕ)
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      dualityGap B B F (weightedAverage 2 θ x) (weightedAverage 2 θ y) ≤
        8 * 1 * 1 * ((1 : ℕ) + 1 : ℝ) / (Real.sqrt ((0 : ℕ) + 1) * Real.sqrt 2) := by
  classical
  intro B F x y θ
  let C := ProperCone.liftedCone 1 zero_lt_one
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    Metric.isClosed_closedBall Metric.isBounded_closedBall
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let u₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := C.proj (payoffVec 1 x₀ x₀)
  let v₀ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := C.proj (payoffVec 1 (-x₀) x₀)
  have hu0_eq : u₀ = WithLp.toLp 2 ((1 : ℝ), (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2))) := by
    dsimp only [u₀]; rw [C.proj_of_mem payoff_e0_mem_cone, payoff_e0_eq]
  have hv0_eq : v₀ = 0 := by
    refine ProperCone.proj_eq_zero_iff.mpr ?_
    rw [ProperCone.mem_polar_liftedCone_iff]; intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hi : inner ℝ x₀ x₀ = 1 := by rw [real_inner_self_eq_norm_sq, norm_fin2_e0, one_pow]
    rw [payoffVec_fst, payoffVec_snd, inner_neg_left, hi, div_one, neg_neg, one_mul]
    have hcs : inner ℝ z x₀ ≤ 1 := (real_inner_le_norm z x₀).trans
      (by rw [norm_fin2_e0, mul_one]; exact hz)
    linarith
  let u : ℕ → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    fun | 0 => u₀ | _ + 1 => updatePayoffCBAp C 1 u₀ (!₂[-1, 0]) x₀ 1
  let v : ℕ → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    fun | 0 => v₀ | _ + 1 => updatePayoffCBAp C 1 v₀ x₀ (-!₂[-1, 0]) 1
  have hu0_pf : u 0 = C.proj ((((0 + 1 : ℕ) : ℝ) ^ (0 : ℕ)) • payoffVec 1 (y 0) (x 0)) := by
    change u₀ = C.proj ((((0 + 1 : ℕ) : ℝ) ^ (0 : ℕ)) • payoffVec 1 x₀ x₀); rw [pow_zero, one_smul]
  have hv0_pf : v 0 = C.proj ((((0 + 1 : ℕ) : ℝ) ^ (0 : ℕ)) • payoffVec 1 (-x 0) (y 0)) := by
    change v₀ = C.proj ((((0 + 1 : ℕ) : ℝ) ^ (0 : ℕ)) • payoffVec 1 (-x₀) x₀)
    rw [pow_zero, one_smul]
  have hx1_pf : x 1 = chooseDecision 1 x₀ (u 0) := by
    change !₂[-1, 0] = chooseDecision 1 x₀ u₀
    rw [hu0_eq, chooseDecision_of_fst_ne_zero (by simp)]; simp
  have hy1_pf : y 1 = chooseDecision 1 x₀ (v 0) := by
    change x₀ = chooseDecision 1 x₀ v₀; rw [hv0_eq, chooseDecision_of_fst_eq_zero rfl]
  have hu1_pf : u 1 = updatePayoffCBAp C 1 (u 0) (x 1) (y 1) (((0 + 1 + 1 : ℕ) : ℝ) ^ (0 : ℕ)) := by
    change updatePayoffCBAp C 1 u₀ (!₂[-1, 0]) x₀ 1 =
      updatePayoffCBAp C 1 u₀ (!₂[-1, 0]) x₀ (((0 + 1 + 1 : ℕ) : ℝ) ^ (0 : ℕ)); rw [pow_zero]
  have hv1_pf : v 1 =
      updatePayoffCBAp C 1 (v 0) (y 1) (-x 1) (((0 + 1 + 1 : ℕ) : ℝ) ^ (0 : ℕ)) := by
    change updatePayoffCBAp C 1 v₀ x₀ (-!₂[-1, 0]) 1 =
      updatePayoffCBAp C 1 v₀ x₀ (-!₂[-1, 0]) (((0 + 1 + 1 : ℕ) : ℝ) ^ (0 : ℕ)); rw [pow_zero]
  have hsub_x : ∀ t < 2, y t ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x' ↦ if x' ∈ B then (F x' (y t) : EReal) else ⊤) (x t) := fun t ht ↦ by
    have hxt : x t ∈ B := by
      interval_cases t <;> [exact e0_mem_closedBall_fin2; exact neg_e0_mem_closedBall_fin2]
    refine (mem_subdifferential_ite_innerₗ_iff hxt).2 fun x' _ ↦ ?_
    dsimp only [F]; rw [inner_sub_right, real_inner_comm (y t) x', real_inner_comm (y t) (x t)]
    linarith
  have hsub_y : ∀ t < 2, -x t ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun y' ↦ if y' ∈ B then (-F (x t) y' : EReal) else ⊤) (y t) := fun t ht ↦ by
    refine (neg_mem_subdifferential_ite_innerₗ_neg_iff e0_mem_closedBall_fin2).2 fun y' _ ↦ ?_
    dsimp only [F]; rw [inner_sub_right]; linarith
  have hgap := cbap_poly_dualityGap_le_of_le (hκ := zero_lt_one) (X := B) (Y := B)
    (hX_conv := convex_closedBall 0 1) (hX_closed := Metric.isClosed_closedBall)
    (hX_bdd := Metric.isBounded_closedBall) (hY_conv := convex_closedBall 0 1)
    (hY_closed := Metric.isClosed_closedBall) (hY_bdd := Metric.isBounded_closedBall)
    (x₀ := x₀) e0_mem_closedBall_fin2 (y₀ := x₀) e0_mem_closedBall_fin2
    (fun z hz ↦ by rwa [Metric.mem_closedBall, dist_zero_right] at hz)
    (fun z hz ↦ by rwa [Metric.mem_closedBall, dist_zero_right] at hz)
    zero_le_one (F := F) (fun y' _ ↦ ⟨convex_closedBall 0 1, fun a _ b _ s t _ _ _ ↦ by
      simp only [F, inner_add_left, real_inner_smul_left, smul_eq_mul, le_refl]⟩)
    (fun x' _ ↦ ⟨convex_closedBall 0 1, fun a _ b _ s t _ _ _ ↦ by
      simp only [F, inner_add_right, real_inner_smul_right, smul_eq_mul, le_refl]⟩)
    (x := x) (f := y) (y := y) (g := x) e0_mem_closedBall_fin2 e0_mem_closedBall_fin2
    u v (p := 0) (q := 1) (by omega) (T := 2) hsub_x hsub_y (fun _ _ ↦ norm_fin2_e0.le)
    (fun t ht ↦ by
      interval_cases t <;> [exact norm_fin2_e0.le;
        (rw [show x 1 = !₂[-1, 0] from rfl, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two])])
    hu0_pf (fun t ht ↦ by rcases t with _ | t <;> [exact hx1_pf; omega])
    (fun t ht ↦ by rcases t with _ | t <;> [exact hu1_pf; omega])
    hv0_pf (fun t ht ↦ by rcases t with _ | t <;> [exact hy1_pf; omega])
    (fun t ht ↦ by rcases t with _ | t <;> [exact hv1_pf; omega]) (by omega)
  exact ⟨inferInstance, hgap⟩

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` exercising
`cbap_alternation_strict_improvement_supNorm`. -/
theorem fin2_cbap_alternation_strict_improvement_supNorm_witness :
    let C := ProperCone.liftedCone 1 zero_lt_one
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      Metric.isClosed_closedBall Metric.isBounded_closedBall
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun a b ↦ inner ℝ a b
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let uPrev : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (1, x₀)
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun
      | 0 => chooseDecision 1 x₀ uPrev
      | _ + 1 => chooseDecision 1 x₀ (updatePayoffCBAp C 1 uPrev (chooseDecision 1 x₀ uPrev) x₀ 1)
    let u : ℕ → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := fun _ ↦
      updatePayoffCBAp C 1 uPrev (x 0) x₀ 1
    let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ x₀
    let ω : ℕ → ℝ := fun _ ↦ 1
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧ F (x 1) (y 0) - F (x 0) (y 0) = -1 ∧
      0 < ‖u 0 - uPrev‖ ∧ F (x 1) (y 0) - F (x 0) (y 0) ≤
        -(1 / (ω 0 * max |(u 0).fst| ‖WithLp.toLp ⊤ (WithLp.ofLp (u 0).snd)‖)) *
          ‖u 0 - uPrev‖ ^ 2 := by
  intro C F x₀ uPrev x u y ω
  have huPrev_mem : uPrev ∈ C := ProperCone.mem_liftedCone_iff.mpr
    (Or.inr ⟨zero_lt_one, by simpa [uPrev] using e0_mem_closedBall_fin2⟩)
  have hx0 : x 0 = x₀ := by
    change chooseDecision 1 x₀ uPrev = x₀; rw [chooseDecision_of_fst_ne_zero (by simp [uPrev])]
    simp [uPrev]
  have hinner0 : inner ℝ x₀ x₀ = 1 := by rw [real_inner_self_eq_norm_sq, norm_fin2_e0, one_pow]
  have hsum : uPrev + (1 : ℝ) • payoffVec 1 x₀ (x 0) =
      WithLp.toLp 2 ((2 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) := by
    refine (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin 2))).injective (Prod.ext ?_ ?_)
    · change (uPrev + (1 : ℝ) • payoffVec 1 x₀ (x 0)).fst = 2
      rw [WithLp.add_fst, WithLp.smul_fst, payoffVec_fst, hx0, hinner0]; simp [uPrev]; norm_num
    · simp [uPrev, hx0]
  have hu0 : u 0 = WithLp.toLp 2 ((2 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) := by
    dsimp only [u]; rw [updatePayoffCBAp_apply, hsum, C.proj_of_mem
      (ProperCone.mem_liftedCone_iff.mpr (Or.inr ⟨by norm_num, by simp [Metric.mem_closedBall]⟩))]
  have hx1 : x 1 = 0 := by
    change chooseDecision 1 x₀ (updatePayoffCBAp C 1 uPrev (chooseDecision 1 x₀ uPrev) x₀ 1) = 0
    rw [show chooseDecision 1 x₀ uPrev = x 0 from rfl,
      show updatePayoffCBAp C 1 uPrev (x 0) x₀ 1 = u 0 from rfl, hu0,
      chooseDecision_of_fst_ne_zero (by simp)]; simp
  have hdiff : F (x 1) (y 0) - F (x 0) (y 0) = -1 := by
    dsimp only [F]; rw [hx1, hx0]; simp only [y]; rw [inner_zero_left, hinner0]; norm_num
  have hne : u 0 ≠ uPrev := fun h ↦ by
    have hfst := congrArg (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ p.fst) h
    simp [hu0, uPrev] at hfst
  have himp := cbap_alternation_strict_improvement_supNorm (hκ := zero_lt_one)
    (fun z hz ↦ by rwa [Metric.mem_closedBall, dist_zero_right] at hz)
    x₀ (F := F) (x := x) (f := fun _ ↦ x₀) (y := y) (u := u) (ω := ω) (t := 0)
    huPrev_mem rfl rfl rfl (fun z ↦ by dsimp only [F, y]; rw [real_inner_comm]) zero_lt_one
  exact ⟨inferInstance, hdiff, norm_pos_iff.mpr (sub_ne_zero.mpr hne), himp⟩
end Witnesses
end Papers.arxiv_2202_12277
