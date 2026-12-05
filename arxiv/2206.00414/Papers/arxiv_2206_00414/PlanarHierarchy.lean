module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John. D. Gibbon, Kolluru Venkata Kiran,
   Nadia Bihari Padhan, Rahul Pandit, "An analytical and computational study of the
   incompressible Toner-Tu Equations", arXiv:2206.00414v2, https://arxiv.org/abs/2206.00414,
   DOI: https://doi.org/10.1016/j.physd.2022.133594. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00414.PlanarHigherLadder

import PaperLib.Analysis.Sobolev.PeriodicIteratedDerivative
import PaperLib.Analysis.Sobolev.PeriodicLogConvexity
import PaperLib.Analysis.Sobolev.PeriodicPlanarAgmon
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Full Planar `P_{n,m}` Moment Hierarchy, 2D Inverse Length Scales, and Gradient `L^\infty` Bounds

Formalizes the higher-order 2D `P_{n,m}` (`n \ge 2`, `m \ge 1`) Gagliardo–Nirenberg interpolation,
finite-time and asymptotic bounds, 2D inverse length-scale (`\ell_{n,m,2}^{-1}`) estimates, and the
repaired 2D Agmon (`H_3`–`H_1`) bounds on `\langle \|\nabla u\|_\infty \rangle_T` of
`arXiv:2206.00414v2` under standard Lean axioms.

## Main declarations

Within `Papers.arxiv_2206_00414`:

* `not_planar_interp_exponent_literal`, `planar_interp_exponent_exact`,
  `exists_unitLpNorm_iteratedGradHSNorm_higher_le_two`, `exists_planarNormP_higher_le`.
* `exists_timeAvg_planarNormP_higher_le_mul`, `exists_timeAvg_planarNormP_higher_le_of_dominant`,
  `exists_limsup_timeAvg_planarNormP_higher_eq_zero_of_lt`,
  `exists_limsup_timeAvg_planarNormP_higher_le_of_dominant`,
  `exists_timeAvg_planarNormP_higher_le`, `exists_limsup_timeAvg_planarNormP_higher_le`.
* `exists_limsup_timeAvg_invLengthScale_two_one_le`,
  `exists_limsup_timeAvg_invLengthScale_two_higher_le_of_dominant`,
  `exists_limsup_timeAvg_invLengthScale_two_higher_le`,
  `exists_limsup_timeAvg_invLengthScale_two_zero_le`.
* `exists_planarNormPInfty_one_le`, `exists_timeAvg_planarNormPInfty_one_le_mul`,
  `exists_timeAvg_planarNormPInfty_one_le_of_dominant`,
  `exists_limsup_timeAvg_planarNormPInfty_one_eq_zero_of_lt`,
  `exists_limsup_timeAvg_planarNormPInfty_one_le_of_reBeta_le`,
  `exists_timeAvg_planarNormPInfty_one_le`, `exists_limsup_timeAvg_planarNormPInfty_one_le`.

## Source correspondence (`arXiv:2206.00414v2`, `arxiv-2.tex`)

* `\label{Pnms1}`–`\label{Pnms5}`, `\label{P1mc}`.

## Formalization Notes

* `\label{Pnms2}` (`arxiv-2.tex:868–886`): literal exponent `a = \frac{m(n-1)-1}{m(n+1)-1}` for
  `B = \nabla^2 u` is false (`not_planar_interp_exponent_literal`); exact exponent is
  `a = \frac{m(n-1)-1}{m(N-2)}` (`planar_interp_exponent_exact`), recovering `\label{Pnms5}`/`P2g`.
* `\label{P2d1}`, `\label{P1mc}` (`arxiv-2.tex:373,799`): the `m \to \infty` `H^2`-based derivation
  fails (`not_exists_unitSupNorm_grad_le_h2_planar`), but 2D Agmon on `\nabla u` yields
  `\|\nabla u\|_\infty \le C P_{3,1}^{3/4} P_{1,1}^{1/4}` and the parameter-only bounds below.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00414

open Filter InnerProductSpace MeasureTheory PeriodicBox Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian Pointwise Real

/-! ### 1. Private Continuity, Transient, and Algebraic Helpers -/

private lemma rpow_add_le_two_pow_mul {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r) := by
  refine ((Real.rpow_le_rpow (add_nonneg ha hb)
    (by linarith [le_max_left a b, le_max_right a b] : a + b ≤ 2 * max a b) hr).trans_eq
    (Real.mul_rpow zero_le_two (le_max_iff.mpr (Or.inl ha)))).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two r))
  rcases max_cases a b with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;>
    linarith [Real.rpow_nonneg ha r, Real.rpow_nonneg hb r]

private lemma rpow_neg_le_two_rpow {T a e S : ℝ} (hT : 0 < T) (hae : e ≤ a) (haS : a ≤ S) :
    T ^ (-a) ≤ T ^ (-e) + T ^ (-S) := by
  rcases le_or_gt T 1 with h1 | h1
  · linarith [Real.rpow_le_rpow_of_exponent_ge hT h1 (by linarith : -S ≤ -a),
      Real.rpow_nonneg hT.le (-e)]
  · linarith [Real.rpow_le_rpow_of_exponent_le h1.le (by linarith : -a ≤ -e),
      Real.rpow_nonneg hT.le (-S)]

private lemma rpow_neg_pair_le {T a b e S : ℝ} (hT : 0 < T) (ha1 : e ≤ a) (ha2 : a ≤ S)
    (hb1 : e ≤ b) (hb2 : b ≤ S) : T ^ (-a) + T ^ (-b) ≤ 2 * (T ^ (-e) + T ^ (-S)) :=
  (add_le_add (rpow_neg_le_two_rpow hT ha1 ha2) (rpow_neg_le_two_rpow hT hb1 hb2)).trans_eq
    (two_mul _).symm

private lemma rpow_two_transient_le {X A K T e S r : ℝ} (hX : 0 ≤ X) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hT : 0 < T) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hbd : X ≤ A + K * (T ^ (-e) + T ^ (-S))) :
    X ^ r ≤ A ^ r + K ^ r * (T ^ (-(r * e)) + T ^ (-(r * S))) := by
  have hs1 := (Real.rpow_le_rpow hX hbd hr0).trans
    (Real.rpow_add_le_add_rpow hA (mul_nonneg hK (by positivity)) hr0 hr1)
  have hs2 := Real.rpow_add_le_add_rpow (Real.rpow_nonneg hT.le (-e))
    (Real.rpow_nonneg hT.le (-S)) hr0 hr1
  rw [← Real.rpow_mul hT.le, ← Real.rpow_mul hT.le, show -e * r = -(r * e) by ring,
    show -S * r = -(r * S) by ring] at hs2
  rw [Real.mul_rpow hK (by positivity)] at hs1
  exact hs1.trans (add_le_add_right (mul_le_mul_of_nonneg_left hs2 (Real.rpow_nonneg hK r)) _)

private lemma mul_rpow_two_transient_le {X₁ X₂ A₁ A₂ K₁ K₂ T p q e₁ S₁ e₂ S₂ : ℝ}
    (hX₁ : 0 ≤ X₁) (hX₂ : 0 ≤ X₂) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hT : 0 < T) (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (he₁ : 0 < e₁) (hS₁ : 0 < S₁) (he₂ : 0 < e₂) (hS₂ : 0 < S₂)
    (hbd₁ : X₁ ≤ A₁ + K₁ * (T ^ (-e₁) + T ^ (-S₁)))
    (hbd₂ : X₂ ≤ A₂ + K₂ * (T ^ (-e₂) + T ^ (-S₂))) :
    let e' := min (min (p * e₁) (p * S₁)) (min (q * e₂) (q * S₂))
    let S' := max 1 (max (p * e₁) (p * S₁) + max (q * e₂) (q * S₂))
    X₁ ^ p * X₂ ^ q ≤ A₁ ^ p * A₂ ^ q +
      4 * (A₁ ^ p * K₂ ^ q + K₁ ^ p * A₂ ^ q + K₁ ^ p * K₂ ^ q) * (T ^ (-e') + T ^ (-S')) := by
  intro e' S'
  have hp_tr := rpow_two_transient_le hX₁ hA₁ hK₁ hT hp0.le hp1 hbd₁
  have hq_tr := rpow_two_transient_le hX₂ hA₂ hK₂ hT hq0.le hq1 hbd₂
  have hmul := mul_le_mul hp_tr hq_tr (Real.rpow_nonneg hX₂ _)
    (add_nonneg (Real.rpow_nonneg hA₁ _) (mul_nonneg (Real.rpow_nonneg hK₁ _) (by positivity)))
  let pe := min (p * e₁) (p * S₁); let pS := max (p * e₁) (p * S₁)
  let qe := min (q * e₂) (q * S₂); let qS := max (q * e₂) (q * S₂)
  have hpe_nn : 0 ≤ pe := le_min (by positivity) (by positivity)
  have hqe_nn : 0 ≤ qe := le_min (by positivity) (by positivity)
  have hpS_le : pS ≤ S' := le_trans (le_add_of_nonneg_right (hqe_nn.trans min_le_max))
    (le_max_right 1 _)
  have hqS_le : qS ≤ S' := le_trans (le_add_of_nonneg_left (hpe_nn.trans min_le_max))
    (le_max_right 1 _)
  have hpe1 : e' ≤ p * e₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hpe2 : e' ≤ p * S₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hqe1 : e' ≤ q * e₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hqe2 : e' ≤ q * S₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hp1S : p * e₁ ≤ S' := (le_max_left _ _).trans hpS_le
  have hp2S : p * S₁ ≤ S' := (le_max_right _ _).trans hpS_le
  have hq1S : q * e₂ ≤ S' := (le_max_left _ _).trans hqS_le
  have hq2S : q * S₂ ≤ S' := (le_max_right _ _).trans hqS_le
  have h1 : A₁ ^ p * (K₂ ^ q * (T ^ (-(q * e₂)) + T ^ (-(q * S₂)))) ≤
      A₁ ^ p * K₂ ^ q * (2 * (T ^ (-e') + T ^ (-S'))) := by
    rw [← mul_assoc (A₁ ^ p)]
    exact mul_le_mul_of_nonneg_left (rpow_neg_pair_le hT hqe1 hq1S hqe2 hq2S) (by positivity)
  have h2 : K₁ ^ p * (T ^ (-(p * e₁)) + T ^ (-(p * S₁))) * A₂ ^ q ≤
      K₁ ^ p * A₂ ^ q * (2 * (T ^ (-e') + T ^ (-S'))) := by
    rw [mul_right_comm (K₁ ^ p)]
    exact mul_le_mul_of_nonneg_left (rpow_neg_pair_le hT hpe1 hp1S hpe2 hp2S) (by positivity)
  have h3 : K₁ ^ p * (T ^ (-(p * e₁)) + T ^ (-(p * S₁))) *
      (K₂ ^ q * (T ^ (-(q * e₂)) + T ^ (-(q * S₂)))) ≤
      K₁ ^ p * K₂ ^ q * (4 * (T ^ (-e') + T ^ (-S'))) := by
    have hxy : ∀ {x y : ℝ}, pe ≤ x → x ≤ pS → qe ≤ y → y ≤ qS →
        T ^ (-(x + y)) ≤ T ^ (-e') + T ^ (-S') := fun hx1 hx2 hy1 hy2 ↦
      rpow_neg_le_two_rpow hT ((min_le_left _ _).trans (le_add_of_le_of_nonneg hx1
        (hqe_nn.trans hy1))) ((add_le_add hx2 hy2).trans (le_max_right 1 _))
    have h11 := hxy (min_le_left _ _) (le_max_left _ _) (min_le_left _ _) (le_max_left _ _)
    have h12 := hxy (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)
    have h21 := hxy (min_le_right _ _) (le_max_right _ _) (min_le_left _ _) (le_max_left _ _)
    have h22 := hxy (min_le_right _ _) (le_max_right _ _) (min_le_right _ _) (le_max_right _ _)
    have heq : (T ^ (-(p * e₁)) + T ^ (-(p * S₁))) * (T ^ (-(q * e₂)) + T ^ (-(q * S₂))) =
        T ^ (-(p * e₁ + q * e₂)) + T ^ (-(p * e₁ + q * S₂)) +
        T ^ (-(p * S₁ + q * e₂)) + T ^ (-(p * S₁ + q * S₂)) := by
      rw [add_mul, mul_add, mul_add, ← add_assoc]; simp_rw [← Real.rpow_add hT]
      rw [show -(p * e₁) + -(q * e₂) = -(p * e₁ + q * e₂) by ring,
        show -(p * e₁) + -(q * S₂) = -(p * e₁ + q * S₂) by ring,
        show -(p * S₁) + -(q * e₂) = -(p * S₁ + q * e₂) by ring,
        show -(p * S₁) + -(q * S₂) = -(p * S₁ + q * S₂) by ring]
    calc _ = (K₁ ^ p * K₂ ^ q) * ((T ^ (-(p * e₁)) + T ^ (-(p * S₁))) *
          (T ^ (-(q * e₂)) + T ^ (-(q * S₂)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [heq]; linarith) (by positivity)
  have hpow_nn : 0 ≤ T ^ (-e') + T ^ (-S') := by positivity
  have hK1 : 0 ≤ A₁ ^ p * K₂ ^ q * (T ^ (-e') + T ^ (-S')) := by positivity
  have hK2 : 0 ≤ K₁ ^ p * A₂ ^ q * (T ^ (-e') + T ^ (-S')) := by positivity
  rw [show (A₁ ^ p + K₁ ^ p * (T ^ (-(p * e₁)) + T ^ (-(p * S₁)))) *
      (A₂ ^ q + K₂ ^ q * (T ^ (-(q * e₂)) + T ^ (-(q * S₂)))) =
      A₁ ^ p * A₂ ^ q + A₁ ^ p * (K₂ ^ q * (T ^ (-(q * e₂)) + T ^ (-(q * S₂)))) +
      K₁ ^ p * (T ^ (-(p * e₁)) + T ^ (-(p * S₁))) * A₂ ^ q +
      K₁ ^ p * (T ^ (-(p * e₁)) + T ^ (-(p * S₁))) *
        (K₂ ^ q * (T ^ (-(q * e₂)) + T ^ (-(q * S₂)))) by ring] at hmul
  linarith [hmul, h1, h2, h3]

private lemma rpow_add_one_le_max {x p q : ℝ} (hx : 0 < x) (hp : 0 < p) (hpq : p ≤ q) :
    x ^ p + 1 ≤ 2 * max (x ^ q) 1 := by
  rcases le_total x 1 with h | h
  · linarith [Real.rpow_le_one hx.le h hp.le, le_max_right (x ^ q) 1]
  · linarith [Real.rpow_le_rpow_of_exponent_le h hpq, le_max_left (x ^ q) 1,
      le_max_right (x ^ q) 1]

private lemma tendsto_div_atTop_zero (c : ℝ) : Tendsto (fun T : ℝ ↦ c / T) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop fun _ h ↦ h
private lemma tendsto_sqrt_div_atTop_zero (c : ℝ) :
    Tendsto (fun T : ℝ ↦ Real.sqrt (c / T)) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero] using (tendsto_div_atTop_zero c).sqrt
private lemma tendsto_sqrt_div_rpow_zero (c : ℝ) {e : ℝ} (he : 0 < e) :
    Tendsto (fun T : ℝ ↦ Real.sqrt (c / T) ^ e) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.zero_rpow he.ne'] using
    ((Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto).comp (tendsto_sqrt_div_atTop_zero c)
private lemma tendsto_add_rpow_atTop {a e : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto (fun T ↦ (a + g T) ^ e) atTop (𝓝 (a ^ e)) :=
  ((Real.continuousAt_rpow_const a e (Or.inl ha.ne')).tendsto).comp
    (by simpa only [add_zero] using tendsto_const_nhds.add hg)
private lemma tendsto_l4_init_rpow (P : DimensionlessITT) (c e : ℝ) :
    Tendsto (fun T : ℝ ↦ (P.activityParam ^ 2 + c / (P.Re_β * T)) ^ e)
      atTop (𝓝 ((P.activityParam ^ 2) ^ e)) :=
  tendsto_add_rpow_atTop (sq_pos_of_pos P.activityParam_pos)
    (by simpa only [div_div] using tendsto_div_atTop_zero (c / P.Re_β))
private lemma limsup_timeAvg_le_of_tendsto {F B : ℝ → ℝ} {L : ℝ}
    (hnn : ∀ {T : ℝ}, 0 < T → 0 ≤ F T) (hle : ∀ {T : ℝ}, 0 < T → F T ≤ B T)
    (hlim : Tendsto B atTop (𝓝 L)) : limsup F atTop ≤ L :=
  (limsup_le_limsup ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ hle hT)
    (isCoboundedUnder_le_of_eventually_le atTop ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
      hnn hT)) hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq
private lemma limsup_timeAvg_rpow_transient {F : ℝ → ℝ} {M K e S : ℝ}
    (hnn : ∀ {T : ℝ}, 0 < T → 0 ≤ F T) (he : 0 < e) (hS : 0 < S)
    (hbd : ∀ {T : ℝ}, 0 < T → F T ≤ M + K * (T ^ (-e) + T ^ (-S))) : limsup F atTop ≤ M :=
  limsup_timeAvg_le_of_tendsto hnn hbd (by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add
      (((tendsto_rpow_neg_atTop he).add (tendsto_rpow_neg_atTop hS)).const_mul K))

private lemma continuousOn_joint_multiPartialDeriv {d : ℕ} {P : DimensionlessITT} {U : Set ℝ}
    (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsPeriodicITTSolutionOn d P U u p)
    {T : ℝ} (hsub : Set.Icc 0 T ⊆ U) (n : ℕ) (α : Fin n → Fin d) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ multiPartialDeriv α (u q.1) q.2)
      (Set.Icc 0 T ×ˢ unitPeriodicBox d) := fun q hq ↦ by
  obtain ⟨hdt_c, hdt⟩ := hsol.u_time_diff n α
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hU q.1 (hsub hq.1)
  obtain ⟨M, hM⟩ := ((ProperSpace.isCompact_closedBall q.1 (r / 2)).prod
    (ProperSpace.isCompact_closedBall q.2 1)).exists_bound_of_continuousOn (hdt_c.mono (prod_mono
      ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hr_sub) (subset_univ _)))
  let M' := max M 1; have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨δ₁, hδ₁, hsp_at⟩ := Metric.continuousAt_iff.mp (((hsol.u_spatial_smooth q.1
    (hsub hq.1)).boxMultiPartialDeriv (m := ∞) α).continuous.continuousAt (x := q.2))
    (ε / 2) (half_pos hε)
  refine ⟨min (min (r / 2) 1) (min δ₁ (ε / 2 / M')),
    lt_min (lt_min (half_pos hr) zero_lt_one) (lt_min hδ₁ (div_pos (half_pos hε) hM')),
    fun {s} hs ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hs; rw [dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (multiPartialDeriv α (u q.1) s.2) _).trans_lt
    ((add_lt_add (((convex_closedBall q.1 (r / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ (hdt τ (hr_sub (Metric.closedBall_subset_ball (half_lt_self hr) hτ))
        s.2).hasDerivWithinAt) (fun τ hτ ↦ (hM (τ, s.2) ⟨hτ, Metric.mem_closedBall.mpr
        (hs.2.le.trans ((min_le_left _ _).trans (min_le_right _ _)))⟩).trans (le_max_left M 1))
      (Metric.mem_closedBall_self (half_pos hr).le) (Metric.mem_closedBall.mpr (hs.1.le.trans
        ((min_le_left _ _).trans (min_le_left _ _))))).trans_lt (lt_of_lt_of_eq
          (mul_lt_mul_of_pos_left ((Real.norm_eq_abs _).trans_lt ((Real.dist_eq _ _).symm.trans_lt
            (hs.1.trans_le ((min_le_right _ _).trans (min_le_right _ _))))) hM')
          (mul_div_cancel₀ _ hM'.ne'))) (by simpa [dist_eq_norm] using hsp_at (hs.2.trans_le
            ((min_le_right _ _).trans (min_le_left _ _))))).trans_eq (add_halves ε))

private lemma continuousOn_unitLpNorm_iteratedGradHSNorm {d : ℕ} {P : DimensionlessITT} {U : Set ℝ}
    (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsPeriodicITTSolutionOn d P U u p)
    {T m : ℝ} (hm : 0 < m) (hsub : Set.Icc 0 T ⊆ U) (n : ℕ) :
    ContinuousOn (fun t ↦ unitLpNorm (2 * m) (iteratedGradHSNorm n (u t))) (Set.Icc 0 T) := by
  classical
  simp_rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
  refine ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr (by positivity)
  have hsum : ∀ s : Finset (Fin n → Fin d), ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∑ α ∈ s, ‖multiPartialDeriv α (u q.1) q.2‖ ^ 2) (Icc 0 T ×ˢ unitPeriodicBox d) :=
    Finset.induction (by simp [continuousOn_const]) fun a s ha ih ↦
      (((continuousOn_joint_multiPartialDeriv hU hsol hsub n a).norm.fun_pow 2).fun_add ih).congr
        fun _ _ ↦ Finset.sum_insert ha
  have hgn : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ‖iteratedGradHSNorm n (u q.1) q.2‖ ^ (2 * m)) (Icc 0 T ×ˢ unitPeriodicBox d) :=
    ((hsum Finset.univ).sqrt.congr fun q _ ↦ by
      rw [iteratedGradHSNorm_def, iteratedGradHSNormSq_def]).norm.rpow_const
      fun _ _ ↦ Or.inr (by positivity)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_unitPeriodicBox d)).exists_bound_of_continuousOn hgn
  exact MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M)
    (fun t ht ↦ (((hsol.u_spatial_smooth t (hsub ht)).of_le (by simp)
      ).continuous_iteratedGradHSNorm.norm.rpow_const
      fun _ ↦ Or.inr (by positivity)).aestronglyMeasurable)
    (fun t ht ↦ (ae_restrict_iff' (measurableSet_unitPeriodicBox d)).mpr
      (Eventually.of_forall fun x hx ↦ hM (t, x) ⟨ht, hx⟩))
    (integrableOn_const (hs := (isCompact_unitPeriodicBox d).measure_lt_top.ne))
    ((ae_restrict_iff' (measurableSet_unitPeriodicBox d)).mpr (Eventually.of_forall fun x hx t
      ht ↦ hgn.comp (Continuous.prodMk_left x).continuousOn (fun _ hτ ↦ ⟨hτ, hx⟩) t ht))

private lemma continuousOn_planarNormP {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hsol : IsPeriodicITTSolutionOn 2 P U u p)
    (n : ℕ) {T m : ℝ} (hm : 0 < m) (hden : 1 < m * ((n : ℝ) + 1)) (hsub : Set.Icc 0 T ⊆ U) :
    ContinuousOn (fun t ↦ planarNormP n m (u t)) (Set.Icc 0 T) := by
  have hden2 : ((2 : ℕ) : ℝ) < 2 * m * ((n : ℝ) + 1) := by push_cast; linarith
  simp_rw [planarNormP_def]
  exact (continuousOn_unitLpNorm_iteratedGradHSNorm hU hsol hm hsub n).rpow_const
    fun _ _ ↦ Or.inr (mul_pos zero_lt_two (scalingExponent_pos hm hden2)).le

/-! ### 2. Erratum Disproof and Exact Gagliardo–Nirenberg Exponent -/

/-- Counterexample refuting the literal printed exponent `a = \frac{m(n-1)-1}{m(n+1)-1}` in
`\label{Pnms2}` (`arxiv-2.tex:868–886`) at `n = 2, m = 2, N = 3`, where `16 / 19 \ne 1`. -/
theorem not_planar_interp_exponent_literal :
    ∃ (n m N : ℕ), 2 ≤ n ∧ 1 ≤ m ∧ ((N : ℝ) > n + 1 - 1 / m) ∧
      let a_lit : ℝ := ((m : ℝ) * (n - 1) - 1) / (m * (n + 1) - 1)
      let α := scalingExponent n m 2
      2 * (1 - a_lit) * α / (1 - a_lit * N * α) ≠ 1 :=
  ⟨2, 2, 3, le_rfl, by norm_num, by norm_num, by rw [scalingExponent_two]; norm_num⟩

/-- Exact Gagliardo–Nirenberg interpolation exponent for `\nabla^{n-2}(\nabla^2 u)` between
`\nabla^{N-2}(\nabla^2 u)` and `\nabla^2 u` (`N > n + 1 - 1/m`), restoring the unit exponent on
`P_{2,1}` in `\label{Pnms4}`. -/
theorem planar_interp_exponent_exact {n m N : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hN : (n : ℝ) + 1 - 1 / m < N) :
    let a : ℝ := ((m : ℝ) * (n - 1) - 1) / (m * (N - 2))
    let α := scalingExponent n m 2
    0 ≤ a ∧ a < 1 ∧ 0 < 1 - a * N * α ∧ 2 * (1 - a) * α / (1 - a * N * α) = 1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN2 : (2 : ℝ) < N := by
    have : (1 : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr hm1
    linarith
  have hD : 0 < (m : ℝ) * ((n : ℝ) + 1) - 1 := by nlinarith
  have hmN : (m : ℝ) * ((n : ℝ) + 1) - 1 < m * N := by
    have h1 := mul_lt_mul_of_pos_left hN hm_pos
    rw [mul_sub, mul_div_cancel₀ _ hm_pos.ne'] at h1; linarith
  intro a α
  have h1a : 1 - a * (N : ℝ) * α =
      2 * ((m : ℝ) * N - (m * (n + 1) - 1)) / ((m * (n + 1) - 1) * (N - 2)) := by
    dsimp [a, α]; rw [scalingExponent_two]; field_simp; ring
  have h1a_pos : 0 < 1 - a * (N : ℝ) * α := by
    rw [h1a]; exact div_pos (by linarith) (mul_pos hD (by linarith))
  have hnum : 2 * (1 - a) * α = 1 - a * (N : ℝ) * α := by
    dsimp [a, α]; rw [scalingExponent_two]; field_simp; ring
  refine ⟨div_nonneg (by nlinarith) (by nlinarith), (div_lt_one (by nlinarith)).mpr (by linarith),
    h1a_pos, ?_⟩
  rw [hnum, div_self h1a_pos.ne']

/-! ### 3. Pointwise `P_{n,m}` Interpolation (`n \ge 2`, `\label{Pnms1}`–`\label{Pnms4}`) -/

/-- Pointwise 2D `L^{2m}` interpolation for `\|\nabla^n u\|_{2m}` (`n \ge 2`,
`m \ge 1`) between `H_{n+1}` and `H_2`. -/
theorem exists_unitLpNorm_iteratedGradHSNorm_higher_le_two {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ (n + 1) u →
        let a : ℝ := ((m : ℝ) * (n - 1) - 1) / (m * (n - 1))
        unitLpNorm (2 * (m : ℝ)) (iteratedGradHSNorm n u) ≤
          C * (unitSobolevEnergy (n + 1) u ^ (1 / 2 : ℝ)) ^ a *
            (unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ (1 - a) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_unitLpNorm_iteratedGradHSNorm_le_of_zeroMean
    (k := 2) hm (l := l) (K := l + 1) (Nat.lt_succ_self l)
  refine ⟨16 * C₀, by positivity, fun u hu_per hu_cd ↦ ?_⟩
  intro a
  have ha_eq : ((m : ℝ) * l + m - 1) / (m * ((l + 1 : ℕ) : ℝ)) = a := by
    dsimp [a]; push_cast; ring
  have hu3 : ContDiff ℝ (l + 3 : ℕ) u := by
    have : ((l + 2 : ℕ) : WithTop ℕ∞) + 1 = ((l + 3 : ℕ) : WithTop ℕ∞) := by norm_cast
    exact this ▸ hu_cd
  have hcd_j : ∀ j : Fin 2, ContDiff ℝ (l + 2 : ℕ) (coordPartial j u) := fun j ↦
    hu3.coordPartial (by norm_cast) j
  have hcd_ji : ∀ j i : Fin 2, ContDiff ℝ (l + 1 : ℕ) (coordPartial i (coordPartial j u)) :=
    fun j i ↦ (hcd_j j).coordPartial (by norm_cast) i
  let p : ℝ := 2 * m
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl_cast : ((l + 2 : ℕ) : ℝ) - 1 = (l : ℝ) + 1 := by push_cast; ring
  have ha0 : 0 ≤ a := by dsimp [a]; rw [hl_cast]; refine div_nonneg (by nlinarith) (by positivity)
  have ha1 : 0 ≤ 1 - a := by
    dsimp [a]; rw [hl_cast, sub_nonneg, div_le_one (by positivity)]; linarith
  let R : ℝ := C₀ * (unitSobolevEnergy (l + 2 + 1) u ^ (1 / 2 : ℝ)) ^ a *
    (unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ (1 - a)
  have hcomp : ∀ j i : Fin 2,
      unitLpNorm p (iteratedGradHSNorm l (coordPartial i (coordPartial j u))) ≤ R := fun j i ↦ by
    have hcd1 : ContDiff ℝ 1 (coordPartial j u) := (hcd_j j).of_le (by norm_cast; omega)
    have hzm : IsPeriodicZeroMean 1 (coordPartial i (coordPartial j u)) :=
      isPeriodicZeroMean_coordPartial zero_lt_one (hu_per.coordPartial j) hcd1 i
    have hE1 : unitSobolevEnergy (l + 1) (coordPartial i (coordPartial j u)) ≤
        unitSobolevEnergy (l + 2 + 1) u := by
      have s1 := Finset.single_le_sum (fun i' _ ↦
        unitSobolevEnergy_nonneg (l + 1) (coordPartial i' (coordPartial j u))) (Finset.mem_univ i)
      rw [← unitSobolevEnergy_succ_right (l + 1) (hcd_j j)] at s1
      have s2 := Finset.single_le_sum (fun j' _ ↦
        unitSobolevEnergy_nonneg (l + 2) (coordPartial j' u)) (Finset.mem_univ j)
      rw [← unitSobolevEnergy_succ_right (l + 2) hu3] at s2
      exact s1.trans s2
    have hE0 : unitSobolevEnergy 0 (coordPartial i (coordPartial j u)) ≤
        unitSobolevEnergy 2 u := by
      have s1 := Finset.single_le_sum (fun i' _ ↦
        unitSobolevEnergy_nonneg 0 (coordPartial i' (coordPartial j u))) (Finset.mem_univ i)
      rw [← unitSobolevEnergy_succ_right 0 hcd1] at s1
      have s2 := Finset.single_le_sum (fun j' _ ↦
        unitSobolevEnergy_nonneg 1 (coordPartial j' u)) (Finset.mem_univ j)
      rw [← unitSobolevEnergy_succ_right 1 (hu3.of_le (by norm_cast; omega))] at s2
      exact s1.trans s2
    have h0 := hC₀ (coordPartial i (coordPartial j u)) hzm (hcd_ji j i)
    rw [ha_eq] at h0
    refine h0.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (Real.rpow_nonneg (unitSobolevEnergy_nonneg _ _) _) (Real.rpow_le_rpow
        (unitSobolevEnergy_nonneg _ _) hE1 (by norm_num)) ha0) hC₀_pos.le)
      (Real.rpow_le_rpow (Real.rpow_nonneg (unitSobolevEnergy_nonneg _ _) _) (Real.rpow_le_rpow
        (unitSobolevEnergy_nonneg _ _) hE0 (by norm_num)) ha1)
      (Real.rpow_nonneg (Real.rpow_nonneg (unitSobolevEnergy_nonneg _ _) _) _)
      (mul_nonneg hC₀_pos.le (Real.rpow_nonneg (Real.rpow_nonneg
        (unitSobolevEnergy_nonneg _ _) _) _)))
  have hint_c : ∀ j i : Fin 2,
      IntegrableOn (fun x ↦ ‖iteratedGradHSNorm l (coordPartial i (coordPartial j u)) x‖ ^ p)
        (unitPeriodicBox 2) volume := fun j i ↦
    (((hcd_ji j i).of_le (by norm_cast; omega)).continuous_iteratedGradHSNorm.norm.rpow_const
      fun _ ↦ Or.inr hp_pos.le).continuousOn.integrableOn_compact (isCompact_unitPeriodicBox 2)
  have hint_u : IntegrableOn (fun x ↦ ‖iteratedGradHSNorm (l + 2) u x‖ ^ p)
      (unitPeriodicBox 2) volume :=
    (((hu3.of_le (by norm_cast; omega)).continuous_iteratedGradHSNorm).norm.rpow_const
      fun _ ↦ Or.inr hp_pos.le).continuousOn.integrableOn_compact (isCompact_unitPeriodicBox 2)
  have hint_le : unitLpNorm p (iteratedGradHSNorm (l + 2) u) ^ p ≤
      4 ^ p * ∑ j : Fin 2, ∑ i : Fin 2,
        unitLpNorm p (iteratedGradHSNorm l (coordPartial i (coordPartial j u))) ^ p := by
    simp_rw [unitLpNorm_rpow hp_pos]
    have hsum_int : (∫ x in unitPeriodicBox 2, ‖iteratedGradHSNorm (l + 2) u x‖ ^ p) ≤
        ∫ x in unitPeriodicBox 2,
          4 ^ p * ((‖iteratedGradHSNorm l (coordPartial 0 (coordPartial 0 u)) x‖ ^ p +
            ‖iteratedGradHSNorm l (coordPartial 1 (coordPartial 0 u)) x‖ ^ p) +
          (‖iteratedGradHSNorm l (coordPartial 0 (coordPartial 1 u)) x‖ ^ p +
            ‖iteratedGradHSNorm l (coordPartial 1 (coordPartial 1 u)) x‖ ^ p)) := by
      refine setIntegral_mono_on hint_u
        ((((hint_c 0 0).add (hint_c 0 1)).add ((hint_c 1 0).add (hint_c 1 1))).const_mul _)
        (measurableSet_unitPeriodicBox 2) fun x _ ↦ ?_
      let g := fun j i : Fin 2 ↦ iteratedGradHSNorm l (coordPartial i (coordPartial j u)) x
      have hg_nn : ∀ j i, 0 ≤ g j i := fun j i ↦ iteratedGradHSNorm_nonneg l _ x
      have hsq : iteratedGradHSNormSq (l + 2) u x ≤
          ((g 0 0 + g 0 1) + (g 1 0 + g 1 1)) ^ 2 := by
        have heq : iteratedGradHSNormSq (l + 2) u x =
            (g 0 0 ^ 2 + g 0 1 ^ 2) + (g 1 0 ^ 2 + g 1 1 ^ 2) := by
          rw [iteratedGradHSNormSq_succ_right (l + 1), Fin.sum_univ_two,
            iteratedGradHSNormSq_succ_right l, iteratedGradHSNormSq_succ_right l,
            Fin.sum_univ_two, Fin.sum_univ_two]
          simp_rw [g, sq_iteratedGradHSNorm]
        rw [heq]; nlinarith [hg_nn 0 0, hg_nn 0 1, hg_nn 1 0, hg_nn 1 1]
      rw [Real.norm_of_nonneg (iteratedGradHSNorm_nonneg (l + 2) u x)]
      have hr := (Real.rpow_le_rpow (iteratedGradHSNorm_nonneg (l + 2) u x) (by
        rw [iteratedGradHSNorm_def, Real.sqrt_le_iff]
        exact ⟨add_nonneg (add_nonneg (hg_nn 0 0) (hg_nn 0 1))
          (add_nonneg (hg_nn 1 0) (hg_nn 1 1)), hsq⟩) hp_pos.le).trans
        (rpow_add_le_two_pow_mul (add_nonneg (hg_nn 0 0) (hg_nn 0 1))
          (add_nonneg (hg_nn 1 0) (hg_nn 1 1)) hp_pos.le)
      have hr0 := rpow_add_le_two_pow_mul (hg_nn 0 0) (hg_nn 0 1) hp_pos.le
      have hr1 := rpow_add_le_two_pow_mul (hg_nn 1 0) (hg_nn 1 1) hp_pos.le
      have h24 : (2 : ℝ) ^ p * (2 ^ p * (g 0 0 ^ p + g 0 1 ^ p) +
          2 ^ p * (g 1 0 ^ p + g 1 1 ^ p)) =
          4 ^ p * (g 0 0 ^ p + g 0 1 ^ p + (g 1 0 ^ p + g 1 1 ^ p)) := by
        rw [← mul_add (2 ^ p), ← mul_assoc, ← Real.mul_rpow zero_le_two zero_le_two]; norm_num
      have h4 : ∀ j i, g j i ^ p = ‖g j i‖ ^ p := fun j i ↦ by rw [Real.norm_of_nonneg (hg_nn j i)]
      exact (hr.trans (mul_le_mul_of_nonneg_left (add_le_add hr0 hr1)
        (Real.rpow_nonneg zero_le_two p))).trans_eq (by rw [h24, h4, h4, h4, h4])
    have hcm := integral_const_mul (4 ^ p) (fun x ↦
      (‖iteratedGradHSNorm l (coordPartial 0 (coordPartial 0 u)) x‖ ^ p +
        ‖iteratedGradHSNorm l (coordPartial 1 (coordPartial 0 u)) x‖ ^ p) +
      (‖iteratedGradHSNorm l (coordPartial 0 (coordPartial 1 u)) x‖ ^ p +
        ‖iteratedGradHSNorm l (coordPartial 1 (coordPartial 1 u)) x‖ ^ p))
      (μ := volume.restrict (unitPeriodicBox 2))
    have hi := integral_add ((hint_c 0 0).add (hint_c 0 1)) ((hint_c 1 0).add (hint_c 1 1))
    dsimp only [Pi.add_apply] at hi
    have hi0 := integral_add (hint_c 0 0) (hint_c 0 1)
    have hi1 := integral_add (hint_c 1 0) (hint_c 1 1)
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [hi, hi0, hi1] at hcm
    exact hsum_int.trans_eq hcm
  have hR_nn : 0 ≤ R := mul_nonneg (mul_nonneg hC₀_pos.le (Real.rpow_nonneg
    (Real.rpow_nonneg (unitSobolevEnergy_nonneg _ _) _) _))
    (Real.rpow_nonneg (Real.rpow_nonneg (unitSobolevEnergy_nonneg _ _) _) _)
  have hc : ∀ j i : Fin 2,
      unitLpNorm p (iteratedGradHSNorm l (coordPartial i (coordPartial j u))) ^ p ≤ R ^ p :=
    fun j i ↦ Real.rpow_le_rpow (unitLpNorm_nonneg p _) (hcomp j i) hp_pos.le
  have h4p : (4 : ℝ) ≤ 4 ^ p := (Real.rpow_one 4).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [p]; linarith))
  have hsum_R : ∑ j : Fin 2, ∑ i : Fin 2,
      unitLpNorm p (iteratedGradHSNorm l (coordPartial i (coordPartial j u))) ^ p ≤
        4 ^ p * R ^ p := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    nlinarith [hc 0 0, hc 0 1, hc 1 0, hc 1 1, Real.rpow_nonneg hR_nn p]
  have hrp : unitLpNorm p (iteratedGradHSNorm (l + 2) u) ^ p ≤ (16 * R) ^ p := by
    refine (hint_le.trans (mul_le_mul_of_nonneg_left hsum_R
      (Real.rpow_nonneg (by norm_num) p))).trans_eq ?_
    rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num),
      ← Real.mul_rpow (by norm_num) hR_nn]; norm_num
  exact ((Real.rpow_le_rpow_iff (unitLpNorm_nonneg p _) (by positivity) hp_pos).mp hrp).trans_eq
    (by dsimp [R]; ring)

private lemma planarNormP_higher_le_aux {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ (n + 1) u →
        let a : ℝ := ((m : ℝ) * (n - 1) - 1) / (m * (n - 1))
        let α := scalingExponent n m 2
        planarNormP n m u ≤
          C * planarNormP (n + 1) 1 u ^ (a * (n + 1) * α) *
            planarNormP 2 1 u ^ (2 * (1 - a) * α) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_unitLpNorm_iteratedGradHSNorm_higher_le_two hn hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden2 : ((2 : ℕ) : ℝ) < 2 * (m : ℝ) * ((n : ℝ) + 1) := by push_cast; nlinarith
  have hα_pos : 0 < scalingExponent n m 2 := scalingExponent_pos (by linarith) hden2
  refine ⟨C₀ ^ (2 * scalingExponent n m 2), Real.rpow_pos_of_pos hC₀_pos _, fun u hu_per hu_cd ↦ ?_⟩
  intro a α
  have hHn1 := sobolevH_nonneg (n + 1) u; have hH2 := sobolevH_nonneg 2 u
  have hpow := Real.rpow_le_rpow (unitLpNorm_nonneg _ _) (hC₀ u hu_per hu_cd)
    (mul_pos zero_lt_two hα_pos).le
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [← planarNormP_apply, mul_assoc C₀,
    Real.mul_rpow hC₀_pos.le (mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg
      (unitSobolevEnergy_nonneg (n + 1) u) _) _) (Real.rpow_nonneg (Real.rpow_nonneg
        (unitSobolevEnergy_nonneg 2 u) _) _)),
    Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg (unitSobolevEnergy_nonneg (n + 1) u) _) _)
      (Real.rpow_nonneg (Real.rpow_nonneg (unitSobolevEnergy_nonneg 2 u) _) _),
    ← sobolevH_apply, ← sobolevH_apply, ← Real.rpow_mul (Real.rpow_nonneg hHn1 _),
    ← Real.rpow_mul hHn1, ← Real.rpow_mul (Real.rpow_nonneg hH2 _),
    ← Real.rpow_mul hH2] at hpow
  rw [planarNormP_one_eq_sobolevH_rpow (by omega : 1 ≤ n + 1), planarNormP_two_one,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hHn1, ← Real.rpow_mul hH2]
  have he1 : 1 / 2 * (a * (2 * α)) = 1 / ((n + 1 : ℕ) : ℝ) * (a * ((n : ℝ) + 1) * α) := by
    push_cast; field_simp
  have he2 : 1 / 2 * ((1 - a) * (2 * α)) = 1 / 2 * (2 * (1 - a) * α) := by ring
  dsimp only [a, α] at he1 he2 ⊢
  refine hpow.trans_eq ?_
  rw [he1, he2, ← mul_assoc]

/-- Pointwise `P_{n,m}` interpolation bound
(`n \ge 2`, `m \ge 2`, `\label{Pnms3}`–`\label{Pnms4}`). -/
theorem exists_planarNormP_higher_le {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ (n + 1) u →
        let a : ℝ := ((m : ℝ) * (n - 1) - 1) / (m * (n - 1))
        let α := scalingExponent n m 2
        planarNormP n m u ≤
          C * planarNormP (n + 1) 1 u ^ (a * (n + 1) * α) *
            planarNormP 2 1 u ^ (2 * (1 - a) * α) :=
  planarNormP_higher_le_aux hn (by omega)

/-! ### 4. Time-Averaged `P_{n,m}` Hierarchy (`n \ge 2`, `m \ge 1`)
`\label{Pnms5}`, `\label{P2g}`. -/

private lemma planar_higher_holder_exponents {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    let a : ℝ := ((m : ℝ) * (n - 1) - 1) / (m * (n - 1))
    let α := scalingExponent n m 2
    0 ≤ a ∧ a < 1 ∧ 0 < α ∧ 0 < 2 * (1 - a) * α ∧
      a * (n + 1) * α + 2 * (1 - a) * α = 1 ∧ (¬ (n = 2 ∧ m = 1) → 0 < a * (n + 1) * α) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden2 : ((2 : ℕ) : ℝ) < 2 * (m : ℝ) * ((n : ℝ) + 1) := by push_cast; nlinarith
  have hα : 0 < scalingExponent n m 2 := scalingExponent_pos (by linarith) hden2
  have ha0 : 0 ≤ ((m : ℝ) * (n - 1) - 1) / (m * (n - 1)) :=
    div_nonneg (by nlinarith) (by nlinarith)
  have ha1 : ((m : ℝ) * (n - 1) - 1) / (m * (n - 1)) < 1 :=
    (div_lt_one (by nlinarith)).mpr (by linarith)
  have hpq : ((m : ℝ) * (n - 1) - 1) / (m * (n - 1)) * (n + 1) * scalingExponent n m 2 +
      2 * (1 - ((m : ℝ) * (n - 1) - 1) / (m * (n - 1))) * scalingExponent n m 2 = 1 := by
    rw [scalingExponent_two]
    have h1 : (0 : ℝ) < m := by linarith
    have h2 : (0 : ℝ) < n - 1 := by linarith
    have h3 : (0 : ℝ) < m * (n + 1) - 1 := by nlinarith
    field_simp; ring
  refine ⟨ha0, ha1, hα, mul_pos (mul_pos zero_lt_two (sub_pos.mpr ha1)) hα, hpq, fun hne ↦ ?_⟩
  have hmn : 1 < (m : ℝ) * ((n : ℝ) - 1) := by
    rcases Nat.eq_or_lt_of_le hn with rfl | hn3
    · have : 2 ≤ m := by omega
      have : (2 : ℝ) ≤ m := by exact_mod_cast this
      nlinarith
    · have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      nlinarith
  exact mul_pos (mul_pos (div_pos (sub_pos.mpr hmn) (by nlinarith)) (by linarith)) hα

/-- Time-averaged Hölder interpolation for `P_{n,m}` (`n \ge 2`, `m \ge 1`). -/
theorem exists_timeAvg_planarNormP_higher_le_mul {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
          let a : ℝ := ((m : ℝ) * (n - 1) - 1) / (m * (n - 1))
          let α := scalingExponent n m 2
          timeAvg T (fun t ↦ planarNormP n m (u t)) ≤
            C * timeAvg T (fun t ↦ planarNormP (n + 1) 1 (u t)) ^ (a * (n + 1) * α) *
              timeAvg T (fun t ↦ planarNormP 2 1 (u t)) ^ (2 * (1 - a) * α) := by
  by_cases h21 : n = 2 ∧ m = 1
  · rcases h21 with ⟨rfl, rfl⟩
    refine ⟨1, zero_lt_one, fun {P U} _ {u p} _ {T} _ _ ↦ ?_⟩
    simp only [Nat.cast_one, Nat.cast_ofNat, one_mul, scalingExponent_two]
    norm_num
  · obtain ⟨C, hC_pos, hC⟩ := planarNormP_higher_le_aux hn hm
    obtain ⟨_, _, _, hq_pos, hpq, hp_fn⟩ := planar_higher_holder_exponents hn hm
    have hp_pos := hp_fn h21
    refine ⟨C, hC_pos, fun {P U} hU {u p} hsol {T} hT hsub ↦ ?_⟩
    have hm_pos : (0 : ℝ) < m := by positivity
    have hden_nm : 1 < (m : ℝ) * ((n : ℝ) + 1) := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have hPn1 := continuousOn_planarNormP hU hsol (n + 1) zero_lt_one (by norm_cast; omega) hsub
    have hP21 := continuousOn_planarNormP hU hsol 2 zero_lt_one (by norm_num) hsub
    have hPnm := continuousOn_planarNormP hU hsol n hm_pos hden_nm hsub
    have hmono := timeAvg_mono hT (hPnm.intervalIntegrable_of_Icc (μ := volume) hT.le)
      ((((hPn1.rpow_const fun _ _ ↦ Or.inr hp_pos.le).fun_mul
        (hP21.rpow_const fun _ _ ↦ Or.inr hq_pos.le)).const_mul C).intervalIntegrable_of_Icc
          (μ := volume) hT.le) fun t ht ↦
        (hC (u t) (hsol.u_periodic t (hsub ht))
          ((hsol.u_spatial_smooth t (hsub ht)).of_le (by simp))).trans_eq (by ring)
    rw [timeAvg_const_mul] at hmono
    exact (hmono.trans (mul_le_mul_of_nonneg_left (timeAvg_mul_rpow_le hT hp_pos hq_pos hpq hPn1
      hP21 (fun _ _ ↦ planarNormP_nonneg (n + 1) 1 _) (fun _ _ ↦ planarNormP_nonneg 2 1 _))
      hC_pos.le)).trans_eq (by ring)

private lemma timeAvg_planarNormP_higher_step {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hne : ¬ (n = 2 ∧ m = 1)) (Q : DimensionlessITT → Prop)
    {M₁ M₂ : DimensionlessITT → ℝ} (hM₁ : ∀ P, 0 < M₁ P) (hM₂ : ∀ P, 0 < M₂ P)
    {e₁ S₁ e₂ S₂ : ℝ} (he₁ : 0 < e₁) (hS₁ : 0 < S₁) (he₂ : 0 < e₂) (hS₂ : 0 < S₂)
    (h1 : ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U → Q P →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
          timeAvg T (fun t ↦ planarNormP (n + 1) 1 (u t)) ≤ M₁ P + K * (T ^ (-e₁) + T ^ (-S₁)))
    (h2 : ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U → Q P →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
          timeAvg T (fun t ↦ planarNormP 2 1 (u t)) ≤ M₂ P + K * (T ^ (-e₂) + T ^ (-S₂))) :
    let a : ℝ := ((m : ℝ) * (n - 1) - 1) / (m * (n - 1))
    let α := scalingExponent n m 2
    let p : ℝ := a * (n + 1) * α; let q : ℝ := 2 * (1 - a) * α
    ∃ C > 0, ∃ e > (0 : ℝ), ∃ S : ℝ, 1 ≤ S ∧ ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U → Q P →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p' : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p' → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
          timeAvg T (fun t ↦ planarNormP n m (u t)) ≤
            C * M₁ P ^ p * M₂ P ^ q + K * (T ^ (-e) + T ^ (-S)) := by
  intro a α p q
  obtain ⟨C₀, hC₀_pos, hmul⟩ := exists_timeAvg_planarNormP_higher_le_mul hn hm
  obtain ⟨_, _, _, hq_pos, hpq, hp_fn⟩ := planar_higher_holder_exponents hn hm
  have hp_pos : 0 < p := hp_fn hne
  have hp1 : p ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  refine ⟨C₀, hC₀_pos, min (min (p * e₁) (p * S₁)) (min (q * e₂) (q * S₂)), by positivity,
    max 1 (max (p * e₁) (p * S₁) + max (q * e₂) (q * S₂)), le_max_left _ _,
    fun {P U} hU hQ {u p'} hsol ↦ ?_⟩
  obtain ⟨K₁, hK₁, hbd₁⟩ := h1 hU hQ hsol
  obtain ⟨K₂, hK₂, hbd₂⟩ := h2 hU hQ hsol
  refine ⟨C₀ * (4 * (M₁ P ^ p * K₂ ^ q + K₁ ^ p * M₂ P ^ q + K₁ ^ p * K₂ ^ q)),
    by have := hM₁ P; have := hM₂ P; positivity, fun {T} hT hsub ↦ ?_⟩
  have hX₁ := timeAvg_nonneg hT fun t _ ↦ planarNormP_nonneg (n + 1) 1 (u t)
  have hX₂ := timeAvg_nonneg hT fun t _ ↦ planarNormP_nonneg 2 1 (u t)
  have htr := mul_rpow_two_transient_le hX₁ hX₂ (hM₁ P).le (hM₂ P).le hK₁ hK₂ hT
    hp_pos hp1 hq_pos hq1 he₁ hS₁ he₂ hS₂ (hbd₁ hT hsub) (hbd₂ hT hsub)
  calc timeAvg T (fun t ↦ planarNormP n m (u t))
      ≤ C₀ * (timeAvg T fun t ↦ planarNormP (n + 1) 1 (u t)) ^ p *
          (timeAvg T fun t ↦ planarNormP 2 1 (u t)) ^ q := hmul hU hsol hT hsub
    _ = C₀ * ((timeAvg T fun t ↦ planarNormP (n + 1) 1 (u t)) ^ p *
          (timeAvg T fun t ↦ planarNormP 2 1 (u t)) ^ q) := mul_assoc _ _ _
    _ ≤ C₀ * (M₁ P ^ p * M₂ P ^ q +
          4 * (M₁ P ^ p * K₂ ^ q + K₁ ^ p * M₂ P ^ q + K₁ ^ p * K₂ ^ q) *
            (T ^ (-min (min (p * e₁) (p * S₁)) (min (q * e₂) (q * S₂))) +
              T ^ (-max 1 (max (p * e₁) (p * S₁) + max (q * e₂) (q * S₂))))) :=
        mul_le_mul_of_nonneg_left htr hC₀_pos.le
    _ = _ := by ring

private lemma timeAvg_planarNormP_two_one_transient_sharp {P : DimensionlessITT} {U : Set ℝ}
    (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hsol : IsPeriodicITTSolutionOn 2 P U u p) :
    ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
      timeAvg T (fun t ↦ planarNormP 2 1 (u t)) ≤
        P.α₀ * P.Re_ν * Real.sqrt P.activityParam + K * (T ^ (-(1 / 2 : ℝ)) + T ^ (-1 : ℝ)) := by
  let K₀ := P.α₀ * P.Re_ν ^ 2 * sobolevH 0 (u 0) + P.Re_ν * sobolevH 1 (u 0) / 2
  have hK₀ : 0 ≤ K₀ := by
    have := P.α₀_pos; have := P.Re_ν_pos; have := sobolevH_nonneg 0 (u 0)
    have := sobolevH_nonneg 1 (u 0); positivity
  refine ⟨Real.sqrt K₀, Real.sqrt_nonneg _, fun {T} hT hsub ↦ ?_⟩
  have h2 := hsol.timeAvg_planarNormP_two_one_le_sharp hU hT hsub
  have htr : Real.sqrt (K₀ / T) ≤ Real.sqrt K₀ * (T ^ (-(1 / 2 : ℝ)) + T ^ (-1 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow hK₀ hT.le, div_eq_mul_inv, ← Real.rpow_neg hT.le,
      ← Real.sqrt_eq_rpow]
    linarith [mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hT.le (-1)) :
      T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) + T ^ (-1 : ℝ)) (Real.sqrt_nonneg K₀)]
  linarith

private lemma timeAvg_planarNormP_two_one_transient_of_one_le {P : DimensionlessITT} {U : Set ℝ}
    (hU : IsOpen U) (hRe : 1 ≤ P.α₀ * P.Re_ν)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hsol : IsPeriodicITTSolutionOn 2 P U u p) :
    ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
      timeAvg T (fun t ↦ planarNormP 2 1 (u t)) ≤
        P.α₀ * (P.α₀ * P.activityParam * P.Re_ν ^ 3) ^ (1 / 2 : ℝ) +
          K * (T ^ (-(1 / 2 : ℝ)) + T ^ (-1 : ℝ)) := by
  obtain ⟨K, hK, hbd⟩ := timeAvg_planarNormP_two_one_transient_sharp hU hsol
  refine ⟨K, hK, fun {T} hT hsub ↦ ?_⟩
  have hα := P.α₀_pos; have hν := P.Re_ν_pos; have hA := P.activityParam_pos
  have hpow : P.α₀ * P.Re_ν ≤ (P.α₀ * P.Re_ν) ^ (3 / 2 : ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hRe (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have heq : Real.sqrt P.activityParam * (P.α₀ * P.Re_ν) ^ (3 / 2 : ℝ) =
      P.α₀ * (P.α₀ * P.activityParam * P.Re_ν ^ 3) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (mul_pos hα hA).le (pow_nonneg hν.le 3),
      Real.mul_rpow hα.le hA.le, ← Real.rpow_natCast P.Re_ν 3, ← Real.rpow_mul hν.le,
      Real.mul_rpow hα.le hν.le,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hα, Real.rpow_one,
      show (↑(3 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
    ring
  have hle := mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg P.activityParam)
  rw [heq] at hle
  linarith [hbd hT hsub]

/-- Finite-horizon dominant-parameters `P_{n,m}` bound (`n \ge 2`, `m \ge 1`) under
`1 \le \alpha_0 \mathrm{Re}_\nu` and `\mathrm{Re}_\beta \le \mathrm{Re}_\nu`. -/
theorem exists_timeAvg_planarNormP_higher_le_of_dominant {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ C > 0, ∃ e > (0 : ℝ), ∃ S : ℝ, 1 ≤ S ∧ ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      1 ≤ P.α₀ * P.Re_ν → P.Re_β ≤ P.Re_ν →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
          timeAvg T (fun t ↦ planarNormP n m (u t)) ≤
            C * P.α₀ ^ (2 * (m : ℝ) / (m * (n + 1) - 1)) *
              (P.α₀ * P.activityParam * P.Re_ν ^ 3) ^ (((m : ℝ) * n - 1) / (m * (n + 1) - 1)) +
              K * (T ^ (-e) + T ^ (-S)) := by
  by_cases h21 : n = 2 ∧ m = 1
  · rcases h21 with ⟨rfl, rfl⟩
    simp only [Nat.cast_one]
    refine ⟨1, zero_lt_one, 1 / 2, by norm_num, 1, le_rfl, fun {P U} hU hRe _ {u p} hsol ↦ ?_⟩
    obtain ⟨K, hK, hbd⟩ := timeAvg_planarNormP_two_one_transient_of_one_le hU hRe hsol
    refine ⟨K, hK, fun {T} hT hsub ↦ (hbd hT hsub).trans_eq ?_⟩
    norm_num
  · obtain ⟨C₁, hC₁_pos, e₁, he₁, S₁, hS₁, hbd₁⟩ :=
      exists_timeAvg_planarNormP_one_succ_le_of_dominant (by omega : 2 ≤ n + 1)
    let Q := fun P : DimensionlessITT ↦ 1 ≤ P.α₀ * P.Re_ν ∧ P.Re_β ≤ P.Re_ν
    let M₁ : DimensionlessITT → ℝ := fun P ↦ C₁ * P.α₀ ^ (2 / ((n : ℝ) + 1)) *
      (P.α₀ * P.activityParam * P.Re_ν ^ 3) ^ ((n : ℝ) / ((n : ℝ) + 1))
    let M₂ : DimensionlessITT → ℝ := fun P ↦
      P.α₀ * (P.α₀ * P.activityParam * P.Re_ν ^ 3) ^ (1 / 2 : ℝ)
    have hM₁ : ∀ P, 0 < M₁ P := fun P ↦ by
      have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos; dsimp [M₁]; positivity
    have hM₂ : ∀ P, 0 < M₂ P := fun P ↦ by
      have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos; dsimp [M₂]; positivity
    have h1 : ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U → Q P →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
          {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
          IsPeriodicITTSolutionOn 2 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
            timeAvg T (fun t ↦ planarNormP (n + 1) 1 (u t)) ≤
              M₁ P + K * (T ^ (-e₁) + T ^ (-S₁)) := fun {P U} hU hQ {u p} hsol ↦ by
      obtain ⟨K, hK, hbd⟩ := hbd₁ hU hQ.1 hQ.2 hsol
      refine ⟨K, hK, fun {T} hT hsub ↦ (hbd hT hsub).trans_eq ?_⟩
      have hα := P.α₀_pos; have hA := P.activityParam_pos; have hν := P.Re_ν_pos
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      dsimp [M₁]
      rw [Real.mul_rpow (mul_pos hα hA).le (pow_nonneg hν.le 3), Real.mul_rpow hα.le hA.le,
        ← Real.rpow_natCast P.Re_ν 3, ← Real.rpow_mul hν.le]
      have eα : P.α₀ ^ (2 / ((n : ℝ) + 1)) * P.α₀ ^ ((n : ℝ) / ((n : ℝ) + 1)) =
          P.α₀ ^ ((((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hα]; congr 1; push_cast; field_simp; ring
      have eA : P.activityParam ^ ((n : ℝ) / ((n : ℝ) + 1)) =
          P.activityParam ^ ((((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) := by
        congr 1; push_cast; ring
      have eν : P.Re_ν ^ (((3 : ℕ) : ℝ) * ((n : ℝ) / ((n : ℝ) + 1))) =
          P.Re_ν ^ (3 * (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) := by
        congr 1; push_cast; ring
      calc C₁ * P.α₀ ^ ((((n + 1 : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) *
            P.activityParam ^ ((((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) *
            P.Re_ν ^ (3 * (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) +
            K * (T ^ (-e₁) + T ^ (-S₁))
          = C₁ * (P.α₀ ^ (2 / ((n : ℝ) + 1)) * P.α₀ ^ ((n : ℝ) / ((n : ℝ) + 1))) *
            P.activityParam ^ ((n : ℝ) / ((n : ℝ) + 1)) *
            P.Re_ν ^ (((3 : ℕ) : ℝ) * ((n : ℝ) / ((n : ℝ) + 1))) +
            K * (T ^ (-e₁) + T ^ (-S₁)) := by rw [eα, eA, eν]
        _ = _ := by ring
    obtain ⟨C, hC_pos, e, he, S, hS, hstep⟩ := timeAvg_planarNormP_higher_step hn hm h21 Q
      hM₁ hM₂ he₁ (zero_lt_one.trans_le hS₁) (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
      h1 (fun {P U} hU hQ {u p} hsol ↦ timeAvg_planarNormP_two_one_transient_of_one_le hU hQ.1 hsol)
    let a : ℝ := ((m : ℝ) * (n - 1) - 1) / (m * (n - 1))
    let α := scalingExponent n m 2
    let p : ℝ := a * (n + 1) * α; let q : ℝ := 2 * (1 - a) * α
    refine ⟨C * C₁ ^ p, by positivity, e, he, S, hS, fun {P U} hU hRe hβν {u p'} hsol ↦ ?_⟩
    obtain ⟨K, hK, hbd⟩ := hstep hU ⟨hRe, hβν⟩ hsol
    refine ⟨K, hK, fun {T} hT hsub ↦ (hbd hT hsub).trans_eq ?_⟩
    have hα := P.α₀_pos; have hA := P.activityParam_pos; have hν := P.Re_ν_pos
    have hgrp : 0 < P.α₀ * P.activityParam * P.Re_ν ^ 3 := by positivity
    have hm_pos : (0 : ℝ) < m := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hden_pos : (0 : ℝ) < m * (n + 1) - 1 := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have eα : P.α₀ ^ (2 / ((n : ℝ) + 1) * p) * P.α₀ ^ q =
        P.α₀ ^ (2 * (m : ℝ) / (m * (n + 1) - 1)) := by
      rw [← Real.rpow_add hα]; congr 1
      dsimp [p, q, a, α]; rw [scalingExponent_two]; field_simp; ring
    have egrp : (P.α₀ * P.activityParam * P.Re_ν ^ 3) ^ ((n : ℝ) / ((n : ℝ) + 1) * p) *
        (P.α₀ * P.activityParam * P.Re_ν ^ 3) ^ (1 / 2 * q) =
        (P.α₀ * P.activityParam * P.Re_ν ^ 3) ^ (((m : ℝ) * n - 1) / (m * (n + 1) - 1)) := by
      rw [← Real.rpow_add hgrp]; congr 1
      dsimp [p, q, a, α]; rw [scalingExponent_two]; field_simp; ring
    dsimp [M₁, M₂]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC₁_pos.le (by positivity),
      Real.mul_rpow hα.le (by positivity), ← Real.rpow_mul hα.le, ← Real.rpow_mul hgrp.le,
      ← Real.rpow_mul hgrp.le]
    calc C * (C₁ ^ p * P.α₀ ^ (2 / ((n : ℝ) + 1) * p) *
            (P.α₀ * P.activityParam * P.Re_ν ^ 3) ^ ((n : ℝ) / ((n : ℝ) + 1) * p)) *
          (P.α₀ ^ q * (P.α₀ * P.activityParam * P.Re_ν ^ 3) ^ (1 / 2 * q)) +
          K * (T ^ (-e) + T ^ (-S))
        = (C * C₁ ^ p) * (P.α₀ ^ (2 / ((n : ℝ) + 1) * p) * P.α₀ ^ q) *
          ((P.α₀ * P.activityParam * P.Re_ν ^ 3) ^ ((n : ℝ) / ((n : ℝ) + 1) * p) *
            (P.α₀ * P.activityParam * P.Re_ν ^ 3) ^ (1 / 2 * q)) +
          K * (T ^ (-e) + T ^ (-S)) := by ring
      _ = _ := by rw [eα, egrp]

private lemma tendsto_timeAvg_planarNormP_higher_zero_of_lt {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hsol : IsPeriodicITTSolutionOn 2 P U u p)
    (hsub : Set.Ici (0 : ℝ) ⊆ U) (hlt : P.α₀ * P.Re_ν < (2 * Real.pi) ^ 2) :
    Tendsto (fun T ↦ timeAvg T (fun t ↦ planarNormP n m (u t))) atTop (𝓝 0) := by
  let Ksub := P.Re_ν * sobolevH 1 (u 0) / (2 * (1 - P.α₀ * P.Re_ν / (2 * Real.pi) ^ 2))
  have hK_lim : Tendsto (fun T : ℝ ↦ Real.sqrt (Ksub / T)) atTop (𝓝 0) :=
    tendsto_sqrt_div_atTop_zero Ksub
  by_cases h21 : n = 2 ∧ m = 1
  · rcases h21 with ⟨rfl, rfl⟩
    simp only [Nat.cast_one]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK_lim
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
        timeAvg_nonneg hT fun _ _ ↦ planarNormP_nonneg 2 1 _)
      ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦
        (hsol.timeAvg_planarNormP_two_one_le_subcrit hU hT (fun _ hτ ↦ hsub hτ.1) hlt).trans_eq
          (by dsimp [Ksub]; rw [div_div]))
  · obtain ⟨C, hC_pos, hmul⟩ := exists_timeAvg_planarNormP_higher_le_mul hn hm
    obtain ⟨M₁, hM₁, e₁, he₁, S₁, hS₁, hbd₁⟩ :=
      exists_timeAvg_planarNormP_one_succ_le (by omega : 2 ≤ n + 1)
    obtain ⟨K₁, _, hK₁⟩ := hbd₁ hU hsol
    obtain ⟨_, _, _, hq_pos, _, _⟩ := planar_higher_holder_exponents hn hm
    let p_e : ℝ := (((m : ℝ) * (n - 1) - 1) / (m * (n - 1))) * (n + 1) * scalingExponent n m 2
    let q_e : ℝ := 2 * (1 - ((m : ℝ) * (n - 1) - 1) / (m * (n - 1))) * scalingExponent n m 2
    let B : ℝ → ℝ := fun T ↦
      C * (M₁ P + K₁ * (T ^ (-e₁) + T ^ (-S₁))) ^ p_e * Real.sqrt (Ksub / T) ^ q_e
    have hB1 : Tendsto (fun T : ℝ ↦ M₁ P + K₁ * (T ^ (-e₁) + T ^ (-S₁))) atTop (𝓝 (M₁ P)) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add
        (((tendsto_rpow_neg_atTop he₁).add
          (tendsto_rpow_neg_atTop (zero_lt_one.trans_le hS₁))).const_mul K₁)
    have hB1p : Tendsto (fun T : ℝ ↦ (M₁ P + K₁ * (T ^ (-e₁) + T ^ (-S₁))) ^ p_e)
        atTop (𝓝 (M₁ P ^ p_e)) :=
      ((Real.continuousAt_rpow_const (M₁ P) p_e (Or.inl (hM₁ P).ne')).tendsto).comp hB1
    have hB2q : Tendsto (fun T : ℝ ↦ Real.sqrt (Ksub / T) ^ q_e) atTop (𝓝 0) :=
      tendsto_sqrt_div_rpow_zero Ksub hq_pos
    have hB_lim : Tendsto B atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_const_nhds (x := C)).mul hB1p).mul hB2q
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_lim
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
        timeAvg_nonneg hT fun _ _ ↦ planarNormP_nonneg n m _)
      ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    have hp0 : 0 ≤ p_e := by
      obtain ⟨ha0, _, hα, _, _, _⟩ := planar_higher_holder_exponents hn hm
      dsimp [p_e]; positivity
    have hIcc : Set.Icc 0 T ⊆ U := fun _ hτ ↦ hsub hτ.1
    have h1 : timeAvg T (fun t ↦ planarNormP (n + 1) 1 (u t)) ^ p_e ≤
        (M₁ P + K₁ * (T ^ (-e₁) + T ^ (-S₁))) ^ p_e :=
      Real.rpow_le_rpow (timeAvg_nonneg hT fun _ _ ↦ planarNormP_nonneg (n + 1) 1 _)
        (hK₁ hT hIcc) hp0
    have h2' : timeAvg T (fun t ↦ planarNormP 2 1 (u t)) ≤ Real.sqrt (Ksub / T) :=
      (hsol.timeAvg_planarNormP_two_one_le_subcrit hU hT hIcc hlt).trans_eq
        (by dsimp [Ksub]; rw [div_div])
    have h2 : timeAvg T (fun t ↦ planarNormP 2 1 (u t)) ^ q_e ≤ Real.sqrt (Ksub / T) ^ q_e :=
      Real.rpow_le_rpow (timeAvg_nonneg hT fun _ _ ↦ planarNormP_nonneg 2 1 _)
        h2' hq_pos.le
    exact (hmul hU hsol hT hIcc).trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 hC_pos.le)
      h2 (Real.rpow_nonneg (timeAvg_nonneg hT fun _ _ ↦ planarNormP_nonneg 2 1 _) _)
      (mul_nonneg hC_pos.le (Real.rpow_nonneg (add_nonneg (hM₁ P).le (by positivity)) _)))

/-- Subcritical zero asymptotic limit for `\langle P_{n,m} \rangle_T` (`n \ge 2`, `m \ge 1`) when
`\alpha_0 \mathrm{Re}_\nu < (2\pi)^2`. -/
theorem exists_limsup_timeAvg_planarNormP_higher_eq_zero_of_lt {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) (hsub : Set.Ici (0 : ℝ) ⊆ U)
    (hlt : P.α₀ * P.Re_ν < (2 * Real.pi) ^ 2) :
    Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP n m (u t))) Filter.atTop = 0 :=
  (tendsto_timeAvg_planarNormP_higher_zero_of_lt hn hm hU hsol hsub hlt).limsup_eq

/-- Asymptotic `P_{n,m}` bound (`n \ge 2`, `m \ge 1`)
assuming only `\mathrm{Re}_\beta \le \mathrm{Re}_\nu`. -/
theorem exists_limsup_timeAvg_planarNormP_higher_le_of_dominant {n m : ℕ}
    (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U → P.Re_β ≤ P.Re_ν →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → Set.Ici (0 : ℝ) ⊆ U →
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP n m (u t))) Filter.atTop ≤
            C * P.α₀ ^ (2 * (m : ℝ) / (m * (n + 1) - 1)) *
              (P.α₀ * P.activityParam * P.Re_ν ^ 3) ^
                (((m : ℝ) * n - 1) / (m * (n + 1) - 1)) := by
  obtain ⟨C, hC_pos, e, he, S, hS, hbd⟩ := exists_timeAvg_planarNormP_higher_le_of_dominant hn hm
  refine ⟨C, hC_pos, fun {P U} hU hβν {u p} hsol hsub ↦ ?_⟩
  rcases lt_or_ge (P.α₀ * P.Re_ν) ((2 * Real.pi) ^ 2) with hlt | hge
  · rw [exists_limsup_timeAvg_planarNormP_higher_eq_zero_of_lt hn hm hU hsol hsub hlt]
    have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos; positivity
  · obtain ⟨K, _, hK⟩ := hbd hU (by nlinarith [Real.two_le_pi]) hβν hsol
    exact limsup_timeAvg_rpow_transient
      (fun hT ↦ timeAvg_nonneg hT fun _ _ ↦ planarNormP_nonneg n m _)
      he (zero_lt_one.trans_le hS) fun hT ↦ hK hT fun _ hτ ↦ hsub hτ.1

/-- Unconditional finite-horizon `P_{n,m}` bound (`n \ge 2`, `m \ge 1`) valid for all `P`. -/
theorem exists_timeAvg_planarNormP_higher_le {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ M : DimensionlessITT → ℝ, (∀ P, 0 < M P) ∧ ∃ e > (0 : ℝ), ∃ S : ℝ, 1 ≤ S ∧
      ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
          {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
          IsPeriodicITTSolutionOn 2 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
            timeAvg T (fun t ↦ planarNormP n m (u t)) ≤ M P + K * (T ^ (-e) + T ^ (-S)) := by
  by_cases h21 : n = 2 ∧ m = 1
  · rcases h21 with ⟨rfl, rfl⟩
    simp only [Nat.cast_one]
    refine ⟨fun P ↦ P.α₀ * P.Re_ν * Real.sqrt P.activityParam,
      fun P ↦ mul_pos (mul_pos P.α₀_pos P.Re_ν_pos) (Real.sqrt_pos.mpr P.activityParam_pos),
      1 / 2, by norm_num, 1, le_rfl, fun {P U} hU {u p} hsol ↦
        timeAvg_planarNormP_two_one_transient_sharp hU hsol⟩
  · obtain ⟨M₁, hM₁, e₁, he₁, S₁, hS₁, hbd₁⟩ :=
      exists_timeAvg_planarNormP_one_succ_le (by omega : 2 ≤ n + 1)
    let M₂ : DimensionlessITT → ℝ := fun P ↦ P.α₀ * P.Re_ν * Real.sqrt P.activityParam
    have hM₂ : ∀ P, 0 < M₂ P := fun P ↦ by
      have := P.α₀_pos; have := P.Re_ν_pos; have := P.activityParam_pos; dsimp [M₂]; positivity
    obtain ⟨C, hC_pos, e, he, S, hS, hstep⟩ := timeAvg_planarNormP_higher_step hn hm h21
      (fun _ ↦ True) hM₁ hM₂ he₁ (zero_lt_one.trans_le hS₁) (by norm_num : (0 : ℝ) < 1 / 2)
      zero_lt_one (fun {P U} hU _ {u p} hsol ↦ hbd₁ hU hsol)
      (fun {P U} hU _ {u p} hsol ↦ timeAvg_planarNormP_two_one_transient_sharp hU hsol)
    refine ⟨_, fun P ↦ mul_pos (mul_pos hC_pos (Real.rpow_pos_of_pos (hM₁ P) _))
      (Real.rpow_pos_of_pos (hM₂ P) _), e, he, S, hS,
      fun {P U} hU {u p} hsol ↦ hstep hU trivial hsol⟩

/-- Unconditional asymptotic `P_{n,m}` bound (`n \ge 2`, `m \ge 1`) valid for all `P`. -/
theorem exists_limsup_timeAvg_planarNormP_higher_le {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ M : DimensionlessITT → ℝ, (∀ P, 0 < M P) ∧
      ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
          {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
          IsPeriodicITTSolutionOn 2 P U u p → Set.Ici (0 : ℝ) ⊆ U →
            Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP n m (u t)))
              Filter.atTop ≤ M P := by
  obtain ⟨M, hM, e, he, S, hS, hbd⟩ := exists_timeAvg_planarNormP_higher_le hn hm
  refine ⟨M, hM, fun {P U} hU {u p} hsol hsub ↦ ?_⟩
  obtain ⟨K, _, hK⟩ := hbd hU hsol
  exact limsup_timeAvg_rpow_transient
    (fun hT ↦ timeAvg_nonneg hT fun _ _ ↦ planarNormP_nonneg n m _)
    he (zero_lt_one.trans_le hS) fun hT ↦ hK hT fun _ hτ ↦ hsub hτ.1

/-! ### 5. Two-Dimensional Inverse Length-Scale Hierarchy -/

private lemma limsup_invLengthScale_two_of_tendsto {n : ℕ} {P : DimensionlessITT} {U : Set ℝ}
    (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hsol : IsPeriodicITTSolutionOn 2 P U u p)
    (hsub : Set.Ici (0 : ℝ) ⊆ U) {m : ℝ} (hm : 0 < m) (hden : 1 < m * ((n : ℝ) + 1))
    {B : ℝ → ℝ} {L : ℝ}
    (hB : ∀ {T : ℝ}, 0 < T → timeAvg T (fun t ↦ planarNormP n m (u t)) ≤ B T)
    (hlim : Tendsto B atTop (𝓝 L)) :
    Filter.limsup (fun T ↦ timeAvg T (fun t ↦ invLengthScale 1 P.Re_ν⁻¹ n m (u t)))
      Filter.atTop ≤
      P.Re_ν ^ (1 / ((n : ℝ) + 1)) * L ^ (1 / (2 * ((n : ℝ) + 1) * scalingExponent n m 2)) := by
  have hden2 : ((2 : ℕ) : ℝ) < 2 * m * ((n : ℝ) + 1) := by push_cast; linarith
  let r : ℝ := 1 / (2 * ((n : ℝ) + 1) * scalingExponent n m 2)
  have hr_pos : 0 < r := one_div_pos.mpr (mul_pos (by positivity) (scalingExponent_pos hm hden2))
  have hB_lim : Tendsto (fun T ↦ P.Re_ν ^ (1 / ((n : ℝ) + 1)) * B T ^ r)
      atTop (𝓝 (P.Re_ν ^ (1 / ((n : ℝ) + 1)) * L ^ r)) :=
    ((Real.continuousAt_rpow_const L r (Or.inr hr_pos.le)).tendsto.comp hlim).const_mul _
  refine limsup_timeAvg_le_of_tendsto (fun hT ↦ timeAvg_nonneg hT fun _ _ ↦ by
    rw [invLengthScale_apply]
    exact mul_nonneg (inv_nonneg.mpr zero_le_one)
      (Real.rpow_nonneg (dimlessNormF_nonneg zero_le_one (inv_nonneg.mpr P.Re_ν_pos.le) _ _ _) _))
    (fun {T} hT ↦ ?_) hB_lim
  have hinv := timeAvg_invLengthScale_two_le (inv_pos.mpr P.Re_ν_pos) hT hm hden
    (continuousOn_unitLpNorm_iteratedGradHSNorm hU hsol hm (fun _ hτ ↦ hsub hτ.1) n)
  rw [inv_inv] at hinv
  exact hinv.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (timeAvg_nonneg hT fun _ _ ↦ planarNormP_nonneg n m _) (hB hT) hr_pos.le)
    (Real.rpow_nonneg P.Re_ν_pos.le _))

/-- Asymptotic 2D inverse length-scale bound at `n = 1`, `m \ge 1`:
`\limsup_{T \to \infty} \langle \ell_{1,m,2}^{-1} \rangle_T \le
C \mathrm{Re}_\nu^{(4m-1)/(4m)} \alpha_0^{(2m-1)/(4m)} \mathcal{A}_0^{1/4}`. -/
theorem exists_limsup_timeAvg_invLengthScale_two_one_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → Set.Ici (0 : ℝ) ⊆ U →
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦ invLengthScale 1 P.Re_ν⁻¹ 1 m (u t)))
            Filter.atTop ≤
            C * P.Re_ν ^ ((4 * (m : ℝ) - 1) / (4 * m)) * P.α₀ ^ ((2 * (m : ℝ) - 1) / (4 * m)) *
              P.activityParam ^ (1 / 4 : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_timeAvg_planarNormP_one_le hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hden : 1 < (m : ℝ) * (((1 : ℕ) : ℝ) + 1) := by norm_num; linarith
  let r : ℝ := 1 / (2 * (((1 : ℕ) : ℝ) + 1) * scalingExponent 1 m 2)
  have hr_eq : r = (2 * (m : ℝ) - 1) / (4 * m) := by
    dsimp [r]; rw [scalingExponent_two]; push_cast; field_simp; ring
  refine ⟨C₀ ^ ((2 * (m : ℝ) - 1) / (4 * m)), Real.rpow_pos_of_pos hC₀_pos _,
    fun {P U} hU {u p} hsol hsub ↦ ?_⟩
  have hα := P.α₀_pos; have hν := P.Re_ν_pos; have hA := P.activityParam_pos
  let K₀ := P.α₀ * P.Re_ν ^ 2 * sobolevH 0 (u 0) + P.Re_ν * sobolevH 1 (u 0) / 2
  let K₁ := P.Re_ν * sobolevH 0 (u 0)
  let B : ℝ → ℝ := fun T ↦
    C₀ * (P.α₀ * P.Re_ν * Real.sqrt P.activityParam + Real.sqrt (K₀ / T)) ^
        (2 * ((m : ℝ) - 1) / (2 * m - 1)) *
      (P.α₀ * P.activityParam * P.Re_ν + K₁ / T) ^ (1 / (2 * (m : ℝ) - 1))
  let L : ℝ := C₀ * (P.α₀ * P.Re_ν) * P.activityParam ^ ((m : ℝ) / (2 * m - 1))
  have hL_eq : C₀ * (P.α₀ * P.Re_ν * Real.sqrt P.activityParam) ^
        (2 * ((m : ℝ) - 1) / (2 * m - 1)) *
      (P.α₀ * P.activityParam * P.Re_ν) ^ (1 / (2 * (m : ℝ) - 1)) = L := by
    have h2m1 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
    rw [Real.mul_rpow (mul_pos hα hν).le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hA.le, show P.α₀ * P.activityParam * P.Re_ν =
        (P.α₀ * P.Re_ν) * P.activityParam by ring,
      Real.mul_rpow (mul_pos hα hν).le hA.le]
    calc _ = C₀ * ((P.α₀ * P.Re_ν) ^ (2 * ((m : ℝ) - 1) / (2 * m - 1)) *
          (P.α₀ * P.Re_ν) ^ (1 / (2 * (m : ℝ) - 1))) *
        (P.activityParam ^ (1 / 2 * (2 * ((m : ℝ) - 1) / (2 * m - 1))) *
          P.activityParam ^ (1 / (2 * (m : ℝ) - 1))) := by ring
      _ = L := by
          rw [← Real.rpow_add (mul_pos hα hν), ← Real.rpow_add hA,
            show 2 * ((m : ℝ) - 1) / (2 * m - 1) + 1 / (2 * m - 1) = 1 by field_simp; ring,
            Real.rpow_one]
          dsimp [L]; congr 2; field_simp; ring
  have hlimB : Tendsto B atTop (𝓝 L) := by
    rw [← hL_eq]
    exact ((tendsto_const_nhds (x := C₀)).mul (tendsto_add_rpow_atTop (by positivity)
      (tendsto_sqrt_div_atTop_zero K₀))).mul (tendsto_add_rpow_atTop (by positivity)
        (tendsto_div_atTop_zero K₁))
  refine (limsup_invLengthScale_two_of_tendsto hU hsol hsub hm_pos hden
    (fun {T} hT ↦ hC₀ hU hsol hT (fun _ hτ ↦ hsub hτ.1)) hlimB).trans_eq ?_
  dsimp [L]
  change P.Re_ν ^ (1 / (((1 : ℕ) : ℝ) + 1)) *
      (C₀ * (P.α₀ * P.Re_ν) * P.activityParam ^ ((m : ℝ) / (2 * m - 1))) ^ r = _
  rw [hr_eq, Real.mul_rpow (by positivity) (Real.rpow_nonneg hA.le _),
    Real.mul_rpow hC₀_pos.le (mul_pos hα hν).le, Real.mul_rpow hα.le hν.le,
    ← Real.rpow_mul hA.le]
  have h2m1 : 0 < 2 * (m : ℝ) - 1 := by linarith
  have eν : P.Re_ν ^ (1 / (((1 : ℕ) : ℝ) + 1)) * P.Re_ν ^ ((2 * (m : ℝ) - 1) / (4 * m)) =
      P.Re_ν ^ ((4 * (m : ℝ) - 1) / (4 * m)) := by
    rw [← Real.rpow_add hν]; congr 1; push_cast; field_simp; ring
  have eA : P.activityParam ^ ((m : ℝ) / (2 * m - 1) * ((2 * (m : ℝ) - 1) / (4 * m))) =
      P.activityParam ^ (1 / 4 : ℝ) := by
    congr 1; rw [div_mul_div_cancel₀ h2m1.ne', div_eq_div_iff (by positivity) (by norm_num)]; ring
  calc _ = C₀ ^ ((2 * (m : ℝ) - 1) / (4 * m)) *
        (P.Re_ν ^ (1 / (((1 : ℕ) : ℝ) + 1)) * P.Re_ν ^ ((2 * (m : ℝ) - 1) / (4 * m))) *
        P.α₀ ^ ((2 * (m : ℝ) - 1) / (4 * m)) *
        P.activityParam ^ ((m : ℝ) / (2 * m - 1) * ((2 * (m : ℝ) - 1) / (4 * m))) := by ring
    _ = _ := by rw [eν, eA]

/-- Dominant-parameters 2D inverse length-scale bound for `n \ge 2`, `m \ge 1`
under `\mathrm{Re}_\beta \le \mathrm{Re}_\nu`. -/
theorem exists_limsup_timeAvg_invLengthScale_two_higher_le_of_dominant {n m : ℕ} (hn : 2 ≤ n)
    (hm : 1 ≤ m) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U → P.Re_β ≤ P.Re_ν →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → Set.Ici (0 : ℝ) ⊆ U →
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦ invLengthScale 1 P.Re_ν⁻¹ n m (u t)))
            Filter.atTop ≤
            C * (P.α₀ * P.Re_ν) ^ (1 / ((n : ℝ) + 1)) *
              (P.α₀ * P.activityParam * P.Re_ν ^ 3) ^
                (((m : ℝ) * n - 1) / (2 * m * ((n : ℝ) + 1))) := by
  obtain ⟨C₀, hC₀_pos, e, he, S, hS, hbd⟩ := exists_timeAvg_planarNormP_higher_le_of_dominant hn hm
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 1 < (m : ℝ) * ((n : ℝ) + 1) := by nlinarith
  let r : ℝ := 1 / (2 * ((n : ℝ) + 1) * scalingExponent n m 2)
  have hr_eq : r = (m * ((n : ℝ) + 1) - 1) / (2 * m * ((n : ℝ) + 1)) := by
    have h1 : (0 : ℝ) < m * ((n : ℝ) + 1) - 1 := sub_pos.mpr hden
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [r]; rw [scalingExponent_two]; field_simp
  refine ⟨C₀ ^ r, Real.rpow_pos_of_pos hC₀_pos _, fun {P U} hU hβν {u p} hsol hsub ↦ ?_⟩
  have hα := P.α₀_pos; have hν := P.Re_ν_pos; have hA := P.activityParam_pos
  rcases lt_or_ge (P.α₀ * P.Re_ν) ((2 * Real.pi) ^ 2) with hlt | hge
  · have hlim0 := tendsto_timeAvg_planarNormP_higher_zero_of_lt hn hm hU hsol hsub hlt
    have hr_pos : 0 < r := by rw [hr_eq]; exact div_pos (sub_pos.mpr hden) (by positivity)
    have hls := limsup_invLengthScale_two_of_tendsto hU hsol hsub hm_pos hden
      (fun {T} _ ↦ le_rfl) hlim0
    change Filter.limsup _ Filter.atTop ≤ P.Re_ν ^ (1 / ((n : ℝ) + 1)) * (0 : ℝ) ^ r at hls
    rw [Real.zero_rpow hr_pos.ne', mul_zero] at hls
    exact hls.trans (by positivity)
  · obtain ⟨K, _, hK⟩ := hbd hU (by nlinarith [Real.two_le_pi]) hβν hsol
    let L : ℝ := C₀ * P.α₀ ^ (2 * (m : ℝ) / (m * (n + 1) - 1)) *
      (P.α₀ * P.activityParam * P.Re_ν ^ 3) ^ (((m : ℝ) * n - 1) / (m * (n + 1) - 1))
    have hlimL : Tendsto (fun T : ℝ ↦ L + K * (T ^ (-e) + T ^ (-S))) atTop (𝓝 L) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add
        (((tendsto_rpow_neg_atTop he).add
          (tendsto_rpow_neg_atTop (zero_lt_one.trans_le hS))).const_mul K)
    refine (limsup_invLengthScale_two_of_tendsto hU hsol hsub hm_pos hden
      (fun {T} hT ↦ hK hT fun _ hτ ↦ hsub hτ.1) hlimL).trans_eq ?_
    have hgrp : 0 < P.α₀ * P.activityParam * P.Re_ν ^ 3 := by positivity
    have hden1 : (0 : ℝ) < m * ((n : ℝ) + 1) - 1 := sub_pos.mpr hden
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have eα : 2 * (m : ℝ) / (m * (n + 1) - 1) * r = 1 / ((n : ℝ) + 1) := by
      rw [hr_eq]; field_simp
    have egrp : (((m : ℝ) * n - 1) / (m * (n + 1) - 1)) * r =
        ((m : ℝ) * n - 1) / (2 * m * ((n : ℝ) + 1)) := by
      rw [hr_eq]; field_simp
    dsimp [L]
    change P.Re_ν ^ (1 / ((n : ℝ) + 1)) * (C₀ * P.α₀ ^ (2 * (m : ℝ) / (m * (n + 1) - 1)) *
        (P.α₀ * P.activityParam * P.Re_ν ^ 3) ^ (((m : ℝ) * n - 1) / (m * (n + 1) - 1))) ^ r = _
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hgrp.le _),
      Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg hα.le _), ← Real.rpow_mul hα.le,
      ← Real.rpow_mul hgrp.le, eα, egrp, Real.mul_rpow hα.le hν.le]
    ring

/-- Unconditional asymptotic 2D inverse length-scale bound (`n \ge 2`, `m \ge 1`) valid for all
`P`. -/
theorem exists_limsup_timeAvg_invLengthScale_two_higher_le {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ∃ M : DimensionlessITT → ℝ, (∀ P, 0 < M P) ∧
      ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
          {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
          IsPeriodicITTSolutionOn 2 P U u p → Set.Ici (0 : ℝ) ⊆ U →
            Filter.limsup (fun T ↦ timeAvg T (fun t ↦ invLengthScale 1 P.Re_ν⁻¹ n m (u t)))
              Filter.atTop ≤ M P := by
  obtain ⟨M₀, hM₀, e, he, S, hS, hbd⟩ := exists_timeAvg_planarNormP_higher_le hn hm
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 1 < (m : ℝ) * ((n : ℝ) + 1) := by nlinarith
  let r : ℝ := 1 / (2 * ((n : ℝ) + 1) * scalingExponent n m 2)
  refine ⟨fun P ↦ P.Re_ν ^ (1 / ((n : ℝ) + 1)) * (M₀ P) ^ r,
    fun P ↦ mul_pos (Real.rpow_pos_of_pos P.Re_ν_pos _) (Real.rpow_pos_of_pos (hM₀ P) _),
    fun {P U} hU {u p} hsol hsub ↦ ?_⟩
  obtain ⟨K, _, hK⟩ := hbd hU hsol
  have hlim : Tendsto (fun T : ℝ ↦ M₀ P + K * (T ^ (-e) + T ^ (-S))) atTop (𝓝 (M₀ P)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add
      (((tendsto_rpow_neg_atTop he).add
        (tendsto_rpow_neg_atTop (zero_lt_one.trans_le hS))).const_mul K)
  exact limsup_invLengthScale_two_of_tendsto hU hsol hsub hm_pos hden
    (fun {T} hT ↦ hK hT fun _ hτ ↦ hsub hτ.1) hlim

/-- Asymptotic 2D inverse length-scale bound at `n = 0`, `m > 2`:
`\limsup_{T \to \infty} \langle \ell_{0,m,2}^{-1} \rangle_T \le
C \mathrm{Re}_\nu \sqrt{\mathcal{A}_0} \max((\alpha_0 \mathrm{Re}_\nu)^{(m-2)/(2m)}, 1)`. -/
theorem exists_limsup_timeAvg_invLengthScale_two_zero_le {m : ℝ} (hm : 2 < m) :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → Set.Ici (0 : ℝ) ⊆ U →
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦ invLengthScale 1 P.Re_ν⁻¹ 0 m (u t)))
            Filter.atTop ≤
            C * P.Re_ν * Real.sqrt P.activityParam *
              max ((P.α₀ * P.Re_ν) ^ ((m - 2) / (2 * m))) 1 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_timeAvg_planarNormP_zero_le
  have hm_pos : 0 < m := by linarith
  have hm1 : 0 < m - 1 := by linarith
  have hden : 1 < m * (((0 : ℕ) : ℝ) + 1) := by norm_num; linarith
  let r : ℝ := 1 / (2 * (((0 : ℕ) : ℝ) + 1) * scalingExponent 0 m 2)
  have hr_eq : r = (m - 1) / (2 * m) := by
    dsimp [r]; rw [scalingExponent_two]; push_cast; field_simp; ring
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  refine ⟨(2 * C₀) ^ r, Real.rpow_pos_of_pos (by positivity) _, fun {P U} hU {u p} hsol hsub ↦ ?_⟩
  have hα := P.α₀_pos; have hν := P.Re_ν_pos; have hA := P.activityParam_pos
  let K₀ := P.α₀ * P.Re_ν ^ 2 * sobolevH 0 (u 0) + P.Re_ν * sobolevH 1 (u 0) / 2
  let B : ℝ → ℝ := fun T ↦ C₀ * ((P.α₀ * P.Re_ν * Real.sqrt P.activityParam +
      Real.sqrt (K₀ / T)) ^ (2 * (m - 2) / (3 * (m - 1))) *
      (P.activityParam ^ 2 + sobolevH 0 (u 0) / (P.Re_β * T)) ^ ((m + 1) / (3 * (m - 1))) +
    (P.activityParam ^ 2 + sobolevH 0 (u 0) / (P.Re_β * T)) ^ (m / (2 * (m - 1))))
  let L : ℝ := C₀ * ((P.α₀ * P.Re_ν * Real.sqrt P.activityParam) ^ (2 * (m - 2) / (3 * (m - 1))) *
      (P.activityParam ^ 2) ^ ((m + 1) / (3 * (m - 1))) +
    (P.activityParam ^ 2) ^ (m / (2 * (m - 1))))
  have hlimB : Tendsto B atTop (𝓝 L) := (tendsto_const_nhds (x := C₀)).mul
    ((((tendsto_add_rpow_atTop (by positivity) (tendsto_sqrt_div_atTop_zero K₀)).mul
      (tendsto_l4_init_rpow P (sobolevH 0 (u 0)) _))).add
      (tendsto_l4_init_rpow P (sobolevH 0 (u 0)) _))
  have hL_le : L ≤ 2 * C₀ * P.activityParam ^ (m / (m - 1)) *
      max ((P.α₀ * P.Re_ν) ^ ((m - 2) / (m - 1))) 1 := by
    have hL_eq : L = C₀ * P.activityParam ^ (m / (m - 1)) *
        ((P.α₀ * P.Re_ν) ^ (2 * (m - 2) / (3 * (m - 1))) + 1) := by
      dsimp [L]
      rw [Real.mul_rpow (mul_pos hα hν).le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hA.le, ← Real.rpow_natCast P.activityParam 2, ← Real.rpow_mul hA.le,
        ← Real.rpow_mul hA.le]
      have eA1 : P.activityParam ^ (1 / 2 * (2 * (m - 2) / (3 * (m - 1)))) *
          P.activityParam ^ (((2 : ℕ) : ℝ) * ((m + 1) / (3 * (m - 1)))) =
          P.activityParam ^ (m / (m - 1)) := by
        rw [← Real.rpow_add hA]; congr 1; push_cast; field_simp; ring
      have eA2 : P.activityParam ^ (((2 : ℕ) : ℝ) * (m / (2 * (m - 1)))) =
          P.activityParam ^ (m / (m - 1)) := by congr 1; push_cast; field_simp
      rw [eA2, mul_assoc _ (P.activityParam ^ _), eA1]; ring
    have hexp_le : 2 * (m - 2) / (3 * (m - 1)) ≤ (m - 2) / (m - 1) :=
      (div_le_div_iff₀ (by positivity) hm1).mpr (by nlinarith)
    calc L = C₀ * P.activityParam ^ (m / (m - 1)) *
          ((P.α₀ * P.Re_ν) ^ (2 * (m - 2) / (3 * (m - 1))) + 1) := hL_eq
      _ ≤ C₀ * P.activityParam ^ (m / (m - 1)) *
          (2 * max ((P.α₀ * P.Re_ν) ^ ((m - 2) / (m - 1))) 1) :=
        mul_le_mul_of_nonneg_left
          (rpow_add_one_le_max (p := 2 * (m - 2) / (3 * (m - 1))) (q := (m - 2) / (m - 1))
            (mul_pos hα hν) (div_pos (by linarith) (by positivity)) hexp_le)
          (mul_nonneg hC₀_pos.le (Real.rpow_nonneg hA.le (m / (m - 1))))
      _ = 2 * C₀ * P.activityParam ^ (m / (m - 1)) *
          max ((P.α₀ * P.Re_ν) ^ ((m - 2) / (m - 1))) 1 := by ring
  have hls := limsup_invLengthScale_two_of_tendsto hU hsol hsub hm_pos hden
    (fun {T} hT ↦ hC₀ hm hU hsol hT (fun _ hτ ↦ hsub hτ.1)) hlimB
  have hmax_r : max ((P.α₀ * P.Re_ν) ^ ((m - 2) / (m - 1))) 1 ^ r ≤
      max ((P.α₀ * P.Re_ν) ^ ((m - 2) / (2 * m))) 1 := by
    have hsub_r : ((P.α₀ * P.Re_ν) ^ ((m - 2) / (m - 1))) ^ r =
        (P.α₀ * P.Re_ν) ^ ((m - 2) / (2 * m)) := by
      rw [← Real.rpow_mul (mul_pos hα hν).le, hr_eq]; congr 1; field_simp
    rcases le_total ((P.α₀ * P.Re_ν) ^ ((m - 2) / (m - 1))) 1 with h | h
    · rw [max_eq_right h, Real.one_rpow]; exact le_max_right _ _
    · rw [max_eq_left h, hsub_r]; exact le_max_left _ _
  have hν_eq : P.Re_ν ^ (1 / (((0 : ℕ) : ℝ) + 1)) = P.Re_ν := by norm_num
  have hA_eq : (P.activityParam ^ (m / (m - 1))) ^ r = Real.sqrt P.activityParam := by
    rw [← Real.rpow_mul hA.le, hr_eq, Real.sqrt_eq_rpow]; congr 1; field_simp
  have hpowL : L ^ r ≤ (2 * C₀) ^ r * Real.sqrt P.activityParam *
      max ((P.α₀ * P.Re_ν) ^ ((m - 2) / (2 * m))) 1 := by
    have hLr := (Real.rpow_le_rpow (by dsimp [L]; positivity) hL_le hr_pos.le)
    rw [Real.mul_rpow (by positivity) (le_trans zero_le_one (le_max_right _ _)),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hA.le _), hA_eq] at hLr
    exact hLr.trans (mul_le_mul_of_nonneg_left hmax_r (by positivity))
  exact (hls.trans (mul_le_mul_of_nonneg_left hpowL (Real.rpow_nonneg hν.le _))).trans_eq
    (by rw [hν_eq]; ring)

/-! ### 6. Repaired 2D Gradient `L^\infty` Bounds -/

private lemma continuousOn_planarNormPInfty_one {P : DimensionlessITT} {U : Set ℝ} (hU : IsOpen U)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hsol : IsPeriodicITTSolutionOn 2 P U u p)
    {T : ℝ} (hsub : Set.Icc 0 T ⊆ U) :
    ContinuousOn (fun t ↦ planarNormPInfty 1 (u t)) (Set.Icc 0 T) := by
  classical
  have hsum : ∀ s : Finset (Fin 1 → Fin 2), ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      ∑ α ∈ s, ‖multiPartialDeriv α (u q.1) q.2‖ ^ 2) (Icc 0 T ×ˢ unitPeriodicBox 2) :=
    Finset.induction (by simp [continuousOn_const]) fun a s ha ih ↦
      (((continuousOn_joint_multiPartialDeriv hU hsol hsub 1 a).norm.fun_pow 2).fun_add ih).congr
        fun _ _ ↦ Finset.sum_insert ha
  have hgn : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      iteratedGradHSNorm 1 (u q.1) q.2) (Icc 0 T ×ˢ unitPeriodicBox 2) :=
    (hsum Finset.univ).sqrt.congr fun q _ ↦ by rw [iteratedGradHSNorm_def, iteratedGradHSNormSq_def]
  have huc := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_unitPeriodicBox 2)).uniformContinuousOn_of_continuous hgn
  simp_rw [planarNormPInfty_one]; intro t ht
  refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun s hs hdist ↦ ?_⟩
  have hd : ∀ x ∈ unitPeriodicBox 2,
      |iteratedGradHSNorm 1 (u s) x - iteratedGradHSNorm 1 (u t) x| < ε / 2 := fun x hx ↦ by
    simpa [Real.dist_eq] using hδ (s, x) ⟨hs, hx⟩ (t, x) ⟨ht, hx⟩
      (by simpa [Prod.dist_eq, max_eq_left] using hdist)
  have hbd : ∀ a b, b ∈ Icc 0 T → (∀ x ∈ unitPeriodicBox 2,
      |iteratedGradHSNorm 1 (u a) x - iteratedGradHSNorm 1 (u b) x| < ε / 2) →
      unitSupNorm (iteratedGradHSNorm 1 (u a)) ≤
        unitSupNorm (iteratedGradHSNorm 1 (u b)) + ε / 2 := fun a b hb hd' ↦
    unitSupNorm_le fun x hx ↦ by
      have hnb := norm_le_unitSupNorm ((hsol.u_periodic b (hsub hb)).iteratedGradHSNorm 1)
        (((hsol.u_spatial_smooth b (hsub hb)).of_le (by simp)).continuous_iteratedGradHSNorm) x
      rw [Real.norm_of_nonneg (iteratedGradHSNorm_nonneg 1 (u a) x)]
      rw [Real.norm_of_nonneg (iteratedGradHSNorm_nonneg 1 (u b) x)] at hnb
      linarith [(abs_lt.mp (hd' x hx)).2]
  have := hbd s t ht hd; have := hbd t s hs fun x hx ↦ by simpa [abs_sub_comm] using hd x hx
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Pointwise 2D Agmon gradient `L^\infty` bound on `[0, 1]^2` replacing the failed
`H^2 \hookrightarrow W^{1,\infty}` step:
`P_{1,\infty}(u) = \|\nabla u\|_\infty \le C P_{3,1}(u)^{3/4} P_{1,1}(u)^{1/4}`. -/
theorem exists_planarNormPInfty_one_le :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ 3 u →
        planarNormPInfty 1 u ≤
          C * planarNormP 3 1 u ^ (3 / 4 : ℝ) * planarNormP 1 1 u ^ (1 / 4 : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_unitSupNorm_le_h2_l2_of_zeroMean (k := 2)
  refine ⟨2 * C₀, by positivity, fun u hu_per hu_cd ↦ ?_⟩
  have hH3 := sobolevH_nonneg 3 u
  have hcomp : ∀ j : Fin 2, unitSupNorm (coordPartial j u) ≤
      C₀ * sobolevH 3 u ^ (1 / 4 : ℝ) * sobolevH 1 u ^ (1 / 4 : ℝ) := fun j ↦ by
    have hE : ∀ n ≤ 2, unitSobolevEnergy n (coordPartial j u) ≤ sobolevH (n + 1) u := fun n hn ↦ by
      rw [sobolevH_apply, unitSobolevEnergy_succ_right n (hu_cd.of_le (by norm_cast; omega))]
      exact Finset.single_le_sum (fun j' _ ↦ unitSobolevEnergy_nonneg n (coordPartial j' u))
        (Finset.mem_univ j)
    exact (hC₀ (coordPartial j u) (isPeriodicZeroMean_coordPartial zero_lt_one hu_per
      (hu_cd.of_le (by norm_cast)) j) (hu_cd.coordPartial (by norm_cast) j)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (unitSobolevEnergy_nonneg 2 _) (hE 2 le_rfl)
        (by norm_num)) hC₀_pos.le)
      (Real.rpow_le_rpow (unitSobolevEnergy_nonneg 0 _) (hE 0 (by omega)) (by norm_num))
      (Real.rpow_nonneg (unitSobolevEnergy_nonneg 0 _) _)
      (mul_nonneg hC₀_pos.le (Real.rpow_nonneg hH3 _)))
  have hsup : unitSupNorm (iteratedGradHSNorm 1 u) ≤
      2 * C₀ * sobolevH 3 u ^ (1 / 4 : ℝ) * sobolevH 1 u ^ (1 / 4 : ℝ) := unitSupNorm_le fun x _ ↦
    by
      rw [Real.norm_of_nonneg (iteratedGradHSNorm_nonneg 1 u x)]
      have hpt : iteratedGradHSNorm 1 u x ≤ ‖coordPartial 0 u x‖ + ‖coordPartial 1 u x‖ := by
        rw [iteratedGradHSNorm_def, Real.sqrt_le_iff]
        refine ⟨add_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
        rw [iteratedGradHSNormSq_succ_right 0, Fin.sum_univ_two, iteratedGradHSNormSq_zero,
          iteratedGradHSNormSq_zero]
        nlinarith [norm_nonneg (coordPartial 0 u x), norm_nonneg (coordPartial 1 u x)]
      have hb : ∀ j : Fin 2, ‖coordPartial j u x‖ ≤ unitSupNorm (coordPartial j u) := fun j ↦
        norm_le_unitSupNorm (hu_per.coordPartial j)
          (hu_cd.coordPartial (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 3) j).continuous x
      linarith [hb 0, hb 1, hcomp 0, hcomp 1]
  rw [planarNormPInfty_one, planarNormP_one_eq_sobolevH_rpow (by omega : 1 ≤ 3),
    planarNormP_one_one, ← sobolevH_apply, ← Real.rpow_mul hH3]
  exact hsup.trans_eq (by norm_num)

/-- Time-averaged Hölder interpolation for `P_{1,\infty}(u) = \|\nabla u\|_\infty` between
`P_{3,1}` and `P_{1,1}` (`3/4 + 1/4 = 1`). -/
theorem exists_timeAvg_planarNormPInfty_one_le_mul :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
          timeAvg T (fun t ↦ planarNormPInfty 1 (u t)) ≤
            C * timeAvg T (fun t ↦ planarNormP 3 1 (u t)) ^ (3 / 4 : ℝ) *
              timeAvg T (fun t ↦ planarNormP 1 1 (u t)) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_planarNormPInfty_one_le
  refine ⟨C, hC_pos, fun {P U} hU {u p} hsol {T} hT hsub ↦ ?_⟩
  have hP31 := continuousOn_planarNormP hU hsol 3 zero_lt_one (by norm_num) hsub
  have hP11 := continuousOn_planarNormP hU hsol 1 zero_lt_one (by norm_num) hsub
  have hmono := timeAvg_mono hT
    ((continuousOn_planarNormPInfty_one hU hsol hsub).intervalIntegrable_of_Icc (μ := volume) hT.le)
    ((((hP31.rpow_const (p := (3 / 4 : ℝ)) fun _ _ ↦ Or.inr (by norm_num)).fun_mul
      (hP11.rpow_const (p := (1 / 4 : ℝ)) fun _ _ ↦ Or.inr (by norm_num))).const_mul
        C).intervalIntegrable_of_Icc (μ := volume) hT.le) fun t ht ↦
      (hC (u t) (hsol.u_periodic t (hsub ht))
        ((hsol.u_spatial_smooth t (hsub ht)).of_le (by simp))).trans_eq (by ring)
  rw [timeAvg_const_mul] at hmono
  exact (hmono.trans (mul_le_mul_of_nonneg_left (timeAvg_mul_rpow_le hT (by norm_num) (by norm_num)
    (by norm_num) hP31 hP11 (fun _ _ ↦ planarNormP_nonneg 3 1 _)
    (fun _ _ ↦ planarNormP_nonneg 1 1 _)) hC_pos.le)).trans_eq (by ring)

private lemma timeAvg_planarNormPInfty_one_step (Q : DimensionlessITT → Prop)
    {M₁ : DimensionlessITT → ℝ} (hM₁ : ∀ P, 0 < M₁ P) {e₁ S₁ : ℝ} (he₁ : 0 < e₁) (hS₁ : 1 ≤ S₁)
    (h1 : ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U → Q P →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
          timeAvg T (fun t ↦ planarNormP 3 1 (u t)) ≤ M₁ P + K * (T ^ (-e₁) + T ^ (-S₁))) :
    ∃ C > 0, ∃ e > (0 : ℝ), ∃ S : ℝ, 1 ≤ S ∧ ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U → Q P →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
          timeAvg T (fun t ↦ planarNormPInfty 1 (u t)) ≤
            C * M₁ P ^ (3 / 4 : ℝ) * (P.α₀ * P.activityParam * P.Re_ν) ^ (1 / 4 : ℝ) +
              K * (T ^ (-e) + T ^ (-S)) := by
  obtain ⟨C₀, hC₀_pos, hmul⟩ := exists_timeAvg_planarNormPInfty_one_le_mul
  refine ⟨C₀, hC₀_pos, min (min (3 / 4 * e₁) (3 / 4 * S₁)) (min (1 / 4 * 1) (1 / 4 * 1)),
    by positivity, max 1 (max (3 / 4 * e₁) (3 / 4 * S₁) + max (1 / 4 * 1) (1 / 4 * 1)),
    le_max_left _ _, fun {P U} hU hQ {u p} hsol ↦ ?_⟩
  obtain ⟨K₁, hK₁, hbd₁⟩ := h1 hU hQ hsol
  let A₂ : ℝ := P.α₀ * P.activityParam * P.Re_ν; let K₂ : ℝ := P.Re_ν * sobolevH 0 (u 0)
  have hA₂ : 0 < A₂ := mul_pos (mul_pos P.α₀_pos P.activityParam_pos) P.Re_ν_pos
  have hK₂ : 0 ≤ K₂ := mul_nonneg P.Re_ν_pos.le (sobolevH_nonneg 0 (u 0))
  refine ⟨C₀ * (4 * (M₁ P ^ (3 / 4 : ℝ) * K₂ ^ (1 / 4 : ℝ) + K₁ ^ (3 / 4 : ℝ) * A₂ ^ (1 / 4 : ℝ) +
      K₁ ^ (3 / 4 : ℝ) * K₂ ^ (1 / 4 : ℝ))), by have := hM₁ P; positivity, fun {T} hT hsub ↦ ?_⟩
  have hbd₂ : timeAvg T (fun t ↦ planarNormP 1 1 (u t)) ≤ A₂ + K₂ * (T ^ (-1 : ℝ) + T ^ (-1 : ℝ)) :=
    by
      have hdiv : P.Re_ν * max (sobolevH 0 (u 0) - sobolevH 0 (u T)) 0 / T ≤ K₂ * T ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (max_le (by linarith [sobolevH_nonneg 0 (u T)]) (sobolevH_nonneg 0 (u 0)))
          P.Re_ν_pos.le) hT.le
      linarith [hsol.timeAvg_planarNormP_one_one_le hU hT hsub,
        mul_nonneg hK₂ (Real.rpow_nonneg hT.le (-1))]
  exact (((hmul hU hsol hT hsub).trans_eq (mul_assoc _ _ _)).trans
    (mul_le_mul_of_nonneg_left (mul_rpow_two_transient_le (p := 3 / 4) (q := 1 / 4)
      (timeAvg_nonneg hT fun _ _ ↦ planarNormP_nonneg 3 1 _)
      (timeAvg_nonneg hT fun _ _ ↦ planarNormP_nonneg 1 1 _)
      (hM₁ P).le hA₂.le hK₁ hK₂ hT (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      he₁ (zero_lt_one.trans_le hS₁) zero_lt_one zero_lt_one (hbd₁ hT hsub) hbd₂)
      hC₀_pos.le)).trans_eq (by dsimp [A₂]; ring)

/-- Repaired finite-horizon dominant-regime bound on `\langle \|\nabla u\|_\infty \rangle_T`
under `1 \le \alpha_0 \mathrm{Re}_\nu` and
`\mathrm{Re}_\beta \le \mathrm{Re}_\nu`. -/
theorem exists_timeAvg_planarNormPInfty_one_le_of_dominant :
    ∃ C > 0, ∃ e > (0 : ℝ), ∃ S : ℝ, 1 ≤ S ∧ ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
      1 ≤ P.α₀ * P.Re_ν → P.Re_β ≤ P.Re_ν →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
          timeAvg T (fun t ↦ planarNormPInfty 1 (u t)) ≤
            C * P.α₀ ^ (5 / 4 : ℝ) * P.activityParam ^ (3 / 4 : ℝ) * P.Re_ν ^ (7 / 4 : ℝ) +
              K * (T ^ (-e) + T ^ (-S)) := by
  obtain ⟨C₁, hC₁_pos, e₁, he₁, S₁, hS₁, hbd₁⟩ :=
    exists_timeAvg_planarNormP_one_succ_le_of_dominant (n := 3) (by omega)
  let M₁ : DimensionlessITT → ℝ := fun P ↦ C₁ * P.α₀ ^ (((3 : ℕ) + 1 : ℝ) / 3) *
    P.activityParam ^ (((3 : ℕ) - 1 : ℝ) / 3) * P.Re_ν ^ (3 * ((3 : ℕ) - 1 : ℝ) / 3)
  obtain ⟨C₀, hC₀_pos, e, he, S, hS, hstep⟩ := timeAvg_planarNormPInfty_one_step
    (fun P ↦ 1 ≤ P.α₀ * P.Re_ν ∧ P.Re_β ≤ P.Re_ν)
    (fun P ↦ by have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos
                dsimp [M₁]; positivity)
    he₁ hS₁ (fun {P U} hU hQ {u p} hsol ↦ hbd₁ hU hQ.1 hQ.2 hsol)
  refine ⟨C₀ * C₁ ^ (3 / 4 : ℝ), by positivity, e, he, S, hS,
    fun {P U} hU hRe hβν {u p} hsol ↦ ?_⟩
  obtain ⟨K, hK, hbd⟩ := hstep hU ⟨hRe, hβν⟩ hsol
  refine ⟨K, hK, fun {T} hT hsub ↦ (hbd hT hsub).trans_eq ?_⟩
  have hα := P.α₀_pos; have hA := P.activityParam_pos; have hν := P.Re_ν_pos; dsimp [M₁]
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hν.le _),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hA.le _),
    Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg hα.le _),
    Real.mul_rpow (mul_pos hα hA).le hν.le, Real.mul_rpow hα.le hA.le,
    ← Real.rpow_mul hα.le, ← Real.rpow_mul hA.le, ← Real.rpow_mul hν.le]
  have eα : P.α₀ ^ ((((3 : ℕ) : ℝ) + 1) / 3 * (3 / 4)) * P.α₀ ^ (1 / 4 : ℝ) =
      P.α₀ ^ (5 / 4 : ℝ) := by rw [← Real.rpow_add hα]; norm_num
  have eA : P.activityParam ^ ((((3 : ℕ) : ℝ) - 1) / 3 * (3 / 4)) * P.activityParam ^ (1 / 4 : ℝ) =
      P.activityParam ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hA]; norm_num
  have eν : P.Re_ν ^ (3 * (((3 : ℕ) : ℝ) - 1) / 3 * (3 / 4)) * P.Re_ν ^ (1 / 4 : ℝ) =
      P.Re_ν ^ (7 / 4 : ℝ) := by rw [← Real.rpow_add hν]; norm_num
  rw [← eα, ← eA, ← eν]; ring

/-- Subcritical zero asymptotic limit for `\langle \|\nabla u\|_\infty \rangle_T` when
`\alpha_0 \mathrm{Re}_\nu < (2\pi)^2`. -/
theorem exists_limsup_timeAvg_planarNormPInfty_one_eq_zero_of_lt {P : DimensionlessITT} {U : Set ℝ}
    (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hsol : IsPeriodicITTSolutionOn 2 P U u p)
    (hsub : Set.Ici (0 : ℝ) ⊆ U) (hlt : P.α₀ * P.Re_ν < (2 * Real.pi) ^ 2) :
    Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormPInfty 1 (u t))) Filter.atTop = 0 := by
  obtain ⟨C, hC_pos, hmul⟩ := exists_timeAvg_planarNormPInfty_one_le_mul
  have hlim3p : Tendsto (fun T ↦ timeAvg T (fun t ↦ planarNormP 3 1 (u t)) ^ (3 / 4 : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_one, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
      using (Real.continuousAt_rpow_const 0 (3 / 4 : ℝ) (Or.inr (by norm_num))).tendsto.comp
        (tendsto_timeAvg_planarNormP_higher_zero_of_lt (n := 3) (m := 1)
          (by omega) le_rfl hU hsol hsub hlt)
  have hB_lim : Tendsto (fun T ↦ C * timeAvg T (fun t ↦ planarNormP 3 1 (u t)) ^ (3 / 4 : ℝ) *
      (P.α₀ * P.activityParam * P.Re_ν + P.Re_ν * sobolevH 0 (u 0) / T) ^ (1 / 4 : ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((tendsto_const_nhds (x := C)).mul hlim3p).mul
      (tendsto_add_rpow_atTop (mul_pos (mul_pos P.α₀_pos P.activityParam_pos) P.Re_ν_pos)
        (tendsto_div_atTop_zero _))
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_lim
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ timeAvg_nonneg hT fun _ _ ↦ by
      rw [planarNormPInfty_one]; exact unitSupNorm_nonneg _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ (hmul hU hsol hT fun _ hτ ↦ hsub hτ.1).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (timeAvg_nonneg hT fun _ _ ↦
        planarNormP_nonneg 1 1 _) ((hsol.timeAvg_planarNormP_one_one_le hU hT fun _ hτ ↦
          hsub hτ.1).trans (add_le_add_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (max_le (by linarith [sobolevH_nonneg 0 (u T)])
              (sobolevH_nonneg 0 (u 0))) P.Re_ν_pos.le) hT.le) _)) (by norm_num))
        (mul_nonneg hC_pos.le (Real.rpow_nonneg (timeAvg_nonneg hT fun _ _ ↦
          planarNormP_nonneg 3 1 _) _))))).limsup_eq

/-- Repaired asymptotic dominant-regime bound on `\langle \|\nabla u\|_\infty \rangle_T` under
`\mathrm{Re}_\beta \le \mathrm{Re}_\nu`. -/
theorem exists_limsup_timeAvg_planarNormPInfty_one_le_of_reBeta_le :
    ∃ C > 0, ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U → P.Re_β ≤ P.Re_ν →
      ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
        IsPeriodicITTSolutionOn 2 P U u p → Set.Ici (0 : ℝ) ⊆ U →
          Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormPInfty 1 (u t))) Filter.atTop ≤
            C * P.α₀ ^ (5 / 4 : ℝ) * P.activityParam ^ (3 / 4 : ℝ) * P.Re_ν ^ (7 / 4 : ℝ) := by
  obtain ⟨C, hC_pos, e, he, S, hS, hbd⟩ := exists_timeAvg_planarNormPInfty_one_le_of_dominant
  refine ⟨C, hC_pos, fun {P U} hU hβν {u p} hsol hsub ↦ ?_⟩
  rcases lt_or_ge (P.α₀ * P.Re_ν) ((2 * Real.pi) ^ 2) with hlt | hge
  · rw [exists_limsup_timeAvg_planarNormPInfty_one_eq_zero_of_lt hU hsol hsub hlt]
    have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos; positivity
  · obtain ⟨K, _, hK⟩ := hbd hU (by nlinarith [Real.two_le_pi]) hβν hsol
    exact limsup_timeAvg_rpow_transient (fun hT ↦ timeAvg_nonneg hT fun _ _ ↦ by
      rw [planarNormPInfty_one]; exact unitSupNorm_nonneg _)
      he (zero_lt_one.trans_le hS) fun hT ↦ hK hT fun _ hτ ↦ hsub hτ.1

/-- Unconditional finite-horizon bound on `\langle \|\nabla u\|_\infty \rangle_T` for all `P`. -/
theorem exists_timeAvg_planarNormPInfty_one_le :
    ∃ M : DimensionlessITT → ℝ, (∀ P, 0 < M P) ∧ ∃ e > (0 : ℝ), ∃ S : ℝ, 1 ≤ S ∧
      ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
          {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
          IsPeriodicITTSolutionOn 2 P U u p → ∃ K ≥ 0, ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
            timeAvg T (fun t ↦ planarNormPInfty 1 (u t)) ≤ M P + K * (T ^ (-e) + T ^ (-S)) := by
  obtain ⟨M₁, hM₁, e₁, he₁, S₁, hS₁, hbd₁⟩ :=
    exists_timeAvg_planarNormP_one_succ_le (n := 3) (by omega)
  obtain ⟨C₀, hC₀_pos, e, he, S, hS, hstep⟩ := timeAvg_planarNormPInfty_one_step (fun _ ↦ True)
    hM₁ he₁ hS₁ (fun {P U} hU _ {u p} hsol ↦ hbd₁ hU hsol)
  refine ⟨fun P ↦ C₀ * M₁ P ^ (3 / 4 : ℝ) * (P.α₀ * P.activityParam * P.Re_ν) ^ (1 / 4 : ℝ),
    fun P ↦ by have := hM₁ P; have := P.α₀_pos; have := P.activityParam_pos; have := P.Re_ν_pos
               positivity, e, he, S, hS, fun {P U} hU {u p} hsol ↦ hstep hU trivial hsol⟩

/-- Unconditional asymptotic bound on `\langle \|\nabla u\|_\infty \rangle_T`. -/
theorem exists_limsup_timeAvg_planarNormPInfty_one_le :
    ∃ M : DimensionlessITT → ℝ, (∀ P, 0 < M P) ∧
      ∀ {P : DimensionlessITT} {U : Set ℝ}, IsOpen U →
        ∀ {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
          {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ},
          IsPeriodicITTSolutionOn 2 P U u p → Set.Ici (0 : ℝ) ⊆ U →
            Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormPInfty 1 (u t)))
              Filter.atTop ≤ M P := by
  obtain ⟨M, hM, e, he, S, hS, hbd⟩ := exists_timeAvg_planarNormPInfty_one_le
  refine ⟨M, hM, fun {P U} hU {u p} hsol hsub ↦ ?_⟩
  obtain ⟨K, _, hK⟩ := hbd hU hsol
  exact limsup_timeAvg_rpow_transient (fun hT ↦ timeAvg_nonneg hT fun _ _ ↦ by
    rw [planarNormPInfty_one]; exact unitSupNorm_nonneg _)
    he (zero_lt_one.trans_le hS) fun hT ↦ hK hT fun _ hτ ↦ hsub hτ.1

end Papers.arxiv_2206_00414

end
