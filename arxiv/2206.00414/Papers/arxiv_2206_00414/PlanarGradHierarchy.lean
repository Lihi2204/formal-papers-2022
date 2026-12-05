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

public import Papers.arxiv_2206_00414.PlanarSecondOrder

import PaperLib.Analysis.Sobolev.PeriodicCriticalSobolev
import PaperLib.Analysis.Sobolev.PeriodicLadyzhenskaya
import PaperLib.Analysis.Sobolev.PeriodicLogConvexity
import PaperLib.Analysis.Sobolev.PeriodicPlanarAgmon
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Planar `P_{1,m}`, `P_{0,m}`, and `\|u\|_\infty^2` Bounds and Critical Embedding Refutation

Formalizes the 2D `P_{1,m}`, `P_{0,m}` (`m > 2`), `\|u\|_\infty^2` bounds and critical Sobolev
refutation for `1`-periodic 2D incompressible Toner–Tu solutions under standard Lean axioms.

## Source correspondence (`arXiv:2206.00414v2`, `arxiv-2.tex`)

* `\label{P2b}`–`\label{P2f}`, `\label{P1ma}`–`\label{P1mc}`,
  `\label{P10}`–`\label{P13}`.

## Formalization Notes

* `\label{P1mc}` / `\label{P2d1}` fails: `c_m` diverges and `H^2(\mathbb{T}^2) \not\hookrightarrow
  W^{1,\infty}(\mathbb{T}^2)` (`not_exists_unitSupNorm_grad_le_h2_planar`).
* In `\label{P12}` and `\label{P13}`, without zero mean on `u`,
  `\mathcal{A}_0^{m/(m-1)}` (resp. `\mathcal{A}_0`) enters; absorbed when
  `1 \le \alpha_0 \mathrm{Re}_\nu`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_00414

open Filter InnerProductSpace MeasureTheory PeriodicBox Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Pointwise Real

/-! ### 1. Explicit Identities and Shared Continuity / Time-Average Helpers -/

/-- Explicit `L^{2m}` identity `P_{1,m}(u) = \|\nabla u\|_{2m}^{2m / (2m - 1)}`. -/
theorem planarNormP_one_eq (m : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    planarNormP 1 m u = unitLpNorm (2 * m) (iteratedGradHSNorm 1 u) ^ (2 * m / (2 * m - 1)) := by
  rw [planarNormP_apply, scalingExponent_two]; congr 1; push_cast; ring

/-- Explicit `L^{2m}` identity `P_{0,m}(u) = \|u\|_{2m}^{2m / (m - 1)}`. -/
theorem planarNormP_zero_eq (m : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    planarNormP 0 m u = unitLpNorm (2 * m) u ^ (2 * m / (m - 1)) := by
  have hlp : unitLpNorm (2 * m) (iteratedGradHSNorm 0 u) = unitLpNorm (2 * m) u := by
    simp_rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]; congr 1
    exact setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun _ _ ↦ by simp
  rw [planarNormP_apply, hlp, scalingExponent_two]; congr 1; push_cast; ring

/-- Explicit supremum identity `P_{0,\infty}(u) = \|u\|_\infty^2`. -/
theorem planarNormPInfty_zero_eq (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    planarNormPInfty 0 u = unitSupNorm u ^ 2 := by
  have hsup : unitSupNorm (iteratedGradHSNorm 0 u) = unitSupNorm u := by
    simp only [unitSupNorm_def, periodicSupNorm_def, iteratedGradHSNorm_zero, norm_norm]
  rw [planarNormPInfty_zero, hsup]

private lemma l4Int_nonneg (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ∫ x in unitPeriodicBox 2, ‖u x‖ ^ (4 : ℝ) :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
private lemma rpow_add_le_two_pow_mul {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r) := by
  refine ((Real.rpow_le_rpow (add_nonneg ha hb)
    (by linarith [le_max_left a b, le_max_right a b] : a + b ≤ 2 * max a b) hr).trans_eq
    (Real.mul_rpow zero_le_two (le_max_iff.mpr (Or.inl ha)))).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two r))
  rcases max_cases a b with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;>
    linarith [Real.rpow_nonneg ha r, Real.rpow_nonneg hb r]
private lemma sobolevH_two_rpow (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (e : ℝ) : (unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ e = planarNormP 2 1 u ^ e := by
  rw [planarNormP_two_one, sobolevH_apply, Real.sqrt_eq_rpow]
private lemma unitLpNorm_four_rpow (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (r : ℝ) : unitLpNorm 4 u ^ r = (∫ x in unitPeriodicBox 2, ‖u x‖ ^ (4 : ℝ)) ^ (r / 4) := by
  rw [← unitLpNorm_rpow (d := 2) (p := 4) (by norm_num) u,
    ← Real.rpow_mul (unitLpNorm_nonneg 4 u)]; congr 1; ring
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
private lemma IsPeriodicITTSolutionOn.u_c2 {d : ℕ} {P U} {u p}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {t : ℝ} (ht : t ∈ U) : ContDiff ℝ 2 (u t) :=
  (hsol.u_spatial_smooth t ht).of_le (by simp)
private lemma le_rpow_of_one_le {x p : ℝ} (hx : 1 ≤ x) (hp : 1 ≤ p) : x ≤ x ^ p := by
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hp
private lemma rpow_le_of_one_le {x p : ℝ} (hx : 1 ≤ x) (hp : p ≤ 1) : x ^ p ≤ x := by
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hp
private lemma IsPeriodicITTSolutionOn.continuousOn_joint_multiPartialDeriv {d : ℕ} {P U}
    (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {p}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {T : ℝ} (hsub : Icc 0 T ⊆ U) (n : ℕ)
    (α : Fin n → Fin d) : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      multiPartialDeriv α (u q.1) q.2) (Icc 0 T ×ˢ unitPeriodicBox d) := fun q hq ↦ by
  obtain ⟨hdt_c, hdt⟩ := hsol.u_time_diff n α
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hU q.1 (hsub hq.1)
  obtain ⟨M, hM⟩ := ((ProperSpace.isCompact_closedBall q.1 (r / 2)).prod
    (ProperSpace.isCompact_closedBall q.2 1)).exists_bound_of_continuousOn (hdt_c.mono
      (prod_mono ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hr_sub) (subset_univ _)))
  let M' := max M 1; have hM' : 0 < M' := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (((hsol.u_spatial_smooth q.1
    (hsub hq.1)).boxMultiPartialDeriv (m := ∞) α).continuous.continuousAt (x := q.2))
    (ε / 2) (half_pos hε)
  refine ⟨min (min (r / 2) 1) (min δ₁ (ε / 2 / M')), lt_min (lt_min (half_pos hr) zero_lt_one)
    (lt_min hδ₁_pos (div_pos (half_pos hε) hM')), fun {s} hs ↦ ?_⟩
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
          (mul_div_cancel₀ _ hM'.ne'))) (by simpa [dist_eq_norm] using hδ₁ (hs.2.trans_le
            ((min_le_right _ _).trans (min_le_left _ _))))).trans_eq (add_halves ε))
private lemma IsPeriodicITTSolutionOn.continuousOn_unitLpNorm_iteratedGradHSNorm {d : ℕ}
    {P U} (hU : IsOpen U) {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {p}
    (hsol : IsPeriodicITTSolutionOn d P U u p) {T m : ℝ} (hm : 0 < m) (hsub : Icc 0 T ⊆ U)
    (n : ℕ) : ContinuousOn (fun t ↦ unitLpNorm (2 * m) (iteratedGradHSNorm n (u t))) (Icc 0 T) := by
  simp_rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
  refine ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr (by positivity)
  have hsum : ∀ s : Finset (Fin n → Fin d), ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∑ α ∈ s, ‖multiPartialDeriv α (u q.1) q.2‖ ^ 2) (Icc 0 T ×ˢ unitPeriodicBox d) :=
    Finset.induction (by simp [continuousOn_const]) fun a s ha ih ↦
      (((hsol.continuousOn_joint_multiPartialDeriv hU hsub n a).norm.fun_pow 2).fun_add ih).congr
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
private lemma IsPeriodicITTSolutionOn.continuousOn_planarNormP {P U} (hU : IsOpen U) {u p}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) (n : ℕ) {T m : ℝ} (hm : 0 < m)
    (hden : 1 < m * ((n : ℝ) + 1)) (hsub : Icc 0 T ⊆ U) :
    ContinuousOn (fun t ↦ planarNormP n m (u t)) (Icc 0 T) := by
  have hden2 : ((2 : ℕ) : ℝ) < 2 * m * ((n : ℝ) + 1) := by push_cast; linarith
  simp_rw [planarNormP_def]
  exact (hsol.continuousOn_unitLpNorm_iteratedGradHSNorm hU hm hsub n).rpow_const
    fun _ _ ↦ Or.inr (mul_pos zero_lt_two (scalingExponent_pos hm hden2)).le
private lemma IsPeriodicITTSolutionOn.continuousOn_planarNormP_zero {P U} (hU : IsOpen U) {u p}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) {T m : ℝ} (hm : 2 < m) (hsub : Icc 0 T ⊆ U) :
    ContinuousOn (fun t ↦ planarNormP 0 m (u t)) (Icc 0 T) :=
  hsol.continuousOn_planarNormP hU 0 (by linarith) (by norm_num; linarith) hsub
private lemma IsPeriodicITTSolutionOn.continuousOn_integral_norm_pow_four {P U} (hU : IsOpen U)
    {u p} (hsol : IsPeriodicITTSolutionOn 2 P U u p) {T : ℝ} (hsub : Icc 0 T ⊆ U) :
    ContinuousOn (fun t ↦ ∫ x in unitPeriodicBox 2, ‖u t x‖ ^ (4 : ℝ)) (Icc 0 T) :=
  ((hsol.continuousOn_unitLpNorm_iteratedGradHSNorm hU (m := 2) zero_lt_two hsub 0).rpow_const
    fun _ _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 4)).congr fun t _ ↦ by
    dsimp only; rw [show (2 : ℝ) * 2 = 4 by norm_num, unitLpNorm_rpow (by norm_num : (0 : ℝ) < 4)]
    exact setIntegral_congr_fun (measurableSet_unitPeriodicBox 2) fun x _ ↦ by simp
private lemma IsPeriodicITTSolutionOn.continuousOn_unitSupNorm_sq {P U} (hU : IsOpen U) {u p}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p) {T : ℝ} (hsub : Icc 0 T ⊆ U) :
    ContinuousOn (fun t ↦ unitSupNorm (u t) ^ 2) (Icc 0 T) := by
  have hcont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ u q.1 q.2)
      (Icc 0 T ×ˢ unitPeriodicBox 2) :=
    (hsol.continuousOn_joint_multiPartialDeriv hU hsub 0 default).congr fun _ _ ↦ by simp
  have huc := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_unitPeriodicBox 2)).uniformContinuousOn_of_continuous hcont
  refine ContinuousOn.fun_pow (fun t ht ↦ Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_) 2
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun s hs hdist ↦ ?_⟩
  have hd : ∀ x ∈ unitPeriodicBox 2, ‖u s x - u t x‖ < ε / 2 := fun x hx ↦ by
    simpa [dist_eq_norm] using hδ (s, x) ⟨hs, hx⟩ (t, x) ⟨ht, hx⟩
      (by simpa [Prod.dist_eq, max_eq_left] using hdist)
  have hbd : ∀ a b, b ∈ Icc 0 T → (∀ x ∈ unitPeriodicBox 2, ‖u a x - u b x‖ < ε / 2) →
      unitSupNorm (u a) ≤ unitSupNorm (u b) + ε / 2 := fun a b hb hd' ↦ unitSupNorm_le
    fun x hx ↦ ((norm_le_norm_sub_add (u a x) (u b x)).trans (add_le_add (hd' x hx).le
      (norm_le_unitSupNorm (hsol.u_periodic b (hsub hb))
        (hsol.u_spatial_smooth b (hsub hb)).continuous x))).trans_eq (add_comm _ _)
  have := hbd s t ht hd; have := hbd t s hs fun x hx ↦ by simpa [norm_sub_rev] using hd x hx
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith
private lemma limsup_timeAvg_le_of_tendsto {F B : ℝ → ℝ} {L : ℝ}
    (hnn : ∀ {T : ℝ}, 0 < T → 0 ≤ F T) (hle : ∀ {T : ℝ}, 0 < T → F T ≤ B T)
    (hlim : Tendsto B atTop (𝓝 L)) : limsup F atTop ≤ L :=
  (limsup_le_limsup ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦ hle hT)
    (isCoboundedUnder_le_of_eventually_le atTop ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
      hnn hT)) hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq
private lemma IsPeriodicITTSolutionOn.timeAvg_p21_l4 {P U} (hU : IsOpen U) {u p'}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p') {f : ℝ → ℝ} {C c p q r B21 : ℝ} (hC : 0 ≤ C)
    (hc : 0 ≤ c) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (hr0 : 0 < r) (hr1 : r ≤ 1)
    {T : ℝ} (hT : 0 < T) (hsub : Icc 0 T ⊆ U)
    (h21 : timeAvg T (fun t ↦ planarNormP 2 1 (u t)) ≤ B21) (hf_c : ContinuousOn f (Icc 0 T))
    (hf_le : ∀ t ∈ Icc 0 T, f t ≤ C * (planarNormP 2 1 (u t) ^ p *
      (∫ x in unitPeriodicBox 2, ‖u t x‖ ^ (4 : ℝ)) ^ q +
      c * (∫ x in unitPeriodicBox 2, ‖u t x‖ ^ (4 : ℝ)) ^ r)) :
    timeAvg T f ≤ C * (B21 ^ p * (P.activityParam ^ 2 + sobolevH 0 (u 0) / (P.Re_β * T)) ^ q +
      c * (P.activityParam ^ 2 + sobolevH 0 (u 0) / (P.Re_β * T)) ^ r) := by
  have hP21 := hsol.continuousOn_planarNormP hU 2 zero_lt_one (by norm_num) hsub
  have hL4 := hsol.continuousOn_integral_norm_pow_four hU hsub
  have ht1 := (hP21.rpow_const fun _ _ ↦ Or.inr hp.le).fun_mul
    (hL4.rpow_const fun _ _ ↦ Or.inr hq.le)
  have ht2 := (hL4.rpow_const fun _ _ ↦ Or.inr hr0.le).const_mul c
  have hmono := timeAvg_mono hT (hf_c.intervalIntegrable_of_Icc hT.le)
    (((ht1.fun_add ht2).const_mul C).intervalIntegrable_of_Icc hT.le) hf_le
  rw [timeAvg_const_mul, timeAvg_add (ht1.intervalIntegrable_of_Icc hT.le)
    (ht2.intervalIntegrable_of_Icc hT.le), timeAvg_const_mul] at hmono
  have hP_nn := timeAvg_nonneg hT fun t _ ↦ planarNormP_nonneg 2 1 (u t)
  have hL4_nn := timeAvg_nonneg hT fun t _ ↦ l4Int_nonneg (u t)
  have hL4_le : timeAvg T (fun t ↦ ∫ x in unitPeriodicBox 2, ‖u t x‖ ^ (4 : ℝ)) ≤
      P.activityParam ^ 2 + sobolevH 0 (u 0) / (P.Re_β * T) :=
    (hsol.timeAvg_integral_norm_pow_four_le hU hT hsub).trans (add_le_add_right
      (div_le_div_of_nonneg_right (max_le (by linarith [sobolevH_nonneg 0 (u T)])
        (sobolevH_nonneg 0 (u 0))) (mul_pos P.Re_β_pos hT).le) _)
  refine hmono.trans (mul_le_mul_of_nonneg_left (add_le_add
    ((timeAvg_mul_rpow_le hT hp hq hpq hP21 hL4 (fun _ _ ↦ planarNormP_nonneg 2 1 _)
      fun _ _ ↦ l4Int_nonneg _).trans (mul_le_mul (Real.rpow_le_rpow hP_nn h21 hp.le)
      (Real.rpow_le_rpow hL4_nn hL4_le hq.le) (Real.rpow_nonneg hL4_nn _)
      (Real.rpow_nonneg (hP_nn.trans h21) _))) (mul_le_mul_of_nonneg_left ((timeAvg_rpow_le hT
        hr0 hr1 hL4 fun _ _ ↦ l4Int_nonneg _).trans (Real.rpow_le_rpow hL4_nn hL4_le hr0.le))
        hc)) hC)
private lemma IsPeriodicITTSolutionOn.limsup_p21_l4 {P U} (hU : IsOpen U) {u p'}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p') (hsub : Ici (0 : ℝ) ⊆ U)
    {f : ℝ → ℝ} {C c p q r : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hp : 0 < p) (hq : 0 < q)
    (hpq : p + q = 1) (hr0 : 0 < r) (hr1 : r ≤ 1) (hf_nn : ∀ t, 0 ≤ f t)
    (hf_c : ∀ {T : ℝ}, 0 < T → ContinuousOn f (Icc 0 T))
    (hf_le : ∀ t ∈ Ici (0 : ℝ), f t ≤ C * (planarNormP 2 1 (u t) ^ p *
      (∫ x in unitPeriodicBox 2, ‖u t x‖ ^ (4 : ℝ)) ^ q +
      c * (∫ x in unitPeriodicBox 2, ‖u t x‖ ^ (4 : ℝ)) ^ r)) :
    limsup (fun T ↦ timeAvg T f) atTop ≤ C * (P.activityParam ^ (p / 2 + 2 * q) *
      (P.α₀ * P.Re_ν) ^ p + c * P.activityParam ^ (2 * r)) := by
  have hα := P.α₀_pos; have hν := P.Re_ν_pos; have hA := P.activityParam_pos
  refine (limsup_timeAvg_le_of_tendsto (fun hT ↦ timeAvg_nonneg hT fun _ _ ↦ hf_nn _)
    (fun {T} hT ↦ hsol.timeAvg_p21_l4 hU hC hc hp hq hpq hr0 hr1 hT (fun _ hτ ↦ hsub hτ.1)
      (hsol.timeAvg_planarNormP_two_one_le_sharp hU hT (fun _ hτ ↦ hsub hτ.1)) (hf_c hT)
      fun t ht ↦ hf_le t ht.1) ((tendsto_const_nhds (x := C)).mul
        (((tendsto_add_rpow_atTop (by positivity) (tendsto_sqrt_div_atTop_zero _)).mul
          (tendsto_l4_init_rpow P _ q)).add ((tendsto_const_nhds (x := c)).mul
          (tendsto_l4_init_rpow P _ r))))).trans_eq ?_
  rw [Real.mul_rpow (mul_pos hα hν).le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul hA.le, ← Real.rpow_natCast P.activityParam 2, ← Real.rpow_mul hA.le,
    ← Real.rpow_mul hA.le, mul_assoc, ← Real.rpow_add hA,
    mul_comm (P.activityParam ^ (p / 2 + 2 * q))]
  congr 2; congr 2; push_cast; ring
private lemma IsPeriodicITTSolutionOn.limsup_p21_l4_le_of_lt {P U} (hU : IsOpen U) {u p'}
    (hsol : IsPeriodicITTSolutionOn 2 P U u p') (hsub : Ici (0 : ℝ) ⊆ U)
    (hlt : P.α₀ * P.Re_ν < (2 * Real.pi) ^ 2) {f : ℝ → ℝ} {C p q : ℝ} (hC : 0 ≤ C)
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) (hf_nn : ∀ t, 0 ≤ f t)
    (hf_c : ∀ {T : ℝ}, 0 < T → ContinuousOn f (Icc 0 T)) (hf_le : ∀ t ∈ Ici (0 : ℝ),
      f t ≤ C * planarNormP 2 1 (u t) ^ p * (∫ x in unitPeriodicBox 2, ‖u t x‖ ^ (4 : ℝ)) ^ q) :
    limsup (fun T ↦ timeAvg T f) atTop ≤ 0 := by
  let Ksub := P.Re_ν * sobolevH 1 (u 0) / (2 * (1 - P.α₀ * P.Re_ν / (2 * Real.pi) ^ 2))
  have hlimB : Tendsto (fun T : ℝ ↦ C * (Real.sqrt (Ksub / T) ^ p *
      (P.activityParam ^ 2 + sobolevH 0 (u 0) / (P.Re_β * T)) ^ q +
      0 * (P.activityParam ^ 2 + sobolevH 0 (u 0) / (P.Re_β * T)) ^ (1 : ℝ))) atTop (𝓝 0) := by
    simpa only [zero_mul, add_zero, mul_zero] using
      (tendsto_const_nhds (x := C)).mul (((tendsto_sqrt_div_rpow_zero Ksub hp).mul
        (tendsto_l4_init_rpow P (sobolevH 0 (u 0)) q)).add ((tendsto_const_nhds (x := (0 : ℝ))).mul
          (tendsto_l4_init_rpow P (sobolevH 0 (u 0)) 1)))
  exact limsup_timeAvg_le_of_tendsto (fun hT ↦ timeAvg_nonneg hT fun _ _ ↦ hf_nn _)
    (fun {T} hT ↦ hsol.timeAvg_p21_l4 hU hC le_rfl hp hq hpq zero_lt_one le_rfl hT
      (fun _ hτ ↦ hsub hτ.1) ((hsol.timeAvg_planarNormP_two_one_le_subcrit hU hT
        (fun _ hτ ↦ hsub hτ.1) hlt).trans_eq (by dsimp only [Ksub]; rw [div_div])) (hf_c hT)
      fun t ht ↦ (hf_le t ht.1).trans_eq (by ring)) hlimB

/-! ### 2. Planar `P_{1,m}` Hierarchy (`m \ge 1`) and Critical Gradient Refutation -/

/-- Planar gradient `L^{2m}` Ladyzhenskaya interpolation for `m \ge 1`. -/
theorem exists_unitLpNorm_iteratedGradHSNorm_one_le_two {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ 2 u →
        unitLpNorm (2 * (m : ℝ)) (iteratedGradHSNorm 1 u) ≤
          C * (unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ (((m : ℝ) - 1) / m) *
            (unitSobolevEnergy 1 u ^ (1 / 2 : ℝ)) ^ (1 / (m : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_unitLpNorm_two_mul_le_of_zeroMean (k := 2) hm
  refine ⟨4 * C₀, by positivity, fun u hu_per hu_cd ↦ ?_⟩
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let p : ℝ := 2 * m; have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hH1 := unitSobolevEnergy_nonneg 1 u; have hH2 := unitSobolevEnergy_nonneg 2 u
  let R : ℝ := C₀ * (unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ (((m : ℝ) - 1) / m) *
    (unitSobolevEnergy 1 u ^ (1 / 2 : ℝ)) ^ (1 / (m : ℝ))
  have hcomp : ∀ j : Fin 2, unitLpNorm p (coordPartial j u) ≤ R := fun j ↦ by
    have hE : ∀ (k : ℕ), ContDiff ℝ (k + 1) u →
        unitSobolevEnergy k (coordPartial j u) ≤ unitSobolevEnergy (k + 1) u := fun k hk ↦
      (Finset.single_le_sum (fun i _ ↦ unitSobolevEnergy_nonneg k (coordPartial i u))
        (Finset.mem_univ j)).trans_eq (unitSobolevEnergy_succ_right k hk).symm
    refine (hC₀ (coordPartial j u) (isPeriodicZeroMean_coordPartial zero_lt_one hu_per
      (hu_cd.of_le one_le_two) j) (hu_cd.coordPartial (m := 1) le_rfl j)).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left ?_ hC₀_pos.le) ?_
        (Real.rpow_nonneg (unitSobolevEnergy_nonneg _ _) _) (by positivity))
    · rw [← Real.rpow_mul hH2]; exact (Real.rpow_le_rpow (unitSobolevEnergy_nonneg _ _)
        (hE 1 hu_cd) (div_nonneg (sub_nonneg.mpr hm_ge1) hp_pos.le)).trans_eq (by congr 1; ring)
    · rw [← Real.rpow_mul hH1]; exact (Real.rpow_le_rpow (unitSobolevEnergy_nonneg _ _)
        (hE 0 (hu_cd.of_le one_le_two)) (one_div_nonneg.mpr hp_pos.le)).trans_eq
        (by congr 1; ring)
  have hint_c : ∀ j : Fin 2, IntegrableOn (fun x ↦ ‖coordPartial j u x‖ ^ p)
      (unitPeriodicBox 2) volume := fun j ↦ ((hu_cd.coordPartial (m := 1) le_rfl
        j).continuous.norm.rpow_const fun _ ↦ Or.inr hp_pos.le).continuousOn.integrableOn_compact
        (isCompact_unitPeriodicBox 2)
  have hint_le : unitLpNorm p (iteratedGradHSNorm 1 u) ^ p ≤
      2 ^ p * (unitLpNorm p (coordPartial 0 u) ^ p + unitLpNorm p (coordPartial 1 u) ^ p) := by
    rw [unitLpNorm_rpow hp_pos, unitLpNorm_rpow hp_pos, unitLpNorm_rpow hp_pos,
      ← integral_add (hint_c 0) (hint_c 1), ← integral_const_mul]
    refine setIntegral_mono_on (((hu_cd.of_le one_le_two
      ).continuous_iteratedGradHSNorm.norm.rpow_const fun _ ↦ Or.inr hp_pos.le
        ).continuousOn.integrableOn_compact (isCompact_unitPeriodicBox 2))
      (((hint_c 0).add (hint_c 1)).const_mul _) (measurableSet_unitPeriodicBox 2) fun x _ ↦ ?_
    have hsq : iteratedGradHSNormSq 1 u x ≤ (‖coordPartial 0 u x‖ + ‖coordPartial 1 u x‖) ^ 2 := by
      rw [iteratedGradHSNormSq_one, Fin.sum_univ_two]
      nlinarith [norm_nonneg (coordPartial 0 u x), norm_nonneg (coordPartial 1 u x)]
    rw [Real.norm_of_nonneg (iteratedGradHSNorm_nonneg 1 u x)]
    exact (Real.rpow_le_rpow (iteratedGradHSNorm_nonneg 1 u x) (by
      rw [iteratedGradHSNorm_def, Real.sqrt_le_iff]; exact ⟨by positivity, hsq⟩)
      hp_pos.le).trans (rpow_add_le_two_pow_mul (norm_nonneg _) (norm_nonneg _) hp_pos.le)
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  have hc0 := Real.rpow_le_rpow (unitLpNorm_nonneg p _) (hcomp 0) hp_pos.le
  have hc1 := Real.rpow_le_rpow (unitLpNorm_nonneg p _) (hcomp 1) hp_pos.le
  have h2_le : (2 : ℝ) ≤ 2 ^ p := (Real.rpow_one 2).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [p]; linarith))
  have hadd : unitLpNorm p (coordPartial 0 u) ^ p + unitLpNorm p (coordPartial 1 u) ^ p ≤
      2 ^ p * R ^ p := by nlinarith [Real.rpow_nonneg hR_nn p]
  have hrp : unitLpNorm p (iteratedGradHSNorm 1 u) ^ p ≤ (4 * R) ^ p := by
    refine (hint_le.trans (mul_le_mul_of_nonneg_left hadd
      (Real.rpow_nonneg zero_le_two p))).trans_eq ?_
    rw [← Real.mul_rpow zero_le_two hR_nn,
      ← Real.mul_rpow zero_le_two (mul_nonneg zero_le_two hR_nn)]; congr 1; ring
  exact ((Real.rpow_le_rpow_iff (unitLpNorm_nonneg p _) (by positivity) hp_pos).mp hrp).trans_eq
    (by dsimp only [R]; ring)

/-- Pointwise `P_{1,m}` interpolation bound for `m \ge 1`. -/
theorem exists_planarNormP_one_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ 2 u →
        planarNormP 1 m u ≤
          C * planarNormP 2 1 u ^ (2 * ((m : ℝ) - 1) / (2 * m - 1)) *
            sobolevH 1 u ^ (1 / (2 * (m : ℝ) - 1)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_unitLpNorm_iteratedGradHSNorm_one_le_two hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have he_pos : 0 < 2 * (m : ℝ) / (2 * m - 1) := div_pos (by linarith) (by linarith)
  refine ⟨C₀ ^ (2 * (m : ℝ) / (2 * m - 1)), Real.rpow_pos_of_pos hC₀_pos _, fun u hp hc ↦ ?_⟩
  have hrpow := Real.rpow_le_rpow (unitLpNorm_nonneg _ _) (hC₀ u hp hc) he_pos.le
  have hH1 := unitSobolevEnergy_nonneg 1 u; have hH2 := unitSobolevEnergy_nonneg 2 u
  rw [← planarNormP_one_eq, Real.mul_rpow (mul_nonneg hC₀_pos.le (Real.rpow_nonneg
      (Real.rpow_nonneg hH2 _) _)) (Real.rpow_nonneg (Real.rpow_nonneg hH1 _) _),
    Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg (Real.rpow_nonneg hH2 _) _),
    ← Real.rpow_mul (Real.rpow_nonneg hH2 _), ← Real.rpow_mul hH1, ← Real.rpow_mul hH1,
    sobolevH_two_rpow] at hrpow
  refine hrpow.trans_eq ?_; rw [sobolevH_apply]; congr 1
  · congr 2; field_simp [hm_pos.ne']
  · congr 1; field_simp [hm_pos.ne']

/-- Time-averaged Hölder inequality for `P_{1,m}` (`m \ge 1`). -/
theorem exists_timeAvg_planarNormP_one_le_mul {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ {P U}, IsOpen U → ∀ {u p}, IsPeriodicITTSolutionOn 2 P U u p →
      ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
        timeAvg T (fun t ↦ planarNormP 1 m (u t)) ≤
          C * timeAvg T (fun t ↦ planarNormP 2 1 (u t)) ^ (2 * ((m : ℝ) - 1) / (2 * m - 1)) *
            timeAvg T (fun t ↦ sobolevH 1 (u t)) ^ (1 / (2 * (m : ℝ) - 1)) := by
  by_cases hm1 : m = 1
  · subst hm1; refine ⟨1, zero_lt_one, fun {P U} _ {u p} _ {T} _ _ ↦ ?_⟩
    simp only [Nat.cast_one, sub_self, mul_zero, zero_div, Real.rpow_zero, mul_one, one_mul,
      show (1 : ℝ) / (2 - 1) = 1 by norm_num, Real.rpow_one, planarNormP_one_one, sobolevH_def]
    exact le_rfl
  · obtain ⟨C, hC_pos, hC⟩ := exists_planarNormP_one_le hm
    refine ⟨C, hC_pos, fun {P U} hU {u p} hsol {T} hT hsub ↦ ?_⟩
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    have hden : 0 < 2 * (m : ℝ) - 1 := by linarith
    have hp_pos : 0 < 2 * ((m : ℝ) - 1) / (2 * m - 1) := div_pos (by linarith) hden
    have hq_pos : 0 < 1 / (2 * (m : ℝ) - 1) := one_div_pos.mpr hden
    have hpq : 2 * ((m : ℝ) - 1) / (2 * m - 1) + 1 / (2 * m - 1) = 1 := by field_simp; ring
    have hP21 := hsol.continuousOn_planarNormP hU 2 zero_lt_one (by norm_num) hsub
    have hH1 : ContinuousOn (fun t ↦ sobolevH 1 (u t)) (Icc 0 T) := fun t ht ↦ by
      simpa only [sobolevH_def] using
        (hsol.hasDerivAt_unitSobolevEnergy hU (hsub ht) 1).continuousAt.continuousWithinAt
    have hmono := timeAvg_mono hT ((hsol.continuousOn_planarNormP hU 1 (m := (m : ℝ))
      (by linarith) (by norm_num; linarith) hsub).intervalIntegrable_of_Icc hT.le)
      ((((hP21.rpow_const fun _ _ ↦ Or.inr hp_pos.le).fun_mul (hH1.rpow_const
        fun _ _ ↦ Or.inr hq_pos.le)).const_mul C).intervalIntegrable_of_Icc hT.le)
      fun t ht ↦ (hC (u t) (hsol.u_periodic t (hsub ht)) (hsol.u_c2 (hsub ht))).trans_eq (by ring)
    rw [timeAvg_const_mul] at hmono
    exact (hmono.trans (mul_le_mul_of_nonneg_left (timeAvg_mul_rpow_le hT hp_pos hq_pos hpq hP21
      hH1 (fun _ _ ↦ planarNormP_nonneg 2 1 _) (fun _ _ ↦ sobolevH_nonneg 1 _))
      hC_pos.le)).trans_eq (by ring)

private lemma IsPeriodicITTSolutionOn.timeAvg_p1m_from_p21 {m : ℕ} (hm : 1 ≤ m) {C : ℝ}
    (hC_pos : 0 < C) {P U} (hU : IsOpen U) {u p} (hsol : IsPeriodicITTSolutionOn 2 P U u p)
    {T B21 : ℝ} (hT : 0 < T) (hsub : Icc 0 T ⊆ U)
    (hmul : timeAvg T (fun t ↦ planarNormP 1 m (u t)) ≤
      C * timeAvg T (fun t ↦ planarNormP 2 1 (u t)) ^ (2 * ((m : ℝ) - 1) / (2 * m - 1)) *
        timeAvg T (fun t ↦ sobolevH 1 (u t)) ^ (1 / (2 * (m : ℝ) - 1)))
    (h21 : timeAvg T (fun t ↦ planarNormP 2 1 (u t)) ≤ B21) :
    timeAvg T (fun t ↦ planarNormP 1 m (u t)) ≤ C * B21 ^ (2 * ((m : ℝ) - 1) / (2 * m - 1)) *
      (P.α₀ * P.activityParam * P.Re_ν + P.Re_ν * sobolevH 0 (u 0) / T) ^
        (1 / (2 * (m : ℝ) - 1)) := by
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : 0 < 2 * (m : ℝ) - 1 := by linarith
  have hP_nn := timeAvg_nonneg hT fun t _ ↦ planarNormP_nonneg 2 1 (u t)
  have hH1_nn := timeAvg_nonneg hT fun t _ ↦ sobolevH_nonneg 1 (u t)
  have hH1_le : timeAvg T (fun t ↦ sobolevH 1 (u t)) ≤
      P.α₀ * P.activityParam * P.Re_ν + P.Re_ν * sobolevH 0 (u 0) / T :=
    (hsol.timeAvg_sobolevH_one_le hU hT hsub).trans (add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (max_le (by linarith [sobolevH_nonneg 0 (u T)])
        (sobolevH_nonneg 0 (u 0))) P.Re_ν_pos.le) hT.le) _)
  exact hmul.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hP_nn h21
    (div_nonneg (mul_nonneg zero_le_two (by linarith)) hden.le)) hC_pos.le)
    (Real.rpow_le_rpow hH1_nn hH1_le (one_div_nonneg.mpr hden.le)) (Real.rpow_nonneg hH1_nn _)
    (mul_nonneg hC_pos.le (Real.rpow_nonneg (hP_nn.trans h21) _)))

/-- Unconditional finite-horizon `P_{1,m}` bound (`m \ge 1`) with explicit transients. -/
theorem exists_timeAvg_planarNormP_one_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ {P U}, IsOpen U → ∀ {u p}, IsPeriodicITTSolutionOn 2 P U u p →
      ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
        timeAvg T (fun t ↦ planarNormP 1 m (u t)) ≤
          C * (P.α₀ * P.Re_ν * Real.sqrt P.activityParam +
            Real.sqrt ((P.α₀ * P.Re_ν ^ 2 * sobolevH 0 (u 0) +
              P.Re_ν * sobolevH 1 (u 0) / 2) / T)) ^ (2 * ((m : ℝ) - 1) / (2 * m - 1)) *
            (P.α₀ * P.activityParam * P.Re_ν + P.Re_ν * sobolevH 0 (u 0) / T) ^
              (1 / (2 * (m : ℝ) - 1)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_timeAvg_planarNormP_one_le_mul hm
  exact ⟨C, hC_pos, fun {P U} hU {u p} hsol {T} hT hsub ↦ hsol.timeAvg_p1m_from_p21 hm hC_pos hU
    hT hsub (hC hU hsol hT hsub) (hsol.timeAvg_planarNormP_two_one_le_sharp hU hT hsub)⟩

/-- Finite-horizon supercritical `P_{1,m}` bound when `1 \le \alpha_0 \mathrm{Re}_\nu`
(`m \ge 1`). -/
theorem exists_timeAvg_planarNormP_one_le_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ {P U}, IsOpen U → ∀ {u p}, IsPeriodicITTSolutionOn 2 P U u p →
      ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U → 1 ≤ P.α₀ * P.Re_ν →
        timeAvg T (fun t ↦ planarNormP 1 m (u t)) ≤
          C * (Real.sqrt P.activityParam * (P.α₀ * P.Re_ν) ^ (3 / 2 : ℝ) +
            Real.sqrt ((P.α₀ * P.Re_ν ^ 2 * sobolevH 0 (u 0) +
              P.Re_ν * sobolevH 1 (u 0) / 2) / T)) ^ (2 * ((m : ℝ) - 1) / (2 * m - 1)) *
            (P.α₀ * P.activityParam * P.Re_ν + P.Re_ν * sobolevH 0 (u 0) / T) ^
              (1 / (2 * (m : ℝ) - 1)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_timeAvg_planarNormP_one_le hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨C, hC_pos, fun {P U} hU {u p} hsol {T} hT hsub hRe ↦ ?_⟩
  have hα := P.α₀_pos; have hν := P.Re_ν_pos; have hA := P.activityParam_pos
  have hpow := le_rpow_of_one_le hRe (by norm_num : (1 : ℝ) ≤ 3 / 2)
  exact (hC hU hsol hT hsub).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (add_le_add (by nlinarith [Real.sqrt_nonneg P.activityParam])
      le_rfl) (div_nonneg (mul_nonneg zero_le_two (by linarith)) (by linarith))) hC_pos.le)
    (Real.rpow_nonneg (add_nonneg (by positivity)
      (div_nonneg (mul_nonneg hν.le (sobolevH_nonneg 0 (u 0))) hT.le)) _))

/-- Sharp unconditional asymptotic `P_{1,m}` bound (`m \ge 1`). -/
theorem exists_limsup_timeAvg_planarNormP_one_le_sharp {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ {P U}, IsOpen U → ∀ {u p}, IsPeriodicITTSolutionOn 2 P U u p →
      Set.Ici (0 : ℝ) ⊆ U →
        Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP 1 m (u t))) Filter.atTop ≤
          C * (P.α₀ * P.Re_ν) * P.activityParam ^ ((m : ℝ) / (2 * m - 1)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_timeAvg_planarNormP_one_le hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hden0 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
  refine ⟨C, hC_pos, fun {P U} hU {u p} hsol hsub ↦ ?_⟩
  have hα := P.α₀_pos; have hν := P.Re_ν_pos; have hA := P.activityParam_pos
  refine (limsup_timeAvg_le_of_tendsto (fun hT ↦ timeAvg_nonneg hT fun _ _ ↦ planarNormP_nonneg 1
    m _) (fun hT ↦ hC hU hsol hT (fun _ hτ ↦ hsub hτ.1)) (((tendsto_const_nhds (x := C)).mul
      (tendsto_add_rpow_atTop (by positivity) (tendsto_sqrt_div_atTop_zero _))).mul
      (tendsto_add_rpow_atTop (by positivity) (tendsto_div_atTop_zero _)))).trans_eq ?_
  rw [Real.mul_rpow (mul_pos hα hν).le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul hA.le, show P.α₀ * P.activityParam * P.Re_ν = (P.α₀ * P.Re_ν) *
      P.activityParam by ring, Real.mul_rpow (mul_pos hα hν).le hA.le]
  calc _ = C * ((P.α₀ * P.Re_ν) ^ (2 * ((m : ℝ) - 1) / (2 * m - 1)) *
        (P.α₀ * P.Re_ν) ^ (1 / (2 * (m : ℝ) - 1))) *
      (P.activityParam ^ (1 / 2 * (2 * ((m : ℝ) - 1) / (2 * m - 1))) *
        P.activityParam ^ (1 / (2 * (m : ℝ) - 1))) := by ring
    _ = _ := by
        rw [← Real.rpow_add (mul_pos hα hν), ← Real.rpow_add hA,
          show 2 * ((m : ℝ) - 1) / (2 * m - 1) + 1 / (2 * m - 1) = 1 by field_simp; ring,
          Real.rpow_one]; congr 2; field_simp; ring

/-- Subcritical zero asymptotic limit for `\langle P_{1,m} \rangle_T` (`m \ge 2`). -/
theorem exists_limsup_timeAvg_planarNormP_one_eq_zero_of_lt {m : ℕ} (hm : 2 ≤ m) {P U}
    (hU : IsOpen U) {u p} (hsol : IsPeriodicITTSolutionOn 2 P U u p) (hsub : Set.Ici (0 : ℝ) ⊆ U)
    (hlt : P.α₀ * P.Re_ν < (2 * Real.pi) ^ 2) :
    Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP 1 m (u t))) Filter.atTop = 0 := by
  obtain ⟨C, hC_pos, hC⟩ := exists_timeAvg_planarNormP_one_le_mul (by omega : 1 ≤ m)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hp_pos : 0 < 2 * ((m : ℝ) - 1) / (2 * m - 1) := div_pos (by linarith) (by linarith)
  have hα := P.α₀_pos; have hν := P.Re_ν_pos; have hA := P.activityParam_pos
  let Ksub := P.Re_ν * sobolevH 1 (u 0) / (2 * (1 - P.α₀ * P.Re_ν / (2 * Real.pi) ^ 2))
  have hlimB : Tendsto (fun T : ℝ ↦ C * Real.sqrt (Ksub / T) ^ (2 * ((m : ℝ) - 1) / (2 * m - 1)) *
      (P.α₀ * P.activityParam * P.Re_ν + P.Re_ν * sobolevH 0 (u 0) / T) ^
        (1 / (2 * (m : ℝ) - 1))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((tendsto_const_nhds (x := C)).mul
      (tendsto_sqrt_div_rpow_zero Ksub hp_pos)).mul (tendsto_add_rpow_atTop (by positivity)
        (tendsto_div_atTop_zero _))
  exact (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimB
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
      timeAvg_nonneg hT fun _ _ ↦ planarNormP_nonneg 1 m _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
      hsol.timeAvg_p1m_from_p21 (by omega : 1 ≤ m) hC_pos hU hT (fun _ hτ ↦ hsub hτ.1)
        (hC hU hsol hT (fun _ hτ ↦ hsub hτ.1))
        ((hsol.timeAvg_planarNormP_two_one_le_subcrit hU hT (fun _ hτ ↦ hsub hτ.1) hlt).trans_eq
          (by dsimp only [Ksub]; rw [div_div])))).limsup_eq

/-- Unconditional asymptotic `P_{1,m}` bound (`m \ge 1`). -/
theorem exists_limsup_timeAvg_planarNormP_one_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > 0, ∀ {P U}, IsOpen U → ∀ {u p}, IsPeriodicITTSolutionOn 2 P U u p →
      Set.Ici (0 : ℝ) ⊆ U →
        Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP 1 m (u t))) Filter.atTop ≤
          C * (P.α₀ * P.Re_ν) ^ ((3 * (m : ℝ) - 2) / (2 * m - 1)) *
            P.activityParam ^ ((m : ℝ) / (2 * m - 1)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_limsup_timeAvg_planarNormP_one_le_sharp hm
  refine ⟨C, hC_pos, fun {P U} hU {u p} hsol hsub ↦ ?_⟩
  by_cases hm1 : m = 1
  · subst hm1; simpa only [Nat.cast_one, show (3 * (1 : ℝ) - 2) / (2 * 1 - 1) = 1 by norm_num,
      Real.rpow_one] using hC hU hsol hsub
  · have hm2 : 2 ≤ m := by omega
    rcases lt_or_ge (P.α₀ * P.Re_ν) ((2 * Real.pi) ^ 2) with hlt | hge
    · rw [exists_limsup_timeAvg_planarNormP_one_eq_zero_of_lt hm2 hU hsol hsub hlt]
      exact mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg
        (mul_pos P.α₀_pos P.Re_ν_pos).le _)) (Real.rpow_nonneg P.activityParam_nonneg _)
    · have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      exact (hC hU hsol hsub).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_rpow_of_one_le (by nlinarith [Real.two_le_pi]) ((one_le_div (by linarith)).mpr
          (by linarith))) hC_pos.le) (Real.rpow_nonneg P.activityParam_nonneg _))

/-- Critical Sobolev refutation: `H^2(\mathbb{T}^2) \not\hookrightarrow
W^{1,\infty}(\mathbb{T}^2)` for solenoidal fields. -/
theorem not_exists_unitSupNorm_grad_le_h2_planar :
    ∀ M > 0, ∃ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsPeriodicZeroMean 1 u ∧ ContDiff ℝ ∞ u ∧ (∀ x, TauCeti.PDE.pointwiseDiv u x = 0) ∧
        0 < sobolevH 2 u ∧ M * Real.sqrt (sobolevH 2 u) < unitSupNorm (iteratedGradHSNorm 1 u) :=
  fun M hM ↦ by simpa only [sobolevH_apply] using not_exists_unitSupNorm_grad_le_h2_solenoidal M hM

/-! ### 3. Planar `P_{0,m}` Hierarchy (`m > 2`) -/

private lemma planar_zero_exponents {m : ℝ} (hm : 2 < m) :
    0 < 2 * m / (m - 1) ∧ 2 * m / (m - 1) ≤ 4 ∧ 0 < 2 * (m - 2) / (3 * (m - 1)) ∧
    0 < (m + 1) / (3 * (m - 1)) ∧ 2 * (m - 2) / (3 * (m - 1)) + (m + 1) / (3 * (m - 1)) = 1 ∧
    (0 < m / (2 * (m - 1)) ∧ m / (2 * (m - 1)) ≤ 1) ∧
    0 < (m - 2) / (m - 1) ∧ 2 * (m - 2) / (3 * (m - 1)) ≤ (m - 2) / (m - 1) := by
  have hm_pos : 0 < m := by linarith
  have hm1 : 0 < m - 1 := by linarith
  have hm2 : 0 < m - 2 := by linarith
  refine ⟨by positivity, (div_le_iff₀ hm1).mpr (by linarith), by positivity, by positivity,
    by field_simp; ring, ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩,
    by positivity, (div_le_div_iff₀ (by positivity) hm1).mpr (by nlinarith)⟩
private lemma planar_zero_base_eqs {C₀ m : ℝ} (hC₀_pos : 0 < C₀) (hm : 2 < m)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    let a : ℝ := (m - 2) / (3 * m); let r : ℝ := 2 * m / (m - 1)
    C₀ ^ (3 * a * r) ≤ (max C₀ 1) ^ (2 : ℝ) ∧
    ((unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ a * unitLpNorm 4 u ^ (1 - a)) ^ r =
      planarNormP 2 1 u ^ (2 * (m - 2) / (3 * (m - 1))) *
        (∫ x in unitPeriodicBox 2, ‖u x‖ ^ (4 : ℝ)) ^ ((m + 1) / (3 * (m - 1))) ∧
    unitLpNorm 4 u ^ r = (∫ x in unitPeriodicBox 2, ‖u x‖ ^ (4 : ℝ)) ^ (m / (2 * (m - 1))) := by
  have hm_pos : 0 < m := by linarith
  have hm1 : 0 < m - 1 := by linarith
  have hH2 := unitSobolevEnergy_nonneg 2 u; have hL4 := unitLpNorm_nonneg 4 u
  intro a r; refine ⟨?_, ?_, ?_⟩
  · have hexp : 3 * a * r ≤ 2 := by
      rw [show 3 * a * r = 2 * (m - 2) / (m - 1) by dsimp only [a, r]; field_simp [hm_pos.ne'],
        div_le_iff₀ hm1]; linarith
    exact (Real.rpow_le_rpow hC₀_pos.le (le_max_left C₀ 1) (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (le_max_right C₀ 1) hexp)
  · rw [Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg hH2 _) _) (Real.rpow_nonneg hL4 _),
      ← Real.rpow_mul (Real.rpow_nonneg hH2 _), ← Real.rpow_mul hL4, sobolevH_two_rpow,
      unitLpNorm_four_rpow]
    congr 2; · dsimp only [a, r]; field_simp [hm_pos.ne']
    · dsimp only [a, r]; field_simp [hm_pos.ne']; ring
  · rw [unitLpNorm_four_rpow]; congr 1; dsimp only [r]; field_simp [hm_pos.ne']; ring

/-- Pointwise zero-mean `m`-uniform planar `P_{0,m}` interpolation (`m > 2`). -/
theorem exists_planarNormP_zero_le_of_zeroMean :
    ∃ C > 0, ∀ {m : ℝ}, 2 < m → ∀ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsPeriodicZeroMean 1 u → ContDiff ℝ 2 u →
        planarNormP 0 m u ≤
          C * planarNormP 2 1 u ^ (2 * (m - 2) / (3 * (m - 1))) *
            (∫ x in unitPeriodicBox 2, ‖u x‖ ^ (4 : ℝ)) ^ ((m + 1) / (3 * (m - 1))) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_unitLpNorm_two_mul_le_h2_l4_of_zeroMean (k := 2)
  refine ⟨(max C₀ 1) ^ (2 : ℝ), by positivity, fun {m} hm u hu_zm hu_cd ↦ ?_⟩
  obtain ⟨hr_pos, _⟩ := planar_zero_exponents hm
  obtain ⟨hC_le, hX_eq, _⟩ := planar_zero_base_eqs hC₀_pos hm u
  have hpow := Real.rpow_le_rpow (unitLpNorm_nonneg _ _) (hC₀ hm u hu_zm hu_cd) hr_pos.le
  rw [← planarNormP_zero_eq, mul_assoc (C₀ ^ _), Real.mul_rpow (Real.rpow_nonneg hC₀_pos.le _)
    (mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (unitSobolevEnergy_nonneg 2 u) _) _)
      (Real.rpow_nonneg (unitLpNorm_nonneg 4 u) _)), ← Real.rpow_mul hC₀_pos.le, hX_eq] at hpow
  exact (hpow.trans (mul_le_mul_of_nonneg_right hC_le (mul_nonneg (Real.rpow_nonneg
    (planarNormP_nonneg 2 1 u) _) (Real.rpow_nonneg (l4Int_nonneg u) _)))).trans_eq
    (mul_assoc _ _ _).symm

/-- Pointwise arbitrary-mean `m`-uniform planar `P_{0,m}` interpolation (`m > 2`). -/
theorem exists_planarNormP_zero_le :
    ∃ C > 0, ∀ {m : ℝ}, 2 < m → ∀ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ 2 u →
        planarNormP 0 m u ≤
          C * (planarNormP 2 1 u ^ (2 * (m - 2) / (3 * (m - 1))) *
              (∫ x in unitPeriodicBox 2, ‖u x‖ ^ (4 : ℝ)) ^ ((m + 1) / (3 * (m - 1))) +
            (∫ x in unitPeriodicBox 2, ‖u x‖ ^ (4 : ℝ)) ^ (m / (2 * (m - 1)))) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_unitLpNorm_two_mul_le_h2_l4 (k := 2)
  refine ⟨16 * (max C₀ 1) ^ (2 : ℝ), by positivity, fun {m} hm u hu_per hu_cd ↦ ?_⟩
  obtain ⟨hr_pos, hr_le4, _⟩ := planar_zero_exponents hm
  obtain ⟨hC_le, hX_eq, hL4_2⟩ := planar_zero_base_eqs hC₀_pos hm u
  have hpow := Real.rpow_le_rpow (unitLpNorm_nonneg _ _) (hC₀ hm u hu_per hu_cd) hr_pos.le
  have hX_nn : 0 ≤ (unitSobolevEnergy 2 u ^ (1 / 2 : ℝ)) ^ ((m - 2) / (3 * m)) *
      unitLpNorm 4 u ^ (1 - (m - 2) / (3 * m)) := mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg
    (unitSobolevEnergy_nonneg 2 u) _) _) (Real.rpow_nonneg (unitLpNorm_nonneg 4 u) _)
  have hsum := rpow_add_le_two_pow_mul hX_nn (unitLpNorm_nonneg 4 u) hr_pos.le
  rw [← planarNormP_zero_eq, Real.mul_rpow (Real.rpow_nonneg hC₀_pos.le _)
    (add_nonneg hX_nn (unitLpNorm_nonneg 4 u)), ← Real.rpow_mul hC₀_pos.le] at hpow
  rw [hX_eq, hL4_2] at hsum
  have h2r_le : (2 : ℝ) ^ (2 * m / (m - 1)) ≤ 16 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_le4).trans_eq (by norm_num)
  have hln := l4Int_nonneg u; have hpn := planarNormP_nonneg 2 1 u
  have hrhs_nn : 0 ≤ planarNormP 2 1 u ^ (2 * (m - 2) / (3 * (m - 1))) *
      (∫ x in unitPeriodicBox 2, ‖u x‖ ^ (4 : ℝ)) ^ ((m + 1) / (3 * (m - 1))) +
      (∫ x in unitPeriodicBox 2, ‖u x‖ ^ (4 : ℝ)) ^ (m / (2 * (m - 1))) :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg hpn _) (Real.rpow_nonneg hln _))
      (Real.rpow_nonneg hln _)
  exact ((hpow.trans (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hC₀_pos.le _))).trans
    (mul_le_mul hC_le (mul_le_mul_of_nonneg_right h2r_le hrhs_nn)
      (mul_nonneg (Real.rpow_nonneg zero_le_two _) hrhs_nn) (by positivity))).trans_eq (by ring)

/-- Zero-mean finite-horizon `P_{0,m}` bound (`m > 2`) with explicit transients. -/
theorem exists_timeAvg_planarNormP_zero_le_of_zeroMean :
    ∃ C > 0, ∀ {m : ℝ}, 2 < m → ∀ {P U}, IsOpen U → ∀ {u p}, IsPeriodicITTSolutionOn 2 P U u p →
      (∀ t ∈ U, IsPeriodicZeroMean 1 (u t)) → ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
        timeAvg T (fun t ↦ planarNormP 0 m (u t)) ≤
          C * (P.α₀ * P.Re_ν * Real.sqrt P.activityParam +
            Real.sqrt ((P.α₀ * P.Re_ν ^ 2 * sobolevH 0 (u 0) +
              P.Re_ν * sobolevH 1 (u 0) / 2) / T)) ^ (2 * (m - 2) / (3 * (m - 1))) *
            (P.activityParam ^ 2 + sobolevH 0 (u 0) / (P.Re_β * T)) ^
              ((m + 1) / (3 * (m - 1))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_planarNormP_zero_le_of_zeroMean
  refine ⟨C, hC_pos, fun {m} hm {P U} hU {u p} hsol huzm {T} hT hsub ↦ ?_⟩
  obtain ⟨_, _, hp_pos, hq_pos, hpq, _⟩ := planar_zero_exponents hm
  exact (hsol.timeAvg_p21_l4 hU hC_pos.le le_rfl hp_pos hq_pos hpq zero_lt_one le_rfl hT hsub
    (hsol.timeAvg_planarNormP_two_one_le_sharp hU hT hsub) (hsol.continuousOn_planarNormP_zero hU hm
      hsub) fun t ht ↦ (hC hm (u t) (huzm t (hsub ht)) (hsol.u_c2 (hsub ht))).trans_eq
      (by ring)).trans_eq (by ring)

/-- Arbitrary-mean finite-horizon `P_{0,m}` bound (`m > 2`) with explicit transients. -/
theorem exists_timeAvg_planarNormP_zero_le :
    ∃ C > 0, ∀ {m : ℝ}, 2 < m → ∀ {P U}, IsOpen U → ∀ {u p}, IsPeriodicITTSolutionOn 2 P U u p →
      ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
        timeAvg T (fun t ↦ planarNormP 0 m (u t)) ≤
          C * ((P.α₀ * P.Re_ν * Real.sqrt P.activityParam +
            Real.sqrt ((P.α₀ * P.Re_ν ^ 2 * sobolevH 0 (u 0) +
              P.Re_ν * sobolevH 1 (u 0) / 2) / T)) ^ (2 * (m - 2) / (3 * (m - 1))) *
            (P.activityParam ^ 2 + sobolevH 0 (u 0) / (P.Re_β * T)) ^
              ((m + 1) / (3 * (m - 1))) +
            (P.activityParam ^ 2 + sobolevH 0 (u 0) / (P.Re_β * T)) ^
              (m / (2 * (m - 1)))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_planarNormP_zero_le
  refine ⟨C, hC_pos, fun {m} hm {P U} hU {u p} hsol {T} hT hsub ↦ ?_⟩
  obtain ⟨_, _, hp_pos, hq_pos, hpq, ⟨hr0, hr1⟩, _⟩ := planar_zero_exponents hm
  exact (hsol.timeAvg_p21_l4 hU hC_pos.le zero_le_one hp_pos hq_pos hpq hr0 hr1 hT hsub
    (hsol.timeAvg_planarNormP_two_one_le_sharp hU hT hsub) (hsol.continuousOn_planarNormP_zero hU hm
      hsub) fun t ht ↦ (hC hm (u t) (hsol.u_periodic t (hsub ht)) (hsol.u_c2 (hsub ht))).trans_eq
      (by ring)).trans_eq (by ring)

/-- Sharp zero-mean asymptotic `P_{0,m}` bound (`m > 2`). -/
theorem exists_limsup_timeAvg_planarNormP_zero_le_sharp_of_zeroMean :
    ∃ C > 0, ∀ {m : ℝ}, 2 < m → ∀ {P U}, IsOpen U → ∀ {u p}, IsPeriodicITTSolutionOn 2 P U u p →
      (∀ t ∈ U, IsPeriodicZeroMean 1 (u t)) → Set.Ici (0 : ℝ) ⊆ U →
        Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP 0 m (u t))) Filter.atTop ≤
          C * P.activityParam ^ (m / (m - 1)) *
            (P.α₀ * P.Re_ν) ^ (2 * (m - 2) / (3 * (m - 1))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_planarNormP_zero_le_of_zeroMean
  refine ⟨C, hC_pos, fun {m} hm {P U} hU {u p} hsol huzm hsub ↦ ?_⟩
  have hm1 : m - 1 ≠ 0 := by linarith
  obtain ⟨_, _, hp_pos, hq_pos, hpq, _⟩ := planar_zero_exponents hm
  refine (hsol.limsup_p21_l4 hU hsub hC_pos.le le_rfl hp_pos hq_pos hpq zero_lt_one le_rfl
    (fun _ ↦ planarNormP_nonneg 0 m _) (fun {T} _ ↦ hsol.continuousOn_planarNormP_zero hU hm
      fun _ hτ ↦ hsub hτ.1) fun t ht ↦
        (hC hm (u t) (huzm t (hsub ht)) (hsol.u_c2 (hsub ht))).trans_eq (by ring)).trans_eq ?_
  rw [zero_mul, add_zero, mul_assoc, show 2 * (m - 2) / (3 * (m - 1)) / 2 +
    2 * ((m + 1) / (3 * (m - 1))) = m / (m - 1) by field_simp; ring]

/-- Zero-mean asymptotic `P_{0,m}` bound (`m > 2`). -/
theorem exists_limsup_timeAvg_planarNormP_zero_le_of_zeroMean :
    ∃ C > 0, ∀ {m : ℝ}, 2 < m → ∀ {P U}, IsOpen U → ∀ {u p}, IsPeriodicITTSolutionOn 2 P U u p →
      (∀ t ∈ U, IsPeriodicZeroMean 1 (u t)) → Set.Ici (0 : ℝ) ⊆ U →
        Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP 0 m (u t))) Filter.atTop ≤
          C * P.activityParam ^ (m / (m - 1)) * (P.α₀ * P.Re_ν) ^ ((m - 2) / (m - 1)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_planarNormP_zero_le_of_zeroMean
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_limsup_timeAvg_planarNormP_zero_le_sharp_of_zeroMean
  refine ⟨max C₀ C₁, lt_of_lt_of_le hC₀_pos (le_max_left _ _),
    fun {m} hm {P U} hU {u p} hsol huzm hsub ↦ ?_⟩
  obtain ⟨_, _, hp_pos, hq_pos, hpq, _, _, hexp⟩ := planar_zero_exponents hm
  rcases lt_or_ge (P.α₀ * P.Re_ν) ((2 * Real.pi) ^ 2) with hlt | hge
  · refine (hsol.limsup_p21_l4_le_of_lt hU hsub hlt hC₀_pos.le hp_pos hq_pos hpq
      (fun _ ↦ planarNormP_nonneg 0 m _) (fun {T} _ ↦ hsol.continuousOn_planarNormP_zero hU hm
        fun _ hτ ↦ hsub hτ.1) fun t ht ↦
          hC₀ hm (u t) (huzm t (hsub ht)) (hsol.u_c2 (hsub ht))).trans ?_
    have hα := P.α₀_pos; have hν := P.Re_ν_pos; have hA := P.activityParam_pos; positivity
  · exact (hC₁ hm hU hsol huzm hsub).trans (mul_le_mul (mul_le_mul_of_nonneg_right
      (le_max_right C₀ C₁) (Real.rpow_nonneg P.activityParam_nonneg _))
      (Real.rpow_le_rpow_of_exponent_le (by nlinarith [Real.two_le_pi]) hexp)
      (Real.rpow_nonneg (mul_pos P.α₀_pos P.Re_ν_pos).le _) (mul_nonneg
        (le_trans hC₀_pos.le (le_max_left _ _)) (Real.rpow_nonneg P.activityParam_nonneg _)))

/-- Sharp unconditional arbitrary-mean asymptotic `P_{0,m}` bound (`m > 2`). -/
theorem exists_limsup_timeAvg_planarNormP_zero_le_sharp :
    ∃ C > 0, ∀ {m : ℝ}, 2 < m → ∀ {P U}, IsOpen U → ∀ {u p}, IsPeriodicITTSolutionOn 2 P U u p →
      Set.Ici (0 : ℝ) ⊆ U →
        Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP 0 m (u t))) Filter.atTop ≤
          C * P.activityParam ^ (m / (m - 1)) *
            ((P.α₀ * P.Re_ν) ^ (2 * (m - 2) / (3 * (m - 1))) + 1) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_planarNormP_zero_le
  refine ⟨C, hC_pos, fun {m} hm {P U} hU {u p} hsol hsub ↦ ?_⟩
  have hm1 : m - 1 ≠ 0 := by linarith
  obtain ⟨_, _, hp_pos, hq_pos, hpq, ⟨hr0, hr1⟩, _⟩ := planar_zero_exponents hm
  refine (hsol.limsup_p21_l4 hU hsub hC_pos.le zero_le_one hp_pos hq_pos hpq hr0 hr1
    (fun _ ↦ planarNormP_nonneg 0 m _) (fun {T} _ ↦ hsol.continuousOn_planarNormP_zero hU hm
      fun _ hτ ↦ hsub hτ.1) fun t ht ↦
        (hC hm (u t) (hsol.u_periodic t (hsub ht)) (hsol.u_c2 (hsub ht))).trans_eq
          (by ring)).trans_eq ?_
  rw [one_mul, show 2 * (m - 2) / (3 * (m - 1)) / 2 + 2 * ((m + 1) / (3 * (m - 1))) = m / (m - 1)
    by field_simp; ring, show 2 * (m / (2 * (m - 1))) = m / (m - 1) by field_simp]; ring

/-- Arbitrary-mean asymptotic `P_{0,m}` bound (`m > 2`) when `1 \le \alpha_0 \mathrm{Re}_\nu`. -/
theorem exists_limsup_timeAvg_planarNormP_zero_le_of_one_le :
    ∃ C > 0, ∀ {m : ℝ}, 2 < m → ∀ {P U}, IsOpen U → 1 ≤ P.α₀ * P.Re_ν →
      ∀ {u p}, IsPeriodicITTSolutionOn 2 P U u p → Set.Ici (0 : ℝ) ⊆ U →
        Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP 0 m (u t))) Filter.atTop ≤
          C * P.activityParam ^ (m / (m - 1)) * (P.α₀ * P.Re_ν) ^ ((m - 2) / (m - 1)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_limsup_timeAvg_planarNormP_zero_le_sharp
  refine ⟨2 * C, by positivity, fun {m} hm {P U} hU hRe {u p} hsol hsub ↦ ?_⟩
  obtain ⟨_, _, _, _, _, _, hexp_pos, hexp_le⟩ := planar_zero_exponents hm
  have hsum : (P.α₀ * P.Re_ν) ^ (2 * (m - 2) / (3 * (m - 1))) + 1 ≤
      2 * (P.α₀ * P.Re_ν) ^ ((m - 2) / (m - 1)) := by
    linarith [Real.one_le_rpow hRe hexp_pos.le, Real.rpow_le_rpow_of_exponent_le hRe hexp_le]
  exact ((hC hm hU hsol hsub).trans (mul_le_mul_of_nonneg_left hsum
    (mul_nonneg hC_pos.le (Real.rpow_nonneg P.activityParam_nonneg _)))).trans_eq (by ring)

/-- Unconditional arbitrary-mean asymptotic `P_{0,m}` bound (`m > 2`) valid for all `P`. -/
theorem exists_limsup_timeAvg_planarNormP_zero_le :
    ∃ C > 0, ∀ {m : ℝ}, 2 < m → ∀ {P U}, IsOpen U → ∀ {u p}, IsPeriodicITTSolutionOn 2 P U u p →
      Set.Ici (0 : ℝ) ⊆ U →
        Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormP 0 m (u t))) Filter.atTop ≤
          C * P.activityParam ^ (m / (m - 1)) *
            max ((P.α₀ * P.Re_ν) ^ ((m - 2) / (m - 1))) 1 := by
  obtain ⟨C, hC_pos, hC⟩ := exists_limsup_timeAvg_planarNormP_zero_le_sharp
  refine ⟨2 * C, by positivity, fun {m} hm {P U} hU {u p} hsol hsub ↦ ?_⟩
  obtain ⟨_, _, hp_pos, _, _, _, _, hexp_le⟩ := planar_zero_exponents hm
  exact ((hC hm hU hsol hsub).trans (mul_le_mul_of_nonneg_left (rpow_add_one_le_max
    (mul_pos P.α₀_pos P.Re_ν_pos) hp_pos hexp_le) (mul_nonneg hC_pos.le
      (Real.rpow_nonneg P.activityParam_nonneg _)))).trans_eq (by ring)

/-! ### 4. Planar `\|u\|_\infty^2` and `P_{0,\infty}` Bounds -/

private lemma unitSobolev_unitLp4_sq (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    (unitSobolevEnergy 2 u ^ (1 / 6 : ℝ) * unitLpNorm 4 u ^ (2 / 3 : ℝ)) ^ 2 =
      planarNormP 2 1 u ^ (2 / 3 : ℝ) *
        (∫ x in unitPeriodicBox 2, ‖u x‖ ^ (4 : ℝ)) ^ (1 / 3 : ℝ) := by
  have hH2 := unitSobolevEnergy_nonneg 2 u; have hL4 := unitLpNorm_nonneg 4 u
  rw [mul_pow, ← Real.rpow_natCast (unitSobolevEnergy 2 u ^ _) 2, ← Real.rpow_mul hH2,
    show (1 / 6 : ℝ) * (2 : ℕ) = (1 / 2 : ℝ) * (2 / 3 : ℝ) by norm_num, Real.rpow_mul hH2,
    sobolevH_two_rpow, ← Real.rpow_natCast (unitLpNorm 4 u ^ _) 2, ← Real.rpow_mul hL4,
    unitLpNorm_four_rpow, show (2 / 3 : ℝ) * (2 : ℕ) / 4 = 1 / 3 by norm_num]
private lemma unitSupNorm_sq_le :
    ∃ C > 0, ∀ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      IsSpatiallyPeriodic 1 u → ContDiff ℝ 2 u →
        unitSupNorm u ^ 2 ≤ C * (planarNormP 2 1 u ^ (2 / 3 : ℝ) *
          (∫ x in unitPeriodicBox 2, ‖u x‖ ^ (4 : ℝ)) ^ (1 / 3 : ℝ) +
          (∫ x in unitPeriodicBox 2, ‖u x‖ ^ (4 : ℝ)) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_unitSupNorm_le_h2_l4 (k := 2)
  refine ⟨2 * C ^ 2, by positivity, fun u hu_per hu_cd ↦ ?_⟩
  let a := unitSobolevEnergy 2 u ^ (1 / 6 : ℝ) * unitLpNorm 4 u ^ (2 / 3 : ℝ)
  let b := unitLpNorm 4 u
  have hsq := (pow_le_pow_left₀ (unitSupNorm_nonneg u) (hC u hu_per hu_cd) 2).trans_eq
    (mul_pow _ _ 2)
  refine (hsq.trans (mul_le_mul_of_nonneg_left
    (by nlinarith [sq_nonneg (a - b)] : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2))
    (sq_nonneg C))).trans_eq ?_
  dsimp only [a, b]
  rw [unitSobolev_unitLp4_sq, ← Real.rpow_natCast (unitLpNorm 4 u) 2, unitLpNorm_four_rpow,
    show ((2 : ℕ) : ℝ) / 4 = 1 / 2 by norm_num]; ring

/-- Unconditional finite-horizon `\|u\|_\infty^2` bound for arbitrary spatial mean. -/
theorem exists_timeAvg_unitSupNorm_sq_two_le :
    ∃ C > 0, ∀ {P U}, IsOpen U → ∀ {u p}, IsPeriodicITTSolutionOn 2 P U u p →
      ∀ {T : ℝ}, 0 < T → Set.Icc 0 T ⊆ U →
        timeAvg T (fun t ↦ unitSupNorm (u t) ^ 2) ≤
          C * ((P.α₀ * P.Re_ν * Real.sqrt P.activityParam +
            Real.sqrt ((P.α₀ * P.Re_ν ^ 2 * sobolevH 0 (u 0) +
              P.Re_ν * sobolevH 1 (u 0) / 2) / T)) ^ (2 / 3 : ℝ) *
            (P.activityParam ^ 2 + sobolevH 0 (u 0) / (P.Re_β * T)) ^ (1 / 3 : ℝ) +
            (P.activityParam ^ 2 + sobolevH 0 (u 0) / (P.Re_β * T)) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC_pos, hC⟩ := unitSupNorm_sq_le
  exact ⟨C, hC_pos, fun {P U} hU {u p} hsol {T} hT hsub ↦
    (hsol.timeAvg_p21_l4 (p := 2 / 3) (q := 1 / 3) (r := 1 / 2) hU hC_pos.le zero_le_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hT hsub
      (hsol.timeAvg_planarNormP_two_one_le_sharp hU hT hsub)
      (hsol.continuousOn_unitSupNorm_sq hU hsub) fun t ht ↦
        (hC (u t) (hsol.u_periodic t (hsub ht)) (hsol.u_c2 (hsub ht))).trans_eq
          (by ring)).trans_eq (by ring)⟩

/-- Sharp unconditional arbitrary-mean asymptotic bound on `\langle \|u\|_\infty^2 \rangle_T`. -/
theorem exists_limsup_timeAvg_unitSupNorm_sq_two_le_sharp :
    ∃ C > 0, ∀ {P U}, IsOpen U → ∀ {u p}, IsPeriodicITTSolutionOn 2 P U u p →
      Set.Ici (0 : ℝ) ⊆ U →
        Filter.limsup (fun T ↦ timeAvg T (fun t ↦ unitSupNorm (u t) ^ 2)) Filter.atTop ≤
          C * (P.activityParam * (P.α₀ * P.Re_ν) ^ (2 / 3 : ℝ) + P.activityParam) := by
  obtain ⟨C, hC_pos, hC⟩ := unitSupNorm_sq_le
  refine ⟨C, hC_pos, fun {P U} hU {u p} hsol hsub ↦ ?_⟩
  refine (hsol.limsup_p21_l4 (r := 1 / 2) hU hsub hC_pos.le zero_le_one
    (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num) (by norm_num)
    (by norm_num) (fun _ ↦ sq_nonneg _) (fun {T} _ ↦ hsol.continuousOn_unitSupNorm_sq hU
      fun _ hτ ↦ hsub hτ.1) fun t ht ↦
        (hC (u t) (hsol.u_periodic t (hsub ht)) (hsol.u_c2 (hsub ht))).trans_eq
          (by ring)).trans_eq ?_
  norm_num

/-- Zero-mean asymptotic bound on `\langle \|u\|_\infty^2 \rangle_T`. -/
theorem exists_limsup_timeAvg_unitSupNorm_sq_two_le_of_zeroMean :
    ∃ C > 0, ∀ {P U}, IsOpen U → ∀ {u p}, IsPeriodicITTSolutionOn 2 P U u p →
      (∀ t ∈ U, IsPeriodicZeroMean 1 (u t)) → Set.Ici (0 : ℝ) ⊆ U →
        Filter.limsup (fun T ↦ timeAvg T (fun t ↦ unitSupNorm (u t) ^ 2)) Filter.atTop ≤
          C * P.α₀ * P.activityParam * P.Re_ν := by
  obtain ⟨C, hC_pos, hC⟩ := exists_unitSupNorm_le_h2_l4_of_zeroMean (k := 2)
  refine ⟨C ^ 2, sq_pos_of_pos hC_pos, fun {P U} hU {u p} hsol huzm hsub ↦ ?_⟩
  have hα := P.α₀_pos; have hν := P.Re_ν_pos; have hA := P.activityParam_pos
  have hpt : ∀ t ∈ Ici (0 : ℝ), unitSupNorm (u t) ^ 2 ≤
      C ^ 2 * planarNormP 2 1 (u t) ^ (2 / 3 : ℝ) *
        (∫ x in unitPeriodicBox 2, ‖u t x‖ ^ (4 : ℝ)) ^ (1 / 3 : ℝ) := fun t ht ↦ by
    have hsq := pow_le_pow_left₀ (unitSupNorm_nonneg _) (hC (u t) (huzm t (hsub ht))
      (hsol.u_c2 (hsub ht))) 2
    rw [mul_pow, mul_pow C, mul_assoc (C ^ 2), ← mul_pow, unitSobolev_unitLp4_sq] at hsq
    exact hsq.trans_eq (mul_assoc _ _ _).symm
  rcases lt_or_ge (P.α₀ * P.Re_ν) ((2 * Real.pi) ^ 2) with hlt | hge
  · exact (hsol.limsup_p21_l4_le_of_lt (p := 2 / 3) (q := 1 / 3) hU hsub hlt (sq_nonneg C)
      (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ sq_nonneg _)
      (fun {T} _ ↦ hsol.continuousOn_unitSupNorm_sq hU fun _ hτ ↦ hsub hτ.1) hpt).trans
      (by positivity)
  · have hls := hsol.limsup_p21_l4 (c := 0) (p := 2 / 3) (q := 1 / 3) (r := 1) hU hsub
      (sq_nonneg C) le_rfl (by norm_num) (by norm_num) (by norm_num) zero_lt_one le_rfl
      (fun _ ↦ sq_nonneg _) (fun {T} _ ↦ hsol.continuousOn_unitSupNorm_sq hU
        fun _ hτ ↦ hsub hτ.1) fun t ht ↦ (hpt t ht).trans_eq (by ring)
    rw [zero_mul, add_zero, show (2 / 3 : ℝ) / 2 + 2 * (1 / 3 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hls
    have hpow := rpow_le_of_one_le (by nlinarith [Real.two_le_pi] : 1 ≤ P.α₀ * P.Re_ν)
      (by norm_num : (2 / 3 : ℝ) ≤ 1)
    exact (hls.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hA.le)
      (sq_nonneg C))).trans_eq (by ring)

/-- Arbitrary-mean asymptotic bound on `\langle \|u\|_\infty^2 \rangle_T` when
`1 \le \alpha_0 \mathrm{Re}_\nu`. -/
theorem exists_limsup_timeAvg_unitSupNorm_sq_two_le_of_one_le :
    ∃ C > 0, ∀ {P U}, IsOpen U → 1 ≤ P.α₀ * P.Re_ν → ∀ {u p}, IsPeriodicITTSolutionOn 2 P U u p →
      Set.Ici (0 : ℝ) ⊆ U →
        Filter.limsup (fun T ↦ timeAvg T (fun t ↦ unitSupNorm (u t) ^ 2)) Filter.atTop ≤
          C * P.α₀ * P.activityParam * P.Re_ν := by
  obtain ⟨C, hC_pos, hC⟩ := exists_limsup_timeAvg_unitSupNorm_sq_two_le_sharp
  refine ⟨2 * C, by positivity, fun {P U} hU hRe {u p} hsol hsub ↦ ?_⟩
  have hpow := rpow_le_of_one_le hRe (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have hsum : P.activityParam * (P.α₀ * P.Re_ν) ^ (2 / 3 : ℝ) + P.activityParam ≤
      2 * (P.activityParam * (P.α₀ * P.Re_ν)) := by
    linarith [mul_le_mul_of_nonneg_left hpow P.activityParam_nonneg,
      mul_le_mul_of_nonneg_left hRe P.activityParam_nonneg]
  exact ((hC hU hsol hsub).trans (mul_le_mul_of_nonneg_left hsum hC_pos.le)).trans_eq (by ring)

/-- Unconditional arbitrary-mean asymptotic bound on `\langle P_{0,\infty} \rangle_T =
\langle \|u\|_\infty^2 \rangle_T` valid for all `P`. -/
theorem exists_limsup_timeAvg_unitSupNorm_sq_two_le :
    ∃ C > 0, ∀ {P U}, IsOpen U → ∀ {u p}, IsPeriodicITTSolutionOn 2 P U u p →
      Set.Ici (0 : ℝ) ⊆ U →
        Filter.limsup (fun T ↦ timeAvg T (fun t ↦ planarNormPInfty 0 (u t))) Filter.atTop ≤
          C * max (P.α₀ * P.Re_ν) 1 * P.activityParam := by
  obtain ⟨C, hC_pos, hC⟩ := exists_limsup_timeAvg_unitSupNorm_sq_two_le_sharp
  refine ⟨2 * C, by positivity, fun {P U} hU {u p} hsol hsub ↦ ?_⟩
  simp_rw [planarNormPInfty_zero_eq]
  have hmax := rpow_add_one_le_max (mul_pos P.α₀_pos P.Re_ν_pos) (by norm_num : (0 : ℝ) < 2 / 3)
    (by norm_num : (2 / 3 : ℝ) ≤ 1)
  rw [Real.rpow_one] at hmax
  have hsum : P.activityParam * (P.α₀ * P.Re_ν) ^ (2 / 3 : ℝ) + P.activityParam ≤
      2 * (max (P.α₀ * P.Re_ν) 1 * P.activityParam) := by nlinarith [P.activityParam_nonneg]
  exact ((hC hU hsol hsub).trans (mul_le_mul_of_nonneg_left hsum hC_pos.le)).trans_eq (by ring)

end Papers.arxiv_2206_00414

end
