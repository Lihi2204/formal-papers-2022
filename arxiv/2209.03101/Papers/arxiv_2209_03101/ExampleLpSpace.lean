module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh and T. D. Narang,
   "Round and sleek subspaces of linear metric spaces and metric spaces",
   arXiv:2209.03101 (v1), https://arxiv.org/abs/2209.03101. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.ContinuousLinearEquiv
public import Papers.arxiv_2209_03101.Defs
public import Papers.arxiv_2209_03101.LinearSubspaces

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Sub-Unit-Exponent Function Space $L^p[0, 1]$ ($0 < p < 1$) (`arXiv:2209.03101v1`)

This module formalizes Example 4.4 from Section 4 (`\label{sec3}`, lines 433--450) of Jitender
Singh and T. D. Narang, *"Round and sleek subspaces of linear metric spaces and metric spaces"*
(`arXiv:2209.03101v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Radial scaling, continuity of scalar multiplication, and completeness**: proves
   $d(0, f) = \int_{[0, 1]} |f(t)|^p \, dt$, radial $t^p$ homogeneity $d(0, t f) = |t|^p d(0, f)$
   and on $[0, 1]$ ($d(0, t f) = t^p \int_{[0, 1]} |f|^p$), joint continuity of scalar
   multiplication (`instContinuousSMulLpSubOneUnitInterval`), strict radial monotonicity on
   $[0, \infty)$ and $[0, 1]$, and completeness (`instCompleteSpaceLpSubOneUnitInterval`).
2. **Failure of ball convexity and Day's non-normability theorem**: proves $(L^p[0, 1], d)$ is
   neither ball convex nor strictly convex (`not_isBallConvexLinearMetric_lpSubOneUnitInterval`),
   proves Day's theorem that $\mathrm{conv}(B_d(0, r)) = L^p[0, 1]$ for all $r > 0$, deduces that
   every continuous linear map to a Hausdorff normed space vanishes, and concludes topological
   non-normability (`not_exists_normedSpace_lpSubOneUnitInterval`).
3. **Roundness of convex subsets and sleekness of linear subspaces**: proves metric and topological
   roundness of $L^p[0, 1]$ and all convex subsets $C \subseteq L^p[0, 1]$, proves the explicit
   extrapolation decay $d(h_n, g) = n^{-p} d(f, g) \to 0$ for
   $h_n = (1 + 1/n) g - (1/n) f$ ($n > 1$) as well as shifted indices $n + 2$, and establishes
   metric and topological sleekness of $L^p[0, 1]$ and every linear subspace
   $S \subseteq L^p[0, 1]$.

## Main declarations

- `Papers.«arxiv-2209.03101».dist_zero_right_lpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».dist_zero_smul_lpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».dist_zero_smul_Icc_lpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».instContinuousSMulLpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».strictMonoOn_dist_zero_smul_lpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».strictMonoOn_dist_zero_smul_Icc_lpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».instCompleteSpaceLpSubOneUnitInterval`.
- `Papers.«arxiv-2209.03101».not_isBallConvexLinearMetric_lpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».not_isStrictlyConvexLinearMetric_lpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».convexHull_ball_zero_lpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».continuousLinearMap_eq_zero_lpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».isEmpty_continuousLinearEquiv_normed_lpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».not_exists_normedSpace_lpSubOneUnitInterval`.
- `Papers.«arxiv-2209.03101».instIsRoundMetricSpaceLpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».isRoundSpace_lpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».isRoundMetricSpace_convex_lpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».isRoundSpace_convex_lpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».dist_extrapolation_nat_lpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».tendsto_dist_extrapolation_nat_lpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».dist_extrapolation_lpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».tendsto_dist_extrapolation_lpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».instIsSleekMetricSpaceLpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».isSleekSpace_lpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».isSleekMetricSpace_submodule_lpSubOneUnitInterval`,
  `Papers.«arxiv-2209.03101».isSleekSpace_submodule_lpSubOneUnitInterval`.

## Source correspondence

- `articleII-2022v1.tex` (`arXiv:2209.03101v1`), Section 4
  (`\label{sec3}`): Example 4.4 (lines 433--450). See `README.md#formalization-notes` for notes on
  the application of Theorem 3.5 on line 442.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2209_03101

variable {p : ℝ} [hp₀ : Fact (0 < p)] [hp₁ : Fact (p < 1)]

/-! ### 1. Radial Scaling, Continuous Scalar Multiplication, and Completeness -/

/-- Distance from the origin $d(0, f) = \int_{[0, 1]} |f(t)|^p \, dt$ in
`LpSubOneUnitInterval p`. -/
theorem dist_zero_right_lpSubOneUnitInterval (f : LpSubOneUnitInterval p) :
    dist (0 : LpSubOneUnitInterval p) f = ∫ t in Icc (0 : ℝ) 1, |f.toLp t| ^ p := by
  rw [LpSubOneUnitInterval.dist_eq, ← unitIntervalMeasure_def]
  change (∫ t, |(0 : Lp ℝ (ENNReal.ofReal p) unitIntervalMeasure) t - f.toLp t| ^ p
      ∂unitIntervalMeasure) = ∫ t, |f.toLp t| ^ p ∂unitIntervalMeasure
  refine integral_congr_ae ((Lp.coeFn_zero ℝ (ENNReal.ofReal p) unitIntervalMeasure).mono
    fun t ht ↦ ?_)
  dsimp only
  rw [ht, Pi.zero_apply, zero_sub, abs_neg]

/-- Radial $t^p$ scaling $d(0, t f) = |t|^p \, d(0, f)$ on `LpSubOneUnitInterval p`. -/
theorem dist_zero_smul_lpSubOneUnitInterval (t : ℝ) (f : LpSubOneUnitInterval p) :
    dist (0 : LpSubOneUnitInterval p) (t • f) =
      |t| ^ p * dist (0 : LpSubOneUnitInterval p) f := by
  rw [LpSubOneUnitInterval.dist_eq_eLpNorm_rpow, LpSubOneUnitInterval.dist_eq_eLpNorm_rpow,
    LpSubOneUnitInterval.toLp_zero, zero_sub, zero_sub, LpSubOneUnitInterval.toLp_smul,
    eLpNorm_congr_ae (smul_neg t f.toLp ▸ Lp.coeFn_smul t (-f.toLp)), eLpNorm_const_smul,
    ENNReal.toReal_mul, Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg t)]

/-- Radial scaling formula $d(0, t f) = t^p \int_{[0, 1]} |f(x)|^p \, dx$ for $t \in [0, 1]$. -/
theorem dist_zero_smul_Icc_lpSubOneUnitInterval {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (f : LpSubOneUnitInterval p) :
    dist (0 : LpSubOneUnitInterval p) (t • f) =
      t ^ p * ∫ x in Icc (0 : ℝ) 1, |f.toLp x| ^ p := by
  rw [dist_zero_smul_lpSubOneUnitInterval, abs_of_nonneg ht.1, dist_zero_right_lpSubOneUnitInterval]

/-- Joint continuity of scalar multiplication on `LpSubOneUnitInterval p`. -/
instance instContinuousSMulLpSubOneUnitInterval : ContinuousSMul ℝ (LpSubOneUnitInterval p) := by
  refine ⟨continuous_iff_continuousAt.mpr fun ⟨c₀, f₀⟩ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  let M : ℝ := dist (0 : LpSubOneUnitInterval p) f₀ + 1
  have hM_pos : 0 < M := by
    dsimp only [M]
    linarith [@dist_nonneg _ _ (0 : LpSubOneUnitInterval p) f₀]
  have h0_pow : |c₀ - c₀| ^ p < ε / (2 * M) := by
    rw [sub_self, abs_zero, Real.zero_rpow hp₀.out.ne']
    exact div_pos hε (by positivity)
  have hev_c : ∀ᶠ c : ℝ in nhds c₀, |c - c₀| ^ p < ε / (2 * M) ∧ |c| ≤ |c₀| + 1 :=
    ((((continuous_id.sub continuous_const).abs.rpow_const
        fun _ ↦ Or.inr hp₀.out.le).continuousAt.eventually (gt_mem_nhds h0_pow)).and
      (continuous_abs.continuousAt.eventually (gt_mem_nhds (lt_add_one |c₀|))
        |>.mono fun _ h ↦ h.le))
  let K : ℝ := (|c₀| + 1) ^ p + 1
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hev_f : ∀ᶠ f : LpSubOneUnitInterval p in nhds f₀, dist f f₀ < ε / (2 * K) :=
    Metric.ball_mem_nhds f₀ (div_pos hε (by positivity))
  refine (hev_c.prod_nhds hev_f).mono fun ⟨c, f⟩ ⟨⟨hc_pow, hc_bdd⟩, hf_dist⟩ ↦ ?_
  have h1 : dist (0 : LpSubOneUnitInterval p) (c • (f - f₀)) < ε / 2 := by
    rw [dist_zero_smul_lpSubOneUnitInterval, ← Metric.dist_eq_dist_zero_sub]
    have hpow_le : |c| ^ p ≤ K := by
      dsimp only [K]
      linarith [Real.rpow_le_rpow (abs_nonneg c) hc_bdd hp₀.out.le]
    exact (mul_le_mul_of_nonneg_right hpow_le dist_nonneg).trans_lt
      ((mul_lt_mul_of_pos_left hf_dist hK_pos).trans_eq (by field_simp))
  have h2 : dist (0 : LpSubOneUnitInterval p) ((c - c₀) • f₀) < ε / 2 := by
    rw [dist_zero_smul_lpSubOneUnitInterval]
    have hd_le : dist (0 : LpSubOneUnitInterval p) f₀ ≤ M := by dsimp only [M]; linarith
    exact (mul_le_mul_of_nonneg_left hd_le (Real.rpow_nonneg (abs_nonneg _) p)).trans_lt
      ((mul_lt_mul_of_pos_right hc_pow hM_pos).trans_eq (by field_simp))
  have htri := dist_triangle (0 : LpSubOneUnitInterval p) (c • (f - f₀))
    (c • (f - f₀) + (c - c₀) • f₀)
  rw [Metric.dist_eq_dist_zero_sub (c • (f - f₀)), sub_add_cancel_left,
    Metric.dist_zero_neg] at htri
  rw [Metric.dist_eq_dist_zero_sub, show c • f - c₀ • f₀ = c • (f - f₀) + (c - c₀) • f₀ by
    rw [smul_sub, sub_smul]; abel]
  linarith

/-- Strict radial monotonicity of $t \mapsto d(0, t f)$ on $[0, \infty)$ for nonzero
$f \in L^p[0, 1]$. -/
theorem strictMonoOn_dist_zero_smul_lpSubOneUnitInterval :
    ∀ f : LpSubOneUnitInterval p, f ≠ 0 →
      StrictMonoOn (fun t : ℝ ↦ dist (0 : LpSubOneUnitInterval p) (t • f)) (Ici 0) := by
  intro f hf s hs t ht hst
  change dist (0 : LpSubOneUnitInterval p) (s • f) < dist (0 : LpSubOneUnitInterval p) (t • f)
  rw [dist_zero_smul_lpSubOneUnitInterval, dist_zero_smul_lpSubOneUnitInterval,
    abs_of_nonneg hs, abs_of_nonneg ht]
  exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hs hst hp₀.out) (dist_pos.mpr hf.symm)

/-- Strict radial monotonicity of $t \mapsto d(0, t f)$ on $[0, 1]$ for nonzero
$f \in L^p[0, 1]$. -/
theorem strictMonoOn_dist_zero_smul_Icc_lpSubOneUnitInterval :
    ∀ f : LpSubOneUnitInterval p, f ≠ 0 →
      StrictMonoOn (fun t : ℝ ↦ dist (0 : LpSubOneUnitInterval p) (t • f)) (Icc 0 1) :=
  fun f hf ↦ (strictMonoOn_dist_zero_smul_lpSubOneUnitInterval f hf).mono Icc_subset_Ici_self

private lemma ennreal_rpow_sum_le_sum_rpow {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    {ι : Type*} (s : Finset ι) (g : ι → ℝ≥0∞) : (∑ i ∈ s, g i) ^ q ≤ ∑ i ∈ s, g i ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hq₀]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hq₀.le hq₁).trans (add_le_add le_rfl ih)

private lemma ae_tendsto_of_controlled_lintegral_rpow {f : ℕ → ℝ → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) unitIntervalMeasure) {B₁ : ℕ → ℝ≥0∞}
    (hB₁_sum : (∑' i, B₁ i) ≠ ∞)
    (hstep : ∀ i : ℕ, (∫⁻ x, ‖f (i + 1) x - f i x‖ₑ ^ p ∂unitIntervalMeasure) ≤ B₁ i) :
    ∀ᵐ x ∂unitIntervalMeasure, ∃ l : ℝ, Tendsto (fun n ↦ f n x) atTop (nhds l) := by
  have hbound_n : ∀ n : ℕ,
      (∫⁻ x, (∑ i ∈ Finset.range n, ‖f (i + 1) x - f i x‖ₑ) ^ p ∂unitIntervalMeasure) ≤
        ∑' i, B₁ i := fun n ↦
    (lintegral_mono fun _ ↦ ennreal_rpow_sum_le_sum_rpow hp₀.out hp₁.out.le _ _).trans
      ((lintegral_finsetSum' _ fun i _ ↦
          (((hf_meas (i + 1)).sub (hf_meas i)).eNorm).pow_const p).trans_le
        ((Finset.sum_le_sum fun i _ ↦ hstep i).trans (sum_le_tsum (Finset.range n))))
  have htsum_p_lt :
      (∫⁻ x, (∑' i : ℕ, ‖f (i + 1) x - f i x‖ₑ) ^ p ∂unitIntervalMeasure) < ∞ := by
    have hliminf_eq : ∀ x : ℝ, (∑' i : ℕ, ‖f (i + 1) x - f i x‖ₑ) ^ p =
        atTop.liminf fun n ↦ (∑ i ∈ Finset.range n, ‖f (i + 1) x - f i x‖ₑ) ^ p := fun _ ↦ by
      rw [ENNReal.tsum_eq_liminf_sum_nat]
      refine ((ENNReal.strictMono_rpow_of_pos hp₀.out).orderIsoOfSurjective _
        (ENNReal.rpow_left_bijective hp₀.out.ne').2).liminf_apply ?_ ?_ ?_ ?_
      all_goals isBoundedDefault
    simp_rw [hliminf_eq]
    refine ((lintegral_liminf_le' fun n ↦ ?_).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hbound_n).frequently)).trans_lt
      hB₁_sum.lt_top
    exact ((Finset.range n).aemeasurable_fun_sum fun i _ ↦
      ((hf_meas (i + 1)).sub (hf_meas i)).eNorm).pow_const p
  have hae_p : ∀ᵐ x ∂unitIntervalMeasure, (∑' i : ℕ, ‖f (i + 1) x - f i x‖ₑ) ^ p < ∞ :=
    ae_lt_top' ((AEMeasurable.tsum fun i ↦
      ((hf_meas (i + 1)).sub (hf_meas i)).eNorm).pow_const p) htsum_p_lt.ne
  refine hae_p.mono fun x hx ↦ ?_
  rw [← ENNReal.lt_rpow_inv_iff hp₀.out, ENNReal.top_rpow_of_pos (inv_pos.mpr hp₀.out)] at hx
  have hx_sum := (Summable.of_nnNorm
    (ENNReal.tsum_coe_ne_top_iff_summable.mp hx.ne)).hasSum.tendsto_sum_nat
  rw [funext fun n ↦ Finset.sum_range_sub (fun m ↦ f m x) n] at hx_sum
  exact ⟨(∑' i, (f (i + 1) x - f i x)) + f 0 x, by simpa using hx_sum.add_const (f 0 x)⟩

/-- Completeness of $(L^p[0, 1], d)$ for $0 < p < 1$. -/
instance instCompleteSpaceLpSubOneUnitInterval : CompleteSpace (LpSubOneUnitInterval p) := by
  let B : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  refine Metric.complete_of_convergent_controlled_sequences B (fun _ ↦ by positivity) fun u hu ↦ ?_
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀.out).ne'
  have hq_le1 : q ≤ 1 := ENNReal.ofReal_le_one.mpr hp₁.out.le
  let f : ℕ → ℝ → ℝ := fun n ↦ ⇑(u n).toLp
  have hf_lp : ∀ n, MemLp (f n) q unitIntervalMeasure := fun n ↦ Lp.memLp (u n).toLp
  have hf_meas : ∀ n, AEStronglyMeasurable (f n) unitIntervalMeasure :=
    fun n ↦ (hf_lp n).aestronglyMeasurable
  let B₁ : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (B n)
  have hB₁_sum : (∑' i, B₁ i) ≠ ∞ := by
    rw [(ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) summable_geometric_two).symm]
    exact ENNReal.ofReal_ne_top
  have hstep_lintegral : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      (∫⁻ x, ‖f n x - f m x‖ₑ ^ p ∂unitIntervalMeasure) < B₁ N := fun N n m hn hm ↦ by
    have hd := hu N n m hn hm
    rw [LpSubOneUnitInterval.dist_eq_eLpNorm_rpow, ENNReal.toReal_rpow] at hd
    have h1 := inhmgELpNorm_eq_lintegral hq_le1 hq0 ((hf_meas n).sub (hf_meas m))
    have h2 := inhmgELpNorm_eq_eLpNorm_pow hq_le1 hq0 (f := f n - f m) (μ := unitIntervalMeasure)
    rw [ENNReal.toReal_ofReal hp₀.out.le] at h1 h2
    have heq : (∫⁻ x, ‖f n x - f m x‖ₑ ^ p ∂unitIntervalMeasure) =
        eLpNorm (⇑((u n).toLp - (u m).toLp)) q unitIntervalMeasure ^ p := by
      simpa only [Pi.sub_apply, eLpNorm_congr_ae (Lp.coeFn_sub (u n).toLp (u m).toLp)] using
        h1.symm.trans h2
    rw [heq]
    exact (ENNReal.lt_ofReal_iff_toReal_lt
      (ENNReal.rpow_lt_top_of_nonneg hp₀.out.le (Lp.eLpNorm_ne_top _)).ne).mpr hd
  let C₁ : ℕ → ℝ≥0∞ := fun n ↦ B₁ n ^ (1 / p)
  have hC₁_sum : (∑' i, C₁ i) ≠ ∞ := by
    have hp_pos : 0 < p := hp₀.out
    have hgeom : Summable (fun i : ℕ ↦ ((1 / 2 : ℝ) ^ (1 / p)) ^ i) :=
      summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one (by positivity) (by norm_num) (one_div_pos.mpr hp_pos))
    have htsum_eq :
        (∑' i, C₁ i) = ENNReal.ofReal (∑' i : ℕ, ((1 / 2 : ℝ) ^ (1 / p)) ^ i) := by
      refine (tsum_congr fun i ↦ ?_).trans
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom).symm
      dsimp only [C₁, B₁, B]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ i)
          (one_div_nonneg.mpr hp_pos.le)]
      congr 1
      rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / p)) i, ← Real.rpow_natCast (1 / 2 : ℝ) i,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
    rw [htsum_eq]
    exact ENNReal.ofReal_ne_top
  have hcau_eLp : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      eLpNorm (f n - f m) q unitIntervalMeasure < C₁ N := fun N n m hn hm ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
      ((hf_meas n).sub (hf_meas m)), ENNReal.toReal_ofReal hp₀.out.le]
    exact ENNReal.rpow_lt_rpow (hstep_lintegral N n m hn hm) (one_div_pos.mpr hp₀.out)
  obtain ⟨f_lim, _, h_lim⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae hf_meas
    (ae_tendsto_of_controlled_lintegral_rpow hf_meas hB₁_sum
      fun i ↦ (hstep_lintegral i (i + 1) i (Nat.le_succ i) le_rfl).le)
  have htend_eLp : Tendsto (fun n ↦ eLpNorm (f n - f_lim) q unitIntervalMeasure) atTop (nhds 0) :=
    Lp.cauchy_tendsto_of_tendsto hf_meas f_lim hC₁_sum hcau_eLp h_lim
  have hf_lim_lp : MemLp f_lim q unitIntervalMeasure := by
    rw [memLp_iff]
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp htend_eLp) 1 zero_lt_one
    rw [show f_lim = -(f N - f_lim) + f N by ext x; simp]
    refine (eLpNorm_add_le' q).trans_lt (ENNReal.mul_lt_top (ENNReal.LpAddConst_lt_top q)
      (ENNReal.add_lt_top.mpr ⟨?_, hf_lp N⟩))
    rw [eLpNorm_neg]
    exact (hN N le_rfl).trans_lt ENNReal.one_lt_top
  let L : LpSubOneUnitInterval p := LpSubOneUnitInterval.ofLp (hf_lim_lp.toLp f_lim)
  refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend_eLp.eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε (1 / p)))))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [LpSubOneUnitInterval.dist_eq_eLpNorm_rpow, eLpNorm_congr_ae
    ((Lp.coeFn_sub (u n).toLp L.toLp).trans (EventuallyEq.rfl.sub (MemLp.coeFn_toLp hf_lim_lp)))]
  exact (Real.rpow_lt_rpow ENNReal.toReal_nonneg
    (ENNReal.toReal_lt_of_lt_ofReal (hN n hn)) hp₀.out).trans_eq
    (by rw [← Real.rpow_mul hε.le, one_div_mul_cancel hp₀.out.ne', Real.rpow_one])

/-! ### 2. Failure of Ball Convexity and Day's Non-Normability Theorem -/

private lemma dist_zero_indicatorConstLp_lpSubOneUnitInterval {s : Set ℝ} (hs : MeasurableSet s)
    (hμs : unitIntervalMeasure s ≠ ∞) (c : ℝ) :
    dist (0 : LpSubOneUnitInterval p)
      (LpSubOneUnitInterval.ofLp (indicatorConstLp (ENNReal.ofReal p) hs hμs c)) =
      |c| ^ p * unitIntervalMeasure.real s := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp₀.out).ne'
  rw [LpSubOneUnitInterval.dist_eq_eLpNorm_rpow, LpSubOneUnitInterval.toLp_zero,
    LpSubOneUnitInterval.toLp_ofLp, zero_sub]
  have hnorm_eq : (eLpNorm (⇑(-indicatorConstLp (ENNReal.ofReal p) hs hμs c))
      (ENNReal.ofReal p) unitIntervalMeasure).toReal =
      ‖indicatorConstLp (ENNReal.ofReal p) hs hμs c‖ := by rw [← Lp.norm_neg, Lp.norm_def]
  rw [hnorm_eq, norm_indicatorConstLp hp_ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp₀.out.le, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (Real.rpow_nonneg measureReal_nonneg _),
    ← Real.rpow_mul measureReal_nonneg, one_div_mul_cancel hp₀.out.ne', Real.rpow_one]

/-- The linear metric space $(L^p[0, 1], d)$ ($0 < p < 1$) is not ball convex: the functions
$f_0 = 2 \mathbf{1}_{[0, 1/2]}$ and $f_1 = 2 \mathbf{1}_{(1/2, 1]}$ satisfy
$d(0, f_0) = d(0, f_1) = 2^{p-1} < 1$, whereas $d(0, \frac{1}{2}(f_0 + f_1)) = 1$. -/
theorem not_isBallConvexLinearMetric_lpSubOneUnitInterval :
    ¬ Metric.IsBallConvexLinearMetric (LpSubOneUnitInterval p) := by
  intro hBC
  let s₀ : Set ℝ := Icc (0 : ℝ) (1 / 2)
  let s₁ : Set ℝ := Ioc (1 / 2 : ℝ) 1
  let f₀ := LpSubOneUnitInterval.ofLp
    (indicatorConstLp (ENNReal.ofReal p) measurableSet_Icc (unitIntervalMeasure_ne_top s₀) (2 : ℝ))
  let f₁ := LpSubOneUnitInterval.ofLp
    (indicatorConstLp (ENNReal.ofReal p) measurableSet_Ioc (unitIntervalMeasure_ne_top s₁) (2 : ℝ))
  have hd₀ : dist (0 : LpSubOneUnitInterval p) f₀ = (2 : ℝ) ^ p / 2 := by
    rw [dist_zero_indicatorConstLp_lpSubOneUnitInterval,
      unitIntervalMeasure_real_Icc (by norm_num) (by norm_num) (by norm_num),
      abs_of_pos (by positivity)]
    ring
  have hd₁ : dist (0 : LpSubOneUnitInterval p) f₁ = (2 : ℝ) ^ p / 2 := by
    rw [dist_zero_indicatorConstLp_lpSubOneUnitInterval,
      unitIntervalMeasure_real_Ioc (by norm_num) (by norm_num) (by norm_num),
      abs_of_pos (by positivity)]
    ring
  let r : ℝ := (2 : ℝ) ^ p / 2
  have hmid_cb := (Metric.isBallConvexLinearMetric_iff.mp hBC)
    (show 0 < r by dsimp only [r]; positivity)
    (by rw [Metric.mem_closedBall, dist_comm, hd₀])
    (by rw [Metric.mem_closedBall, dist_comm, hd₁])
  have hunion : s₀ ∪ s₁ = Icc (0 : ℝ) 1 := Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)
  have hdisj : Disjoint s₀ s₁ := disjoint_left.mpr fun _ hx₀ hx₁ ↦ hx₀.2.not_gt hx₁.1
  have hmid_eq : (2⁻¹ : ℝ) • (f₀ + f₁) = LpSubOneUnitInterval.ofLp (indicatorConstLp
      (ENNReal.ofReal p) MeasurableSet.univ (unitIntervalMeasure_ne_top univ) (1 : ℝ)) := by
    ext1
    rw [LpSubOneUnitInterval.toLp_smul, LpSubOneUnitInterval.toLp_add,
      LpSubOneUnitInterval.toLp_ofLp, LpSubOneUnitInterval.toLp_ofLp,
      (indicatorConstLp_disjoint_union (p := ENNReal.ofReal p)
        (hμs := unitIntervalMeasure_ne_top s₀) (hμt := unitIntervalMeasure_ne_top s₁)
        measurableSet_Icc measurableSet_Ioc hdisj (2 : ℝ)).symm]
    refine Lp.ext ?_
    let g_u := indicatorConstLp (ENNReal.ofReal p) (measurableSet_Icc.union measurableSet_Ioc)
      (unitIntervalMeasure_ne_top (s₀ ∪ s₁)) (2 : ℝ)
    let g_univ := indicatorConstLp (ENNReal.ofReal p) MeasurableSet.univ
      (unitIntervalMeasure_ne_top univ) (1 : ℝ)
    filter_upwards [Lp.coeFn_smul (2⁻¹ : ℝ) g_u,
      indicatorConstLp_coeFn (p := ENNReal.ofReal p)
        (hs := measurableSet_Icc.union measurableSet_Ioc)
        (hμs := unitIntervalMeasure_ne_top (s₀ ∪ s₁)) (c := (2 : ℝ)),
      indicatorConstLp_coeFn (p := ENNReal.ofReal p)
        (hs := MeasurableSet.univ) (hμs := unitIntervalMeasure_ne_top univ) (c := (1 : ℝ)),
      unitIntervalMeasure_def ▸ ae_restrict_mem measurableSet_Icc] with
        x hx_smul hx_u hx_univ hx_Icc
    change ⇑((2⁻¹ : ℝ) • g_u) x = ⇑g_univ x
    rw [hx_smul, Pi.smul_apply, hx_u, hx_univ, hunion, indicator_of_mem hx_Icc,
      indicator_of_mem (mem_univ x), smul_eq_mul]
    norm_num
  have hd_mid : dist (0 : LpSubOneUnitInterval p) ((2⁻¹ : ℝ) • (f₀ + f₁)) = 1 := by
    rw [hmid_eq, dist_zero_indicatorConstLp_lpSubOneUnitInterval, abs_one, Real.one_rpow, one_mul,
      unitIntervalMeasure_real_univ]
  rw [Metric.mem_closedBall, dist_comm, hd_mid] at hmid_cb
  have hpow_lt : (2 : ℝ) ^ p < 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hp₁.out
  dsimp only [r] at hmid_cb
  linarith

/-- The linear metric space $(L^p[0, 1], d)$ ($0 < p < 1$) is not strictly convex. -/
theorem not_isStrictlyConvexLinearMetric_lpSubOneUnitInterval :
    ¬ Metric.IsStrictlyConvexLinearMetric (LpSubOneUnitInterval p) := by
  intro hSC
  refine not_isBallConvexLinearMetric_lpSubOneUnitInterval (p := p)
    (Metric.isBallConvexLinearMetric_iff.mpr fun r hr x y hx hy ↦ ?_)
  by_cases hxy : x = y
  · subst hxy
    rwa [← two_smul ℝ x, smul_smul, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, one_smul]
  · exact Metric.ball_subset_closedBall
      ((Metric.isStrictlyConvexLinearMetric_iff.mp hSC) hr hx hy hxy)

private lemma dist_zero_indicator_toLp_lpSubOneUnitInterval (f : LpSubOneUnitInterval p)
    {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Icc (0 : ℝ) 1)
    (hlp : MemLp (s.indicator ⇑f.toLp) (ENNReal.ofReal p) unitIntervalMeasure) :
    dist (0 : LpSubOneUnitInterval p)
        (LpSubOneUnitInterval.ofLp (hlp.toLp (s.indicator ⇑f.toLp))) =
      ∫ t in s, |f.toLp t| ^ p := by
  rw [dist_zero_right_lpSubOneUnitInterval, ← unitIntervalMeasure_def]
  have hae : (fun t : ℝ ↦ |(hlp.toLp (s.indicator ⇑f.toLp)) t| ^ p) =ᵐ[unitIntervalMeasure]
      s.indicator (fun t ↦ |f.toLp t| ^ p) := by
    filter_upwards [MemLp.coeFn_toLp hlp] with t ht
    change |(hlp.toLp (s.indicator ⇑f.toLp)) t| ^ p = s.indicator (fun x ↦ |f.toLp x| ^ p) t
    rw [ht]
    by_cases hts : t ∈ s <;>
      simp only [hts, indicator_of_mem, not_false_eq_true, indicator_of_notMem, abs_zero,
        Real.zero_rpow hp₀.out.ne']
  have hμ : unitIntervalMeasure.restrict s = volume.restrict s := by
    rw [unitIntervalMeasure_def, Measure.restrict_restrict hs, inter_eq_self_of_subset_left hsub]
  change (∫ t, |(hlp.toLp (s.indicator ⇑f.toLp)) t| ^ p ∂unitIntervalMeasure) = _
  rw [integral_congr_ae hae, integral_indicator hs]
  change (∫ t, |f.toLp t| ^ p ∂(unitIntervalMeasure.restrict s)) = _
  rw [hμ]

private lemma exists_bisect_lpSubOneUnitInterval (f : LpSubOneUnitInterval p) :
    ∃ g₀ g₁ : LpSubOneUnitInterval p,
      f = (2⁻¹ : ℝ) • g₀ + (2⁻¹ : ℝ) • g₁ ∧
      dist (0 : LpSubOneUnitInterval p) g₀ ≤
        (2 : ℝ) ^ (p - 1) * dist (0 : LpSubOneUnitInterval p) f ∧
      dist (0 : LpSubOneUnitInterval p) g₁ ≤
        (2 : ℝ) ^ (p - 1) * dist (0 : LpSubOneUnitInterval p) f := by
  let φ : ℝ → ℝ := fun t ↦ |f.toLp t| ^ p
  have hφ_intOn : IntegrableOn φ (Icc (0 : ℝ) 1) volume :=
    integrableOn_abs_rpow_unitInterval hp₀.out f.toLp
  let F : ℝ → ℝ := fun c ↦ ∫ t in Icc (0 : ℝ) c, φ t
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    rw [Icc_self, setIntegral_measure_zero _ (measure_singleton 0)]
  have hF1 : F 1 = dist (0 : LpSubOneUnitInterval p) f :=
    (dist_zero_right_lpSubOneUnitInterval f).symm
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc zero_le_one
    (intervalIntegral.continuousOn_primitive_Icc hφ_intOn)
    (show dist (0 : LpSubOneUnitInterval p) f / 2 ∈ Icc (F 0) (F 1) by
      rw [hF0, hF1]; exact ⟨by positivity, half_le_self dist_nonneg⟩)
  let s₀ : Set ℝ := Icc (0 : ℝ) c
  let s₁ : Set ℝ := Ioc c 1
  have hs₀_sub : s₀ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hc_mem.2
  have hs₁_sub : s₁ ⊆ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hc_mem.1)
  have hdisj : Disjoint s₀ s₁ := disjoint_left.mpr fun _ hx₀ hx₁ ↦ hx₀.2.not_gt hx₁.1
  have hunion : s₀ ∪ s₁ = Icc (0 : ℝ) 1 := Icc_union_Ioc_eq_Icc hc_mem.1 hc_mem.2
  have hlp₀ := (Lp.memLp f.toLp).indicator (s := s₀) measurableSet_Icc.nullMeasurableSet
  have hlp₁ := (Lp.memLp f.toLp).indicator (s := s₁) measurableSet_Ioc.nullMeasurableSet
  let u₀ := LpSubOneUnitInterval.ofLp (hlp₀.toLp (s₀.indicator ⇑f.toLp))
  let u₁ := LpSubOneUnitInterval.ofLp (hlp₁.toLp (s₁.indicator ⇑f.toLp))
  have hf_sum : f = u₀ + u₁ := by
    ext1
    rw [LpSubOneUnitInterval.toLp_add]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add u₀.toLp u₁.toLp, MemLp.coeFn_toLp hlp₀, MemLp.coeFn_toLp hlp₁,
      unitIntervalMeasure_def ▸ ae_restrict_mem measurableSet_Icc] with t ht_add ht₀ ht₁ ht_Icc
    rw [ht_add, Pi.add_apply, ht₀, ht₁]
    have hpt := congrFun (indicator_union_of_disjoint hdisj ⇑f.toLp) t
    simp only [hunion, indicator_of_mem ht_Icc] at hpt
    exact hpt
  have hu₀_dist : dist (0 : LpSubOneUnitInterval p) u₀ =
      dist (0 : LpSubOneUnitInterval p) f / 2 :=
    (dist_zero_indicator_toLp_lpSubOneUnitInterval f measurableSet_Icc hs₀_sub hlp₀).trans hc_eq
  have hu₁_dist : dist (0 : LpSubOneUnitInterval p) u₁ =
      dist (0 : LpSubOneUnitInterval p) f / 2 := by
    rw [dist_zero_indicator_toLp_lpSubOneUnitInterval f measurableSet_Ioc hs₁_sub hlp₁]
    have hsplit : (∫ t in Icc (0 : ℝ) 1, φ t) = (∫ t in s₀, φ t) + (∫ t in s₁, φ t) := by
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
        (hφ_intOn.mono_set hs₀_sub) (hφ_intOn.mono_set hs₁_sub)]
    have hs₀_eq : (∫ t in s₀, φ t) = dist (0 : LpSubOneUnitInterval p) f / 2 := hc_eq
    have htotal_eq : (∫ t in Icc (0 : ℝ) 1, φ t) = dist (0 : LpSubOneUnitInterval p) f := hF1
    linarith
  have hpow_id : (2 : ℝ) ^ p / 2 = (2 : ℝ) ^ (p - 1) := by
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one]
  refine ⟨(2 : ℝ) • u₀, (2 : ℝ) • u₁, ?_, ?_, ?_⟩
  · simp only [smul_smul]
    rw [show (2⁻¹ : ℝ) * 2 = 1 by norm_num, one_smul, one_smul, hf_sum]
  · rw [dist_zero_smul_lpSubOneUnitInterval, abs_of_pos zero_lt_two, hu₀_dist, ← hpow_id]
    ring_nf
    rfl
  · rw [dist_zero_smul_lpSubOneUnitInterval, abs_of_pos zero_lt_two, hu₁_dist, ← hpow_id]
    ring_nf
    rfl

private lemma exists_dyadic_decomp_lpSubOneUnitInterval :
    ∀ (k : ℕ) (f : LpSubOneUnitInterval p),
      ∃ g : Fin (2 ^ k) → LpSubOneUnitInterval p,
        f = ∑ i : Fin (2 ^ k), ((1 / 2 : ℝ) ^ k) • g i ∧
        ∀ i : Fin (2 ^ k),
          dist (0 : LpSubOneUnitInterval p) (g i) ≤
            ((2 : ℝ) ^ (p - 1)) ^ k * dist (0 : LpSubOneUnitInterval p) f
  | 0, f => ⟨fun _ ↦ f, by simp, fun _ ↦ by simp⟩
  | k + 1, f => by
    obtain ⟨g₀, g₁, hf_eq, hg₀, hg₁⟩ := exists_bisect_lpSubOneUnitInterval f
    obtain ⟨h₀, hh₀_eq, hh₀_dist⟩ := exists_dyadic_decomp_lpSubOneUnitInterval k g₀
    obtain ⟨h₁, hh₁_eq, hh₁_dist⟩ := exists_dyadic_decomp_lpSubOneUnitInterval k g₁
    let e : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
      finSumFinEquiv.trans (finCongr (by ring))
    let G : Fin (2 ^ (k + 1)) → LpSubOneUnitInterval p := fun j ↦ Sum.elim h₀ h₁ (e.symm j)
    refine ⟨G, ?_, fun j ↦ ?_⟩
    · have hsum_G : (∑ j : Fin (2 ^ (k + 1)), ((1 / 2 : ℝ) ^ (k + 1)) • G j) =
          ∑ s : Fin (2 ^ k) ⊕ Fin (2 ^ k), ((1 / 2 : ℝ) ^ (k + 1)) • Sum.elim h₀ h₁ s :=
        (Equiv.sum_comp e fun j ↦ ((1 / 2 : ℝ) ^ (k + 1)) • G j).symm.trans
          (Finset.sum_congr rfl fun s _ ↦ by simp only [G, e.symm_apply_apply])
      have h_half : ∀ u : Fin (2 ^ k) → LpSubOneUnitInterval p,
          (∑ i : Fin (2 ^ k), ((1 / 2 : ℝ) ^ (k + 1)) • u i) =
            (2⁻¹ : ℝ) • ∑ i : Fin (2 ^ k), ((1 / 2 : ℝ) ^ k) • u i := fun u ↦ by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_smul]; congr 1; rw [pow_succ]; ring
      rw [hsum_G, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, h_half h₀, h_half h₁, ← hh₀_eq, ← hh₁_eq, hf_eq]
    · dsimp only [G]
      rcases e.symm j with i | i
      · exact (hh₀_dist i).trans ((mul_le_mul_of_nonneg_left hg₀ (by positivity)).trans_eq
          (by rw [pow_succ]; ring))
      · exact (hh₁_dist i).trans ((mul_le_mul_of_nonneg_left hg₁ (by positivity)).trans_eq
          (by rw [pow_succ]; ring))

/-- **Day's theorem (convex hull form)**: for $0 < p < 1$ and every $r > 0$, the convex hull of the
open $d$-ball $B_d(0, r)$ in $L^p[0, 1]$ is the entire space $L^p[0, 1]$. -/
theorem convexHull_ball_zero_lpSubOneUnitInterval {r : ℝ} (hr : 0 < r) :
    convexHull ℝ (Metric.ball (0 : LpSubOneUnitInterval p) r) = univ := by
  refine eq_univ_of_forall fun f ↦ ?_
  have hbase_lt : (2 : ℝ) ^ (p - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hp₁.out)
  have htend : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ (p - 1)) ^ k *
      dist (0 : LpSubOneUnitInterval p) f) atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbase_lt).mul_const _
  obtain ⟨k, hk⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hr))
  obtain ⟨g, hf_eq, hg_dist⟩ := exists_dyadic_decomp_lpSubOneUnitInterval k f
  let w : Fin (2 ^ k) → ℝ := fun _ ↦ (1 / 2 : ℝ) ^ k
  have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin (2 ^ k))), w i = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
      inv_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  have hcm := Finset.centerMass_mem_convexHull (Finset.univ : Finset (Fin (2 ^ k)))
    (s := Metric.ball (0 : LpSubOneUnitInterval p) r) (w := w) (z := g)
    (fun _ _ ↦ by positivity) (by rw [hw_sum]; exact zero_lt_one)
    (fun i _ ↦ by rw [Metric.mem_ball, dist_comm]; exact (hg_dist i).trans_lt (hk k le_rfl))
  simpa only [Finset.centerMass, hw_sum, inv_one, one_smul, w, hf_eq.symm] using hcm

/-- **Day's theorem (dual form)**: every continuous `ℝ`-linear map from $L^p[0, 1]$ ($0 < p < 1$)
into any real Hausdorff normed space is identically zero. -/
theorem continuousLinearMap_eq_zero_lpSubOneUnitInterval {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : LpSubOneUnitInterval p →L[ℝ] E) :
    L = 0 := by
  ext f
  simp only [zero_apply]
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
  rw [zero_add]
  have h0 : (0 : LpSubOneUnitInterval p) ∈ L ⁻¹' Metric.ball (0 : E) ε := by
    simp only [mem_preimage, map_zero, Metric.mem_ball, dist_self, hε]
  obtain ⟨r, hr, hball_sub⟩ :=
    Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage L.continuous) 0 h0
  have huniv_sub : (univ : Set (LpSubOneUnitInterval p)) ⊆ L ⁻¹' Metric.closedBall (0 : E) ε := by
    rw [← convexHull_ball_zero_lpSubOneUnitInterval hr]
    exact convexHull_min (fun _ hg ↦ Metric.ball_subset_closedBall (hball_sub hg))
      ((convex_closedBall (0 : E) ε).linear_preimage L.toLinearMap)
  simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right] using huniv_sub (mem_univ f)

/-- Non-normability of $L^p[0, 1]$ ($0 < p < 1$) as a continuous linear equivalence obstruction:
there is no continuous `ℝ`-linear equivalence between `LpSubOneUnitInterval p` and any real normed
space. -/
theorem isEmpty_continuousLinearEquiv_normed_lpSubOneUnitInterval (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsEmpty (LpSubOneUnitInterval p ≃L[ℝ] E) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨f, g, hfg⟩ := exists_pair_ne (LpSubOneUnitInterval p)
  have hL := continuousLinearMap_eq_zero_lpSubOneUnitInterval (p := p) e.toContinuousLinearMap
  refine hfg (e.injective ?_)
  change e.toContinuousLinearMap f = e.toContinuousLinearMap g
  simp [hL]

/-- Direct topological non-normability of $(L^p[0, 1], d)$ ($0 < p < 1$): there is no `ℝ`-vector
space norm $N : L^p[0, 1] \to \mathbb{R}$ whose induced metric $N(f - g)$ generates the topology of
`LpSubOneUnitInterval p`. -/
theorem not_exists_normedSpace_lpSubOneUnitInterval :
    ¬ ∃ N : LpSubOneUnitInterval p → ℝ,
      (∀ f, N f = 0 ↔ f = 0) ∧
      (∀ (c : ℝ) (f : LpSubOneUnitInterval p), N (c • f) = |c| * N f) ∧
      (∀ f g : LpSubOneUnitInterval p, N (f + g) ≤ N f + N g) ∧
      ∀ s : Set (LpSubOneUnitInterval p),
        IsOpen s ↔ ∀ f ∈ s, ∃ δ > 0, ∀ g, N (g - f) < δ → g ∈ s := by
  rintro ⟨N, hN_zero, hN_smul, hN_add, hN_open⟩
  have hN_nonneg : ∀ f : LpSubOneUnitInterval p, 0 ≤ N f := fun f ↦ by
    have hneg : N (-f) = N f := by
      simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using hN_smul (-1) f
    have htri := hN_add f (-f)
    rw [add_neg_cancel, (hN_zero 0).mpr rfl, hneg] at htri
    linarith
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : LpSubOneUnitInterval p)
  let R : ℝ := N f₀
  have hR_pos : 0 < R := (hN_nonneg f₀).lt_of_ne' fun h ↦ hf₀ ((hN_zero f₀).mp h)
  let U : Set (LpSubOneUnitInterval p) := {g | N g < R}
  have hU_open : IsOpen U := (hN_open U).mpr fun g hg ↦
    ⟨R - N g, sub_pos.mpr hg, fun h hh ↦
      (by simpa only [sub_add_cancel] using hN_add (h - g) g : N h ≤ N (h - g) + N g).trans_lt
        (by linarith)⟩
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hU_open 0
    (by change N 0 < R; rw [(hN_zero 0).mpr rfl]; exact hR_pos)
  have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
    change N (a • x + b • y) < R
    have hx' : N x < R := hx
    have hy' : N y < R := hy
    have h1 := hN_add (a • x) (b • y)
    rw [hN_smul, hN_smul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab h1; subst hab; linarith
    · linarith [mul_lt_mul_of_pos_left hx' ha_pos, mul_le_mul_of_nonneg_left hy'.le hb,
        show a * R + b * R = R by rw [← add_mul, hab, one_mul]]
  have huniv_sub : (univ : Set (LpSubOneUnitInterval p)) ⊆ U := by
    rw [← convexHull_ball_zero_lpSubOneUnitInterval hr]
    exact convexHull_min hball_sub hU_conv
  exact (show N f₀ < N f₀ from huniv_sub (mem_univ f₀)).false

/-! ### 3. Roundness on Convex Subsets and Sleekness on Linear Subspaces -/

/-- The function space $(L^p[0, 1], d)$ ($0 < p < 1$) is a round metric space. -/
instance instIsRoundMetricSpaceLpSubOneUnitInterval :
    Metric.IsRoundMetricSpace (LpSubOneUnitInterval p) :=
  (isRound_and_isSleek_submodule_of_strictMonoOn_Ici
    strictMonoOn_dist_zero_smul_lpSubOneUnitInterval).1

/-- The function space $(L^p[0, 1], d)$ ($0 < p < 1$) is a round topological space. -/
theorem isRoundSpace_lpSubOneUnitInterval :
    TopologicalSpace.IsRoundSpace (LpSubOneUnitInterval p) :=
  inferInstance

/-- Every convex subset $C \subseteq L^p[0, 1]$ ($0 < p < 1$) is round in the induced metric $d$. -/
theorem isRoundMetricSpace_convex_lpSubOneUnitInterval {C : Set (LpSubOneUnitInterval p)}
    (hC : Convex ℝ C) : Metric.IsRoundMetricSpace C :=
  (isRound_convex_of_strictMonoOn_all
    strictMonoOn_dist_zero_smul_Icc_lpSubOneUnitInterval hC).1

/-- Every convex subset $C \subseteq L^p[0, 1]$ ($0 < p < 1$) is a round topological space. -/
theorem isRoundSpace_convex_lpSubOneUnitInterval {C : Set (LpSubOneUnitInterval p)}
    (hC : Convex ℝ C) : TopologicalSpace.IsRoundSpace C := by
  have hR : Metric.IsRoundMetricSpace C := isRoundMetricSpace_convex_lpSubOneUnitInterval hC
  infer_instance

/-- Exact distance formula from line 445 of the source paper for
$h_n = \bigl(1 + \frac{1}{n}\bigr) g - \frac{1}{n} f$ ($n \ge 1$, in particular $n > 1$):
$d(h_n, g) = \frac{1}{n^p} d(f, g) = \frac{1}{n^p} \int_{[0, 1]} |f - g|^p$. -/
theorem dist_extrapolation_nat_lpSubOneUnitInterval (f g : LpSubOneUnitInterval p) {n : ℕ}
    (hn : 0 < n) :
    dist ((1 + (n : ℝ)⁻¹) • g - (n : ℝ)⁻¹ • f) g = (1 / (n : ℝ) ^ p) * dist f g := by
  have hdiff : ((1 + (n : ℝ)⁻¹) • g - (n : ℝ)⁻¹ • f) - g = (-(n : ℝ)⁻¹) • (f - g) := by
    rw [add_smul, one_smul, neg_smul, smul_sub]
    abel
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Metric.dist_eq_dist_zero_sub, hdiff, dist_zero_smul_lpSubOneUnitInterval,
    ← Metric.dist_eq_dist_zero_sub, abs_neg, abs_of_pos (inv_pos.mpr hn_pos),
    ← one_div, Real.div_rpow zero_le_one hn_pos.le, Real.one_rpow]

/-- Decay $d(h_n, g) \to 0$ as $n \to \infty$ for
$h_n = \bigl(1 + \frac{1}{n}\bigr) g - \frac{1}{n} f$ in $L^p[0, 1]$ ($0 < p < 1$). -/
theorem tendsto_dist_extrapolation_nat_lpSubOneUnitInterval (f g : LpSubOneUnitInterval p) :
    Tendsto (fun n : ℕ ↦ dist ((1 + (n : ℝ)⁻¹) • g - (n : ℝ)⁻¹ • f) g) atTop (nhds 0) := by
  have hev : (fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹ * dist f g) =ᶠ[atTop]
      fun n : ℕ ↦ dist ((1 + (n : ℝ)⁻¹) • g - (n : ℝ)⁻¹ • f) g :=
    (eventually_gt_atTop 1).mono fun n hn ↦ by
      dsimp only
      rw [dist_extrapolation_nat_lpSubOneUnitInterval f g (zero_lt_one.trans hn), one_div]
  have htend_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹ * dist f g) atTop (nhds 0) := by
    simpa only [Function.comp_apply, zero_mul] using
      (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hp₀.out).comp
        tendsto_natCast_atTop_atTop)).mul_const (dist f g)
  exact htend_inv.congr' hev

/-- Explicit distance formula for the shifted affine-extrapolation sequence
$h_n = \bigl(1 + \frac{1}{n+2}\bigr) g - \frac{1}{n+2} f$ in $L^p[0, 1]$ ($0 < p < 1$):
$d(h_n, g) = \frac{1}{(n+2)^p} d(f, g)$. -/
theorem dist_extrapolation_lpSubOneUnitInterval (f g : LpSubOneUnitInterval p) (n : ℕ) :
    dist ((1 + 1 / ((n : ℝ) + 2)) • g - (1 / ((n : ℝ) + 2)) • f) g =
      (1 / ((n : ℝ) + 2) ^ p) * dist f g := by
  have hdiff : ((1 + 1 / ((n : ℝ) + 2)) • g - (1 / ((n : ℝ) + 2)) • f) - g =
      (-1 / ((n : ℝ) + 2)) • (f - g) := by
    rw [add_smul, one_smul, neg_div, neg_smul, smul_sub]
    abel
  rw [Metric.dist_eq_dist_zero_sub, hdiff, dist_zero_smul_lpSubOneUnitInterval,
    ← Metric.dist_eq_dist_zero_sub, neg_div, abs_neg, abs_of_pos (by positivity),
    Real.div_rpow zero_le_one (by positivity), Real.one_rpow]

/-- Decay $d(h_n, g) \to 0$ as $n \to \infty$ for the shifted affine-extrapolation sequence
$h_n = \bigl(1 + \frac{1}{n+2}\bigr) g - \frac{1}{n+2} f$ in $L^p[0, 1]$ ($0 < p < 1$). -/
theorem tendsto_dist_extrapolation_lpSubOneUnitInterval (f g : LpSubOneUnitInterval p) :
    Tendsto (fun n : ℕ ↦ dist ((1 + 1 / ((n : ℝ) + 2)) • g - (1 / ((n : ℝ) + 2)) • f) g)
      atTop (nhds 0) := by
  simp_rw [dist_extrapolation_lpSubOneUnitInterval, one_div]
  have htend_inv : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2) ^ p)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hp₀.out).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  simpa only [zero_mul] using htend_inv.mul_const (dist f g)

/-- The function space $(L^p[0, 1], d)$ ($0 < p < 1$) is a sleek metric space. -/
instance instIsSleekMetricSpaceLpSubOneUnitInterval :
    Metric.IsSleekMetricSpace (LpSubOneUnitInterval p) :=
  (isRound_and_isSleek_submodule_of_strictMonoOn_Ici
    strictMonoOn_dist_zero_smul_lpSubOneUnitInterval).2.1

/-- The function space $(L^p[0, 1], d)$ ($0 < p < 1$) is a sleek topological space. -/
theorem isSleekSpace_lpSubOneUnitInterval :
    TopologicalSpace.IsSleekSpace (LpSubOneUnitInterval p) :=
  inferInstance

/-- Every `ℝ`-linear subspace $S \subseteq L^p[0, 1]$ ($0 < p < 1$) is sleek in the induced
metric $d$. -/
theorem isSleekMetricSpace_submodule_lpSubOneUnitInterval
    (S : Submodule ℝ (LpSubOneUnitInterval p)) : Metric.IsSleekMetricSpace S :=
  (isRound_and_isSleek_submodule_of_strictMonoOn_Ici
    strictMonoOn_dist_zero_smul_lpSubOneUnitInterval).2.2 S |>.2

/-- Every `ℝ`-linear subspace $S \subseteq L^p[0, 1]$ ($0 < p < 1$) is a sleek topological space. -/
theorem isSleekSpace_submodule_lpSubOneUnitInterval
    (S : Submodule ℝ (LpSubOneUnitInterval p)) : TopologicalSpace.IsSleekSpace S := by
  have hS : Metric.IsSleekMetricSpace S := isSleekMetricSpace_submodule_lpSubOneUnitInterval S
  infer_instance

end Papers.arxiv_2209_03101
