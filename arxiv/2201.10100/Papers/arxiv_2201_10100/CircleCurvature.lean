module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Du, Xin Yang Lu, Chong Wang, "The
   Average Distance Problem with Perimeter-to-Area Ratio Penalization", arXiv:2201.10100,
   https://arxiv.org/abs/2201.10100, DOI: https://doi.org/10.1137/21m1422987. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10100.BoundaryRegularity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2201_10100.C11Regularity
import Papers.arxiv_2201_10100.C1Regularity
import Papers.arxiv_2201_10100.Existence
import Papers.arxiv_2201_10100.Scaling
import TauCeti.Topology.EMetricSpace.CurveLength
import TauCeti.Topology.JordanCurve.Length

/-!
# Closed-Disk Second-Difference Curvature Evaluation and Main-Theorem Witnesses

Exact evaluation of the centered second-difference quotient `4 * r * sin (h / r) ^ 2` and its
`𝓝[≠] 0` limit `4 / r` on closed disks `closedBall c r` (`r > 0`), explicit intended-domain
inhabitation at `(p, lam) = (1, 1)`, and non-minimality of the unit square `[-1, 1]²` for all
`0 ≤ p` and `0 < lam` (`ratio.tex`, `arXiv:2201.10100`).

## Main declarations

- `exists_isPeriodicArcLengthParam_closedBall_secondDiff`
- `exists_c11Regular_isEnergyMinimizer_one_one`
- `not_isEnergyMinimizer_unitSquare`

## Source correspondence

- Section 1 (concrete intended-domain and non-minimizer witnesses for Theorem ,
  lines 306–314)
- Section 4 (exact circle benchmark for centered second-difference quotient `\eqref{C11}`,
  lines 1073–1080)

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2201_10100

open Convex

/-! ### Concrete Circle Second-Difference Evaluation and Non-Vacuity Witnesses -/

section Witnesses

private noncomputable def diskArcCurve (c : EuclideanSpace ℝ (Fin 2)) (r t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![c 0 + r * Real.cos (t / r), c 1 + r * Real.sin (t / r)]

private lemma isPeriodicArcLengthParam_diskArcCurve (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) :
    IsPeriodicArcLengthParam (Metric.closedBall c r) (diskArcCurve c r) := by
  have hr0 : r ≠ 0 := hr.ne'
  set L : ℝ := 2 * Real.pi * r
  have hL_pos : 0 < L := by positivity
  have hP_eq : (μHE[1] (frontier (Metric.closedBall c r))).toReal = L :=
    perimeter_closedBall_eq c hr
  have hper : Function.Periodic (diskArcCurve c r) L := fun t ↦ by
    have hdiv : (t + L) / r = t / r + 2 * Real.pi := by dsimp only [L]; field_simp
    simp [diskArcCurve, hdiv, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hlip : LipschitzWith 1 (diskArcCurve c r) := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
    refine (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [diskArcCurve, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have htrig : (c 0 + r * Real.cos (s / r) - (c 0 + r * Real.cos (t / r))) ^ 2 +
        (c 1 + r * Real.sin (s / r) - (c 1 + r * Real.sin (t / r))) ^ 2 =
        (2 * r * Real.sin ((s - t) / (2 * r))) ^ 2 := by
      have hc2 : Real.cos (s / r - t / r) = 1 - 2 * Real.sin ((s - t) / (2 * r)) ^ 2 := by
        rw [show s / r - t / r = 2 * ((s - t) / (2 * r)) by field_simp,
          Real.cos_two_mul', ← Real.cos_sq_add_sin_sq ((s - t) / (2 * r))]; ring
      rw [Real.cos_sub] at hc2
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (s / r) +
        r ^ 2 * Real.cos_sq_add_sin_sq (t / r) - 2 * r ^ 2 * hc2
    rw [htrig, ← sq_abs (2 * r * _), abs_mul, abs_of_pos (by positivity)]
    have hsin_le := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := (s - t) / (2 * r)))
      (by positivity : 0 ≤ 2 * r)
    have hrhs : 2 * r * |(s - t) / (2 * r)| = |s - t| := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * r by positivity),
        mul_div_cancel₀ _ (by positivity)]
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) (hsin_le.trans_eq hrhs) 2
  have hinj : InjOn (diskArcCurve c r) (Ico 0 L) := by
    intro s hs t ht heq
    have hcos : Real.cos (s / r) = Real.cos (t / r) := mul_left_cancel₀ hr0
      (by simpa [diskArcCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq)
    have hsin : Real.sin (s / r) = Real.sin (t / r) := mul_left_cancel₀ hr0
      (by simpa [diskArcCurve] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq)
    have hexp : Complex.exp ((s / r : ℝ) * Complex.I) = Complex.exp ((t / r : ℝ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have him : s / r = t / r + n * (2 * Real.pi) := by
      simpa [mul_assoc, mul_comm] using congrArg Complex.im hn
    have hs_div : s / r ∈ Ico 0 (2 * Real.pi) := ⟨div_nonneg hs.1 hr.le, (div_lt_iff₀ hr).mpr hs.2⟩
    have ht_div : t / r ∈ Ico 0 (2 * Real.pi) := ⟨div_nonneg ht.1 hr.le, (div_lt_iff₀ hr).mpr ht.2⟩
    have hn0 : n = 0 := by
      have h1 : (n : ℝ) < 1 := (mul_lt_mul_iff_left₀ (by positivity : 0 < 2 * Real.pi)).mp
        (by linarith [hs_div.2, ht_div.1])
      have h2 : (-1 : ℝ) < (n : ℝ) := (mul_lt_mul_iff_left₀ (by positivity : 0 < 2 * Real.pi)).mp
        (by linarith [hs_div.1, ht_div.2])
      have : n < 1 := by exact_mod_cast h1
      have : -1 < n := by exact_mod_cast h2
      omega
    rw [hn0, Int.cast_zero, zero_mul, add_zero] at him; exact (div_left_inj₀ hr0).mp him
  have himg : diskArcCurve c r '' Icc 0 L = frontier (Metric.closedBall c r) := by
    rw [frontier_closedBall c hr0]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, -, rfl⟩
      rw [mem_sphere, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        Fin.sum_univ_two]
      simp only [diskArcCurve, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        add_sub_cancel_left, Real.norm_eq_abs, sq_abs]
      have hsq : (r * Real.cos (t / r)) ^ 2 + (r * Real.sin (t / r)) ^ 2 = r ^ 2 := by
        linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (t / r)
      rw [hsq, Real.sqrt_sq hr.le]
    · intro x hx
      rw [mem_sphere, dist_eq_norm] at hx
      let w : ℂ := (((x - c) 0 / r : ℝ) : ℂ) + (((x - c) 1 / r : ℝ) : ℂ) * Complex.I
      have hw_norm : ‖w‖ = 1 := by
        have hnsq : ‖x - c‖ ^ 2 = (x - c) 0 ^ 2 + (x - c) 1 ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
        rw [hx] at hnsq
        have hsq : ((x - c) 0 / r) * ((x - c) 0 / r) + ((x - c) 1 / r) * ((x - c) 1 / r) = 1 := by
          have : ((x - c) 0 / r) ^ 2 + ((x - c) 1 / r) ^ 2 = 1 := by field_simp; linarith
          simpa [sq] using this
        rw [Complex.norm_def, Complex.normSq_apply]; simpa [w, hsq]
      have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_norm
      let θ : ℝ := if 0 ≤ w.arg then w.arg else w.arg + 2 * Real.pi
      have hθ_mem : θ ∈ Icc 0 (2 * Real.pi) := by
        dsimp only [θ]; split_ifs with harg
        · exact ⟨harg, w.arg_le_pi.trans (by linarith [Real.pi_pos])⟩
        · exact ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith [not_le.mp harg]⟩
      have hcosθ : Real.cos θ = (x - c) 0 / r := by
        have hc_arg : Real.cos θ = Real.cos w.arg := by
          dsimp only [θ]; split_ifs <;> [rfl; exact Real.cos_add_two_pi w.arg]
        rw [hc_arg, Complex.cos_arg hw_ne, hw_norm, div_one]; simp [w]
      have hsinθ : Real.sin θ = (x - c) 1 / r := by
        have hs_arg : Real.sin θ = Real.sin w.arg := by
          dsimp only [θ]; split_ifs <;> [rfl; exact Real.sin_add_two_pi w.arg]
        rw [hs_arg, Complex.sin_arg, hw_norm, div_one]; simp [w]
      refine ⟨θ * r, ⟨mul_nonneg hθ_mem.1 hr.le, mul_le_mul_of_nonneg_right hθ_mem.2 hr.le⟩, ?_⟩
      ext i; fin_cases i <;>
        simp [diskArcCurve, mul_div_cancel_right₀ θ hr0, hcosθ, hsinθ, mul_div_cancel₀ _ hr0]
  have hvar_le : ∀ {u v : ℝ}, u ≤ v →
      eVariationOn (diskArcCurve c r) (Icc u v) ≤ ENNReal.ofReal (v - u) := fun {u v} huv ↦ by
    refine iSup_le fun ⟨m, p, hp_mono, hp_mem⟩ ↦ ?_
    have hsum : ∑ i ∈ Finset.range m, dist (diskArcCurve c r (p (i + 1)))
        (diskArcCurve c r (p i)) ≤ v - u := by
      calc ∑ i ∈ Finset.range m, dist (diskArcCurve c r (p (i + 1))) (diskArcCurve c r (p i))
          ≤ ∑ i ∈ Finset.range m, (p (i + 1) - p i) := Finset.sum_le_sum fun i _ ↦ by
            simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hp_mono (Nat.le_succ i)))] using
              hlip.dist_le_mul (p (i + 1)) (p i)
        _ = p m - p 0 := Finset.sum_range_sub (fun i ↦ p i) m
        _ ≤ v - u := by linarith [(hp_mem m).2, (hp_mem 0).1]
    simp_rw [edist_dist]; rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
    exact ENNReal.ofReal_le_ofReal hsum
  let V : ℝ → ℝ → ℝ≥0∞ := fun u v ↦ eVariationOn (diskArcCurve c r) (Icc u v)
  have hvar_tot : V 0 L = ENNReal.ofReal L := by
    dsimp only [V]
    rw [hlip.continuous.continuousOn.eVariationOn_eq_euclideanHausdorffMeasure_image
      (hinj.mono Ioo_subset_Ico_self), himg, ← hP_eq,
      ENNReal.ofReal_toReal (perimeter_lt_top_of_mem_planarAdmissibleSet
        (closedBall_mem_planarAdmissibleSet c hr)).ne]
  rw [isPeriodicArcLengthParam_iff, isArcLengthParam_iff, hP_eq]
  refine ⟨hper, hL_pos, hlip.continuous.continuousOn, by simpa using (hper 0).symm, hinj, himg,
    fun s t hs hst ht ↦ ?_⟩
  have hadd1 : V 0 s + V s t = V 0 t := by
    simpa only [V, univ_inter] using eVariationOn.Icc_add_Icc (diskArcCurve c r) hs hst (mem_univ s)
  have hadd2 : V 0 t + V t L = V 0 L := by
    simpa only [V, univ_inter] using
      eVariationOn.Icc_add_Icc (diskArcCurve c r) (hs.trans hst) ht (mem_univ t)
  have hfin1 : V 0 s ≠ ⊤ := ((hvar_le hs).trans_lt ENNReal.ofReal_lt_top).ne
  have hfin2 : V s t ≠ ⊤ := ((hvar_le hst).trans_lt ENNReal.ofReal_lt_top).ne
  have hfin3 : V t L ≠ ⊤ := ((hvar_le ht).trans_lt ENNReal.ofReal_lt_top).ne
  have h1 := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvar_le hs)).trans_eq
    (ENNReal.toReal_ofReal (by linarith))
  have h2 := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvar_le hst)).trans_eq
    (ENNReal.toReal_ofReal (sub_nonneg.mpr hst))
  have h3 := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvar_le ht)).trans_eq
    (ENNReal.toReal_ofReal (sub_nonneg.mpr ht))
  have hsum_eq : (V 0 s).toReal + (V s t).toReal + (V t L).toReal = L := by
    have htot := hadd2; rw [← hadd1, hvar_tot] at htot; have hr := congrArg ENNReal.toReal htot
    rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hfin3,
      ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_ofReal hL_pos.le] at hr
  have heq_real : (eVariationOn (diskArcCurve c r) (Icc s t)).toReal = t - s := by
    dsimp only [V] at h1 h2 h3 hsum_eq; linarith
  dsimp only [V] at hfin2; rw [← heq_real, ENNReal.ofReal_toReal hfin2]

private lemma norm_secondDiff_diskArcCurve (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (t h : ℝ) :
    ‖diskArcCurve c r (t + 2 * h) - 2 • diskArcCurve c r t + diskArcCurve c r (t - 2 * h)‖ =
      4 * r * Real.sin (h / r) ^ 2 := by
  have hc2 : Real.cos (2 * (h / r)) = 1 - 2 * Real.sin (h / r) ^ 2 := by
    rw [Real.cos_two_mul', ← Real.cos_sq_add_sin_sq (h / r)]; ring
  have hcos_id : Real.cos ((t + 2 * h) / r) - 2 * Real.cos (t / r) +
      Real.cos ((t - 2 * h) / r) = -4 * Real.sin (h / r) ^ 2 * Real.cos (t / r) := by
    rw [show (t + 2 * h) / r = t / r + 2 * (h / r) by ring,
      show (t - 2 * h) / r = t / r - 2 * (h / r) by ring, Real.cos_add, Real.cos_sub, hc2]; ring
  have hsin_id : Real.sin ((t + 2 * h) / r) - 2 * Real.sin (t / r) +
      Real.sin ((t - 2 * h) / r) = -4 * Real.sin (h / r) ^ 2 * Real.sin (t / r) := by
    rw [show (t + 2 * h) / r = t / r + 2 * (h / r) by ring,
      show (t - 2 * h) / r = t / r - 2 * (h / r) by ring, Real.sin_add, Real.sin_sub, hc2]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp only [diskArcCurve, PiLp.add_apply, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, two_smul, Real.norm_eq_abs, sq_abs]
  have hc0 : c 0 + r * Real.cos ((t + 2 * h) / r) -
      (c 0 + r * Real.cos (t / r) + (c 0 + r * Real.cos (t / r))) +
      (c 0 + r * Real.cos ((t - 2 * h) / r)) =
      -4 * r * Real.sin (h / r) ^ 2 * Real.cos (t / r) := by linear_combination r * hcos_id
  have hs1 : c 1 + r * Real.sin ((t + 2 * h) / r) -
      (c 1 + r * Real.sin (t / r) + (c 1 + r * Real.sin (t / r))) +
      (c 1 + r * Real.sin ((t - 2 * h) / r)) =
      -4 * r * Real.sin (h / r) ^ 2 * Real.sin (t / r) := by linear_combination r * hsin_id
  rw [hc0, hs1]
  have hsq : (-4 * r * Real.sin (h / r) ^ 2 * Real.cos (t / r)) ^ 2 +
      (-4 * r * Real.sin (h / r) ^ 2 * Real.sin (t / r)) ^ 2 =
      (4 * r * Real.sin (h / r) ^ 2) ^ 2 := by
    linear_combination (4 * r * Real.sin (h / r) ^ 2) ^ 2 * Real.cos_sq_add_sin_sq (t / r)
  rw [hsq, Real.sqrt_sq (by positivity)]

private lemma tendsto_secondDiffQuotient_diskArcCurve (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (t : ℝ) :
    Filter.Tendsto (fun h : ℝ ↦
      ‖diskArcCurve c r (t + 2 * h) - 2 • diskArcCurve c r t +
        diskArcCurve c r (t - 2 * h)‖ / h ^ 2) (𝓝[≠] 0) (𝓝 (4 / r)) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hdiv0 : Tendsto (fun h : ℝ ↦ h / r) (𝓝[≠] 0) (𝓝 0) := by
    have ht : Tendsto (fun h : ℝ ↦ h / r) (𝓝 0) (𝓝 (0 / r)) :=
      (continuous_id.div_const r).continuousAt.tendsto
    rw [zero_div] at ht; exact ht.mono_left nhdsWithin_le_nhds
  have hdiv_tend : Tendsto (fun h : ℝ ↦ h / r) (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hdiv0, (eventually_mem_nhdsWithin).mono fun h (hh : h ≠ 0) ↦ div_ne_zero hh hr0⟩
  have hsin_div : Tendsto (fun h : ℝ ↦ Real.sin (h / r) / (h / r)) (𝓝[≠] 0) (𝓝 1) :=
    Real.tendsto_sin_div_nhdsNE_zero.comp hdiv_tend
  have hlim : Tendsto (fun h : ℝ ↦ (4 / r) * (Real.sin (h / r) / (h / r)) ^ 2)
      (𝓝[≠] 0) (𝓝 (4 / r)) := by simpa using (hsin_div.pow 2).const_mul (4 / r)
  refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [norm_secondDiff_diskArcCurve c hr t h]; field_simp

/-- **Concrete closed-disk curvature evaluation witness**: on every closed disk
`Metric.closedBall c r` (`r > 0`), there exists a periodic arc-length parameterization `γ` whose
centered second difference satisfies `‖γ (t + 2 * h) - 2 • γ t + γ (t - 2 * h)‖ =
4 * r * Real.sin (h / r) ^ 2` for all `t, h ∈ ℝ`, so the second-difference quotient converges to
`4 / r > 0` along `𝓝[≠] 0` (and its `Filter.limsup` equals `4 / r`). -/
theorem exists_isPeriodicArcLengthParam_closedBall_secondDiff
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      IsPeriodicArcLengthParam (Metric.closedBall c r) γ ∧
        (∀ t h : ℝ, ‖γ (t + 2 * h) - 2 • γ t + γ (t - 2 * h)‖ = 4 * r * Real.sin (h / r) ^ 2) ∧
        (∀ t : ℝ, Filter.Tendsto (fun h : ℝ ↦ ‖γ (t + 2 * h) - 2 • γ t + γ (t - 2 * h)‖ / h ^ 2)
          (𝓝[≠] 0) (𝓝 (4 / r))) ∧
        (∀ t : ℝ, Filter.limsup (fun h : ℝ ↦ ‖γ (t + 2 * h) - 2 • γ t + γ (t - 2 * h)‖ / h ^ 2)
          (𝓝[≠] 0) = 4 / r) :=
  ⟨diskArcCurve c r, isPeriodicArcLengthParam_diskArcCurve c hr,
    norm_secondDiff_diskArcCurve c hr, tendsto_secondDiffQuotient_diskArcCurve c hr,
    fun t ↦ (tendsto_secondDiffQuotient_diskArcCurve c hr t).limsup_eq⟩

/-- **Concrete active witness at `(p, lam) = (1, 1)`**: `penalizedAvgDistEnergy 1 1` admits a
$C^{1,1}$-regular minimizer `Ω ∈ planarAdmissibleSet` with strictly positive perimeter-to-area
ratio `(3 / 4) * minPenalizedAvgDistEnergy 1 1`. -/
theorem exists_c11Regular_isEnergyMinimizer_one_one :
    ∃ Ω : Set (EuclideanSpace ℝ (Fin 2)),
      IsEnergyMinimizer 1 1 Ω ∧
        IsC11RegularPlanarSet Ω ∧
        0 < perimeterAreaRatio Ω ∧
        perimeterAreaRatio Ω = (3 / 4 : ℝ) * minPenalizedAvgDistEnergy 1 1 := by
  obtain ⟨⟨Ω, hΩ, hmin⟩, hreg, hrat⟩ :=
    exists_and_c11Regular_and_perimeterAreaRatio_of_penalizedAvgDistEnergy
      (p := 1) (lam := 1) zero_le_one zero_lt_one
  refine ⟨Ω, hmin, (hreg Ω hmin).2.2.1,
    perimeterAreaRatio_pos_of_mem_planarAdmissibleSet hΩ, ?_⟩
  rw [hrat Ω hmin]; ring

/-- **Negative witness**: the unit square `[-1, 1]^2` is never a minimizer of
`penalizedAvgDistEnergy p lam` for any `0 ≤ p` and `0 < lam`, because every minimizer is
$C^{1,1}$-regular whereas `[-1, 1]^2` is not. -/
theorem not_isEnergyMinimizer_unitSquare {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam) :
    ¬ IsEnergyMinimizer p lam
        (ConvexBody.unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) :=
  fun hmin ↦ not_isC11RegularPlanarSet_unitSquare
    (isC11RegularPlanarSet_of_isEnergyMinimizer hp hlam hmin)

end Witnesses

end Papers.arxiv_2201_10100
