module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, Aleksei Volkov, "Planning
   problem for continuous-time finite state mean field game with compact action space",
   arXiv:2204.08736v1, https://arxiv.org/abs/2204.08736v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_2204_08736.PlanningDefs

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Carathéodory ODE Well-Posedness for the Mean Field Game Planning System

Global existence, uniqueness, simplex invariance, exponential positivity, and $C^1$ regularity
for `Eq. (22)` in `PPMarkovMFG_a_arxiv.tex`
(`arXiv:2204.08736v1`): `simplexProj`, `kolmogorovSol`, `linearKolmogorovSol`, and `bellmanSol`.
-/

public section
open Filter MeasureTheory Set Topology
open scoped Matrix NNReal
namespace Papers.arxiv_2204_08736
noncomputable section

/-! ### 1. Globally Lipschitz Retraction onto the Standard Simplex -/
section SimplexProjection
variable {d : ℕ}
private def simplexDenom (x : Fin d → ℝ) : ℝ := max 1 (∑ j : Fin d, max 0 (x j))
private def simplexPre (x : Fin d → ℝ) (i : Fin d) : ℝ := max 0 (x i) / simplexDenom x
private lemma abs_apply_le_norm (v : Fin d → ℝ) (i : Fin d) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
private lemma abs_max_const_sub_le (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  simpa [max_comm] using abs_max_sub_max_le_abs a b c
private lemma abs_simplexPre_sub_le (x y : Fin d → ℝ) (i : Fin d) :
    |simplexPre x i - simplexPre y i| ≤ ((d : ℝ) + 1) * ‖x - y‖ := by
  have hDx1 : 1 ≤ simplexDenom x := le_max_left 1 _; have hDx0 := zero_lt_one.trans_le hDx1
  have hDy0 : 0 < simplexDenom y := by simp [simplexDenom]
  have h2 : |simplexDenom y - simplexDenom x| ≤ (d : ℝ) * ‖x - y‖ :=
    (abs_max_const_sub_le 1 _ _).trans <| by
      rw [← Finset.sum_sub_distrib]; exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ (abs_max_const_sub_le 0 _ _).trans <| by
          simpa [norm_sub_rev] using abs_apply_le_norm (y - x) j).trans_eq (by simp))
  have hpre : |simplexPre y i| ≤ 1 := by
    rw [simplexPre, abs_of_nonneg (div_nonneg (le_max_left 0 _) hDy0.le), div_le_one hDy0]
    exact (Finset.single_le_sum (fun j _ ↦ le_max_left 0 (y j)) (Finset.mem_univ i)).trans
      (le_max_right 1 _)
  rw [show simplexPre x i - simplexPre y i = (max 0 (x i) - max 0 (y i)) / simplexDenom x +
      simplexPre y i * (simplexDenom y - simplexDenom x) / simplexDenom x by
    simp only [simplexPre]; field_simp [hDx0.ne', hDy0.ne']; ring]
  refine (abs_add_le _ _).trans ?_; simp only [abs_div, abs_of_pos hDx0, abs_mul]
  linarith [(div_le_self (abs_nonneg _) hDx1).trans ((abs_max_const_sub_le 0 (x i) (y i)).trans
    (abs_apply_le_norm (x - y) i)), (div_le_self (by positivity) hDx1).trans
    ((mul_le_mul hpre h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _))]

/-- Globally Lipschitz retraction of `Fin d → ℝ` onto `Convexity.StdSimplex ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
def simplexProj [NeZero d] (x : Fin d → ℝ) : Convexity.StdSimplex ℝ (Fin d) :=
  simplexOfVec (fun i ↦ simplexPre x i + (1 - ∑ j : Fin d, simplexPre x j) / (d : ℝ))
    (fun _ ↦ add_nonneg (div_nonneg (le_max_left 0 _) (zero_lt_one.trans_le (le_max_left 1 _)).le)
      (div_nonneg (sub_nonneg.mpr (by simp only [simplexPre, ← Finset.sum_div]; exact (div_le_one
        (zero_lt_one.trans_le (le_max_left 1 _))).2 (le_max_right 1 _))) (Nat.cast_nonneg d)))
    (by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d))]; ring)
@[simp] theorem simplexProj_weights_apply [NeZero d] (x : Fin d → ℝ) (i : Fin d) :
    (simplexProj x).weights i = max 0 (x i) / max 1 (∑ j : Fin d, max 0 (x j)) +
      (1 - ∑ j : Fin d, max 0 (x j) / max 1 (∑ k : Fin d, max 0 (x k))) / (d : ℝ) := by
  rw [simplexProj, simplexOfVec_weights_apply]; rfl
@[simp] theorem simplexProj_eq_self [NeZero d] (m : Convexity.StdSimplex ℝ (Fin d)) :
    simplexProj (⇑m.weights) = m := by
  ext i; simp [simplexProj_weights_apply, Convexity.StdSimplex.total_of_fintype m]
theorem one_le_sum_max_zero_of_sum_eq_one {x : Fin d → ℝ} (hsum : ∑ j : Fin d, x j = 1) :
    1 ≤ ∑ j : Fin d, max 0 (x j) := hsum ▸ Finset.sum_le_sum fun j _ ↦ le_max_right 0 (x j)
theorem simplexProj_eq_normalize_of_sum_eq_one [NeZero d] {x : Fin d → ℝ}
    (hsum : ∑ j : Fin d, x j = 1) (i : Fin d) :
    (simplexProj x).weights i = max 0 (x i) / ∑ j : Fin d, max 0 (x j) := by
  have hs := one_le_sum_max_zero_of_sum_eq_one hsum
  rw [simplexProj_weights_apply, max_eq_right hs, ← Finset.sum_div,
    div_self (zero_lt_one.trans_le hs).ne', sub_self, zero_div, add_zero]
theorem simplexProj_weights_eq_zero_of_sum_eq_one_of_nonpos [NeZero d] {x : Fin d → ℝ}
    (hsum : ∑ j : Fin d, x j = 1) {i : Fin d} (hi : x i ≤ 0) : (simplexProj x).weights i = 0 := by
  rw [simplexProj_eq_normalize_of_sum_eq_one hsum i, max_eq_left hi, zero_div]
theorem dist_simplexProj_weights_le [NeZero d] (x y : Fin d → ℝ) :
    dist (⇑(simplexProj x).weights) (⇑(simplexProj y).weights) ≤
      (2 * ((d : ℝ) + 1)) * ‖x - y‖ := by
  rw [dist_eq_norm]; refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hsum : |(∑ j : Fin d, (simplexPre y j - simplexPre x j)) / d| ≤
      ((d : ℝ) + 1) * ‖x - y‖ := by
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
      simpa [norm_sub_rev] using abs_simplexPre_sub_le y x j).trans_eq (by simp [mul_comm]))
  rw [Pi.sub_apply, Real.norm_eq_abs, show (simplexProj x).weights i - (simplexProj y).weights i =
      (simplexPre x i - simplexPre y i) + (∑ j : Fin d, (simplexPre y j - simplexPre x j)) / d by
    simp only [simplexProj_weights_apply, simplexPre, simplexDenom, Finset.sum_sub_distrib]; ring]
  linarith [abs_add_le (simplexPre x i - simplexPre y i)
    ((∑ j : Fin d, (simplexPre y j - simplexPre x j)) / d), abs_simplexPre_sub_le x y i]
/-- `simplexProj` weights are globally `(2 * (d + 1))`-Lipschitz on `Fin d → ℝ`. -/
theorem lipschitzWith_simplexProj [NeZero d] : LipschitzWith (2 * (d + 1) : ℝ≥0)
    (fun x : Fin d → ℝ ↦ (⇑(simplexProj x).weights : Fin d → ℝ)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [NNReal.coe_mul, NNReal.coe_add, dist_eq_norm] using dist_simplexProj_weights_le x y
theorem exists_lipschitz_simplexProj [NeZero d] : ∃ K : ℝ≥0, ∀ x y : Fin d → ℝ,
    dist (⇑(simplexProj x).weights) (⇑(simplexProj y).weights) ≤ (K : ℝ) * ‖x - y‖ :=
  ⟨2 * (d + 1), lipschitzWith_simplexProj.dist_le_mul⟩
theorem continuous_simplexProj [NeZero d] :
    Continuous (simplexProj : (Fin d → ℝ) → Convexity.StdSimplex ℝ (Fin d)) :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin d)).continuous_iff.mpr
    lipschitzWith_simplexProj.continuous
end SimplexProjection

/-! ### 2. Weak Measurability, Energy Barriers, and Matrix–Vector Norm Bounds -/
section VectorCalculusHelpers
variable {d : ℕ}
private abbrev coordProj (d : ℕ) (i : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
private lemma hasDerivAt_coord {f : ℝ → Fin d → ℝ} {v : Fin d → ℝ} {s : ℝ}
    (hf : HasDerivAt f v s) (i : Fin d) : HasDerivAt (fun t ↦ f t i) (v i) s :=
  (coordProj d i).hasFDerivAt.comp_hasDerivAt s hf
private lemma eq_add_intervalIntegral_of_ac_ae_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f F : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hf_ac : AbsolutelyContinuousOnInterval f 0 T) (hF_int : IntegrableOn F (Set.Icc 0 T))
    (hf_d : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), HasDerivAt f (F t) t) (t : ℝ)
    (ht : t ∈ Set.Icc 0 T) : f t = f 0 + ∫ s in 0..t, F s := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hf_d
  exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hT
    hF_int).1 ⟨hf_ac, hf_d⟩ t ht
private lemma continuousOn_Icc_of_ac {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {T : ℝ}
    (hT : 0 ≤ T) (hf : AbsolutelyContinuousOnInterval f 0 T) : ContinuousOn f (Set.Icc 0 T) := by
  simpa [Set.uIcc_of_le hT] using hf.continuousOn

private def sqNeg (r : ℝ) : ℝ := (max 0 (-r)) ^ 2
private lemma hasDerivAt_sqNeg (r : ℝ) : HasDerivAt sqNeg (-2 * max 0 (-r)) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [max_eq_right (neg_nonneg.mpr hr.le), show -2 * -r = (2 : ℝ) * r ^ (2 - 1) by ring]
    exact (hasDerivAt_pow 2 r).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hr)
      fun x hx ↦ by rw [sqNeg, max_eq_right (neg_nonneg.mpr hx.le), neg_sq])
  · simp only [hasDerivAt_iff_isLittleO_nhds_zero, zero_add, sqNeg, neg_zero, max_self,
      zero_pow two_ne_zero, sub_zero, mul_zero, smul_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hc) fun x (hx : dist x 0 < c) ↦ ?_
    rw [Real.dist_eq, sub_zero] at hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    nlinarith [pow_le_pow_left₀ (le_max_left 0 (-x)) (max_le (abs_nonneg x)
      (abs_neg x ▸ le_abs_self (-x))) 2, sq_abs x, abs_nonneg x]
  · rw [max_eq_left (neg_nonpos.mpr hr.le), mul_zero]
    exact (hasDerivAt_const r 0).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hr)
      fun x hx ↦ by rw [sqNeg, max_eq_left (neg_nonpos.mpr hx.le)]; norm_num)
private lemma contDiff_sqNeg : ContDiff ℝ 1 sqNeg :=
  contDiff_one_iff_deriv.mpr ⟨fun r ↦ (hasDerivAt_sqNeg r).differentiableAt, by
    rw [show deriv sqNeg = fun r ↦ -2 * max 0 (-r) from
      funext fun r ↦ (hasDerivAt_sqNeg r).deriv]; fun_prop⟩
private lemma nonneg_of_ac_sqNeg_le (x v : ℝ → Fin d → ℝ) {T : ℝ} (C : ℝ) (hT : 0 < T)
    (hC : 0 ≤ C) (hx_ac : AbsolutelyContinuousOnInterval x 0 T) (hx0 : ∀ j, 0 ≤ x 0 j)
    (hx_deriv : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), HasDerivAt x (v s) s)
    (hd_le : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
      ∑ j : Fin d, (-2 * max 0 (-x s j)) * v s j ≤ C * ∑ j : Fin d, sqNeg (x s j))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : Fin d) : 0 ≤ x t i := by
  let Φ : ℝ → ℝ := fun r ↦ ∑ j : Fin d, sqNeg (x r j)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 T := hx_ac.comp_of_contDiffAt fun _ _ ↦
    (ContDiff.sum fun j _ ↦ contDiff_sqNeg.comp (coordProj d j).contDiff).contDiffAt
  have hΦ_cont := continuousOn_Icc_of_ac hT.le hΦ_ac
  have hd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), deriv Φ s ≤ C * Φ s := by
    filter_upwards [hx_deriv, hd_le] with s hs_d hs_le
    rw [(HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.comp (h₂ := sqNeg) s
      (hasDerivAt_sqNeg (x s j)) (hasDerivAt_coord hs_d j) : HasDerivAt Φ _ s).deriv]; exact hs_le
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 (C := 0) hΦ_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ ↦ hC)
    (fun s hs ↦ by
      have hs_ac := hΦ_ac.mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by simpa [Set.uIcc_of_le hT.le] using hs))
      have hΦ_int : IntervalIntegrable (fun r ↦ C * Φ r) volume 0 s := ((continuousOn_const.mul
        hΦ_cont).mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
      linarith [hs_ac.integral_deriv_eq_sub,
        show Φ 0 = 0 from Finset.sum_eq_zero fun j _ ↦ by simp [sqNeg, hx0 j],
        intervalIntegral.integral_mono_ae_restrict hs.1 hs_ac.intervalIntegrable_deriv hΦ_int
          (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right hs.2) hd)]) t ht
  linarith [sq_eq_zero_iff.mp (le_antisymm ((Finset.single_le_sum (fun j _ ↦
    sq_nonneg (max 0 (-x t j))) (Finset.mem_univ i)).trans (hgr.trans_eq (zero_mul _)))
    (sq_nonneg _)), le_max_right (0 : ℝ) (-x t i)]
end VectorCalculusHelpers

section MeasurabilityAndBounds
variable {T : ℝ} {U : Type*} {d : ℕ} [MetricSpace U] [CompactSpace U] [MeasurableSpace U]
private abbrev qBound [Nonempty U] [NeZero d] (G : FiniteStateMFG T U d) (hT : 0 < T) : ℝ :=
  (G.exists_bound_Q hT.le).choose
private lemma qBound_nonneg [Nonempty U] [NeZero d] (G : FiniteStateMFG T U d) (hT : 0 < T) :
    0 ≤ qBound G hT := (G.exists_bound_Q hT.le).choose_spec.1
private lemma abs_Q_le_qBound [Nonempty U] [NeZero d] (G : FiniteStateMFG T U d) (hT : 0 < T) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ m : Convexity.StdSimplex ℝ (Fin d), ∀ u : U,
      ∀ i j : Fin d, |G.Q t m u i j| ≤ qBound G hT := (G.exists_bound_Q hT.le).choose_spec.2
private lemma norm_simplex_weights_le_one (m : Convexity.StdSimplex ℝ (Fin d)) :
    ‖(⇑m.weights : Fin d → ℝ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
  rw [Real.norm_eq_abs, abs_of_nonneg (m.nonneg i)]; exact m.weights_apply_le_one i
private lemma continuous_Q_u (G : FiniteStateMFG T U d) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (m : Convexity.StdSimplex ℝ (Fin d)) (i j : Fin d) : Continuous (fun u : U ↦ G.Q s m u i j) :=
  (G.continuous_Q_entry i j).comp ((continuous_const (y := (⟨s, hs⟩ : Set.Icc (0 : ℝ) T)))
    |>.prodMk (continuous_const.prodMk continuous_id))
private lemma sum_add_intervalIntegral_vecMul [BorelSpace U] (G : FiniteStateMFG T U d) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (m₀ : Convexity.StdSimplex ℝ (Fin d))
    {v : ℝ → Fin d → ℝ} {m : ℝ → Convexity.StdSimplex ℝ (Fin d)}
    {ν : ℝ → Fin d → ProbabilityMeasure U}
    (hint : IntegrableOn (fun s ↦ v s ᵥ* G.relaxedQ s (m s) (ν s)) (Set.Icc 0 T)) :
    ∑ i : Fin d, (⇑m₀.weights + ∫ s in 0..t, v s ᵥ* G.relaxedQ s (m s) (ν s)) i = 1 := by
  have h0 : ∑ i : Fin d, (∫ s in 0..t, v s ᵥ* G.relaxedQ s (m s) (ν s)) i = 0 := by
    rw [show ∑ i : Fin d, (∫ s in 0..t, v s ᵥ* G.relaxedQ s (m s) (ν s)) i =
        ∫ s in 0..t, ∑ i : Fin d, (v s ᵥ* G.relaxedQ s (m s) (ν s)) i by
      simpa using ((∑ i : Fin d, coordProj d i).intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hint.mono_set (Set.Icc_subset_Icc_right ht.2)))).symm,
      intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le ht.1] at hs; simp only [Matrix.vecMul, dotProduct]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [← Finset.mul_sum, show ∑ j : Fin d, G.relaxedQ s (m s) (ν s) i j = 0 by simpa using
        (G.isKolmogorov_relaxedQ ⟨hs.1, hs.2.trans ht.2⟩ (m s) (ν s)).colSum_eq_zero i, mul_zero]
  simp [Pi.add_apply, Finset.sum_add_distrib, Convexity.StdSimplex.total_of_fintype m₀, h0]
private lemma aestronglyMeasurable_relaxedQ_entry [Nonempty U] [BorelSpace U] [NeZero d]
    (G : FiniteStateMFG T U d) (hT : 0 < T) {m : ℝ → Convexity.StdSimplex ℝ (Fin d)}
    (hm : ContinuousOn m (Set.Icc 0 T)) {ν : ℝ → Fin d → ProbabilityMeasure U}
    (hν : IsWeaklyMeasurableStrategy ν) (i j : Fin d) :
    AEStronglyMeasurable (fun t ↦ G.relaxedQ t (m t) (ν t) i j)
      (volume.restrict (Set.Icc 0 T)) := by
  let g (n k : ℕ) : ℝ := ((min n k : ℕ) : ℝ) / ((n : ℝ) + 1) * T
  let idx (n : ℕ) (t : ℝ) : ℕ := min n ⌊((n : ℝ) + 1) * t / T⌋₊
  have hg_mem (n k : ℕ) : g n k ∈ Set.Icc (0 : ℝ) T := ⟨by positivity,
    mul_le_of_le_one_left hT.le ((div_le_one (by positivity)).mpr
      (by exact_mod_cast (min_le_left n k).trans (Nat.le_succ n)))⟩
  let ζ (n k : ℕ) : C(U, ℝ) :=
    ⟨fun u ↦ G.Q (g n k) (m (g n k)) u i j, continuous_Q_u G (hg_mem n k) (m (g n k)) i j⟩
  let ψ (n : ℕ) (t : ℝ) : ℝ := ∑ k ∈ Finset.range (n + 1),
    {s | idx n s = k}.indicator (fun s ↦ ∫ u, ζ n k u ∂(ν s i : Measure U)) t
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := ψ)
    (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      (isWeaklyMeasurableStrategy_iff.mp hν i (ζ n k)).aestronglyMeasurable.indicator
        ((measurable_const.min (Nat.measurable_floor.comp ((measurable_id.const_mul
          ((n : ℝ) + 1)).div_const T))) (measurableSet_singleton k))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  let p (n : ℕ) : ℝ := g n (idx n t)
  have hψ_eq (n : ℕ) : ψ n t = ∫ u, G.Q (p n) (m (p n)) u i j ∂(ν t i) := by
    dsimp only [ψ]
    rw [Finset.sum_eq_single (idx n t) (fun _ _ hk ↦ by simp [hk.symm])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left n _))) h)]
    simp [ζ, p]
  simp_rw [hψ_eq, FiniteStateMFG.relaxedQ_apply]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ qBound G hT)
    (fun n ↦ (continuous_Q_u G (hg_mem n (idx n t)) (m (p n)) i j).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ Eventually.of_forall fun u ↦ by
      simpa [Real.norm_eq_abs] using
        abs_Q_le_qBound G hT (p n) (hg_mem n (idx n t)) (m (p n)) u i j)
    (Eventually.of_forall fun u ↦ ?_)
  have hp_dist (n : ℕ) : |p n - t| ≤ T / ((n : ℝ) + 1) := by
    set v : ℝ := ((n : ℝ) + 1) * t / T
    have h1 : (idx n t : ℝ) ≤ v := (Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (div_nonneg (mul_nonneg (by positivity) ht.1) hT.le))
    have hv : v ≤ (n : ℝ) + 1 := (div_le_iff₀ hT).mpr (by nlinarith [ht.2])
    have h2 : v - (idx n t : ℝ) ≤ 1 := by
      rw [Nat.cast_min]; linarith [le_min (by linarith : v - 1 ≤ n)
        (by linarith [Nat.lt_floor_add_one v] : v - 1 ≤ (⌊v⌋₊ : ℝ))]
    rw [abs_sub_comm, show t - p n = (v - (idx n t : ℝ)) * (T / ((n : ℝ) + 1)) by
      dsimp [p, g, idx, v]; rw [min_eq_right (min_le_left n _)]; field_simp [hT.ne'],
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr h1) (by positivity))]
    exact mul_le_of_le_one_left (by positivity) h2
  have hq : Tendsto (fun n ↦ (⟨p n, hg_mem n (idx n t)⟩ : Set.Icc (0 : ℝ) T))
      atTop (𝓝 ⟨t, ht⟩) :=
    tendsto_subtype_rng.mpr <| tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero
      (fun _ ↦ abs_nonneg _) hp_dist (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact (((G.continuous_Q_entry i j).comp
    (continuous_id.prodMk (hm.domRestrict.prodMk continuous_const))).tendsto ⟨t, ht⟩).comp hq
private lemma aestronglyMeasurable_vecMul_relaxedQ [Nonempty U] [BorelSpace U] [NeZero d]
    (G : FiniteStateMFG T U d) (hT : 0 < T) (v : Fin d → ℝ)
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} (hm : ContinuousOn m (Set.Icc 0 T))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsWeaklyMeasurableStrategy ν) :
    AEStronglyMeasurable (fun t ↦ v ᵥ* G.relaxedQ t (m t) (ν t))
      (volume.restrict (Set.Icc 0 T)) := by
  rw [show (fun t ↦ v ᵥ* G.relaxedQ t (m t) (ν t)) = fun t ↦ ∑ j : Fin d,
      (∑ i : Fin d, v i * G.relaxedQ t (m t) (ν t) i j) • Pi.single j (1 : ℝ) by
    ext t k; simp [Finset.sum_apply, Pi.single_apply, Matrix.vecMul, dotProduct]]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (aestronglyMeasurable_relaxedQ_entry G hT hm hν i j).const_mul _).smul_const _
private lemma abs_relaxedQ_le (G : FiniteStateMFG T U d) {t : ℝ}
    {m : Convexity.StdSimplex ℝ (Fin d)} {ν : Fin d → ProbabilityMeasure U} {M : ℝ}
    (hM : ∀ u : U, ∀ i j : Fin d, |G.Q t m u i j| ≤ M) (i j : Fin d) :
    |G.relaxedQ t m ν i j| ≤ M := by
  rw [FiniteStateMFG.relaxedQ_apply, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (integrable_const M) (Eventually.of_forall fun u ↦ by
    simpa [Real.norm_eq_abs] using hM u i j)).trans_eq (by simp [measureReal_def])
private lemma abs_relaxedQ_sub_le [BorelSpace U] (G : FiniteStateMFG T U d) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (m₁ m₂ : Convexity.StdSimplex ℝ (Fin d))
    (ν : Fin d → ProbabilityMeasure U) {L : ℝ≥0}
    (hL : ∀ u : U, ∀ i j : Fin d, |G.Q t m₁ u i j - G.Q t m₂ u i j| ≤
      (L : ℝ) * dist (⇑m₁.weights) (⇑m₂.weights)) (i j : Fin d) :
    |G.relaxedQ t m₁ ν i j - G.relaxedQ t m₂ ν i j| ≤
      (L : ℝ) * dist (⇑m₁.weights) (⇑m₂.weights) := by
  have hi (m') : Integrable (fun u ↦ G.Q t m' u i j) (ν i) :=
    (continuous_Q_u G ht m' i j).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [FiniteStateMFG.relaxedQ_apply]
  rw [← integral_sub (hi m₁) (hi m₂), ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall fun u ↦ by
    simpa [Real.norm_eq_abs] using hL u i j)).trans_eq (by simp [measureReal_def])
private lemma norm_vecMul_le_of_bound (v : Fin d → ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i j : Fin d, |Q i j| ≤ M) : ‖v ᵥ* Q‖ ≤ (d : ℝ) * M * ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ by
    rw [Real.norm_eq_abs, Matrix.vecMul, dotProduct]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦
      (abs_mul _ _).trans_le (mul_le_mul (abs_apply_le_norm v i) (hM i j) (abs_nonneg _)
        (norm_nonneg _))).trans_eq (by simp; ring)

end MeasurabilityAndBounds

/-! ### 3. Forward Nonlinear Kolmogorov ODE -/
namespace FiniteStateMFG
section KolmogorovODE
variable {T : ℝ} {U : Type*} {d : ℕ}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U] [NeZero d]
private def kolmogorovField (G : FiniteStateMFG T U d) (ν : ℝ → Fin d → ProbabilityMeasure U)
    (t : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  (⇑(simplexProj x).weights) ᵥ* G.relaxedQ t (simplexProj x) (ν t)
private lemma kolmLip (G : FiniteStateMFG T U d) (hT : 0 < T)
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsWeaklyMeasurableStrategy ν) :
    ODE.IsCaratheodoryLipschitzOn (kolmogorovField G ν) 0 T
      (fun _ ↦ ((d : ℝ) * qBound G hT + (d : ℝ) * (G.lipschitz_Q.choose : ℝ)) *
        (2 * ((d : ℝ) + 1))) := by
  let M := qBound G hT; let L := G.lipschitz_Q.choose
  have hM0 : 0 ≤ M := qBound_nonneg G hT; have hL := G.lipschitz_Q.choose_spec
  refine ⟨hT.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ by positivity,
    fun _ ↦ aestronglyMeasurable_vecMul_relaxedQ G hT _ continuousOn_const hν,
    (integrableOn_const (C := (d : ℝ) * M) (hs := measure_Icc_lt_top.ne)).mono'
      (aestronglyMeasurable_vecMul_relaxedQ G hT _ continuousOn_const hν) ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (norm_vecMul_le_of_bound _ _ hM0
      (abs_relaxedQ_le G (fun u ↦ abs_Q_le_qBound G hT t ht _ u))).trans
      (mul_le_of_le_one_right (by positivity) (norm_simplex_weights_le_one (simplexProj 0)))
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x y
    let m₁ := simplexProj x; let m₂ := simplexProj y
    have h1 := norm_vecMul_le_of_bound (⇑m₁.weights - ⇑m₂.weights) (G.relaxedQ t m₁ (ν t)) hM0
      (abs_relaxedQ_le G (fun u ↦ abs_Q_le_qBound G hT t ht m₁ u))
    have h2 := (norm_vecMul_le_of_bound (⇑m₂.weights) (G.relaxedQ t m₁ (ν t) -
      G.relaxedQ t m₂ (ν t)) (by positivity) (abs_relaxedQ_sub_le G ht m₁ m₂ (ν t)
      (fun u ↦ hL t ht u m₁ m₂))).trans
      (mul_le_of_le_one_right (by positivity) (norm_simplex_weights_le_one m₂))
    have hdist := dist_simplexProj_weights_le x y; rw [dist_eq_norm] at h2 hdist
    rw [kolmogorovField, kolmogorovField, ← sub_add_sub_cancel (⇑m₁.weights ᵥ*
      G.relaxedQ t m₁ (ν t)) (⇑m₂.weights ᵥ* G.relaxedQ t m₁ (ν t)) _,
      ← Matrix.sub_vecMul, ← Matrix.vecMul_sub]
    have hsum : ‖(⇑m₁.weights - ⇑m₂.weights) ᵥ* G.relaxedQ t m₁ (ν t) +
          ⇑m₂.weights ᵥ* (G.relaxedQ t m₁ (ν t) - G.relaxedQ t m₂ (ν t))‖ ≤
        ((d : ℝ) * M + (d : ℝ) * (L : ℝ)) * ‖⇑m₁.weights - ⇑m₂.weights‖ :=
      (norm_add_le _ _).trans <| (add_le_add h1 h2).trans_eq (by ring)
    exact hsum.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq (by ring))
private def kolmogorovSolVec (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U)
    (hν : IsWeaklyMeasurableStrategy ν) : ℝ → Fin d → ℝ :=
  (kolmLip G hT hν).forwardSol (⇑m₀.weights)
private lemma kolmogorovSolVec_sum_eq_one (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) {ν : ℝ → Fin d → ProbabilityMeasure U}
    (hν : IsWeaklyMeasurableStrategy ν) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∑ i : Fin d, kolmogorovSolVec G hT m₀ ν hν t i = 1 := by
  rw [kolmogorovSolVec, (kolmLip G hT hν).forwardSol_eq_add_intervalIntegral (⇑m₀.weights) t ht]
  exact sum_add_intervalIntegral_vecMul G ht m₀ ((kolmLip G hT hν).integrableOn_comp
    ((kolmLip G hT hν).continuousOn_forwardSol (⇑m₀.weights)))
private lemma kolmogorovSolVec_nonneg (G : FiniteStateMFG T U d) (hT : 0 < T)
    (m₀ : Convexity.StdSimplex ℝ (Fin d)) {ν : ℝ → Fin d → ProbabilityMeasure U}
    (hν : IsWeaklyMeasurableStrategy ν) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : Fin d) :
    0 ≤ kolmogorovSolVec G hT m₀ ν hν t i := by
  let x := kolmogorovSolVec G hT m₀ ν hν
  refine nonneg_of_ac_sqNeg_le x (fun s ↦ kolmogorovField G ν s (x s)) 0 hT le_rfl
    ((kolmLip G hT hν).absolutelyContinuousOnInterval_forwardSol _) (fun j ↦ by
      simp only [x, kolmogorovSolVec, (kolmLip G hT hν).forwardSol_initial]; exact m₀.nonneg j)
    ((kolmLip G hT hν).ae_hasDerivAt_forwardSol _) ?_ ht i
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hsT
  rw [zero_mul]; simp only [kolmogorovField, Matrix.vecMul, dotProduct]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  rcases le_or_gt 0 (x s j) with hj | hj; · simp [hj]
  · refine mul_nonpos_of_nonpos_of_nonneg (by linarith [le_max_left (0 : ℝ) (-x s j)])
      (Finset.sum_nonneg fun k _ ↦ ?_)
    rcases eq_or_ne k j with rfl | hkj
    · rw [simplexProj_weights_eq_zero_of_sum_eq_one_of_nonpos
        (kolmogorovSolVec_sum_eq_one G hT m₀ hν hsT) hj.le, zero_mul]
    · exact mul_nonneg ((simplexProj (x s)).nonneg k)
        ((G.isKolmogorov_relaxedQ hsT _ (ν s)).isMetzler j k hkj.symm)
section KolmogorovSolAPI
variable (G : FiniteStateMFG T U d) (hT : 0 < T) (m₀ : Convexity.StdSimplex ℝ (Fin d))
  (ν : ℝ → Fin d → ProbabilityMeasure U) (hν : IsWeaklyMeasurableStrategy ν)
/-- The unique global Carathéodory forward Kolmogorov trajectory `m(t) ∈ Σ^d` on `[0, T]`. -/
@[nolint defsWithUnderscore]
def kolmogorovSol (t : ℝ) : Convexity.StdSimplex ℝ (Fin d) :=
  simplexProj (kolmogorovSolVec G hT m₀ ν hν t)
private lemma kolmogorovSol_weights_eq {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (⇑(G.kolmogorovSol hT m₀ ν hν t).weights : Fin d → ℝ) = kolmogorovSolVec G hT m₀ ν hν t := by
  let mt := simplexOfVec (kolmogorovSolVec G hT m₀ ν hν t)
    (kolmogorovSolVec_nonneg G hT m₀ hν ht) (kolmogorovSolVec_sum_eq_one G hT m₀ hν ht)
  rw [show G.kolmogorovSol hT m₀ ν hν t = mt by
    simpa [kolmogorovSol, mt] using simplexProj_eq_self mt]
  exact coe_simplexOfVec_weights _ _ _
@[simp] theorem kolmogorovSol_initial : G.kolmogorovSol hT m₀ ν hν 0 = m₀ := by
  simp [kolmogorovSol, kolmogorovSolVec]
theorem continuousOn_kolmogorovSol_weights : ContinuousOn
    (fun t ↦ (⇑(G.kolmogorovSol hT m₀ ν hν t).weights : Fin d → ℝ)) (Set.Icc 0 T) :=
  ((kolmLip G hT hν).continuousOn_forwardSol (⇑m₀.weights)).congr
    fun _ ht ↦ kolmogorovSol_weights_eq G hT m₀ ν hν ht
theorem continuousOn_kolmogorovSol : ContinuousOn (G.kolmogorovSol hT m₀ ν hν) (Set.Icc 0 T) :=
  (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin d)).continuousOn_iff.mpr
    (G.continuousOn_kolmogorovSol_weights hT m₀ ν hν)
theorem kolmogorovSol_eq_add_intervalIntegral {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (⇑(G.kolmogorovSol hT m₀ ν hν t).weights : Fin d → ℝ) = ⇑m₀.weights + ∫ s in 0..t,
      (⇑(G.kolmogorovSol hT m₀ ν hν s).weights) ᵥ* G.relaxedQ s (G.kolmogorovSol hT m₀ ν hν s)
        (ν s) := by
  rw [kolmogorovSol_weights_eq G hT m₀ ν hν ht]
  exact (kolmLip G hT hν).forwardSol_eq_add_intervalIntegral (⇑m₀.weights) t ht
theorem isKolmogorovSolution_kolmogorovSol :
    G.IsKolmogorovSolution m₀ ν (G.kolmogorovSol hT m₀ ν hν) := by
  refine (G.isKolmogorovSolution_iff).mpr ⟨((kolmLip G hT hν)
    |>.absolutelyContinuousOnInterval_forwardSol (⇑m₀.weights)).congr fun t ht ↦
      (kolmogorovSol_weights_eq G hT m₀ ν hν (Set.uIcc_of_le hT.le ▸ ht)).symm,
    G.kolmogorovSol_initial hT m₀ ν hν, ?_⟩
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hd := (kolmLip G hT hν).ae_hasDerivAt_forwardSol (⇑m₀.weights)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hd
  filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with t hderiv ht
  exact hderiv.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
    kolmogorovSol_weights_eq G hT m₀ ν hν (Set.Ioo_subset_Icc_self hs))
end KolmogorovSolAPI
/-- Uniqueness of solutions to the forward Kolmogorov Carathéodory ODE on `[0, T]`. -/
theorem eqOn_kolmogorovSol (G : FiniteStateMFG T U d) (hT : 0 < T)
    {m₀ : Convexity.StdSimplex ℝ (Fin d)} {ν : ℝ → Fin d → ProbabilityMeasure U}
    (hν : IsWeaklyMeasurableStrategy ν) {m : ℝ → Convexity.StdSimplex ℝ (Fin d)}
    (hm : G.IsKolmogorovSolution m₀ ν m) :
    Set.EqOn m (G.kolmogorovSol hT m₀ ν hν) (Set.Icc 0 T) := by
  obtain ⟨hm_ac, hm_0, hm_deriv⟩ := (G.isKolmogorovSolution_iff).mp hm
  have hy_c := continuousOn_Icc_of_ac hT.le hm_ac
  have heq := (kolmLip G hT hν).eqOn_forwardSol_of_eq_add_intervalIntegral hy_c fun t ht ↦ by
    simpa [hm_0, kolmogorovField, simplexProj_eq_self] using
      eq_add_intervalIntegral_of_ac_ae_deriv hT.le hm_ac
        ((kolmLip G hT hν).integrableOn_comp hy_c)
        (by filter_upwards [hm_deriv] with s hs; simpa [kolmogorovField] using hs) t ht
  exact fun t ht ↦ by simpa [kolmogorovSol, kolmogorovSolVec] using
    (simplexProj_eq_self (m t)).symm.trans (congr_arg simplexProj (heq ht))
end KolmogorovODE

/-! ### 4. Linear Kolmogorov ODE and Positivity -/
section LinearKolmogorovODE
variable {T : ℝ} {U : Type*} {d : ℕ}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [BorelSpace U] [NeZero d]
/-- Nonnegativity of every coordinate of any solution to the linear Kolmogorov ODE. -/
theorem nonneg_of_isLinearKolmogorovSolution (G : FiniteStateMFG T U d) (hT : 0 < T)
    {μ₀ : Convexity.StdSimplex ℝ (Fin d)} {m : ℝ → Convexity.StdSimplex ℝ (Fin d)}
    {ν : ℝ → Fin d → ProbabilityMeasure U} {μ : ℝ → Fin d → ℝ}
    (hμ : G.IsLinearKolmogorovSolution μ₀ m ν μ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : Fin d) :
    0 ≤ μ t i := by
  obtain ⟨hμ_ac, hμ_0, hμ_deriv⟩ := (G.isLinearKolmogorovSolution_iff).mp hμ
  let M := qBound G hT; have hM0 : 0 ≤ M := qBound_nonneg G hT
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hμ_deriv
  refine nonneg_of_ac_sqNeg_le μ (fun s ↦ μ s ᵥ* G.relaxedQ s (m s) (ν s)) (2 * (d : ℝ) * M) hT
    (by positivity) hμ_ac (fun j ↦ by rw [hμ_0]; exact μ₀.nonneg j) hμ_deriv ?_ ht i
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hsT
  let Q := G.relaxedQ s (m s) (ν s)
  let neg : Fin d → ℝ := fun j ↦ max 0 (-μ s j); let pos : Fin d → ℝ := fun j ↦ max 0 (μ s j)
  have hpos_sum : 0 ≤ ∑ j : Fin d, ∑ k : Fin d, neg j * pos k * Q k j :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ by
      rcases eq_or_ne k j with rfl | hkj
      · rcases le_total 0 (μ s k) with hk | hk <;> simp [neg, pos, hk]
      · exact mul_nonneg (mul_nonneg (le_max_left 0 _) (le_max_left 0 _))
          ((G.isKolmogorov_relaxedQ hsT (m s) (ν s)).isMetzler j k hkj.symm)
  have hneg_sum : 2 * ∑ j : Fin d, ∑ k : Fin d, neg j * neg k * Q k j ≤
      (2 * (d : ℝ) * M) * ∑ j : Fin d, sqNeg (μ s j) := by
    simp_rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ (by
      have hQ : Q k j ≤ M := (le_abs_self _).trans
        (abs_relaxedQ_le G (fun u ↦ abs_Q_le_qBound G hT s hsT (m s) u) k j)
      nlinarith [mul_nonneg (le_max_left 0 (-μ s j)) (le_max_left 0 (-μ s k)),
        two_mul_le_add_sq (neg j) (neg k)] :
      2 * (neg j * neg k * Q k j) ≤ M * (neg j ^ 2 + neg k ^ 2))).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, sqNeg, neg]; ring
  rw [show (∑ j : Fin d, (-2 * neg j) * (μ s ᵥ* Q) j) = (2 * ∑ j : Fin d, ∑ k : Fin d,
      neg j * neg k * Q k j) - 2 * ∑ j : Fin d, ∑ k : Fin d, neg j * pos k * Q k j by
    simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib,
      show ∀ k, μ s k = pos k - neg k from fun k ↦ by
        rcases le_total 0 (μ s k) with hk | hk <;> simp [pos, neg, hk]]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring]; linarith
private def linearKolmogorovField (G : FiniteStateMFG T U d)
    (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) (ν : ℝ → Fin d → ProbabilityMeasure U)
    (t : ℝ) (y : Fin d → ℝ) : Fin d → ℝ := y ᵥ* G.relaxedQ t (m t) (ν t)
private lemma linKolmLip (G : FiniteStateMFG T U d) (hT : 0 < T)
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} (hm : ContinuousOn m (Set.Icc 0 T))
    {ν : ℝ → Fin d → ProbabilityMeasure U} (hν : IsWeaklyMeasurableStrategy ν) :
    ODE.IsCaratheodoryLipschitzOn (linearKolmogorovField G m ν) 0 T
      (fun _ ↦ (d : ℝ) * qBound G hT) := by
  refine ⟨hT.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ mul_nonneg (Nat.cast_nonneg d) (qBound_nonneg G hT),
    fun y ↦ aestronglyMeasurable_vecMul_relaxedQ G hT y hm hν,
    by simp only [linearKolmogorovField, Matrix.zero_vecMul, integrableOn_zero], ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x y
  rw [linearKolmogorovField, linearKolmogorovField, ← Matrix.sub_vecMul]
  exact norm_vecMul_le_of_bound (x - y) (G.relaxedQ t (m t) (ν t)) (qBound_nonneg G hT)
    (abs_relaxedQ_le G (fun u ↦ abs_Q_le_qBound G hT t ht (m t) u))
/-- Exponential lower bound `μ₀.weights i * exp (-M * t) ≤ μ t i` for any linear Kolmogorov
solution under a uniform bound `M` on `|G.Q|`. -/
theorem ge_mul_exp_of_isLinearKolmogorovSolution (G : FiniteStateMFG T U d) (hT : 0 < T)
    {μ₀ : Convexity.StdSimplex ℝ (Fin d)} {m : ℝ → Convexity.StdSimplex ℝ (Fin d)}
    {ν : ℝ → Fin d → ProbabilityMeasure U} {μ : ℝ → Fin d → ℝ}
    (hμ : G.IsLinearKolmogorovSolution μ₀ m ν μ) {M : ℝ}
    (hM : ∀ t ∈ Set.Icc 0 T, ∀ m' : Convexity.StdSimplex ℝ (Fin d), ∀ u : U,
      ∀ j k : Fin d, |G.Q t m' u j k| ≤ M) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : Fin d) :
    μ₀.weights i * Real.exp (-M * t) ≤ μ t i := by
  obtain ⟨hμ_ac, hμ_0, hμ_deriv⟩ := (G.isLinearKolmogorovSolution_iff).mp hμ
  let ψ : ℝ → ℝ := fun s ↦ μ s i * Real.exp (M * s)
  have hψ_t_ac : AbsolutelyContinuousOnInterval ψ 0 t :=
    ((hμ_ac.comp_of_contDiffAt fun _ _ ↦ (coordProj d i).contDiff.contDiffAt).mul
      (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval.comp_of_contDiffAt
        fun _ _ ↦ (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt)).mono
      (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by simpa [Set.uIcc_of_le hT.le] using ht))
  have hd_nonneg : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t), 0 ≤ deriv ψ s := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hμ_deriv
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2)
      hμ_deriv, ae_restrict_mem measurableSet_Icc] with s hs_deriv hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    rw [(((hasDerivAt_coord hs_deriv i).fun_mul
      ((hasDerivAt_id' s).const_mul M).exp).congr_deriv (by ring) : HasDerivAt ψ
      (((μ s ᵥ* G.relaxedQ s (m s) (ν s)) i + M * μ s i) * Real.exp (M * s)) s).deriv]
    refine mul_nonneg ?_ (Real.exp_nonneg _)
    have hnn (j : Fin d) : 0 ≤ μ s j := G.nonneg_of_isLinearKolmogorovSolution hT hμ hsT j
    have hsum_le :
        μ s i * G.relaxedQ s (m s) (ν s) i i ≤ (μ s ᵥ* G.relaxedQ s (m s) (ν s)) i := by
      rw [Matrix.vecMul, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hnn j)
        ((G.isKolmogorov_relaxedQ hsT (m s) (ν s)).isMetzler i j
          (Finset.ne_of_mem_erase hj).symm))
    linarith [mul_le_mul_of_nonneg_left
      (neg_le_of_abs_le (abs_relaxedQ_le G (ν := ν s) (fun u ↦ hM s hsT (m s) u) i i)) (hnn i)]
  have hint0 := intervalIntegral.integral_mono_ae_restrict ht.1
    (intervalIntegrable_const (c := (0 : ℝ))) hψ_t_ac.intervalIntegrable_deriv hd_nonneg
  simp only [intervalIntegral.integral_zero, hψ_t_ac.integral_deriv_eq_sub, ψ, hμ_0, mul_zero,
    Real.exp_zero, mul_one] at hint0
  exact (mul_le_mul_of_nonneg_right (sub_nonneg.mp hint0) (Real.exp_nonneg _)).trans_eq <| by
    rw [mul_assoc, ← Real.exp_add, show M * t + -M * t = 0 by ring, Real.exp_zero, mul_one]
section LinearKolmogorovSolAPI
variable (G : FiniteStateMFG T U d) (hT : 0 < T) (μ₀ : Convexity.StdSimplex ℝ (Fin d))
  (m : ℝ → Convexity.StdSimplex ℝ (Fin d)) (hm : ContinuousOn m (Set.Icc 0 T))
  (ν : ℝ → Fin d → ProbabilityMeasure U) (hν : IsWeaklyMeasurableStrategy ν)
/-- The unique global solution `μ(t)` on `[0, T]` to the linear Kolmogorov ODE
`dμ/dt = μ(t) 𝒬(t, m(t), ν(t))`, `μ(0) = μ₀`. -/
@[nolint defsWithUnderscore]
def linearKolmogorovSol (t : ℝ) : Fin d → ℝ := (linKolmLip G hT hm hν).forwardSol (⇑μ₀.weights) t
theorem continuousOn_linearKolmogorovSol :
    ContinuousOn (G.linearKolmogorovSol hT μ₀ m hm ν hν) (Set.Icc 0 T) :=
  (linKolmLip G hT hm hν).continuousOn_forwardSol (⇑μ₀.weights)
@[simp] theorem linearKolmogorovSol_initial :
    G.linearKolmogorovSol hT μ₀ m hm ν hν 0 = ⇑μ₀.weights :=
  (linKolmLip G hT hm hν).forwardSol_initial (⇑μ₀.weights)
theorem linearKolmogorovSol_eq_add_intervalIntegral {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    G.linearKolmogorovSol hT μ₀ m hm ν hν t = ⇑μ₀.weights + ∫ s in 0..t,
      G.linearKolmogorovSol hT μ₀ m hm ν hν s ᵥ* G.relaxedQ s (m s) (ν s) :=
  (linKolmLip G hT hm hν).forwardSol_eq_add_intervalIntegral (⇑μ₀.weights) t ht
theorem isLinearKolmogorovSolution_linearKolmogorovSol :
    G.IsLinearKolmogorovSolution μ₀ m ν (G.linearKolmogorovSol hT μ₀ m hm ν hν) :=
  (G.isLinearKolmogorovSolution_iff).mpr
    ⟨(linKolmLip G hT hm hν).absolutelyContinuousOnInterval_forwardSol (⇑μ₀.weights),
      G.linearKolmogorovSol_initial hT μ₀ m hm ν hν, by
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
        exact (linKolmLip G hT hm hν).ae_hasDerivAt_forwardSol (⇑μ₀.weights)⟩
theorem linearKolmogorovSol_nonneg {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : Fin d) :
    0 ≤ G.linearKolmogorovSol hT μ₀ m hm ν hν t i :=
  G.nonneg_of_isLinearKolmogorovSolution hT
    (G.isLinearKolmogorovSolution_linearKolmogorovSol hT μ₀ m hm ν hν) ht i
theorem sum_linearKolmogorovSol_eq_one {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∑ i : Fin d, G.linearKolmogorovSol hT μ₀ m hm ν hν t i = 1 := by
  rw [G.linearKolmogorovSol_eq_add_intervalIntegral hT μ₀ m hm ν hν ht]
  exact sum_add_intervalIntegral_vecMul G ht μ₀ ((linKolmLip G hT hm hν).integrableOn_comp
    (G.continuousOn_linearKolmogorovSol hT μ₀ m hm ν hν))
theorem linearKolmogorovSol_ge_mul_exp {M : ℝ}
    (hM : ∀ t ∈ Set.Icc 0 T, ∀ m' : Convexity.StdSimplex ℝ (Fin d), ∀ u : U,
      ∀ j k : Fin d, |G.Q t m' u j k| ≤ M) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : Fin d) :
    μ₀.weights i * Real.exp (-M * t) ≤ G.linearKolmogorovSol hT μ₀ m hm ν hν t i :=
  G.ge_mul_exp_of_isLinearKolmogorovSolution hT
    (G.isLinearKolmogorovSolution_linearKolmogorovSol hT μ₀ m hm ν hν) hM ht i
end LinearKolmogorovSolAPI
/-- Uniqueness of solutions to the linear forward Kolmogorov ODE on `[0, T]`. -/
theorem eqOn_linearKolmogorovSol (G : FiniteStateMFG T U d) (hT : 0 < T)
    {μ₀ : Convexity.StdSimplex ℝ (Fin d)} {m : ℝ → Convexity.StdSimplex ℝ (Fin d)}
    (hm : ContinuousOn m (Set.Icc 0 T)) {ν : ℝ → Fin d → ProbabilityMeasure U}
    (hν : IsWeaklyMeasurableStrategy ν) {μ : ℝ → Fin d → ℝ}
    (hμ : G.IsLinearKolmogorovSolution μ₀ m ν μ) :
    Set.EqOn μ (G.linearKolmogorovSol hT μ₀ m hm ν hν) (Set.Icc 0 T) := by
  obtain ⟨hμ_ac, hμ_0, hμ_deriv⟩ := (G.isLinearKolmogorovSolution_iff).mp hμ
  have hμ_c := continuousOn_Icc_of_ac hT.le hμ_ac
  exact (linKolmLip G hT hm hν).eqOn_forwardSol_of_eq_add_intervalIntegral hμ_c fun t ht ↦ by
    simpa [hμ_0] using eq_add_intervalIntegral_of_ac_ae_deriv hT.le hμ_ac
      ((linKolmLip G hT hm hν).integrableOn_comp hμ_c) hμ_deriv t ht
/-- Strict positivity of `μ(t)` on `[0, T]` whenever `μ₀` is strictly positive. -/
theorem pos_of_isLinearKolmogorovSolution_of_isStrictlyPositive (G : FiniteStateMFG T U d)
    (hT : 0 < T) {μ₀ : Convexity.StdSimplex ℝ (Fin d)} (hμ₀ : IsStrictlyPositive μ₀)
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} {ν : ℝ → Fin d → ProbabilityMeasure U}
    {μ : ℝ → Fin d → ℝ} (hμ : G.IsLinearKolmogorovSolution μ₀ m ν μ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) (i : Fin d) : 0 < μ t i :=
  lt_of_lt_of_le (mul_pos (isStrictlyPositive_iff.mp hμ₀ i) (Real.exp_pos _))
    (G.ge_mul_exp_of_isLinearKolmogorovSolution hT hμ (abs_Q_le_qBound G hT) ht i)
end LinearKolmogorovODE

/-! ### 5. Backward Bellman ODE and $C^1$ Regularity -/
section BellmanODE
variable {T : ℝ} {U : Type*} {d : ℕ}
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [Nonempty U] [NeZero d]
private lemma norm_hamiltonian_sub_le (G : FiniteStateMFG T U d) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (m : Convexity.StdSimplex ℝ (Fin d)) {M_Q : ℝ}
    (hMQ : ∀ u : U, ∀ i j : Fin d, |G.Q t m u i j| ≤ M_Q) (φ₁ φ₂ : Fin d → ℝ) :
    ‖G.hamiltonian t m φ₁ - G.hamiltonian t m φ₂‖ ≤ (d : ℝ) * M_Q * ‖φ₁ - φ₂‖ := by
  have hMQ0 : 0 ≤ M_Q := (abs_nonneg _).trans (hMQ (Classical.arbitrary U) 0 0)
  have hc (ψ₁ ψ₂ : Fin d → ℝ) (i : Fin d) :
      G.hamiltonian t m ψ₁ i - G.hamiltonian t m ψ₂ i ≤ (d : ℝ) * M_Q * ‖ψ₁ - ψ₂‖ := by
    obtain ⟨u, _⟩ := G.exists_maximizer_hamiltonian ht m ψ₁ i
    have hsum : ∑ j : Fin d, G.Q t m u i j * (ψ₁ j - ψ₂ j) ≤ (d : ℝ) * M_Q * ‖ψ₁ - ψ₂‖ :=
      (Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
        mul_le_mul (hMQ u i j) (abs_apply_le_norm (ψ₁ - ψ₂) j) (abs_nonneg _) hMQ0).trans_eq
        (by simp [mul_assoc])
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hsum
    linarith [G.purePayoff_le_hamiltonian ht m ψ₂ i u]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [norm_sub_rev φ₂ φ₁ ▸ hc φ₂ φ₁ i], hc φ₁ φ₂ i⟩
private lemma norm_hamiltonian_zero_le (G : FiniteStateMFG T U d) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (m : Convexity.StdSimplex ℝ (Fin d)) {M_g : ℝ}
    (hMg : ∀ u : U, ∀ i : Fin d, |G.g t m u i| ≤ M_g) : ‖G.hamiltonian t m 0‖ ≤ M_g := by
  refine (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (hMg (Classical.arbitrary U) 0))).2
    fun i ↦ ?_
  obtain ⟨u, hu⟩ := G.exists_maximizer_hamiltonian ht m 0 i
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hu
  rw [Real.norm_eq_abs, ← hu]; exact hMg u i
private lemma continuous_hamiltonian_comp (G : FiniteStateMFG T U d) (hT : 0 < T)
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} (hm : ContinuousOn m (Set.Icc 0 T)) :
    Continuous (fun p : Set.Icc 0 T × (Fin d → ℝ) ↦ G.hamiltonian p.1.1 (m p.1.1) p.2) := by
  refine continuous_pi fun i ↦ Metric.continuous_iff.2 fun ⟨t₀, φ₀⟩ ε hε ↦ ?_
  let F : Set.Icc 0 T × U → ℝ := fun q ↦
    (∑ j : Fin d, G.Q q.1.1 (m q.1.1) q.2 i j * φ₀ j) + G.g q.1.1 (m q.1.1) q.2 i
  have hF : Continuous F := by
    have hp : Continuous fun q : Set.Icc 0 T × U ↦ (q.1, (m q.1.1, q.2)) :=
      continuous_fst.prodMk ((hm.domRestrict.comp continuous_fst).prodMk continuous_snd)
    have hQm (j : Fin d) := (G.continuous_Q_entry i j).comp hp
    have hgm := (G.continuous_g_entry i).comp hp; dsimp [F]; fun_prop
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hF) (ε / 3) (by positivity)
  let M_Q := qBound G hT; have hMQ0 : 0 ≤ M_Q := qBound_nonneg G hT
  let δ₂ : ℝ := (ε / 3) / ((d : ℝ) * M_Q + 1)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ (by positivity), fun ⟨t, φ⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq] at hdist; obtain ⟨ht_lt, hφ_lt⟩ := max_lt_iff.mp hdist
  have hF_unif (u : U) : |F (t, u) - F (t₀, u)| < ε / 3 := by
    simpa [Real.dist_eq] using huc (by simpa [Prod.dist_eq] using (lt_min_iff.mp ht_lt).1)
  have hH_t : |G.hamiltonian t.1 (m t.1) φ₀ i - G.hamiltonian t₀.1 (m t₀.1) φ₀ i| ≤ ε / 3 := by
    obtain ⟨ut, _⟩ := G.exists_maximizer_hamiltonian t.2 (m t.1) φ₀ i
    obtain ⟨u0, _⟩ := G.exists_maximizer_hamiltonian t₀.2 (m t₀.1) φ₀ i
    exact abs_le.mpr
      ⟨by linarith [G.purePayoff_le_hamiltonian t.2 (m t.1) φ₀ i u0, (abs_lt.mp (hF_unif u0)).1],
       by
        linarith [G.purePayoff_le_hamiltonian t₀.2 (m t₀.1) φ₀ i ut, (abs_lt.mp (hF_unif ut)).2]⟩
  have hH_φ : |G.hamiltonian t.1 (m t.1) φ i - G.hamiltonian t.1 (m t.1) φ₀ i| < ε / 3 := by
    have hle := (abs_apply_le_norm _ i).trans
      (G.norm_hamiltonian_sub_le t.2 (m t.1) (fun u ↦ abs_Q_le_qBound G hT t.1 t.2 (m t.1) u)
        φ φ₀)
    have hlt : ((d : ℝ) * M_Q + 1) * ‖φ - φ₀‖ < ε / 3 := (mul_lt_mul_of_pos_left
      (by simpa [dist_eq_norm] using (lt_min_iff.mp hφ_lt).2) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
    rw [Pi.sub_apply] at hle; nlinarith [norm_nonneg (φ - φ₀)]
  rw [Real.dist_eq]; linarith [abs_sub_le (G.hamiltonian t.1 (m t.1) φ i)
    (G.hamiltonian t.1 (m t.1) φ₀ i) (G.hamiltonian t₀.1 (m t₀.1) φ₀ i)]
private lemma bellmanLip (G : FiniteStateMFG T U d) (hT : 0 < T)
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} (hm : ContinuousOn m (Set.Icc 0 T)) :
    ODE.IsCaratheodoryLipschitzOn (fun t φ ↦ -G.hamiltonian t (m t) φ) 0 T
      (fun _ ↦ (d : ℝ) * qBound G hT) := by
  have hcont (φ : Fin d → ℝ) : ContinuousOn (fun t ↦ -G.hamiltonian t (m t) φ) (Set.Icc 0 T) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((G.continuous_hamiltonian_comp hT hm).neg.comp (continuous_id.prodMk continuous_const))
  refine ⟨hT.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ mul_nonneg (Nat.cast_nonneg d) (qBound_nonneg G hT),
    fun φ ↦ (hcont φ).aestronglyMeasurable measurableSet_Icc, (hcont 0).integrableOn_Icc, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht φ₁ φ₂
  rw [neg_sub_neg, norm_sub_rev φ₁ φ₂]
  exact G.norm_hamiltonian_sub_le ht (m t) (fun u ↦ abs_Q_le_qBound G hT t ht (m t) u) φ₂ φ₁
section BellmanSolAPI
variable (G : FiniteStateMFG T U d) (hT : 0 < T) (m : ℝ → Convexity.StdSimplex ℝ (Fin d))
  (hm : ContinuousOn m (Set.Icc 0 T)) (φT : Fin d → ℝ)
/-- The unique global backward Carathéodory solution `φ(t)` on `[0, T]` to the Bellman ODE
`dφ/dt = -H(t, m(t), φ(t))` with terminal value `φ(T) = φT`. -/
@[nolint defsWithUnderscore]
def bellmanSol (t : ℝ) : Fin d → ℝ := (bellmanLip G hT hm).backwardSol φT t
@[simp] theorem bellmanSol_terminal : G.bellmanSol hT m hm φT T = φT :=
  (bellmanLip G hT hm).backwardSol_terminal φT
theorem continuousOn_bellmanSol : ContinuousOn (G.bellmanSol hT m hm φT) (Set.Icc 0 T) :=
  (bellmanLip G hT hm).continuousOn_backwardSol φT
theorem bellmanSol_eq_add_intervalIntegral {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    G.bellmanSol hT m hm φT t =
      φT + ∫ s in t..T, G.hamiltonian s (m s) (G.bellmanSol hT m hm φT s) := by
  simpa [bellmanSol, intervalIntegral.integral_neg, sub_neg_eq_add] using
    (bellmanLip G hT hm).backwardSol_eq_sub_intervalIntegral φT t ht
theorem isBellmanSolution_bellmanSol : G.IsBellmanSolution m (G.bellmanSol hT m hm φT) :=
  (G.isBellmanSolution_iff).mpr
    ⟨(bellmanLip G hT hm).absolutelyContinuousOnInterval_backwardSol φT, by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact (bellmanLip G hT hm).ae_hasDerivAt_backwardSol φT⟩
/-- Differentiability within `[0, T]` of `bellmanSol` via the fundamental theorem of calculus. -/
theorem hasDerivWithinAt_bellmanSol {t : ℝ} (ht : t ∈ Set.Icc 0 T) : HasDerivWithinAt
    (G.bellmanSol hT m hm φT) (-G.hamiltonian t (m t) (G.bellmanSol hT m hm φT t))
    (Set.Icc 0 T) t := by
  let φ := G.bellmanSol hT m hm φT
  let F : C(Set.Icc 0 T, Fin d → ℝ) := ⟨fun s ↦ G.hamiltonian s.1 (m s.1) (φ s.1),
    (G.continuous_hamiltonian_comp hT hm).comp
      (continuous_id.prodMk (G.continuousOn_bellmanSol hT m hm φT).domRestrict)⟩
  let G_ext := Set.IccExtend hT.le F; have hF := F.continuous.Icc_extend' (h := hT.le)
  have hderiv : HasDerivAt (fun u ↦ φT + ∫ s in u..T, G_ext s) (-G_ext t) t := by
    simpa only [zero_add] using (hasDerivAt_const t φT).fun_add
      (intervalIntegral.integral_hasDerivAt_left (hF.intervalIntegrable t T)
        hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt)
  have hcongr : ∀ u ∈ Set.Icc 0 T, φ u = φT + ∫ s in u..T, G_ext s := fun u hu ↦ by
    rw [show φ u = _ from G.bellmanSol_eq_add_intervalIntegral hT m hm φT hu]
    exact congr_arg (φT + ·) (intervalIntegral.integral_congr fun s hs ↦
      (Set.IccExtend_of_mem hT.le F (Set.Icc_subset_Icc_left hu.1
        (Set.uIcc_of_le hu.2 ▸ hs))).symm)
  exact (hderiv.hasDerivWithinAt.congr hcongr (hcongr t ht)).congr_deriv
    (congr_arg Neg.neg (Set.IccExtend_of_mem hT.le F ht))
/-- Uniform a priori bound on `bellmanSol` over `[0, T]` via backward Grönwall. -/
theorem norm_bellmanSol_le {M_Q M_g : ℝ}
    (hMQ : ∀ t ∈ Set.Icc 0 T, ∀ m' : Convexity.StdSimplex ℝ (Fin d), ∀ u : U,
      ∀ i j : Fin d, |G.Q t m' u i j| ≤ M_Q)
    (hMg : ∀ t ∈ Set.Icc 0 T, ∀ m' : Convexity.StdSimplex ℝ (Fin d), ∀ u : U,
      ∀ i : Fin d, |G.g t m' u i| ≤ M_g) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖G.bellmanSol hT m hm φT t‖ ≤ (‖φT‖ + T * M_g) * Real.exp ((d : ℝ) * M_Q * T) := by
  let φ := G.bellmanSol hT m hm φT; have hφ_cont := G.continuousOn_bellmanSol hT m hm φT
  let u₀ := Classical.arbitrary U
  have hMQ0 : 0 ≤ M_Q := (abs_nonneg _).trans (hMQ 0 ⟨le_rfl, hT.le⟩ (m 0) u₀ 0 0)
  have hMg0 : 0 ≤ M_g := (abs_nonneg _).trans (hMg 0 ⟨le_rfl, hT.le⟩ (m 0) u₀ 0)
  have hgr_ineq : ∀ r ∈ Set.Icc 0 T,
      ‖φ r‖ ≤ (‖φT‖ + T * M_g) + ∫ s in r..T, ((d : ℝ) * M_Q) * ‖φ s‖ := fun r hr ↦ by
    have hmi : IntervalIntegrable (fun s ↦ (d : ℝ) * M_Q * ‖φ s‖) volume r T :=
      ((continuousOn_const.mul hφ_cont.norm).mono
        (Set.Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc hr.2
    have hmono := (intervalIntegral.integral_mono_on hr.2
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
        ((by simpa using ((bellmanLip G hT hm).integrableOn_comp hφ_cont).neg :
          IntegrableOn (fun s ↦ G.hamiltonian s (m s) (φ s)) (Set.Icc 0 T)).mono_set
          (Set.Icc_subset_Icc_left hr.1))).norm
      (hmi.add (intervalIntegrable_const (c := M_g))) fun s hs ↦ by
        have hsT : s ∈ Set.Icc 0 T := ⟨hr.1.trans hs.1, hs.2⟩
        exact (norm_le_norm_sub_add _ (G.hamiltonian s (m s) 0)).trans (add_le_add
          (by simpa using
            G.norm_hamiltonian_sub_le hsT (m s) (fun u ↦ hMQ s hsT (m s) u) (φ s) 0)
          (G.norm_hamiltonian_zero_le hsT (m s) (fun u ↦ hMg s hsT (m s) u)))).trans_eq (by
        rw [intervalIntegral.integral_add hmi intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul])
    have hnorm : ‖φ r‖ ≤ ‖φT‖ + ∫ s in r..T, ‖G.hamiltonian s (m s) (φ s)‖ := by
      rw [show φ r = _ from G.bellmanSol_eq_add_intervalIntegral hT m hm φT hr]
      exact (norm_add_le _ _).trans
        (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hr.2))
    nlinarith [hr.1, hMg0]
  refine (ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hφ_cont.norm
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ by positivity) hgr_ineq t ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  rw [intervalIntegral.integral_const, smul_eq_mul]
  nlinarith [ht.1, mul_nonneg (Nat.cast_nonneg d) hMQ0]
end BellmanSolAPI
/-- Uniqueness of solutions to the backward Bellman ODE on `[0, T]` with terminal value `φT`. -/
theorem eqOn_bellmanSol (G : FiniteStateMFG T U d) (hT : 0 < T)
    {m : ℝ → Convexity.StdSimplex ℝ (Fin d)} (hm : ContinuousOn m (Set.Icc 0 T))
    {φT : Fin d → ℝ} {φ : ℝ → Fin d → ℝ} (hφ : G.IsBellmanSolution m φ) (hφT : φ T = φT) :
    Set.EqOn φ (G.bellmanSol hT m hm φT) (Set.Icc 0 T) := by
  obtain ⟨hφ_ac, hφ_deriv⟩ := (G.isBellmanSolution_iff).mp hφ
  have hφ_c := continuousOn_Icc_of_ac hT.le hφ_ac
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hφ_deriv
  exact (bellmanLip G hT hm).eqOn_backwardSol_of_eq_sub_intervalIntegral hφ_c fun t ht ↦ by
    simpa [hφT] using
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        hT.le ((bellmanLip G hT hm).integrableOn_comp hφ_c)).1 ⟨hφ_ac, hφ_deriv⟩ t ht
end BellmanODE
end FiniteStateMFG
end
end Papers.arxiv_2204_08736
