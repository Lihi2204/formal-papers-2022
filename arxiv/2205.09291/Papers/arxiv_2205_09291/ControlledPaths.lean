module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amarjit Budhiraja, Adam Waterbury, "Empirical Measure Large Deviations for Reinforced Chains on
Finite Spaces", arXiv:2205.09291 (v1), https://arxiv.org/abs/2205.09291. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import Papers.arxiv_2205_09291.Defs
public import Papers.arxiv_2205_09291.TimeGrid
public import Papers.arxiv_2205_09291.VariationalRep

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Deterministic Controlled Paths and Reversed Pathwise Measures

This module formalizes the deterministic pathwise constructions and identities from Section 2
(`sec:controlproc`) and Lemma 6 (`lem:lemtight`) of Budhiraja and Waterbury (`arXiv:2205.09291v1`),
building on `discreteEmp`, `discreteEmp_succ`, and `l1Dist_discreteEmp_succ_le` from
`VariationalRep`:

1. **Continuous linear interpolation `L̄^n(t)` (`eq:411`, `eq:522`)**: `interpEmp`, grid-node
   agreement `interpEmp_timeNode`, global $2$-Lipschitz regularity `l1Dist_interpEmp_le`,
   grid-floor discretization bound `l1Dist_interpEmp_timeFloor_le` (`eq:weaklimitleqn3`), and
   integral evolution equation `interpEmp_eq_integral` (`eq:522`).
2. **Time-reversed trajectory `Ľ^n(t)` (`eq:526`, `eq:timrev`)**: `revInterpEmp`, boundary
   evaluations, global $2$-Lipschitz regularity `l1Dist_revInterpEmp_le`, and the reversed integral
   evolution identity `revInterpEmp_eq_integral` (`eq:timrev`).
3. **Reversed step-weight marginal, `γ^n, β^n, θ^n`, `Λ̌^n`, and chain rule (`eq:525`, `eq:527`,
   `eq:540`, `eq:541`)**: `stepWeightRevMeasure`, tail lower bound
   `stepWeightRevMeasure_real_Iic_ge`, `revPiecewiseKernel`, `gammaMeasure`, `betaMeasure`,
   `thetaMeasure`, `toReal_klDiv_betaMeasure_thetaMeasure`, and `revActionMeasure` with vague
   relative compactness `isCompact_closure_setOf_revActionMeasure`.

## Main declarations

- `Papers.arxiv_2205_09291.interpEmp`, `interpEmp_timeNode`,
  `interpEmp_of_ge_timeNode`, `l1Dist_interpEmp_le`, `l1Dist_interpEmp_timeFloor_le`,
  `interpEmp_eq_integral`
- `Papers.arxiv_2205_09291.revInterpEmp`, `revInterpEmp_zero`, `revInterpEmp_of_le`,
  `revInterpEmp_of_ge`, `l1Dist_revInterpEmp_le`, `revInterpEmp_eq_integral`
- `Papers.arxiv_2205_09291.stepWeightRevMeasure`,
  `stepWeightRevMeasure_real_Iic_ge`, `revPiecewiseKernel`,
  `gammaMeasure`, `betaMeasure`, `thetaMeasure`, `toReal_klDiv_betaMeasure_thetaMeasure`,
  `revActionMeasure`, `revActionMeasure_univ_prod_Iic_le`,
  `isCompact_closure_setOf_revActionMeasure`

## Source correspondence

- Section 2: , ,
  , , , , ,
  , .
- Section 2.1:
  `l1Dist_interpEmp_timeFloor_le`, `stepWeightRevMeasure_real_Iic_ge`,
  `isCompact_closure_setOf_revActionMeasure`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2205_09291

/-! ### 1. Continuous Linear Interpolation `L̄^n(t)` (`eq:411`, `eq:522`) -/

section InterpEmp

variable {d n : ℕ}

private lemma discreteEmp_eq_of_ge (y : Fin (n + 1) → Fin d) {k : ℕ} (hk : n ≤ k) :
    discreteEmp y k = discreteEmp y n := by
  rw [discreteEmp_of_ge y hk, discreteEmp_self]

private noncomputable def interpWeight (t : ℝ) : ℝ :=
  ((timeIndex t + 2 : ℕ) : ℝ) * (t - timeNode (timeIndex t))

private lemma interpWeight_mem_Icc {t : ℝ} (ht : 0 ≤ t) :
    interpWeight t ∈ Set.Icc (0 : ℝ) 1 := by
  have hlo : timeNode (timeIndex t) ≤ t := timeNode_timeIndex_le ht
  have hhi : t < timeNode (timeIndex t + 1) := lt_timeNode_timeIndex_succ ht
  rw [timeNode_succ] at hhi
  have hpos : (0 : ℝ) < ((timeIndex t + 2 : ℕ) : ℝ) := by positivity
  refine ⟨mul_nonneg hpos.le (sub_nonneg.mpr hlo), ?_⟩
  calc
    interpWeight t ≤ ((timeIndex t + 2 : ℕ) : ℝ) * ((timeIndex t + 2 : ℕ) : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (by linarith) hpos.le
    _ = 1 := mul_inv_cancel₀ hpos.ne'

private noncomputable def interpEmpFun (y : Fin (n + 1) → Fin d) (t : ℝ≥0) :
    ProbabilityMeasure (Fin d) :=
  if timeIndex (t : ℝ) < n then
    probMix (interpWeight (t : ℝ)) (interpWeight_mem_Icc t.2)
      (discreteEmp y (timeIndex (t : ℝ))) (discreteEmp y (timeIndex (t : ℝ) + 1))
  else
    discreteEmp y n

private lemma probVec_interpEmpFun_of_mem_Icc (y : Fin (n + 1) → Fin d) {k : ℕ} {u : ℝ}
    (hu : u ∈ Set.Icc (timeNode k) (timeNode (k + 1))) (x : Fin d) :
    probVec (interpEmpFun y u.toNNReal) x =
      (1 - ((k + 2 : ℕ) : ℝ) * (u - timeNode k)) * probVec (discreteEmp y k) x +
        (((k + 2 : ℕ) : ℝ) * (u - timeNode k)) * probVec (discreteEmp y (k + 1)) x := by
  have hu_coe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u ((timeNode_nonneg k).trans hu.1)
  by_cases hlt : u < timeNode (k + 1)
  · have hidx : timeIndex u = k := timeIndex_eq_of_mem_Ico hu.1 hlt
    by_cases hkn : k < n
    · have hif : timeIndex (u.toNNReal : ℝ) < n := by rw [hu_coe, hidx]; exact hkn
      dsimp only [interpEmpFun]
      split_ifs
      rw [probVec_probMix, interpWeight, hu_coe, hidx]
    · have hif : ¬ timeIndex (u.toNNReal : ℝ) < n := by rw [hu_coe, hidx]; exact hkn
      dsimp only [interpEmpFun]
      split_ifs
      rw [discreteEmp_eq_of_ge y (not_lt.mp hkn),
        discreteEmp_eq_of_ge y (by omega : n ≤ k + 1)]
      ring
  · have heq : u = timeNode (k + 1) := le_antisymm hu.2 (not_lt.mp hlt)
    have htheta : ((k + 2 : ℕ) : ℝ) * (u - timeNode k) = 1 := by
      rw [heq, timeNode_sub_timeNode]; exact mul_inv_cancel₀ (by positivity)
    rw [htheta, sub_self, zero_mul, zero_add, one_mul]
    have hidx : timeIndex u = k + 1 := by rw [heq, timeIndex_timeNode]
    by_cases hk1n : k + 1 < n
    · have hif : timeIndex (u.toNNReal : ℝ) < n := by rw [hu_coe, hidx]; exact hk1n
      dsimp only [interpEmpFun]
      split_ifs
      rw [probVec_probMix]
      have hw0 : interpWeight (u.toNNReal : ℝ) = 0 := by rw [hu_coe, heq]; simp [interpWeight]
      rw [hw0, hu_coe, hidx]
      ring
    · have hif : ¬ timeIndex (u.toNNReal : ℝ) < n := by rw [hu_coe, hidx]; exact hk1n
      dsimp only [interpEmpFun]
      split_ifs
      rw [discreteEmp_eq_of_ge y (not_lt.mp hk1n)]

private lemma l1Dist_interpEmpFun_le_of_mem_Icc (y : Fin (n + 1) → Fin d) {k : ℕ} {u v : ℝ}
    (hu : u ∈ Set.Icc (timeNode k) (timeNode (k + 1)))
    (hv : v ∈ Set.Icc (timeNode k) (timeNode (k + 1))) (huv : u ≤ v) :
    l1Dist (interpEmpFun y u.toNNReal) (interpEmpFun y v.toNNReal) ≤ 2 * (v - u) := by
  have hdiff :
      l1Dist (interpEmpFun y u.toNNReal) (interpEmpFun y v.toNNReal) =
        ((k + 2 : ℕ) : ℝ) * (v - u) * l1Dist (discreteEmp y (k + 1)) (discreteEmp y k) := by
    rw [l1Dist_def, l1Dist_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [probVec_interpEmpFun_of_mem_Icc y hu x, probVec_interpEmpFun_of_mem_Icc y hv x]
    have hfac :
        ((1 - ((k + 2 : ℕ) : ℝ) * (u - timeNode k)) * probVec (discreteEmp y k) x +
            ((k + 2 : ℕ) : ℝ) * (u - timeNode k) * probVec (discreteEmp y (k + 1)) x) -
          ((1 - ((k + 2 : ℕ) : ℝ) * (v - timeNode k)) * probVec (discreteEmp y k) x +
            ((k + 2 : ℕ) : ℝ) * (v - timeNode k) * probVec (discreteEmp y (k + 1)) x) =
          (((k + 2 : ℕ) : ℝ) * (v - u)) *
            (probVec (discreteEmp y k) x - probVec (discreteEmp y (k + 1)) x) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr huv)),
      abs_sub_comm]
  rw [hdiff]
  by_cases hkn : k < n
  · calc
      ((k + 2 : ℕ) : ℝ) * (v - u) * l1Dist (discreteEmp y (k + 1)) (discreteEmp y k)
          ≤ ((k + 2 : ℕ) : ℝ) * (v - u) * (2 * ((k + 2 : ℕ) : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left (l1Dist_discreteEmp_succ_le y hkn)
              (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr huv))
      _ = 2 * (v - u) := by
            have hk2_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hk2_ne]
  · rw [discreteEmp_eq_of_ge y (not_lt.mp hkn),
      discreteEmp_eq_of_ge y (by omega : n ≤ k + 1), l1Dist_self, mul_zero]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr huv)

private lemma l1Dist_interpEmpFun_le_of_le (y : Fin (n + 1) → Fin d) :
    ∀ (m : ℕ) {u v : ℝ}, 0 ≤ u → u ≤ v → timeIndex v - timeIndex u = m →
      l1Dist (interpEmpFun y u.toNNReal) (interpEmpFun y v.toNNReal) ≤ 2 * (v - u) := by
  intro m
  induction m with
  | zero =>
    intro u v hu0 huv hm
    have hidx : timeIndex v = timeIndex u :=
      le_antisymm (Nat.sub_eq_zero_iff_le.mp hm) (monotone_timeIndex huv)
    exact l1Dist_interpEmpFun_le_of_mem_Icc y
      ⟨timeNode_timeIndex_le hu0, (lt_timeNode_timeIndex_succ hu0).le⟩
      ⟨hidx ▸ timeNode_timeIndex_le (hu0.trans huv),
        hidx ▸ (lt_timeNode_timeIndex_succ (hu0.trans huv)).le⟩ huv
  | succ m ih =>
    intro u v hu0 huv hm
    set k : ℕ := timeIndex u
    have htn1_le : timeNode (k + 1) ≤ v :=
      (le_timeIndex_iff (hu0.trans huv)).mp (by omega)
    have hu_mem : u ∈ Set.Icc (timeNode k) (timeNode (k + 1)) :=
      ⟨timeNode_timeIndex_le hu0, (lt_timeNode_timeIndex_succ hu0).le⟩
    have h1 := l1Dist_interpEmpFun_le_of_mem_Icc y hu_mem
      ⟨(strictMono_timeNode (Nat.lt_succ_self k)).le, le_rfl⟩ hu_mem.2
    have h2 := ih (timeNode_nonneg (k + 1)) htn1_le (by rw [timeIndex_timeNode]; omega)
    calc
      l1Dist (interpEmpFun y u.toNNReal) (interpEmpFun y v.toNNReal)
          ≤ l1Dist (interpEmpFun y u.toNNReal) (interpEmpFun y (timeNode (k + 1)).toNNReal) +
            l1Dist (interpEmpFun y (timeNode (k + 1)).toNNReal) (interpEmpFun y v.toNNReal) :=
              l1Dist_triangle _ _ _
      _ ≤ 2 * (timeNode (k + 1) - u) + 2 * (v - timeNode (k + 1)) := add_le_add h1 h2
      _ = 2 * (v - u) := by ring

private lemma l1Dist_interpEmpFun_le (y : Fin (n + 1) → Fin d) (t s : ℝ≥0) :
    l1Dist (interpEmpFun y t) (interpEmpFun y s) ≤ 2 * |(t : ℝ) - (s : ℝ)| := by
  rcases le_total t s with hts | hst
  · have hle := l1Dist_interpEmpFun_le_of_le y (timeIndex (s : ℝ) - timeIndex (t : ℝ))
      (NNReal.coe_nonneg t) (NNReal.coe_le_coe.mpr hts) rfl
    rw [Real.toNNReal_coe, Real.toNNReal_coe] at hle
    rwa [abs_sub_comm (t : ℝ) (s : ℝ), abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))]
  · have hle := l1Dist_interpEmpFun_le_of_le y (timeIndex (t : ℝ) - timeIndex (s : ℝ))
      (NNReal.coe_nonneg s) (NNReal.coe_le_coe.mpr hst) rfl
    rw [Real.toNNReal_coe, Real.toNNReal_coe] at hle
    rw [l1Dist_comm]
    rwa [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]

private lemma continuous_interpEmpFun (y : Fin (n + 1) → Fin d) :
    Continuous (interpEmpFun y) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_forall_probVec]
  intro x
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev : ∀ᶠ s : ℝ≥0 in 𝓝 t, dist (s : ℝ) (t : ℝ) < ε / 2 :=
    (NNReal.continuous_coe.tendsto t).eventually (Metric.ball_mem_nhds (t : ℝ) (by positivity))
  filter_upwards [hev] with s hs
  rw [Real.dist_eq] at hs ⊢
  calc
    |probVec (interpEmpFun y s) x - probVec (interpEmpFun y t) x|
        ≤ l1Dist (interpEmpFun y s) (interpEmpFun y t) := abs_probVec_sub_le_l1Dist _ _ x
    _ ≤ 2 * |(s : ℝ) - (t : ℝ)| := l1Dist_interpEmpFun_le y s t
    _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hs (by norm_num)
    _ = ε := by ring

/-- Continuous piecewise-linear interpolation `L̄^n : C(ℝ≥0, ProbabilityMeasure (Fin d))` of
`discreteEmp y` over the harmonic time grid (`eq:411`), kept constant after `t_n`. -/
noncomputable def interpEmp (y : Fin (n + 1) → Fin d) : C(ℝ≥0, ProbabilityMeasure (Fin d)) :=
  ⟨interpEmpFun y, continuous_interpEmpFun y⟩

/-- On `[t_k, t_{k+1}]`, the coordinates of `interpEmp y` interpolate linearly between
`discreteEmp y k` and `discreteEmp y (k + 1)`. -/
theorem probVec_interpEmp_of_mem_Icc (y : Fin (n + 1) → Fin d) {k : ℕ} {u : ℝ}
    (hu : u ∈ Set.Icc (timeNode k) (timeNode (k + 1))) (x : Fin d) :
    probVec (interpEmp y u.toNNReal) x =
      (1 - ((k + 2 : ℕ) : ℝ) * (u - timeNode k)) * probVec (discreteEmp y k) x +
        (((k + 2 : ℕ) : ℝ) * (u - timeNode k)) * probVec (discreteEmp y (k + 1)) x :=
  probVec_interpEmpFun_of_mem_Icc y hu x

/-- For `t ≥ t_n`, `interpEmp y t` is constant and equals `discreteEmp y n`. -/
theorem interpEmp_of_ge_timeNode (y : Fin (n + 1) → Fin d) {t : ℝ≥0}
    (ht : timeNode n ≤ (t : ℝ)) : interpEmp y t = discreteEmp y n := by
  change interpEmpFun y t = discreteEmp y n
  dsimp only [interpEmpFun]
  have hnot : ¬ timeIndex (t : ℝ) < n := not_lt.mpr ((le_timeIndex_iff t.2).mpr ht)
  simp only [hnot, ↓reduceIte]

/-- At each harmonic grid node `t_k` (`k ≤ n`), `interpEmp y` equals `discreteEmp y k`. -/
theorem interpEmp_timeNode (y : Fin (n + 1) → Fin d) {k : ℕ} (hk : k ≤ n) :
    interpEmp y ⟨timeNode k, timeNode_nonneg k⟩ = discreteEmp y k := by
  rcases eq_or_lt_of_le hk with rfl | _
  · exact interpEmp_of_ge_timeNode y le_rfl
  · refine ext_probVec fun x ↦ ?_
    rw [show (⟨timeNode k, timeNode_nonneg k⟩ : ℝ≥0) = (timeNode k).toNNReal from
      NNReal.coe_injective (Real.coe_toNNReal _ (timeNode_nonneg k)).symm,
      probVec_interpEmp_of_mem_Icc y ⟨le_rfl, (strictMono_timeNode (Nat.lt_succ_self k)).le⟩ x]
    simp

private lemma interpEmp_timeNode_toNNReal (y : Fin (n + 1) → Fin d) {k : ℕ} (hk : k ≤ n) :
    interpEmp y (timeNode k).toNNReal = discreteEmp y k := by
  rw [show (timeNode k).toNNReal = ⟨timeNode k, timeNode_nonneg k⟩ from
    NNReal.coe_injective (Real.coe_toNNReal _ (timeNode_nonneg k))]
  exact interpEmp_timeNode y hk

/-- At `t = 0`, `interpEmp y 0 = discreteEmp y 0`. -/
@[simp]
lemma interpEmp_zero (y : Fin (n + 1) → Fin d) : interpEmp y 0 = discreteEmp y 0 := by
  rw [show (0 : ℝ≥0) = ⟨timeNode 0, timeNode_nonneg 0⟩ from Subtype.ext (by simp [timeNode_zero])]
  exact interpEmp_timeNode y (Nat.zero_le n)

/-- The interpolated path `interpEmp y` is `2`-Lipschitz in `l1Dist` (`lem:lemtight`). -/
theorem l1Dist_interpEmp_le (y : Fin (n + 1) → Fin d) (t s : ℝ≥0) :
    l1Dist (interpEmp y t) (interpEmp y s) ≤ 2 * |(t : ℝ) - (s : ℝ)| :=
  l1Dist_interpEmpFun_le y t s

/-- Grid-floor discretization bound (`eq:weaklimitleqn3`): for all `s ≥ 0`,
`l1Dist (interpEmp y s.toNNReal) (interpEmp y (timeFloor s).toNNReal) ≤ 2 * (m(s) + 2)⁻¹`. -/
theorem l1Dist_interpEmp_timeFloor_le (y : Fin (n + 1) → Fin d) {s : ℝ} (hs : 0 ≤ s) :
    l1Dist (interpEmp y s.toNNReal) (interpEmp y (timeFloor s).toNNReal) ≤
      2 * ((timeIndex s + 2 : ℕ) : ℝ)⁻¹ := by
  calc
    l1Dist (interpEmp y s.toNNReal) (interpEmp y (timeFloor s).toNNReal)
        ≤ 2 * |((s.toNNReal : ℝ≥0) : ℝ) - (((timeFloor s).toNNReal : ℝ≥0) : ℝ)| :=
          l1Dist_interpEmp_le y s.toNNReal (timeFloor s).toNNReal
    _ = 2 * (s - timeFloor s) := by
          rw [Real.coe_toNNReal s hs, Real.coe_toNNReal (timeFloor s) (timeFloor_nonneg s),
            abs_of_nonneg (sub_nonneg.mpr (timeFloor_le hs))]
    _ ≤ 2 * ((timeIndex s + 2 : ℕ) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (sub_timeFloor_le hs) (by norm_num)

private lemma intervalIntegrable_bounded_meas {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ r, |f r| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  have hfin : Fact (volume (uIoc a b) < ∞) := ⟨measure_Ioc_lt_top⟩
  exact intervalIntegrable_iff.mpr
    (Integrable.of_bound hf.aestronglyMeasurable (max C 0)
      (Eventually.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact (hC r).trans (le_max_left _ _)))

private noncomputable def interpIntegrand (y : Fin (n + 1) → Fin d) (x : Fin d) (s : ℝ) : ℝ :=
  (if y ⟨min (timeIndex s + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then
    (1 : ℝ) else 0) -
    probVec (interpEmp y (timeFloor s).toNNReal) x

private lemma intervalIntegrable_interpIntegrand (y : Fin (n + 1) → Fin d) (x : Fin d)
    (a b : ℝ) : IntervalIntegrable (interpIntegrand y x) volume a b := by
  have hm1 : Measurable (fun s : ℝ ↦
      if y ⟨min (timeIndex s + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then
        (1 : ℝ) else 0) :=
    (measurable_from_nat (f := fun k : ℕ ↦
      if y ⟨min (k + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then
        (1 : ℝ) else 0)).comp measurable_timeIndex
  have hm2 : Measurable (fun s : ℝ ↦ probVec (interpEmp y (timeFloor s).toNNReal) x) :=
    ((continuous_probVec x).comp
      ((interpEmp y).continuous.comp continuous_real_toNNReal)).measurable.comp
      measurable_timeFloor
  refine intervalIntegrable_bounded_meas (hm1.sub hm2) 1 (fun s ↦ ?_) a b
  have h1 : 0 ≤ (if y ⟨min (timeIndex s + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x
      then (1 : ℝ) else 0) ∧
      (if y ⟨min (timeIndex s + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x
        then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  have h20 := probVec_nonneg (interpEmp y (timeFloor s).toNNReal) x
  have h21 := probVec_le_one (interpEmp y (timeFloor s).toNNReal) x
  rw [abs_le]
  exact ⟨by dsimp [interpIntegrand]; linarith, by dsimp [interpIntegrand]; linarith⟩

private lemma interpEmp_cell_integral (y : Fin (n + 1) → Fin d) {k : ℕ} (hk : k < n) {u : ℝ}
    (hu : u ∈ Set.Icc (timeNode k) (timeNode (k + 1))) (x : Fin d) :
    probVec (interpEmp y u.toNNReal) x =
      probVec (discreteEmp y k) x + ∫ s in timeNode k..u, interpIntegrand y x s := by
  have hcongr : ∀ᵐ s ∂volume, s ∈ uIoc (timeNode k) u →
      interpIntegrand y x s =
        (if y ⟨k + 1, Nat.succ_lt_succ hk⟩ = x then (1 : ℝ) else 0) -
          probVec (discreteEmp y k) x := by
    have hne : ∀ᵐ s ∂volume, s ≠ timeNode (k + 1) := by
      rw [ae_iff, show {s : ℝ | ¬ s ≠ timeNode (k + 1)} = {timeNode (k + 1)} from by ext; simp]
      exact measure_singleton _
    filter_upwards [hne] with s hs hmem
    rw [uIoc_of_le hu.1] at hmem
    have hlt : s < timeNode (k + 1) := lt_of_le_of_ne (hmem.2.trans hu.2) hs
    have hidx : timeIndex s = k := timeIndex_eq_of_mem_Ico hmem.1.le hlt
    have hfl : timeFloor s = timeNode k := timeFloor_eq_of_mem_Ico hmem.1.le hlt
    have hmin : min (timeIndex s + 1) n = k + 1 := by rw [hidx]; exact Nat.min_eq_left hk
    have hemp : interpEmp y (timeFloor s).toNNReal = discreteEmp y k := by
      rw [hfl]; exact interpEmp_timeNode_toNNReal y hk.le
    dsimp only [interpIntegrand]
    simp only [hmin, hemp]
  rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const, smul_eq_mul]
  have hsucc :
      (u - timeNode k) *
          ((if y ⟨k + 1, Nat.succ_lt_succ hk⟩ = x then (1 : ℝ) else 0) -
            probVec (discreteEmp y k) x) =
        ((k + 2 : ℕ) : ℝ) * (u - timeNode k) *
          (probVec (discreteEmp y (k + 1)) x - probVec (discreteEmp y k) x) := by
    rw [discreteEmp_succ y hk x, add_sub_cancel_left]
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hk2]
  rw [hsucc, probVec_interpEmp_of_mem_Icc y hu x]; ring

private lemma discreteEmp_eq_integral (y : Fin (n + 1) → Fin d) (x : Fin d) :
    ∀ m : ℕ, m ≤ n →
      probVec (discreteEmp y m) x =
        probVec (discreteEmp y 0) x + ∫ s in (0 : ℝ)..timeNode m, interpIntegrand y x s := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hcell := interpEmp_cell_integral y hm
      ⟨(strictMono_timeNode (Nat.lt_succ_self m)).le, le_rfl⟩ x
    rw [interpEmp_timeNode_toNNReal y hm] at hcell
    rw [hcell, ih (Nat.le_of_succ_le hm), add_assoc,
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_interpIntegrand y x 0 (timeNode m))
        (intervalIntegrable_interpIntegrand y x (timeNode m) (timeNode (m + 1)))]

/-- Integral evolution identity for `interpEmp y` (`eq:522`): for `0 ≤ t ≤ timeNode n` and
`x : Fin d`,
`probVec (interpEmp y t.toNNReal) x = probVec (discreteEmp y 0) x + ∫ s in 0..t, ...`. -/
theorem interpEmp_eq_integral (y : Fin (n + 1) → Fin d) {t : ℝ} (ht0 : 0 ≤ t)
    (htn : t ≤ timeNode n) (x : Fin d) :
    probVec (interpEmp y t.toNNReal) x =
      probVec (discreteEmp y 0) x +
        ∫ s in (0 : ℝ)..t,
          ((if y ⟨min (timeIndex s + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then
            (1 : ℝ) else 0) - probVec (interpEmp y (timeFloor s).toNNReal) x) := by
  change probVec (interpEmp y t.toNNReal) x =
    probVec (discreteEmp y 0) x + ∫ s in (0 : ℝ)..t, interpIntegrand y x s
  rcases eq_or_lt_of_le htn with rfl | ht_lt
  · rw [interpEmp_timeNode_toNNReal y le_rfl]
    exact discreteEmp_eq_integral y x n le_rfl
  · set k : ℕ := timeIndex t
    have hk_lt : k < n := by
      by_contra hnk
      push Not at hnk
      exact ht_lt.not_ge ((strictMono_timeNode.monotone hnk).trans (timeNode_timeIndex_le ht0))
    have hmem : t ∈ Set.Icc (timeNode k) (timeNode (k + 1)) :=
      ⟨timeNode_timeIndex_le ht0, (lt_timeNode_timeIndex_succ ht0).le⟩
    rw [interpEmp_cell_integral y hk_lt hmem x, discreteEmp_eq_integral y x k hk_lt.le, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_interpIntegrand y x 0 (timeNode k))
        (intervalIntegrable_interpIntegrand y x (timeNode k) t)]

end InterpEmp

/-! ### 2. Time-Reversed Trajectory `Ľ^n(t)` (`eq:526`, `eq:timrev`) -/

section RevInterpEmp

variable {d n : ℕ}

/-- Time-reversed continuous empirical trajectory `Ľ^n(t) = L̄^n((t_n - t)_+)` (`eq:526`). -/
@[expose] noncomputable def revInterpEmp (y : Fin (n + 1) → Fin d) :
    C(ℝ≥0, ProbabilityMeasure (Fin d)) :=
  (interpEmp y).comp
    ⟨fun t : ℝ≥0 ↦ (timeNode n - (t : ℝ)).toNNReal,
      continuous_real_toNNReal.comp (continuous_const.sub NNReal.continuous_coe)⟩

/-- Unfolding formula for `revInterpEmp`. -/
lemma revInterpEmp_def (y : Fin (n + 1) → Fin d) :
    revInterpEmp y =
      (interpEmp y).comp
        ⟨fun t : ℝ≥0 ↦ (timeNode n - (t : ℝ)).toNNReal,
          continuous_real_toNNReal.comp (continuous_const.sub NNReal.continuous_coe)⟩ :=
  rfl

/-- Pointwise evaluation of `revInterpEmp`. -/
@[simp]
lemma revInterpEmp_apply (y : Fin (n + 1) → Fin d) (t : ℝ≥0) :
    revInterpEmp y t = interpEmp y (timeNode n - (t : ℝ)).toNNReal :=
  rfl

/-- At `t = 0`, `revInterpEmp y 0 = discreteEmp y n`. -/
lemma revInterpEmp_zero (y : Fin (n + 1) → Fin d) : revInterpEmp y 0 = discreteEmp y n := by
  rw [revInterpEmp_apply, NNReal.coe_zero, sub_zero]
  exact interpEmp_timeNode_toNNReal y le_rfl

/-- At `t = 0`, `revInterpEmp y 0` equals the full empirical measure of `y`. -/
lemma revInterpEmp_zero_eq_empiricalMeasure (y : Fin (n + 1) → Fin d) :
    revInterpEmp y 0 = TauCeti.Probability.empiricalMeasureOfFintype y := by
  rw [revInterpEmp_zero, discreteEmp_of_ge y le_rfl]

/-- For `(t : ℝ) ≤ timeNode n`, `revInterpEmp y t = interpEmp y ⟨timeNode n - t, ...⟩`. -/
lemma revInterpEmp_of_le (y : Fin (n + 1) → Fin d) {t : ℝ≥0} (ht : (t : ℝ) ≤ timeNode n) :
    revInterpEmp y t = interpEmp y ⟨timeNode n - (t : ℝ), sub_nonneg.mpr ht⟩ := by
  rw [revInterpEmp_apply]
  congr 1
  exact Subtype.ext (Real.coe_toNNReal _ (sub_nonneg.mpr ht))

/-- For `timeNode n ≤ (t : ℝ)`, `revInterpEmp y t = discreteEmp y 0`. -/
lemma revInterpEmp_of_ge (y : Fin (n + 1) → Fin d) {t : ℝ≥0} (ht : timeNode n ≤ (t : ℝ)) :
    revInterpEmp y t = discreteEmp y 0 := by
  rw [revInterpEmp_apply, Real.toNNReal_of_nonpos (sub_nonpos.mpr ht), interpEmp_zero]

/-- The time-reversed trajectory `revInterpEmp y` is `2`-Lipschitz in `l1Dist` (`lem:lemtight`). -/
theorem l1Dist_revInterpEmp_le (y : Fin (n + 1) → Fin d) (t s : ℝ≥0) :
    l1Dist (revInterpEmp y t) (revInterpEmp y s) ≤ 2 * |(t : ℝ) - (s : ℝ)| := by
  rw [revInterpEmp_apply, revInterpEmp_apply]
  have h1 := l1Dist_interpEmp_le y (timeNode n - (t : ℝ)).toNNReal (timeNode n - (s : ℝ)).toNNReal
  have hmax : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := fun a b ↦ by
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
      simp [ha, hb, abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have h2 :
      |((timeNode n - (t : ℝ)).toNNReal : ℝ) - ((timeNode n - (s : ℝ)).toNNReal : ℝ)| ≤
        |(t : ℝ) - (s : ℝ)| := by
    rw [Real.coe_toNNReal', Real.coe_toNNReal']
    calc
      |max (timeNode n - (t : ℝ)) 0 - max (timeNode n - (s : ℝ)) 0|
          ≤ |(timeNode n - (t : ℝ)) - (timeNode n - (s : ℝ))| := hmax _ _
      _ = |(t : ℝ) - (s : ℝ)| := by rw [abs_sub_comm]; ring_nf
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))

/-- Integral evolution equation for `Ľ^n` (`eq:timrev`): for `0 ≤ t ≤ timeNode n` and
`x : Fin d`,
`Ľ^n(t)(x) = Ľ^n(0)(x) - ∫_0^t 1_{y_{min(m(t_n-s)+1, n)} = x} ds`
`+ ∫_{t_n-t}^{t_n} Ľ^n(t_n - a(s))(x) ds`. -/
theorem revInterpEmp_eq_integral (y : Fin (n + 1) → Fin d) {t : ℝ} (ht0 : 0 ≤ t)
    (htn : t ≤ timeNode n) (x : Fin d) :
    probVec (revInterpEmp y t.toNNReal) x =
      probVec (revInterpEmp y 0) x -
        (∫ s in (0 : ℝ)..t,
          if y ⟨min (timeIndex (timeNode n - s) + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ =
            x then (1 : ℝ) else 0) +
        ∫ s in (timeNode n - t)..(timeNode n),
          probVec (revInterpEmp y (timeNode n - timeFloor s).toNNReal) x := by
  have hu0 : 0 ≤ timeNode n - t := sub_nonneg.mpr htn
  have hun : timeNode n - t ≤ timeNode n := by linarith
  rw [show revInterpEmp y t.toNNReal = interpEmp y (timeNode n - t).toNNReal from by
        rw [revInterpEmp_apply, Real.coe_toNNReal t ht0],
    show revInterpEmp y 0 = interpEmp y (timeNode n).toNNReal from by
        rw [revInterpEmp_zero, interpEmp_timeNode_toNNReal y le_rfl],
    interpEmp_eq_integral y hu0 hun x, interpEmp_eq_integral y (timeNode_nonneg n) le_rfl x]
  let f : ℝ → ℝ := fun r ↦
    if y ⟨min (timeIndex r + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then (1 : ℝ) else 0
  let g : ℝ → ℝ := fun r ↦ probVec (interpEmp y (timeFloor r).toNNReal) x
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b := intervalIntegrable_bounded_meas
    ((measurable_from_nat (f := fun k : ℕ ↦
      if y ⟨min (k + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then
        (1 : ℝ) else 0)).comp measurable_timeIndex)
    1 fun r ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := intervalIntegrable_bounded_meas
    (((continuous_probVec x).comp
      ((interpEmp y).continuous.comp continuous_real_toNNReal)).measurable.comp
      measurable_timeFloor)
    1 fun _ ↦ by rw [abs_of_nonneg (probVec_nonneg _ _)]; exact probVec_le_one _ _
  have hsub_full := (intervalIntegral.integral_add_adjacent_intervals
    ((hf_int 0 (timeNode n - t)).sub (hg_int 0 (timeNode n - t)))
    ((hf_int (timeNode n - t) (timeNode n)).sub (hg_int (timeNode n - t) (timeNode n)))).symm
  have hsplit_tail := intervalIntegral.integral_sub
    (hf_int (timeNode n - t) (timeNode n)) (hg_int (timeNode n - t) (timeNode n))
  have hf_rev :
      ∫ r in (timeNode n - t)..(timeNode n), f r = ∫ s in (0 : ℝ)..t, f (timeNode n - s) := by
    simpa only [sub_zero] using
      (intervalIntegral.integral_comp_sub_left f (timeNode n) (a := (0 : ℝ)) (b := t)).symm
  have hg_rev :
      ∫ s in (timeNode n - t)..(timeNode n), g s =
        ∫ s in (timeNode n - t)..(timeNode n),
          probVec (revInterpEmp y (timeNode n - timeFloor s).toNNReal) x := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hun] at hs
    dsimp only [g]
    rw [revInterpEmp_apply,
      Real.coe_toNNReal _ (sub_nonneg.mpr ((timeFloor_le (hu0.trans hs.1)).trans hs.2))]
    congr 2; ring_nf
  rw [hsub_full, hsplit_tail, hf_rev, hg_rev]; ring

end RevInterpEmp

/-! ### 3. Reversed Step-Weight Marginal, `γ^n`, `β^n`, `θ^n`, `Λ̌^n`, and Chain Rule -/

section PathwiseMeasures

variable {d : ℕ}

private lemma intervalIntegrable_stepWeight (a b : ℝ) :
    IntervalIntegrable stepWeight volume a b := by
  have hle (x y : ℝ) : IntegrableOn stepWeight (Set.Ioc x y) volume := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top measurable_stepWeight.aestronglyMeasurable
      (stepWeight y) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (stepWeight_nonneg _), stepWeight_def, stepWeight_def]
    have hidx : timeIndex r ≤ timeIndex y := monotone_timeIndex hr.2
    gcongr
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hle a b)
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hba).mpr (hle b a)).symm

private lemma integrableOn_stepWeight_sub_mul (n : ℕ) (a b : ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ s, |g s| ≤ C) :
    IntegrableOn (fun s ↦ stepWeight (timeNode n - s) * g s) (Set.Ioc a b) volume := by
  have hm : Measurable (fun s ↦ stepWeight (timeNode n - s) * g s) :=
    (measurable_stepWeight.comp (measurable_const.sub measurable_id)).mul hg
  refine IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable
    (stepWeight (timeNode n - a) * max C 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (stepWeight_nonneg _)]
  have hmono : stepWeight (timeNode n - s) ≤ stepWeight (timeNode n - a) := by
    rw [stepWeight_def, stepWeight_def]
    have hidx : timeIndex (timeNode n - s) ≤ timeIndex (timeNode n - a) :=
      monotone_timeIndex (by linarith [hs.1])
    gcongr
  exact mul_le_mul hmono ((hC s).trans (le_max_left _ _)) (abs_nonneg _) (stepWeight_nonneg _)

private lemma measurable_stepWeightRevDensity (n : ℕ) :
    Measurable (fun s : ℝ ↦ ENNReal.ofReal ((n : ℝ)⁻¹ * stepWeight (timeNode n - s) *
      Set.indicator (Set.Ioc 0 (timeNode n)) 1 s)) :=
  ENNReal.measurable_ofReal.comp ((measurable_const.mul
    (measurable_stepWeight.comp (measurable_const.sub measurable_id))).mul
    (measurable_const.indicator measurableSet_Ioc))

/-- The Lebesgue-density reversed step-weight pushforward on `ℝ≥0` is a probability measure. -/
lemma isProbabilityMeasure_stepWeightRev_map {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure
      ((volume.withDensity (fun s : ℝ ↦
        ENNReal.ofReal ((n : ℝ)⁻¹ * stepWeight (timeNode n - s) *
          Set.indicator (Set.Ioc 0 (timeNode n)) 1 s))).map Real.toNNReal) := by
  have h1 :
      (volume.withDensity (fun s : ℝ ↦
        ENNReal.ofReal ((n : ℝ)⁻¹ * stepWeight (timeNode n - s) *
          Set.indicator (Set.Ioc 0 (timeNode n)) 1 s))) Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      show (fun s : ℝ ↦ ENNReal.ofReal ((n : ℝ)⁻¹ * stepWeight (timeNode n - s) *
          Set.indicator (Set.Ioc 0 (timeNode n)) 1 s)) =
        Set.indicator (Set.Ioc (0 : ℝ) (timeNode n))
          (fun s ↦ ENNReal.ofReal ((n : ℝ)⁻¹ * stepWeight (timeNode n - s))) from by
        ext s; by_cases hs : s ∈ Set.Ioc (0 : ℝ) (timeNode n) <;> simp [hs],
      lintegral_indicator measurableSet_Ioc]
    have hint : IntegrableOn (fun s ↦ (n : ℝ)⁻¹ * stepWeight (timeNode n - s))
        (Set.Ioc (0 : ℝ) (timeNode n)) volume := by
      have h0 := (integrableOn_stepWeight_sub_mul n 0 (timeNode n)
        (measurable_const (a := (1 : ℝ))) (C := 1) fun _ ↦ by norm_num).const_mul (n : ℝ)⁻¹
      change Integrable _ (volume.restrict _); simpa only [mul_one] using h0
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (timeNode n))]
        (fun s : ℝ ↦ (n : ℝ)⁻¹ * stepWeight (timeNode n - s)) :=
      Eventually.of_forall fun _ ↦
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (stepWeight_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← intervalIntegral.integral_of_le (timeNode_nonneg n), intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_sub_left stepWeight (timeNode n)
      (a := (0 : ℝ)) (b := timeNode n)
    simp only [sub_self, sub_zero] at hcomp
    rw [hcomp, inv_mul_integral_stepWeight_zero_timeNode hn, ENNReal.ofReal_one]
  refine ⟨?_⟩
  rw [Measure.map_apply measurable_real_toNNReal MeasurableSet.univ, Set.preimage_univ, h1]

/-- Reversed step-weight probability measure on `ℝ≥0` (`n ≥ 1`), with Lebesgue density
`n⁻¹ * stepWeight (t_n - s) * 1_{(0, t_n]}(s)`. -/
@[expose] noncomputable def stepWeightRevMeasure (n : ℕ) (hn : 1 ≤ n) : Measure ℝ≥0 :=
  ((⟨(volume.withDensity (fun s : ℝ ↦
      ENNReal.ofReal ((n : ℝ)⁻¹ * stepWeight (timeNode n - s) *
        Set.indicator (Set.Ioc 0 (timeNode n)) 1 s))).map Real.toNNReal,
    isProbabilityMeasure_stepWeightRev_map hn⟩ : ProbabilityMeasure ℝ≥0) : Measure ℝ≥0)

/-- Unfolding formula for `stepWeightRevMeasure`. -/
lemma stepWeightRevMeasure_def (n : ℕ) (hn : 1 ≤ n) :
    stepWeightRevMeasure n hn =
      (volume.withDensity (fun s : ℝ ↦
        ENNReal.ofReal ((n : ℝ)⁻¹ * stepWeight (timeNode n - s) *
          Set.indicator (Set.Ioc 0 (timeNode n)) 1 s))).map Real.toNNReal :=
  rfl

/-- `stepWeightRevMeasure n hn` is a probability measure on `ℝ≥0`. -/
instance isProbabilityMeasure_stepWeightRevMeasure (n : ℕ) (hn : 1 ≤ n) :
    IsProbabilityMeasure (stepWeightRevMeasure n hn) := by
  rw [stepWeightRevMeasure_def]
  exact isProbabilityMeasure_stepWeightRev_map hn

/-- Lebesgue integration against `stepWeightRevMeasure n hn`. -/
theorem lintegral_stepWeightRevMeasure {n : ℕ} (hn : 1 ≤ n) {f : ℝ≥0 → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ s, f s ∂stepWeightRevMeasure n hn =
      ∫⁻ s in Set.Ioc (0 : ℝ) (timeNode n),
        ENNReal.ofReal ((n : ℝ)⁻¹ * stepWeight (timeNode n - s)) * f s.toNNReal ∂volume := by
  rw [stepWeightRevMeasure_def, lintegral_map hf measurable_real_toNNReal]
  have hmul := lintegral_withDensity_eq_lintegral_mul volume (measurable_stepWeightRevDensity n)
    (hf.comp measurable_real_toNNReal)
  dsimp only [Function.comp_def, Pi.mul_apply] at hmul
  rw [hmul, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : s ∈ Set.Ioc (0 : ℝ) (timeNode n) <;> simp [hs]

private lemma lintegral_Ioc_mul_indicator_Iic (φ : ℝ → ℝ≥0∞) (ψ : ℝ≥0 → ℝ≥0∞) (n : ℕ)
    (t : ℝ≥0) :
    ∫⁻ s in Set.Ioc (0 : ℝ) (timeNode n),
      φ s * Set.indicator (Set.Iic t) ψ s.toNNReal ∂volume =
      ∫⁻ s in Set.Ioc (0 : ℝ) (min (t : ℝ) (timeNode n)), φ s * ψ s.toNNReal ∂volume := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : s ∈ Set.Ioc (0 : ℝ) (timeNode n)
  · by_cases hst : s ≤ (t : ℝ)
    · have hs_iic : s.toNNReal ∈ Set.Iic t :=
        Set.mem_Iic.mpr (Real.toNNReal_le_iff_le_coe.mpr hst)
      have hs_min : s ∈ Set.Ioc (0 : ℝ) (min (t : ℝ) (timeNode n)) := ⟨hs.1, le_min hst hs.2⟩
      simp [hs, hs_iic, hs_min]
    · have hnot_iic : s.toNNReal ∉ Set.Iic t := fun h ↦
        hst (Real.toNNReal_le_iff_le_coe.mp (Set.mem_Iic.mp h))
      have hnot_min : s ∉ Set.Ioc (0 : ℝ) (min (t : ℝ) (timeNode n)) := fun h ↦
        hst (h.2.trans (min_le_left _ _))
      simp [hs, hnot_iic, hnot_min]
  · have hnot_min : s ∉ Set.Ioc (0 : ℝ) (min (t : ℝ) (timeNode n)) := fun h ↦
      hs ((Set.Ioc_subset_Ioc_right (min_le_right _ _)) h)
    simp [hs, hnot_min]

/-- Exact interval mass `(stepWeightRevMeasure n hn).real (Set.Iic t)`. -/
theorem stepWeightRevMeasure_real_Iic {n : ℕ} (hn : 1 ≤ n) (t : ℝ≥0) :
    (stepWeightRevMeasure n hn).real (Set.Iic t) =
      (n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..min (t : ℝ) (timeNode n), stepWeight (timeNode n - s) := by
  have hind : (stepWeightRevMeasure n hn) (Set.Iic t) =
      ∫⁻ s, Set.indicator (Set.Iic t) (fun _ ↦ (1 : ℝ≥0∞)) s ∂stepWeightRevMeasure n hn := by
    rw [lintegral_indicator measurableSet_Iic, lintegral_one, Measure.restrict_apply_univ]
  rw [Measure.real, hind,
    lintegral_stepWeightRevMeasure hn (measurable_const.indicator measurableSet_Iic),
    lintegral_Ioc_mul_indicator_Iic _ _ n t]
  have hint : IntegrableOn (fun s ↦ (n : ℝ)⁻¹ * stepWeight (timeNode n - s))
      (Set.Ioc (0 : ℝ) (min (t : ℝ) (timeNode n))) volume := by
    have h0 := (integrableOn_stepWeight_sub_mul n 0 (min (t : ℝ) (timeNode n))
      (measurable_const (a := (1 : ℝ))) (C := 1) fun _ ↦ by norm_num).const_mul (n : ℝ)⁻¹
    change Integrable (fun s ↦ (n : ℝ)⁻¹ * stepWeight (timeNode n - s))
      (volume.restrict (Set.Ioc (0 : ℝ) (min (t : ℝ) (timeNode n))))
    simpa only [mul_one] using h0
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (min (t : ℝ) (timeNode n)))]
      (fun s ↦ (n : ℝ)⁻¹ * stepWeight (timeNode n - s)) :=
    Eventually.of_forall fun _ ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (stepWeight_nonneg _)
  have hcongr :
      ∫⁻ s in Set.Ioc (0 : ℝ) (min (t : ℝ) (timeNode n)),
        ENNReal.ofReal ((n : ℝ)⁻¹ * stepWeight (timeNode n - s)) * 1 ∂volume =
        ∫⁻ s in Set.Ioc (0 : ℝ) (min (t : ℝ) (timeNode n)),
          ENNReal.ofReal ((n : ℝ)⁻¹ * stepWeight (timeNode n - s)) ∂volume := by
    simp only [mul_one]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (stepWeight_nonneg _)),
    intervalIntegral.integral_of_le (le_min (NNReal.coe_nonneg t) (timeNode_nonneg n)),
    ← integral_const_mul]

/-- Tail lower bound on `stepWeightRevMeasure n hn` (`lem:lemtight`): for `0 ≤ t ≤ t_n`,
`(stepWeightRevMeasure n hn).real (Set.Iic t.toNNReal) ≥ 1 - n⁻¹ * (m(t_n - t) + 1)`. -/
theorem stepWeightRevMeasure_real_Iic_ge {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t)
    (htn : t ≤ timeNode n) :
    1 - (n : ℝ)⁻¹ * ((timeIndex (timeNode n - t) : ℝ) + 1) ≤
      (stepWeightRevMeasure n hn).real (Set.Iic t.toNNReal) := by
  rw [stepWeightRevMeasure_real_Iic hn t.toNNReal, Real.coe_toNNReal t ht, min_eq_left htn]
  have hcomp :
      ∫ s in (0 : ℝ)..t, stepWeight (timeNode n - s) =
        ∫ r in (timeNode n - t)..(timeNode n), stepWeight r := by
    have h := intervalIntegral.integral_comp_sub_left stepWeight (timeNode n)
      (a := (0 : ℝ)) (b := t)
    simpa only [sub_zero] using h
  rw [hcomp]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [sub_zero, intervalIntegral.integral_same, mul_zero, timeIndex_timeNode]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hle : 1 ≤ (n : ℝ)⁻¹ * ((n : ℝ) + 1) := by
      rw [mul_add, inv_mul_cancel₀ hn_pos.ne']
      linarith [show (0 : ℝ) ≤ (n : ℝ)⁻¹ by positivity]
    linarith
  · set m : ℕ := timeIndex (timeNode n - t)
    have hdiff0 : 0 ≤ timeNode n - t := sub_nonneg.mpr htn
    have hm_lt : m < n := by
      by_contra hnm; push Not at hnm
      exact (by linarith : timeNode n - t < timeNode n).not_ge
        ((strictMono_timeNode.monotone hnm).trans (timeNode_timeIndex_le hdiff0))
    have hlt_tn : timeNode n - t < timeNode (m + 1) := lt_timeNode_timeIndex_succ hdiff0
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_stepWeight (timeNode n - t) (timeNode (m + 1)))
      (intervalIntegrable_stepWeight (timeNode (m + 1)) (timeNode n))]
    have hnonneg : 0 ≤ ∫ r in (timeNode n - t)..(timeNode (m + 1)), stepWeight r :=
      intervalIntegral.integral_nonneg hlt_tn.le fun _ _ ↦ stepWeight_nonneg _
    have hsum :
        ∫ r in (timeNode (m + 1))..(timeNode n), stepWeight r = (n : ℝ) - ((m : ℝ) + 1) := by
      have h1 := integral_stepWeight_mul_piecewise (fun _ ↦ (1 : ℝ)) hm_lt
      simp only [mul_one, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
      rw [h1, Nat.cast_sub hm_lt]
      push_cast; ring
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    calc
      1 - (n : ℝ)⁻¹ * ((m : ℝ) + 1) = (n : ℝ)⁻¹ * ((n : ℝ) - ((m : ℝ) + 1)) := by
        rw [mul_sub, inv_mul_cancel₀ hn_pos.ne']
      _ ≤ (n : ℝ)⁻¹ *
            ((∫ r in (timeNode n - t)..(timeNode (m + 1)), stepWeight r) +
              ∫ r in (timeNode (m + 1))..(timeNode n), stepWeight r) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hn_pos.le)

/-- Piecewise-constant reversed-time Markov kernel `s ↦ f (timeIndex (timeNode n - s))` on
`ℝ≥0`. -/
@[expose] noncomputable def revPiecewiseKernel (n : ℕ) (f : ℕ → ProbabilityMeasure (Fin d)) :
    Kernel ℝ≥0 (Fin d) where
  toFun s := (f (timeIndex (timeNode n - (s : ℝ))) : Measure (Fin d))
  measurable' := measurable_subtype_coe.comp
    (measurable_from_nat.comp
      (measurable_timeIndex.comp (measurable_const.sub measurable_subtype_coe)))

/-- Unfolding formula for `revPiecewiseKernel`. -/
lemma revPiecewiseKernel_def (n : ℕ) (f : ℕ → ProbabilityMeasure (Fin d)) :
    revPiecewiseKernel n f =
      ⟨fun s ↦ (f (timeIndex (timeNode n - (s : ℝ))) : Measure (Fin d)),
        measurable_subtype_coe.comp (measurable_from_nat.comp
          (measurable_timeIndex.comp (measurable_const.sub measurable_subtype_coe)))⟩ :=
  rfl

/-- Pointwise evaluation of `revPiecewiseKernel`. -/
@[simp]
lemma revPiecewiseKernel_apply (n : ℕ) (f : ℕ → ProbabilityMeasure (Fin d)) (s : ℝ≥0) :
    revPiecewiseKernel n f s = (f (timeIndex (timeNode n - (s : ℝ))) : Measure (Fin d)) :=
  rfl

/-- `revPiecewiseKernel n f` is a Markov kernel. -/
instance isMarkovKernel_revPiecewiseKernel (n : ℕ) (f : ℕ → ProbabilityMeasure (Fin d)) :
    IsMarkovKernel (revPiecewiseKernel n f) :=
  ⟨fun s ↦ (f (timeIndex (timeNode n - (s : ℝ)))).prop⟩

/-- Dirac probability measure at `y ⟨min (k + 1) n, ...⟩` used by `γ^n` and `Λ̌^n`. -/
@[expose] noncomputable def revDiracProb {n : ℕ} (y : Fin (n + 1) → Fin d) (k : ℕ) :
    ProbabilityMeasure (Fin d) :=
  ⟨Measure.dirac (y ⟨min (k + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩), inferInstance⟩

/-- Unfolding formula for `revDiracProb`. -/
lemma revDiracProb_def {n : ℕ} (y : Fin (n + 1) → Fin d) (k : ℕ) :
    revDiracProb y k =
      ⟨Measure.dirac (y ⟨min (k + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩),
        inferInstance⟩ := rfl

/-- Point-mass formula for `revDiracProb`. -/
@[simp]
lemma probVec_revDiracProb {n : ℕ} (y : Fin (n + 1) → Fin d) (k : ℕ) (x : Fin d) :
    probVec (revDiracProb y k) x =
      if y ⟨min (k + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then 1 else 0 := by
  simp only [revDiracProb, probVec_dirac, eq_comm]

private lemma swap_compProd_snd (n : ℕ) (hn : 1 ≤ n) (f : ℕ → ProbabilityMeasure (Fin d)) :
    ((stepWeightRevMeasure n hn ⊗ₘ revPiecewiseKernel n f).map Prod.swap).snd =
      stepWeightRevMeasure n hn := by
  rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]
  exact Measure.fst_compProd (stepWeightRevMeasure n hn) (revPiecewiseKernel n f)

private lemma swap_compProd_real_singleton_Iic (n : ℕ) (hn : 1 ≤ n)
    (f : ℕ → ProbabilityMeasure (Fin d)) (x : Fin d) (t : ℝ≥0) :
    ((stepWeightRevMeasure n hn ⊗ₘ revPiecewiseKernel n f).map Prod.swap).real ({x} ×ˢ Set.Iic t) =
      (n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..min (t : ℝ) (timeNode n),
        stepWeight (timeNode n - s) * probVec (f (timeIndex (timeNode n - s))) x := by
  have hpre : Prod.swap ⁻¹' ({x} ×ˢ Set.Iic t) = Set.Iic t ×ˢ {x} := by ext ⟨s, y⟩; simp [and_comm]
  have hmeas_lhs :
      ((stepWeightRevMeasure n hn ⊗ₘ revPiecewiseKernel n f).map Prod.swap) ({x} ×ˢ Set.Iic t) =
        ∫⁻ s, Set.indicator (Set.Iic t)
          (fun r : ℝ≥0 ↦ ENNReal.ofReal (probVec (f (timeIndex (timeNode n - (r : ℝ)))) x)) s
          ∂stepWeightRevMeasure n hn := by
    rw [Measure.map_apply measurable_swap (MeasurableSet.prod (measurableSet_singleton x)
        measurableSet_Iic),
      hpre, Measure.compProd_apply_prod measurableSet_Iic (measurableSet_singleton x),
      ← lintegral_indicator measurableSet_Iic]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Set.Iic t
    · simp only [hs, indicator_of_mem, revPiecewiseKernel_apply]
      rw [probVec_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · simp [hs]
  have hm_ind : Measurable (Set.indicator (Set.Iic t)
      (fun r : ℝ≥0 ↦ ENNReal.ofReal (probVec (f (timeIndex (timeNode n - (r : ℝ)))) x))) :=
    Measurable.indicator (ENNReal.measurable_ofReal.comp ((measurable_probVec x).comp
      (measurable_from_nat.comp (measurable_timeIndex.comp
        (measurable_const.sub measurable_subtype_coe))))) measurableSet_Iic
  rw [Measure.real, hmeas_lhs, lintegral_stepWeightRevMeasure hn hm_ind,
    lintegral_Ioc_mul_indicator_Iic _ _ n t]
  have hcongr_set :
      ∫⁻ s in Set.Ioc (0 : ℝ) (min (t : ℝ) (timeNode n)),
        ENNReal.ofReal ((n : ℝ)⁻¹ * stepWeight (timeNode n - s)) *
          ENNReal.ofReal (probVec (f (timeIndex (timeNode n - (s.toNNReal : ℝ)))) x) ∂volume =
        ∫⁻ s in Set.Ioc (0 : ℝ) (min (t : ℝ) (timeNode n)),
          ENNReal.ofReal ((n : ℝ)⁻¹ *
            (stepWeight (timeNode n - s) * probVec (f (timeIndex (timeNode n - s))) x))
            ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [Real.coe_toNNReal s hs.1.le, ← ENNReal.ofReal_mul (mul_nonneg
      (inv_nonneg.mpr (Nat.cast_nonneg _)) (stepWeight_nonneg _))]
    congr 1; ring
  have hint : IntegrableOn
      (fun s ↦ (n : ℝ)⁻¹ *
        (stepWeight (timeNode n - s) * probVec (f (timeIndex (timeNode n - s))) x))
      (Set.Ioc (0 : ℝ) (min (t : ℝ) (timeNode n))) volume :=
    (integrableOn_stepWeight_sub_mul n 0 (min (t : ℝ) (timeNode n))
      ((measurable_probVec x).comp (measurable_from_nat.comp
        (measurable_timeIndex.comp (measurable_const.sub measurable_id)))) (C := 1) fun _ ↦ by
      dsimp only [Function.comp_def, Pi.sub_apply, id_eq]
      rw [abs_of_nonneg (probVec_nonneg _ _)]; exact probVec_le_one _ _).const_mul (n : ℝ)⁻¹
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (min (t : ℝ) (timeNode n)))]
      (fun s : ℝ ↦ (n : ℝ)⁻¹ *
        (stepWeight (timeNode n - s) * probVec (f (timeIndex (timeNode n - s))) x)) :=
    Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (mul_nonneg (stepWeight_nonneg _) (probVec_nonneg _ _))
  rw [hcongr_set, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (mul_nonneg (stepWeight_nonneg _) (probVec_nonneg _ _))),
    intervalIntegral.integral_of_le (le_min (NNReal.coe_nonneg t) (timeNode_nonneg n)),
    ← integral_const_mul]

/-- Empirical action measure `γ^n` on `Fin d × ℝ≥0` (`eq:525`). -/
@[expose] noncomputable def gammaMeasure (n : ℕ) (hn : 1 ≤ n) (y : Fin (n + 1) → Fin d) :
    ProbabilityMeasure (Fin d × ℝ≥0) :=
  ⟨(stepWeightRevMeasure n hn ⊗ₘ revPiecewiseKernel n (revDiracProb y)).map Prod.swap,
    ⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩

/-- Control measure `β^n` on `Fin d × ℝ≥0` (`eq:525`). -/
@[expose] noncomputable def betaMeasure (n : ℕ) (hn : 1 ≤ n)
    (u : Fin n → ProbabilityMeasure (Fin d)) : ProbabilityMeasure (Fin d × ℝ≥0) :=
  ⟨(stepWeightRevMeasure n hn ⊗ₘ revPiecewiseKernel n fun k ↦
      u ⟨min k (n - 1),
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn zero_lt_one)⟩).map Prod.swap,
    ⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩

/-- Kernel-reference measure `θ^n` on `Fin d × ℝ≥0` (`eq:525`). -/
@[expose] noncomputable def thetaMeasure (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (n : ℕ) (hn : 1 ≤ n) (y : Fin (n + 1) → Fin d) :
    ProbabilityMeasure (Fin d × ℝ≥0) :=
  ⟨(stepWeightRevMeasure n hn ⊗ₘ revPiecewiseKernel n fun k ↦
      kernelMap A hA (discreteEmp y (min k (n - 1)))).map Prod.swap,
    ⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩

/-- Unfolding formula for `gammaMeasure`. -/
lemma gammaMeasure_def (n : ℕ) (hn : 1 ≤ n) (y : Fin (n + 1) → Fin d) :
    (gammaMeasure n hn y : Measure (Fin d × ℝ≥0)) =
      (stepWeightRevMeasure n hn ⊗ₘ revPiecewiseKernel n (revDiracProb y)).map Prod.swap :=
  rfl

/-- Unfolding formula for `betaMeasure`. -/
lemma betaMeasure_def (n : ℕ) (hn : 1 ≤ n) (u : Fin n → ProbabilityMeasure (Fin d)) :
    (betaMeasure n hn u : Measure (Fin d × ℝ≥0)) =
      (stepWeightRevMeasure n hn ⊗ₘ revPiecewiseKernel n fun k ↦
        u ⟨min k (n - 1),
          Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn zero_lt_one)⟩).map
        Prod.swap :=
  rfl

/-- Unfolding formula for `thetaMeasure`. -/
lemma thetaMeasure_def (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (n : ℕ) (hn : 1 ≤ n) (y : Fin (n + 1) → Fin d) :
    (thetaMeasure A hA n hn y : Measure (Fin d × ℝ≥0)) =
      (stepWeightRevMeasure n hn ⊗ₘ revPiecewiseKernel n fun k ↦
        kernelMap A hA (discreteEmp y (min k (n - 1)))).map Prod.swap :=
  rfl

/-- The second marginal of `gammaMeasure n hn y` is `stepWeightRevMeasure n hn`. -/
theorem gammaMeasure_snd (n : ℕ) (hn : 1 ≤ n) (y : Fin (n + 1) → Fin d) :
    (gammaMeasure n hn y : Measure (Fin d × ℝ≥0)).snd = stepWeightRevMeasure n hn := by
  rw [gammaMeasure_def]; exact swap_compProd_snd n hn _

/-- The second marginal of `betaMeasure n hn u` is `stepWeightRevMeasure n hn`. -/
theorem betaMeasure_snd (n : ℕ) (hn : 1 ≤ n) (u : Fin n → ProbabilityMeasure (Fin d)) :
    (betaMeasure n hn u : Measure (Fin d × ℝ≥0)).snd = stepWeightRevMeasure n hn := by
  rw [betaMeasure_def]; exact swap_compProd_snd n hn _

/-- The second marginal of `thetaMeasure A hA n hn y` is `stepWeightRevMeasure n hn`. -/
theorem thetaMeasure_snd (A : Matrix (Fin d) (Fin d) ℝ) (hA : IsPosStochasticMatrix A)
    (n : ℕ) (hn : 1 ≤ n) (y : Fin (n + 1) → Fin d) :
    (thetaMeasure A hA n hn y : Measure (Fin d × ℝ≥0)).snd = stepWeightRevMeasure n hn := by
  rw [thetaMeasure_def]; exact swap_compProd_snd n hn _

/-- Evaluation formula for `gammaMeasure` on `{x} ×ˢ Set.Iic t` (`eq:525`). -/
theorem gammaMeasure_real_singleton_Iic (n : ℕ) (hn : 1 ≤ n) (y : Fin (n + 1) → Fin d)
    (x : Fin d) (t : ℝ≥0) :
    (gammaMeasure n hn y : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t) =
      (n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..min (t : ℝ) (timeNode n),
        stepWeight (timeNode n - s) *
          (if y ⟨min (timeIndex (timeNode n - s) + 1) n,
              Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then (1 : ℝ) else 0) := by
  rw [gammaMeasure_def, swap_compProd_real_singleton_Iic]
  simp only [probVec_revDiracProb]

/-- Evaluation formula for `betaMeasure` on `{x} ×ˢ Set.Iic t` (`eq:525`). -/
theorem betaMeasure_real_singleton_Iic (n : ℕ) (hn : 1 ≤ n)
    (u : Fin n → ProbabilityMeasure (Fin d)) (x : Fin d) (t : ℝ≥0) :
    (betaMeasure n hn u : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t) =
      (n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..min (t : ℝ) (timeNode n),
        stepWeight (timeNode n - s) *
          probVec (u ⟨min (timeIndex (timeNode n - s)) (n - 1),
            Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn zero_lt_one)⟩) x := by
  rw [betaMeasure_def]; exact swap_compProd_real_singleton_Iic n hn _ x t

/-- Discrete-index evaluation formula for `thetaMeasure` on `{x} ×ˢ Set.Iic t` (`eq:525`). -/
theorem thetaMeasure_real_singleton_Iic_discrete (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (n : ℕ) (hn : 1 ≤ n) (y : Fin (n + 1) → Fin d)
    (x : Fin d) (t : ℝ≥0) :
    (thetaMeasure A hA n hn y : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t) =
      (n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..min (t : ℝ) (timeNode n),
        stepWeight (timeNode n - s) *
          probVec (kernelMap A hA (discreteEmp y (min (timeIndex (timeNode n - s)) (n - 1))))
            x := by
  rw [thetaMeasure_def]; exact swap_compProd_real_singleton_Iic n hn _ x t

/-- Path-floor evaluation formula for `thetaMeasure` on `{x} ×ˢ Set.Iic t` (`eq:525`). -/
theorem thetaMeasure_real_singleton_Iic (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) (n : ℕ) (hn : 1 ≤ n) (y : Fin (n + 1) → Fin d)
    (x : Fin d) (t : ℝ≥0) :
    (thetaMeasure A hA n hn y : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t) =
      (n : ℝ)⁻¹ * ∫ s in (0 : ℝ)..min (t : ℝ) (timeNode n),
        stepWeight (timeNode n - s) *
          probVec (kernelMap A hA (interpEmp y (timeFloor (timeNode n - s)).toNNReal)) x := by
  rw [thetaMeasure_real_singleton_Iic_discrete]
  congr 1
  have hmin0 : 0 ≤ min (t : ℝ) (timeNode n) := le_min t.2 (timeNode_nonneg n)
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
  rw [uIoc_of_le hmin0] at hs
  have hdiff_nn : 0 ≤ timeNode n - s := sub_nonneg.mpr (hs.2.trans (min_le_right _ _))
  have hdiff_lt : timeNode n - s < timeNode n := by linarith [hs.1]
  have hm_lt : timeIndex (timeNode n - s) < n := by
    by_contra hnm; push Not at hnm
    exact hdiff_lt.not_ge
      ((strictMono_timeNode.monotone hnm).trans (timeNode_timeIndex_le hdiff_nn))
  have hmin_eq : min (timeIndex (timeNode n - s)) (n - 1) = timeIndex (timeNode n - s) :=
    Nat.min_eq_left (Nat.le_pred_of_lt hm_lt)
  rw [hmin_eq, timeFloor_def, interpEmp_timeNode_toNNReal y hm_lt.le]

private lemma klDiv_map_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure (α × β)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.klDiv (μ.map Prod.swap) (ν.map Prod.swap) =
      InformationTheory.klDiv μ ν := by
  refine le_antisymm (InformationTheory.klDiv_map_le μ ν measurable_swap) ?_
  have h := InformationTheory.klDiv_map_le (μ.map Prod.swap) (ν.map Prod.swap) measurable_swap
  rwa [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id,
    Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id] at h

/-- `ℝ≥0∞`-valued cost-entropy chain rule identity (`eq:540`, `eq:541`):
`klDiv β^n θ^n = ENNReal.ofReal (n⁻¹ * ∑ k : Fin n, relEnt (u k) (K(discreteEmp y k)))`. -/
theorem klDiv_betaMeasure_thetaMeasure (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {n : ℕ} (hn : 1 ≤ n)
    (u : Fin n → ProbabilityMeasure (Fin d)) (y : Fin (n + 1) → Fin d) :
    InformationTheory.klDiv
        (betaMeasure n hn u : Measure (Fin d × ℝ≥0))
        (thetaMeasure A hA n hn y : Measure (Fin d × ℝ≥0)) =
      ENNReal.ofReal
        ((n : ℝ)⁻¹ * ∑ k : Fin n, relEnt (u k) (kernelMap A hA (discreteEmp y k.1))) := by
  let f : ℕ → ProbabilityMeasure (Fin d) := fun k ↦
    u ⟨min k (n - 1), Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hn zero_lt_one)⟩
  let g : ℕ → ProbabilityMeasure (Fin d) := fun k ↦
    kernelMap A hA (discreteEmp y (min k (n - 1)))
  rw [betaMeasure_def, thetaMeasure_def, klDiv_map_swap, TauCeti.klDiv_compProd_right]
  rw [lintegral_stepWeightRevMeasure hn (ProbabilityTheory.Kernel.measurable_klDiv _ _)]
  have hcongr : ∀ s ∈ Set.Ioc (0 : ℝ) (timeNode n),
      ENNReal.ofReal ((n : ℝ)⁻¹ * stepWeight (timeNode n - s)) *
          InformationTheory.klDiv (revPiecewiseKernel n f s.toNNReal)
            (revPiecewiseKernel n g s.toNNReal) =
        ENNReal.ofReal ((n : ℝ)⁻¹ *
          (stepWeight (timeNode n - s) *
            relEnt (f (timeIndex (timeNode n - s))) (g (timeIndex (timeNode n - s))))) := by
    intro s hs
    have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
    simp only [revPiecewiseKernel_apply, hs_coe]
    have hne := klDiv_ne_top_of_pos (ν := f (timeIndex (timeNode n - s)))
      (probVec_kernelMap_pos A hA (discreteEmp y (min (timeIndex (timeNode n - s)) (n - 1))))
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_mul
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (stepWeight_nonneg _)), relEnt_def]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioc hcongr]
  have hd : NeZero d := ⟨by
    rintro rfl
    exact not_nonempty_iff.mpr inferInstance (isProbDist_probVec (u ⟨0, hn⟩)).nonempty⟩
  have hmeas_rel : Measurable (fun r : ℝ ↦ relEnt (f (timeIndex r)) (g (timeIndex r))) :=
    (measurable_from_nat (f := fun k : ℕ ↦ relEnt (f k) (g k))).comp measurable_timeIndex
  have hint : IntegrableOn
      (fun s : ℝ ↦ (n : ℝ)⁻¹ * (stepWeight (timeNode n - s) *
        relEnt (f (timeIndex (timeNode n - s))) (g (timeIndex (timeNode n - s)))))
      (Set.Ioc (0 : ℝ) (timeNode n)) volume :=
    (integrableOn_stepWeight_sub_mul n 0 (timeNode n)
      (hmeas_rel.comp (measurable_const.sub measurable_id)) fun s ↦ by
        dsimp only [Function.comp_def, Pi.sub_apply, id_eq]
        rw [abs_of_nonneg (relEnt_nonneg _ _)]
        exact relEnt_le_neg_log_of_pos A hA _ _).const_mul (n : ℝ)⁻¹
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (timeNode n))]
      (fun s : ℝ ↦ (n : ℝ)⁻¹ * (stepWeight (timeNode n - s) *
        relEnt (f (timeIndex (timeNode n - s))) (g (timeIndex (timeNode n - s))))) :=
    Eventually.of_forall fun _ ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (mul_nonneg (stepWeight_nonneg _) (relEnt_nonneg _ _))
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le (timeNode_nonneg n), intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun r ↦ stepWeight r * relEnt (f (timeIndex r)) (g (timeIndex r)))
    (timeNode n) (a := (0 : ℝ)) (b := timeNode n)
  simp only [sub_self, sub_zero] at hcomp
  have hpiece := integral_stepWeight_mul_piecewise (fun k ↦ relEnt (f k) (g k)) (Nat.zero_le n)
  rw [timeNode_zero, Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range] at hpiece
  rw [hcomp, hpiece]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_min : min k.1 (n - 1) = k.1 := Nat.min_eq_left (Nat.le_pred_of_lt k.2)
  have hf_eq : f k.1 = u k := by dsimp only [f]; congr 1; exact Fin.ext hk_min
  have hg_eq : g k.1 = kernelMap A hA (discreteEmp y k.1) := by dsimp only [g]; rw [hk_min]
  rw [hf_eq, hg_eq]

/-- Cost-entropy chain rule identity (`eq:540`, `eq:541`):
`(klDiv β^n θ^n).toReal = n⁻¹ * ∑ k : Fin n, relEnt (u k) (K(discreteEmp y k))`. -/
theorem toReal_klDiv_betaMeasure_thetaMeasure (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : IsPosStochasticMatrix A) {n : ℕ} (hn : 1 ≤ n)
    (u : Fin n → ProbabilityMeasure (Fin d)) (y : Fin (n + 1) → Fin d) :
    (InformationTheory.klDiv
        (betaMeasure n hn u : Measure (Fin d × ℝ≥0))
        (thetaMeasure A hA n hn y : Measure (Fin d × ℝ≥0))).toReal =
      (n : ℝ)⁻¹ * ∑ k : Fin n, relEnt (u k) (kernelMap A hA (discreteEmp y k.1)) := by
  rw [klDiv_betaMeasure_thetaMeasure A hA hn u y]
  exact ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ relEnt_nonneg _ _))

/-- Time-reversed locally finite action measure `Λ̌^n` on `Fin d × ℝ≥0` (`eq:527`). -/
@[expose] noncomputable def revActionMeasure (n : ℕ) (y : Fin (n + 1) → Fin d) :
    LocallyFiniteMeasure (Fin d × ℝ≥0) :=
  ⟨(((volume.restrict (Set.Ioc (0 : ℝ) (timeNode n))).map Real.toNNReal) ⊗ₘ
      revPiecewiseKernel n (revDiracProb y)).map Prod.swap,
    by
      have hf : IsFiniteMeasure
          ((volume.restrict (Set.Ioc (0 : ℝ) (timeNode n))).map Real.toNNReal) := by
        refine ⟨?_⟩
        rw [Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
          Measure.restrict_apply' measurableSet_Ioc, Set.preimage_univ, Set.univ_inter,
          Real.volume_Ioc, sub_zero]
        exact ENNReal.ofReal_lt_top
      exact (⟨by
        rw [Measure.map_apply measurable_swap MeasurableSet.univ, Set.preimage_univ]
        exact measure_lt_top _ _⟩ : IsFiniteMeasure _).toIsLocallyFiniteMeasure⟩

/-- Unfolding formula for `revActionMeasure`. -/
lemma revActionMeasure_def (n : ℕ) (y : Fin (n + 1) → Fin d) :
    (revActionMeasure n y : Measure (Fin d × ℝ≥0)) =
      (((volume.restrict (Set.Ioc (0 : ℝ) (timeNode n))).map Real.toNNReal) ⊗ₘ
        revPiecewiseKernel n (revDiracProb y)).map Prod.swap :=
  rfl

private lemma isFiniteMeasure_truncLebesgue (n : ℕ) :
    IsFiniteMeasure ((volume.restrict (Set.Ioc (0 : ℝ) (timeNode n))).map Real.toNNReal) := by
  refine ⟨?_⟩
  rw [Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
    Measure.restrict_apply' measurableSet_Ioc, Set.preimage_univ, Set.univ_inter,
    Real.volume_Ioc, sub_zero]
  exact ENNReal.ofReal_lt_top

/-- Every `revActionMeasure n y` is a finite measure on `Fin d × ℝ≥0`. -/
instance isFiniteMeasure_revActionMeasure (n : ℕ) (y : Fin (n + 1) → Fin d) :
    IsFiniteMeasure (revActionMeasure n y : Measure (Fin d × ℝ≥0)) := by
  have hf := isFiniteMeasure_truncLebesgue n
  rw [revActionMeasure_def]
  refine ⟨?_⟩
  rw [Measure.map_apply measurable_swap MeasurableSet.univ, Set.preimage_univ]
  exact measure_lt_top _ _

/-- Evaluation of `revActionMeasure n y` on `{x} ×ˢ B` (`eq:527`). -/
theorem revActionMeasure_apply_singleton_prod (n : ℕ) (y : Fin (n + 1) → Fin d) (x : Fin d)
    {B : Set ℝ≥0} (hB : MeasurableSet B) :
    (revActionMeasure n y : Measure (Fin d × ℝ≥0)) ({x} ×ˢ B) =
      ∫⁻ s in (Real.toNNReal ⁻¹' B) ∩ Set.Ioc (0 : ℝ) (timeNode n),
        (if y ⟨min (timeIndex (timeNode n - s) + 1) n,
            Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then (1 : ℝ≥0∞) else 0) ∂volume := by
  have hpre : Prod.swap ⁻¹' ({x} ×ˢ B) = B ×ˢ {x} := by ext ⟨s, z⟩; simp [and_comm]
  have hf := isFiniteMeasure_truncLebesgue n
  rw [revActionMeasure_def,
    Measure.map_apply measurable_swap ((measurableSet_singleton x).prod hB),
    hpre, Measure.compProd_apply_prod hB (measurableSet_singleton x)]
  have hm_ind : Measurable (fun s : ℝ≥0 ↦
      if y ⟨min (timeIndex (timeNode n - (s : ℝ)) + 1) n,
          Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then (1 : ℝ≥0∞) else 0) :=
    (measurable_from_nat (f := fun k : ℕ ↦
      if y ⟨min (k + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then
        (1 : ℝ≥0∞) else 0)).comp
      (measurable_timeIndex.comp (measurable_const.sub measurable_subtype_coe))
  have hcongr_ker :
      ∫⁻ s in B, (revPiecewiseKernel n (revDiracProb y) s) {x}
          ∂((volume.restrict (Set.Ioc (0 : ℝ) (timeNode n))).map Real.toNNReal) =
        ∫⁻ s in B,
          (if y ⟨min (timeIndex (timeNode n - (s : ℝ)) + 1) n,
              Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then (1 : ℝ≥0∞) else 0)
          ∂((volume.restrict (Set.Ioc (0 : ℝ) (timeNode n))).map Real.toNNReal) := by
    refine setLIntegral_congr_fun hB fun s _ ↦ ?_
    rw [revPiecewiseKernel_apply, revDiracProb_def, ProbabilityMeasure.coe_mk,
      Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator_apply]
    simp [Set.mem_singleton_iff]
  rw [hcongr_ker, setLIntegral_map hB hm_ind measurable_real_toNNReal,
    Measure.restrict_restrict (measurable_real_toNNReal hB)]
  refine setLIntegral_congr_fun ((measurable_real_toNNReal hB).inter measurableSet_Ioc)
    fun s hs ↦ ?_
  rw [Real.coe_toNNReal s hs.2.1.le]

/-- Real-valued interval evaluation of `revActionMeasure n y` on `{x} ×ˢ Set.Iic t` (`eq:527`). -/
theorem revActionMeasure_real_singleton_Iic (n : ℕ) (y : Fin (n + 1) → Fin d) (x : Fin d)
    (t : ℝ≥0) :
    (revActionMeasure n y : Measure (Fin d × ℝ≥0)).real ({x} ×ˢ Set.Iic t) =
      ∫ s in (0 : ℝ)..min (t : ℝ) (timeNode n),
        if y ⟨min (timeIndex (timeNode n - s) + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x
          then (1 : ℝ) else 0 := by
  have hpre : (Real.toNNReal ⁻¹' Set.Iic t) ∩ Set.Ioc (0 : ℝ) (timeNode n) =
      Set.Ioc (0 : ℝ) (min (t : ℝ) (timeNode n)) := by
    ext s; simp [Set.mem_Ioc, Set.mem_Iic, Real.toNNReal_le_iff_le_coe, and_left_comm]
  rw [Measure.real, revActionMeasure_apply_singleton_prod n y x measurableSet_Iic, hpre]
  let ind : ℝ → ℝ := fun s ↦
    if y ⟨min (timeIndex (timeNode n - s) + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x
      then (1 : ℝ) else 0
  have hcongr :
      ∫⁻ s in Set.Ioc (0 : ℝ) (min (t : ℝ) (timeNode n)),
        (if y ⟨min (timeIndex (timeNode n - s) + 1) n,
            Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then (1 : ℝ≥0∞) else 0) ∂volume =
        ∫⁻ s in Set.Ioc (0 : ℝ) (min (t : ℝ) (timeNode n)), ENNReal.ofReal (ind s) ∂volume :=
    setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by dsimp only [ind]; split_ifs <;> simp
  have hint : IntegrableOn ind (Set.Ioc (0 : ℝ) (min (t : ℝ) (timeNode n))) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top
      ((measurable_from_nat (f := fun k : ℕ ↦
        if y ⟨min (k + 1) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ = x then
          (1 : ℝ) else 0)).comp
        (measurable_timeIndex.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
      1 (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs]; dsimp only [ind]; split_ifs <;> norm_num)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (min (t : ℝ) (timeNode n)))] ind :=
    Eventually.of_forall fun _ ↦ by dsimp only [ind]; split_ifs <;> norm_num
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by dsimp only [ind]; split_ifs <;> norm_num),
    intervalIntegral.integral_of_le (le_min (NNReal.coe_nonneg t) (timeNode_nonneg n))]

/-- Uniform mass bound `Λ̌^n(Fin d × [0, T]) ≤ T` for every `T : ℝ≥0` (`lem:lemtight`). -/
theorem revActionMeasure_univ_prod_Iic_le (n : ℕ) (y : Fin (n + 1) → Fin d) (T : ℝ≥0) :
    (revActionMeasure n y : Measure (Fin d × ℝ≥0)) (Set.univ ×ˢ Set.Iic T) ≤ (T : ℝ≥0∞) := by
  have hpre : Prod.swap ⁻¹' ((Set.univ : Set (Fin d)) ×ˢ Set.Iic T) =
      Set.Iic T ×ˢ (Set.univ : Set (Fin d)) := by
    ext ⟨s, x⟩
    simp only [Set.mem_preimage, Prod.swap_prod_mk, Set.mem_prod, Set.mem_univ, Set.mem_Iic,
      true_and, and_true]
  have hf := isFiniteMeasure_truncLebesgue n
  rw [revActionMeasure_def,
    Measure.map_apply measurable_swap (MeasurableSet.univ.prod measurableSet_Iic), hpre,
    Measure.compProd_apply_prod measurableSet_Iic MeasurableSet.univ]
  have huniv : ∀ s : ℝ≥0,
      (revPiecewiseKernel n (revDiracProb y) s) (Set.univ : Set (Fin d)) = 1 :=
    fun _ ↦ measure_univ
  simp_rw [huniv, setLIntegral_one, Measure.map_apply measurable_real_toNNReal measurableSet_Iic,
    Measure.restrict_apply (measurable_real_toNNReal measurableSet_Iic)]
  have hsub : (Real.toNNReal ⁻¹' Set.Iic T) ∩ Set.Ioc (0 : ℝ) (timeNode n) ⊆
      Set.Ioc (0 : ℝ) (T : ℝ) := fun _ hs ↦
    ⟨hs.2.1, Real.toNNReal_le_iff_le_coe.mp (Set.mem_Iic.mp hs.1)⟩
  exact (measure_mono hsub).trans_eq
    (by rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal])

/-- Vague relative compactness of the set of locally finite measures on `Fin d × ℝ≥0` bounded by
`T` on `Set.univ ×ˢ Set.Iic T` (covering `{revActionMeasure n y}`, `lem:lemtight`). -/
theorem isCompact_closure_setOf_revActionMeasure :
    IsCompact (closure {μ : LocallyFiniteMeasure (Fin d × ℝ≥0) |
      ∀ T : ℝ≥0, (μ : Measure (Fin d × ℝ≥0)) (Set.univ ×ˢ Set.Iic T) ≤ (T : ℝ≥0∞)}) := by
  classical
  let K : CompactExhaustion (Fin d × ℝ≥0) := CompactExhaustion.choice (Fin d × ℝ≥0)
  have hbound : ∀ m : ℕ, ∃ M : ℝ≥0, K m ⊆ Set.univ ×ˢ Set.Iic M := by
    intro m
    by_cases hne : (Prod.snd '' K m).Nonempty
    · obtain ⟨M, _, hM⟩ := ((K.isCompact m).image continuous_snd).exists_isMaxOn hne continuousOn_id
      refine ⟨M, fun p hp ↦ ⟨Set.mem_univ p.1, Set.mem_Iic.mpr (hM ⟨p, hp, rfl⟩)⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun p hp ↦ False.elim (hne.subset ⟨p, hp, rfl⟩)⟩
  choose M hM using hbound
  exact (LocallyFiniteMeasure.isCompact_closure_setOf_forall_measure_le K M).of_isClosed_subset
    isClosed_closure (closure_mono fun μ hμ m ↦ (measure_mono (hM m)).trans (hμ (M m)))

end PathwiseMeasures

end Papers.arxiv_2205_09291
