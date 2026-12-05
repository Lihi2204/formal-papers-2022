module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Chopin, Mathieu Gerber,
   "Higher-order stochastic integration through cubic stratification", arXiv:2210.01554 (v1),
   https://arxiv.org/abs/2210.01554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01554.AsymptoticVariance
public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Moments.Variance

/-!
# Central Limit Theorem for Stratified Estimators

Lindeberg–Feller central limit theorem under polynomial variance lower bounds (`lemma:CLT`) and
main asymptotic normality theorem (`thm:clt`), building on `lemma:var` from `AsymptoticVariance`,
for Chopin & Gerber (2022), *Higher-order stochastic integration through cubic stratification*
(`arXiv:2210.01554v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.01554».lemma_CLT_estMain`,
  `Papers.«arxiv-2210.01554».lemma_CLT_estTilde`,
  `Papers.«arxiv-2210.01554».lemma_CLT_estMain_tendstoInDistribution`,
  `Papers.«arxiv-2210.01554».lemma_CLT_estTilde_tendstoInDistribution`.
- `Papers.«arxiv-2210.01554».thm_clt_estMain`,
  `Papers.«arxiv-2210.01554».thm_clt_estTilde`,
  `Papers.«arxiv-2210.01554».thm_clt_estMain_tendstoInDistribution`,
  `Papers.«arxiv-2210.01554».thm_clt_estTilde_tendstoInDistribution`.

## Source correspondence

- `paper.tex:1004-1164` (`\label{lemma:CLT}`, `\label{lemma:var}`, `\label{eq:clt_condition}`,
  `\label{eq:lim_var}`, `\label{thm:clt}`) and `paper.tex:2145-2369` (`\label{app:p-thm:clt}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff Topology Nat Pointwise NNReal

namespace Papers.arxiv_2210_01554

/-- For `k ≠ 0`, the product stratified uniform law `stratMeasure s m k` is a probability
measure. -/
scoped instance instIsProbabilityMeasureStratNeZero (s m k : ℕ) [NeZero k] :
    IsProbabilityMeasure (stratMeasure s m k) :=
  isProbabilityMeasure_stratMeasure (NeZero.pos k)

section LemmaCLT

private noncomputable def truncLocal {s : ℕ} (k : ℕ) (g : (Fin s → ℝ) → ℝ) :
    (Fin s → ℝ) → ℝ :=
  fun u ↦ by classical exact if u ∈ localCube s k then g u else 0

private lemma truncLocal_eq_piecewise {s k : ℕ} (g : (Fin s → ℝ) → ℝ) :
    truncLocal k g = by classical exact (localCube s k).piecewise g 0 := by
  classical
  ext u
  simp [truncLocal, Set.piecewise]

private lemma truncLocal_of_mem {s k : ℕ} {g : (Fin s → ℝ) → ℝ} {u : Fin s → ℝ}
    (hu : u ∈ localCube s k) : truncLocal k g u = g u := by
  classical
  simp [truncLocal, hu]

private lemma cell_trunc_props {s k : ℕ} (hk : 0 < k) (h : (Fin s → ℝ) → (Fin s → ℝ) → ℝ)
    (hcont : ∀ c ∈ gridFinset s 0 k, ContinuousOn (h c) (localCube s k))
    (hmean : ∀ c ∈ gridFinset s 0 k, (∫ u, h c u ∂cellUniformMeasure s k) = 0)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ c ∈ gridFinset s 0 k, ∀ u ∈ localCube s k, |h c u| ≤ M) :
    (∀ c ∈ gridFinset s 0 k, Measurable (truncLocal k (h c))) ∧
    (∀ c ∈ gridFinset s 0 k, ∀ u, |truncLocal k (h c) u| ≤ M) ∧
    (∀ c ∈ gridFinset s 0 k, (∫ u, truncLocal k (h c) u ∂cellUniformMeasure s k) = 0) ∧
    (∀ c : gridFinset s 0 k, MemLp (fun η : StratSample s 0 k ↦ truncLocal k (h c.1) (η c)) 2
      (stratMeasure s 0 k)) ∧
    (iIndepFun (fun (c : gridFinset s 0 k) (η : StratSample s 0 k) ↦ truncLocal k (h c.1) (η c))
      (stratMeasure s 0 k)) := by
  classical
  have := isProbabilityMeasure_cellUniformMeasure (s := s) hk
  have := isProbabilityMeasure_stratMeasure (s := s) (m := 0) hk
  have hm : ∀ c ∈ gridFinset s 0 k, Measurable (truncLocal k (h c)) := fun c hc ↦ by
    rw [truncLocal_eq_piecewise]
    exact (hcont c hc).measurable_piecewise continuous_zero.continuousOn
      (measurableSet_localCube s k)
  have hb : ∀ c ∈ gridFinset s 0 k, ∀ u, |truncLocal k (h c) u| ≤ M := fun c hc u ↦ by
    dsimp only [truncLocal]; split_ifs with hu; exacts [hbdd c hc u hu, by simpa using hM]
  refine ⟨hm, hb, fun c hc ↦ ?_, fun c ↦ MemLp.of_bound
      ((hm c.1 c.2).comp (measurable_pi_apply c)).aestronglyMeasurable M
      (Eventually.of_forall fun η ↦ by rw [Real.norm_eq_abs]; exact hb c.1 c.2 (η c)),
    (iIndepFun_stratSample s 0 k hk).comp (fun c u ↦ truncLocal k (h c.1) u) fun c ↦ hm c.1 c.2⟩
  refine (integral_congr_ae ?_).trans (hmean c hc)
  filter_upwards [ae_mem_localCube_cellUniformMeasure hk] with u hu
  exact truncLocal_of_mem hu

private lemma aemeasurable_of_residual {s k : ℕ} (hk : 0 < k) (est : StratSample s 0 k → ℝ)
    (res : (Fin s → ℝ) → (Fin s → ℝ) → ℝ) (μ0 : ℝ)
    (hsub : ∀ η, est η - μ0 = ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, res c.1 (η c))
    (hcont : ∀ c ∈ gridFinset s 0 k, ContinuousOn (res c) (localCube s k)) :
    AEMeasurable est (stratMeasure s 0 k) := by
  classical
  have hm : ∀ c ∈ gridFinset s 0 k, Measurable (truncLocal k (res c)) := fun c hc ↦ by
    rw [truncLocal_eq_piecewise]
    exact (hcont c hc).measurable_piecewise continuous_zero.continuousOn
      (measurableSet_localCube s k)
  let est' : StratSample s 0 k → ℝ :=
    fun η ↦ μ0 + ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, truncLocal k (res c.1) (η c)
  have hest'_meas : Measurable est' :=
    measurable_const.add
      ((Finset.measurable_sum _ fun c _ ↦ (hm c.1 c.2).comp (measurable_pi_apply c)).const_mul _)
  refine hest'_meas.aemeasurable.congr ?_
  filter_upwards [ae_forall_mem_localCube_stratMeasure (m := 0) hk] with η hη
  have hsum : ∑ c : gridFinset s 0 k, truncLocal k (res c.1) (η c) =
      ∑ c : gridFinset s 0 k, res c.1 (η c) :=
    Finset.sum_congr rfl fun c _ ↦ truncLocal_of_mem (hη c)
  dsimp only [est']; rw [hsum, ← hsub η]; ring

private lemma lemma_CLT_of_residual {s r : ℕ} (hr : 1 ≤ r) {f : (Fin s → ℝ) → ℝ}
    (C : ℝ) (hC : 0 ≤ C)
    (est : (k : ℕ) → StratSample s 0 k → ℝ)
    (res : (k : ℕ) → (Fin s → ℝ) → (Fin s → ℝ) → ℝ)
    (hsub : ∀ k, 0 < k → ∀ η,
      est k η - cubeIntegral f = ((k : ℝ) ^ s)⁻¹ * ∑ c : gridFinset s 0 k, res k c.1 (η c))
    (hcont : ∀ k, 0 < k → ∀ c ∈ gridFinset s 0 k, ContinuousOn (res k c) (localCube s k))
    (hmean : ∀ k, 0 < k → ∀ c ∈ gridFinset s 0 k,
      (∫ u, res k c u ∂cellUniformMeasure s k) = 0)
    (hbdd : ∀ k, r ≤ k → ∀ c ∈ gridFinset s 0 k, ∀ u ∈ localCube s k,
      |res k c u| ≤ C * crNorm r f * ((k : ℝ) ^ r)⁻¹)
    {v : ℕ → ℝ} (hv : Tendsto v atTop atTop)
    (hvar : ∀ k ≥ r,
      v k * (k : ℝ) ^ (-2 * (s : ℝ) - 2 * (r : ℝ)) ≤ variance (est k) (stratMeasure s 0 k)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun k : ℕ ↦
        (⟨(stratMeasure s 0 (k + 1)).map
          (fun η ↦ (est (k + 1) η - cubeIntegral f) /
            Real.sqrt (variance (est (k + 1)) (stratMeasure s 0 (k + 1)))),
          inferInstance⟩ : ProbabilityMeasure ℝ))
      atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hv 1)
  let K₀ : ℕ := max r (max N 1)
  let k' : ℕ → ℕ := fun n ↦ n + (K₀ - 1) + 1
  have hk'_pos : ∀ n, 0 < k' n := fun n ↦ by dsimp only [k', K₀]; omega
  have hk'_ge_r : ∀ n, r ≤ k' n := fun n ↦ by dsimp only [k', K₀]; omega
  have hv_ge_one : ∀ n, 1 ≤ v (k' n) := fun n ↦ hN (k' n) (by dsimp only [k', K₀]; omega)
  let P : (n : ℕ) → Measure (StratSample s 0 (k' n)) := fun n ↦ stratMeasure s 0 (k' n)
  have : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ isProbabilityMeasure_stratMeasure (hk'_pos n)
  let B : ℕ → ℝ := fun n ↦ Real.sqrt (variance (est (k' n)) (P n))
  have hB_sq_pos : ∀ n, 0 < variance (est (k' n)) (P n) := fun n ↦ by
    have h1 := hvar (k' n) (hk'_ge_r n)
    have hk_pos : (0 : ℝ) < k' n := Nat.cast_pos.mpr (hk'_pos n)
    have hpos : 0 < v (k' n) * (k' n : ℝ) ^ (-2 * (s : ℝ) - 2 * (r : ℝ)) :=
      mul_pos (lt_of_lt_of_le zero_lt_one (hv_ge_one n)) (Real.rpow_pos_of_pos hk_pos _)
    exact hpos.trans_le h1
  have hB_pos : ∀ n, 0 < B n := fun n ↦ Real.sqrt_pos.mpr (hB_sq_pos n)
  have hB_sq : ∀ n, B n ^ 2 = variance (est (k' n)) (P n) :=
    fun n ↦ Real.sq_sqrt (hB_sq_pos n).le
  let e : (n : ℕ) → Fin (gridFinset s 0 (k' n)).card ≃ gridFinset s 0 (k' n) :=
    fun n ↦ (gridFinset s 0 (k' n)).equivFin.symm
  let rowLen : ℕ → ℕ := fun n ↦ (gridFinset s 0 (k' n)).card
  let M : ℕ → ℝ := fun n ↦ C * crNorm r f * ((k' n : ℝ) ^ r)⁻¹
  have hM_nn : ∀ n, 0 ≤ M n := fun n ↦
    mul_nonneg (mul_nonneg hC (crNorm_nonneg r f)) (by positivity)
  let res' (n : ℕ) (c : Fin s → ℝ) : (Fin s → ℝ) → ℝ := truncLocal (k' n) (res (k' n) c)
  let X : (n : ℕ) → ℕ → StratSample s 0 (k' n) → ℝ := fun n j η ↦
    if hj : j < rowLen n then
      let c := e n ⟨j, hj⟩
      (((k' n : ℝ) ^ s)⁻¹ / B n) * res' n c.1 (η c)
    else 0
  have hX_apply : ∀ n j (hj : j < rowLen n) η,
      X n j η = (((k' n : ℝ) ^ s)⁻¹ / B n) * res' n (e n ⟨j, hj⟩).1 (η (e n ⟨j, hj⟩)) :=
    fun n j hj η ↦ by dsimp only [X]; split_ifs; rfl
  have htrunc : ∀ n,
      (∀ c ∈ gridFinset s 0 (k' n), Measurable (res' n c)) ∧
      (∀ c ∈ gridFinset s 0 (k' n), ∀ u, |res' n c u| ≤ M n) ∧
      (∀ c ∈ gridFinset s 0 (k' n), (∫ u, res' n c u ∂cellUniformMeasure s (k' n)) = 0) ∧
      (∀ c : gridFinset s 0 (k' n), MemLp (fun η : StratSample s 0 (k' n) ↦ res' n c.1 (η c)) 2
        (P n)) ∧
      iIndepFun (fun (c : gridFinset s 0 (k' n)) (η : StratSample s 0 (k' n)) ↦ res' n c.1 (η c))
        (P n) :=
    fun n ↦ cell_trunc_props (hk'_pos n) (res (k' n)) (hcont (k' n) (hk'_pos n))
      (hmean (k' n) (hk'_pos n)) (hM_nn n) (hbdd (k' n) (hk'_ge_r n))
  have hX_mem : ∀ n, ∀ j < rowLen n, MemLp (X n j) 2 (P n) := fun n j hj ↦ by
    have heq : X n j = fun η ↦ (((k' n : ℝ) ^ s)⁻¹ / B n) * res' n (e n ⟨j, hj⟩).1
        (η (e n ⟨j, hj⟩)) := funext (hX_apply n j hj)
    rw [heq]; exact ((htrunc n).2.2.2.1 (e n ⟨j, hj⟩)).const_mul _
  have hX_mean : ∀ n, ∀ j < rowLen n, ∫ η, X n j η ∂P n = 0 := fun n j hj ↦ by
    have heq : X n j = fun η ↦ (((k' n : ℝ) ^ s)⁻¹ / B n) * res' n (e n ⟨j, hj⟩).1
        (η (e n ⟨j, hj⟩)) := funext (hX_apply n j hj)
    rw [heq, integral_const_mul, integral_eval_stratMeasure (hk'_pos n) (e n ⟨j, hj⟩)
      ((htrunc n).1 _ (e n ⟨j, hj⟩).2).aestronglyMeasurable,
      (htrunc n).2.2.1 _ (e n ⟨j, hj⟩).2, mul_zero]
  have hX_indep : ∀ n, iIndepFun ((Finset.range (rowLen n)).restrict (X n)) (P n) := fun n ↦ by
    let g : Finset.range (rowLen n) → gridFinset s 0 (k' n) :=
      fun j ↦ e n ⟨j.1, Finset.mem_range.mp j.2⟩
    have hg_inj : Function.Injective g := fun j₁ j₂ h ↦ by
      have h1 : (⟨j₁.1, Finset.mem_range.mp j₁.2⟩ : Fin (rowLen n)) =
          ⟨j₂.1, Finset.mem_range.mp j₂.2⟩ := (e n).injective h
      exact Subtype.ext (congrArg Fin.val h1)
    have hcomp : ((Finset.range (rowLen n)).restrict (X n)) =
        fun j η ↦ (((k' n : ℝ) ^ s)⁻¹ / B n) * res' n (g j).1 (η (g j)) := by
      ext j η
      exact hX_apply n j.1 (Finset.mem_range.mp j.2) η
    rw [hcomp]
    exact ((htrunc n).2.2.2.2.precomp hg_inj).comp
      (fun _ x ↦ (((k' n : ℝ) ^ s)⁻¹ / B n) * x) (fun _ ↦ by fun_prop)
  have hsum_eq_ae : ∀ n,
      (fun η ↦ ∑ j ∈ Finset.range (rowLen n), X n j η) =ᵐ[P n]
        fun η ↦ (est (k' n) η - cubeIntegral f) / B n := fun n ↦ by
    filter_upwards [ae_forall_mem_localCube_stratMeasure (m := 0) (hk'_pos n)] with η hη
    have hsum1 : ∑ j ∈ Finset.range (rowLen n), X n j η =
        (((k' n : ℝ) ^ s)⁻¹ / B n) * ∑ c : gridFinset s 0 (k' n), res' n c.1 (η c) := by
      rw [← Fin.sum_univ_eq_sum_range]
      have hterm : ∀ j : Fin (rowLen n), X n j.1 η =
          (((k' n : ℝ) ^ s)⁻¹ / B n) * res' n (e n j).1 (η (e n j)) :=
        fun j ↦ hX_apply n j.1 j.2 η
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      exact (e n).sum_comp (fun c ↦ res' n c.1 (η c))
    have hsum2 : ∑ c : gridFinset s 0 (k' n), res' n c.1 (η c) =
        ∑ c : gridFinset s 0 (k' n), res (k' n) c.1 (η c) :=
      Finset.sum_congr rfl fun c _ ↦ truncLocal_of_mem (hη c)
    rw [hsum1, hsum2, div_eq_mul_inv, mul_comm ((k' n : ℝ) ^ s)⁻¹ (B n)⁻¹, mul_assoc,
      ← hsub (k' n) (hk'_pos n) η, mul_comm, ← div_eq_mul_inv]
  have hvar_sum : ∀ n, ∑ j ∈ Finset.range (rowLen n), ∫ η, X n j η ^ 2 ∂P n = 1 := fun n ↦ by
    have hterm : ∀ j ∈ Finset.range (rowLen n),
        ∫ η, X n j η ^ 2 ∂P n = variance (X n j) (P n) := fun j hj ↦ by
      have hjk : j < rowLen n := Finset.mem_range.mp hj
      rw [variance_eq_sub (hX_mem n j hjk), hX_mean n j hjk, zero_pow two_ne_zero, sub_zero]; rfl
    rw [Finset.sum_congr rfl hterm]
    have hvar_fin : ∑ j ∈ Finset.range (rowLen n), variance (X n j) (P n) =
        variance (∑ j ∈ Finset.range (rowLen n), X n j) (P n) := by
      symm
      refine IndepFun.variance_sum (fun j hj ↦ hX_mem n j (Finset.mem_range.mp hj))
        (fun j₁ hj₁ j₂ hj₂ hij ↦ ?_)
      exact (hX_indep n).indepFun (i := ⟨j₁, hj₁⟩) (j := ⟨j₂, hj₂⟩)
        (fun h ↦ hij (congrArg Subtype.val h))
    rw [hvar_fin]
    have hsum_fn : (∑ j ∈ Finset.range (rowLen n), X n j) =
        fun η ↦ ∑ j ∈ Finset.range (rowLen n), X n j η := by ext η; simp
    rw [hsum_fn, variance_congr (hsum_eq_ae n)]
    have hest_aem : AEStronglyMeasurable (est (k' n)) (P n) :=
      (aemeasurable_of_residual (hk'_pos n) (est (k' n)) (res (k' n)) (cubeIntegral f)
        (hsub (k' n) (hk'_pos n)) (hcont (k' n) (hk'_pos n))).aestronglyMeasurable
    rw [show (fun η ↦ (est (k' n) η - cubeIntegral f) / B n) =
        fun η ↦ (B n)⁻¹ * (est (k' n) η - cubeIntegral f) from funext fun η ↦ by ring,
      variance_const_mul, variance_sub_const hest_aem, ← hB_sq n, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 (hB_pos n).ne')]
  have hLind : IsLindebergArray X rowLen P := by
    rw [isLindebergArray_iff]
    refine ⟨hX_mem, fun ε hε ↦ tendsto_const_nhds.congr' ?_⟩
    obtain ⟨M_v, hM_v⟩ := eventually_atTop.mp
      (tendsto_atTop.mp hv ((C * crNorm r f) ^ 2 / ε ^ 2 + 1))
    have hlim_v : ∀ᶠ n in atTop, (C * crNorm r f) ^ 2 / ε ^ 2 < v (k' n) := by
      refine eventually_atTop.mpr ⟨M_v, fun n hn ↦ ?_⟩
      have := hM_v (k' n) (by dsimp only [k']; omega)
      linarith
    filter_upwards [hlim_v] with n hn
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j < rowLen n := Finset.mem_range.mp hj
    have hset_empty : {η : StratSample s 0 (k' n) | ε < |X n j η|} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro η hη
      simp only [Set.mem_ofPred_eq] at hη
      have habs : |X n j η| ≤ (((k' n : ℝ) ^ s)⁻¹ / B n) * M n := by
        rw [hX_apply n j hjk η, abs_mul, abs_of_pos (div_pos (by positivity) (hB_pos n))]
        exact mul_le_mul_of_nonneg_left
          ((htrunc n).2.1 _ (e n ⟨j, hjk⟩).2 _) (div_nonneg (by positivity) (hB_pos n).le)
      have hsq_le : X n j η ^ 2 ≤ (C * crNorm r f) ^ 2 / v (k' n) := by
        rw [← sq_abs]
        have hsq1 : |X n j η| ^ 2 ≤ ((((k' n : ℝ) ^ s)⁻¹ / B n) * M n) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
        have hk_pos : (0 : ℝ) < k' n := Nat.cast_pos.mpr (hk'_pos n)
        have hpow_id : ((((k' n : ℝ) ^ s)⁻¹ / B n) * M n) ^ 2 =
            ((C * crNorm r f) ^ 2 * (k' n : ℝ) ^ (-2 * (s : ℝ) - 2 * (r : ℝ))) / B n ^ 2 := by
          dsimp only [M]
          have hs_eq : ((k' n : ℝ) ^ s) ^ 2 = (k' n : ℝ) ^ (2 * (s : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; ring_nf
          have hr_eq : ((k' n : ℝ) ^ r) ^ 2 = (k' n : ℝ) ^ (2 * (r : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; ring_nf
          rw [mul_pow, mul_pow, div_pow, inv_pow, inv_pow, hs_eq, hr_eq,
            show (-2 * (s : ℝ) - 2 * (r : ℝ)) = -(2 * (s : ℝ)) + -(2 * (r : ℝ)) by ring,
            Real.rpow_add hk_pos, Real.rpow_neg hk_pos.le, Real.rpow_neg hk_pos.le]
          ring
        have hv_pos : 0 < v (k' n) := lt_of_lt_of_le zero_lt_one (hv_ge_one n)
        have hB2_ge : v (k' n) * (k' n : ℝ) ^ (-2 * (s : ℝ) - 2 * (r : ℝ)) ≤ B n ^ 2 := by
          rw [hB_sq n]; exact hvar (k' n) (hk'_ge_r n)
        refine hsq1.trans (hpow_id ▸ ?_)
        rw [div_le_div_iff₀ (pow_pos (hB_pos n) 2) hv_pos]
        calc (C * crNorm r f) ^ 2 * (k' n : ℝ) ^ (-2 * (s : ℝ) - 2 * (r : ℝ)) * v (k' n)
            = (C * crNorm r f) ^ 2 * (v (k' n) * (k' n : ℝ) ^ (-2 * (s : ℝ) - 2 * (r : ℝ))) := by
              ring
          _ ≤ (C * crNorm r f) ^ 2 * B n ^ 2 :=
              mul_le_mul_of_nonneg_left hB2_ge (sq_nonneg _)
      have hlt_eps : X n j η ^ 2 < ε ^ 2 := by
        refine hsq_le.trans_lt ?_
        have hv_pos : 0 < v (k' n) := lt_of_lt_of_le zero_lt_one (hv_ge_one n)
        rw [div_lt_iff₀ hv_pos]
        exact (div_lt_iff₀ (sq_pos_of_pos hε)).mp hn |>.trans_eq (mul_comm _ _)
      have heps_sq : ε ^ 2 < X n j η ^ 2 := by
        rw [← sq_abs (X n j η)]
        exact pow_lt_pow_left₀ hη hε.le (by decide : 2 ≠ 0)
      linarith
    rw [hset_empty, setIntegral_empty]
  have hvar_one :
      Tendsto (fun n ↦ ∑ j ∈ Finset.range (rowLen n), ∫ η, X n j η ^ 2 ∂P n)
        atTop (𝓝 (((1 : ℝ≥0) : ℝ))) := by
    simpa only [NNReal.coe_one] using tendsto_const_nhds.congr fun n ↦ (hvar_sum n).symm
  have hclt_k' := hLind.tendsto_probabilityMeasure_map_sum (v := (1 : ℝ≥0)) hX_indep hX_mean
    hvar_one
  have hclt_shift :
      Tendsto (β := ProbabilityMeasure ℝ)
        (fun n ↦
          (⟨(stratMeasure s 0 (n + (K₀ - 1) + 1)).map
            (fun η ↦ (est (n + (K₀ - 1) + 1) η - cubeIntegral f) /
              Real.sqrt (variance (est (n + (K₀ - 1) + 1))
                (stratMeasure s 0 (n + (K₀ - 1) + 1)))),
            inferInstance⟩ : ProbabilityMeasure ℝ))
        atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) :=
    hclt_k'.congr fun n ↦ Subtype.ext (Measure.map_congr (hsum_eq_ae n))
  exact (tendsto_add_atTop_iff_nat (K₀ - 1)).mp hclt_shift

private lemma tendstoInDistribution_of_probMeasure_tendsto {s : ℕ}
    (X : (k : ℕ) → StratSample s 0 (k + 1) → ℝ)
    (hmeas : ∀ k, AEMeasurable (X k) (stratMeasure s 0 (k + 1)))
    (htend : Tendsto (β := ProbabilityMeasure ℝ)
      (fun k : ℕ ↦
        (⟨(stratMeasure s 0 (k + 1)).map (X k), inferInstance⟩ : ProbabilityMeasure ℝ))
      atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution X atTop Z (fun k ↦ stratMeasure s 0 (k + 1)) P' :=
  ⟨hmeas, hZ.aemeasurable, by
    have hlaw : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨gaussianReal 0 1, inferInstance⟩ := Subtype.ext hZ.map_eq
    rwa [hlaw]⟩

/-- **Lemma 4 (`lemma:CLT`) for `estMain`** (`paper.tex:1009-1025`): if
$f \in \mathcal{C}^r([0,1]^s)$ with $r \ge 1$ and
$\mathrm{Var}(\widehat{\mathcal{I}}_{r,k}(f)) \ge v_k k^{-2s-2r}$ for all $k \ge r$ with
$v_k \to \infty$, then the standardized estimator converges weakly to $\mathcal{N}(0, 1)$. -/
theorem lemma_CLT_estMain {s r : ℕ} (hr : 1 ≤ r) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ r f (QMC.unitCube s)) {v : ℕ → ℝ} (hv : Tendsto v atTop atTop)
    (hvar : ∀ k ≥ r,
      v k * (k : ℝ) ^ (-2 * (s : ℝ) - 2 * (r : ℝ)) ≤
        variance (estMain r k f) (stratMeasure s 0 k)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun k : ℕ ↦
        (⟨(stratMeasure s 0 (k + 1)).map
          (fun η ↦ (estMain r (k + 1) f η - cubeIntegral f) /
            Real.sqrt (variance (estMain r (k + 1) f) (stratMeasure s 0 (k + 1)))),
          inferInstance⟩ : ProbabilityMeasure ℝ))
      atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) :=
  have hf_int : IntegrableOn f (QMC.unitCube s) :=
    hf.continuousOn.integrableOn_compact isCompact_unitCube
  lemma_CLT_of_residual hr (mainConst s r) (mainConst_nonneg s r)
    (fun k ↦ estMain r k f) (fun k ↦ mainCellResidual r k f)
    (fun _ hk ↦ estMain_sub_cubeIntegral_eq_sum hk hf_int)
    (fun _ hk _ hc ↦ continuousOn_mainCellResidual hk hc hf.continuousOn)
    (fun _ hk _ hc ↦ integral_mainCellResidual_eq_zero hk hc hf_int)
    (fun _ hrk _ hc _ hu ↦ abs_mainCellResidual_le hr hrk hf hc hu) hv hvar

/-- **Lemma 4 (`lemma:CLT`) for `estMain`** in `TendstoInDistribution` form. -/
theorem lemma_CLT_estMain_tendstoInDistribution {s r : ℕ} (hr : 1 ≤ r)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s))
    {v : ℕ → ℝ} (hv : Tendsto v atTop atTop)
    (hvar : ∀ k ≥ r,
      v k * (k : ℝ) ^ (-2 * (s : ℝ) - 2 * (r : ℝ)) ≤
        variance (estMain r k f) (stratMeasure s 0 k))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (k : ℕ) (η : StratSample s 0 (k + 1)) ↦
        (estMain r (k + 1) f η - cubeIntegral f) /
          Real.sqrt (variance (estMain r (k + 1) f) (stratMeasure s 0 (k + 1))))
      atTop Z (fun k ↦ stratMeasure s 0 (k + 1)) P' :=
  have hf_int : IntegrableOn f (QMC.unitCube s) :=
    hf.continuousOn.integrableOn_compact isCompact_unitCube
  tendstoInDistribution_of_probMeasure_tendsto _
    (fun k ↦ ((aemeasurable_of_residual (Nat.succ_pos k) (estMain r (k + 1) f)
      (mainCellResidual r (k + 1) f) (cubeIntegral f)
      (estMain_sub_cubeIntegral_eq_sum (Nat.succ_pos k) hf_int)
      (fun _ hc ↦ continuousOn_mainCellResidual (Nat.succ_pos k) hc hf.continuousOn)).sub_const
      _).div_const _)
    (lemma_CLT_estMain hr hf hv hvar) hZ

/-- **Lemma 4 (`lemma:CLT`) for `estTilde`** (`paper.tex:1009-1025`): if
$f \in \mathcal{C}^r([0,1]^s)$ with $r \ge 1$ and
$\mathrm{Var}(\widetilde{\mathcal{I}}_{r,k}(f)) \ge v_k k^{-2s-2r}$ for all $k \ge r$ with
$v_k \to \infty$, then the standardized estimator converges weakly to $\mathcal{N}(0, 1)$. -/
theorem lemma_CLT_estTilde {s r : ℕ} (hr : 1 ≤ r) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ r f (QMC.unitCube s)) {v : ℕ → ℝ} (hv : Tendsto v atTop atTop)
    (hvar : ∀ k ≥ r,
      v k * (k : ℝ) ^ (-2 * (s : ℝ) - 2 * (r : ℝ)) ≤
        variance (estTilde r k f) (stratMeasure s 0 k)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun k : ℕ ↦
        (⟨(stratMeasure s 0 (k + 1)).map
          (fun η ↦ (estTilde r (k + 1) f η - cubeIntegral f) /
            Real.sqrt (variance (estTilde r (k + 1) f) (stratMeasure s 0 (k + 1)))),
          inferInstance⟩ : ProbabilityMeasure ℝ))
      atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) :=
  have hf_int : IntegrableOn f (QMC.unitCube s) :=
    hf.continuousOn.integrableOn_compact isCompact_unitCube
  lemma_CLT_of_residual hr (tildeConst s r) (tildeConst_nonneg s r)
    (fun k ↦ estTilde r k f) (fun k ↦ tildeCellResidual r k f)
    (fun _ hk ↦ estTilde_sub_cubeIntegral_eq_sum hk hf_int)
    (fun _ hk _ hc ↦ continuousOn_tildeCellResidual hk hc hf.continuousOn)
    (fun _ hk _ hc ↦ integral_tildeCellResidual_eq_zero hk hc hf_int)
    (fun _ hrk _ hc _ hu ↦ abs_tildeCellResidual_le hr hrk hf hc hu) hv hvar

/-- **Lemma 4 (`lemma:CLT`) for `estTilde`** in `TendstoInDistribution` form. -/
theorem lemma_CLT_estTilde_tendstoInDistribution {s r : ℕ} (hr : 1 ≤ r)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s))
    {v : ℕ → ℝ} (hv : Tendsto v atTop atTop)
    (hvar : ∀ k ≥ r,
      v k * (k : ℝ) ^ (-2 * (s : ℝ) - 2 * (r : ℝ)) ≤
        variance (estTilde r k f) (stratMeasure s 0 k))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (k : ℕ) (η : StratSample s 0 (k + 1)) ↦
        (estTilde r (k + 1) f η - cubeIntegral f) /
          Real.sqrt (variance (estTilde r (k + 1) f) (stratMeasure s 0 (k + 1))))
      atTop Z (fun k ↦ stratMeasure s 0 (k + 1)) P' :=
  have hf_int : IntegrableOn f (QMC.unitCube s) :=
    hf.continuousOn.integrableOn_compact isCompact_unitCube
  tendstoInDistribution_of_probMeasure_tendsto _
    (fun k ↦ ((aemeasurable_of_residual (Nat.succ_pos k) (estTilde r (k + 1) f)
      (tildeCellResidual r (k + 1) f) (cubeIntegral f)
      (estTilde_sub_cubeIntegral_eq_sum (Nat.succ_pos k) hf_int)
      (fun _ hc ↦ continuousOn_tildeCellResidual (Nat.succ_pos k) hc hf.continuousOn)).sub_const
      _).div_const _)
    (lemma_CLT_estTilde hr hf hv hvar) hZ

end LemmaCLT

/-! ### Main Asymptotic Normality Theorem (`thm:clt`, `paper.tex:1146-1163`) -/
section TheoremCLT

private lemma thm_clt_lower_of_var_tendsto {s r : ℕ} (hr : 2 ≤ r) (hs : 0 < s)
    {σ2 : ℝ} (hpos : 0 < σ2) {V : ℕ → ℝ} (hV_nn : ∀ k, 0 ≤ V k)
    (hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ ((s : ℝ) + 2 * (r : ℝ)) * V k) atTop (𝓝 σ2)) :
    ∃ v : ℕ → ℝ, Tendsto v atTop atTop ∧
      ∀ k ≥ r, v k * (k : ℝ) ^ (-2 * (s : ℝ) - 2 * (r : ℝ)) ≤ V k := by
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hlim (σ2 / 2) (half_pos hpos)
  refine ⟨fun k ↦ if k < K₀ then 0 else (σ2 / 2) * (k : ℝ) ^ (s : ℝ), ?_, fun k hk ↦ ?_⟩
  · have hpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (s : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (Nat.cast_pos.mpr hs)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (hpow.const_mul_atTop (half_pos hpos)).congr'
      (eventually_atTop.mpr ⟨K₀, fun k hk ↦ by simp [not_lt.mpr hk]⟩)
  · by_cases hk0 : k < K₀
    · simp [hk0, hV_nn k]
    · simp only [hk0, ↓reduceIte]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hbound : σ2 / 2 ≤ (k : ℝ) ^ ((s : ℝ) + 2 * (r : ℝ)) * V k := by
        have hd := hK₀ k (not_lt.mp hk0)
        rw [Real.dist_eq, abs_sub_lt_iff] at hd
        linarith
      have hrpow_id : (k : ℝ) ^ (s : ℝ) * (k : ℝ) ^ (-2 * (s : ℝ) - 2 * (r : ℝ)) =
          (k : ℝ) ^ (-((s : ℝ) + 2 * (r : ℝ))) := by
        rw [← Real.rpow_add hk_pos]; congr 1; ring
      calc ((σ2 / 2) * (k : ℝ) ^ (s : ℝ)) * (k : ℝ) ^ (-2 * (s : ℝ) - 2 * (r : ℝ))
          = (σ2 / 2) * (k : ℝ) ^ (-((s : ℝ) + 2 * (r : ℝ))) := by rw [mul_assoc, hrpow_id]
        _ ≤ ((k : ℝ) ^ ((s : ℝ) + 2 * (r : ℝ)) * V k) * (k : ℝ) ^ (-((s : ℝ) + 2 * (r : ℝ))) :=
            mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hk_pos.le _)
        _ = V k := by
            rw [mul_right_comm, ← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero, one_mul]

/-- **Theorem 2 (`thm:clt`) for `estMain`** (`paper.tex:1146-1163`): if
$f \in \mathcal{C}^r([0,1]^s)$ with $r \ge 2$, block-localized numerical derivatives
(`numDerivStencil_block_invariant`), and $\widehat{\sigma}^2_{f,r} > 0$, then
$(\widehat{\mathcal{I}}_{r,k}(f) - \mathcal{I}(f)) /
\sqrt{\mathrm{Var}(\widehat{\mathcal{I}}_{r,k}(f))} \Rightarrow \mathcal{N}(0, 1)$. -/
theorem thm_clt_estMain {s r : ℕ} (hr : 2 ≤ r) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ r f (QMC.unitCube s)) (hpos : 0 < asympVarMain r f) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun k : ℕ ↦
        (⟨(stratMeasure s 0 (k + 1)).map
          (fun η ↦ (estMain r (k + 1) f η - cubeIntegral f) /
            Real.sqrt (variance (estMain r (k + 1) f) (stratMeasure s 0 (k + 1)))),
          inferInstance⟩ : ProbabilityMeasure ℝ))
      atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; rw [asympVarMain_eq_zero_of_dim_zero (by omega : 1 ≤ r) f] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨v, hv, hvar⟩ := thm_clt_lower_of_var_tendsto hr hs hpos
    (fun k ↦ variance_nonneg _ _) (lemma_var_estMain hr hf)
  exact lemma_CLT_estMain (by omega : 1 ≤ r) hf hv hvar

/-- **Theorem 2 (`thm:clt`) for `estMain`** in `TendstoInDistribution` form. -/
theorem thm_clt_estMain_tendstoInDistribution {s r : ℕ} (hr : 2 ≤ r)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s))
    (hpos : 0 < asympVarMain r f)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (k : ℕ) (η : StratSample s 0 (k + 1)) ↦
        (estMain r (k + 1) f η - cubeIntegral f) /
          Real.sqrt (variance (estMain r (k + 1) f) (stratMeasure s 0 (k + 1))))
      atTop Z (fun k ↦ stratMeasure s 0 (k + 1)) P' :=
  have hf_int : IntegrableOn f (QMC.unitCube s) :=
    hf.continuousOn.integrableOn_compact isCompact_unitCube
  tendstoInDistribution_of_probMeasure_tendsto _
    (fun k ↦ ((aemeasurable_of_residual (Nat.succ_pos k) (estMain r (k + 1) f)
      (mainCellResidual r (k + 1) f) (cubeIntegral f)
      (estMain_sub_cubeIntegral_eq_sum (Nat.succ_pos k) hf_int)
      (fun _ hc ↦ continuousOn_mainCellResidual (Nat.succ_pos k) hc hf.continuousOn)).sub_const
      _).div_const _)
    (thm_clt_estMain hr hf hpos) hZ

/-- **Theorem 2 (`thm:clt`) for `estTilde`** (`paper.tex:1146-1163`): if
$f \in \mathcal{C}^r([0,1]^s)$ with $r \ge 2$, block-localized numerical derivatives
(`numDerivStencil_block_invariant`), and $\widetilde{\sigma}^2_{f,r} > 0$, then
$(\widetilde{\mathcal{I}}_{r,k}(f) - \mathcal{I}(f)) /
\sqrt{\mathrm{Var}(\widetilde{\mathcal{I}}_{r,k}(f))} \Rightarrow \mathcal{N}(0, 1)$. -/
theorem thm_clt_estTilde {s r : ℕ} (hr : 2 ≤ r) {f : (Fin s → ℝ) → ℝ}
    (hf : ContDiffOn ℝ r f (QMC.unitCube s)) (hpos : 0 < asympVarTilde r f) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun k : ℕ ↦
        (⟨(stratMeasure s 0 (k + 1)).map
          (fun η ↦ (estTilde r (k + 1) f η - cubeIntegral f) /
            Real.sqrt (variance (estTilde r (k + 1) f) (stratMeasure s 0 (k + 1)))),
          inferInstance⟩ : ProbabilityMeasure ℝ))
      atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; rw [asympVarTilde_eq_zero_of_dim_zero (by omega : 1 ≤ r) f] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨v, hv, hvar⟩ := thm_clt_lower_of_var_tendsto hr hs hpos
    (fun k ↦ variance_nonneg _ _) (lemma_var_estTilde hr hf)
  exact lemma_CLT_estTilde (by omega : 1 ≤ r) hf hv hvar

/-- **Theorem 2 (`thm:clt`) for `estTilde`** in `TendstoInDistribution` form. -/
theorem thm_clt_estTilde_tendstoInDistribution {s r : ℕ} (hr : 2 ≤ r)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiffOn ℝ r f (QMC.unitCube s))
    (hpos : 0 < asympVarTilde r f)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (k : ℕ) (η : StratSample s 0 (k + 1)) ↦
        (estTilde r (k + 1) f η - cubeIntegral f) /
          Real.sqrt (variance (estTilde r (k + 1) f) (stratMeasure s 0 (k + 1))))
      atTop Z (fun k ↦ stratMeasure s 0 (k + 1)) P' :=
  have hf_int : IntegrableOn f (QMC.unitCube s) :=
    hf.continuousOn.integrableOn_compact isCompact_unitCube
  tendstoInDistribution_of_probMeasure_tendsto _
    (fun k ↦ ((aemeasurable_of_residual (Nat.succ_pos k) (estTilde r (k + 1) f)
      (tildeCellResidual r (k + 1) f) (cubeIntegral f)
      (estTilde_sub_cubeIntegral_eq_sum (Nat.succ_pos k) hf_int)
      (fun _ hc ↦ continuousOn_tildeCellResidual (Nat.succ_pos k) hc hf.continuousOn)).sub_const
      _).div_const _)
    (thm_clt_estTilde hr hf hpos) hZ

end TheoremCLT

end Papers.arxiv_2210_01554
