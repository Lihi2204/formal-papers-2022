module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cai, Zhuoran Yang, Zhaoran Wang,
   "Reinforcement Learning from Partial Observation: Linear Function Approximation with Provable
   Sample Efficiency", arXiv:2204.09787 (v1), https://arxiv.org/abs/2204.09787. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09787.LinearKernel

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Fintype.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Verification of Assumption 2.1 for Linear Kernel POMDPs

This module verifies the linear function approximation assumption (`HasLinearApprox`,
Assumption 2.1) for any `LinearKernelPOMDP` with finite action space (`appendix.tex` §A.1,
Lemma A.3), constructing explicit state and observation-triple basis densities with
dimensions $d_{\rm s} \le d_u (d_v + 1)$ and $d_{\rm o} = d_q^3$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_09787.LinearKernelPOMDP.stateBasisDim`,
  `Papers.arxiv_2204_09787.LinearKernelPOMDP.stateBasis`: explicit state basis of size
  `du * (dv + 1)` at most, normalized from active products $[u]_i [v]_j$ and $[u]_i$.
* `Papers.arxiv_2204_09787.LinearKernelPOMDP.obsBasisDim`,
  `Papers.arxiv_2204_09787.LinearKernelPOMDP.obsBasis`: explicit observation-triple product
  basis of size `dq ^ 3`.
* `Papers.arxiv_2204_09787.LinearKernelPOMDP.backward_ae_mem_hull`,
  `Papers.arxiv_2204_09787.LinearKernelPOMDP.backward_mem_hull_stateBasis`:
  $\mu_{\mathcal{S}}$-almost-everywhere backward hull membership.
* `Papers.arxiv_2204_09787.LinearKernelPOMDP.hasLinearApprox`,
  `Papers.arxiv_2204_09787.LinearKernelPOMDP.asmp1_ver`: unconditional `HasLinearApprox`
  witness and dimension bounds.

## Source correspondence

* `appendix.tex` §A.1 (Lemma A.3).

## Formalization notes

* `backward_ae_mem_hull`, `backward_mem_hull_stateBasis`, and `asmp1_ver` establish
  $\mathcal{F}'_{\rm s} \subset \mathrm{conh}(\psi)$ up to $\mu_{\mathcal{S}}$-null sets
  (`f =ᵐ[M.μS] g`), matching $L^1(\mu_{\mathcal{S}})$ densities unconditionally on arbitrary
  measurable state spaces.
-/

public section

noncomputable section

open MeasureTheory Filter Finset Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2204_09787

open scoped EpisodicPOMDP

/-! ### Verification of Assumption 2.1 (Lemma A.3) -/

namespace LinearKernelPOMDP

section Asmp1Verification

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (LK : LinearKernelPOMDP S O A Θ)

private lemma integrable_mul_of_nonneg_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f b : X → ℝ} (hf : Integrable f μ) (hb_meas : AEStronglyMeasurable b μ)
    (hb_nn : ∀ x, 0 ≤ b x) {C : ℝ} (hb_le : ∀ x, b x ≤ C) :
    Integrable (fun x ↦ f x * b x) μ := by
  refine (hf.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hb_meas)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_nn x), Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb_le x) (abs_nonneg _)

private lemma mem_convexHull_range_of_sum_smul {X ι : Type*} [Fintype ι]
    (f : ι → X → ℝ) (w : ι → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    (fun x ↦ ∑ i, w i * f i x) ∈ convexHull ℝ (Set.range f) := by
  have heq : (fun x ↦ ∑ i, w i * f i x) = ∑ i, w i • f i := by
    ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact (convex_convexHull ℝ (Set.range f)).sum_mem (fun i _ ↦ hw_nn i) hw_sum
    (fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩)

private lemma mem_convexHull_range_exists_weights {X ι : Type*} [Fintype ι]
    {f : ι → X → ℝ} {g : X → ℝ} (hg : g ∈ convexHull ℝ (Set.range f)) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∀ x, g x = ∑ i, w i * f i x := by
  classical
  rw [mem_convexHull_iff_exists_fintype] at hg
  obtain ⟨κ, _, w, z, hw_nn, hw_sum, hz_mem, hz_eq⟩ := hg
  choose idx hidx using hz_mem
  refine ⟨fun i ↦ ∑ k : κ, if idx k = i then w k else 0, ?_, ?_, ?_⟩
  · exact fun i ↦ Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hw_nn k; exact le_rfl]
  · calc ∑ i : ι, ∑ k : κ, (if idx k = i then w k else 0)
        = ∑ k : κ, ∑ i : ι, (if idx k = i then w k else 0) := Finset.sum_comm
      _ = ∑ k : κ, w k := Finset.sum_congr rfl fun k _ ↦ by simp
      _ = 1 := hw_sum
  · intro x
    have hx := congrFun hz_eq.symm x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx
    rw [hx]
    calc ∑ k : κ, w k * z k x
        = ∑ k : κ, w k * f (idx k) x := Finset.sum_congr rfl fun k _ ↦ by rw [hidx k]
      _ = ∑ k : κ, ∑ i : ι, (if idx k = i then w k else 0) * f i x :=
          Finset.sum_congr rfl fun k _ ↦ by simp
      _ = ∑ i : ι, ∑ k : κ, (if idx k = i then w k else 0) * f i x := Finset.sum_comm
      _ = ∑ i : ι, (∑ k : κ, if idx k = i then w k else 0) * f i x :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm

/-- Every deterministic state marginal density $p_{\theta, \pi}(\mathbf{s}_h = \cdot)$ lies in
$\mathrm{conh}(u)$. -/
lemma stateMarginalDet_eq_sum [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (h : ℕ) :
    ∃ w : Fin LK.du → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∀ s, LK.M.stateMarginalDet θ π h s = ∑ i, w i * LK.u i s := by
  classical
  let _ := Fintype.ofFinite A
  cases h with
  | zero =>
    obtain ⟨w, hw_nn, hw_sum, hweq⟩ := mem_convexHull_range_exists_weights LK.init_mem_hull
    exact ⟨w, hw_nn, hw_sum, fun s ↦ by rw [LK.M.stateMarginalDet_zero]; exact hweq s⟩
  | succ n =>
    cases n with
    | zero =>
      obtain ⟨w, hw_nn, hw_sum, hweq⟩ := mem_convexHull_range_exists_weights LK.init_mem_hull
      exact ⟨w, hw_nn, hw_sum, fun s ↦ by rw [LK.M.stateMarginalDet_one]; exact hweq s⟩
    | succ m =>
      let ν := trajRefMeasure LK.M.μS LK.M.μO (m + 1)
      let p := LK.M.trajJointDensity θ π (h := m + 1)
      have hp_eq : p = LK.M.trajJointDensityDo θ π (fun _ ↦ none) :=
        funext (LK.M.trajJointDensity_def θ π)
      have hp_meas : Measurable p := by
        rw [hp_eq]; exact LK.M.measurable_trajJointDensityDo θ π _ _
      have hp_nn : ∀ τs, 0 ≤ p τs := fun τs ↦ by
        rw [hp_eq]; exact LK.M.trajJointDensityDo_nonneg θ π _ τs
      have hp_lint : ∫⁻ τs, ENNReal.ofReal (p τs) ∂ν = 1 := by
        rw [hp_eq]; exact LK.M.lintegral_trajJointDensityDo θ π _ _
      have hp_int : Integrable p ν := by
        refine ⟨hp_meas.aestronglyMeasurable, ?_⟩
        change (∫⁻ τs, ‖p τs‖ₑ ∂ν) < ⊤
        have heq : (fun τs ↦ ‖p τs‖ₑ) = fun τs ↦ ENNReal.ofReal (p τs) :=
          funext fun τs ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hp_nn τs)]
        rw [heq, hp_lint]
        exact ENNReal.one_lt_top
      have hp_integral_one : ∫ τs, p τs ∂ν = 1 := by
        have hof := ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nn)
        rwa [hp_lint, ENNReal.ofReal_eq_one] at hof
      let row (i : Fin LK.du) (τs : Traj S O (m + 1)) : ℝ :=
        ∑ j, LK.Mmat θ (m + 1) (π.act (m + 1) τs.toObsHist) i j * LK.v j τs.lastState
      have hrow_meas : ∀ i, Measurable (row i) := fun i ↦ by
        have heq : row i = fun τs ↦ ∑ a : A, if π.act (m + 1) τs.toObsHist = a then
            ∑ j, LK.Mmat θ (m + 1) a i j * LK.v j τs.lastState else 0 := by ext τs; simp [row]
        rw [heq]
        refine Finset.measurable_sum Finset.univ fun a _ ↦ Measurable.ite
          (((π.measurable_act (m + 1)).comp (measurable_traj_toObsHist (m + 1)))
            (measurableSet_singleton a))
          (Finset.measurable_sum Finset.univ fun j _ ↦
            ((LK.measurable_v j).comp (measurable_traj_lastState m)).const_mul _)
          measurable_const
      have hrow_nn : ∀ i τs, 0 ≤ row i τs := fun i τs ↦
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (LK.Mmat_nonneg _ _ _ _ _) (LK.v_nonneg _ _)
      have hf_int : ∀ i, Integrable (fun τs ↦ p τs * row i τs) ν := fun i ↦
        integrable_mul_of_nonneg_le hp_int (hrow_meas i).aestronglyMeasurable
          (hrow_nn i) (fun τs ↦ LK.sum_Mmat_mul_v_le_one θ (m + 1) _ _ i)
      refine ⟨fun i ↦ ∫ τs, p τs * row i τs ∂ν,
        fun i ↦ integral_nonneg fun τs ↦ mul_nonneg (hp_nn τs) (hrow_nn i τs), ?_, ?_⟩
      · calc ∑ i, ∫ τs, p τs * row i τs ∂ν
            = ∫ τs, ∑ i, p τs * row i τs ∂ν :=
              (integral_finsetSum Finset.univ fun i _ ↦ hf_int i).symm
          _ = ∫ τs, p τs ∂ν := integral_congr_ae (ae_of_all _ fun τs ↦ by
              dsimp only; rw [← Finset.mul_sum, LK.sum_Mmat_mul_v_eq_one, mul_one])
          _ = 1 := hp_integral_one
      · intro s'
        rw [LK.M.stateMarginalDet_succ_succ]
        have hfun : (fun τs : Traj S O (m + 1) ↦ p τs * LK.M.transDensity θ (m + 1) s'
            τs.lastState (π.act (m + 1) τs.toObsHist)) =
            fun τs ↦ ∑ i, LK.u i s' * (p τs * row i τs) := by
          ext τs; rw [LK.trans_eq]
          have hinner : (∑ i, ∑ j, LK.u i s' * (LK.Mmat θ (m + 1)
              (π.act (m + 1) τs.toObsHist) i j * LK.v j τs.lastState)) =
              ∑ i, LK.u i s' * row i τs :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
          rw [hinner, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        change ∫ τs, p τs * LK.M.transDensity θ (m + 1) s' τs.lastState
            (π.act (m + 1) τs.toObsHist) ∂ν = _
        rw [hfun, integral_finsetSum Finset.univ fun i _ ↦ (hf_int i).const_mul _]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, mul_comm]

private lemma integrable_u_mul_emitDensity (θ : Θ) (h : ℕ) (o : O) (i : Fin LK.du) :
    Integrable (fun s' ↦ LK.u i s' * LK.M.emitDensity θ (h + 1) o s') LK.M.μS :=
  LK.integrable_mul_emitDensity (LK.integrable_u i) θ (h + 1) o

private lemma stateNextObs_integral_eq (θ : Θ) (h : ℕ) (a : A) (o : O) (s : S) :
    ∫ s', LK.M.transDensity θ h s' s a * LK.M.emitDensity θ (h + 1) o s' ∂LK.M.μS =
      ∑ j, (∑ i₂, LK.Mmat θ h a i₂ j *
        ∫ s', LK.u i₂ s' * LK.M.emitDensity θ (h + 1) o s' ∂LK.M.μS) * LK.v j s := by
  have hker : (fun s' ↦ LK.M.transDensity θ h s' s a * LK.M.emitDensity θ (h + 1) o s') =
      fun s' ↦ ∑ i₂, ∑ j, (LK.Mmat θ h a i₂ j * LK.v j s) *
        (LK.u i₂ s' * LK.M.emitDensity θ (h + 1) o s') := by
    ext s'; rw [LK.trans_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_ij : ∀ i₂ j, Integrable (fun s' ↦ (LK.Mmat θ h a i₂ j * LK.v j s) *
      (LK.u i₂ s' * LK.M.emitDensity θ (h + 1) o s')) LK.M.μS := fun i₂ j ↦
    (LK.integrable_u_mul_emitDensity θ h o i₂).const_mul _
  rw [hker, integral_finsetSum Finset.univ fun i₂ _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i₂ j]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij _ j, integral_const_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i₂ _ ↦ by ring

private lemma summable_pmf_toReal {α : Type*} (p : PMF α) : Summable (fun x ↦ (p x).toReal) :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

private lemma tsum_pmf_toReal {α : Type*} (p : PMF α) : ∑' x, (p x).toReal = 1 := by
  have hne : ∀ x, p x ≠ ∞ := fun x ↦ ne_top_of_tsum_ne_top p.tsum_coe_ne_top x
  rw [← ENNReal.tsum_toReal_eq hne, p.tsum_coe, ENNReal.toReal_one]

private lemma condStateFutureMix_repr [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (πbar : MixingPolicy O A) (h : ℕ) (o : O) (a : A) :
    LK.M.condStateFutureMix θ πbar h o a = LK.M.initDensity ∨
      ∃ β : Fin LK.du → Fin LK.dv → ℝ,
        (∀ i j, 0 ≤ β i j) ∧
        (∀ i j, 0 < β i j → Integrable (fun s ↦ LK.u i s * LK.v j s) LK.M.μS) ∧
        (∑ i, ∑ j, β i j * ∫ s, LK.u i s * LK.v j s ∂LK.M.μS = 1) ∧
        ∀ s, LK.M.condStateFutureMix θ πbar h o a s =
          ∑ i, ∑ j, β i j * (LK.u i s * LK.v j s) := by
  let c : Fin LK.dv → ℝ := fun j ↦
    ∑ i₂, LK.Mmat θ h a i₂ j * ∫ s', LK.u i₂ s' * LK.M.emitDensity θ (h + 1) o s' ∂LK.M.μS
  have hc_nn : ∀ j, 0 ≤ c j := fun j ↦ Finset.sum_nonneg fun i₂ _ ↦
    mul_nonneg (LK.Mmat_nonneg _ _ _ _ _)
      (integral_nonneg fun s' ↦ mul_nonneg (LK.u_nonneg _ _) (LK.M.emit_nonneg _ _ _ _))
  have hc_int : ∀ j, 0 < c j → ∀ i, Integrable (fun s ↦ LK.u i s * LK.v j s) LK.M.μS := by
    intro j hj i; by_contra hnot
    have hzero : c j = 0 := Finset.sum_eq_zero fun i₂ _ ↦ by
      by_cases hm : LK.Mmat θ h a i₂ j = 0
      · simp [hm]
      · exact absurd (LK.integrable_u_mul_v_of_Mmat_pos
          (lt_of_le_of_ne (LK.Mmat_nonneg θ h a i₂ j) (Ne.symm hm)) i) hnot
    linarith
  let w : DetPolicy O A → Fin LK.du → ℝ := fun π ↦ (LK.stateMarginalDet_eq_sum θ π h).choose
  have hw_nn : ∀ π i, 0 ≤ w π i := fun π ↦ (LK.stateMarginalDet_eq_sum θ π h).choose_spec.1
  have hw_sum : ∀ π, ∑ i, w π i = 1 := fun π ↦ (LK.stateMarginalDet_eq_sum θ π h).choose_spec.2.1
  have hw_summable : ∀ i, Summable (fun π ↦ (πbar π).toReal * w π i) := fun i ↦
    Summable.of_nonneg_of_le (fun π ↦ mul_nonneg ENNReal.toReal_nonneg (hw_nn π i))
      (fun π ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
        ((Finset.single_le_sum (fun i' _ ↦ hw_nn π i') (Finset.mem_univ i)).trans (hw_sum π).le))
      (summable_pmf_toReal πbar)
  let W : Fin LK.du → ℝ := fun i ↦ ∑' π, (πbar π).toReal * w π i
  let α : Fin LK.du → Fin LK.dv → ℝ := fun i j ↦ W i * c j
  have hα_nn : ∀ i j, 0 ≤ α i j := fun i j ↦ mul_nonneg
    (tsum_nonneg fun π ↦ mul_nonneg ENNReal.toReal_nonneg (hw_nn π i)) (hc_nn j)
  have hnum_eq : ∀ s, (∑' π : DetPolicy O A, (πbar π).toReal *
      LK.M.stateNextObsDoDet θ π h a s o) = ∑ i, ∑ j, α i j * (LK.u i s * LK.v j s) := by
    intro s
    have hterm : ∀ π : DetPolicy O A, (πbar π).toReal * LK.M.stateNextObsDoDet θ π h a s o =
        ∑ i, ∑ j, ((πbar π).toReal * w π i) * (c j * (LK.u i s * LK.v j s)) := fun π ↦ by
      rw [LK.M.stateNextObsDoDet_apply, (LK.stateMarginalDet_eq_sum θ π h).choose_spec.2.2 s,
        LK.stateNextObs_integral_eq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum (s := Finset.univ) fun i _ ↦
      summable_sum fun j _ ↦ (hw_summable i).mul_right _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Summable.tsum_finsetSum (s := Finset.univ) fun j _ ↦ (hw_summable i).mul_right _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tsum_mul_right]; change W i * (c j * (LK.u i s * LK.v j s)) = _; ring
  have hα_int : ∀ i j, Integrable (fun s ↦ α i j * (LK.u i s * LK.v j s)) LK.M.μS := by
    intro i j; by_cases hc0 : c j = 0
    · simp [α, hc0]
    · exact (hc_int j (lt_of_le_of_ne (hc_nn j) (Ne.symm hc0)) i).const_mul _
  let den := ∫ s', ∑' π : DetPolicy O A,
    (πbar π).toReal * LK.M.stateNextObsDoDet θ π h a s' o ∂LK.M.μS
  have hden_eq : den = ∑ i, ∑ j, α i j * ∫ s', LK.u i s' * LK.v j s' ∂LK.M.μS := by
    change (∫ s', ∑' π : DetPolicy O A,
      (πbar π).toReal * LK.M.stateNextObsDoDet θ π h a s' o ∂LK.M.μS) = _
    simp_rw [hnum_eq]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hα_int i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hα_int i j]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  by_cases hden0 : den = 0
  · left; ext s; rw [LK.M.condStateFutureMix_def]
    change (if den = 0 then LK.M.initDensity s else _) = _; simp [hden0]
  · right
    have hden_nn : 0 ≤ den := by
      rw [hden_eq]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hα_nn i j) (integral_nonneg fun s' ↦
          mul_nonneg (LK.u_nonneg i s') (LK.v_nonneg j s'))
    have hden_pos : 0 < den := lt_of_le_of_ne hden_nn (Ne.symm hden0)
    refine ⟨fun i j ↦ α i j / den, fun i j ↦ div_nonneg (hα_nn i j) hden_pos.le, ?_, ?_, ?_⟩
    · intro i j hij
      have hα_pos : 0 < α i j := by
        by_contra hle; push Not at hle; simp [le_antisymm hle (hα_nn i j)] at hij
      have hcpos : 0 < c j := by
        by_contra hle; push Not at hle; simp [α, le_antisymm hle (hc_nn j)] at hα_pos
      exact hc_int j hcpos i
    · calc ∑ i, ∑ j, (α i j / den) * ∫ s, LK.u i s * LK.v j s ∂LK.M.μS
          = (∑ i, ∑ j, α i j * ∫ s, LK.u i s * LK.v j s ∂LK.M.μS) / den := by
            simp_rw [← mul_div_right_comm, ← Finset.sum_div]
        _ = den / den := by rw [← hden_eq]
        _ = 1 := div_self hden0
    · intro s; rw [LK.M.condStateFutureMix_def]
      change (if den = 0 then LK.M.initDensity s else
        (∑' π : DetPolicy O A, (πbar π).toReal * LK.M.stateNextObsDoDet θ π h a s o) / den) = _
      rw [ite_eq_right_iff.mpr (fun he ↦ absurd he hden0), hnum_eq s, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by ring

private def activeStatePairs : Finset (Fin LK.du × Fin LK.dv) :=
  Finset.univ.filter fun p ↦ 0 < ∫ s, LK.u p.1 s * LK.v p.2 s ∂LK.M.μS

/-- Dimension $d_{\rm s} \le d_u (d_v + 1)$ of the state basis built from normalized positive-mass
products $[u]_i [v]_j$ together with $[u]_i$. -/
def stateBasisDim : ℕ :=
  (LK.activeStatePairs).card + LK.du

lemma stateBasisDim_pos : 0 < LK.stateBasisDim :=
  Nat.add_pos_right _ LK.du_pos

lemma stateBasisDim_le : LK.stateBasisDim ≤ LK.du * (LK.dv + 1) := by
  have hcard : LK.activeStatePairs.card ≤ (Finset.univ : Finset (Fin LK.du × Fin LK.dv)).card :=
    Finset.card_filter_le _ _
  have hprod : (Finset.univ : Finset (Fin LK.du × Fin LK.dv)).card = LK.du * LK.dv := by simp
  have hle : LK.activeStatePairs.card + LK.du ≤ LK.du * LK.dv + LK.du := by omega
  simpa [stateBasisDim, mul_add, mul_one] using hle

private def stateBasisEquiv :
    Fin LK.stateBasisDim ≃ Fin LK.activeStatePairs.card ⊕ Fin LK.du :=
  finSumFinEquiv.symm

private def activePairEquiv :
    {p : Fin LK.du × Fin LK.dv // p ∈ LK.activeStatePairs} ≃ Fin LK.activeStatePairs.card :=
  Fintype.equivFinOfCardEq (by simp)

private lemma activePairEquiv_pos (m : Fin LK.activeStatePairs.card) :
    0 < ∫ s', LK.u (LK.activePairEquiv.symm m).1.1 s' *
      LK.v (LK.activePairEquiv.symm m).1.2 s' ∂LK.M.μS :=
  (Finset.mem_filter.mp (LK.activePairEquiv.symm m).2).2

/-- State basis distributions $\{\psi_k\}_{k=1}^{d_{\rm s}} \subset \Delta(\mathcal{S})$
consisting of normalized positive-integral products $[u]_i [v]_j$ and $[u]_i$. -/
def stateBasis (k : Fin LK.stateBasisDim) : S → ℝ :=
  match LK.stateBasisEquiv k with
  | Sum.inl m =>
    let p := ((LK.activePairEquiv).symm m).1
    fun s ↦ (∫ s', LK.u p.1 s' * LK.v p.2 s' ∂LK.M.μS)⁻¹ * (LK.u p.1 s * LK.v p.2 s)
  | Sum.inr i => LK.u i

lemma measurable_stateBasis (k : Fin LK.stateBasisDim) : Measurable (LK.stateBasis k) := by
  dsimp [stateBasis]
  cases LK.stateBasisEquiv k with
  | inl m => exact ((LK.measurable_u _).mul (LK.measurable_v _)).const_mul _
  | inr i => exact LK.measurable_u i

lemma stateBasis_nonneg (k : Fin LK.stateBasisDim) (s : S) : 0 ≤ LK.stateBasis k s := by
  dsimp [stateBasis]
  cases h : LK.stateBasisEquiv k with
  | inl m =>
    exact mul_nonneg (inv_nonneg.mpr (LK.activePairEquiv_pos m).le)
      (mul_nonneg (LK.u_nonneg _ s) (LK.v_nonneg _ s))
  | inr i => exact LK.u_nonneg i s

lemma stateBasis_integral (k : Fin LK.stateBasisDim) :
    ∫ s, LK.stateBasis k s ∂LK.M.μS = 1 := by
  dsimp [stateBasis]
  cases h : LK.stateBasisEquiv k with
  | inl m => rw [integral_const_mul, inv_mul_cancel₀ (LK.activePairEquiv_pos m).ne']
  | inr i => exact LK.u_integral i

private lemma u_mem_convexHull_stateBasis (i : Fin LK.du) :
    LK.u i ∈ convexHull ℝ (Set.range LK.stateBasis) := by
  have heq : LK.u i = LK.stateBasis (LK.stateBasisEquiv.symm (Sum.inr i)) := by
    ext s; simp [stateBasis]
  rw [heq]; exact subset_convexHull ℝ _ ⟨_, rfl⟩

lemma forward_mem_hull_stateBasis :
    LK.M.forwardStateDensitySet ⊆ convexHull ℝ (Set.range LK.stateBasis) := by
  rw [LK.M.forwardStateDensitySet_def]
  have hu_sub : Set.range LK.u ⊆ convexHull ℝ (Set.range LK.stateBasis) := by
    rintro _ ⟨i, rfl⟩; exact LK.u_mem_convexHull_stateBasis i
  rintro f (rfl | ⟨h, θ, s, a, _, _, rfl⟩)
  · exact convexHull_min hu_sub (convex_convexHull ℝ _) LK.init_mem_hull
  · have htrans : (fun s' ↦ LK.M.transDensity θ h s' s a) =
        fun s' ↦ ∑ i, (∑ j, LK.Mmat θ h a i j * LK.v j s) * LK.u i s' := by
      ext s'; rw [LK.trans_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [htrans]
    exact convexHull_min hu_sub (convex_convexHull ℝ _)
      (mem_convexHull_range_of_sum_smul LK.u
        (fun i ↦ ∑ j, LK.Mmat θ h a i j * LK.v j s)
        (fun i ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (LK.Mmat_nonneg θ h a i j) (LK.v_nonneg j s))
        (LK.sum_Mmat_mul_v_eq_one θ h a s))

private lemma backward_active_weights {β : Fin LK.du → Fin LK.dv → ℝ}
    (hβ_nn : ∀ i j, 0 ≤ β i j)
    (hβ_sum : ∑ i, ∑ j, β i j * ∫ s, LK.u i s * LK.v j s ∂LK.M.μS = 1) :
    ∃ wFull : Fin LK.stateBasisDim → ℝ,
      (∀ k, 0 ≤ wFull k) ∧ (∑ k, wFull k = 1) ∧
      ∀ s, ∑ k, wFull k * LK.stateBasis k s =
        ∑ p ∈ LK.activeStatePairs, β p.1 p.2 * (LK.u p.1 s * LK.v p.2 s) := by
  let wPair : Fin LK.activeStatePairs.card → ℝ := fun m ↦
    let p := (LK.activePairEquiv.symm m).1
    β p.1 p.2 * ∫ s, LK.u p.1 s * LK.v p.2 s ∂LK.M.μS
  let wFull : Fin LK.stateBasisDim → ℝ := fun k ↦
    match LK.stateBasisEquiv k with | Sum.inl m => wPair m | Sum.inr _ => 0
  refine ⟨wFull, ?_, ?_, ?_⟩
  · intro k; dsimp [wFull]; cases LK.stateBasisEquiv k with
    | inl m =>
      exact mul_nonneg (hβ_nn _ _)
        (integral_nonneg fun s ↦ mul_nonneg (LK.u_nonneg _ s) (LK.v_nonneg _ s))
    | inr _ => exact le_rfl
  · rw [← Equiv.sum_comp LK.stateBasisEquiv.symm]
    simp only [wFull, Equiv.apply_symm_apply, Fintype.sum_sum_type, Finset.sum_const_zero,
      add_zero]
    rw [← Equiv.sum_comp LK.activePairEquiv]
    simp only [wPair, Equiv.symm_apply_apply, Finset.sum_coe_sort LK.activeStatePairs
      (fun p ↦ β p.1 p.2 * ∫ s, LK.u p.1 s * LK.v p.2 s ∂LK.M.μS)]
    rw [← Fintype.sum_prod_type'] at hβ_sum
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun p : Fin LK.du × Fin LK.dv ↦ 0 < ∫ s, LK.u p.1 s * LK.v p.2 s ∂LK.M.μS)
      (f := fun p ↦ β p.1 p.2 * ∫ s, LK.u p.1 s * LK.v p.2 s ∂LK.M.μS)] at hβ_sum
    have hzero : ∑ p ∈ Finset.univ.filter
        (fun p : Fin LK.du × Fin LK.dv ↦ ¬ 0 < ∫ s, LK.u p.1 s * LK.v p.2 s ∂LK.M.μS),
        β p.1 p.2 * ∫ s, LK.u p.1 s * LK.v p.2 s ∂LK.M.μS = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        rw [Finset.mem_filter] at hp
        have h0 : ∫ s, LK.u p.1 s * LK.v p.2 s ∂LK.M.μS = 0 := le_antisymm (not_lt.mp hp.2)
          (integral_nonneg fun s ↦ mul_nonneg (LK.u_nonneg p.1 s) (LK.v_nonneg p.2 s))
        simp [h0]
    rw [hzero, add_zero] at hβ_sum
    exact hβ_sum
  · intro s
    rw [← Equiv.sum_comp LK.stateBasisEquiv.symm]
    simp only [wFull, stateBasis, Equiv.apply_symm_apply, Fintype.sum_sum_type, zero_mul,
      Finset.sum_const_zero, add_zero]
    have h2 : ∑ m : Fin LK.activeStatePairs.card, wPair m *
          ((∫ s', LK.u (LK.activePairEquiv.symm m).1.1 s' *
            LK.v (LK.activePairEquiv.symm m).1.2 s' ∂LK.M.μS)⁻¹ *
            (LK.u (LK.activePairEquiv.symm m).1.1 s *
              LK.v (LK.activePairEquiv.symm m).1.2 s)) =
        ∑ m : Fin LK.activeStatePairs.card,
          β (LK.activePairEquiv.symm m).1.1 (LK.activePairEquiv.symm m).1.2 *
            (LK.u (LK.activePairEquiv.symm m).1.1 s *
              LK.v (LK.activePairEquiv.symm m).1.2 s) :=
      Finset.sum_congr rfl fun m _ ↦ by
        dsimp [wPair]
        rw [mul_assoc, ← mul_assoc (∫ s', _ ∂LK.M.μS),
          mul_inv_cancel₀ (LK.activePairEquiv_pos m).ne', one_mul]
    rw [h2, ← Equiv.sum_comp LK.activePairEquiv]
    simp only [Equiv.symm_apply_apply]
    exact Finset.sum_coe_sort LK.activeStatePairs (fun p ↦ β p.1 p.2 * (LK.u p.1 s * LK.v p.2 s))

/-- Every backward conditional state density $f \in \mathcal{F}'_{\rm s}$ agrees
$\mu_{\mathcal{S}}$-almost everywhere with an element of $\mathrm{conh}(\psi)$, without
additional null-set assumptions. -/
theorem backward_ae_mem_hull [Finite A] [MeasurableSingletonClass A]
    {f : S → ℝ} (hf : f ∈ LK.M.backwardStateDensitySet) :
    ∃ g ∈ convexHull ℝ (Set.range LK.stateBasis), f =ᵐ[LK.M.μS] g := by
  rw [LK.M.backwardStateDensitySet_def] at hf
  obtain ⟨h, θ, o, a, πbar, _, _, rfl⟩ := hf
  have hu_sub : Set.range LK.u ⊆ convexHull ℝ (Set.range LK.stateBasis) := by
    rintro _ ⟨i, rfl⟩; exact LK.u_mem_convexHull_stateBasis i
  rcases LK.condStateFutureMix_repr θ πbar h o a with hinit | ⟨β, hβ_nn, hβ_int, hβ_sum, hβ_eq⟩
  · exact ⟨LK.M.initDensity, convexHull_min hu_sub (convex_convexHull ℝ _) LK.init_mem_hull,
      by rw [hinit]⟩
  · obtain ⟨wFull, hw_nn, hw_sum, hact⟩ := LK.backward_active_weights hβ_nn hβ_sum
    refine ⟨fun s ↦ ∑ k, wFull k * LK.stateBasis k s,
      mem_convexHull_range_of_sum_smul LK.stateBasis wFull hw_nn hw_sum, ?_⟩
    have hae_pair : ∀ p : Fin LK.du × Fin LK.dv,
        0 < β p.1 p.2 → ¬ 0 < ∫ s, LK.u p.1 s * LK.v p.2 s ∂LK.M.μS →
        (fun s ↦ LK.u p.1 s * LK.v p.2 s) =ᵐ[LK.M.μS] 0 := fun p hpβ hpI ↦
      (integral_eq_zero_iff_of_nonneg
        (fun s ↦ mul_nonneg (LK.u_nonneg p.1 s) (LK.v_nonneg p.2 s))
        (hβ_int p.1 p.2 hpβ)).mp (le_antisymm (not_lt.mp hpI)
          (integral_nonneg fun s ↦ mul_nonneg (LK.u_nonneg p.1 s) (LK.v_nonneg p.2 s)))
    have hall : ∀ᵐ s ∂LK.M.μS, ∀ p : Fin LK.du × Fin LK.dv,
        β p.1 p.2 = 0 ∨ 0 < ∫ s', LK.u p.1 s' * LK.v p.2 s' ∂LK.M.μS ∨
          LK.u p.1 s * LK.v p.2 s = 0 := by
      rw [ae_all_iff]; intro p
      by_cases hpβ : 0 < β p.1 p.2
      · by_cases hpI : 0 < ∫ s', LK.u p.1 s' * LK.v p.2 s' ∂LK.M.μS
        · exact ae_of_all _ fun _ ↦ Or.inr (Or.inl hpI)
        · filter_upwards [hae_pair p hpβ hpI] with s hs; exact Or.inr (Or.inr hs)
      · exact ae_of_all _ fun _ ↦ Or.inl (le_antisymm (not_lt.mp hpβ) (hβ_nn p.1 p.2))
    filter_upwards [hall] with s hs
    rw [hβ_eq s, hact s, ← Fintype.sum_prod_type',
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin LK.du × Fin LK.dv ↦ 0 < ∫ s', LK.u p.1 s' * LK.v p.2 s' ∂LK.M.μS)]
    have hrest : ∑ p ∈ Finset.univ.filter
        (fun p : Fin LK.du × Fin LK.dv ↦ ¬ 0 < ∫ s', LK.u p.1 s' * LK.v p.2 s' ∂LK.M.μS),
        β p.1 p.2 * (LK.u p.1 s * LK.v p.2 s) = 0 := Finset.sum_eq_zero fun p hp ↦ by
      rw [Finset.mem_filter] at hp
      rcases hs p with h0 | hpos | h0
      · simp [h0]
      · exact absurd hpos hp.2
      · simp [h0]
    rw [hrest, add_zero]; rfl

lemma backward_mem_hull_stateBasis [Finite A] [MeasurableSingletonClass A] :
    ∀ f ∈ LK.M.backwardStateDensitySet,
      ∃ g ∈ convexHull ℝ (Set.range LK.stateBasis), f =ᵐ[LK.M.μS] g :=
  fun _ hf ↦ LK.backward_ae_mem_hull hf

/-- Observation-triple basis dimension $d_{\rm o} = d_q^3$. -/
def obsBasisDim : ℕ := LK.dq ^ 3

theorem obsBasisDim_def : LK.obsBasisDim = LK.dq ^ 3 := by rfl

lemma obsBasisDim_pos : 0 < LK.obsBasisDim := pow_pos LK.dq_pos 3

private def obsTripleEquiv :
    Fin LK.dq × Fin LK.dq × Fin LK.dq ≃ Fin LK.obsBasisDim :=
  Fintype.equivFinOfCardEq (by simp [obsBasisDim, pow_succ, mul_assoc])

/-- Observation-triple basis distributions
$\{\phi_{i, j, \ell}(o_1, o_2, o_3) = [q(o_1)]_i [q(o_2)]_j [q(o_3)]_\ell\}$. -/
def obsBasis (k : Fin LK.obsBasisDim) (x : O × O × O) : ℝ :=
  let p := LK.obsTripleEquiv.symm k
  LK.q p.1 x.1 * (LK.q p.2.1 x.2.1 * LK.q p.2.2 x.2.2)

lemma measurable_obsBasis (k : Fin LK.obsBasisDim) : Measurable (LK.obsBasis k) :=
  ((LK.measurable_q _).comp measurable_fst).mul
    (((LK.measurable_q _).comp (measurable_fst.comp measurable_snd)).mul
      ((LK.measurable_q _).comp (measurable_snd.comp measurable_snd)))

lemma obsBasis_nonneg (k : Fin LK.obsBasisDim) (x : O × O × O) : 0 ≤ LK.obsBasis k x :=
  mul_nonneg (LK.q_nonneg _ _) (mul_nonneg (LK.q_nonneg _ _) (LK.q_nonneg _ _))

lemma obsBasis_integral (k : Fin LK.obsBasisDim) :
    ∫ x, LK.obsBasis k x ∂(LK.M.μO.prod (LK.M.μO.prod LK.M.μO)) = 1 := by
  have : SigmaFinite (LK.M.μO.prod LK.M.μO) := inferInstance
  dsimp [obsBasis]
  rw [integral_prod_mul (LK.q _) (fun y : O × O ↦ LK.q _ y.1 * LK.q _ y.2),
    integral_prod_mul (LK.q _) (LK.q _), LK.q_integral, LK.q_integral, LK.q_integral,
    mul_one, mul_one]

private lemma obsTripleDet_eq_sum [Finite A] [MeasurableSingletonClass A]
    (θ : Θ) (π : DetPolicy O A) (h : ℕ) (a a' : A) :
    ∃ ω : Fin LK.dq → Fin LK.dq → Fin LK.dq → ℝ,
      (∀ i j l, 0 ≤ ω i j l) ∧
      (∑ i, ∑ j, ∑ l, ω i j l = 1) ∧
      ∀ x : O × O × O, LK.M.obsTripleDet θ π h a a' x =
        ∑ i, ∑ j, ∑ l, ω i j l * (LK.q i x.1 * (LK.q j x.2.1 * LK.q l x.2.2)) := by
  let B3 : S → Fin LK.dq → ℝ := fun s₁ l ↦
    ∫ s₂, LK.M.transDensity θ h s₂ s₁ a' * LK.g θ (h + 1) s₂ l ∂LK.M.μS
  have hB3_meas : ∀ l, Measurable (fun s₁ ↦ B3 s₁ l) := fun l ↦
    (((LK.M.measurable_trans θ h a').comp (measurable_snd.prodMk measurable_fst)).mul
      ((LK.measurable_g θ (h + 1) l).comp
        measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hB3_nn : ∀ s₁ l, 0 ≤ B3 s₁ l := fun s₁ l ↦
    integral_nonneg fun s₂ ↦ mul_nonneg (LK.M.trans_nonneg θ h s₂ s₁ a') (LK.g_nonneg _ _ _ _)
  have hB3_int : ∀ s₁ l, Integrable
      (fun s₂ ↦ LK.M.transDensity θ h s₂ s₁ a' * LK.g θ (h + 1) s₂ l) LK.M.μS := fun s₁ l ↦
    integrable_mul_of_nonneg_le (integrable_of_integral_eq_one (LK.M.trans_integral θ h s₁ a'))
      (LK.measurable_g θ (h + 1) l).aestronglyMeasurable (fun s₂ ↦ LK.g_nonneg _ _ _ _)
      (fun s₂ ↦ LK.g_le_one _ _ _ _)
  have hB3_sum : ∀ s₁, ∑ l, B3 s₁ l = 1 := fun s₁ ↦ by
    calc ∑ l, B3 s₁ l
        = ∫ s₂, ∑ l, LK.M.transDensity θ h s₂ s₁ a' * LK.g θ (h + 1) s₂ l ∂LK.M.μS :=
          (integral_finsetSum Finset.univ fun l _ ↦ hB3_int s₁ l).symm
      _ = ∫ s₂, LK.M.transDensity θ h s₂ s₁ a' ∂LK.M.μS :=
          integral_congr_ae (ae_of_all _ fun s₂ ↦ by
            dsimp only; rw [← Finset.mul_sum, LK.sum_g_eq_one, mul_one])
      _ = 1 := LK.M.trans_integral θ h s₁ a'
  have hB3_le : ∀ s₁ l, B3 s₁ l ≤ 1 := fun s₁ l ↦
    (Finset.single_le_sum (fun l' _ ↦ hB3_nn s₁ l') (Finset.mem_univ l)).trans (hB3_sum s₁).le
  let B2 : S → Fin LK.dq → Fin LK.dq → ℝ := fun s₀ j l ↦
    ∫ s₁, LK.M.transDensity θ (h - 1) s₁ s₀ a * (LK.g θ h s₁ j * B3 s₁ l) ∂LK.M.μS
  have hB2_meas : ∀ j l, Measurable (fun s₀ ↦ B2 s₀ j l) := fun j l ↦
    (((LK.M.measurable_trans θ (h - 1) a).comp (measurable_snd.prodMk measurable_fst)).mul
      (((LK.measurable_g θ h j).comp measurable_snd).mul
        ((hB3_meas l).comp measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  have hB2_nn : ∀ s₀ j l, 0 ≤ B2 s₀ j l := fun s₀ j l ↦
    integral_nonneg fun s₁ ↦ mul_nonneg (LK.M.trans_nonneg _ _ _ _ _)
      (mul_nonneg (LK.g_nonneg _ _ _ _) (hB3_nn s₁ l))
  have hB2_int : ∀ s₀ j l, Integrable (fun s₁ ↦
      LK.M.transDensity θ (h - 1) s₁ s₀ a * (LK.g θ h s₁ j * B3 s₁ l)) LK.M.μS := fun s₀ j l ↦
    integrable_mul_of_nonneg_le
      (integrable_of_integral_eq_one (LK.M.trans_integral θ (h - 1) s₀ a))
      ((LK.measurable_g θ h j).mul (hB3_meas l)).aestronglyMeasurable
      (fun s₁ ↦ mul_nonneg (LK.g_nonneg _ _ _ _) (hB3_nn s₁ l))
      (fun s₁ ↦ (mul_le_of_le_one_left (hB3_nn s₁ l) (LK.g_le_one _ _ _ _)).trans
        (hB3_le s₁ l))
  have hB2_sum : ∀ s₀, ∑ j, ∑ l, B2 s₀ j l = 1 := fun s₀ ↦ by
    calc ∑ j, ∑ l, B2 s₀ j l
        = ∑ j, ∫ s₁, ∑ l, LK.M.transDensity θ (h - 1) s₁ s₀ a *
            (LK.g θ h s₁ j * B3 s₁ l) ∂LK.M.μS := Finset.sum_congr rfl fun j _ ↦
          (integral_finsetSum Finset.univ fun l _ ↦ hB2_int s₀ j l).symm
      _ = ∫ s₁, ∑ j, ∑ l, LK.M.transDensity θ (h - 1) s₁ s₀ a *
            (LK.g θ h s₁ j * B3 s₁ l) ∂LK.M.μS :=
          (integral_finsetSum Finset.univ fun j _ ↦
            integrable_finsetSum Finset.univ fun l _ ↦ hB2_int s₀ j l).symm
      _ = ∫ s₁, LK.M.transDensity θ (h - 1) s₁ s₀ a ∂LK.M.μS :=
          integral_congr_ae (ae_of_all _ fun s₁ ↦ by
            dsimp only
            have h1 : (∑ j, ∑ l, LK.M.transDensity θ (h - 1) s₁ s₀ a *
                (LK.g θ h s₁ j * B3 s₁ l)) = LK.M.transDensity θ (h - 1) s₁ s₀ a *
                  ((∑ j, LK.g θ h s₁ j) * (∑ l, B3 s₁ l)) := by
              rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
            rw [h1, LK.sum_g_eq_one, hB3_sum, mul_one, mul_one])
      _ = 1 := LK.M.trans_integral θ (h - 1) s₀ a
  have hB2_le : ∀ s₀ j l, B2 s₀ j l ≤ 1 := fun s₀ j l ↦
    (Finset.single_le_sum (fun l' _ ↦ hB2_nn s₀ j l') (Finset.mem_univ l)).trans
      ((Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun l' _ ↦ hB2_nn s₀ j' l')
        (Finset.mem_univ j)).trans (hB2_sum s₀).le)
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := LK.stateMarginalDet_eq_sum θ π (h - 1)
  have hm_eq : LK.M.stateMarginalDet θ π (h - 1) = fun s₀ ↦ ∑ k, w k * LK.u k s₀ := funext hw_eq
  have hm_nn : ∀ s₀, 0 ≤ LK.M.stateMarginalDet θ π (h - 1) s₀ := fun s₀ ↦ by
    rw [hw_eq s₀]; exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_nn k) (LK.u_nonneg k s₀)
  have hm_int : Integrable (LK.M.stateMarginalDet θ π (h - 1)) LK.M.μS := by
    rw [hm_eq]; exact integrable_finsetSum Finset.univ fun k _ ↦ (LK.integrable_u k).const_mul _
  have hm_integral : ∫ s₀, LK.M.stateMarginalDet θ π (h - 1) s₀ ∂LK.M.μS = 1 := by
    rw [hm_eq, integral_finsetSum Finset.univ fun k _ ↦ (LK.integrable_u k).const_mul _]
    simp_rw [integral_const_mul, LK.u_integral, mul_one]; exact hw_sum
  let ω : Fin LK.dq → Fin LK.dq → Fin LK.dq → ℝ := fun i j l ↦
    ∫ s₀, LK.M.stateMarginalDet θ π (h - 1) s₀ * (LK.g θ (h - 1) s₀ i * B2 s₀ j l) ∂LK.M.μS
  have hω_int : ∀ i j l, Integrable (fun s₀ ↦ LK.M.stateMarginalDet θ π (h - 1) s₀ *
      (LK.g θ (h - 1) s₀ i * B2 s₀ j l)) LK.M.μS := fun i j l ↦
    integrable_mul_of_nonneg_le hm_int
      ((LK.measurable_g θ (h - 1) i).mul (hB2_meas j l)).aestronglyMeasurable
      (fun s₀ ↦ mul_nonneg (LK.g_nonneg _ _ _ _) (hB2_nn s₀ j l))
      (fun s₀ ↦ (mul_le_of_le_one_left (hB2_nn s₀ j l) (LK.g_le_one _ _ _ _)).trans
        (hB2_le s₀ j l))
  refine ⟨ω, fun i j l ↦ integral_nonneg fun s₀ ↦
    mul_nonneg (hm_nn s₀) (mul_nonneg (LK.g_nonneg _ _ _ _) (hB2_nn s₀ j l)), ?_, ?_⟩
  · calc ∑ i, ∑ j, ∑ l, ω i j l
        = ∑ i, ∑ j, ∫ s₀, ∑ l, LK.M.stateMarginalDet θ π (h - 1) s₀ *
            (LK.g θ (h - 1) s₀ i * B2 s₀ j l) ∂LK.M.μS :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            (integral_finsetSum Finset.univ fun l _ ↦ hω_int i j l).symm
      _ = ∑ i, ∫ s₀, ∑ j, ∑ l, LK.M.stateMarginalDet θ π (h - 1) s₀ *
            (LK.g θ (h - 1) s₀ i * B2 s₀ j l) ∂LK.M.μS := Finset.sum_congr rfl fun i _ ↦
          (integral_finsetSum Finset.univ fun j _ ↦
            integrable_finsetSum Finset.univ fun l _ ↦ hω_int i j l).symm
      _ = ∫ s₀, ∑ i, ∑ j, ∑ l, LK.M.stateMarginalDet θ π (h - 1) s₀ *
            (LK.g θ (h - 1) s₀ i * B2 s₀ j l) ∂LK.M.μS :=
          (integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
            integrable_finsetSum Finset.univ fun l _ ↦ hω_int i j l).symm
      _ = ∫ s₀, LK.M.stateMarginalDet θ π (h - 1) s₀ ∂LK.M.μS :=
          integral_congr_ae (ae_of_all _ fun s₀ ↦ by
            dsimp only
            have h1 : (∑ i, ∑ j, ∑ l, LK.M.stateMarginalDet θ π (h - 1) s₀ *
                (LK.g θ (h - 1) s₀ i * B2 s₀ j l)) = LK.M.stateMarginalDet θ π (h - 1) s₀ *
                  ((∑ i, LK.g θ (h - 1) s₀ i) * (∑ j, ∑ l, B2 s₀ j l)) := by
              rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
            rw [h1, LK.sum_g_eq_one, hB2_sum, mul_one, mul_one])
      _ = 1 := hm_integral
  · intro x; rw [LK.M.obsTripleDet_apply]
    have hinner2 : ∀ s₁, (∫ s₂, LK.M.transDensity θ h s₂ s₁ a' *
        LK.M.emitDensity θ (h + 1) x.2.2 s₂ ∂LK.M.μS) =
        ∑ l, LK.q l x.2.2 * B3 s₁ l := fun s₁ ↦ by
      have hker : (fun s₂ ↦ LK.M.transDensity θ h s₂ s₁ a' *
          LK.M.emitDensity θ (h + 1) x.2.2 s₂) = fun s₂ ↦ ∑ l, LK.q l x.2.2 *
            (LK.M.transDensity θ h s₂ s₁ a' * LK.g θ (h + 1) s₂ l) := by
        ext s₂; rw [LK.emit_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hker, integral_finsetSum Finset.univ fun l _ ↦ (hB3_int s₁ l).const_mul _]
      exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
    have hinner1 : ∀ s₀, (∫ s₁, LK.M.transDensity θ (h - 1) s₁ s₀ a *
        LK.M.emitDensity θ h x.2.1 s₁ *
        ∫ s₂, LK.M.transDensity θ h s₂ s₁ a' *
          LK.M.emitDensity θ (h + 1) x.2.2 s₂ ∂LK.M.μS ∂LK.M.μS) =
        ∑ j, ∑ l, (LK.q j x.2.1 * LK.q l x.2.2) * B2 s₀ j l := fun s₀ ↦ by
      simp_rw [hinner2]
      have hker : (fun s₁ ↦ LK.M.transDensity θ (h - 1) s₁ s₀ a *
          LK.M.emitDensity θ h x.2.1 s₁ * ∑ l, LK.q l x.2.2 * B3 s₁ l) =
          fun s₁ ↦ ∑ j, ∑ l, (LK.q j x.2.1 * LK.q l x.2.2) *
            (LK.M.transDensity θ (h - 1) s₁ s₀ a * (LK.g θ h s₁ j * B3 s₁ l)) := by
        ext s₁; rw [LK.emit_eq]
        calc LK.M.transDensity θ (h - 1) s₁ s₀ a * (∑ j, LK.q j x.2.1 * LK.g θ h s₁ j) *
              ∑ l, LK.q l x.2.2 * B3 s₁ l
            = (∑ j, LK.M.transDensity θ (h - 1) s₁ s₀ a * (LK.q j x.2.1 * LK.g θ h s₁ j)) *
                ∑ l, LK.q l x.2.2 * B3 s₁ l := by
              conv_lhs => arg 1; rw [Finset.mul_sum]
          _ = ∑ j, (LK.M.transDensity θ (h - 1) s₁ s₀ a * (LK.q j x.2.1 * LK.g θ h s₁ j)) *
                ∑ l, LK.q l x.2.2 * B3 s₁ l := Finset.sum_mul _ _ _
          _ = _ := Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hker, integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ (hB2_int s₀ j l).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun l _ ↦ (hB2_int s₀ j l).const_mul _]
      exact Finset.sum_congr rfl fun l _ ↦ integral_const_mul _ _
    simp_rw [hinner1]
    have hker0 : (fun s₀ ↦ LK.M.stateMarginalDet θ π (h - 1) s₀ *
        LK.M.emitDensity θ (h - 1) x.1 s₀ *
        ∑ j, ∑ l, (LK.q j x.2.1 * LK.q l x.2.2) * B2 s₀ j l) =
        fun s₀ ↦ ∑ i, ∑ j, ∑ l, (LK.q i x.1 * (LK.q j x.2.1 * LK.q l x.2.2)) *
          (LK.M.stateMarginalDet θ π (h - 1) s₀ * (LK.g θ (h - 1) s₀ i * B2 s₀ j l)) := by
      ext s₀; rw [LK.emit_eq]
      calc LK.M.stateMarginalDet θ π (h - 1) s₀ * (∑ i, LK.q i x.1 * LK.g θ (h - 1) s₀ i) *
            ∑ j, ∑ l, (LK.q j x.2.1 * LK.q l x.2.2) * B2 s₀ j l
          = (∑ i, LK.M.stateMarginalDet θ π (h - 1) s₀ *
              (LK.q i x.1 * LK.g θ (h - 1) s₀ i)) *
              ∑ j, ∑ l, (LK.q j x.2.1 * LK.q l x.2.2) * B2 s₀ j l := by
            conv_lhs => arg 1; rw [Finset.mul_sum]
        _ = ∑ i, (LK.M.stateMarginalDet θ π (h - 1) s₀ *
              (LK.q i x.1 * LK.g θ (h - 1) s₀ i)) *
              ∑ j, ∑ l, (LK.q j x.2.1 * LK.q l x.2.2) * B2 s₀ j l := Finset.sum_mul _ _ _
        _ = _ := Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hker0, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ (hω_int i j l).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦ (hω_int i j l).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun l _ ↦ (hω_int i j l).const_mul _]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul, mul_comm]

lemma obsTriple_mem_hull_obsBasis [Finite A] [MeasurableSingletonClass A] :
    LK.M.obsTripleDensitySet ⊆ convexHull ℝ (Set.range LK.obsBasis) := by
  rw [LK.M.obsTripleDensitySet_def]
  rintro f ⟨h, θ, a, a', πbar, _, _, rfl⟩
  let ω : DetPolicy O A → Fin LK.dq → Fin LK.dq → Fin LK.dq → ℝ := fun π ↦
    (LK.obsTripleDet_eq_sum θ π h a a').choose
  have hω_nn : ∀ π i j l, 0 ≤ ω π i j l := fun π ↦
    (LK.obsTripleDet_eq_sum θ π h a a').choose_spec.1
  have hω_sum : ∀ π, ∑ i, ∑ j, ∑ l, ω π i j l = 1 := fun π ↦
    (LK.obsTripleDet_eq_sum θ π h a a').choose_spec.2.1
  have hω_eq : ∀ π x, LK.M.obsTripleDet θ π h a a' x =
      ∑ i, ∑ j, ∑ l, ω π i j l * (LK.q i x.1 * (LK.q j x.2.1 * LK.q l x.2.2)) := fun π ↦
    (LK.obsTripleDet_eq_sum θ π h a a').choose_spec.2.2
  have hω_le : ∀ π i j l, ω π i j l ≤ 1 := fun π i j l ↦
    (Finset.single_le_sum (fun l' _ ↦ hω_nn π i j l') (Finset.mem_univ l)).trans
      ((Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun l' _ ↦ hω_nn π i j' l')
        (Finset.mem_univ j)).trans ((Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
          Finset.sum_nonneg fun l' _ ↦ hω_nn π i' j' l') (Finset.mem_univ i)).trans
          (hω_sum π).le))
  have hω_summable : ∀ i j l, Summable (fun π ↦ (πbar π).toReal * ω π i j l) := fun i j l ↦
    Summable.of_nonneg_of_le (fun π ↦ mul_nonneg ENNReal.toReal_nonneg (hω_nn π i j l))
      (fun π ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hω_le π i j l))
      (summable_pmf_toReal πbar)
  let Ω : Fin LK.dq → Fin LK.dq → Fin LK.dq → ℝ := fun i j l ↦
    ∑' π, (πbar π).toReal * ω π i j l
  have hΩ_sum : ∑ i, ∑ j, ∑ l, Ω i j l = 1 := by
    calc ∑ i, ∑ j, ∑ l, Ω i j l
        = ∑' π : DetPolicy O A, ∑ i, ∑ j, ∑ l, (πbar π).toReal * ω π i j l := by
          rw [Summable.tsum_finsetSum (s := Finset.univ) fun i _ ↦
            summable_sum fun j _ ↦ summable_sum fun l _ ↦ hω_summable i j l]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Summable.tsum_finsetSum (s := Finset.univ) fun j _ ↦
            summable_sum fun l _ ↦ hω_summable i j l]
          exact Finset.sum_congr rfl fun j _ ↦
            (Summable.tsum_finsetSum (s := Finset.univ) fun l _ ↦ hω_summable i j l).symm
      _ = ∑' π : DetPolicy O A, (πbar π).toReal := tsum_congr fun π ↦ by
          have h1 : (∑ i, ∑ j, ∑ l, (πbar π).toReal * ω π i j l) =
              (πbar π).toReal * ∑ i, ∑ j, ∑ l, ω π i j l := by simp_rw [← Finset.mul_sum]
          rw [h1, hω_sum π, mul_one]
      _ = 1 := tsum_pmf_toReal πbar
  let w : Fin LK.obsBasisDim → ℝ := fun k ↦
    let p := LK.obsTripleEquiv.symm k; Ω p.1 p.2.1 p.2.2
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦
    tsum_nonneg fun π ↦ mul_nonneg ENNReal.toReal_nonneg (hω_nn π _ _ _)
  have hw_sum : ∑ k, w k = 1 := by
    dsimp [w]
    rw [Fintype.sum_equiv LK.obsTripleEquiv.symm _
      (fun p : Fin LK.dq × Fin LK.dq × Fin LK.dq ↦ Ω p.1 p.2.1 p.2.2) (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]; exact hΩ_sum
  have hfun : LK.M.obsTripleMix θ πbar h a a' = fun x ↦ ∑ k, w k * LK.obsBasis k x := by
    ext x; rw [LK.M.obsTripleMix_apply]; simp_rw [hω_eq _ x]
    have hmul : ∀ π : DetPolicy O A, (πbar π).toReal * ∑ i, ∑ j, ∑ l,
          ω π i j l * (LK.q i x.1 * (LK.q j x.2.1 * LK.q l x.2.2)) =
        ∑ i, ∑ j, ∑ l, ((πbar π).toReal * ω π i j l) *
          (LK.q i x.1 * (LK.q j x.2.1 * LK.q l x.2.2)) := fun π ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hmul]
    rw [Summable.tsum_finsetSum (s := Finset.univ) fun i _ ↦
      summable_sum fun j _ ↦ summable_sum fun l _ ↦ (hω_summable i j l).mul_right _]
    have hswap : (∑ i, ∑' π : DetPolicy O A, ∑ j, ∑ l,
          ((πbar π).toReal * ω π i j l) * (LK.q i x.1 * (LK.q j x.2.1 * LK.q l x.2.2))) =
        ∑ i, ∑ j, ∑ l, Ω i j l * (LK.q i x.1 * (LK.q j x.2.1 * LK.q l x.2.2)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Summable.tsum_finsetSum (s := Finset.univ) fun j _ ↦
        summable_sum fun l _ ↦ (hω_summable i j l).mul_right _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Summable.tsum_finsetSum (s := Finset.univ) fun l _ ↦ (hω_summable i j l).mul_right _]
      exact Finset.sum_congr rfl fun l _ ↦ tsum_mul_right
    rw [hswap]; dsimp [w, obsBasis]
    rw [Fintype.sum_equiv LK.obsTripleEquiv.symm _
      (fun p : Fin LK.dq × Fin LK.dq × Fin LK.dq ↦
        Ω p.1 p.2.1 p.2.2 * (LK.q p.1 x.1 * (LK.q p.2.1 x.2.1 * LK.q p.2.2 x.2.2)))
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
  rw [hfun]
  exact mem_convexHull_range_of_sum_smul LK.obsBasis w hw_nn hw_sum

/-- Explicit `HasLinearApprox` witness constructed from a `LinearKernelPOMDP` under finite
action space. -/
def hasLinearApprox [Finite A] [MeasurableSingletonClass A] :
    LK.M.HasLinearApprox LK.stateBasisDim LK.obsBasisDim where
  ds_pos := LK.stateBasisDim_pos
  do_pos := LK.obsBasisDim_pos
  ψ := LK.stateBasis
  measurable_ψ := LK.measurable_stateBasis
  ψ_nonneg := LK.stateBasis_nonneg
  ψ_integral := LK.stateBasis_integral
  φ := LK.obsBasis
  measurable_φ := LK.measurable_obsBasis
  φ_nonneg := LK.obsBasis_nonneg
  φ_integral := LK.obsBasis_integral
  forward_mem_hull := LK.forward_mem_hull_stateBasis
  backward_mem_hull := LK.backward_mem_hull_stateBasis
  obsTriple_mem_hull := LK.obsTriple_mem_hull_obsBasis

/-- Verification of Assumption 2.1 for linear kernel POMDPs with dimensions
$d_{\rm s} \le d_u (d_v + 1)$ and $d_{\rm o} \le d_q^3$. -/
theorem asmp1_ver [Finite A] [MeasurableSingletonClass A] :
    ∃ (ds do_ : ℕ) (_ : LK.M.HasLinearApprox ds do_),
      ds ≤ LK.du * (LK.dv + 1) ∧ do_ ≤ LK.dq ^ 3 :=
  ⟨LK.stateBasisDim, LK.obsBasisDim, LK.hasLinearApprox, LK.stateBasisDim_le, le_rfl⟩

end Asmp1Verification

end LinearKernelPOMDP

end Papers.arxiv_2204_09787
