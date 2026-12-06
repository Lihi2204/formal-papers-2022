module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Siemianowski, "Brezis--Kato Type
   Regularity Results for Higher Order Elliptic Operators", arXiv:2202.11408 (arXiv:2202.11408v1),
   https://arxiv.org/abs/2202.11408. Original paper copyright (c) 2022 Jakub Siemianowski,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_11408.UnconditionalLemmas

import PaperLib.Analysis.HigherOrderElliptic.LpRegularity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Function.Gluing

/-!
# Brezis–Kato Regularity for Strong Solutions of Higher-Order Elliptic Equations

This module formalizes the main regularity theory for strong solutions of higher-order elliptic
partial differential equations from Section 2 of Jakub Siemianowski, *Brezis--Kato Type Regularity
Results for Higher Order Elliptic Operators* (`arXiv:2202.11408v1`):

* **Dirichlet ball perturbation bootstrap** (`prop_observation_dirichlet_ball`): if
  `v ∈ W^{2m, p}(B) ∩ W^{m, p}_0(B)` (`1 < p < q < N/(2m)`) satisfies `Lv - q_ε v ∈ L^q(B)` with
  `‖q_ε‖_{L^{N/(2m)}(B)} < ε` for every `ε > 0`, then `v` upgrades to
  `W^{2m, q}(B) ∩ W^{m, q}_0(B)`.
* **Single-step Brezis–Kato integrability gain** (`lem2_strongSolution_subcritical`,
  `lem2_strongSolution_supercritical`, `lem2_strongSolution_integrability`): local `L^q`
  integrability gain for strong solutions under a Brezis–Kato `L^{N/(2m)}_loc` potential bound.
* **Linear local `L^p` elliptic bootstrap** (`prop_strong_lp_bootstrap`): if
  `u ∈ W^{2m, p}_loc(Ω)` and `Lu ∈ L^q_loc(Ω)` for `1 < p < q < ∞`, then `u ∈ W^{2m, q}_loc(Ω)`.
* **Main Brezis–Kato and polynomial-growth regularity theorems** (`thm1_brezis_kato_strong`,
  `thm1_polynomial_growth_strong`) together with a concrete fourth-order intended-domain
  joint-satisfiability witness (`exists_nondegenerate_strongSolution_witness`).

## Main declarations

* `Papers.arxiv_2202_11408.prop_observation_dirichlet_ball`
* `Papers.arxiv_2202_11408.lem2_strongSolution_subcritical`
* `Papers.arxiv_2202_11408.lem2_strongSolution_supercritical`
* `Papers.arxiv_2202_11408.lem2_strongSolution_integrability`
* `Papers.arxiv_2202_11408.prop_strong_lp_bootstrap`
* `Papers.arxiv_2202_11408.thm1_brezis_kato_strong`
* `Papers.arxiv_2202_11408.thm1_polynomial_growth_strong`
* `Papers.arxiv_2202_11408.exists_nondegenerate_strongSolution_witness`

## Source correspondence

Corresponds to `main.tex` Section 2: Theorem 2.1 (`\label{thm}`),
Lemma 2.5 (`\label{lem:2}`), Proposition 2.6 (`\label{observation}`), and Proposition 2.7
(`\label{prop}`). These proofs use standard Lean axioms together with the classical Dirichlet-ball
elliptic resolvent pillar `HigherOrderElliptic.browder_dirichlet_ball_resolvent`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_11408

open Filter HigherOrderElliptic MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology

section LocalCompatibilityHelpers

variable {N : ℕ}

private lemma weakMultiDeriv_congr_ae {U : Opens (EuclideanSpace ℝ (Fin N))}
    {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] {k : ℕ}
    (u₁ : ComplexWkp volume U p₁ k) (u₂ : ComplexWkp volume U p₂ k)
    (h : (ComplexWkp.toLp u₁ : EuclideanSpace ℝ (Fin N) → ℂ)
      =ᵐ[volume.restrict (U : Set _)] ComplexWkp.toLp u₂)
    (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k) :
    (weakMultiDeriv α hα u₁ : EuclideanSpace ℝ (Fin N) → ℂ)
      =ᵐ[volume.restrict (U : Set _)] weakMultiDeriv α hα u₂ := by
  have hf₁ : LocallyIntegrableOn (weakMultiDeriv α hα u₁) U volume :=
    MemComplexLpLoc.locallyIntegrableOn (fun _ hV ↦ (Lp.memLp (weakMultiDeriv α hα u₁)).mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.2 hV.le) le_rfl)) (Fact.out : 1 ≤ p₁)
  have hf₂ : LocallyIntegrableOn (weakMultiDeriv α hα u₂) U volume :=
    MemComplexLpLoc.locallyIntegrableOn (fun _ hV ↦ (Lp.memLp (weakMultiDeriv α hα u₂)).mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.2 hV.le) le_rfl)) (Fact.out : 1 ≤ p₂)
  have hzero := U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf₁.sub hf₂)
    fun φ hφ hφc hφs ↦ by
      let Φ : 𝓓(U, ℝ) := ⟨φ, hφ, hφc, hφs⟩
      let dΦ : 𝓓(U, ℝ) := coordMultiDerivTest α Φ
      have hlhs :
          ∫ x, (ComplexWkp.toLp u₁ : _ → ℂ) x * ((coordMultiDeriv α (Φ : _ → ℝ) x : ℝ) : ℂ) =
          ∫ x, (ComplexWkp.toLp u₂ : _ → ℂ) x * ((coordMultiDeriv α (Φ : _ → ℝ) x : ℝ) : ℂ) := by
        refine integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).1 h] with x hx
        by_cases hxU : x ∈ (U : Set _)
        · rw [hx hxU]
        · have h0 : dΦ x = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hxU (dΦ.tsupport_subset hm)
          have h0' : coordMultiDeriv α (Φ : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 := by
            simpa [dΦ] using h0
          simp [h0']
      have hint_eq : (∫ x, (weakMultiDeriv α hα u₁ : _ → ℂ) x * (Φ x : ℂ)) =
          ∫ x, (weakMultiDeriv α hα u₂ : _ → ℂ) x * (Φ x : ℂ) :=
        mul_left_cancel₀ (by simp : ((-1 : ℂ) ^ MultiIndex.degree α) ≠ 0)
          ((weakMultiDeriv_ibp_real α hα u₁ Φ).symm.trans
            (hlhs.trans (weakMultiDeriv_ibp_real α hα u₂ Φ)))
      have hi₁ : Integrable (fun x ↦ (weakMultiDeriv α hα u₁ : _ → ℂ) x * (Φ x : ℂ)) := by
        simpa [Complex.real_smul, mul_comm] using Φ.integrable_smul hf₁
      have hi₂ : Integrable (fun x ↦ (weakMultiDeriv α hα u₂ : _ → ℂ) x * (Φ x : ℂ)) := by
        simpa [Complex.real_smul, mul_comm] using Φ.integrable_smul hf₂
      have hcongr : (fun x ↦ φ x • ((weakMultiDeriv α hα u₁ : _ → ℂ) -
            (weakMultiDeriv α hα u₂ : _ → ℂ)) x) =
          fun x ↦ (weakMultiDeriv α hα u₁ : _ → ℂ) x * (Φ x : ℂ) -
            (weakMultiDeriv α hα u₂ : _ → ℂ) x * (Φ x : ℂ) := by
        funext x; simp [Φ, smul_sub, Complex.real_smul, mul_comm]
      rw [hcongr, integral_sub hi₁ hi₂, sub_eq_zero]; exact hint_eq
  rw [Filter.EventuallyEq, ae_restrict_iff' U.isOpen.measurableSet]
  filter_upwards [hzero] with x hx hxU; simpa [sub_eq_zero] using hx hxU

private lemma localWeakMultiDeriv_congr_exp {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] {k : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu₁ : MemComplexWkpLoc Ω p₁ k u) (hu₂ : MemComplexWkpLoc Ω p₂ k u)
    (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k) :
    localWeakMultiDeriv α hα hu₁ =ᵐ[volume.restrict (Ω : Set _)]
      localWeakMultiDeriv α hα hu₂ := by
  have hcov : (Ω : Set (EuclideanSpace ℝ (Fin N))) =
      ⋃ V : {V : Opens (EuclideanSpace ℝ (Fin N)) // IsCompactlyContained V Ω}, (V.1 : Set _) := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ by obtain ⟨V, hxV⟩ := mem_iUnion.1 hx; exact V.2.le hxV⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
    exact Set.mem_iUnion.2 ⟨⟨⟨Metric.ball x (r / 2), Metric.isOpen_ball⟩,
      isCompactlyContained_ball ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hball)⟩,
      Metric.mem_ball_self (half_pos hr)⟩
  refine TauCeti.ae_restrict_of_subset_iUnion_isOpen (fun V ↦ V.1.isOpen) hcov.subset fun V ↦ ?_
  obtain ⟨w₁, hw₁⟩ := hu₁ V.1 V.2
  obtain ⟨w₂, hw₂⟩ := hu₂ V.1 V.2
  exact (localWeakMultiDeriv_ae_eq α hα hu₁ V.2 w₁ hw₁).trans
    ((weakMultiDeriv_congr_ae w₁ w₂ (hw₁.trans hw₂.symm) α hα).trans
      (localWeakMultiDeriv_ae_eq α hα hu₂ V.2 w₂ hw₂).symm)

private lemma diffOpLocalApply_congr_exp {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] {m : ℕ}
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ} {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu₁ : MemComplexWkpLoc Ω p₁ (2 * m) u) (hu₂ : MemComplexWkpLoc Ω p₂ (2 * m) u) :
    diffOpLocalApply m a hu₁ =ᵐ[volume.restrict (Ω : Set _)] diffOpLocalApply m a hu₂ := by
  have hall : ∀ᵐ x ∂volume.restrict (Ω : Set _), ∀ α : {α // α ∈ multiIndicesLe N (2 * m)},
      localWeakMultiDeriv α.1 (mem_multiIndicesLe.1 α.2) hu₁ x =
        localWeakMultiDeriv α.1 (mem_multiIndicesLe.1 α.2) hu₂ x :=
    ae_all_iff.2 fun α ↦ localWeakMultiDeriv_congr_exp hu₁ hu₂ α.1 (mem_multiIndicesLe.1 α.2)
  filter_upwards [hall] with x hx
  rw [diffOpLocalApply_def, diffOpLocalApply_def]; congr 1
  exact Finset.sum_congr rfl fun α _ ↦ by rw [hx α]

private lemma ellipticOpLpL_ae_eq_diffOpLocalApply {Ω U : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ} {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpLoc Ω p (2 * m) u)
    (hU : IsCompactlyContained U Ω)
    (ha : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (U : Set _)))
    (w : ComplexWkp volume U p (2 * m))
    (hw : (ComplexWkp.toLp w : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume.restrict (U : Set _)] u) :
    (ellipticOpLpL U p m a ha w : EuclideanSpace ℝ (Fin N) → ℂ)
      =ᵐ[volume.restrict (U : Set _)] diffOpLocalApply m a hu := by
  have hall : ∀ᵐ x ∂volume.restrict (U : Set _), ∀ α : {α // α ∈ multiIndicesLe N (2 * m)},
      (weakMultiDeriv α.1 (mem_multiIndicesLe.1 α.2) w : _ → ℂ) x =
        localWeakMultiDeriv α.1 (mem_multiIndicesLe.1 α.2) hu x :=
    ae_all_iff.2 fun α ↦ (localWeakMultiDeriv_ae_eq α.1 (mem_multiIndicesLe.1 α.2) hu hU w hw).symm
  filter_upwards [coeFn_ellipticOpLpL_ae U p m a ha w, hall] with x hop hx
  rw [hop, diffOpLocalApply_def]; congr 1; exact Finset.sum_congr rfl fun α _ ↦ by rw [hx α]

private lemma exists_larger_closedBall_and_cutoff {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₀ : ℝ} (hr₀ : 0 < r₀) (hB₀ : Metric.closedBall x₀ r₀ ⊆ Ω) :
    ∃ (r : ℝ) (η : EuclideanSpace ℝ (Fin N) → ℝ), r₀ < r ∧ Metric.closedBall x₀ r ⊆ Ω ∧
      ContDiff ℝ (∞ : ℕ∞ω) η ∧ MemLp (fun x ↦ (η x : ℂ)) ⊤ (volume.restrict (Metric.ball x₀ r)) ∧
      (∀ x ∈ Metric.closedBall x₀ r₀, η x = 1) ∧ HasCompactSupport η ∧
      tsupport η ⊆ Metric.ball x₀ r := by
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_closedBall x₀ r₀).exists_thickening_subset_open Ω.isOpen hB₀
  let r : ℝ := r₀ + δ / 2
  have hr₀r : r₀ < r := by dsimp [r]; linarith
  have hBr : Metric.closedBall x₀ r ⊆ Ω := fun y hy ↦ hthick <| Metric.mem_thickening_iff.2 <| by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    by_cases hyr₀ : ‖y - x₀‖ ≤ r₀
    · exact ⟨y, by rwa [Metric.mem_closedBall, dist_eq_norm], by simpa using hδ⟩
    · push Not at hyr₀
      have hynz : ‖y - x₀‖ ≠ 0 := (hr₀.trans hyr₀).ne'
      let z : EuclideanSpace ℝ (Fin N) := x₀ + (r₀ / ‖y - x₀‖) • (y - x₀)
      have hz : z ∈ Metric.closedBall x₀ r₀ := by
        rw [mem_closedBall, dist_eq_norm, show z - x₀ = (r₀ / ‖y - x₀‖) • (y - x₀) by simp [z],
          norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ r₀ hynz]
      refine ⟨z, hz, ?_⟩
      have hdiff : y - z = (1 - r₀ / ‖y - x₀‖) • (y - x₀) := by
        dsimp [z]; rw [sub_smul, one_smul]; abel
      have hnonneg : 0 ≤ 1 - r₀ / ‖y - x₀‖ :=
        sub_nonneg.2 ((div_le_one (hr₀.trans hyr₀)).2 hyr₀.le)
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hnonneg,
        sub_mul, one_mul, div_mul_cancel₀ r₀ hynz]; dsimp [r] at hy; linarith
  obtain ⟨η, hη_cd, hη_range, hη_one, hη_cpt, hη_tsupp⟩ :=
    (isCompact_closedBall x₀ r₀).exists_contDiff_cutoff Metric.isOpen_ball
      (Metric.closedBall_subset_ball hr₀r)
  have hη_top : MemLp (fun x ↦ (η x : ℂ)) ⊤ (volume.restrict (Metric.ball x₀ r)) := by
    refine memLp_top_of_bound
      (Complex.continuous_ofReal.comp hη_cd.continuous).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hmem := hη_range ⟨x, rfl⟩
    rw [Complex.norm_real, Real.norm_of_nonneg hmem.1]; exact hmem.2
  refine ⟨r, η, hr₀r, hBr, hη_cd, hη_top, fun x hx ↦ ?_, hη_cpt, hη_tsupp⟩
  have hx1 : x ∈ η ⁻¹' {1} := interior_subset (hη_one hx)
  exact Set.mem_singleton_iff.1 hx1

private lemma degree_lt_of_mem_iicFinset_erase {α β : MultiIndex N}
    (hβ : β ∈ (MultiIndex.iicFinset α).erase α) :
    MultiIndex.degree β < MultiIndex.degree α := by
  rcases Finset.mem_erase.1 hβ with ⟨hne, hle⟩
  have hβle : ∀ j : Fin N, β j ≤ α j := MultiIndex.mem_iicFinset_iff.mp hle
  obtain ⟨j, hj⟩ : ∃ j : Fin N, β j < α j := by
    by_contra! hall; exact hne (funext fun j ↦ le_antisymm (hβle j) (hall j))
  rw [MultiIndex.degree_def, MultiIndex.degree_def]
  exact Finset.sum_lt_sum (fun i _ ↦ hβle i) ⟨j, Finset.mem_univ j, hj⟩

private lemma memLp_finset_sum {ι α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_cutoff_commutator_ball (hN : 1 ≤ N) {m : ℕ}
    {s t : ℝ} (hs1 : 1 ≤ s) (hsN : s < (N : ℝ)) (ht1 : 1 ≤ t)
    (ht_ub : t ≤ (N : ℝ) * s / ((N : ℝ) - s)) (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r)
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (ha : ∀ α : MultiIndex N, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (Metric.ball x₀ r)))
    {η : EuclideanSpace ℝ (Fin N) → ℝ} (hη : ContDiff ℝ (∞ : ℕ∞ω) η)
    (w : @ComplexWkp _ _ _ _ _ _ volume _ ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
      (ENNReal.ofReal s) ⟨ENNReal.one_le_ofReal.2 hs1⟩ (2 * m)) :
    MemLp (fun x ↦ (-1 : ℂ) ^ m * ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
      a α.1 x * ∑ β ∈ (MultiIndex.iicFinset α.1).erase α.1,
        (α.1.choose β : ℂ) * ((coordMultiDeriv (α.1 - β) η x : ℝ) : ℂ) *
          if hβ : MultiIndex.degree β ≤ 2 * m then
            (@weakMultiDeriv N volume _ ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
              (ENNReal.ofReal s) ⟨ENNReal.one_le_ofReal.2 hs1⟩ β (2 * m) hβ w : _ → ℂ) x
          else 0) (ENNReal.ofReal t) (volume.restrict (Metric.ball x₀ r)) := by
  have : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.2 hs1⟩
  have : Fact (1 ≤ ENNReal.ofReal t) := ⟨ENNReal.one_le_ofReal.2 ht1⟩
  have : ENNReal.HolderTriple ⊤ (ENNReal.ofReal t) (ENNReal.ofReal t) := ⟨by simp⟩
  let es := ENNReal.ofReal s
  let et := ENNReal.ofReal t
  let μB := volume.restrict (Metric.ball x₀ r)
  refine (memLp_finset_sum (multiIndicesLe N (2 * m)).attach fun α _ ↦ ?_).const_mul ((-1 : ℂ) ^ m)
  refine (ha α.1 (mem_multiIndicesLe.1 α.2)).mul
    (memLp_finset_sum (p := ENNReal.ofReal t) ((MultiIndex.iicFinset α.1).erase α.1)
      fun β hβmem ↦ ?_)
  have hβlt : MultiIndex.degree β < 2 * m :=
    (degree_lt_of_mem_iicFinset_erase hβmem).trans_le (mem_multiIndicesLe.1 α.2)
  have hβle : MultiIndex.degree β ≤ 2 * m := hβlt.le
  have hDβ : MemLp (weakMultiDeriv β hβle w) et μB :=
    memLp_weakMultiDeriv_ball_of_lt_dim hN ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (by simpa [es, ENNReal.toReal_ofReal (zero_le_one.trans hs1)] using hsN)
      (by simpa [es, et, ENNReal.toReal_ofReal (zero_le_one.trans hs1),
        ENNReal.toReal_ofReal (zero_le_one.trans ht1)] using ht_ub) x₀ hr hβlt w
  have hcd_dη : ContDiff ℝ ∞ (coordMultiDeriv (α.1 - β) η) :=
    contDiff_coordMultiDeriv (hη.of_le (by simp)) (α.1 - β)
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hcd_dη.continuous.continuousOn
  have hdη_top :
      MemLp (fun x ↦ (α.1.choose β : ℂ) * ((coordMultiDeriv (α.1 - β) η x : ℝ) : ℂ)) ⊤ μB := by
    refine memLp_top_of_bound
      ((Complex.continuous_ofReal.comp hcd_dη.continuous).aestronglyMeasurable.const_mul _)
      (‖(α.1.choose β : ℂ)‖ * max M 0) ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left
      ((hM x (Metric.ball_subset_closedBall hx)).trans (le_max_left M 0)) (norm_nonneg _)
  rw [show (fun x ↦ (α.1.choose β : ℂ) * ((coordMultiDeriv (α.1 - β) η x : ℝ) : ℂ) *
      if hβ : MultiIndex.degree β ≤ 2 * m then (weakMultiDeriv β hβ w : _ → ℂ) x else 0) =
      fun x ↦ ((α.1.choose β : ℂ) * ((coordMultiDeriv (α.1 - β) η x : ℝ) : ℂ)) *
        (weakMultiDeriv β hβle w : _ → ℂ) x from funext fun _ ↦ by simp [hβle]]
  exact hdη_top.mul hDβ

end LocalCompatibilityHelpers

section DirichletBallObservation

private def shiftedDirichletOpₗ {N m : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (ζ : ℝ) : dirichletDomainSubmodule volume U p m →ₗ[ℂ]
      Lp ℂ p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) :=
  ((ellipticOpLpL U p m a ha + (ζ : ℂ) • ComplexWkp.toLp).comp
    (dirichletDomainSubmodule volume U p m).toSubmodule.subtypeL).toLinearMap

private lemma shiftedDirichletOpₗ_apply {N m : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (ζ : ℝ) (u : dirichletDomainSubmodule volume U p m) :
    shiftedDirichletOpₗ U p a ha ζ u =
      ellipticOpLpL U p m a ha u.1 + (ζ : ℂ) • ComplexWkp.toLp u.1 := rfl

private def mulEmbeddingOpₗ {N m : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N)))
    (r₀ p_star p : ℝ≥0∞) [Fact (1 ≤ p_star)] [Fact (1 ≤ p)] [ENNReal.HolderTriple r₀ p_star p]
    (q_lp : Lp ℂ r₀ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (S : ComplexWkp volume U p (2 * m) →L[ℂ]
      Lp ℂ p_star (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))))) :
    dirichletDomainSubmodule volume U p m →ₗ[ℂ]
      Lp ℂ p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) where
  toFun u := (ContinuousLinearMap.mul ℂ ℂ).holder p q_lp (S u.1)
  map_add' u₁ u₂ := by
    change (ContinuousLinearMap.mul ℂ ℂ).holder p q_lp (S (u₁.1 + u₂.1)) = _
    rw [map_add, (ContinuousLinearMap.mul ℂ ℂ).holder_add_right]
  map_smul' c u := by
    change (ContinuousLinearMap.mul ℂ ℂ).holder p q_lp (S (c • u.1)) = _
    rw [map_smul, (ContinuousLinearMap.mul ℂ ℂ).holder_smul_right, RingHom.id_apply]

private lemma mulEmbeddingOpₗ_apply {N m : ℕ} (U : Opens (EuclideanSpace ℝ (Fin N)))
    (r₀ p_star p : ℝ≥0∞) [Fact (1 ≤ p_star)] [Fact (1 ≤ p)] [ENNReal.HolderTriple r₀ p_star p]
    (q_lp : Lp ℂ r₀ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (S : ComplexWkp volume U p (2 * m) →L[ℂ]
      Lp ℂ p_star (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (u : dirichletDomainSubmodule volume U p m) :
    mulEmbeddingOpₗ U r₀ p_star p q_lp S u =
      (ContinuousLinearMap.mul ℂ ℂ).holder p q_lp (S u.1) := rfl

private lemma coeFn_shiftedDirichletOpₗ_sub_ae {N m : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))))) (ζ : ℝ)
    (Q : dirichletDomainSubmodule volume U p m →ₗ[ℂ]
      Lp ℂ p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (u : dirichletDomainSubmodule volume U p m) {g : EuclideanSpace ℝ (Fin N) → ℂ}
    (hQ : (Q u : EuclideanSpace ℝ (Fin N) → ℂ)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))] g) :
    (((shiftedDirichletOpₗ U p a ha ζ - Q) u :
        Lp ℂ p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))))) : _ → ℂ)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ ((ellipticOpLpL U p m a ha u.1 : _ → ℂ) x +
        (ζ : ℂ) * (ComplexWkp.toLp u.1 : _ → ℂ) x) - g x := by
  let L_u := ellipticOpLpL U p m a ha u.1
  let Z_u := (ζ : ℂ) • ComplexWkp.toLp u.1
  rw [show (shiftedDirichletOpₗ U p a ha ζ - Q) u = (L_u + Z_u) - Q u from rfl]
  filter_upwards [Lp.coeFn_sub (L_u + Z_u) (Q u), Lp.coeFn_add L_u Z_u,
    Lp.coeFn_smul (ζ : ℂ) (ComplexWkp.toLp u.1), hQ] with x hsub hadd hsm hg
  rw [hsub, Pi.sub_apply, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hg]

private lemma coeFn_shiftedDirichletOpₗ_ae {N m : ℕ}
    (U : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (ζ : ℝ) (u : dirichletDomainSubmodule volume U p m) :
    ((ellipticOpLpL U p m a ha u.1 + (ζ : ℂ) • ComplexWkp.toLp u.1 :
        Lp ℂ p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))))) : _ → ℂ)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))]
      fun x ↦ (ellipticOpLpL U p m a ha u.1 : _ → ℂ) x +
        (ζ : ℂ) * (ComplexWkp.toLp u.1 : _ → ℂ) x := by
  filter_upwards [Lp.coeFn_add (ellipticOpLpL U p m a ha u.1) ((ζ : ℂ) • ComplexWkp.toLp u.1),
    Lp.coeFn_smul (ζ : ℂ) (ComplexWkp.toLp u.1)] with x hadd hsm
  rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]

private def dirichletMonoExp {N m : ℕ} {U : Opens (EuclideanSpace ℝ (Fin N))}
    (hU : volume (U : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤)
    {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (hp : p₁ ≤ p₂)
    (y : dirichletDomainSubmodule volume U p₂ m) : dirichletDomainSubmodule volume U p₁ m :=
  ⟨complexWkpMonoExpL hU hp (2 * m) y.1,
    mem_dirichletDomainSubmodule_iff.2
      ((mem_dirichletDomainSubmodule_iff.1 y.2).complexWkpMonoExpL hU hp)⟩

private lemma ellipticOpLpL_dirichletMonoExp_ae {N m : ℕ}
    {U : Opens (EuclideanSpace ℝ (Fin N))} (hU : volume (U : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤)
    {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (hp : p₁ ≤ p₂)
    (a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (ha : ∀ α, MultiIndex.degree α ≤ 2 * m →
      MemLp (a α) ⊤ (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))))
    (y : dirichletDomainSubmodule volume U p₂ m) :
    (ellipticOpLpL U p₁ m a ha (dirichletMonoExp hU hp y).1 : _ → ℂ)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))]
      ellipticOpLpL U p₂ m a ha y.1 := by
  have hy_ae := toLp_complexWkpMonoExpL_ae hU hp (2 * m) y.1
  have hall : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))),
      ∀ α : {α // α ∈ multiIndicesLe N (2 * m)},
      (weakMultiDeriv α.1 (mem_multiIndicesLe.1 α.2) (dirichletMonoExp hU hp y).1 : _ → ℂ) x =
        (weakMultiDeriv α.1 (mem_multiIndicesLe.1 α.2) y.1 : _ → ℂ) x :=
    ae_all_iff.2 fun α ↦
      weakMultiDeriv_congr_ae (dirichletMonoExp hU hp y).1 y.1 hy_ae α.1 (mem_multiIndicesLe.1 α.2)
  filter_upwards [coeFn_ellipticOpLpL_ae U p₁ m a ha (dirichletMonoExp hU hp y).1,
    coeFn_ellipticOpLpL_ae U p₂ m a ha y.1, hall] with x h1 h2 hx
  rw [h1, h2]; congr 1; exact Finset.sum_congr rfl fun α _ ↦ by rw [hx α]

private lemma exists_kato_bijective_dirichlet_ball
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N) (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r)
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (ha_bdd : ∀ α, MultiIndex.degree α ≤ 2 * m → MemLp (a α) ⊤ (volume.restrict (Metric.ball x₀ r)))
    {ζ t : ℝ} (ht1 : 1 < t) [Fact (1 ≤ ENNReal.ofReal t)] (htN : t < (N : ℝ) / (2 * (m : ℝ)))
    (R_t : Lp ℂ (ENNReal.ofReal t) (volume.restrict (Metric.ball x₀ r)) →L[ℂ]
      dirichletDomainSubmodule volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ (ENNReal.ofReal t) m)
    (hRt_right : ∀ f,
      ellipticOpLpL ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ (ENNReal.ofReal t) m a ha_bdd (R_t f).1 +
        (ζ : ℂ) • ComplexWkp.toLp (R_t f).1 = f)
    (hRt_left : ∀ u,
      R_t (ellipticOpLpL ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ (ENNReal.ofReal t) m a ha_bdd u.1 +
        (ζ : ℂ) • ComplexWkp.toLp u.1) = u) :
    ∃ C_t : ℝ, 0 < C_t ∧
      ∀ {qε : EuclideanSpace ℝ (Fin N) → ℂ}
        (hqε : MemLp qε (ENNReal.ofReal ((N : ℝ) / (2 * (m : ℝ))))
          (volume.restrict (Metric.ball x₀ r))), ‖hqε.toLp qε‖ ≤ C_t →
        ∃ Q_t : dirichletDomainSubmodule volume
            ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ (ENNReal.ofReal t) m →ₗ[ℂ]
            Lp ℂ (ENNReal.ofReal t) (volume.restrict (Metric.ball x₀ r)),
          Function.Bijective (shiftedDirichletOpₗ ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
            (ENNReal.ofReal t) a ha_bdd ζ - Q_t) ∧
          ∀ u, (Q_t u : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume.restrict (Metric.ball x₀ r)]
            fun x ↦ qε x * (ComplexWkp.toLp u.1 : _ → ℂ) x := by
  have hN1 : 1 ≤ N := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN1
  have ht_pos : 0 < t := zero_lt_one.trans ht1
  have h2mt : 2 * (m : ℝ) * t < (N : ℝ) := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).1 htN; linarith
  let B_open : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  let et := ENNReal.ofReal t
  let er₀ := ENNReal.ofReal ((N : ℝ) / (2 * (m : ℝ)))
  have hr₀1 : 1 < (N : ℝ) / (2 * (m : ℝ)) := (one_lt_div (by positivity)).2 (by exact_mod_cast hN)
  have : Fact (1 ≤ er₀) := ⟨ENNReal.one_le_ofReal.2 hr₀1.le⟩
  let t_star : ℝ := (N : ℝ) * t / ((N : ℝ) - 2 * (m : ℝ) * t)
  have ht_star_ge1 : 1 ≤ t_star := by rw [le_div_iff₀ (sub_pos.2 h2mt)]; nlinarith
  let et_star := ENNReal.ofReal t_star
  have : Fact (1 ≤ et_star) := ⟨ENNReal.one_le_ofReal.2 ht_star_ge1⟩
  obtain ⟨S_t, hS_t⟩ := exists_ballComplexSobolevLpEmbeddingL hN1 (2 * m)
    (p := et) (q := et_star) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (by simpa [et, ENNReal.toReal_ofReal ht_pos.le] using h2mt)
    (by simp [et, et_star, t_star, ENNReal.toReal_ofReal ht_pos.le,
      ENNReal.toReal_ofReal (zero_le_one.trans ht_star_ge1)]) x₀ hr
  have hht_t : ENNReal.HolderTriple er₀ et_star et := ⟨by
    have hr₀_pos : 0 < (N : ℝ) / (2 * (m : ℝ)) := by positivity
    have ht_star_pos : 0 < t_star := zero_lt_one.trans_le ht_star_ge1
    have hden : (N : ℝ) - 2 * (m : ℝ) * t ≠ 0 := (sub_pos.2 h2mt).ne'
    rw [← ENNReal.ofReal_inv_of_pos hr₀_pos, ← ENNReal.ofReal_inv_of_pos ht_star_pos,
      ← ENNReal.ofReal_inv_of_pos ht_pos,
      ← ENNReal.ofReal_add (inv_nonneg.2 hr₀_pos.le) (inv_nonneg.2 ht_star_pos.le)]
    congr 1; dsimp [t_star]; field_simp [hN_pos.ne', hm_pos.ne', ht_pos.ne', hden]; ring⟩
  let Bmul : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ
  let K_t : ℝ := ‖Bmul‖ * ‖S_t‖ * ‖R_t‖
  have hKt0 : 0 ≤ K_t :=
    mul_nonneg (mul_nonneg (norm_nonneg Bmul) (norm_nonneg S_t)) (norm_nonneg R_t)
  let C_t : ℝ := 1 / (2 * (K_t + 1))
  have hCt_pos : 0 < C_t := by dsimp [C_t]; positivity
  refine ⟨C_t, hCt_pos, fun {qε} hqε hqε_norm ↦ ?_⟩
  let T_t := shiftedDirichletOpₗ (m := m) B_open et a ha_bdd ζ
  let Q_t := mulEmbeddingOpₗ (m := m) B_open er₀ et_star et (hqε.toLp qε) S_t
  refine ⟨Q_t, ?_, fun u ↦ ?_⟩
  · refine kato_thm_iv_1_16_bijective T_t Q_t R_t
      (fun f ↦ by rw [show T_t (R_t f) = _ from shiftedDirichletOpₗ_apply _ _ _ _ _ _, hRt_right])
      (fun u ↦ by rw [show T_t u = _ from shiftedDirichletOpₗ_apply _ _ _ _ _ _, hRt_left])
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) fun u ↦ ?_
    have h1 : ‖Q_t u‖ ≤ ‖Bmul‖ * ‖hqε.toLp qε‖ * ‖S_t u.1‖ := by
      rw [show Q_t u = Bmul.holder et (hqε.toLp qε) (S_t u.1) from
        mulEmbeddingOpₗ_apply B_open er₀ et_star et (hqε.toLp qε) S_t u]
      exact Bmul.norm_holder_apply_apply_le (hqε.toLp qε) (S_t u.1)
    have h3 : ‖u.1‖ ≤ ‖R_t‖ * ‖T_t u‖ := by
      calc ‖u.1‖ = ‖R_t (T_t u)‖ := by
            rw [show T_t u = _ from shiftedDirichletOpₗ_apply _ _ _ _ _ u, hRt_left u]; rfl
        _ ≤ ‖R_t‖ * ‖T_t u‖ := R_t.le_opNorm (T_t u)
    have hKC : K_t * C_t ≤ 1 / 2 := by
      dsimp [C_t]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc ‖Q_t u‖
        ≤ (‖Bmul‖ * ‖hqε.toLp qε‖) * (‖S_t‖ * ‖u.1‖) :=
          h1.trans (mul_le_mul_of_nonneg_left (S_t.le_opNorm u.1)
            (mul_nonneg (norm_nonneg Bmul) (norm_nonneg _)))
      _ ≤ (‖Bmul‖ * C_t) * (‖S_t‖ * (‖R_t‖ * ‖T_t u‖)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hqε_norm (norm_nonneg Bmul))
            (mul_le_mul_of_nonneg_left h3 (norm_nonneg S_t))
            (mul_nonneg (norm_nonneg S_t) (norm_nonneg u.1))
            (mul_nonneg (norm_nonneg Bmul) hCt_pos.le)
      _ = (K_t * C_t) * ‖T_t u‖ := by dsimp [K_t]; ring
      _ ≤ (1 / 2 : ℝ) * ‖T_t u‖ := mul_le_mul_of_nonneg_right hKC (norm_nonneg _)
  · rw [show Q_t u = Bmul.holder et (hqε.toLp qε) (S_t u.1) from
      mulEmbeddingOpₗ_apply B_open er₀ et_star et (hqε.toLp qε) S_t u]
    filter_upwards [Bmul.coeFn_holder (r := et) (hqε.toLp qε) (S_t u.1),
      hqε.coeFn_toLp, hS_t u.1] with x h1 h2 h3
    simpa [Bmul, h2, h3] using h1

private lemma prop_observation_dirichlet_ball_step
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hell : IsStronglyElliptic Ω m a) (hcoeff : HasStandingCoeffAssumptions Ω m a)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) (hB : Metric.closedBall x₀ r ⊆ Ω)
    {p s q : ℝ} (hp1 : 1 < p) (hps : p < s) (hsq : s ≤ q) (hqN : q < (N : ℝ) / (2 * (m : ℝ)))
    (hsp_star : s ≤ (N : ℝ) * p / ((N : ℝ) - 2 * (m : ℝ) * p))
    (v : @dirichletDomainSubmodule _ _ _ _ _ _ volume _ ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
      (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp1.le⟩ m)
    (hdecomp : ∀ ε : ℝ, 0 < ε → ∃ qε : EuclideanSpace ℝ (Fin N) → ℂ,
      MemLp qε (ENNReal.ofReal ((N : ℝ) / (2 * (m : ℝ)))) (volume.restrict (Metric.ball x₀ r)) ∧
      eLpNorm qε (ENNReal.ofReal ((N : ℝ) / (2 * (m : ℝ)))) (volume.restrict (Metric.ball x₀ r)) <
        ENNReal.ofReal ε ∧
      MemLp (fun x ↦ (-1 : ℂ) ^ m * (∑ α ∈ (multiIndicesLe N (2 * m)).attach, a α.1 x *
          (@weakMultiDeriv N volume _ ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
            (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp1.le⟩ α.1 (2 * m)
            (mem_multiIndicesLe.1 α.2) v.1 : EuclideanSpace ℝ (Fin N) → ℂ) x) -
        qε x * (@ComplexWkp.toLp _ _ _ _ _ _ volume _ ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
          (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp1.le⟩ (2 * m) v.1 :
            EuclideanSpace ℝ (Fin N) → ℂ) x)
        (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ r))) :
    ∃ vs : @dirichletDomainSubmodule _ _ _ _ _ _ volume _ ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
        (ENNReal.ofReal s) ⟨ENNReal.one_le_ofReal.2 (hp1.trans hps).le⟩ m,
      (@ComplexWkp.toLp _ _ _ _ _ _ volume _ ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
        (ENNReal.ofReal s) ⟨ENNReal.one_le_ofReal.2 (hp1.trans hps).le⟩ (2 * m) vs.1 :
          EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume.restrict (Metric.ball x₀ r)]
        (@ComplexWkp.toLp _ _ _ _ _ _ volume _ ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
          (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp1.le⟩ (2 * m) v.1 :
            EuclideanSpace ℝ (Fin N) → ℂ) := by
  have hN1 : 1 ≤ N := by omega
  have hs1 : 1 < s := hp1.trans hps
  have hsN : s < (N : ℝ) / (2 * (m : ℝ)) := hsq.trans_lt hqN
  have hpN : p < (N : ℝ) / (2 * (m : ℝ)) := hps.trans hsN
  have h2mp : 2 * (m : ℝ) * p < (N : ℝ) := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).1 hpN; linarith
  let B_open : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  let μB := volume.restrict (Metric.ball x₀ r)
  have hB_fin : volume (B_open : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤ := measure_ball_lt_top.ne
  have : IsFiniteMeasure μB := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  rw [hasStandingCoeffAssumptions_def] at hcoeff
  have ha_bdd : ∀ α, MultiIndex.degree α ≤ 2 * m → MemLp (a α) ⊤ μB :=
    fun α hα ↦ hcoeff.1 α hα B_open (isCompactlyContained_ball hB)
  have ha_cont : ∀ α, MultiIndex.degree α = 2 * m → ContinuousOn (a α) (Metric.closedBall x₀ r) :=
    fun α hα ↦ (hcoeff.2 α hα).mono hB
  have hell_B : IsStronglyEllipticOn (Metric.ball x₀ r) m a :=
    ((isStronglyElliptic_iff_isStronglyEllipticOn Ω m a).1 hell).mono
      (Metric.ball_subset_closedBall.trans hB)
  let ep := ENNReal.ofReal p
  let es := ENNReal.ofReal s
  have : Fact (1 ≤ ep) := ⟨ENNReal.one_le_ofReal.2 hp1.le⟩
  have : Fact (1 ≤ es) := ⟨ENNReal.one_le_ofReal.2 hs1.le⟩
  have hep1 : 1 < ep := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hp1
  have hes1 : 1 < es := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hs1
  obtain ⟨ζ_p, _, hres_p⟩ := browder_dirichlet_ball_resolvent hN1 hm hep1 ENNReal.ofReal_ne_top
    x₀ hr a ha_bdd ha_cont hell_B
  obtain ⟨ζ_s, _, hres_s⟩ := browder_dirichlet_ball_resolvent hN1 hm hes1 ENNReal.ofReal_ne_top
    x₀ hr a ha_bdd ha_cont hell_B
  let ζ : ℝ := max ζ_p ζ_s
  obtain ⟨R_p, hRp_right, hRp_left⟩ := hres_p ζ (le_max_left _ _)
  obtain ⟨R_s, hRs_right, hRs_left⟩ := hres_s ζ (le_max_right _ _)
  obtain ⟨C_p, hCp, hkato_p⟩ :=
    exists_kato_bijective_dirichlet_ball hm hN x₀ hr ha_bdd hp1 hpN R_p hRp_right hRp_left
  obtain ⟨C_s, hCs, hkato_s⟩ :=
    exists_kato_bijective_dirichlet_ball hm hN x₀ hr ha_bdd hs1 hsN R_s hRs_right hRs_left
  obtain ⟨qε, hqε, heLp, hLv_q⟩ := hdecomp (min C_p C_s) (lt_min hCp hCs)
  have hqε_norm : ‖hqε.toLp qε‖ ≤ min C_p C_s := by
    rw [Lp.norm_toLp]; exact ENNReal.toReal_le_of_le_ofReal (lt_min hCp hCs).le heLp.le
  obtain ⟨Q_p, hbij_p, hQp_ae⟩ := hkato_p hqε (hqε_norm.trans (min_le_left _ _))
  obtain ⟨Q_s, hbij_s, hQs_ae⟩ := hkato_s hqε (hqε_norm.trans (min_le_right _ _))
  obtain ⟨S_p, hS_p⟩ := exists_ballComplexSobolevLpEmbeddingL hN1 (2 * m)
    (p := ep) (q := es) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (by simpa [ep, ENNReal.toReal_ofReal (zero_le_one.trans hp1.le)] using h2mp)
    (by simpa [ep, es, ENNReal.toReal_ofReal (zero_le_one.trans hp1.le),
      ENNReal.toReal_ofReal (zero_le_one.trans hs1.le)] using hsp_star) x₀ hr
  have hv_s : MemLp (ComplexWkp.toLp v.1) es μB := (Lp.memLp (S_p v.1)).ae_eq (hS_p v.1)
  have hf_s : MemLp (fun x ↦ ((-1 : ℂ) ^ m *
        (∑ α ∈ (multiIndicesLe N (2 * m)).attach,
          a α.1 x * (weakMultiDeriv α.1 (mem_multiIndicesLe.1 α.2) v.1 : _ → ℂ) x) -
        qε x * (ComplexWkp.toLp v.1 : _ → ℂ) x) +
      (ζ : ℂ) * (ComplexWkp.toLp v.1 : _ → ℂ) x) es μB :=
    (hLv_q.mono_exponent (ENNReal.ofReal_le_ofReal hsq)).add (hv_s.const_mul (ζ : ℂ))
  obtain ⟨y, hy⟩ := hbij_s.2 (hf_s.toLp _)
  have hep_le_es : ep ≤ es := ENNReal.ofReal_le_ofReal hps.le
  let y_p := dirichletMonoExp hB_fin hep_le_es y
  have hy_ae : (ComplexWkp.toLp y_p.1 : _ → ℂ) =ᵐ[μB] ComplexWkp.toLp y.1 :=
    toLp_complexWkpMonoExpL_ae hB_fin hep_le_es (2 * m) y.1
  have hLy_ae : (ellipticOpLpL B_open ep m a ha_bdd y_p.1 : _ → ℂ) =ᵐ[μB]
      ellipticOpLpL B_open es m a ha_bdd y.1 :=
    ellipticOpLpL_dirichletMonoExp_ae hB_fin hep_le_es a ha_bdd y
  have h_eq_Lp : (shiftedDirichletOpₗ B_open ep a ha_bdd ζ - Q_p) y_p =
      (shiftedDirichletOpₗ B_open ep a ha_bdd ζ - Q_p) v := by
    apply Lp.ext
    have h1 := coeFn_shiftedDirichletOpₗ_sub_ae B_open ep a ha_bdd ζ Q_p y_p (hQp_ae y_p)
    have h2 := coeFn_shiftedDirichletOpₗ_sub_ae B_open es a ha_bdd ζ Q_s y (hQs_ae y)
    have h3 := coeFn_shiftedDirichletOpₗ_sub_ae B_open ep a ha_bdd ζ Q_p v (hQp_ae v)
    have h12 : (((shiftedDirichletOpₗ B_open ep a ha_bdd ζ - Q_p) y_p : Lp ℂ ep μB) : _ → ℂ)
        =ᵐ[μB] (((shiftedDirichletOpₗ B_open es a ha_bdd ζ - Q_s) y : Lp ℂ es μB) : _ → ℂ) := by
      refine h1.trans (EventuallyEq.trans ?_ h2.symm)
      filter_upwards [hLy_ae, hy_ae] with x hLx hyx; rw [hLx, hyx]
    have h23 : (((shiftedDirichletOpₗ B_open es a ha_bdd ζ - Q_s) y : Lp ℂ es μB) : _ → ℂ)
        =ᵐ[μB] (((shiftedDirichletOpₗ B_open ep a ha_bdd ζ - Q_p) v : Lp ℂ ep μB) : _ → ℂ) := by
      rw [hy]; refine hf_s.coeFn_toLp.trans (EventuallyEq.trans ?_ h3.symm)
      filter_upwards [coeFn_ellipticOpLpL_ae B_open ep m a ha_bdd v.1] with x hLv; rw [hLv]; ring
    exact h12.trans h23
  exact ⟨y, hy_ae.symm.trans (by rw [show y_p.1 = v.1 from Subtype.ext_iff.1 (hbij_p.1 h_eq_Lp)])⟩

/-- **Dirichlet Ball Perturbation Regularity Bootstrap.** Let `m ≥ 1`, `N > 2m`,
`1 < p < q < N/(2m)`, and `B = Metric.ball x₀ r` (`r > 0`) with `closedBall x₀ r ⊆ Ω`. If
`v ∈ W^{2m, p}(B) ∩ W^{m, p}_0(B)` satisfies `L v - q_ε v ∈ L^q(B)` with
`‖q_ε‖_{L^{N/(2m)}(B)} < ε` for every `ε > 0`, then `v` coincides almost everywhere on `B` with an
element of `W^{2m, q}(B) ∩ W^{m, q}_0(B)`. -/
theorem prop_observation_dirichlet_ball
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hell : IsStronglyElliptic Ω m a) (hcoeff : HasStandingCoeffAssumptions Ω m a)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) (hB : Metric.closedBall x₀ r ⊆ Ω)
    {p q : ℝ} (hp1 : 1 < p) (hpq : p < q) (hqN : q < (N : ℝ) / (2 * (m : ℝ)))
    (v : @dirichletDomainSubmodule _ _ _ _ _ _ volume _ ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
      (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp1.le⟩ m)
    (hdecomp : ∀ ε : ℝ, 0 < ε → ∃ qε : EuclideanSpace ℝ (Fin N) → ℂ,
      MemLp qε (ENNReal.ofReal ((N : ℝ) / (2 * (m : ℝ)))) (volume.restrict (Metric.ball x₀ r)) ∧
      eLpNorm qε (ENNReal.ofReal ((N : ℝ) / (2 * (m : ℝ))))
        (volume.restrict (Metric.ball x₀ r)) < ENNReal.ofReal ε ∧
      MemLp (fun x ↦ (-1 : ℂ) ^ m * (∑ α ∈ (multiIndicesLe N (2 * m)).attach, a α.1 x *
          (@weakMultiDeriv N volume _ ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
            (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp1.le⟩ α.1 (2 * m)
            (mem_multiIndicesLe.1 α.2) v.1 : EuclideanSpace ℝ (Fin N) → ℂ) x) -
        qε x * (@ComplexWkp.toLp _ _ _ _ _ _ volume _ ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
          (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp1.le⟩ (2 * m) v.1 :
            EuclideanSpace ℝ (Fin N) → ℂ) x)
        (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ r))) :
    ∃ vq : @dirichletDomainSubmodule _ _ _ _ _ _ volume _ ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
        (ENNReal.ofReal q) ⟨ENNReal.one_le_ofReal.2 (hp1.trans hpq).le⟩ m,
      (@ComplexWkp.toLp _ _ _ _ _ _ volume _ ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
        (ENNReal.ofReal q) ⟨ENNReal.one_le_ofReal.2 (hp1.trans hpq).le⟩ (2 * m) vq.1 :
          EuclideanSpace ℝ (Fin N) → ℂ)
        =ᵐ[volume.restrict (Metric.ball x₀ r)]
        (@ComplexWkp.toLp _ _ _ _ _ _ volume _ ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
          (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp1.le⟩ (2 * m) v.1 :
            EuclideanSpace ℝ (Fin N) → ℂ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  let B_open : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  let μB := volume.restrict (Metric.ball x₀ r)
  let δ : ℝ := (2 * (m : ℝ)) / (N : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hmain : ∀ (k : ℕ) {p₀ : ℝ} (hp₀1 : 1 < p₀) (hp₀q : p₀ < q), p₀⁻¹ - q⁻¹ ≤ (k : ℝ) * δ →
      ∀ (v₀ : @dirichletDomainSubmodule _ _ _ _ _ _ volume _ B_open
          (ENNReal.ofReal p₀) ⟨ENNReal.one_le_ofReal.2 hp₀1.le⟩ m),
        (∀ ε : ℝ, 0 < ε → ∃ qε : EuclideanSpace ℝ (Fin N) → ℂ,
          MemLp qε (ENNReal.ofReal ((N : ℝ) / (2 * (m : ℝ)))) μB ∧
          eLpNorm qε (ENNReal.ofReal ((N : ℝ) / (2 * (m : ℝ)))) μB < ENNReal.ofReal ε ∧
          MemLp (fun x ↦ (-1 : ℂ) ^ m * (∑ α ∈ (multiIndicesLe N (2 * m)).attach, a α.1 x *
              (@weakMultiDeriv N volume _ B_open (ENNReal.ofReal p₀)
                ⟨ENNReal.one_le_ofReal.2 hp₀1.le⟩ α.1 (2 * m) (mem_multiIndicesLe.1 α.2) v₀.1 :
                  _ → ℂ) x) -
            qε x * (@ComplexWkp.toLp _ _ _ _ _ _ volume _ B_open (ENNReal.ofReal p₀)
              ⟨ENNReal.one_le_ofReal.2 hp₀1.le⟩ (2 * m) v₀.1 : _ → ℂ) x) (ENNReal.ofReal q) μB) →
        ∃ vq : @dirichletDomainSubmodule _ _ _ _ _ _ volume _ B_open
            (ENNReal.ofReal q) ⟨ENNReal.one_le_ofReal.2 (hp₀1.trans hp₀q).le⟩ m,
          (@ComplexWkp.toLp _ _ _ _ _ _ volume _ B_open (ENNReal.ofReal q)
            ⟨ENNReal.one_le_ofReal.2 (hp₀1.trans hp₀q).le⟩ (2 * m) vq.1 : _ → ℂ) =ᵐ[μB]
            (@ComplexWkp.toLp _ _ _ _ _ _ volume _ B_open (ENNReal.ofReal p₀)
              ⟨ENNReal.one_le_ofReal.2 hp₀1.le⟩ (2 * m) v₀.1 : _ → ℂ) := by
    intro k
    induction k with
    | zero =>
      intro p₀ hp₀1 hp₀q hgap
      have := inv_strictAnti₀ (zero_lt_one.trans hp₀1) hp₀q; simp at hgap; linarith
    | succ k ih =>
      intro p₀ hp₀1 hp₀q hgap v₀ hv₀_decomp
      by_cases hcase : q ≤ (N : ℝ) * p₀ / ((N : ℝ) - 2 * (m : ℝ) * p₀)
      · exact prop_observation_dirichlet_ball_step hm hN hell hcoeff x₀ hr hB
          hp₀1 hp₀q le_rfl hqN hcase v₀ hv₀_decomp
      · push Not at hcase
        let p' : ℝ := (N : ℝ) * p₀ / ((N : ℝ) - 2 * (m : ℝ) * p₀)
        have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀1
        have h2mp₀ : 2 * (m : ℝ) * p₀ < (N : ℝ) := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).1 (hp₀q.trans hqN); linarith
        have hden : 0 < (N : ℝ) - 2 * (m : ℝ) * p₀ := sub_pos.2 h2mp₀
        have hp₀_lt_p' : p₀ < p' := by
          dsimp [p']; rw [lt_div_iff₀ hden]
          have : 0 < 2 * (m : ℝ) * p₀ * p₀ := by positivity
          nlinarith
        have hp'1 : 1 < p' := hp₀1.trans hp₀_lt_p'
        obtain ⟨vp', hvp'_ae⟩ := prop_observation_dirichlet_ball_step hm hN hell hcoeff x₀ hr hB
          hp₀1 hp₀_lt_p' hcase.le hqN le_rfl v₀ hv₀_decomp
        have hp'_inv : p'⁻¹ = p₀⁻¹ - δ := by
          dsimp [p', δ]; field_simp [hN_pos.ne', hp₀_pos.ne', hden.ne']
        have hgap' : p'⁻¹ - q⁻¹ ≤ (k : ℝ) * δ := by rw [hp'_inv]; push_cast at hgap; linarith
        obtain ⟨vq, hvq_ae⟩ := ih hp'1 hcase hgap' vp' fun ε hε ↦ by
          obtain ⟨qε, hqε, heLp, hLv₀⟩ := hv₀_decomp ε hε
          refine ⟨qε, hqε, heLp, hLv₀.ae_eq ?_⟩
          have : Fact (1 ≤ ENNReal.ofReal p₀) := ⟨ENNReal.one_le_ofReal.2 hp₀1.le⟩
          have : Fact (1 ≤ ENNReal.ofReal p') := ⟨ENNReal.one_le_ofReal.2 hp'1.le⟩
          have hall : ∀ᵐ x ∂μB, ∀ α : {α // α ∈ multiIndicesLe N (2 * m)},
              (@weakMultiDeriv N volume _ B_open (ENNReal.ofReal p₀) _
                α.1 (2 * m) (mem_multiIndicesLe.1 α.2) v₀.1 : _ → ℂ) x =
              (@weakMultiDeriv N volume _ B_open (ENNReal.ofReal p') _
                α.1 (2 * m) (mem_multiIndicesLe.1 α.2) vp'.1 : _ → ℂ) x :=
            ae_all_iff.2 fun α ↦
              weakMultiDeriv_congr_ae v₀.1 vp'.1 hvp'_ae.symm α.1 (mem_multiIndicesLe.1 α.2)
          filter_upwards [hall, hvp'_ae] with x hx hvx
          rw [hvx, Finset.sum_congr rfl fun α _ ↦ by rw [hx α]]
        exact ⟨vq, hvq_ae.trans hvp'_ae⟩
  let k : ℕ := Nat.ceil ((p⁻¹ - q⁻¹) / δ)
  exact hmain k hp1 hpq ((div_le_iff₀ hδ_pos).1 (Nat.le_ceil _)) v hdecomp

end DirichletBallObservation

section BrezisKatoGainLemma

private lemma lem2_ball_upgrade
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N) {p : ℝ} (hp : 1 < p) (h2mp : 2 * (m : ℝ) * p < (N : ℝ))
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hell : IsStronglyElliptic Ω m a) (hcoeff : HasStandingCoeffAssumptions Ω m a)
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hsol : IsStrongSolution Ω p m a g u) (hpot : HasBrezisKatoPotentialBound Ω m g u)
    {s q_out : ℝ} (hps : p < s) (hsN : s < (N : ℝ) / (2 * (m : ℝ)))
    (hsp1 : s ≤ (N : ℝ) * p / ((N : ℝ) - p)) (hq1 : 1 ≤ q_out)
    (hqs : q_out ≤ (N : ℝ) * s / ((N : ℝ) - 2 * (m : ℝ) * s)) :
    MemComplexLpLoc Ω (ENNReal.ofReal q_out) u := by
  have hN1 : 1 ≤ N := by omega
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm
  have hs1 : 1 < s := hp.trans hps
  have hp_lt_N : p < (N : ℝ) := by nlinarith
  have h2ms : 2 * (m : ℝ) * s < (N : ℝ) := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).1 hsN; linarith
  have hr₀1 : 1 < (N : ℝ) / (2 * (m : ℝ)) := (one_lt_div (by positivity)).2 (by exact_mod_cast hN)
  let ep := ENNReal.ofReal p
  let es := ENNReal.ofReal s
  let eq_ := ENNReal.ofReal q_out
  let er₀ := ENNReal.ofReal ((N : ℝ) / (2 * (m : ℝ)))
  have : Fact (1 ≤ ep) := ⟨ENNReal.one_le_ofReal.2 hp.le⟩
  have : Fact (1 ≤ es) := ⟨ENNReal.one_le_ofReal.2 hs1.le⟩
  have : Fact (1 ≤ eq_) := ⟨ENNReal.one_le_ofReal.2 hq1⟩
  have : ENNReal.HolderTriple ⊤ (ENNReal.ofReal s) (ENNReal.ofReal s) := ⟨by simp⟩
  classical
  have hg_meas_Ω := hsol.aestronglyMeasurable_comp hcoeff
  rcases (isStrongSolution_def Ω p m a g u).1 hsol with ⟨_, hu, hLu_eq⟩
  rcases (hasBrezisKatoPotentialBound_def Ω m g u).1 hpot with ⟨pot, hpot0, hpot_lp, hpot_bd⟩
  have hcoeff_pair := (hasStandingCoeffAssumptions_def Ω m a).1 hcoeff
  rw [memComplexLpLoc_iff_forall_ball]
  intro x₀ r₀ hr₀ hB₀
  obtain ⟨r, η, hr₀r, hBr, hη_cd, hη_top, hη_one, hη_cpt, hη_tsupp⟩ :=
    exists_larger_closedBall_and_cutoff x₀ hr₀ hB₀
  have hr : 0 < r := hr₀.trans hr₀r
  let B_open : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  have hBC : IsCompactlyContained B_open Ω := isCompactlyContained_ball hBr
  let μB := volume.restrict (Metric.ball x₀ r)
  have : IsFiniteMeasure μB := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have ha_bdd : ∀ α, MultiIndex.degree α ≤ 2 * m → MemLp (a α) ⊤ μB :=
    fun α hα ↦ hcoeff_pair.1 α hα B_open hBC
  obtain ⟨w, hw⟩ := hu B_open hBC
  obtain ⟨v₀, hv₀_mem, hv₀_ae⟩ := exists_mem_complexWkp0Submodule_toLp_ae_eq_mul
    ENNReal.ofReal_ne_top hη_cd hη_cpt hη_tsupp (2 * m) w
  let v : dirichletDomainSubmodule volume B_open ep m :=
    ⟨v₀, mem_dirichletDomainSubmodule_iff.2
      (hasZeroDirichletTraceM_of_mem_complexWkp0Submodule m (Nat.le_mul_of_pos_left m two_pos)
        hv₀_mem)⟩
  let aTilde : EuclideanSpace ℝ (Fin N) → ℂ := fun x ↦ if 1 < ‖u x‖ then g x (u x) / u x else 0
  let b : EuclideanSpace ℝ (Fin N) → ℂ := fun x ↦ if ‖u x‖ ≤ 1 then g x (u x) else 0
  have hg_split : ∀ x, g x (u x) = aTilde x * u x + b x := fun x ↦ by
    dsimp [aTilde, b]; split_ifs with hgt hle
    · linarith
    · have hunz : u x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hgt; linarith
      rw [div_mul_cancel₀ _ hunz, add_zero]
    · rw [zero_mul, zero_add]
    · linarith
  have h2pot_B : MemLp (fun x ↦ (2 : ℝ) * pot x) er₀ μB :=
    ((hpot_lp B_open hBC).norm.ae_eq (Filter.Eventually.of_forall fun x ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (hpot0 x)])).const_mul 2
  have hg_meas_B : AEStronglyMeasurable (fun x ↦ g x (u x)) μB :=
    hg_meas_Ω.mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.2 hBC.le) le_rfl)
  have hu_meas_B : AEStronglyMeasurable u μB :=
    ((Lp.memLp (ComplexWkp.toLp w)).ae_eq hw).aestronglyMeasurable
  have haTilde_meas : AEStronglyMeasurable aTilde μB :=
    AEStronglyMeasurable.piecewise (hu_meas_B.norm.aemeasurable.nullMeasurable measurableSet_Ioi)
      (hg_meas_B.aemeasurable.div hu_meas_B.aemeasurable).aestronglyMeasurable.restrict
      aestronglyMeasurable_const.restrict
  have hb_meas : AEStronglyMeasurable b μB :=
    AEStronglyMeasurable.piecewise (hu_meas_B.norm.aemeasurable.nullMeasurable measurableSet_Iic)
      hg_meas_B.restrict aestronglyMeasurable_const.restrict
  have hpot_bd_B : ∀ᵐ x ∂μB, ‖g x (u x)‖ ≤ pot x * (1 + ‖u x‖) :=
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hBC.le) hpot_bd
  have haTilde_lp : MemLp aTilde er₀ μB := h2pot_B.of_le haTilde_meas <| by
    filter_upwards [hpot_bd_B] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (hpot0 x))]; dsimp [aTilde]; split_ifs with hgt
    · rw [norm_div, div_le_iff₀ (zero_lt_one.trans hgt)]; nlinarith [hpot0 x]
    · rw [norm_zero]; exact mul_nonneg zero_le_two (hpot0 x)
  have hb_lp : MemLp b er₀ μB := h2pot_B.of_le hb_meas <| by
    filter_upwards [hpot_bd_B] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (hpot0 x))]; dsimp [b]; split_ifs with hle
    · nlinarith [hpot0 x]
    · rw [norm_zero]; exact mul_nonneg zero_le_two (hpot0 x)
  have hv_l1 : MemLp (ComplexWkp.toLp v.1) 1 μB :=
    (Lp.memLp (ComplexWkp.toLp v.1)).mono_exponent (Fact.out : 1 ≤ ep)
  have hF_lp := memLp_cutoff_commutator_ball hN1 hp.le hp_lt_N hs1.le hsp1 x₀ hr ha_bdd hη_cd w
  have hLu_B : diffOpLocalApply m a hu =ᵐ[μB] fun x ↦ g x (u x) :=
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hBC.le) hLu_eq
  obtain ⟨vs, hvs_ae⟩ := prop_observation_dirichlet_ball hm hN hell hcoeff x₀ hr hBr
    hp hps hsN v fun ε hε ↦ by
      obtain ⟨qε, fhat, hqε_lp, hfhat_top, hqε_norm, hsplit_v⟩ :=
        lem1_exists_lp_linfty_decomp hr₀1.le haTilde_lp hv_l1 hε
      refine ⟨qε, hqε_lp, hqε_norm,
        (((hfhat_top.mono_exponent le_top).add
          (hη_top.mul (hb_lp.mono_exponent (ENNReal.ofReal_le_ofReal hsN.le)))).add hF_lp).ae_eq ?_⟩
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
        coeFn_ellipticOpLpL_ae B_open ep m a ha_bdd v.1,
        ellipticOpLpL_cutoff_ae_eq B_open ep m a ha_bdd hη_cd hv₀_ae,
        ellipticOpLpL_ae_eq_diffOpLocalApply hu hBC ha_bdd w hw,
        hLu_B, hv₀_ae, hw] with x hxB hv_op hv_cut hw_op hLux hvx hwx
      have hvu : (ComplexWkp.toLp v.1 : _ → ℂ) x = (η x : ℂ) * u x := by
        change (ComplexWkp.toLp v₀ : _ → ℂ) x = _; rw [hvx, hwx]
      have hfhat_eq : fhat x = aTilde x * (ComplexWkp.toLp v.1 : _ → ℂ) x -
          qε x * (ComplexWkp.toLp v.1 : _ → ℂ) x := by linear_combination -(hsplit_v x hxB)
      change (fhat x + (η x : ℂ) * b x) + _ = _
      rw [← hv_op]
      change _ = (ellipticOpLpL B_open ep m a ha_bdd v₀ : _ → ℂ) x -
        qε x * (ComplexWkp.toLp v.1 : _ → ℂ) x
      rw [hv_cut, hw_op, hLux, hg_split x, hfhat_eq, hvu]; ring
  have hsub_ball : Metric.ball x₀ r₀ ⊆ Metric.ball x₀ r := Metric.ball_subset_ball hr₀r.le
  obtain ⟨S, hS⟩ := exists_ballComplexSobolevLpEmbeddingL hN1 (2 * m)
    (p := es) (q := eq_) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (by simpa [es, ENNReal.toReal_ofReal (zero_le_one.trans hs1.le), Nat.cast_mul] using h2ms)
    (by simpa [es, eq_, ENNReal.toReal_ofReal (zero_le_one.trans hs1.le),
      ENNReal.toReal_ofReal (zero_le_one.trans hq1), Nat.cast_mul] using hqs) x₀ hr
  refine ((Lp.memLp (S vs.1)).mono_measure (Measure.restrict_mono hsub_ball le_rfl)).ae_eq ?_
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
    ae_restrict_of_ae_restrict_of_subset hsub_ball (hS vs.1),
    ae_restrict_of_ae_restrict_of_subset hsub_ball hvs_ae,
    ae_restrict_of_ae_restrict_of_subset hsub_ball hv₀_ae,
    ae_restrict_of_ae_restrict_of_subset hsub_ball hw] with x hx₀ h0 h1 h2 h3
  rw [h0, h1]; change (ComplexWkp.toLp v₀ : _ → ℂ) x = u x
  rw [h2, hη_one x (Metric.ball_subset_closedBall hx₀), Complex.ofReal_one, one_mul, h3]

/-- **Subcritical Brezis–Kato Integrability Gain for Strong Solutions.** If `m ≥ 1`, `N > 2m`,
`1 < p < N / (2m + 1)`, and `u ∈ W^{2m, p}_loc(Ω)` is a strong solution of `Lu = g(x, u)` in `Ω`
satisfying a Brezis–Kato `L^{N/(2m)}_loc` potential bound, then
`u ∈ L^{Np / (N - (2m + 1)p)}_loc(Ω)`. -/
theorem lem2_strongSolution_subcritical
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N) {p : ℝ} (hp : 1 < p)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hell : IsStronglyElliptic Ω m a) (hcoeff : HasStandingCoeffAssumptions Ω m a)
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hsol : IsStrongSolution Ω p m a g u) (hpot : HasBrezisKatoPotentialBound Ω m g u)
    (hp_sub : p < (N : ℝ) / (2 * (m : ℝ) + 1)) :
    MemComplexLpLoc Ω (ENNReal.ofReal ((N : ℝ) * p / ((N : ℝ) - (2 * (m : ℝ) + 1) * p))) u := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have h2m1p : (2 * (m : ℝ) + 1) * p < (N : ℝ) := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1)).1 hp_sub; linarith
  have hNp_pos : 0 < (N : ℝ) - p := by nlinarith
  let s : ℝ := (N : ℝ) * p / ((N : ℝ) - p)
  have hps : p < s := by dsimp [s]; rw [lt_div_iff₀ hNp_pos]; nlinarith
  have hsN : s < (N : ℝ) / (2 * (m : ℝ)) := by
    dsimp [s]; rw [div_lt_div_iff₀ hNp_pos (by positivity)]; nlinarith
  have h2ms : 2 * (m : ℝ) * s < (N : ℝ) := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).1 hsN; linarith
  have hden_q : 0 < (N : ℝ) - (2 * (m : ℝ) + 1) * p := sub_pos.2 h2m1p
  have hq1 : 1 ≤ (N : ℝ) * p / ((N : ℝ) - (2 * (m : ℝ) + 1) * p) := by
    rw [le_div_iff₀ hden_q]; nlinarith
  have hq_eq : (N : ℝ) * p / ((N : ℝ) - (2 * (m : ℝ) + 1) * p) =
      (N : ℝ) * s / ((N : ℝ) - 2 * (m : ℝ) * s) := by
    have hden_s : (N : ℝ) - 2 * (m : ℝ) * s ≠ 0 := (sub_pos.2 h2ms).ne'
    dsimp [s]; field_simp [hNp_pos.ne', hden_q.ne', hden_s]; ring
  exact lem2_ball_upgrade hm hN hp (by nlinarith) hell hcoeff hsol hpot hps hsN le_rfl hq1 hq_eq.le

/-- **Critical and Supercritical Brezis–Kato Integrability Gain for Strong Solutions.** If `m ≥ 1`,
`N > 2m`, `p ≥ N / (2m + 1)` (`p > 1`), and `u ∈ W^{2m, p}_loc(Ω)` is a strong solution of
`Lu = g(x, u)` in `Ω` satisfying a Brezis–Kato `L^{N/(2m)}_loc` potential bound, then
`u ∈ L^q_loc(Ω)` for every `q ≥ 1`. -/
theorem lem2_strongSolution_supercritical
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N) {p : ℝ} (hp : 1 < p)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hell : IsStronglyElliptic Ω m a) (hcoeff : HasStandingCoeffAssumptions Ω m a)
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hsol : IsStrongSolution Ω p m a g u) (hpot : HasBrezisKatoPotentialBound Ω m g u)
    (hp_sup : (N : ℝ) / (2 * (m : ℝ) + 1) ≤ p) :
    ∀ q : ℝ, 1 ≤ q → MemComplexLpLoc Ω (ENNReal.ofReal q) u := by
  intro q₀ hq₀1
  by_cases h2mp_ge : (N : ℝ) ≤ 2 * (m : ℝ) * p
  · exact hsol.memComplexWkpRealLoc.memComplexLpLoc_of_supercritical hN
      (by simpa [Nat.cast_mul] using h2mp_ge) hq₀1
  · push Not at h2mp_ge
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.2 hm
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    have hp_pos : 0 < p := zero_lt_one.trans hp
    have h2m1p : (N : ℝ) ≤ (2 * (m : ℝ) + 1) * p := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1)).1 hp_sup; linarith
    have hden_2mp : 0 < (N : ℝ) - 2 * (m : ℝ) * p := sub_pos.2 h2mp_ge
    have hNp_pos : 0 < (N : ℝ) - p := by nlinarith
    let q : ℝ := max q₀ ((N : ℝ) * p / ((N : ℝ) - 2 * (m : ℝ) * p) + 1)
    have hq_gt_star : (N : ℝ) * p / ((N : ℝ) - 2 * (m : ℝ) * p) < q :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    let s : ℝ := (N : ℝ) * q / ((N : ℝ) + 2 * (m : ℝ) * q)
    have hden_s : 0 < (N : ℝ) + 2 * (m : ℝ) * q := by positivity
    have hps : p < s := by
      dsimp [s]; rw [lt_div_iff₀ hden_s]; have := (div_lt_iff₀ hden_2mp).1 hq_gt_star; nlinarith
    have hsN : s < (N : ℝ) / (2 * (m : ℝ)) := by
      dsimp [s]; rw [div_lt_div_iff₀ hden_s (by positivity)]; nlinarith
    have hsp1 : s ≤ (N : ℝ) * p / ((N : ℝ) - p) := by
      dsimp [s]; rw [div_le_div_iff₀ hden_s hNp_pos]
      have := mul_le_mul_of_nonneg_left (show (N : ℝ) - p ≤ 2 * (m : ℝ) * p by linarith) hq_pos.le
      have hmulN := mul_le_mul_of_nonneg_left
        (show q * ((N : ℝ) - p) ≤ p * ((N : ℝ) + 2 * (m : ℝ) * q) by nlinarith) hN_pos.le
      linarith
    have h2ms : 2 * (m : ℝ) * s < (N : ℝ) := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).1 hsN; linarith
    have hq_eq : (N : ℝ) * s / ((N : ℝ) - 2 * (m : ℝ) * s) = q := by
      have hden_s' : (N : ℝ) - 2 * (m : ℝ) * s ≠ 0 := (sub_pos.2 h2ms).ne'
      dsimp [s]; field_simp [hN_pos.ne', hden_s.ne', hden_s']; ring
    exact lem2_ball_upgrade hm hN hp h2mp_ge hell hcoeff hsol hpot hps hsN hsp1 hq₀1
      ((le_max_left _ _).trans_eq hq_eq.symm)

/-- **Combined Brezis–Kato Single-Step Integrability Gain for Strong Solutions.** Unifies the
subcritical (`p < N / (2m + 1)`) and critical/supercritical (`p ≥ N / (2m + 1)`) local `L^q`
integrability conclusions for strong solutions under a Brezis–Kato potential bound. -/
theorem lem2_strongSolution_integrability
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N) {p : ℝ} (hp : 1 < p)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hell : IsStronglyElliptic Ω m a) (hcoeff : HasStandingCoeffAssumptions Ω m a)
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hsol : IsStrongSolution Ω p m a g u) (hpot : HasBrezisKatoPotentialBound Ω m g u) :
    if p < (N : ℝ) / (2 * (m : ℝ) + 1) then
      MemComplexLpLoc Ω (ENNReal.ofReal ((N : ℝ) * p / ((N : ℝ) - (2 * (m : ℝ) + 1) * p))) u
    else
      ∀ q : ℝ, 1 ≤ q → MemComplexLpLoc Ω (ENNReal.ofReal q) u := by
  split_ifs with hp_sub
  · exact lem2_strongSolution_subcritical hm hN hp hell hcoeff hsol hpot hp_sub
  · exact lem2_strongSolution_supercritical hm hN hp hell hcoeff hsol hpot (not_lt.1 hp_sub)

end BrezisKatoGainLemma

section LinearLpBootstrap

private lemma prop_strong_lp_bootstrap_step
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hell : IsStronglyElliptic Ω m a) (hcoeff : HasStandingCoeffAssumptions Ω m a)
    {s t : ℝ} (hs1 : 1 < s) (hsN : s < (N : ℝ)) (hst : s < t)
    (ht_ub : t ≤ (N : ℝ) * s / ((N : ℝ) - s)) {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : @MemComplexWkpLoc N Ω (ENNReal.ofReal s) ⟨ENNReal.one_le_ofReal.2 hs1.le⟩ (2 * m) u)
    (hLu : MemComplexLpLoc Ω (ENNReal.ofReal t)
      (@diffOpLocalApply N Ω (ENNReal.ofReal s) ⟨ENNReal.one_le_ofReal.2 hs1.le⟩ m a u hu)) :
    MemComplexWkpRealLoc Ω t (2 * m) u := by
  have hN1 : 1 ≤ N := by omega
  have ht1 : 1 < t := hs1.trans hst
  let es := ENNReal.ofReal s
  let et := ENNReal.ofReal t
  have : Fact (1 ≤ es) := ⟨ENNReal.one_le_ofReal.2 hs1.le⟩
  have : Fact (1 ≤ et) := ⟨ENNReal.one_le_ofReal.2 ht1.le⟩
  have : ENNReal.HolderTriple ⊤ (ENNReal.ofReal t) (ENNReal.ofReal t) := ⟨by simp⟩
  have : ENNReal.HolderTriple ⊤ et et := ⟨by simp⟩
  rw [memComplexWkpRealLoc_iff_of_one_le ht1.le, memComplexWkpLoc_iff_forall_ball]
  intro x₀ r₀ hr₀ hB₀
  obtain ⟨r, η, hr₀r, hBr, hη_cd, hη_top, hη_one, hη_cpt, hη_tsupp⟩ :=
    exists_larger_closedBall_and_cutoff x₀ hr₀ hB₀
  have hr : 0 < r := hr₀.trans hr₀r
  let B₀_open : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball x₀ r₀, Metric.isOpen_ball⟩
  let B_open : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  have hBC : IsCompactlyContained B_open Ω := isCompactlyContained_ball hBr
  have hB₀B : B₀_open ≤ B_open := Metric.ball_subset_ball hr₀r.le
  let μB := volume.restrict (Metric.ball x₀ r)
  have hB_fin : volume (B_open : Set (EuclideanSpace ℝ (Fin N))) ≠ ⊤ := measure_ball_lt_top.ne
  have hcoeff_pair := (hasStandingCoeffAssumptions_def Ω m a).1 hcoeff
  have ha_bdd : ∀ α, MultiIndex.degree α ≤ 2 * m → MemLp (a α) ⊤ μB :=
    fun α hα ↦ hcoeff_pair.1 α hα B_open hBC
  have ha_cont : ∀ α, MultiIndex.degree α = 2 * m → ContinuousOn (a α) (Metric.closedBall x₀ r) :=
    fun α hα ↦ (hcoeff_pair.2 α hα).mono hBr
  have hell_B : IsStronglyEllipticOn (Metric.ball x₀ r) m a :=
    ((isStronglyElliptic_iff_isStronglyEllipticOn Ω m a).1 hell).mono
      (Metric.ball_subset_closedBall.trans hBr)
  obtain ⟨w, hw⟩ := hu B_open hBC
  obtain ⟨v₀, hv₀_mem, hv₀_ae⟩ := exists_mem_complexWkp0Submodule_toLp_ae_eq_mul
    ENNReal.ofReal_ne_top hη_cd hη_cpt hη_tsupp (2 * m) w
  let v : dirichletDomainSubmodule volume B_open es m :=
    ⟨v₀, mem_dirichletDomainSubmodule_iff.2
      (hasZeroDirichletTraceM_of_mem_complexWkp0Submodule m (Nat.le_mul_of_pos_left m two_pos)
        hv₀_mem)⟩
  obtain ⟨S₁, hS₁⟩ := exists_ballComplexSobolevLpEmbeddingL hN1 1
    (p := es) (q := et) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (by simpa [es, ENNReal.toReal_ofReal (zero_le_one.trans hs1.le)] using hsN)
    (by simpa [es, et, ENNReal.toReal_ofReal (zero_le_one.trans hs1.le),
      ENNReal.toReal_ofReal (zero_le_one.trans ht1.le)] using ht_ub) x₀ hr
  let v_w1 : ComplexWkp volume B_open es 1 := ComplexWkp.lowerOrderLe (by omega : 1 ≤ 2 * m) v.1
  have hv_t : MemLp (ComplexWkp.toLp v.1) et μB := by
    rw [← ComplexWkp.toLp_lowerOrderLe (by omega : 1 ≤ 2 * m) v.1]
    exact (Lp.memLp (S₁ v_w1)).ae_eq (hS₁ v_w1)
  have hF_t := memLp_cutoff_commutator_ball hN1 hs1.le hsN ht1.le ht_ub x₀ hr ha_bdd hη_cd w
  have hLv_t : MemLp (ellipticOpLpL B_open es m a ha_bdd v.1) et μB := by
    refine ((hη_top.mul (hLu B_open hBC)).add hF_t).ae_eq ?_
    filter_upwards [ellipticOpLpL_cutoff_ae_eq B_open es m a ha_bdd hη_cd hv₀_ae,
      ellipticOpLpL_ae_eq_diffOpLocalApply hu hBC ha_bdd w hw] with x hv_cut hw_op
    change (η x : ℂ) * diffOpLocalApply m a hu x + _ =
      (ellipticOpLpL B_open es m a ha_bdd v₀ : _ → ℂ) x
    rw [hv_cut, hw_op]
  have hes1 : 1 < es := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hs1
  have het1 : 1 < et := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ht1
  obtain ⟨ζ_s, _, hres_s⟩ := browder_dirichlet_ball_resolvent hN1 hm hes1 ENNReal.ofReal_ne_top
    x₀ hr a ha_bdd ha_cont hell_B
  obtain ⟨ζ_t, _, hres_t⟩ := browder_dirichlet_ball_resolvent hN1 hm het1 ENNReal.ofReal_ne_top
    x₀ hr a ha_bdd ha_cont hell_B
  let ζ : ℝ := max ζ_s ζ_t
  obtain ⟨R_s, _, hRs_left⟩ := hres_s ζ (le_max_left _ _)
  obtain ⟨R_t, hRt_right, _⟩ := hres_t ζ (le_max_right _ _)
  have hf_t : MemLp (fun x ↦ (ellipticOpLpL B_open es m a ha_bdd v.1 : _ → ℂ) x +
      (ζ : ℂ) * (ComplexWkp.toLp v.1 : _ → ℂ) x) et μB := hLv_t.add (hv_t.const_mul (ζ : ℂ))
  let y : dirichletDomainSubmodule volume B_open et m := R_t (hf_t.toLp _)
  have hes_le_et : es ≤ et := ENNReal.ofReal_le_ofReal hst.le
  let y_s := dirichletMonoExp hB_fin hes_le_et y
  have hy_ae : (ComplexWkp.toLp y_s.1 : _ → ℂ) =ᵐ[μB] ComplexWkp.toLp y.1 :=
    toLp_complexWkpMonoExpL_ae hB_fin hes_le_et (2 * m) y.1
  have hLy_ae : (ellipticOpLpL B_open es m a ha_bdd y_s.1 : _ → ℂ) =ᵐ[μB]
      ellipticOpLpL B_open et m a ha_bdd y.1 :=
    ellipticOpLpL_dirichletMonoExp_ae hB_fin hes_le_et a ha_bdd y
  have h_eq_Ls : ellipticOpLpL B_open es m a ha_bdd y_s.1 + (ζ : ℂ) • ComplexWkp.toLp y_s.1 =
      ellipticOpLpL B_open es m a ha_bdd v.1 + (ζ : ℂ) • ComplexWkp.toLp v.1 := by
    apply Lp.ext
    have hRt_ae : ((ellipticOpLpL B_open et m a ha_bdd y.1 +
        (ζ : ℂ) • ComplexWkp.toLp y.1 : Lp ℂ et μB) : _ → ℂ) =ᵐ[μB]
        fun x ↦ (ellipticOpLpL B_open es m a ha_bdd v.1 : _ → ℂ) x +
          (ζ : ℂ) * (ComplexWkp.toLp v.1 : _ → ℂ) x := by rw [hRt_right]; exact hf_t.coeFn_toLp
    have hlhs : ((ellipticOpLpL B_open es m a ha_bdd y_s.1 +
        (ζ : ℂ) • ComplexWkp.toLp y_s.1 : Lp ℂ es μB) : _ → ℂ) =ᵐ[μB]
        ((ellipticOpLpL B_open et m a ha_bdd y.1 +
          (ζ : ℂ) • ComplexWkp.toLp y.1 : Lp ℂ et μB) : _ → ℂ) := by
      refine (coeFn_shiftedDirichletOpₗ_ae B_open es a ha_bdd ζ y_s).trans
        (EventuallyEq.trans ?_ (coeFn_shiftedDirichletOpₗ_ae B_open et a ha_bdd ζ y).symm)
      filter_upwards [hLy_ae, hy_ae] with x hLx hyx; rw [hLx, hyx]
    exact hlhs.trans (hRt_ae.trans (coeFn_shiftedDirichletOpₗ_ae B_open es a ha_bdd ζ v).symm)
  have hys_eq : y_s = v := by have h := congrArg R_s h_eq_Ls; rwa [hRs_left, hRs_left] at h
  have hy_v : (ComplexWkp.toLp y.1 : _ → ℂ) =ᵐ[μB] ComplexWkp.toLp v.1 :=
    hy_ae.symm.trans (by rw [show y_s.1 = v.1 from congrArg Subtype.val hys_eq])
  refine ⟨ComplexWkp.restrictL hB₀B (2 * m) y.1, ?_⟩
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
    ComplexWkp.toLp_restrictL_ae hB₀B (2 * m) y.1,
    ae_restrict_of_ae_restrict_of_subset hB₀B hy_v,
    ae_restrict_of_ae_restrict_of_subset hB₀B hv₀_ae,
    ae_restrict_of_ae_restrict_of_subset hB₀B hw] with x hx₀ h1 h2 h3 h4
  rw [h1, h2]; change (ComplexWkp.toLp v₀ : _ → ℂ) x = u x
  rw [h3, hη_one x (Metric.ball_subset_closedBall hx₀), Complex.ofReal_one, one_mul, h4]

private lemma prop_strong_lp_bootstrap_of_ge_dim
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hell : IsStronglyElliptic Ω m a) (hcoeff : HasStandingCoeffAssumptions Ω m a)
    {p q : ℝ} (hp1 : 1 < p) (hpN : (N : ℝ) ≤ p) (hpq : p < q) {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : @MemComplexWkpLoc N Ω (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp1.le⟩ (2 * m) u)
    (hLu : MemComplexLpLoc Ω (ENNReal.ofReal q)
      (@diffOpLocalApply N Ω (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp1.le⟩ m a u hu)) :
    MemComplexWkpRealLoc Ω q (2 * m) u := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hq3 : 3 < q := lt_of_le_of_lt (hN3.trans hpN) hpq
  let s : ℝ := (N : ℝ) * q / ((N : ℝ) + q)
  have hden : 0 < (N : ℝ) + q := by linarith
  have hs1 : 1 < s := by dsimp [s]; rw [one_lt_div hden]; nlinarith
  have hsN : s < (N : ℝ) := by dsimp [s]; rw [div_lt_iff₀ hden]; nlinarith
  have hsq : s < q := by dsimp [s]; rw [div_lt_iff₀ hden]; nlinarith
  have hts_eq : q = (N : ℝ) * s / ((N : ℝ) - s) := by
    have hden' : (N : ℝ) - s ≠ 0 := (sub_pos.2 hsN).ne'
    dsimp [s]; field_simp [hN_pos.ne', hden.ne', hden']; ring
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1.le⟩
  have : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.2 hs1.le⟩
  have hu_s := hu.mono_exponent (ENNReal.ofReal_le_ofReal (hsN.le.trans hpN))
  exact prop_strong_lp_bootstrap_step hm hN hell hcoeff hs1 hsN hsq hts_eq.le hu_s
    (hLu.congr_ae (diffOpLocalApply_congr_exp hu hu_s))

/-- **Local `L^p` Regularity Bootstrap for Higher-Order Strongly Elliptic Operators.** Let
`m ≥ 1`, `N > 2m`, and `1 < p < q < ∞`. If `u ∈ W^{2m, p}_loc(Ω; ℂ)` and `Lu ∈ L^q_loc(Ω; ℂ)`
under strong ellipticity and standing coefficient regularity on `Ω`, then
`u ∈ W^{2m, q}_loc(Ω; ℂ)`. -/
theorem prop_strong_lp_bootstrap
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hell : IsStronglyElliptic Ω m a)
    (hcoeff : HasStandingCoeffAssumptions Ω m a)
    {p q : ℝ} (hp1 : 1 < p) (hpq : p < q)
    {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : @MemComplexWkpLoc N Ω (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp1.le⟩ (2 * m) u)
    (hLu : MemComplexLpLoc Ω (ENNReal.ofReal q)
      (@diffOpLocalApply N Ω (ENNReal.ofReal p) ⟨ENNReal.one_le_ofReal.2 hp1.le⟩ m a u hu)) :
    MemComplexWkpRealLoc Ω q (2 * m) u := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hmain : ∀ (k : ℕ) {s : ℝ} (hs1 : 1 < s) (hsq : s < q), (N : ℝ) / s ≤ (k : ℝ) + 1 →
      ∀ hu_s : @MemComplexWkpLoc N Ω (ENNReal.ofReal s) ⟨ENNReal.one_le_ofReal.2 hs1.le⟩ (2 * m) u,
        MemComplexLpLoc Ω (ENNReal.ofReal q)
          (@diffOpLocalApply N Ω (ENNReal.ofReal s) ⟨ENNReal.one_le_ofReal.2 hs1.le⟩ m a u hu_s) →
        MemComplexWkpRealLoc Ω q (2 * m) u := by
    intro k
    induction k with
    | zero =>
      intro s hs1 hsq hgap hu_s hLu_s
      exact prop_strong_lp_bootstrap_of_ge_dim hm hN hell hcoeff hs1
        ((div_le_one (zero_lt_one.trans hs1)).1 (by simpa using hgap)) hsq hu_s hLu_s
    | succ k ih =>
      intro s hs1 hsq hgap hu_s hLu_s
      by_cases hsN : (N : ℝ) ≤ s
      · exact prop_strong_lp_bootstrap_of_ge_dim hm hN hell hcoeff hs1 hsN hsq hu_s hLu_s
      · push Not at hsN
        let s' : ℝ := (N : ℝ) * s / ((N : ℝ) - s)
        by_cases hqs' : q ≤ s'
        · exact prop_strong_lp_bootstrap_step hm hN hell hcoeff hs1 hsN hsq hqs' hu_s hLu_s
        · push Not at hqs'
          have hs_pos : 0 < s := zero_lt_one.trans hs1
          have hden : 0 < (N : ℝ) - s := sub_pos.2 hsN
          have hss' : s < s' := by dsimp [s']; rw [lt_div_iff₀ hden]; nlinarith
          have hs'1 : 1 < s' := hs1.trans hss'
          have hwkp_s' := prop_strong_lp_bootstrap_step hm hN hell hcoeff hs1 hsN hss' le_rfl hu_s
            (hLu_s.mono_exponent (ENNReal.ofReal_le_ofReal hqs'.le))
          have hu_s' := (memComplexWkpRealLoc_iff_of_one_le hs'1.le).1 hwkp_s'
          have : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.2 hs1.le⟩
          have : Fact (1 ≤ ENNReal.ofReal s') := ⟨ENNReal.one_le_ofReal.2 hs'1.le⟩
          have hdiv : (N : ℝ) / s' = (N : ℝ) / s - 1 := by
            dsimp [s']; field_simp [hN_pos.ne', hs_pos.ne', hden.ne']
          exact ih hs'1 hqs' (by rw [hdiv]; push_cast at hgap; linarith) hu_s'
            (hLu_s.congr_ae (diffOpLocalApply_congr_exp hu_s hu_s'))
  exact hmain (Nat.ceil ((N : ℝ) / p)) hp1 hpq ((Nat.le_ceil _).trans (by linarith)) hu hLu

end LinearLpBootstrap

section MainStrongRegularity

/-- **Brezis–Kato Local `L^q` Regularity for Strong Solutions of Higher-Order Elliptic Equations.**
If `m ≥ 1`, `N > 2m`, `p > 1`, and `u ∈ W^{2m, p}_loc(Ω; ℂ)` is a strong solution of
`Lu = g(x, u)` in `Ω` satisfying a Brezis–Kato `L^{N/(2m)}_loc` potential bound, then
`u ∈ L^q_loc(Ω; ℂ)` for every `1 ≤ q < ∞`. This slightly strengthens `arXiv:2202.11408v1` Theorem
2.1 by omitting the global Carathéodory assumption on `g`: measurability of `x ↦ g(x, u(x))` on
`Ω` follows directly from `Lu = g(·, u)` a.e. via `IsStrongSolution.aestronglyMeasurable_comp`. -/
theorem thm1_brezis_kato_strong
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N) {p : ℝ} (hp : 1 < p)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hell : IsStronglyElliptic Ω m a) (hcoeff : HasStandingCoeffAssumptions Ω m a)
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hsol : IsStrongSolution Ω p m a g u) (hpot : HasBrezisKatoPotentialBound Ω m g u) :
    ∀ q : ℝ, 1 ≤ q → MemComplexLpLoc Ω (ENNReal.ofReal q) u := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hN2m_pos : 0 < (N : ℝ) - 2 * (m : ℝ) := by
    have h2mN : ((2 * m : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.2 hN
    push_cast at h2mN; linarith
  have hmain : ∀ (k : ℕ) {s : ℝ} (hs1 : 1 < s), (N : ℝ) / s ≤ (k : ℝ) + (2 * (m : ℝ) + 1) →
      IsStrongSolution Ω s m a g u → ∀ q : ℝ, 1 ≤ q → MemComplexLpLoc Ω (ENNReal.ofReal q) u := by
    intro k
    induction k with
    | zero =>
      intro s hs1 hgap hsol_s
      have hs_sup : (N : ℝ) / (2 * (m : ℝ) + 1) ≤ s := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_le_iff₀ (zero_lt_one.trans hs1)).1 (by simpa using hgap); linarith
      exact lem2_strongSolution_supercritical hm hN hs1 hell hcoeff hsol_s hpot hs_sup
    | succ k ih =>
      intro s hs1 hgap hsol_s
      by_cases hs_sup : (N : ℝ) / (2 * (m : ℝ) + 1) ≤ s
      · exact lem2_strongSolution_supercritical hm hN hs1 hell hcoeff hsol_s hpot hs_sup
      · push Not at hs_sup
        have hs_pos : 0 < s := zero_lt_one.trans hs1
        have h2m1s : (2 * (m : ℝ) + 1) * s < (N : ℝ) := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ) + 1)).1 hs_sup; linarith
        have hden_emb : 0 < (N : ℝ) - (2 * (m : ℝ) + 1) * s := sub_pos.2 h2m1s
        have hden_s : 0 < (N : ℝ) - s := by nlinarith
        let s_emb : ℝ := (N : ℝ) * s / ((N : ℝ) - (2 * (m : ℝ) + 1) * s)
        let s' : ℝ := (N : ℝ) * s / ((N : ℝ) - s)
        have hss' : s < s' := by dsimp [s']; rw [lt_div_iff₀ hden_s]; nlinarith
        have hs'1 : 1 < s' := hs1.trans hss'
        have hu_emb := lem2_strongSolution_subcritical hm hN hs1 hell hcoeff hsol_s hpot hs_sup
        have hs_emb_ge : (N : ℝ) / ((N : ℝ) - 2 * (m : ℝ)) ≤ s_emb := by
          dsimp [s_emb]; rw [div_le_div_iff₀ hN2m_pos hden_emb]
          linarith [mul_le_mul_of_nonneg_left
            (show (N : ℝ) - (2 * (m : ℝ) + 1) * s ≤ s * ((N : ℝ) - 2 * (m : ℝ)) by nlinarith)
            hN_pos.le]
        have hg_comp := prop2_memComplexLpLoc_comp_of_measurable hm hN
          (hsol_s.aestronglyMeasurable_comp hcoeff) hs_emb_ge hu_emb hpot
        have hs'_eq : (N : ℝ) * s_emb / ((N : ℝ) + 2 * (m : ℝ) * s_emb) = s' := by
          have hpos_g : 0 < (N : ℝ) + 2 * (m : ℝ) * s_emb := by
            have : 0 < s_emb := div_pos (by positivity) hden_emb; positivity
          rw [div_eq_iff hpos_g.ne']
          apply mul_right_cancel₀ hden_emb.ne'; apply mul_right_cancel₀ hden_s.ne'
          have h1 : s_emb * ((N : ℝ) - (2 * (m : ℝ) + 1) * s) = (N : ℝ) * s :=
            div_mul_cancel₀ _ hden_emb.ne'
          have h2 : s' * ((N : ℝ) - s) = (N : ℝ) * s := div_mul_cancel₀ _ hden_s.ne'
          linear_combination
            ((N : ℝ) * ((N : ℝ) - s) - 2 * (m : ℝ) * s' * ((N : ℝ) - s)) * h1 -
              ((N : ℝ) * ((N : ℝ) - (2 * (m : ℝ) + 1) * s) + 2 * (m : ℝ) * (N : ℝ) * s) * h2
        rw [hs'_eq] at hg_comp
        rcases (isStrongSolution_iff_of_one_le hs1.le).1 hsol_s with ⟨hu_s, hLu_eq⟩
        have hwkp_s' := prop_strong_lp_bootstrap hm hN hell hcoeff hs1 hss' hu_s
          (hg_comp.congr_ae hLu_eq.symm)
        have hu_s' := (memComplexWkpRealLoc_iff_of_one_le hs'1.le).1 hwkp_s'
        have : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.2 hs1.le⟩
        have : Fact (1 ≤ ENNReal.ofReal s') := ⟨ENNReal.one_le_ofReal.2 hs'1.le⟩
        have hdiv : (N : ℝ) / s' = (N : ℝ) / s - 1 := by
          dsimp [s']; field_simp [hN_pos.ne', hs_pos.ne', hden_s.ne']
        exact ih hs'1 (by rw [hdiv]; push_cast at hgap; linarith)
          ((isStrongSolution_iff_of_one_le hs'1.le).2
            ⟨hu_s', (diffOpLocalApply_congr_exp hu_s' hu_s).trans hLu_eq⟩)
  exact hmain (Nat.ceil ((N : ℝ) / p)) hp ((Nat.le_ceil _).trans (by linarith)) hsol

/-- **Sobolev and Classical `C^{2m - 1, h}_loc` Regularity Under Critical Polynomial Growth.**
If `m ≥ 1`, `N > 2m`, `p > 1`, and `u ∈ W^{2m, p}_loc(Ω; ℂ)` is a strong solution of
`Lu = g(x, u)` in `Ω` where `g` has critical polynomial growth of exponent `N / (N - 2mp)` when
`p < N / (2m)` (or arbitrary polynomial growth of exponent `r ≥ 1` when `p ≥ N / (2m)`), then
`u ∈ W^{2m, q}_loc(Ω; ℂ)` for every `q ≥ 1` and `u ∈ C^{2m - 1, h}_loc(Ω; ℂ)` for every
`0 < h < 1`. As in `thm1_brezis_kato_strong`, `IsCaratheodoryOn Ω g` is not required because
measurability of `x ↦ g(x, u(x))` follows from `Lu = g(·, u)` a.e. -/
theorem thm1_polynomial_growth_strong
    {N m : ℕ} (hm : 1 ≤ m) (hN : 2 * m < N)
    {p : ℝ} (hp : 1 < p)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hell : IsStronglyElliptic Ω m a)
    (hcoeff : HasStandingCoeffAssumptions Ω m a)
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ}
    {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hsol : IsStrongSolution Ω p m a g u)
    (hpoly : if p < (N : ℝ) / (2 * (m : ℝ)) then
        HasPolynomialGrowth Ω g ((N : ℝ) / ((N : ℝ) - 2 * (m : ℝ) * p))
      else
        ∃ r : ℝ, 1 ≤ r ∧ HasPolynomialGrowth Ω g r) :
    (∀ q : ℝ, 1 ≤ q → MemComplexWkpRealLoc Ω q (2 * m) u) ∧
      (∀ h : ℝ, ∀ hh0 : 0 < h, h < 1 →
        MemComplexCkHolderLoc Ω (2 * m - 1) ⟨h, hh0.le⟩ u) := by
  have hN1 : 1 ≤ N := by omega
  have hg_meas := hsol.aestronglyMeasurable_comp hcoeff
  have hdata : ∃ r : ℝ, 0 ≤ r ∧ HasPolynomialGrowth Ω g r ∧
      ∀ q : ℝ, 1 ≤ q → MemComplexLpLoc Ω (ENNReal.ofReal q) u := by
    split_ifs at hpoly with hpN
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      have h2mp : 2 * (m : ℝ) * p < (N : ℝ) := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).1 hpN; linarith
      have hden : 0 < (N : ℝ) - 2 * (m : ℝ) * p := sub_pos.2 h2mp
      have hp_star1 : 1 ≤ (N : ℝ) * p / ((N : ℝ) - 2 * (m : ℝ) * p) := by
        rw [le_div_iff₀ hden]; nlinarith
      have hu_star := hsol.memComplexWkpRealLoc.memComplexLpLoc_of_subcritical hN1
        (by simpa [Nat.cast_mul] using h2mp) hp_star1 (by simp [Nat.cast_mul])
      have hpot := polynomialGrowth_implies_brezisKatoPotential hm hN hg_meas hp h2mp hu_star hpoly
      exact ⟨(N : ℝ) / ((N : ℝ) - 2 * (m : ℝ) * p), div_nonneg (Nat.cast_nonneg N) hden.le,
        hpoly, thm1_brezis_kato_strong hm hN hp hell hcoeff hsol hpot⟩
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      have h2mp_ge : (N : ℝ) ≤ 2 * (m : ℝ) * p := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).1 (not_lt.1 hpN); linarith
      obtain ⟨r, hr1, hpoly_r⟩ := hpoly
      exact ⟨r, zero_le_one.trans hr1, hpoly_r, fun q hq1 ↦
        hsol.memComplexWkpRealLoc.memComplexLpLoc_of_supercritical hN
          (by simpa [Nat.cast_mul] using h2mp_ge) hq1⟩
  obtain ⟨r, hr0, hpoly_r, hu_all⟩ := hdata
  have hg_all := memComplexLpLoc_comp_of_polynomialGrowth hg_meas hu_all hr0 hpoly_r
  rcases (isStrongSolution_iff_of_one_le hp.le).1 hsol with ⟨hu_p, hLu_eq⟩
  have hu_wkp : ∀ q : ℝ, 1 ≤ q → MemComplexWkpRealLoc Ω q (2 * m) u := fun q hq1 ↦
    (prop_strong_lp_bootstrap hm hN hell hcoeff hp
      (lt_of_lt_of_le (lt_add_one p) (le_max_right q (p + 1))) hu_p
      ((hg_all (max q (p + 1)) (hq1.trans (le_max_left _ _))).congr_ae
        hLu_eq.symm)).mono_exponent hq1 (le_max_left _ _)
  have h2m_eq : 2 * m = (2 * m - 1) + 1 := by omega
  exact ⟨hu_wkp, fun h hh0 hh1 ↦ MemComplexWkpRealLoc.memComplexCkHolderLoc_of_forall hN1
    (fun q hq1 ↦ h2m_eq ▸ hu_wkp q hq1) h hh0 hh1⟩

private lemma isStrongSolution_shifted_principal_affine
    {N m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp1 : 1 ≤ p) (Ω : Opens (EuclideanSpace ℝ (Fin (N + 1))))
    (a₀ : MultiIndex (N + 1) → EuclideanSpace ℝ (Fin (N + 1)) → ℂ) :
    let a : MultiIndex (N + 1) → EuclideanSpace ℝ (Fin (N + 1)) → ℂ := fun α _ ↦
      if MultiIndex.degree α = 2 * m then a₀ α 0 else if α = 0 then (-1 : ℂ) ^ m else 0
    let g : EuclideanSpace ℝ (Fin (N + 1)) → ℂ → ℂ := fun _ s ↦ s
    let u : EuclideanSpace ℝ (Fin (N + 1)) → ℂ := fun x ↦ (x 0 : ℂ) + Complex.I
    IsStrongSolution Ω p m a g u := by
  intro a g u
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1⟩
  obtain ⟨hu', _, _⟩ := exists_mem_complexCkHolderLoc_and_memComplexWkpLoc_ne_zero
    (N := N) (Ω := Ω) (p := ENNReal.ofReal p) (2 * m - 1) (γ := (1 / 2 : ℝ≥0))
    (by norm_num) (by norm_num)
  have hu : MemComplexWkpLoc Ω (ENNReal.ofReal p) (2 * m) u :=
    (show (2 * m - 1) + 1 = 2 * m by omega) ▸ hu'
  rw [isStrongSolution_iff_of_one_le hp1]; refine ⟨hu, ?_⟩
  have hcd : ContDiff ℝ (∞ : ℕ∞ω) u :=
    ((Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin (N + 1)))).contDiff).add contDiff_const
  have hdeg_zero : ∀ α : MultiIndex (N + 1), α.degree = 2 * m → coordMultiDeriv α u = 0 := by
    intro α hα
    have hne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα; omega
    obtain ⟨i, _⟩ : ∃ i : Fin (N + 1), 0 < α i := by
      by_contra! h; exact hne (funext fun j ↦ Nat.eq_zero_of_le_zero (h j))
    let α' := α - Pi.single i 1
    have hαeq : α = α' + Pi.single i 1 := by
      ext j; by_cases hji : j = i
      · subst hji; simp [α']; omega
      · simp [α', hji]
    have hα'ne : α' ≠ 0 := fun h0 ↦ by
      have : α = Pi.single i 1 := by rw [hαeq, h0, zero_add]
      rw [this, MultiIndex.degree_single] at hα; omega
    obtain ⟨j, _⟩ : ∃ j : Fin (N + 1), 0 < α' j := by
      by_contra! h; exact hα'ne (funext fun r ↦ Nat.eq_zero_of_le_zero (h r))
    let α'' := α' - Pi.single j 1
    have hα'eq : α' = α'' + Pi.single j 1 := by
      ext r; by_cases hrj : r = j
      · subst hrj; simp [α'']; omega
      · simp [α'', hrj]
    have h1 : coordMultiDeriv (Pi.single i 1) u = fun _ ↦ if i = 0 then (1 : ℂ) else 0 := by
      funext z; rw [coordMultiDeriv_single_one]
      have hfd : HasFDerivAt u
          (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin (N + 1)))) z :=
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin (N + 1)))).hasFDerivAt.add_const
          Complex.I
      rw [hfd.fderiv]; by_cases hi0 : i = 0 <;> simp [hi0, EuclideanSpace.proj]
    have h2 : coordMultiDeriv (Pi.single j 1)
        (fun _ : EuclideanSpace ℝ (Fin (N + 1)) ↦ if i = 0 then (1 : ℂ) else 0) = 0 :=
      funext fun _ ↦ by simp [coordMultiDeriv_single_one]
    funext x
    rw [hαeq, coordMultiDeriv_add_index α' (Pi.single i 1) ((hcd.contDiffAt).of_le (by simp)),
      h1, hα'eq, coordMultiDeriv_add_index α'' (Pi.single j 1) contDiff_const.contDiffAt, h2]
    simp [coordMultiDeriv_def]
  have hall : ∀ᵐ x ∂volume.restrict (Ω : Set _), ∀ α : {α // α ∈ multiIndicesLe (N + 1) (2 * m)},
      localWeakMultiDeriv α.1 (mem_multiIndicesLe.1 α.2) hu x = coordMultiDeriv α.1 u x :=
    ae_all_iff.2 fun α ↦ localWeakMultiDeriv_contDiff_compat α.1 (mem_multiIndicesLe.1 α.2) hu
      (((Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin (N + 1)))).contDiff.add
        contDiff_const : ContDiff ℝ (2 * m : ℕ) u)).contDiffOn EventuallyEq.rfl
  filter_upwards [hall] with x hx
  rw [diffOpLocalApply_def]
  have h0mem : (0 : MultiIndex (N + 1)) ∈ multiIndicesLe (N + 1) (2 * m) :=
    zero_mem_multiIndicesLe (N + 1) (2 * m)
  rw [Finset.sum_eq_single ⟨0, h0mem⟩]
  · rw [hx ⟨0, h0mem⟩, coordMultiDeriv_zero]
    have hdeg0 : MultiIndex.degree (0 : MultiIndex (N + 1)) ≠ 2 * m := by simp; omega
    simp only [a, hdeg0, ↓reduceIte]
    rw [← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow ⟨m, two_mul m⟩, one_mul]
  · intro b _ hb0; rw [hx b]
    by_cases hdeg : MultiIndex.degree b.1 = 2 * m
    · rw [hdeg_zero b.1 hdeg, Pi.zero_apply, mul_zero]
    · have hbne : b.1 ≠ 0 := fun h0 ↦ hb0 (Subtype.ext h0)
      simp only [a, hdeg, hbne, ↓reduceIte, zero_mul]
  · intro hnot; exact absurd (Finset.mem_attach _ ⟨0, h0mem⟩) hnot

/-- **Intended-Domain Joint Satisfiability Witness.** Exhibits a genuine fourth-order (`m = 2`)
strongly elliptic operator `L = Δ^2 + I` on the open unit ball `Ω = ball 0 1 ⊂ ℝ^6` (`2m = 4 < 6`),
a subcritical exponent `p = 11/10 ∈ (1, 6/5)`, a Carathéodory nonlinearity `g(x, s) = s`, and a
non-constant complex-valued function `u(x) = x₀ + i` jointly satisfying all hypotheses of
`thm1_brezis_kato_strong` and `thm1_polynomial_growth_strong`. -/
theorem exists_nondegenerate_strongSolution_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 6)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let p : ℝ := 11 / 10
    ∃ (a : MultiIndex 6 → EuclideanSpace ℝ (Fin 6) → ℂ)
      (g : EuclideanSpace ℝ (Fin 6) → ℂ → ℂ)
      (u : EuclideanSpace ℝ (Fin 6) → ℂ),
      (∃ x ∈ Ω, ∃ y ∈ Ω, u x ≠ u y) ∧
      IsStronglyElliptic Ω 2 a ∧
      HasStandingCoeffAssumptions Ω 2 a ∧
      IsCaratheodoryOn Ω g ∧
      IsStrongSolution Ω p 2 a g u ∧
      HasBrezisKatoPotentialBound Ω 2 g u ∧
      HasPolynomialGrowth Ω g ((6 : ℝ) / ((6 : ℝ) - 2 * (2 : ℝ) * p)) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 6)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let p : ℝ := 11 / 10
  have hp1 : 1 ≤ p := by norm_num [p]
  obtain ⟨a₀, _, hsym₀⟩ := exists_isStronglyEllipticOn_univ 6 2
  let a : MultiIndex 6 → EuclideanSpace ℝ (Fin 6) → ℂ := fun α _ ↦
    if MultiIndex.degree α = 2 * 2 then a₀ α 0 else if α = 0 then (-1 : ℂ) ^ 2 else 0
  let g : EuclideanSpace ℝ (Fin 6) → ℂ → ℂ := fun _ s ↦ s
  let u : EuclideanSpace ℝ (Fin 6) → ℂ := fun x ↦ (x 0 : ℂ) + Complex.I
  refine ⟨a, g, u, ?_, ?_, ?_, ?_,
    isStrongSolution_shifted_principal_affine (N := 5) (m := 2) le_rfl hp1 Ω a₀, ?_, ?_⟩
  · refine ⟨0, Metric.mem_ball_self zero_lt_one, EuclideanSpace.single 0 (1 / 2 : ℝ), ?_, ?_⟩
    · change EuclideanSpace.single 0 (1 / 2 : ℝ) ∈ Metric.ball 0 1
      rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg] <;> norm_num
    · intro heq; have hre := congrArg Complex.re heq; simp [u] at hre
  · rw [isStronglyElliptic_def]
    refine ⟨1, one_pos, fun x _ ξ ↦ ?_⟩
    have hcf : characteristicForm 2 a x ξ = principalSymbol 2 a₀ 0 ξ := by
      rw [characteristicForm_eq_principalSymbol, principalSymbol_def, principalSymbol_def]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hdeg : MultiIndex.degree α = 2 * 2 := mem_multiIndicesEq.1 hα
      simp only [a, hdeg, ↓reduceIte]
    rw [hcf, hsym₀ 0 ξ, Complex.ofReal_re, one_mul]
  · rw [hasStandingCoeffAssumptions_def]
    exact ⟨fun α _ _ _ ↦ memLp_top_of_bound aestronglyMeasurable_const ‖a α 0‖
      (Filter.Eventually.of_forall fun _ ↦ le_rfl), fun _ _ ↦ continuousOn_const⟩
  · rw [isCaratheodoryOn_def]
    exact ⟨fun _ ↦ aestronglyMeasurable_const, fun _ _ ↦ continuous_id⟩
  · rw [hasBrezisKatoPotentialBound_def]
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun U hU ↦ ?_,
      Filter.Eventually.of_forall fun x ↦ by simp [g]⟩
    have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 6)))) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact (measure_mono subset_closure).trans_lt hU.1.measure_lt_top⟩
    exact memLp_const (1 : ℂ)
  · rw [hasPolynomialGrowth_def]
    let r : ℝ := (6 : ℝ) / ((6 : ℝ) - 2 * (2 : ℝ) * p)
    have hr1 : 1 ≤ r := by norm_num [r, p]
    refine ⟨1, one_pos, fun _ _ s ↦ ?_⟩
    rw [one_mul]; change ‖s‖ ≤ 1 + ‖s‖ ^ r
    by_cases hs1 : ‖s‖ ≤ 1
    · linarith [Real.rpow_nonneg (norm_nonneg s) r]
    · push Not at hs1
      have hpow : ‖s‖ ≤ ‖s‖ ^ r := by simpa using Real.rpow_le_rpow_of_exponent_le hs1.le hr1
      linarith

end MainStrongRegularity

end Papers.arxiv_2202_11408
