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
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Very Weak Regularity and Weak-Solution Reductions

Foundational regularity and weak-solution reduction results for `2m`-order elliptic operators:

* `lem_weak_memComplexWkpRealLoc`: interior `W^{2m, p}_loc` regularity for very weak solutions of
  uniformly strongly elliptic equations with smooth coefficients, proved from
  `HigherOrderElliptic.agmon_interior_lp_regularity` (Agmon 1959, Theorem 7.1) and standard Lean
  axioms.
* `isStrongSolution_of_isVeryWeakSolution`: upgrade of `W^{2m, r}_loc` very weak solutions of
  `Lu = g(x, u)` to strong solutions under standard Lean axioms.
* `nondivCoeffsOfDivForm`, `hasSmoothCoeffAssumptions_nondivCoeffsOfDivForm`,
  `isStronglyElliptic_nondivCoeffsOfDivForm`, `isVeryWeakSolution_nondivCoeffsOfDivForm`:
  Leibniz reduction of `2m`-order divergence-form weak solutions to non-divergence very weak
  solutions under standard Lean axioms.
* `polyharmonicDivCoeffs`, `hasDivFormCoeffAssumptions_polyharmonicDivCoeffs`,
  `isDivFormElliptic_polyharmonicDivCoeffs`, `isDivFormWeakSolution_polyharmonic`: divergence-form
  realization of `(-Δ)^m` for all even and odd orders `m` under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex` Section 3 (`arXiv:2202.11408v1`, lines
783–923): Lemma 3.1 (`\label{lem_weak}`, lines 804–817), the strong-solution upgrade in Theorem
3.2 (line 835), the divergence-to-non-divergence reduction in Theorem 3.3 (lines 888–892), and
the polyharmonic divergence-form realization in Corollary 3.4 (lines 903–922).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_11408

open Filter HigherOrderElliptic MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology

section PrivateHelpers

variable {N : ℕ}

private lemma degree_le_of_le {α β : MultiIndex N} (h : β ≤ α) :
    MultiIndex.degree β ≤ MultiIndex.degree α := by
  have hsum : MultiIndex.degree (α - β) + MultiIndex.degree β = MultiIndex.degree α := by
    rw [← MultiIndex.degree_add, MultiIndex.sub_add_cancel h]
  omega

private lemma eq_of_le_of_degree_ge {α β : MultiIndex N} (h : β ≤ α)
    (hdeg : MultiIndex.degree α ≤ MultiIndex.degree β) : α = β := by
  have hsub0 : MultiIndex.degree (α - β) = 0 := by rw [MultiIndex.degree_sub h]; omega
  calc α = α - β + β := (MultiIndex.sub_add_cancel h).symm
    _ = β := by rw [MultiIndex.eq_zero_of_degree_eq_zero hsub0, zero_add]

private lemma multiIndex_sub_self (β : MultiIndex N) : β - β = 0 :=
  funext fun i ↦ Nat.sub_self (β i)

private lemma multiIndex_sub_zero (α : MultiIndex N) : α - 0 = α :=
  funext fun i ↦ Nat.sub_zero (α i)

private lemma neg_one_pow_two_mul (m : ℕ) : ((-1 : ℂ) ^ (2 * m)) = 1 := by rw [pow_mul]; norm_num

private lemma coordMultiDeriv_zero_fun (α : MultiIndex N) (x : EuclideanSpace ℝ (Fin N)) :
    coordMultiDeriv α (0 : EuclideanSpace ℝ (Fin N) → ℂ) x = 0 := by
  have h := coordMultiDeriv_smul_complex α (0 : ℂ)
    (f := (0 : EuclideanSpace ℝ (Fin N) → ℂ)) (x := x) contDiffAt_const
  rwa [zero_smul, zero_mul] at h

private lemma tsupport_coordMultiDeriv_subset_local (α : MultiIndex N)
    (ψ : EuclideanSpace ℝ (Fin N) → ℂ) : tsupport (coordMultiDeriv α ψ) ⊆ tsupport ψ := by
  rw [coordMultiDeriv_def]
  suffices ∀ l : List (Fin N), tsupport (TauCeti.coordinateDeriv l ψ) ⊆ tsupport ψ from
    this (multiIndexCoordList α)
  intro l; induction l with
  | nil => rw [TauCeti.coordinateDeriv_nil]
  | cons j js ih =>
    rw [show TauCeti.coordinateDeriv (j :: js) ψ = _ from
      funext (TauCeti.coordinateDeriv_cons j js ψ)]
    exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1)).trans ih

private lemma contDiff_of_contDiffOn_tsupport_subset_local {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {ψ : EuclideanSpace ℝ (Fin N) → ℂ}
    (hψ_diff : ContDiffOn ℝ d ψ Ω) (hψ_sub : tsupport ψ ⊆ Ω) : ContDiff ℝ d ψ := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N)))
  · exact hψ_diff.contDiffAt (Ω.isOpen.mem_nhds hx)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hx (hψ_sub hm))

private lemma memComplexLpLoc_top_of_continuousOn {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {g : EuclideanSpace ℝ (Fin N) → ℂ} (hg : ContinuousOn g Ω) : MemComplexLpLoc Ω ⊤ g := by
  rw [memComplexLpLoc_def]; intro U hU; rw [isCompactlyContained_def] at hU
  obtain ⟨C, hC⟩ := hU.1.exists_bound_of_continuousOn (hg.mono hU.2)
  refine memLp_top_of_bound
    ((hg.mono (subset_closure.trans hU.2)).aestronglyMeasurable U.isOpen.measurableSet) C ?_
  rw [ae_restrict_iff' U.isOpen.measurableSet]
  exact Filter.Eventually.of_forall fun x hx ↦ hC x (subset_closure hx)

private lemma memLp_top_finset_sum {ι : Type*} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin N) → ℂ} (hf : ∀ i ∈ s, MemLp (f i) ⊤ μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) ⊤ μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using memLp_top_const 0
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memComplexLpLoc_finset_sum {ι : Type*} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {p : ℝ≥0∞} (s : Finset ι) {f : ι → EuclideanSpace ℝ (Fin N) → ℂ}
    (hf : ∀ i ∈ s, MemComplexLpLoc Ω p (f i)) : MemComplexLpLoc Ω p (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun x : EuclideanSpace ℝ (Fin N) ↦ ∑ i ∈ (∅ : Finset ι), f i x) = 0 from
      funext fun _ ↦ by simp]
    exact memComplexLpLoc_zero
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memComplexLpLoc_one_localWeakMultiDeriv {k : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpLoc Ω p k u)
    (α : MultiIndex N) (hα : MultiIndex.degree α ≤ k) :
    MemComplexLpLoc Ω 1 (localWeakMultiDeriv α hα hu) := by
  rw [memComplexLpLoc_def]; intro U hU
  have hμU : volume (U : Set (EuclideanSpace ℝ (Fin N))) < ⊤ :=
    (measure_mono subset_closure).trans_lt ((isCompactlyContained_def U Ω).1 hU).1.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  obtain ⟨w, hw⟩ := (memComplexWkpLoc_def Ω p k u).1 hu U hU
  exact ((Lp.memLp (weakMultiDeriv α hα w)).mono_exponent (Fact.out : 1 ≤ p)).ae_eq
    (localWeakMultiDeriv_ae_eq α hα hu hU w hw).symm

private lemma memComplexLpLoc_one_mul_of_top_left
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {a d : EuclideanSpace ℝ (Fin N) → ℂ}
    (ha : MemComplexLpLoc Ω ⊤ a) (hd : MemComplexLpLoc Ω 1 d) :
    MemComplexLpLoc Ω 1 (fun x ↦ a x * d x) := by
  rw [memComplexLpLoc_def] at ha hd ⊢
  intro U hU
  let B := ContinuousLinearMap.mul ℂ ℂ
  let prodLp : Lp ℂ 1 (volume.restrict (U : Set _)) :=
    B.holder 1 ((ha U hU).toLp a) ((hd U hU).toLp d)
  refine (Lp.memLp prodLp).ae_eq ?_
  filter_upwards [B.coeFn_holder (r := 1) ((ha U hU).toLp a) ((hd U hU).toLp d),
    (ha U hU).coeFn_toLp, (hd U hU).coeFn_toLp] with x h1 h2 h3
  simpa [prodLp, B, h2, h3] using h1

private lemma integrable_mul_of_memComplexLpLoc_one
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {f ψ : EuclideanSpace ℝ (Fin N) → ℂ}
    (hf : MemComplexLpLoc Ω 1 f) (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ Ω) :
    Integrable (fun x ↦ f x * ψ x) volume := by
  obtain ⟨χ, hχ, -, hKχ, hχ_cpt, hχ_sub⟩ :=
    hψ_supp.isCompact.exists_contDiff_cutoff Ω.isOpen hψ_sub
  let U : Opens (EuclideanSpace ℝ (Fin N)) :=
    ⟨{x | 0 < χ x}, isOpen_lt continuous_const hχ.continuous⟩
  have hψU : tsupport ψ ⊆ (U : Set (EuclideanSpace ℝ (Fin N))) := fun x hx ↦ by
    have h1 : χ x = 1 := interior_subset (hKχ hx)
    change 0 < χ x; linarith
  have hclU : closure (U : Set (EuclideanSpace ℝ (Fin N))) ⊆ tsupport χ :=
    closure_minimal (fun x (hx : 0 < χ x) ↦ subset_tsupport χ hx.ne') (isClosed_tsupport χ)
  have hU : IsCompactlyContained U Ω :=
    (isCompactlyContained_def U Ω).2
      ⟨hχ_cpt.isCompact.of_isClosed_subset isClosed_closure hclU, hclU.trans hχ_sub⟩
  have hfU : Integrable f (volume.restrict (U : Set _)) :=
    memLp_one_iff_integrable.1 ((memComplexLpLoc_def Ω 1 f).1 hf U hU)
  obtain ⟨C, hC⟩ := hψ_cont.norm.bddAbove_range_of_hasCompactSupport hψ_supp.norm
  have hintU : IntegrableOn (fun x ↦ f x * ψ x) (U : Set _) volume := by
    rw [IntegrableOn, show (fun x ↦ f x * ψ x) = fun x ↦ ψ x • f x from
      funext fun _ ↦ by rw [smul_eq_mul, mul_comm]]
    exact hfU.bdd_smul (max 0 C) hψ_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ (hC ⟨x, rfl⟩).trans (le_max_right 0 C))
  exact (integrableOn_iff_integrable_of_support_subset fun x hx ↦
    hψU (subset_tsupport ψ fun h0 ↦ hx (by simp [h0]))).1 hintU

private lemma ae_eq_of_integral_complexTestFunction_eq
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {F G : EuclideanSpace ℝ (Fin N) → ℂ}
    (hF : MemComplexLpLoc Ω 1 F) (hG : MemComplexLpLoc Ω 1 G)
    (hint : ∀ φ : 𝓓(Ω, ℂ), (∫ x, F x * φ x) = ∫ x, G x * φ x) :
    F =ᵐ[volume.restrict (Ω : Set _)] G := by
  have hzero_all : ∀ᵐ x ∂volume, x ∈ (Ω : Set _) → F x - G x = 0 := by
    refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hF.sub hG).locallyIntegrableOn le_rfl) fun η hη hη_supp hη_sub ↦ ?_
    let φ : 𝓓(Ω, ℂ) :=
      ⟨fun x ↦ (η x : ℂ), Complex.ofRealCLM.contDiff.comp hη,
        hη_supp.comp_left Complex.ofReal_zero,
        (tsupport_comp_subset Complex.ofReal_zero η).trans hη_sub⟩
    have hF_int := integrable_mul_of_memComplexLpLoc_one hF φ.contDiff.continuous
      φ.hasCompactSupport φ.tsupport_subset
    have hG_int := integrable_mul_of_memComplexLpLoc_one hG φ.contDiff.continuous
      φ.hasCompactSupport φ.tsupport_subset
    rw [show (fun x ↦ η x • (F x - G x)) = fun x ↦ F x * φ x - G x * φ x from
      funext fun x ↦ by change (η x : ℂ) * (F x - G x) = F x * (η x : ℂ) - G x * (η x : ℂ); ring,
      integral_sub hF_int hG_int, hint φ, sub_self]
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
  exact hzero_all.mono fun x hx hxΩ ↦ sub_eq_zero.1 (hx hxΩ)

private lemma integrable_finset_sum_local {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin N) → ℂ} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_local {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin N) → ℂ} (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ x, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_local s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma exists_gt_closedBall_subset {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcb₀ : Metric.closedBall x₀ r₀ ⊆ (Ω : Set _)) :
    ∃ r : ℝ, r₀ < r ∧ Metric.closedBall x₀ r ⊆ (Ω : Set _) := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall x₀ r₀).exists_thickening_subset_open Ω.isOpen hcb₀
  rw [thickening_closedBall hδ hr₀.le] at hsub
  exact ⟨r₀ + δ / 2, by linarith, (Metric.closedBall_subset_ball (by linarith)).trans hsub⟩

end PrivateHelpers

section VeryWeakRegularity

/-- Interior `L^p` regularity for very weak solutions: if `m ≥ 1`, `N ≥ 1`, `1 < p, q < ∞`, `L` is
uniformly strongly elliptic on `Ω` with smooth coefficients, `u ∈ L^q_loc(Ω; ℂ)`,
`f ∈ L^p_loc(Ω; ℂ)`, and `u` is a very weak solution of `Lu = f` in `Ω`, then
`u ∈ W^{2m, p}_loc(Ω; ℂ)`. -/
theorem lem_weak_memComplexWkpRealLoc {N m : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hell : IsStronglyElliptic Ω m a) (hsmooth : HasSmoothCoeffAssumptions Ω m a)
    {p q : ℝ} (hp1 : 1 < p) (hq1 : 1 < q) {f u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : MemComplexLpLoc Ω (ENNReal.ofReal q) u) (hf : MemComplexLpLoc Ω (ENNReal.ofReal p) f)
    (hvw : IsVeryWeakSolution Ω m a f u) :
    MemComplexWkpRealLoc Ω p (2 * m) u := by
  rw [memComplexWkpRealLoc_iff_of_one_le hp1.le]
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1.le⟩
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 hq1.le⟩
  have hp1_enn : 1 < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp1)).2 hp1
  have hq1_enn : 1 < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq1)).2 hq1
  rcases (hasSmoothCoeffAssumptions_def Ω m a).1 hsmooth with ⟨hstand, ha_cd⟩
  rcases (hasStandingCoeffAssumptions_def Ω m a).1 hstand with ⟨ha_bdd, ha_cont⟩
  rw [isVeryWeakSolution_def] at hvw
  let b : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ := fun β x ↦
    ∑ α ∈ (multiIndicesLe N (2 * m)).filter (fun α ↦ β ≤ α),
      (-1 : ℂ) ^ MultiIndex.degree α * (α.choose β : ℂ) * coordMultiDeriv (α - β) (a α) x
  have hb_top : ∀ β : MultiIndex N, MultiIndex.degree β = 2 * m → b β = a β := fun β hβ ↦ by
    funext x
    have hfilt : (multiIndicesLe N (2 * m)).filter (fun α ↦ β ≤ α) = {β} := by
      ext α; simp only [Finset.mem_filter, mem_multiIndicesLe, Finset.mem_singleton]
      exact ⟨fun ⟨hα_le, hβα⟩ ↦ eq_of_le_of_degree_ge hβα (hα_le.trans_eq hβ.symm),
        fun h ↦ h.symm ▸ ⟨hβ.le, le_rfl⟩⟩
    dsimp only [b]
    rw [hfilt, Finset.sum_singleton, hβ, neg_one_pow_two_mul, MultiIndex.choose_self,
      Nat.cast_one, multiIndex_sub_self, coordMultiDeriv_zero]; ring
  rw [memComplexWkpLoc_iff_forall_ball]
  intro x₀ r₀ hr₀ hcb₀
  obtain ⟨r, hr₀r, hcb⟩ := exists_gt_closedBall_subset x₀ hr₀ hcb₀
  let B : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
  let B₀ : Opens (EuclideanSpace ℝ (Fin N)) := ⟨Metric.ball x₀ r₀, Metric.isOpen_ball⟩
  have hB_cpt : IsCompactlyContained B Ω := isCompactlyContained_ball hcb
  have hB₀_cpt : IsCompactlyContained B₀ B :=
    isCompactlyContained_ball (Metric.closedBall_subset_ball hr₀r)
  have hb_bdd : ∀ β : MultiIndex N, MultiIndex.degree β ≤ 2 * m →
      MemLp (b β) ⊤ (volume.restrict (B : Set _)) := fun β _ ↦ by
    refine memLp_top_finset_sum _ fun α hα ↦ ?_
    rcases Finset.mem_filter.1 hα with ⟨hα_mem, hβα⟩
    have hα_le := mem_multiIndicesLe.1 hα_mem
    have hterm : MemLp (coordMultiDeriv (α - β) (a α)) ⊤ (volume.restrict (B : Set _)) := by
      by_cases hα0 : MultiIndex.degree α = 0
      · obtain rfl := MultiIndex.eq_zero_of_degree_eq_zero hα0
        obtain rfl := MultiIndex.eq_zero_of_degree_eq_zero
          (Nat.eq_zero_of_le_zero ((degree_le_of_le hβα).trans_eq hα0))
        rw [multiIndex_sub_zero, coordMultiDeriv_zero]
        exact (memComplexLpLoc_def Ω ⊤ (a 0)).1 (ha_bdd 0 (by simp)) B hB_cpt
      · have hcd0 := contDiffOn_coordMultiDeriv Ω.isOpen
          (ha_cd α (Nat.pos_of_ne_zero hα0) hα_le) (α - β)
          (by rw [zero_add, MultiIndex.degree_sub hβα]; exact Nat.sub_le _ _)
        exact (memComplexLpLoc_def Ω ⊤ _).1
          (memComplexLpLoc_top_of_continuousOn (contDiffOn_zero.1 hcd0)) B hB_cpt
    simpa [mul_assoc] using hterm.const_mul ((-1 : ℂ) ^ MultiIndex.degree α * (α.choose β : ℂ))
  have hb_cont : ∀ β : MultiIndex N, MultiIndex.degree β = 2 * m →
      ContinuousOn (b β) (B : Set _) := fun β hβ ↦ by
    rw [hb_top β hβ]; exact (ha_cont β hβ).mono hB_cpt.le
  have hb_cd : ∀ β : MultiIndex N, 0 < MultiIndex.degree β → MultiIndex.degree β ≤ 2 * m →
      ContDiffOn ℝ (MultiIndex.degree β) (b β) (B : Set _) := fun β hβ0 hβ_le ↦ by
    refine ContDiffOn.sum fun α hα ↦ ?_
    rcases Finset.mem_filter.1 hα with ⟨hα_mem, hβα⟩
    have hα_le := mem_multiIndicesLe.1 hα_mem
    have hα0 : 0 < MultiIndex.degree α := lt_of_lt_of_le hβ0 (degree_le_of_le hβα)
    have hβα_deg : MultiIndex.degree β ≤ MultiIndex.degree α := degree_le_of_le hβα
    have hdeg_eq : MultiIndex.degree β + MultiIndex.degree (α - β) ≤ MultiIndex.degree α := by
      rw [MultiIndex.degree_sub hβα]; omega
    exact contDiffOn_const.mul ((contDiffOn_coordMultiDeriv Ω.isOpen (ha_cd α hα0 hα_le)
      (α - β) hdeg_eq).mono hB_cpt.le)
  have hell_b : IsStronglyEllipticOn (B : Set _) m b := by
    have hell_a := ((isStronglyElliptic_iff_isStronglyEllipticOn Ω m a).1 hell).mono hB_cpt.le
    rw [isStronglyEllipticOn_def] at hell_a ⊢
    rcases hell_a with ⟨lam, hlam, hbound⟩
    refine ⟨lam, hlam, fun x hx ξ ↦ ?_⟩
    rw [show principalSymbol m b x ξ = principalSymbol m a x ξ by
      simp only [principalSymbol_def]
      exact Finset.sum_congr rfl fun α hα ↦ by rw [hb_top α (mem_multiIndicesEq.1 hα)]]
    exact hbound x hx ξ
  have hsol : ∀ φ : 𝓓(B, ℂ),
      (∫ x, u x * ((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesLe N (2 * m),
        b β x * coordMultiDeriv β (φ : _ → ℂ) x)) = ∫ x, f x * φ x := fun φ ↦ by
    let φΩ : 𝓓(Ω, ℂ) :=
      ⟨(φ : _ → ℂ), φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hB_cpt.le⟩
    have hpt : ∀ x : EuclideanSpace ℝ (Fin N),
        ((-1 : ℂ) ^ m * ∑ β ∈ multiIndicesLe N (2 * m),
          b β x * coordMultiDeriv β (φ : _ → ℂ) x) =
        ∑ α ∈ multiIndicesLe N (2 * m), (-1 : ℂ) ^ (m + MultiIndex.degree α) *
          coordMultiDeriv α (fun y ↦ a α y * φ y) x := fun x ↦ by
      have hleib : ∀ α ∈ multiIndicesLe N (2 * m),
          coordMultiDeriv α (fun y ↦ a α y * φ y) x =
            ∑ β ∈ (multiIndicesLe N (2 * m)).filter (fun β ↦ β ≤ α),
              (α.choose β : ℂ) * coordMultiDeriv (α - β) (a α) x *
                coordMultiDeriv β (φ : _ → ℂ) x := fun α hα ↦ by
        have hα_le := mem_multiIndicesLe.1 hα
        rw [show (multiIndicesLe N (2 * m)).filter (fun β ↦ β ≤ α) = MultiIndex.iicFinset α by
          ext β; simp only [Finset.mem_filter, mem_multiIndicesLe, MultiIndex.mem_iicFinset_iff]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨(degree_le_of_le h).trans hα_le, h⟩⟩]
        by_cases hα0 : MultiIndex.degree α = 0
        · obtain rfl := MultiIndex.eq_zero_of_degree_eq_zero hα0
          simp only [MultiIndex.iicFinset_zero, Finset.sum_singleton, MultiIndex.choose_self,
            Nat.cast_one, multiIndex_sub_zero, coordMultiDeriv_zero, one_mul]
        · by_cases hxΩ : x ∈ (Ω : Set _)
          · rw [show (fun y ↦ a α y * φ y) = (φ : _ → ℂ) * a α from
              funext fun y ↦ mul_comm (a α y) (φ y),
              coordMultiDeriv_mul_complex α
                ((φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt)
                ((ha_cd α (Nat.pos_of_ne_zero hα0) hα_le).contDiffAt (Ω.isOpen.mem_nhds hxΩ))]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · have hφ_zero : (φ : _ → ℂ) =ᶠ[𝓝 x] 0 :=
              notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hxΩ (hB_cpt.le (φ.tsupport_subset hm))
            have hmul0 : (fun y ↦ a α y * φ y) =ᶠ[𝓝 x] 0 := hφ_zero.mono fun y hy ↦ by simp [hy]
            rw [coordMultiDeriv_congr_of_eventuallyEq α hmul0, coordMultiDeriv_zero_fun]
            exact (Finset.sum_eq_zero fun β _ ↦ by
              rw [coordMultiDeriv_congr_of_eventuallyEq β hφ_zero, coordMultiDeriv_zero_fun,
                mul_zero]).symm
      symm
      calc (∑ α ∈ multiIndicesLe N (2 * m),
            (-1 : ℂ) ^ (m + MultiIndex.degree α) * coordMultiDeriv α (fun y ↦ a α y * φ y) x)
          = ∑ α ∈ multiIndicesLe N (2 * m), ∑ β ∈ multiIndicesLe N (2 * m),
              if β ≤ α then (-1 : ℂ) ^ m * ((-1 : ℂ) ^ MultiIndex.degree α * (α.choose β : ℂ) *
                coordMultiDeriv (α - β) (a α) x * coordMultiDeriv β (φ : _ → ℂ) x) else 0 :=
            Finset.sum_congr rfl fun α hα ↦ by
              rw [hleib α hα, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              split_ifs
              · rw [pow_add]; ring
              · simp
        _ = _ := by
            rw [Finset.sum_comm, Finset.mul_sum]
            exact Finset.sum_congr rfl fun β _ ↦ by
              dsimp only [b]; rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
    simpa only [hpt, show (φΩ : EuclideanSpace ℝ (Fin N) → ℂ) = φ from rfl] using hvw.2.2 φΩ
  exact (memComplexWkpLoc_def B (ENNReal.ofReal p) (2 * m) u).1
    (HigherOrderElliptic.agmon_interior_lp_regularity hN hm B Metric.isBounded_ball
      hp1_enn ENNReal.ofReal_ne_top hq1_enn ENNReal.ofReal_ne_top
      b hb_bdd hb_cont hb_cd hell_b (hu.mono_set hB_cpt.le) (hf.mono_set hB_cpt.le) hsol)
    B₀ hB₀_cpt

private lemma coordMultiDeriv_cont_supp_of_contDiffOn {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} (α : MultiIndex N)
    {ψ : EuclideanSpace ℝ (Fin N) → ℂ} (hψ_cd_on : ContDiffOn ℝ (MultiIndex.degree α) ψ Ω)
    (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ Ω) :
    ContDiff ℝ (MultiIndex.degree α) ψ ∧ Continuous (coordMultiDeriv α ψ) ∧
      HasCompactSupport (coordMultiDeriv α ψ) ∧ tsupport (coordMultiDeriv α ψ) ⊆ Ω := by
  have hψ_cd := contDiff_of_contDiffOn_tsupport_subset_local hψ_cd_on hψ_sub
  exact ⟨hψ_cd, continuous_iff_continuousAt.2 fun _ ↦
      (contDiffAt_coordMultiDeriv (k := 0) α hψ_cd.contDiffAt (by simp)).continuousAt,
    HasCompactSupport.of_support_subset_isCompact hψ_supp.isCompact
      ((subset_tsupport _).trans (tsupport_coordMultiDeriv_subset_local α ψ)),
    (tsupport_coordMultiDeriv_subset_local α ψ).trans hψ_sub⟩

private lemma localWeakMultiDeriv_zero_ae_eq {N k : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin N) → ℂ} (hu : MemComplexWkpLoc Ω p k u)
    (h0 : MultiIndex.degree (0 : MultiIndex N) ≤ k) :
    localWeakMultiDeriv 0 h0 hu =ᵐ[volume.restrict (Ω : Set _)] u := by
  refine ae_eq_of_integral_complexTestFunction_eq
    (memComplexLpLoc_one_localWeakMultiDeriv hu 0 h0)
    (hu.memComplexLpLoc.mono_exponent (Fact.out : 1 ≤ p)) fun φ ↦ ?_
  simpa [MultiIndex.degree_zero, coordMultiDeriv_zero] using
    HigherOrderElliptic.integral_localWeakMultiDeriv_mul_contDiffOn_compactSupport
      hp_top hu 0 h0 (φ.contDiff.contDiffOn.of_le (by exact_mod_cast le_top))
      φ.hasCompactSupport φ.tsupport_subset

/-- Any very weak solution `u ∈ W^{2m, r}_loc(Ω; ℂ)` of `Lu = g(x, u)` with
`g(·, u) ∈ L^1_loc(Ω; ℂ)` and smooth coefficients is a strong solution. -/
theorem isStrongSolution_of_isVeryWeakSolution
    {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hsmooth : HasSmoothCoeffAssumptions Ω m a) {r : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu : MemComplexWkpRealLoc Ω r (2 * m) u) {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ}
    (hg_loc : MemComplexLpLoc Ω 1 (fun x ↦ g x (u x)))
    (hvw : IsVeryWeakSolution Ω m a (fun x ↦ g x (u x)) u) :
    IsStrongSolution Ω r m a g u := by
  rcases (memComplexWkpRealLoc_def Ω r (2 * m) u).1 hu with ⟨hr1, hu_wkp⟩
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.2 hr1⟩
  rw [isStrongSolution_iff_of_one_le hr1]
  refine ⟨hu_wkp, ?_⟩
  rcases (hasSmoothCoeffAssumptions_def Ω m a).1 hsmooth with ⟨hstand, ha_cd⟩
  rcases (hasStandingCoeffAssumptions_def Ω m a).1 hstand with ⟨ha_bdd, _⟩
  rcases (isVeryWeakSolution_def Ω m a _ u).1 hvw with ⟨_, hu_l1, hvw_eq⟩
  have hL_loc : MemComplexLpLoc Ω 1 (diffOpLocalApply m a hu_wkp) := by
    rw [show diffOpLocalApply m a hu_wkp = fun x ↦ (-1 : ℂ) ^ m •
      ∑ α ∈ (multiIndicesLe N (2 * m)).attach,
        a α.1 x * localWeakMultiDeriv α.1 (mem_multiIndicesLe.1 α.2) hu_wkp x from
      funext fun x ↦ by rw [diffOpLocalApply_def, smul_eq_mul]]
    exact (memComplexLpLoc_finset_sum _ fun α _ ↦
      memComplexLpLoc_one_mul_of_top_left (ha_bdd α.1 (mem_multiIndicesLe.1 α.2))
        (memComplexLpLoc_one_localWeakMultiDeriv hu_wkp α.1 (mem_multiIndicesLe.1 α.2))).smul _
  refine ae_eq_of_integral_complexTestFunction_eq hL_loc hg_loc fun φ ↦ ?_
  rw [← hvw_eq φ]
  have hterm_lhs_int : ∀ α ∈ (multiIndicesLe N (2 * m)).attach,
      Integrable (fun x ↦ (-1 : ℂ) ^ m *
        (a α.1 x * localWeakMultiDeriv α.1 (mem_multiIndicesLe.1 α.2) hu_wkp x) * φ x) volume :=
    fun α _ ↦ by
      simpa [smul_eq_mul, mul_assoc] using integrable_mul_of_memComplexLpLoc_one
        ((memComplexLpLoc_one_mul_of_top_left (ha_bdd α.1 (mem_multiIndicesLe.1 α.2))
          (memComplexLpLoc_one_localWeakMultiDeriv hu_wkp α.1 (mem_multiIndicesLe.1 α.2))).smul
          ((-1 : ℂ) ^ m)) φ.contDiff.continuous φ.hasCompactSupport φ.tsupport_subset
  have hterm_rhs_int : ∀ α ∈ multiIndicesLe N (2 * m),
      Integrable (fun x ↦ u x * ((-1 : ℂ) ^ (m + MultiIndex.degree α) *
        coordMultiDeriv α (fun y ↦ a α y * φ y) x)) volume := fun α hα ↦ by
    have hα_le := mem_multiIndicesLe.1 hα
    by_cases hα0 : MultiIndex.degree α = 0
    · obtain rfl := MultiIndex.eq_zero_of_degree_eq_zero hα0
      refine (integrable_mul_of_memComplexLpLoc_one
        ((memComplexLpLoc_one_mul_of_top_left (ha_bdd 0 (by simp)) hu_l1).smul ((-1 : ℂ) ^ m))
        φ.contDiff.continuous φ.hasCompactSupport φ.tsupport_subset).congr
        (Filter.Eventually.of_forall fun _ ↦ ?_)
      simp only [MultiIndex.degree_zero, add_zero, coordMultiDeriv_zero, Pi.smul_apply, smul_eq_mul]
      ring
    · obtain ⟨_, hdψ_cont, hdψ_supp, hdψ_sub⟩ := coordMultiDeriv_cont_supp_of_contDiffOn α
        ((ha_cd α (Nat.pos_of_ne_zero hα0) hα_le).mul
          (φ.contDiff.contDiffOn.of_le (by exact_mod_cast le_top)))
        φ.hasCompactSupport.mul_left (tsupport_mul_subset_right.trans φ.tsupport_subset)
      exact integrable_mul_of_memComplexLpLoc_one hu_l1 (continuous_const.mul hdψ_cont)
        hdψ_supp.mul_left (tsupport_mul_subset_right.trans hdψ_sub)
  rw [show (fun x ↦ diffOpLocalApply m a hu_wkp x * φ x) = _ from
      funext fun x ↦ by rw [diffOpLocalApply_def, Finset.mul_sum, Finset.sum_mul],
    integral_finset_sum_local _ hterm_lhs_int,
    show (fun x ↦ u x * ∑ α ∈ multiIndicesLe N (2 * m),
      (-1 : ℂ) ^ (m + MultiIndex.degree α) * coordMultiDeriv α (fun y ↦ a α y * φ y) x) = _ from
      funext fun _ ↦ Finset.mul_sum _ _ _,
    integral_finset_sum_local _ hterm_rhs_int, ← Finset.sum_attach (multiIndicesLe N (2 * m))]
  refine Finset.sum_congr rfl fun ⟨α, hα_mem⟩ _ ↦ ?_
  have hα_le := mem_multiIndicesLe.1 hα_mem
  by_cases hα0 : MultiIndex.degree α = 0
  · obtain rfl := MultiIndex.eq_zero_of_degree_eq_zero hα0
    refine integral_congr_ae (((ae_restrict_iff' Ω.isOpen.measurableSet).1
      (localWeakMultiDeriv_zero_ae_eq ENNReal.ofReal_ne_top hu_wkp hα_le)).mono fun x hx ↦ ?_)
    by_cases hxΩ : x ∈ (Ω : Set _)
    · simp only [MultiIndex.degree_zero, add_zero, coordMultiDeriv_zero]; rw [hx hxΩ]; ring
    · simp [coordMultiDeriv_zero,
        image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (φ.tsupport_subset hm)]
  · let ψ : EuclideanSpace ℝ (Fin N) → ℂ := fun y ↦ a α y * φ y
    have hibp := HigherOrderElliptic.integral_localWeakMultiDeriv_mul_contDiffOn_compactSupport
      ENNReal.ofReal_ne_top hu_wkp α hα_le
      ((ha_cd α (Nat.pos_of_ne_zero hα0) hα_le).mul
        (φ.contDiff.contDiffOn.of_le (by exact_mod_cast le_top)))
      φ.hasCompactSupport.mul_left (tsupport_mul_subset_right.trans φ.tsupport_subset)
    calc (∫ x, (-1 : ℂ) ^ m * (a α x * localWeakMultiDeriv α hα_le hu_wkp x) * φ x)
        = (-1 : ℂ) ^ m * ∫ x, localWeakMultiDeriv α hα_le hu_wkp x * ψ x := by
            rw [← integral_const_mul]
            exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only [ψ]; ring)
      _ = (-1 : ℂ) ^ m * ((-1 : ℂ) ^ MultiIndex.degree α * ∫ x, u x * coordMultiDeriv α ψ x) := by
            rw [hibp]
      _ = ∫ x, u x * ((-1 : ℂ) ^ (m + MultiIndex.degree α) * coordMultiDeriv α ψ x) := by
            rw [← integral_const_mul, ← integral_const_mul]
            exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by rw [pow_add]; ring)

end VeryWeakRegularity

section DivergenceReduction

private lemma continuous_finset_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin N) → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | @insert a s ha ih =>
    have hpt : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hpt]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Non-divergence coefficients
`c_γ(x) = ∑_{|α|, |β| ≤ m} ∑_{δ ≤ β, α + δ = γ} \binom{β}{δ} D^{β - δ} a_{αβ}(x)`
obtained by expanding the `2m`-order divergence-form operator
`Lu = (-1)^m ∑_{|α|, |β| ≤ m} D^β(a_{αβ}(x) D^α u)` via the Leibniz rule. -/
def nondivCoeffsOfDivForm {N : ℕ} (m : ℕ)
    (a : MultiIndex N → MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (γ : MultiIndex N) (x : EuclideanSpace ℝ (Fin N)) : ℂ :=
  ∑ α ∈ multiIndicesLe N m, ∑ β ∈ multiIndicesLe N m,
    ∑ δ ∈ (MultiIndex.iicFinset β).filter (fun δ ↦ α + δ = γ),
      (β.choose δ : ℂ) * coordMultiDeriv (β - δ) (a α β) x

/-- Unfolding equation for `nondivCoeffsOfDivForm`. -/
theorem nondivCoeffsOfDivForm_def {N : ℕ} (m : ℕ)
    (a : MultiIndex N → MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (γ : MultiIndex N) (x : EuclideanSpace ℝ (Fin N)) :
    nondivCoeffsOfDivForm m a γ x =
      ∑ α ∈ multiIndicesLe N m, ∑ β ∈ multiIndicesLe N m,
        ∑ δ ∈ (MultiIndex.iicFinset β).filter (fun δ ↦ α + δ = γ),
          (β.choose δ : ℂ) * coordMultiDeriv (β - δ) (a α β) x := by rfl

private lemma contDiffOn_nondivCoeffsOfDivForm {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a : MultiIndex N → MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (ha : HasDivFormCoeffAssumptions Ω m a) (γ : MultiIndex N) :
    ContDiffOn ℝ (MultiIndex.degree γ) (nondivCoeffsOfDivForm m a γ) Ω := by
  rw [hasDivFormCoeffAssumptions_def] at ha
  rw [show nondivCoeffsOfDivForm m a γ = _ from funext (nondivCoeffsOfDivForm_def m a γ)]
  refine ContDiffOn.sum fun α hα ↦ ContDiffOn.sum fun β hβ ↦ ContDiffOn.sum fun δ hδ ↦ ?_
  simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff] at hδ
  rcases hδ with ⟨hδβ, hαδ⟩
  have hdeg_δ := degree_le_of_le hδβ
  have hdeg_eq : MultiIndex.degree γ + MultiIndex.degree (β - δ) ≤
      MultiIndex.degree α + MultiIndex.degree β := by
    rw [← hαδ, MultiIndex.degree_add, MultiIndex.degree_sub hδβ]; omega
  exact contDiffOn_const.mul (contDiffOn_coordMultiDeriv Ω.isOpen
    (ha α β (mem_multiIndicesLe.1 hα) (mem_multiIndicesLe.1 hβ)) (β - δ) hdeg_eq)

/-- Divergence-form smoothness `a_{αβ} ∈ C^{|α| + |β|}(Ω)` (`|α|, |β| ≤ m`) implies the smooth
coefficient assumptions `c_γ ∈ C^{|γ|}(Ω)` and `L^∞_loc` bounds for `nondivCoeffsOfDivForm m a`. -/
theorem hasSmoothCoeffAssumptions_nondivCoeffsOfDivForm
    {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a : MultiIndex N → MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (ha : HasDivFormCoeffAssumptions Ω m a) :
    HasSmoothCoeffAssumptions Ω m (nondivCoeffsOfDivForm m a) := by
  rw [hasSmoothCoeffAssumptions_def, hasStandingCoeffAssumptions_def]
  exact ⟨⟨fun γ _ ↦ memComplexLpLoc_top_of_continuousOn
      (contDiffOn_nondivCoeffsOfDivForm ha γ).continuousOn,
    fun γ _ ↦ (contDiffOn_nondivCoeffsOfDivForm ha γ).continuousOn⟩,
    fun γ _ _ ↦ contDiffOn_nondivCoeffsOfDivForm ha γ⟩

private lemma characteristicForm_nondivCoeffsOfDivForm
    {N m : ℕ} (a : MultiIndex N → MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ)
    (x ξ : EuclideanSpace ℝ (Fin N)) :
    characteristicForm m (nondivCoeffsOfDivForm m a) x ξ =
      ∑ α ∈ multiIndicesEq N m, ∑ β ∈ multiIndicesEq N m,
        a α β x * (monomialMultiIndex (α + β) ξ : ℂ) := by
  rw [characteristicForm_def]
  have hswap : (∑ γ ∈ multiIndicesEq N (2 * m),
      nondivCoeffsOfDivForm m a γ x * (monomialMultiIndex γ ξ : ℂ)) =
      ∑ α ∈ multiIndicesLe N m, ∑ β ∈ multiIndicesLe N m, ∑ γ ∈ multiIndicesEq N (2 * m),
        ∑ δ ∈ (MultiIndex.iicFinset β).filter (fun δ ↦ α + δ = γ),
          (β.choose δ : ℂ) * coordMultiDeriv (β - δ) (a α β) x *
            (monomialMultiIndex γ ξ : ℂ) := by
    trans (∑ γ ∈ multiIndicesEq N (2 * m), ∑ α ∈ multiIndicesLe N m, ∑ β ∈ multiIndicesLe N m,
      ∑ δ ∈ (MultiIndex.iicFinset β).filter (fun δ ↦ α + δ = γ),
        (β.choose δ : ℂ) * coordMultiDeriv (β - δ) (a α β) x * (monomialMultiIndex γ ξ : ℂ))
    · refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [nondivCoeffsOfDivForm_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap]
  have hinner : ∀ α ∈ multiIndicesLe N m, ∀ β ∈ multiIndicesLe N m,
      (∑ γ ∈ multiIndicesEq N (2 * m),
        ∑ δ ∈ (MultiIndex.iicFinset β).filter (fun δ ↦ α + δ = γ),
          (β.choose δ : ℂ) * coordMultiDeriv (β - δ) (a α β) x * (monomialMultiIndex γ ξ : ℂ)) =
      if MultiIndex.degree α = m ∧ MultiIndex.degree β = m then
        a α β x * (monomialMultiIndex (α + β) ξ : ℂ) else 0 := fun α hα β hβ ↦ by
    have hα_le := mem_multiIndicesLe.1 hα
    have hβ_le := mem_multiIndicesLe.1 hβ
    split_ifs with htop
    · rcases htop with ⟨hα_eq, hβ_eq⟩
      have hγ_mem : α + β ∈ multiIndicesEq N (2 * m) := by
        rw [mem_multiIndicesEq, MultiIndex.degree_add, hα_eq, hβ_eq]; omega
      rw [Finset.sum_eq_single (α + β)]
      · have hfilt : (MultiIndex.iicFinset β).filter (fun δ ↦ α + δ = α + β) = {β} := by
          ext δ; simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff, Finset.mem_singleton]
          exact ⟨fun ⟨_, hadd⟩ ↦ funext fun i ↦ Nat.add_left_cancel (congrFun hadd i),
            fun h ↦ h ▸ ⟨le_rfl, rfl⟩⟩
        rw [hfilt, Finset.sum_singleton, MultiIndex.choose_self, Nat.cast_one,
          multiIndex_sub_self, coordMultiDeriv_zero, one_mul]
      · intro γ hγ hne
        refine Finset.sum_eq_zero fun δ hδ ↦ ?_
        simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff] at hδ
        have hδ_deg : MultiIndex.degree δ = m := by
          have := congrArg MultiIndex.degree hδ.2
          rw [MultiIndex.degree_add, hα_eq, mem_multiIndicesEq.1 hγ] at this; omega
        have hδ_eq : δ = β := (eq_of_le_of_degree_ge hδ.1 (hβ_eq.trans hδ_deg.symm).le).symm
        exact absurd (hδ.2.symm.trans (by rw [hδ_eq])) hne
      · exact fun hnot ↦ absurd hγ_mem hnot
    · refine Finset.sum_eq_zero fun γ hγ ↦ Finset.sum_eq_zero fun δ hδ ↦ ?_
      simp only [Finset.mem_filter, MultiIndex.mem_iicFinset_iff] at hδ
      have hδβ_deg := degree_le_of_le hδ.1
      have hsum_deg : MultiIndex.degree α + MultiIndex.degree δ = 2 * m := by
        rw [← MultiIndex.degree_add, hδ.2, mem_multiIndicesEq.1 hγ]
      exact absurd ⟨by omega, by omega⟩ htop
  rw [Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun β hβ ↦ hinner α hα β hβ,
    multiIndicesEq_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_filter]; by_cases hαm : MultiIndex.degree α = m <;> simp [hαm]

/-- Ellipticity of a divergence-form operator transfers to uniform strong ellipticity of its
non-divergence expansion `nondivCoeffsOfDivForm m a`. -/
theorem isStronglyElliptic_nondivCoeffsOfDivForm
    {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a : MultiIndex N → MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (hell : IsDivFormElliptic Ω m a) :
    IsStronglyElliptic Ω m (nondivCoeffsOfDivForm m a) := by
  rw [isDivFormElliptic_def] at hell; rw [isStronglyElliptic_def]
  rcases hell with ⟨lam, hlam, hbound⟩
  exact ⟨lam, hlam, fun x hx ξ ↦ by
    rw [characteristicForm_nondivCoeffsOfDivForm]; exact hbound x hx ξ⟩

private lemma integral_double_sum_local {N : ℕ} {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    {f : ι → κ → EuclideanSpace ℝ (Fin N) → ℂ}
    (hf : ∀ i ∈ s, ∀ j ∈ t, Integrable (f i j) volume) :
    (∫ x, ∑ i ∈ s, ∑ j ∈ t, f i j x) = ∑ i ∈ s, ∑ j ∈ t, ∫ x, f i j x := by
  rw [integral_finset_sum_local _ fun i hi ↦ integrable_finset_sum_local _ fun j hj ↦ hf i hi j hj]
  exact Finset.sum_congr rfl fun i hi ↦ integral_finset_sum_local _ fun j hj ↦ hf i hi j hj

private lemma integrable_mul_test_of_contOn {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {g : EuclideanSpace ℝ (Fin N) → ℂ} (hg : ContinuousOn g Ω) (φ : 𝓓(Ω, ℂ)) :
    Integrable (fun x ↦ g x * φ x) volume :=
  integrable_mul_of_memComplexLpLoc_one ((memComplexLpLoc_top_of_continuousOn hg).mono_exponent
    le_top) φ.contDiff.continuous φ.hasCompactSupport φ.tsupport_subset

/-- Every weak solution of a `2m`-order divergence-form equation with smooth coefficients is a very
weak solution of the expanded non-divergence equation with coefficients
`nondivCoeffsOfDivForm m a`. -/
theorem isVeryWeakSolution_nondivCoeffsOfDivForm
    {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {a : MultiIndex N → MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ}
    (ha : HasDivFormCoeffAssumptions Ω m a) {f u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hsol : IsDivFormWeakSolution Ω m a f u) :
    IsVeryWeakSolution Ω m (nondivCoeffsOfDivForm m a) f u := by
  rcases (isDivFormWeakSolution_def Ω m a f u).1 hsol with ⟨hf, hu, hweak⟩
  rw [isVeryWeakSolution_def]
  refine ⟨hf, hu.memComplexLpLoc, fun φ ↦ ?_⟩
  have ha' := (hasDivFormCoeffAssumptions_def Ω m a).1 ha
  let φβ : MultiIndex N → 𝓓(Ω, ℂ) := fun β ↦ coordMultiDerivTest β φ
  let ψ : MultiIndex N → MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ :=
    fun α β y ↦ a α β y * φβ β y
  let θ : MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ :=
    fun γ y ↦ nondivCoeffsOfDivForm m a γ y * φ y
  have hψ_sub : ∀ α β, tsupport (ψ α β) ⊆ Ω :=
    fun _ β ↦ tsupport_mul_subset_right.trans (φβ β).tsupport_subset
  have hψ_supp : ∀ α β, HasCompactSupport (ψ α β) := fun _ β ↦ (φβ β).hasCompactSupport.mul_left
  have hψ_cd_on : ∀ α ∈ multiIndicesLe N m, ∀ β ∈ multiIndicesLe N m,
      ContDiffOn ℝ (MultiIndex.degree α) (ψ α β) Ω := fun α hα β hβ ↦
    ((ha' α β (mem_multiIndicesLe.1 hα) (mem_multiIndicesLe.1 hβ)).of_le
      (by norm_cast; omega)).mul ((φβ β).contDiff.contDiffOn.of_le (by exact_mod_cast le_top))
  have hψ_pack := fun α (hα : α ∈ multiIndicesLe N m) β (hβ : β ∈ multiIndicesLe N m) ↦
    coordMultiDeriv_cont_supp_of_contDiffOn α (hψ_cd_on α hα β hβ) (hψ_supp α β) (hψ_sub α β)
  have hθ_sub : ∀ γ, tsupport (θ γ) ⊆ Ω := fun _ ↦ tsupport_mul_subset_right.trans φ.tsupport_subset
  have hθ_supp : ∀ γ, HasCompactSupport (θ γ) := fun _ ↦ φ.hasCompactSupport.mul_left
  have hθ_pack := fun γ ↦ coordMultiDeriv_cont_supp_of_contDiffOn γ
    ((contDiffOn_nondivCoeffsOfDivForm ha γ).mul
      (φ.contDiff.contDiffOn.of_le (by exact_mod_cast le_top))) (hθ_supp γ) (hθ_sub γ)
  let F₁ : EuclideanSpace ℝ (Fin N) → ℂ := fun x ↦
    ∑ α ∈ multiIndicesLe N m, ∑ β ∈ multiIndicesLe N m,
      (-1 : ℂ) ^ (m + MultiIndex.degree α + MultiIndex.degree β) * coordMultiDeriv α (ψ α β) x
  let F₂ : EuclideanSpace ℝ (Fin N) → ℂ := fun x ↦
    ∑ γ ∈ multiIndicesLe N (2 * m),
      (-1 : ℂ) ^ (m + MultiIndex.degree γ) * coordMultiDeriv γ (θ γ) x
  have hF₁_cont : Continuous F₁ :=
    continuous_finset_sum _ fun α hα ↦ continuous_finset_sum _ fun β hβ ↦
      continuous_const.mul (hψ_pack α hα β hβ).2.1
  have hF₂_cont : Continuous F₂ :=
    continuous_finset_sum _ fun γ _ ↦ continuous_const.mul (hθ_pack γ).2.1
  have hF₁_eq_f : (∫ x, u x * F₁ x) = ∫ x, f x * φ x := by
    rw [← hweak φ]
    have huF₁_int : ∀ α ∈ multiIndicesLe N m, ∀ β ∈ multiIndicesLe N m,
        Integrable (fun x ↦ u x * ((-1 : ℂ) ^ (m + MultiIndex.degree α + MultiIndex.degree β) *
          coordMultiDeriv α (ψ α β) x)) volume := fun α hα β hβ ↦
      integrable_mul_of_memComplexLpLoc_one hu.memComplexLpLoc
        (continuous_const.mul (hψ_pack α hα β hβ).2.1) (hψ_pack α hα β hβ).2.2.1.mul_left
        (tsupport_mul_subset_right.trans (hψ_pack α hα β hβ).2.2.2)
    have hweak_int : ∀ α ∈ (multiIndicesLe N m).attach, ∀ β ∈ multiIndicesLe N m,
        Integrable (fun x ↦ (-1 : ℂ) ^ (m + MultiIndex.degree β) * a α.1 β x *
          localWeakMultiDeriv α.1 (mem_multiIndicesLe.1 α.2) hu x *
          coordMultiDeriv β (φ : _ → ℂ) x) volume := fun ⟨α, hα⟩ _ β hβ ↦
      (integrable_mul_of_memComplexLpLoc_one
        ((memComplexLpLoc_one_localWeakMultiDeriv hu α (mem_multiIndicesLe.1 hα)).smul
          ((-1 : ℂ) ^ (m + MultiIndex.degree β)))
        (hψ_pack α hα β hβ).1.continuous (hψ_supp α β) (hψ_sub α β)).congr
        (Filter.Eventually.of_forall fun _ ↦ by
          dsimp only [ψ, φβ]; rw [coe_coordMultiDerivTest, Pi.smul_apply, smul_eq_mul]; ring)
    dsimp only [F₁]
    simp_rw [Finset.mul_sum]
    rw [integral_double_sum_local _ _ huF₁_int, integral_double_sum_local _ _ hweak_int,
      ← Finset.sum_attach (multiIndicesLe N m)]
    refine Finset.sum_congr rfl fun ⟨α, hα⟩ _ ↦ Finset.sum_congr rfl fun β hβ ↦ ?_
    have hibp := HigherOrderElliptic.integral_localWeakMultiDeriv_mul_contDiffOn_compactSupport
      (p := 1) (by simp) hu α (mem_multiIndicesLe.1 hα) (hψ_cd_on α hα β hβ)
      (hψ_supp α β) (hψ_sub α β)
    symm
    calc (∫ x, (-1 : ℂ) ^ (m + MultiIndex.degree β) * a α β x *
          localWeakMultiDeriv α (mem_multiIndicesLe.1 hα) hu x * coordMultiDeriv β (φ : _ → ℂ) x)
        = (-1 : ℂ) ^ (m + MultiIndex.degree β) *
            ∫ x, localWeakMultiDeriv α (mem_multiIndicesLe.1 hα) hu x * ψ α β x := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
            dsimp only [ψ, φβ]; rw [coe_coordMultiDerivTest]; ring)
      _ = (-1 : ℂ) ^ (m + MultiIndex.degree β) *
            ((-1 : ℂ) ^ MultiIndex.degree α * ∫ x, u x * coordMultiDeriv α (ψ α β) x) := by
          rw [hibp]
      _ = _ := by
          rw [← integral_const_mul, ← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
            rw [show m + MultiIndex.degree α + MultiIndex.degree β =
              (m + MultiIndex.degree β) + MultiIndex.degree α by omega, pow_add]; ring)
  have hF_ae : F₂ =ᵐ[volume.restrict (Ω : Set _)] F₁ := by
    refine ae_eq_of_integral_complexTestFunction_eq
      ((memComplexLpLoc_top_of_continuousOn hF₂_cont.continuousOn).mono_exponent le_top)
      ((memComplexLpLoc_top_of_continuousOn hF₁_cont.continuousOn).mono_exponent le_top) fun w ↦ ?_
    have hF₂w : (∫ x, F₂ x * w x) = ∑ γ ∈ multiIndicesLe N (2 * m),
        ∫ x, ((-1 : ℂ) ^ m * nondivCoeffsOfDivForm m a γ x *
          coordMultiDeriv γ (w : _ → ℂ) x) * φ x := by
      dsimp only [F₂]; simp_rw [Finset.sum_mul]
      rw [integral_finset_sum_local _ fun γ _ ↦ integrable_mul_test_of_contOn
        (g := fun x ↦ (-1 : ℂ) ^ (m + MultiIndex.degree γ) * coordMultiDeriv γ (θ γ) x)
        (continuousOn_const.mul (hθ_pack γ).2.1.continuousOn) w]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      have hibp := HigherOrderElliptic.integral_contDiff_mul_coordMultiDeriv_compactSupport
        (U := Ω) γ (w.contDiff.contDiffOn.of_le (by exact_mod_cast le_top))
        (hθ_pack γ).1 (hθ_supp γ) (hθ_sub γ)
      calc (∫ x, (-1 : ℂ) ^ (m + MultiIndex.degree γ) * coordMultiDeriv γ (θ γ) x * w x)
          = (-1 : ℂ) ^ (m + MultiIndex.degree γ) * ∫ x, w x * coordMultiDeriv γ (θ γ) x := by
              rw [← integral_const_mul]
              exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
        _ = (-1 : ℂ) ^ m * ∫ x, coordMultiDeriv γ (w : _ → ℂ) x * θ γ x := by
              dsimp only [θ]; rw [hibp, ← mul_assoc, ← pow_add]
        _ = _ := by
              rw [← integral_const_mul]
              exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only [θ]; ring)
    have hF₁w : (∫ x, F₁ x * w x) = ∑ α ∈ multiIndicesLe N m, ∑ β ∈ multiIndicesLe N m,
        ∫ x, ((-1 : ℂ) ^ m *
          coordMultiDeriv β (fun y ↦ a α β y * coordMultiDeriv α (w : _ → ℂ) y) x) * φ x := by
      dsimp only [F₁]; simp_rw [Finset.sum_mul]
      rw [integral_double_sum_local _ _ fun α hα β hβ ↦ integrable_mul_test_of_contOn
        (g := fun x ↦ (-1 : ℂ) ^ (m + MultiIndex.degree α + MultiIndex.degree β) *
          coordMultiDeriv α (ψ α β) x)
        (continuousOn_const.mul (hψ_pack α hα β hβ).2.1.continuousOn) w]
      refine Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun β hβ ↦ ?_
      have hibp1 := HigherOrderElliptic.integral_contDiff_mul_coordMultiDeriv_compactSupport
        (U := Ω) α (w.contDiff.contDiffOn.of_le (by exact_mod_cast le_top))
        (hψ_pack α hα β hβ).1 (hψ_supp α β) (hψ_sub α β)
      have hprod_cd : ContDiffOn ℝ (MultiIndex.degree β)
          (fun y ↦ a α β y * coordMultiDeriv α (w : _ → ℂ) y) Ω :=
        ((ha' α β (mem_multiIndicesLe.1 hα) (mem_multiIndicesLe.1 hβ)).of_le
          (by norm_cast; omega)).mul
          ((contDiff_coordMultiDeriv w.contDiff α).contDiffOn.of_le (by exact_mod_cast le_top))
      have hibp2 := HigherOrderElliptic.integral_contDiff_mul_coordMultiDeriv_compactSupport
        (U := Ω) β hprod_cd (φ.contDiff.of_le (by exact_mod_cast le_top))
        φ.hasCompactSupport φ.tsupport_subset
      calc (∫ x, (-1 : ℂ) ^ (m + MultiIndex.degree α + MultiIndex.degree β) *
            coordMultiDeriv α (ψ α β) x * w x)
          = (-1 : ℂ) ^ (m + MultiIndex.degree α + MultiIndex.degree β) *
              ∫ x, w x * coordMultiDeriv α (ψ α β) x := by
              rw [← integral_const_mul]
              exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
        _ = (-1 : ℂ) ^ m * ((-1 : ℂ) ^ MultiIndex.degree β *
              ∫ x, coordMultiDeriv α (w : _ → ℂ) x * ψ α β x) := by
              rw [hibp1, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
                show m + MultiIndex.degree β + MultiIndex.degree α =
                  m + MultiIndex.degree α + MultiIndex.degree β by omega]
        _ = (-1 : ℂ) ^ m * ((-1 : ℂ) ^ MultiIndex.degree β *
              ∫ x, (a α β x * coordMultiDeriv α (w : _ → ℂ) x) *
                coordMultiDeriv β (φ : _ → ℂ) x) := by
              congr 2
              exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
                dsimp only [ψ, φβ]; rw [coe_coordMultiDerivTest]; ring)
        _ = _ := by
              rw [hibp2.symm, ← integral_const_mul]
              exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    have hint_γ : ∀ γ ∈ multiIndicesLe N (2 * m),
        Integrable (fun x ↦ ((-1 : ℂ) ^ m * nondivCoeffsOfDivForm m a γ x *
          coordMultiDeriv γ (w : _ → ℂ) x) * φ x) volume := fun γ _ ↦
      integrable_mul_test_of_contOn
        ((continuousOn_const.mul (contDiffOn_nondivCoeffsOfDivForm ha γ).continuousOn).mul
          (contDiff_coordMultiDeriv w.contDiff γ).continuous.continuousOn) φ
    have hint_αβ : ∀ α ∈ multiIndicesLe N m, ∀ β ∈ multiIndicesLe N m,
        Integrable (fun x ↦ ((-1 : ℂ) ^ m *
          coordMultiDeriv β (fun y ↦ a α β y * coordMultiDeriv α (w : _ → ℂ) y) x) *
          φ x) volume := fun α hα β hβ ↦ by
      have hprod_cd : ContDiffOn ℝ (MultiIndex.degree β)
          (fun y ↦ a α β y * coordMultiDeriv α (w : _ → ℂ) y) Ω :=
        ((ha' α β (mem_multiIndicesLe.1 hα) (mem_multiIndicesLe.1 hβ)).of_le
          (by norm_cast; omega)).mul
          ((contDiff_coordMultiDeriv w.contDiff α).contDiffOn.of_le (by exact_mod_cast le_top))
      exact integrable_mul_test_of_contOn (g := fun x ↦ (-1 : ℂ) ^ m *
        coordMultiDeriv β (fun y ↦ a α β y * coordMultiDeriv α (w : _ → ℂ) y) x)
        (continuousOn_const.mul
          (contDiffOn_zero.1 (contDiffOn_coordMultiDeriv Ω.isOpen hprod_cd β (by simp)))) φ
    rw [hF₂w, hF₁w, ← integral_finset_sum_local _ hint_γ, ← integral_double_sum_local _ _ hint_αβ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hxΩ : x ∈ (Ω : Set _)
    · have hpt_eq : (∑ γ ∈ multiIndicesLe N (2 * m),
          nondivCoeffsOfDivForm m a γ x * coordMultiDeriv γ (w : _ → ℂ) x) =
          ∑ α ∈ multiIndicesLe N m, ∑ β ∈ multiIndicesLe N m,
            coordMultiDeriv β (fun y ↦ a α β y * coordMultiDeriv α (w : _ → ℂ) y) x := by
        have hexp_rhs : ∀ α ∈ multiIndicesLe N m, ∀ β ∈ multiIndicesLe N m,
            coordMultiDeriv β (fun y ↦ a α β y * coordMultiDeriv α (w : _ → ℂ) y) x =
              ∑ δ ∈ MultiIndex.iicFinset β, (β.choose δ : ℂ) *
                coordMultiDeriv (β - δ) (a α β) x * coordMultiDeriv (α + δ) (w : _ → ℂ) x :=
          fun α hα β hβ ↦ by
            rw [show (fun y ↦ a α β y * coordMultiDeriv α (w : _ → ℂ) y) =
                coordMultiDeriv α (w : _ → ℂ) * a α β from funext fun y ↦ mul_comm (a α β y) _,
              coordMultiDeriv_mul_complex β
                (((contDiff_coordMultiDeriv w.contDiff α).of_le
                  (by exact_mod_cast le_top)).contDiffAt)
                (((ha' α β (mem_multiIndicesLe.1 hα) (mem_multiIndicesLe.1 hβ)).of_le
                  (by norm_cast; omega)).contDiffAt (Ω.isOpen.mem_nhds hxΩ))]
            refine Finset.sum_congr rfl fun δ _ ↦ ?_
            rw [← coordMultiDeriv_add_index δ α
              ((w.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt), add_comm]; ring
        calc (∑ γ ∈ multiIndicesLe N (2 * m),
              nondivCoeffsOfDivForm m a γ x * coordMultiDeriv γ (w : _ → ℂ) x)
            = ∑ α ∈ multiIndicesLe N m, ∑ β ∈ multiIndicesLe N m, ∑ γ ∈ multiIndicesLe N (2 * m),
                ∑ δ ∈ MultiIndex.iicFinset β, if α + δ = γ then
                  (β.choose δ : ℂ) * coordMultiDeriv (β - δ) (a α β) x *
                    coordMultiDeriv γ (w : _ → ℂ) x else 0 := by
              trans (∑ γ ∈ multiIndicesLe N (2 * m), ∑ α ∈ multiIndicesLe N m,
                ∑ β ∈ multiIndicesLe N m, ∑ δ ∈ MultiIndex.iicFinset β, if α + δ = γ then
                  (β.choose δ : ℂ) * coordMultiDeriv (β - δ) (a α β) x *
                    coordMultiDeriv γ (w : _ → ℂ) x else 0)
              · refine Finset.sum_congr rfl fun γ _ ↦ ?_
                rw [nondivCoeffsOfDivForm_def, Finset.sum_mul]
                refine Finset.sum_congr rfl fun _ _ ↦ ?_
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul, Finset.sum_filter]
              · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun β hβ ↦ by
              rw [hexp_rhs α hα β hβ, Finset.sum_comm]
              refine Finset.sum_congr rfl fun δ hδ ↦ ?_
              have hαδ_mem : α + δ ∈ multiIndicesLe N (2 * m) := by
                rw [mem_multiIndicesLe, MultiIndex.degree_add]
                have := mem_multiIndicesLe.1 hα
                have := (degree_le_of_le (MultiIndex.mem_iicFinset_iff.1 hδ)).trans
                  (mem_multiIndicesLe.1 hβ)
                omega
              rw [Finset.sum_eq_single (α + δ)]
              · simp
              · intro _ _ hne; simp [hne.symm]
              · exact fun hnot ↦ absurd hαδ_mem hnot
      dsimp only
      rw [show (∑ γ ∈ multiIndicesLe N (2 * m),
          ((-1 : ℂ) ^ m * nondivCoeffsOfDivForm m a γ x * coordMultiDeriv γ (w : _ → ℂ) x) * φ x) =
          ((-1 : ℂ) ^ m * ∑ γ ∈ multiIndicesLe N (2 * m),
            nondivCoeffsOfDivForm m a γ x * coordMultiDeriv γ (w : _ → ℂ) x) * φ x by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        show (∑ α ∈ multiIndicesLe N m, ∑ β ∈ multiIndicesLe N m,
          ((-1 : ℂ) ^ m *
            coordMultiDeriv β (fun y ↦ a α β y * coordMultiDeriv α (w : _ → ℂ) y) x) * φ x) =
          ((-1 : ℂ) ^ m * ∑ α ∈ multiIndicesLe N m, ∑ β ∈ multiIndicesLe N m,
            coordMultiDeriv β (fun y ↦ a α β y * coordMultiDeriv α (w : _ → ℂ) y) x) * φ x by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.sum_mul],
        hpt_eq]
    · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (φ.tsupport_subset hm)]
  have hF_ae_all := (ae_restrict_iff' Ω.isOpen.measurableSet).1 hF_ae
  refine (integral_congr_ae (hF_ae_all.mono fun x hx ↦ ?_)).trans hF₁_eq_f
  change u x * F₂ x = u x * F₁ x
  by_cases hxΩ : x ∈ (Ω : Set _)
  · rw [hx hxΩ]
  · dsimp only [F₁, F₂]
    rw [Finset.sum_eq_zero fun γ _ ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ ((hθ_pack γ).2.2.2 hm), mul_zero],
      Finset.sum_eq_zero fun α hα ↦ Finset.sum_eq_zero fun β hβ ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ ((hψ_pack α hα β hβ).2.2.2 hm),
          mul_zero]]

end DivergenceReduction

section PolyharmonicReduction

private lemma sum_fiber_mul {ι κ : Type*} [DecidableEq κ] (T : Finset ι) (S : Finset κ)
    (g : ι → κ) (hg : ∀ γ ∈ T, g γ ∈ S) (c : ι → ℂ) (v : κ → ℂ) :
    (∑ α ∈ S, (∑ γ ∈ T.filter (fun γ ↦ g γ = α), c γ) * v α) =
      ∑ γ ∈ T, c γ * v (g γ) := by
  trans (∑ α ∈ S, ∑ γ ∈ T, if g γ = α then c γ * v α else 0)
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  rw [Finset.sum_eq_single (g γ)]
  · simp
  · intro _ _ hne; simp [hne.symm]
  · exact fun hnot ↦ absurd (hg γ hγ) hnot

private lemma sum_sum_sum_mul {α_t β_t ι : Type*} (S₁ : Finset α_t) (S₂ : Finset β_t)
    (I : Finset ι) (f : ι → α_t → ℂ) (g : ι → β_t → ℂ) :
    (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ i ∈ I, f i a * g i b) =
      ∑ i ∈ I, (∑ a ∈ S₁, f i a) * (∑ b ∈ S₂, g i b) := by
  calc (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ i ∈ I, f i a * g i b)
      = ∑ a ∈ S₁, ∑ i ∈ I, ∑ b ∈ S₂, f i a * g i b :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i ∈ I, ∑ a ∈ S₁, ∑ b ∈ S₂, f i a * g i b := Finset.sum_comm
    _ = ∑ i ∈ I, ∑ a ∈ S₁, f i a * ∑ b ∈ S₂, g i b :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
            (Finset.mul_sum S₂ (g i) (f i a)).symm
    _ = ∑ i ∈ I, (∑ a ∈ S₁, f i a) * (∑ b ∈ S₂, g i b) :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul S₁ (f i) _).symm

private lemma sum_bilinear_fiber_eq {N k m : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → MultiIndex N → MultiIndex N)
    (hdeg : ∀ i : ι, ∀ γ ∈ multiIndicesEq N k, MultiIndex.degree (s i γ) = m)
    (c : MultiIndex N → ℂ) (v : MultiIndex N → ℂ) :
    (∑ α ∈ multiIndicesEq N m, ∑ β ∈ multiIndicesEq N m,
      (∑ i : ι, (∑ γ ∈ (multiIndicesEq N k).filter (fun γ ↦ s i γ = α), c γ) *
        (∑ δ ∈ (multiIndicesEq N k).filter (fun δ ↦ s i δ = β), c δ)) * (v α * v β)) =
    ∑ i : ι, (∑ γ ∈ multiIndicesEq N k, c γ * v (s i γ)) *
      (∑ δ ∈ multiIndicesEq N k, c δ * v (s i δ)) := by
  trans (∑ α ∈ multiIndicesEq N m, ∑ β ∈ multiIndicesEq N m, ∑ i : ι,
    ((∑ γ ∈ (multiIndicesEq N k).filter (fun γ ↦ s i γ = α), c γ) * v α) *
    ((∑ δ ∈ (multiIndicesEq N k).filter (fun δ ↦ s i δ = β), c δ) * v β))
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [sum_sum_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_fiber_mul _ _ _ fun γ hγ ↦ mem_multiIndicesEq.2 (hdeg i γ hγ)]

private lemma sum_bilinear_fiber {N k m : ℕ} {ι : Type*} [Fintype ι]
    (s : ι → MultiIndex N → MultiIndex N)
    (hdeg : ∀ (i : ι) (γ : {γ // γ ∈ multiIndicesEq N k}), MultiIndex.degree (s i γ.1) = m)
    (c : MultiIndex N → ℂ) (u : {α // α ∈ multiIndicesLe N m} → ℂ) (v : MultiIndex N → ℂ) :
    (∑ α ∈ (multiIndicesLe N m).attach, ∑ β ∈ multiIndicesLe N m,
      (-1 : ℂ) ^ (m + MultiIndex.degree β) *
        (∑ i : ι, (∑ γ ∈ (multiIndicesEq N k).filter (fun γ ↦ s i γ = α.1), c γ) *
          (∑ δ ∈ (multiIndicesEq N k).filter (fun δ ↦ s i δ = β), c δ)) * u α * v β) =
    ∑ i : ι,
      (∑ γ ∈ (multiIndicesEq N k).attach,
        c γ.1 * u ⟨s i γ.1, mem_multiIndicesLe.2 (hdeg i γ).le⟩) *
      (∑ δ ∈ multiIndicesEq N k, c δ * v (s i δ)) := by
  let g : ι → {γ // γ ∈ multiIndicesEq N k} → {α // α ∈ multiIndicesLe N m} :=
    fun i γ ↦ ⟨s i γ.1, mem_multiIndicesLe.2 (hdeg i γ).le⟩
  trans (∑ α ∈ (multiIndicesLe N m).attach, ∑ β ∈ multiIndicesLe N m, ∑ i : ι,
    ((∑ γ ∈ (multiIndicesEq N k).attach.filter (fun γ ↦ g i γ = α), c γ.1) * u α) *
    ((∑ δ ∈ (multiIndicesEq N k).filter (fun δ ↦ s i δ = β), c δ) * v β))
  · refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    have hsign : (-1 : ℂ) ^ (m + MultiIndex.degree β) *
        (∑ i : ι, (∑ γ ∈ (multiIndicesEq N k).filter (fun γ ↦ s i γ = α.1), c γ) *
          (∑ δ ∈ (multiIndicesEq N k).filter (fun δ ↦ s i δ = β), c δ)) =
        ∑ i : ι, (∑ γ ∈ (multiIndicesEq N k).filter (fun γ ↦ s i γ = α.1), c γ) *
          (∑ δ ∈ (multiIndicesEq N k).filter (fun δ ↦ s i δ = β), c δ) := by
      by_cases hβ : MultiIndex.degree β = m
      · rw [hβ, ← two_mul, neg_one_pow_two_mul, one_mul]
      · rw [Finset.sum_eq_zero fun i _ ↦ by
          have h0 : (∑ δ ∈ (multiIndicesEq N k).filter (fun δ ↦ s i δ = β), c δ) = 0 :=
            Finset.sum_eq_zero fun δ hδ ↦ by
              rcases Finset.mem_filter.1 hδ with ⟨hδk, hδeq⟩
              exact absurd (by rw [← hδeq]; exact hdeg i ⟨δ, hδk⟩) hβ
          rw [h0, mul_zero], mul_zero]
    rw [hsign, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hatt : (∑ γ ∈ (multiIndicesEq N k).attach.filter (fun γ ↦ g i γ = α), c γ.1) =
        ∑ γ ∈ (multiIndicesEq N k).filter (fun γ ↦ s i γ = α.1), c γ := by
      rw [Finset.sum_filter, Finset.sum_filter]; simp only [g, Subtype.ext_iff]
      exact Finset.sum_attach (multiIndicesEq N k) (fun γ ↦ if s i γ = α.1 then c γ else 0)
    rw [hatt]; ring
  rw [sum_sum_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_fiber_mul _ _ (g i) (fun _ _ ↦ Finset.mem_attach _ _),
    sum_fiber_mul _ _ (s i) (fun δ hδ ↦ mem_multiIndicesLe.2 (hdeg i ⟨δ, hδ⟩).le)]

private lemma degree_two_smul {N : ℕ} (γ : MultiIndex N) :
    MultiIndex.degree (2 • γ) = 2 * MultiIndex.degree γ := by
  simp [MultiIndex.degree_def, ← Finset.mul_sum]

private lemma single_one_le_of_one_le {N : ℕ} {i : Fin N} {δ : MultiIndex N} (hi : 1 ≤ δ i) :
    (Pi.single i 1 : MultiIndex N) ≤ δ := by
  rw [MultiIndex.le_iff]; intro j
  by_cases hji : j = i
  · subst hji; simpa using hi
  · simp [Pi.single_eq_of_ne hji]

private lemma monomialSymbol_single_one {N : ℕ} (i : Fin N) (ξ : EuclideanSpace ℝ (Fin N)) :
    HigherOrderElliptic.monomialSymbol (Pi.single i 1) ξ = ξ i := by
  rw [HigherOrderElliptic.monomialSymbol_def, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · exact fun hnot ↦ absurd (Finset.mem_univ i) hnot

/-- Constant divergence-form coefficients `a_{αβ}` representing the polyharmonic operator
`(-Δ)^m` as `(-1)^m ∑_{|α|, |β| ≤ m} D^β(a_{αβ} D^α u)` for both even and odd orders `m`. -/
def polyharmonicDivCoeffs (N m : ℕ) :
    MultiIndex N → MultiIndex N → EuclideanSpace ℝ (Fin N) → ℂ :=
  if m % 2 = 0 then
    let k := m / 2
    fun α β _ ↦
      (∑ γ ∈ (multiIndicesEq N k).filter (fun γ ↦ 2 • γ = α),
        ((Nat.factorial k / ∏ j : Fin N, Nat.factorial (γ j) : ℕ) : ℂ)) *
      (∑ δ ∈ (multiIndicesEq N k).filter (fun δ ↦ 2 • δ = β),
        ((Nat.factorial k / ∏ j : Fin N, Nat.factorial (δ j) : ℕ) : ℂ))
  else
    let k := m / 2
    fun α β _ ↦ ∑ i : Fin N,
      (∑ γ ∈ (multiIndicesEq N k).filter (fun γ ↦ Pi.single i 1 + 2 • γ = α),
        ((Nat.factorial k / ∏ j : Fin N, Nat.factorial (γ j) : ℕ) : ℂ)) *
      (∑ δ ∈ (multiIndicesEq N k).filter (fun δ ↦ Pi.single i 1 + 2 • δ = β),
        ((Nat.factorial k / ∏ j : Fin N, Nat.factorial (δ j) : ℕ) : ℂ))

/-- Unfolding equation for `polyharmonicDivCoeffs`. -/
theorem polyharmonicDivCoeffs_def (N m : ℕ) :
    polyharmonicDivCoeffs N m =
      if m % 2 = 0 then
        let k := m / 2
        fun α β _ ↦
          (∑ γ ∈ (multiIndicesEq N k).filter (fun γ ↦ 2 • γ = α),
            ((Nat.factorial k / ∏ j : Fin N, Nat.factorial (γ j) : ℕ) : ℂ)) *
          (∑ δ ∈ (multiIndicesEq N k).filter (fun δ ↦ 2 • δ = β),
            ((Nat.factorial k / ∏ j : Fin N, Nat.factorial (δ j) : ℕ) : ℂ))
      else
        let k := m / 2
        fun α β _ ↦ ∑ i : Fin N,
          (∑ γ ∈ (multiIndicesEq N k).filter (fun γ ↦ Pi.single i 1 + 2 • γ = α),
            ((Nat.factorial k / ∏ j : Fin N, Nat.factorial (γ j) : ℕ) : ℂ)) *
          (∑ δ ∈ (multiIndicesEq N k).filter (fun δ ↦ Pi.single i 1 + 2 • δ = β),
            ((Nat.factorial k / ∏ j : Fin N, Nat.factorial (δ j) : ℕ) : ℂ)) := by rfl

/-- Constant divergence-form coefficients `polyharmonicDivCoeffs N m` satisfy
`HasDivFormCoeffAssumptions`. -/
theorem hasDivFormCoeffAssumptions_polyharmonicDivCoeffs
    {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} :
    HasDivFormCoeffAssumptions Ω m (polyharmonicDivCoeffs N m) := by
  rw [hasDivFormCoeffAssumptions_def]; intro α β _ _
  rw [show polyharmonicDivCoeffs N m α β = fun _ ↦ polyharmonicDivCoeffs N m α β 0 from
    funext fun _ ↦ by rw [polyharmonicDivCoeffs_def]; split_ifs <;> rfl]
  exact contDiffOn_const

/-- Uniform divergence-form ellipticity of `polyharmonicDivCoeffs N m` with ellipticity constant
`λ = 1`. -/
theorem isDivFormElliptic_polyharmonicDivCoeffs
    {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))} :
    IsDivFormElliptic Ω m (polyharmonicDivCoeffs N m) := by
  rw [isDivFormElliptic_def]
  refine ⟨1, zero_lt_one, fun x _ ξ ↦ ?_⟩
  rw [one_mul]
  let k := m / 2
  let coeff : MultiIndex N → ℂ :=
    fun γ ↦ ((Nat.factorial k / ∏ j : Fin N, Nat.factorial (γ j) : ℕ) : ℂ)
  let mon : MultiIndex N → ℂ := fun α ↦ (HigherOrderElliptic.monomialSymbol α ξ : ℂ)
  have hmon_add : ∀ α β, (monomialMultiIndex (α + β) ξ : ℂ) = mon α * mon β := fun α β ↦ by
    rw [monomialMultiIndex_eq_monomialSymbol, HigherOrderElliptic.monomialSymbol_add,
      Complex.ofReal_mul]
  have hsum_even :
      (∑ γ ∈ multiIndicesEq N k, coeff γ * mon (2 • γ)) = ((‖ξ‖ ^ (2 * k) : ℝ) : ℂ) := by
    rw [← HigherOrderElliptic.sum_multinomial_monomialSymbol_two_smul k ξ]; push_cast; rfl
  by_cases hm_even : m % 2 = 0
  · have hm_eq : m = 2 * k := by omega
    have hdeg : ∀ (_ : Unit), ∀ γ ∈ multiIndicesEq N k, MultiIndex.degree (2 • γ) = m :=
      fun _ γ hγ ↦ by rw [degree_two_smul, mem_multiIndicesEq.1 hγ, hm_eq]
    rw [show (∑ α ∈ multiIndicesEq N m, ∑ β ∈ multiIndicesEq N m,
        polyharmonicDivCoeffs N m α β x * (monomialMultiIndex (α + β) ξ : ℂ)) =
        ∑ α ∈ multiIndicesEq N m, ∑ β ∈ multiIndicesEq N m,
          (∑ _ : Unit, (∑ γ ∈ (multiIndicesEq N k).filter (fun γ ↦ 2 • γ = α), coeff γ) *
            (∑ δ ∈ (multiIndicesEq N k).filter (fun δ ↦ 2 • δ = β), coeff δ)) * (mon α * mon β) from
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
        rw [polyharmonicDivCoeffs_def, ite_eq_left_iff.mpr fun h ↦ absurd hm_even h, hmon_add,
          Fintype.sum_unique],
      sum_bilinear_fiber_eq (k := k) (fun (_ : Unit) γ ↦ 2 • γ) hdeg coeff mon,
      Fintype.sum_unique, hsum_even, ← Complex.ofReal_mul, Complex.ofReal_re, ← pow_add,
      show 2 * k + 2 * k = 2 * m by omega]
  · have hm_eq : m = 2 * k + 1 := by omega
    have hdeg : ∀ i : Fin N, ∀ γ ∈ multiIndicesEq N k,
        MultiIndex.degree (Pi.single i 1 + 2 • γ) = m := fun i γ hγ ↦ by
      rw [MultiIndex.degree_add, MultiIndex.degree_single, degree_two_smul,
        mem_multiIndicesEq.1 hγ, hm_eq]; omega
    have hfac : ∀ i : Fin N,
        (∑ γ ∈ multiIndicesEq N k, coeff γ * mon (Pi.single i 1 + 2 • γ)) =
          ((ξ i * ‖ξ‖ ^ (2 * k) : ℝ) : ℂ) := fun i ↦ by
      rw [show (∑ γ ∈ multiIndicesEq N k, coeff γ * mon (Pi.single i 1 + 2 • γ)) =
          (ξ i : ℂ) * ∑ γ ∈ multiIndicesEq N k, coeff γ * mon (2 • γ) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        dsimp only [mon]
        rw [HigherOrderElliptic.monomialSymbol_add, monomialSymbol_single_one, Complex.ofReal_mul]
        ring, hsum_even, Complex.ofReal_mul]
    have hnorm_sq : ∑ i : Fin N, (ξ i) ^ 2 = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have htot : (∑ i : Fin N, ((ξ i * ‖ξ‖ ^ (2 * k) : ℝ) : ℂ) *
        ((ξ i * ‖ξ‖ ^ (2 * k) : ℝ) : ℂ)) = ((‖ξ‖ ^ (2 * m) : ℝ) : ℂ) := by
      rw [show (∑ i : Fin N, ((ξ i * ‖ξ‖ ^ (2 * k) : ℝ) : ℂ) * ((ξ i * ‖ξ‖ ^ (2 * k) : ℝ) : ℂ)) =
          (((∑ i : Fin N, (ξ i) ^ 2) * (‖ξ‖ ^ (2 * k) * ‖ξ‖ ^ (2 * k)) : ℝ) : ℂ) by
        push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        hnorm_sq, ← pow_add, ← pow_add, show 2 + (2 * k + 2 * k) = 2 * m by omega]
    rw [show (∑ α ∈ multiIndicesEq N m, ∑ β ∈ multiIndicesEq N m,
        polyharmonicDivCoeffs N m α β x * (monomialMultiIndex (α + β) ξ : ℂ)) =
        ∑ α ∈ multiIndicesEq N m, ∑ β ∈ multiIndicesEq N m,
          (∑ i : Fin N,
            (∑ γ ∈ (multiIndicesEq N k).filter (fun γ ↦ Pi.single i 1 + 2 • γ = α), coeff γ) *
            (∑ δ ∈ (multiIndicesEq N k).filter (fun δ ↦ Pi.single i 1 + 2 • δ = β), coeff δ)) *
          (mon α * mon β) from
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
        rw [polyharmonicDivCoeffs_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm_even, hmon_add],
      sum_bilinear_fiber_eq (k := k) (fun (i : Fin N) γ ↦ Pi.single i 1 + 2 • γ) hdeg coeff mon,
      Finset.sum_congr rfl fun i _ ↦ by rw [hfac i], htot, Complex.ofReal_re]

private lemma coordMultiDeriv_finset_sum {N : ℕ} {ι : Type*} (α : MultiIndex N) (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin N) → ℂ} {x : EuclideanSpace ℝ (Fin N)}
    (hf : ∀ i ∈ s, ContDiffAt ℝ (MultiIndex.degree α) (f i) x) :
    coordMultiDeriv α (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, coordMultiDeriv α (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact coordMultiDeriv_zero_fun α x
  | @insert a s ha ih =>
    rw [show (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y from
        funext fun _ ↦ Finset.sum_insert ha,
      coordMultiDeriv_add α (hf a (Finset.mem_insert_self a s))
        (ContDiffAt.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sum_multinomial_pred_eq {N k : ℕ} {δ : MultiIndex N}
    (hδ : MultiIndex.degree δ = k + 1) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ 1 ≤ δ i),
      Nat.factorial k / MultiIndex.factorial (δ - Pi.single i 1)) =
    Nat.factorial (k + 1) / MultiIndex.factorial δ := by
  have hdvd : MultiIndex.factorial δ ∣ Nat.factorial (k + 1) := by
    rw [MultiIndex.factorial_def, ← hδ, MultiIndex.degree_def]
    exact Nat.prod_factorial_dvd_factorial_sum Finset.univ δ
  refine Nat.eq_of_mul_eq_mul_right (MultiIndex.factorial_pos δ) ?_
  rw [Nat.div_mul_cancel hdvd, Nat.factorial_succ, Finset.sum_mul, Finset.sum_filter]
  have hterm : ∀ i : Fin N,
      (if 1 ≤ δ i then
        (Nat.factorial k / MultiIndex.factorial (δ - Pi.single i 1)) * MultiIndex.factorial δ
      else 0) = δ i * Nat.factorial k := fun i ↦ by
    split_ifs with hi
    · have hle := single_one_le_of_one_le hi
      let γ : MultiIndex N := δ - Pi.single i 1
      have hγ_deg : MultiIndex.degree γ = k := by
        rw [MultiIndex.degree_sub hle, hδ, MultiIndex.degree_single]; omega
      have hγ_dvd : MultiIndex.factorial γ ∣ Nat.factorial k := by
        rw [MultiIndex.factorial_def, ← hγ_deg, MultiIndex.degree_def]
        exact Nat.prod_factorial_dvd_factorial_sum Finset.univ γ
      have hdf : MultiIndex.factorial δ = δ i * MultiIndex.factorial γ := by
        calc MultiIndex.factorial δ
            = MultiIndex.factorial (Pi.single i 1 + γ) := by
                rw [add_comm, MultiIndex.sub_add_cancel hle]
          _ = (γ i + 1) * MultiIndex.factorial γ := MultiIndex.factorial_single_one_add i γ
          _ = δ i * MultiIndex.factorial γ := by
                congr 1; change δ i - (Pi.single i (1 : ℕ) : MultiIndex N) i + 1 = δ i; simp; omega
      rw [hdf, show (Nat.factorial k / MultiIndex.factorial γ) * (δ i * MultiIndex.factorial γ) =
        δ i * ((Nat.factorial k / MultiIndex.factorial γ) * MultiIndex.factorial γ) by ring,
        Nat.div_mul_cancel hγ_dvd]
    · simp [show δ i = 0 by omega]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul, ← MultiIndex.degree_def, hδ]

private lemma iteratedLaplacian_eq_sum_multiIndicesEq {N : ℕ} (k : ℕ)
    {φ : EuclideanSpace ℝ (Fin N) → ℂ} (hφ : ContDiff ℝ ∞ φ) (x : EuclideanSpace ℝ (Fin N)) :
    iteratedLaplacian k φ x =
      ∑ δ ∈ multiIndicesEq N k,
        ((Nat.factorial k / ∏ j : Fin N, Nat.factorial (δ j) : ℕ) : ℂ) *
          coordMultiDeriv (2 • δ) φ x := by
  induction k generalizing φ x with
  | zero => simp [iteratedLaplacian_zero, multiIndicesEq_zero, coordMultiDeriv_zero]
  | succ k ih =>
    let ψ : EuclideanSpace ℝ (Fin N) → ℂ := fun y ↦ ∑ i : Fin N, coordMultiDeriv (Pi.single i 2) φ y
    have hψ : ContDiff ℝ ∞ ψ := ContDiff.sum fun i _ ↦ contDiff_coordMultiDeriv hφ (Pi.single i 2)
    rw [iteratedLaplacian_succ, ih hψ x]
    have hexp : ∀ γ ∈ multiIndicesEq N k,
        coordMultiDeriv (2 • γ) ψ x =
          ∑ i : Fin N, coordMultiDeriv (2 • (Pi.single i 1 + γ)) φ x := fun γ _ ↦ by
      rw [coordMultiDeriv_finset_sum (2 • γ) Finset.univ fun i _ ↦
        ((contDiff_coordMultiDeriv hφ (Pi.single i 2)).of_le (by exact_mod_cast le_top)).contDiffAt]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← coordMultiDeriv_add_index (2 • γ) (Pi.single i 2)
        ((hφ.of_le (by exact_mod_cast le_top)).contDiffAt),
        show 2 • γ + Pi.single i 2 = 2 • (Pi.single i 1 + γ) from funext fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp; omega
          · simp [Pi.single_eq_of_ne hji]]
    trans (∑ i : Fin N, ∑ γ ∈ multiIndicesEq N k,
      ((Nat.factorial k / MultiIndex.factorial γ : ℕ) : ℂ) *
        coordMultiDeriv (2 • (Pi.single i 1 + γ)) φ x)
    · rw [Finset.sum_congr rfl fun γ hγ ↦ by
        rw [hexp γ hγ, ← MultiIndex.factorial_def, Finset.mul_sum], Finset.sum_comm]
    have hmem : ∀ i : Fin N, ∀ γ ∈ multiIndicesEq N k,
        Pi.single i 1 + γ ∈ multiIndicesEq N (k + 1) := fun i γ hγ ↦ by
      rw [mem_multiIndicesEq, MultiIndex.degree_add, MultiIndex.degree_single,
        mem_multiIndicesEq.1 hγ, add_comm]
    have hstep2 : ∀ i : Fin N,
        (∑ γ ∈ multiIndicesEq N k,
          ((Nat.factorial k / MultiIndex.factorial γ : ℕ) : ℂ) *
            coordMultiDeriv (2 • (Pi.single i 1 + γ)) φ x) =
        ∑ δ ∈ multiIndicesEq N (k + 1),
          (if 1 ≤ δ i then
            ((Nat.factorial k / MultiIndex.factorial (δ - Pi.single i 1) : ℕ) : ℂ)
          else 0) * coordMultiDeriv (2 • δ) φ x := fun i ↦ by
      rw [← sum_fiber_mul (multiIndicesEq N k) (multiIndicesEq N (k + 1))
        (fun γ ↦ Pi.single i 1 + γ) (hmem i)
        (fun γ ↦ ((Nat.factorial k / MultiIndex.factorial γ : ℕ) : ℂ))
        (fun δ ↦ coordMultiDeriv (2 • δ) φ x)]
      refine Finset.sum_congr rfl fun δ hδ ↦ ?_
      congr 1; split_ifs with hi
      · have hle := single_one_le_of_one_le hi
        rw [show (multiIndicesEq N k).filter (fun γ ↦ Pi.single i 1 + γ = δ) =
            {δ - Pi.single i 1} by
          ext γ; simp only [Finset.mem_filter, mem_multiIndicesEq, Finset.mem_singleton]
          refine ⟨fun ⟨_, hadd⟩ ↦ funext fun j ↦ ?_, fun h ↦ h ▸ ⟨?_, ?_⟩⟩
          · have hj := congrFun hadd j
            change (Pi.single i (1 : ℕ) : MultiIndex N) j + γ j = δ j at hj
            change γ j = δ j - (Pi.single i (1 : ℕ) : MultiIndex N) j; omega
          · rw [MultiIndex.degree_sub hle, mem_multiIndicesEq.1 hδ, MultiIndex.degree_single]; omega
          · rw [add_comm, MultiIndex.sub_add_cancel hle], Finset.sum_singleton]
      · rw [show (multiIndicesEq N k).filter (fun γ ↦ Pi.single i 1 + γ = δ) = ∅ by
          ext γ; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ hadd; have hj := congrFun hadd i
          change (Pi.single i (1 : ℕ) : MultiIndex N) i + γ i = δ i at hj
          simp at hj; omega, Finset.sum_empty]
    rw [Finset.sum_congr rfl fun i _ ↦ hstep2 i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ hδ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.sum_filter, ← Nat.cast_sum,
      sum_multinomial_pred_eq (mem_multiIndicesEq.1 hδ), MultiIndex.factorial_def]

private lemma localWeakMultiDeriv_ae_eq_of_ne_top {N k₁ k₂ : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))} {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp₁ : p₁ ≠ ⊤) (hp₂ : p₂ ≠ ⊤) {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hu₁ : MemComplexWkpLoc Ω p₁ k₁ u) (hu₂ : MemComplexWkpLoc Ω p₂ k₂ u)
    (α : MultiIndex N) (hα₁ : MultiIndex.degree α ≤ k₁) (hα₂ : MultiIndex.degree α ≤ k₂) :
    localWeakMultiDeriv α hα₁ hu₁ =ᵐ[volume.restrict (Ω : Set _)]
      localWeakMultiDeriv α hα₂ hu₂ := by
  refine ae_eq_of_integral_complexTestFunction_eq
    (memComplexLpLoc_one_localWeakMultiDeriv hu₁ α hα₁)
    (memComplexLpLoc_one_localWeakMultiDeriv hu₂ α hα₂) fun φ ↦ ?_
  have hφ_cd : ContDiffOn ℝ (MultiIndex.degree α) (φ : _ → ℂ) Ω :=
    φ.contDiff.contDiffOn.of_le (by exact_mod_cast le_top)
  rw [HigherOrderElliptic.integral_localWeakMultiDeriv_mul_contDiffOn_compactSupport hp₁ hu₁
      α hα₁ hφ_cd φ.hasCompactSupport φ.tsupport_subset,
    HigherOrderElliptic.integral_localWeakMultiDeriv_mul_contDiffOn_compactSupport hp₂ hu₂
      α hα₂ hφ_cd φ.hasCompactSupport φ.tsupport_subset]

/-- Every polyharmonic weak solution `u` of `(-Δ)^m u = g(x, u)` in `Ω` belongs to
`W^{m, 2}_loc(Ω; ℂ)` and is a divergence-form weak solution with constant coefficients
`polyharmonicDivCoeffs N m`. -/
theorem isDivFormWeakSolution_polyharmonic
    {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {g : EuclideanSpace ℝ (Fin N) → ℂ → ℂ} {u : EuclideanSpace ℝ (Fin N) → ℂ}
    (hf : MemComplexLpLoc Ω 1 (fun x ↦ g x (u x)))
    (hpoly : IsPolyharmonicWeakSolution Ω m g u) :
    MemComplexWkpRealLoc Ω 2 m u ∧
      IsDivFormWeakSolution Ω m (polyharmonicDivCoeffs N m) (fun x ↦ g x (u x)) u := by
  rcases (isPolyharmonicWeakSolution_def Ω m g u).1 hpoly with ⟨hu₂, heven, hodd⟩
  refine ⟨?_, ?_⟩
  · rw [memComplexWkpRealLoc_def]
    have h12 : (1 : ℝ) ≤ 2 := by norm_num
    have : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨ENNReal.one_le_ofReal.2 h12⟩
    exact ⟨h12, hu₂.mono_exponent (by norm_num)⟩
  · rw [isDivFormWeakSolution_def]
    let hu₁ : MemComplexWkpLoc Ω 1 m u := hu₂.mono_exponent one_le_two
    refine ⟨hf, hu₁, fun φ ↦ ?_⟩
    let k := m / 2
    let coeff : MultiIndex N → ℂ :=
      fun γ ↦ ((Nat.factorial k / ∏ j : Fin N, Nat.factorial (γ j) : ℕ) : ℂ)
    by_cases hm_even : m % 2 = 0
    · have hk : m = 2 * k := by omega
      rw [← heven k hk φ]
      have hdeg : ∀ (_ : Unit) (γ : {γ // γ ∈ multiIndicesEq N k}),
          MultiIndex.degree (2 • γ.1) = m :=
        fun _ γ ↦ by rw [degree_two_smul, mem_multiIndicesEq.1 γ.2, hk]
      have hdeg_le2 : ∀ γ : {γ // γ ∈ multiIndicesEq N k},
          MultiIndex.degree (2 • γ.1) ≤ 2 * k :=
        fun γ ↦ by rw [degree_two_smul, mem_multiIndicesEq.1 γ.2]
      have hae_all : ∀ᵐ x ∂volume, x ∈ (Ω : Set _) →
          ∀ γ : {γ // γ ∈ multiIndicesEq N k},
            localWeakMultiDeriv (2 • γ.1) (hdeg () γ).le hu₁ x =
              localWeakMultiDeriv (2 • γ.1) (hdeg_le2 γ) (hk ▸ hu₂) x :=
        (ae_restrict_iff' Ω.isOpen.measurableSet).1 (ae_all_iff.2 fun γ ↦
          localWeakMultiDeriv_ae_eq_of_ne_top (by simp) (by simp)
            hu₁ (hk ▸ hu₂) (2 • γ.1) (hdeg () γ).le (hdeg_le2 γ))
      refine integral_congr_ae (hae_all.mono fun x hx ↦ ?_)
      dsimp only
      trans ((∑ γ ∈ (multiIndicesEq N k).attach,
          coeff γ.1 * localWeakMultiDeriv (2 • γ.1) (hdeg () γ).le hu₁ x) *
        iteratedLaplacian k (φ : _ → ℂ) x)
      · trans (∑ α ∈ (multiIndicesLe N m).attach, ∑ β ∈ multiIndicesLe N m,
          (-1 : ℂ) ^ (m + MultiIndex.degree β) *
            (∑ _ : Unit, (∑ γ ∈ (multiIndicesEq N k).filter (fun γ ↦ 2 • γ = α.1), coeff γ) *
              (∑ δ ∈ (multiIndicesEq N k).filter (fun δ ↦ 2 • δ = β), coeff δ)) *
            localWeakMultiDeriv α.1 (mem_multiIndicesLe.1 α.2) hu₁ x *
            coordMultiDeriv β (φ : _ → ℂ) x)
        · exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
            rw [polyharmonicDivCoeffs_def, ite_eq_left_iff.mpr fun h ↦ absurd hm_even h,
              Fintype.sum_unique]
        · rw [sum_bilinear_fiber (k := k) (fun (_ : Unit) γ ↦ 2 • γ) hdeg coeff
            (fun α ↦ localWeakMultiDeriv α.1 (mem_multiIndicesLe.1 α.2) hu₁ x)
            (fun β ↦ coordMultiDeriv β (φ : _ → ℂ) x),
            Fintype.sum_unique, ← iteratedLaplacian_eq_sum_multiIndicesEq k φ.contDiff x]
      by_cases hxΩ : x ∈ (Ω : Set _)
      · congr 1; rw [weakIteratedLaplacian_def]
        exact Finset.sum_congr rfl fun γ _ ↦ by dsimp only [coeff]; rw [hx hxΩ γ]
      · have hφ0 : (φ : _ → ℂ) =ᶠ[𝓝 x] 0 :=
          notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hxΩ (φ.tsupport_subset hm)
        simp [show iteratedLaplacian k (φ : _ → ℂ) x = 0 by
          rw [iteratedLaplacian_eq_sum_multiIndicesEq k φ.contDiff x]
          exact Finset.sum_eq_zero fun δ _ ↦ by
            rw [coordMultiDeriv_congr_of_eventuallyEq (2 • δ) hφ0, coordMultiDeriv_zero_fun,
              mul_zero]]
    · have hk : m = 2 * k + 1 := by omega
      rw [← hodd k hk φ]
      have hdeg : ∀ (i : Fin N) (γ : {γ // γ ∈ multiIndicesEq N k}),
          MultiIndex.degree (Pi.single i 1 + 2 • γ.1) = m := fun i γ ↦ by
        rw [MultiIndex.degree_add, MultiIndex.degree_single, degree_two_smul,
          mem_multiIndicesEq.1 γ.2, hk]; omega
      have hae_all : ∀ᵐ x ∂volume, x ∈ (Ω : Set _) →
          ∀ (p : Fin N × {γ // γ ∈ multiIndicesEq N k}),
            localWeakMultiDeriv (Pi.single p.1 1 + 2 • p.2.1) (hdeg p.1 p.2).le hu₁ x =
              localWeakMultiDeriv (Pi.single p.1 1 + 2 • p.2.1) (hdeg p.1 p.2).le hu₂ x :=
        (ae_restrict_iff' Ω.isOpen.measurableSet).1 (ae_all_iff.2 fun p ↦
          localWeakMultiDeriv_ae_eq_of_ne_top (by simp) (by simp) hu₁ hu₂
            (Pi.single p.1 1 + 2 • p.2.1) (hdeg p.1 p.2).le (hdeg p.1 p.2).le)
      have hdlap : ∀ (i : Fin N) (y : EuclideanSpace ℝ (Fin N)),
          coordMultiDeriv (Pi.single i 1) (iteratedLaplacian k (φ : _ → ℂ)) y =
            ∑ δ ∈ multiIndicesEq N k,
              coeff δ * coordMultiDeriv (Pi.single i 1 + 2 • δ) (φ : _ → ℂ) y := fun i y ↦ by
        rw [show iteratedLaplacian k (φ : _ → ℂ) = _ from
          funext (iteratedLaplacian_eq_sum_multiIndicesEq k φ.contDiff),
          coordMultiDeriv_finset_sum (Pi.single i 1) _ fun δ _ ↦
            (contDiff_const.mul (contDiff_coordMultiDeriv φ.contDiff (2 • δ)) |>.of_le
              (by exact_mod_cast le_top)).contDiffAt]
        refine Finset.sum_congr rfl fun δ _ ↦ ?_
        rw [show (fun z ↦ coeff δ * coordMultiDeriv (2 • δ) (φ : _ → ℂ) z) =
            coeff δ • coordMultiDeriv (2 • δ) (φ : _ → ℂ) from rfl,
          coordMultiDeriv_smul_complex (Pi.single i 1) (coeff δ)
            ((contDiff_coordMultiDeriv φ.contDiff (2 • δ)).of_le
              (by exact_mod_cast le_top)).contDiffAt,
          ← coordMultiDeriv_add_index (Pi.single i 1) (2 • δ)
            ((φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt)]
      refine integral_congr_ae (hae_all.mono fun x hx ↦ ?_)
      dsimp only
      trans (∑ i : Fin N,
        (∑ γ ∈ (multiIndicesEq N k).attach,
          coeff γ.1 * localWeakMultiDeriv (Pi.single i 1 + 2 • γ.1) (hdeg i γ).le hu₁ x) *
        coordMultiDeriv (Pi.single i 1) (iteratedLaplacian k (φ : _ → ℂ)) x)
      · trans (∑ α ∈ (multiIndicesLe N m).attach, ∑ β ∈ multiIndicesLe N m,
          (-1 : ℂ) ^ (m + MultiIndex.degree β) *
            (∑ i : Fin N,
              (∑ γ ∈ (multiIndicesEq N k).filter (fun γ ↦ Pi.single i 1 + 2 • γ = α.1), coeff γ) *
              (∑ δ ∈ (multiIndicesEq N k).filter (fun δ ↦ Pi.single i 1 + 2 • δ = β), coeff δ)) *
            localWeakMultiDeriv α.1 (mem_multiIndicesLe.1 α.2) hu₁ x *
            coordMultiDeriv β (φ : _ → ℂ) x)
        · exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
            rw [polyharmonicDivCoeffs_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm_even]
        · exact (sum_bilinear_fiber (k := k) (fun (i : Fin N) γ ↦ Pi.single i 1 + 2 • γ) hdeg coeff
            (fun α ↦ localWeakMultiDeriv α.1 (mem_multiIndicesLe.1 α.2) hu₁ x)
            (fun β ↦ coordMultiDeriv β (φ : _ → ℂ) x)).trans
            (Finset.sum_congr rfl fun i _ ↦ by rw [hdlap i x])
      by_cases hxΩ : x ∈ (Ω : Set _)
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        exact Finset.sum_congr rfl fun γ _ ↦ by dsimp only [coeff]; rw [hx hxΩ (i, γ)]
      · have hφ0 : (φ : _ → ℂ) =ᶠ[𝓝 x] 0 :=
          notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hxΩ (φ.tsupport_subset hm)
        have hdlap0 : ∀ i : Fin N,
            coordMultiDeriv (Pi.single i 1) (iteratedLaplacian k (φ : _ → ℂ)) x = 0 := fun i ↦ by
          rw [hdlap i x]
          exact Finset.sum_eq_zero fun δ _ ↦ by
            rw [coordMultiDeriv_congr_of_eventuallyEq (Pi.single i 1 + 2 • δ) hφ0,
              coordMultiDeriv_zero_fun, mul_zero]
        simp [hdlap0]

end PolyharmonicReduction

end Papers.arxiv_2202_11408
