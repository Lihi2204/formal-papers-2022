module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, "Consistent
   approximations in composite optimization", arXiv:2201.05250,
   https://arxiv.org/abs/2201.05250, DOI: https://doi.org/10.1007/s10107-022-01909-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05250.Consistency
public import PaperLib.Optimization.VariationalStability.TruncatedExcess
public import PaperLib.Optimization.VariationalStability.SubdiffStability

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Quantitative Error Bounds and Subgradient Stability

This module formalizes Section 6 (first half) of Johannes O. Royset, *Consistent approximations in
composite optimization* (`arXiv:2201.05250`): canonical product norms (`(6.1)`–`(6.2)`), composite
solution-error stability, componentwise excess decomposition (`innerMapSupEdist`,
`innerSubdiffSupExcess`), and Attouch–Wets subgradient stability counterexamples and repairs.

## Main declarations

- `Papers.arxiv_2201_05250.compositeIn_norm`, `Papers.arxiv_2201_05250.compositeOut_norm`,
  `Papers.arxiv_2201_05250.compositeGraph_norm`.
- `Papers.arxiv_2201_05250.truncEdistExcess_approxSolSet_compositeOptMap_le`,
  `Papers.arxiv_2201_05250.truncEdistExcess_approxSolSet_compositeOptMap_le_of_le_ofReal`.
- `Papers.arxiv_2201_05250.innerMapSupEdist`, `Papers.arxiv_2201_05250.innerSubdiffSupExcess`,
  `Papers.arxiv_2201_05250.truncEdistExcess_setValuedGraph_compositeOptMap_le`.
- `Papers.arxiv_2201_05250.subdiffStability_counterexample_twoSided`,
  `Papers.arxiv_2201_05250.indicator_distinct_domains_discrepancy`,
  `Papers.arxiv_2201_05250.subdiff_twoSided_stability_of_conjugate_bound`,
  `Papers.arxiv_2201_05250.exists_subdiff_excess_stability_coe_le_ofReal_sqrt`.

## Source correspondence

- `\eqref{eqn:normCompThm}`–`\eqref{eqn:normCompThm2}` (lines 865–875): `compositeIn_norm`,
  `compositeOut_norm`, `compositeGraph_norm`, `epigraph_prod_norm`, `subdiffGraph_prod_norm`.
- Proposition 6.1  (lines 876–881):
  `truncEdistExcess_approxSolSet_edist_compositeOptMap_le` through
  `truncEdistExcess_approxSolSet_compositeOptMap_le_of_le_ofReal`.
- Theorem 6.2  (lines 887–916): `innerMapSupEdist`,
  `innerSubdiffSupExcess`, `truncEdistExcess_setValuedGraph_compositeOptMap_le`,
  `truncEdistExcess_setValuedGraph_compositeOptMap_toReal_le`,
  `truncEdistExcess_setValuedGraph_compositeOptMap_le_of_same_inner`.
- Proposition 6.3  (lines 925–930):
  `subdiffStability_counterexample_twoSided` through
  `exists_subdiff_excess_stability_coe_le_ofReal_sqrt`.

## Formalization Notes

Proposition 6.3 omits two hypotheses from Attouch–Wets Theorem 5.2:
(1) without conjugate origin-distance bounds (`subdiff_twoSided_stability_of_conjugate_bound`),
`d̂_1(gph ∂h^ν, gph ∂h)` diverges (`subdiffStability_counterexample_twoSided`), while fixed-target
one-sided excess holds with `(ρ, h)`-dependent constants (`exists_subdiff_excess_stability`);
(2) uniform supremum bounds on `B(0, ρ̄)` fail when `h, h^ν` have distinct indicator domains
(`indicator_distinct_domains_discrepancy`), and `ρ`-only constants fail for variable `h`
(`not_exists_subdiff_excess_universal_const`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2201_05250

open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal Pointwise InnerProductSpace

/-! ### Canonical Product Norms for Composite Optimality Mappings -/

section ProductNorms

variable {n m : ℕ}

/-- The product norm on the composite input space `ℝ^n × ℝ^m × ℝ^m` is `max ‖x‖ (max ‖y‖ ‖z‖)`. -/
theorem compositeIn_norm (x : EuclideanSpace ℝ (Fin n)) (y z : EuclideanSpace ℝ (Fin m)) :
    ‖(x, y, z)‖ = max ‖x‖ (max ‖y‖ ‖z‖) := by simp [Prod.norm_def]

/-- The product norm on the composite output space `ℝ^m × ℝ^m × ℝ^n` is `max ‖u‖ (max ‖v‖ ‖w‖)`. -/
theorem compositeOut_norm (u v : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin n)) :
    ‖(u, v, w)‖ = max ‖u‖ (max ‖v‖ ‖w‖) := by simp [Prod.norm_def]

/-- The product norm on the composite graph space equals `max` of the input and output norms. -/
theorem compositeGraph_norm (x : EuclideanSpace ℝ (Fin n)) (y z u v : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) :
    ‖((x, y, z), (u, v, w))‖ = max (max ‖x‖ (max ‖y‖ ‖z‖)) (max ‖u‖ (max ‖v‖ ‖w‖)) := by
  simp [Prod.norm_def]

/-- The product norm on the epigraph space `ℝ^m × ℝ` equals `max ‖z‖ |α|`. -/
theorem epigraph_prod_norm (z : EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    ‖(z, α)‖ = max ‖z‖ |α| := by simp [Prod.norm_def]

/-- The product norm on the subdifferential graph space `ℝ^m × ℝ^m` equals `max ‖z‖ ‖v‖`. -/
theorem subdiffGraph_prod_norm (z v : EuclideanSpace ℝ (Fin m)) :
    ‖(z, v)‖ = max ‖z‖ ‖v‖ := by simp [Prod.norm_def]

end ProductNorms

/-! ### Quantitative Solution Error in Composite Optimality Conditions -/

section SolutionError

private lemma approxSolSet_eq_dom_dist {α β : Type*} [PseudoMetricSpace β] [Zero β]
    (T : α → Set β) (δ : ℝ) :
    approxSolSet T δ = {p | ∃ q, (p, q) ∈ setValuedGraph T ∧ dist q 0 ≤ δ} := by
  ext p; simp only [mem_approxSolSet_iff, mem_setValuedGraph_iff, Metric.mem_closedBall,
    mem_ofPred_eq]

private lemma setOf_edist_eq_dom_edist {α β : Type*} [PseudoMetricSpace β] [Zero β]
    (T : α → Set β) (ε : ℝ≥0∞) :
    {p | ∃ q ∈ T p, edist q 0 ≤ ε} = {p | ∃ q, (p, q) ∈ setValuedGraph T ∧ edist q 0 ≤ ε} := by
  ext p; simp only [mem_setValuedGraph_iff, mem_ofPred_eq]

variable {n m : ℕ} {Xν X : Set (EuclideanSpace ℝ (Fin n))}
  {hν h : EuclideanSpace ℝ (Fin m) → EReal}
  {Fν F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- Extended-real tolerance quantitative solution error for composite optimality mappings under
`IsCompositeProblem X h F` and `δ ≤ ρ`. -/
theorem truncEdistExcess_approxSolSet_edist_compositeOptMap_le (hp : IsCompositeProblem X h F)
    {ρ δ : ℝ} {ε : ℝ≥0∞} (hδρ : δ ≤ ρ) (hε : ENNReal.ofReal δ + Metric.truncEdistExcess ρ
      (setValuedGraph (compositeOptMap Xν hν Fν)) (setValuedGraph (compositeOptMap X h F)) ≤ ε) :
    Metric.truncEdistExcess ρ (approxSolSet (compositeOptMap Xν hν Fν) δ)
      {p | ∃ q ∈ compositeOptMap X h F p, edist q 0 ≤ ε} ≤
    Metric.truncEdistExcess ρ (setValuedGraph (compositeOptMap Xν hν Fν))
      (setValuedGraph (compositeOptMap X h F)) := by
  rw [approxSolSet_eq_dom_dist, setOf_edist_eq_dom_edist]
  exact Metric.truncEdistExcess_dom_le_of_isClosed (isClosed_setValuedGraph_compositeOptMap hp)
    hδρ hε

/-- Quantitative solution error for `approxSolSet` of composite optimality mappings in
`ENNReal.ofReal` form when `δ ≤ ρ` and `0 ≤ ε`. -/
theorem truncEdistExcess_approxSolSet_compositeOptMap_le_of_ofReal (hp : IsCompositeProblem X h F)
    {ρ δ ε : ℝ} (hδρ : δ ≤ ρ) (hε₀ : 0 ≤ ε) (hε : ENNReal.ofReal δ + Metric.truncEdistExcess ρ
      (setValuedGraph (compositeOptMap Xν hν Fν))
      (setValuedGraph (compositeOptMap X h F)) ≤ ENNReal.ofReal ε) :
    Metric.truncEdistExcess ρ (approxSolSet (compositeOptMap Xν hν Fν) δ)
      (approxSolSet (compositeOptMap X h F) ε) ≤
    Metric.truncEdistExcess ρ (setValuedGraph (compositeOptMap Xν hν Fν))
      (setValuedGraph (compositeOptMap X h F)) := by
  rw [approxSolSet_eq_dom_dist, approxSolSet_eq_dom_dist]
  exact Metric.truncEdistExcess_dom_dist_le_of_isClosed_ofReal
    (isClosed_setValuedGraph_compositeOptMap hp) hδρ hε₀ hε

/-- Finite real-tolerance quantitative solution error for composite optimality mappings when
`IsCompositeProblem X h F`, `0 ≤ δ ≤ ρ`, and `δ + (truncEdistExcess ρ ...).toReal ≤ ε`. -/
theorem truncEdistExcess_approxSolSet_compositeOptMap_le (hp : IsCompositeProblem X h F)
    {ρ δ ε : ℝ} (hδ₀ : 0 ≤ δ) (hδρ : δ ≤ ρ)
    (hfin : Metric.truncEdistExcess ρ (setValuedGraph (compositeOptMap Xν hν Fν))
      (setValuedGraph (compositeOptMap X h F)) < ⊤)
    (hε : δ + (Metric.truncEdistExcess ρ (setValuedGraph (compositeOptMap Xν hν Fν))
      (setValuedGraph (compositeOptMap X h F))).toReal ≤ ε) :
    Metric.truncEdistExcess ρ (approxSolSet (compositeOptMap Xν hν Fν) δ)
      (approxSolSet (compositeOptMap X h F) ε) ≤
    Metric.truncEdistExcess ρ (setValuedGraph (compositeOptMap Xν hν Fν))
      (setValuedGraph (compositeOptMap X h F)) := by
  refine truncEdistExcess_approxSolSet_compositeOptMap_le_of_ofReal hp hδρ
    ((add_nonneg hδ₀ ENNReal.toReal_nonneg).trans hε) ?_
  rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_add hδ₀ ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hε

/-- Composition form of the composite solution-excess bound for a real upper bound `B` on the
`ρ`-truncated graphical excess when `0 ≤ δ ≤ ρ`, `0 ≤ B`, and `δ + B ≤ ε`. -/
theorem truncEdistExcess_approxSolSet_compositeOptMap_le_of_le_ofReal
    (hp : IsCompositeProblem X h F) {ρ δ ε B : ℝ}
    (hδ₀ : 0 ≤ δ) (hδρ : δ ≤ ρ) (hB₀ : 0 ≤ B) (hε : δ + B ≤ ε)
    (hB : Metric.truncEdistExcess ρ (setValuedGraph (compositeOptMap Xν hν Fν))
      (setValuedGraph (compositeOptMap X h F)) ≤ ENNReal.ofReal B) :
    Metric.truncEdistExcess ρ (approxSolSet (compositeOptMap Xν hν Fν) δ)
      (approxSolSet (compositeOptMap X h F) ε) ≤ ENNReal.ofReal B :=
  (truncEdistExcess_approxSolSet_compositeOptMap_le_of_ofReal hp hδρ ((add_nonneg hδ₀ hB₀).trans hε)
    ((add_le_add_right hB _).trans ((ENNReal.ofReal_add hδ₀ hB₀).symm.trans_le
      (ENNReal.ofReal_le_ofReal hε)))).trans hB

end SolutionError

/-! ### Componentwise Excess Decomposition for Composite Optimality Mappings -/

section ExcessEstimate

variable {n m : ℕ}

/-- Uniform discrepancy `⨆ x ∈ X ∩ closedBall 0 ρ, edist (Fν x) (F x)` between `Fν` and `F`. -/
def innerMapSupEdist (X : Set (EuclideanSpace ℝ (Fin n))) (ρ : ℝ)
    (Fν F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  ⨆ x ∈ X ∩ Metric.closedBall 0 ρ, edist (Fν x) (F x)

/-- Definitional unfolding of `innerMapSupEdist`. -/
theorem innerMapSupEdist_def (X : Set (EuclideanSpace ℝ (Fin n))) (ρ : ℝ)
    (Fν F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    innerMapSupEdist X ρ Fν F = ⨆ x ∈ X ∩ Metric.closedBall 0 ρ, edist (Fν x) (F x) := rfl

@[simp] theorem innerMapSupEdist_self (X : Set (EuclideanSpace ℝ (Fin n))) (ρ : ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    innerMapSupEdist X ρ F F = 0 := by simp [innerMapSupEdist_def]

/-- Uniform coordinatewise subgradient excess `⨆ x ∈ X ∩ closedBall 0 ρ, ⨆ i, edistExcess
(∂f_i^ν(x)) (conv ∂f_i(x))` on `X ∩ Metric.closedBall 0 ρ`. -/
def innerSubdiffSupExcess (X : Set (EuclideanSpace ℝ (Fin n))) (ρ : ℝ)
    (Fν F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  ⨆ x ∈ X ∩ Metric.closedBall 0 ρ, ⨆ i : Fin m, Metric.edistExcess
    (innerLimitingSubdiff (fun w ↦ ((Fν w).ofLp i : EReal)) x)
    (convexHull ℝ (innerLimitingSubdiff (fun w ↦ ((F w).ofLp i : EReal)) x))

/-- Definitional unfolding of `innerSubdiffSupExcess`. -/
theorem innerSubdiffSupExcess_def (X : Set (EuclideanSpace ℝ (Fin n))) (ρ : ℝ)
    (Fν F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    innerSubdiffSupExcess X ρ Fν F =
      ⨆ x ∈ X ∩ Metric.closedBall 0 ρ, ⨆ i : Fin m, Metric.edistExcess
        (innerLimitingSubdiff (fun w ↦ ((Fν w).ofLp i : EReal)) x)
        (convexHull ℝ (innerLimitingSubdiff (fun w ↦ ((F w).ofLp i : EReal)) x)) := rfl

@[simp] theorem innerSubdiffSupExcess_self (X : Set (EuclideanSpace ℝ (Fin n))) (ρ : ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    innerSubdiffSupExcess X ρ F F = 0 := by
  have hzero : ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin m), Metric.edistExcess
      (innerLimitingSubdiff (fun w ↦ ((F w).ofLp i : EReal)) x)
      (convexHull ℝ (innerLimitingSubdiff (fun w ↦ ((F w).ofLp i : EReal)) x)) = 0 :=
    fun x i ↦ Metric.edistExcess_eq_zero_iff_subset_closure.2
      ((subset_convexHull ℝ _).trans subset_closure)
  simp [innerSubdiffSupExcess_def, hzero]

/-- For `h ∈ InGamma0`, `setValuedGraph (innerLimitingSubdiff h)` on a complete real inner product
space is closed. -/
theorem isClosed_setValuedGraph_innerLimitingSubdiff_of_inGamma0 {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {h : H → EReal}
    (hh : InGamma0 h) : IsClosed (setValuedGraph (innerLimitingSubdiff h)) := by
  rw [← isSeqClosed_iff_isClosed]; rintro seq ⟨z, v⟩ hseq hlim
  exact mem_innerLimitingSubdiff_of_tendsto_inGamma0 hh
    ((continuous_fst.tendsto (z, v)).comp hlim) ((continuous_snd.tendsto (z, v)).comp hlim) hseq

variable {X : Set (EuclideanSpace ℝ (Fin n))} {hν h : EuclideanSpace ℝ (Fin m) → EReal}
  {Fν F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- Under `IsCompositeProblem` for both `(X, hν, Fν)` and `(X, h, F)`, `innerMapSupEdist` is
finite for every radius `ρ`. -/
theorem innerMapSupEdist_lt_top (hpν : IsCompositeProblem X hν Fν) (hp : IsCompositeProblem X h F)
    (ρ : ℝ) : innerMapSupEdist X ρ Fν F < ⊤ := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := X ∩ Metric.closedBall 0 ρ
  have hK : IsCompact K := (isCompact_closedBall 0 ρ).inter_left hp.isClosed
  rcases K.eq_empty_or_nonempty with hemp | hne
  · simp [innerMapSupEdist_def, K, hemp]
  · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne
      (hpν.locallyLipschitz.continuous.sub hp.locallyLipschitz.continuous).norm.continuousOn
    refine lt_of_le_of_lt (b := ENNReal.ofReal ‖Fν x₀ - F x₀‖) (iSup₂_le fun x hx ↦ ?_)
      ENNReal.ofReal_lt_top
    rw [edist_dist, dist_eq_norm]; exact ENNReal.ofReal_le_ofReal (hx₀ hx)

private lemma exists_clarkeGradSubdiff_bound_on_compact {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlip : ∀ x, IsLocallyLipschitzAt f x) :
    ∃ R ≥ (0 : ℝ), ∀ x ∈ K, ∀ g ∈ clarkeGradSubdiff f x, ‖g‖ ≤ R := by
  choose L hL₀ U hU hU_lip using hlip
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z ↦ interior (U z)) (fun _ ↦ isOpen_interior)
    (fun x _ ↦ mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hU x)⟩)
  refine ⟨∑ z ∈ t, L z, Finset.sum_nonneg fun z _ ↦ hL₀ z, fun x hx g hg ↦ ?_⟩
  obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (ht hx)
  exact (IsLocallyLipschitzWithAt.norm_le_of_mem_clarkeGradSubdiff
    ⟨hL₀ z, U z, mem_interior_iff_mem_nhds.1 hxz, hU_lip z⟩ hg).trans
    (Finset.single_le_sum (fun y _ ↦ hL₀ y) hzt)

/-- Under `IsCompositeProblem` for both `(X, hν, Fν)` and `(X, h, F)`, `innerSubdiffSupExcess` is
finite for every radius `ρ`. -/
theorem innerSubdiffSupExcess_lt_top (hpν : IsCompositeProblem X hν Fν)
    (hp : IsCompositeProblem X h F) (ρ : ℝ) : innerSubdiffSupExcess X ρ Fν F < ⊤ := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := X ∩ Metric.closedBall 0 ρ
  have hK : IsCompact K := (isCompact_closedBall 0 ρ).inter_left hp.isClosed
  have hcoord : ∀ i : Fin m, ∃ C ≥ (0 : ℝ), ∀ x ∈ K, Metric.edistExcess
      (innerLimitingSubdiff (fun w ↦ ((Fν w).ofLp i : EReal)) x)
      (convexHull ℝ (innerLimitingSubdiff (fun w ↦ ((F w).ofLp i : EReal)) x)) ≤
      ENNReal.ofReal C := fun i ↦ by
    obtain ⟨Rν, hRν₀, hRν⟩ :=
      exists_clarkeGradSubdiff_bound_on_compact hK (hpν.isLocallyLipschitzAt_coord i)
    obtain ⟨R, hR₀, hR⟩ :=
      exists_clarkeGradSubdiff_bound_on_compact hK (hp.isLocallyLipschitzAt_coord i)
    refine ⟨Rν + R, add_nonneg hRν₀ hR₀, fun x hx ↦ Metric.edistExcess_le_iff.2 fun a ha ↦ ?_⟩
    have ha_cl : a ∈ clarkeGradSubdiff (fun w ↦ (Fν w).ofLp i) x := by
      rw [clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff (hpν.isLocallyLipschitzAt_coord i x)]
      exact subset_convexHull ℝ _ ha
    obtain ⟨b, hb⟩ := (hp.isLocallyLipschitzAt_coord i x).nonempty_clarkeGradSubdiff
    have hb_conv : b ∈ convexHull ℝ (innerLimitingSubdiff (fun w ↦ ((F w).ofLp i : EReal)) x) :=
      clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff (hp.isLocallyLipschitzAt_coord i x) ▸ hb
    refine (Metric.infEDist_le_edist_of_mem hb_conv).trans ?_; rw [edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal ((norm_sub_le a b).trans (add_le_add (hRν x hx a ha_cl)
      (hR x hx b hb)))
  choose C hC₀ hC using hcoord; rw [innerSubdiffSupExcess_def]
  refine lt_of_le_of_lt (b := ENNReal.ofReal (∑ i : Fin m, C i))
    (iSup₂_le fun x hx ↦ iSup_le fun i ↦ (hC i x hx).trans
      (ENNReal.ofReal_le_ofReal (Finset.single_le_sum (fun j _ ↦ hC₀ j) (Finset.mem_univ i))))
    ENNReal.ofReal_lt_top

private lemma sum_abs_ofLp_le_sqrt_mul_norm (y : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin m, |y.ofLp i| ≤ Real.sqrt m * ‖y‖ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin m))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |y.ofLp i|)
  have h1 : Real.sqrt (∑ _ : Fin m, (1 : ℝ) ^ 2) = Real.sqrt m := by simp
  have h2 : Real.sqrt (∑ i : Fin m, |y.ofLp i| ^ 2) = ‖y‖ := by simp [EuclideanSpace.norm_eq]
  rw [← h1, ← h2]; simpa only [one_mul] using hcs

private lemma exists_clarke_approx_of_excess (hp : IsCompositeProblem X h F) {ρ : ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hxBar : xBar ∈ X ∩ Metric.closedBall 0 ρ)
    (hfin_η : innerSubdiffSupExcess X ρ Fν F < ⊤) {aBar : Fin m → EuclideanSpace ℝ (Fin n)}
    (haBar : ∀ i, aBar i ∈ convexHull ℝ
      (innerLimitingSubdiff (fun w ↦ ((Fν w).ofLp i : EReal)) xBar)) :
    ∃ bBar : Fin m → EuclideanSpace ℝ (Fin n),
      (∀ i, bBar i ∈ convexHull ℝ (innerLimitingSubdiff (fun w ↦ ((F w).ofLp i : EReal)) xBar)) ∧
      ∀ i, ‖bBar i - aBar i‖ ≤ (innerSubdiffSupExcess X ρ Fν F).toReal := by
  set η := innerSubdiffSupExcess X ρ Fν F
  have hcoord : ∀ i : Fin m, ∃ b ∈ convexHull ℝ
      (innerLimitingSubdiff (fun w ↦ ((F w).ofLp i : EReal)) xBar),
      ‖b - aBar i‖ ≤ η.toReal := fun i ↦ by
    obtain ⟨ι, hfin, a, μ, ha_sub, _, hμ_pos, hμ_sum, ha_sum⟩ :=
      eq_pos_convex_span_of_mem_convexHull (haBar i)
    let _ : Fintype ι := hfin
    let D := convexHull ℝ (innerLimitingSubdiff (fun w ↦ ((F w).ofLp i : EReal)) xBar)
    have hD_cl : IsClosed D := by
      dsimp [D]; rw [← clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff
        (hp.isLocallyLipschitzAt_coord i xBar)]; exact isClosed_clarkeGradSubdiff _ xBar
    have hex_le : Metric.edistExcess
        (innerLimitingSubdiff (fun w ↦ ((Fν w).ofLp i : EReal)) xBar) D ≤ η :=
      le_iSup₂_of_le xBar hxBar (le_iSup (fun j : Fin m ↦ Metric.edistExcess
        (innerLimitingSubdiff (fun w ↦ ((Fν w).ofLp j : EReal)) xBar)
        (convexHull ℝ (innerLimitingSubdiff (fun w ↦ ((F w).ofLp j : EReal)) xBar))) i)
    have hb_ex : ∀ k : ι, ∃ bk ∈ D, ‖bk - a k‖ ≤ η.toReal := fun k ↦ by
      obtain ⟨bk, hbk, hdist⟩ := Metric.exists_dist_le_toReal_edistExcess hD_cl
        (ha_sub (mem_range_self k)) (hex_le.trans_lt hfin_η)
      refine ⟨bk, hbk, ?_⟩; rw [dist_comm, dist_eq_norm] at hdist
      exact hdist.trans (ENNReal.toReal_mono hfin_η.ne hex_le)
    choose b hb_mem hb_norm using hb_ex
    refine ⟨∑ k : ι, μ k • b k, (convex_convexHull ℝ _).sum_mem (fun k _ ↦ (hμ_pos k).le) hμ_sum
      (fun k _ ↦ hb_mem k), ?_⟩
    rw [← ha_sum, ← Finset.sum_sub_distrib, show (∑ k : ι, (μ k • b k - μ k • a k)) =
      ∑ k : ι, μ k • (b k - a k) by simp only [smul_sub]]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun k ↦ μ k * η.toReal)
      fun k _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hμ_sum, one_mul]))
    rw [norm_smul, Real.norm_of_nonneg (hμ_pos k).le]
    exact mul_le_mul_of_nonneg_left (hb_norm k) (hμ_pos k).le
  choose bBar hbBar_mem hbBar_norm using hcoord; exact ⟨bBar, hbBar_mem, hbBar_norm⟩

/-- Quantitative componentwise estimate of the `ρ`-truncated graphical excess between composite
multiplier optimality mappings sharing the constraint set `X` (`X = Xν`). -/
theorem truncEdistExcess_setValuedGraph_compositeOptMap_le (hp : IsCompositeProblem X h F) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    Metric.truncEdistExcess ρ (setValuedGraph (compositeOptMap X hν Fν))
      (setValuedGraph (compositeOptMap X h F)) ≤
    max (ENNReal.ofReal (Real.sqrt m * ρ) * innerSubdiffSupExcess X ρ Fν F)
      (innerMapSupEdist X ρ Fν F + Metric.truncEdistExcess (2 * ρ)
        (setValuedGraph (innerLimitingSubdiff hν)) (setValuedGraph (innerLimitingSubdiff h))) := by
  set s_h := Metric.truncEdistExcess (2 * ρ)
    (setValuedGraph (innerLimitingSubdiff hν)) (setValuedGraph (innerLimitingSubdiff h))
  set η₀ := innerMapSupEdist X ρ Fν F; set η := innerSubdiffSupExcess X ρ Fν F
  rcases eq_top_or_lt_top s_h with hs_top | hs_fin
  · rw [hs_top, add_top, max_top_right]; exact le_top
  rw [Metric.truncEdistExcess_le_iff]; rintro ⟨⟨xBar, yBar, zBar⟩, ⟨uBar, vBar, wBar⟩⟩ hmem hp_norm
  rw [mem_setValuedGraph_iff, mem_compositeOptMap_iff] at hmem; dsimp only at hmem
  obtain ⟨huBar, hvBar, aBar, d, haBar, hd, hwBar⟩ := hmem; rw [dist_zero_right] at hp_norm
  have hin_le : ‖(xBar, yBar, zBar)‖ ≤ ρ := (le_max_left _ _).trans hp_norm
  have hout_le : ‖(uBar, vBar, wBar)‖ ≤ ρ := (le_max_right _ _).trans hp_norm
  have hx_le : ‖xBar‖ ≤ ρ := (le_max_left _ _).trans hin_le
  have hy_le : ‖yBar‖ ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hin_le
  have hz_le : ‖zBar‖ ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hin_le
  have hv_le : ‖vBar‖ ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hout_le
  have hx_mem : xBar ∈ X := by
    by_contra hx_not; rw [mem_innerLimitingSubdiff_iff,
      limitingSubdiff_eq_empty_of_eq_top (charIndicator_of_notMem hx_not)] at hd; exact hd
  have hxK : xBar ∈ X ∩ Metric.closedBall 0 ρ :=
    ⟨hx_mem, Metric.mem_closedBall.2 (dist_zero_right xBar ▸ hx_le)⟩
  have hzv_ball : dist (zBar, vBar + yBar) 0 ≤ 2 * ρ := by
    rw [dist_zero_right, Prod.norm_def]
    exact max_le (by linarith) ((norm_add_le vBar yBar).trans (by linarith))
  obtain ⟨⟨z, g⟩, hzg_mem, hzg_edist⟩ := Metric.exists_edist_le_truncEdistExcess
    (isClosed_setValuedGraph_innerLimitingSubdiff_of_inGamma0 hp.inGamma0) hvBar hzv_ball hs_fin
  rw [Prod.edist_eq] at hzg_edist
  let v := g - yBar; let u := F xBar - z
  have hvy_mem : v + yBar ∈ innerLimitingSubdiff h z := by simpa [v] using hzg_mem
  have hz_edist : edist zBar z ≤ s_h := (le_max_left _ _).trans hzg_edist
  have hv_edist : edist vBar v ≤ s_h := by
    have heq : edist vBar v = edist (vBar + yBar) g := by
      simp [v, edist_dist, dist_eq_norm, sub_sub_eq_add_sub, add_sub_assoc]
    exact heq ▸ (le_max_right _ _).trans hzg_edist
  have hu_edist : edist uBar u ≤ η₀ + s_h := by
    refine (?_ : edist uBar u ≤ edist (Fν xBar) (F xBar) + edist zBar z).trans
      (add_le_add (le_iSup₂ (f := fun x _ ↦ edist (Fν x) (F x)) xBar hxK) hz_edist)
    rw [huBar, edist_dist, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, dist_eq_norm,
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (Fν xBar - zBar) - (F xBar - z) = (Fν xBar - F xBar) + (z - zBar) by abel,
      norm_sub_rev zBar z]; exact norm_add_le _ _
  have hsh_le_rhs : s_h ≤ max (ENNReal.ofReal (Real.sqrt m * ρ) * η) (η₀ + s_h) :=
    le_add_self.trans (le_max_right _ _)
  have hprod_le : ∀ {w : EuclideanSpace ℝ (Fin n)},
      ((xBar, yBar, z), (u, v, w)) ∈ setValuedGraph (compositeOptMap X h F) →
      edist wBar w ≤ max (ENNReal.ofReal (Real.sqrt m * ρ) * η) (η₀ + s_h) →
      Metric.infEDist ((xBar, yBar, zBar), (uBar, vBar, wBar))
        (setValuedGraph (compositeOptMap X h F)) ≤
      max (ENNReal.ofReal (Real.sqrt m * ρ) * η) (η₀ + s_h) := fun {w} hS hw_le ↦ by
    refine (Metric.infEDist_le_edist_of_mem hS).trans ?_
    simp only [Prod.edist_eq, edist_self, max_le_iff, zero_le, true_and]
    exact ⟨hz_edist.trans hsh_le_rhs, hu_edist.trans (le_max_right _ _),
      hv_edist.trans hsh_le_rhs, hw_le⟩
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
  · exact hprod_le (w := wBar) ⟨rfl, hvy_mem, Fin.elim0, d, fun i ↦ i.elim0, hd, by simp [hwBar]⟩
      (by simp)
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · have hy_zero : yBar = 0 := norm_le_zero_iff.1 hy_le
    have hb_ex : ∀ i : Fin m, ∃ b ∈ convexHull ℝ
        (innerLimitingSubdiff (fun w ↦ ((F w).ofLp i : EReal)) xBar), True := fun i ↦ by
      rw [← clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff
        (hp.isLocallyLipschitzAt_coord i xBar)]
      obtain ⟨b, hb⟩ := (hp.isLocallyLipschitzAt_coord i xBar).nonempty_clarkeGradSubdiff
      exact ⟨b, hb, trivial⟩
    choose bBar hbBar _ using hb_ex
    exact hprod_le (w := wBar) ⟨rfl, hvy_mem, bBar, d, hbBar, hd, by simp [hwBar, hy_zero]⟩
      (by simp)
  rcases eq_top_or_lt_top η with hη_top | hη_fin
  · have hpos : 0 < Real.sqrt m * ρ := mul_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 hm_pos)) hρ_pos
    rw [hη_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne', max_eq_left le_top]; exact le_top
  obtain ⟨bBar, hbBar_mem, hbBar_norm⟩ := exists_clarke_approx_of_excess hp hxK hη_fin haBar
  let w : EuclideanSpace ℝ (Fin n) := wBar + ∑ i : Fin m, yBar.ofLp i • (bBar i - aBar i)
  have hw_eq : w = ∑ i : Fin m, yBar.ofLp i • bBar i + d := by
    dsimp [w]; rw [hwBar]; simp only [smul_sub, Finset.sum_sub_distrib]; abel
  refine hprod_le ⟨rfl, hvy_mem, bBar, d, hbBar_mem, hd, hw_eq⟩ (le_trans ?_ (le_max_left _ _))
  rw [edist_comm, edist_dist, dist_eq_norm]
  have hnorm : ‖w - wBar‖ ≤ Real.sqrt m * ρ * η.toReal := by
    rw [show w - wBar = ∑ i : Fin m, yBar.ofLp i • (bBar i - aBar i) by dsimp [w]; abel]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i ↦ |yBar.ofLp i| * η.toReal)
      fun i _ ↦ ?_).trans ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hbBar_norm i) (abs_nonneg _)
    · rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right
        ((sum_abs_ofLp_le_sqrt_mul_norm yBar).trans
          (mul_le_mul_of_nonneg_left hy_le (Real.sqrt_nonneg m))) ENNReal.toReal_nonneg
  refine (ENNReal.ofReal_le_ofReal hnorm).trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg m) hρ), ENNReal.ofReal_toReal hη_fin.ne]

/-- Finite real `.toReal` form of the composite excess decomposition under `IsCompositeProblem`. -/
theorem truncEdistExcess_setValuedGraph_compositeOptMap_toReal_le
    (hpν : IsCompositeProblem X hν Fν) (hp : IsCompositeProblem X h F) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hfin : Metric.truncEdistExcess (2 * ρ) (setValuedGraph (innerLimitingSubdiff hν))
      (setValuedGraph (innerLimitingSubdiff h)) < ⊤) :
    (Metric.truncEdistExcess ρ (setValuedGraph (compositeOptMap X hν Fν))
      (setValuedGraph (compositeOptMap X h F))).toReal ≤
    max (Real.sqrt m * ρ * (innerSubdiffSupExcess X ρ Fν F).toReal)
      ((innerMapSupEdist X ρ Fν F).toReal + (Metric.truncEdistExcess (2 * ρ)
        (setValuedGraph (innerLimitingSubdiff hν))
        (setValuedGraph (innerLimitingSubdiff h))).toReal) := by
  have hη₀ := innerMapSupEdist_lt_top hpν hp ρ; have hη := innerSubdiffSupExcess_lt_top hpν hp ρ
  have hcoef : 0 ≤ Real.sqrt m * ρ := mul_nonneg (Real.sqrt_nonneg m) hρ
  refine ENNReal.toReal_le_of_le_ofReal
    (le_max_of_le_right (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) ?_
  rw [ENNReal.ofReal_max, ENNReal.ofReal_mul hcoef, ENNReal.ofReal_toReal hη.ne,
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hη₀.ne, ENNReal.ofReal_toReal hfin.ne]
  exact truncEdistExcess_setValuedGraph_compositeOptMap_le hp hρ

/-- Specialization of the composite excess decomposition when `Xν = X` and `Fν = F`. -/
theorem truncEdistExcess_setValuedGraph_compositeOptMap_le_of_same_inner
    (hp : IsCompositeProblem X h F) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Metric.truncEdistExcess ρ (setValuedGraph (compositeOptMap X hν F))
      (setValuedGraph (compositeOptMap X h F)) ≤
    Metric.truncEdistExcess (2 * ρ) (setValuedGraph (innerLimitingSubdiff hν))
      (setValuedGraph (innerLimitingSubdiff h)) := by
  have hle := truncEdistExcess_setValuedGraph_compositeOptMap_le (hν := hν) (Fν := F) hp hρ
  rwa [innerSubdiffSupExcess_self, innerMapSupEdist_self, mul_zero, zero_add,
    max_eq_right zero_le] at hle

end ExcessEstimate

/-! ### Quantitative Subgradient Stability, Sharpness Counterexamples, and Repairs -/

section SubdiffStabilityAndRepairs

private def negFinOneLinearIsometry : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun r := EuclideanSpace.single 0 (-r)
  invFun z := -(z.ofLp 0)
  left_inv r := by simp
  right_inv z := by ext i; fin_cases i; simp
  map_add' r s := by ext i; fin_cases i; simp; ring
  map_smul' c r := by ext i; fin_cases i; simp [mul_neg]
  norm_map' r := by simp

private lemma negFinOneLinearIsometry_symm_apply (z : EuclideanSpace ℝ (Fin 1)) :
    negFinOneLinearIsometry.symm z = -(z.ofLp 0) := rfl

private def prodIsometryEquiv {A B C D : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    [PseudoMetricSpace C] [PseudoMetricSpace D] (e₁ : A ≃ᵢ B) (e₂ : C ≃ᵢ D) :
    (A × C) ≃ᵢ (B × D) where
  toEquiv := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
  isometry_toFun := e₁.isometry.prodMap e₂.isometry

@[simp] private lemma prodIsometryEquiv_apply {A B C D : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] [PseudoMetricSpace C] [PseudoMetricSpace D]
    (e₁ : A ≃ᵢ B) (e₂ : C ≃ᵢ D) (p : A × C) : prodIsometryEquiv e₁ e₂ p = (e₁ p.1, e₂ p.2) := rfl

private lemma image_negFinOne_epigraph (f : ℝ → EReal) :
    (fun p : ℝ × ℝ ↦ (negFinOneLinearIsometry p.1, p.2)) '' epigraph f =
      epigraph (f ∘ negFinOneLinearIsometry.symm) := by
  ext ⟨z, t⟩; refine ⟨?_, fun hzt ↦ ⟨(negFinOneLinearIsometry.symm z, t), hzt, by simp⟩⟩
  rintro ⟨⟨r, s⟩, hrs, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  simpa [mem_epigraph_iff] using hrs

private lemma image_negFinOne_subdiffGraph (f : ℝ → EReal) :
    (fun p : ℝ × ℝ ↦ (negFinOneLinearIsometry p.1, negFinOneLinearIsometry p.2)) ''
        setValuedGraph (innerLimitingSubdiff f) =
      setValuedGraph (innerLimitingSubdiff (f ∘ negFinOneLinearIsometry.symm)) := by
  let e := negFinOneLinearIsometry; ext ⟨z, v⟩; constructor
  · rintro ⟨⟨r, s⟩, hrs, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [mem_setValuedGraph_iff] at hrs ⊢
    exact (mem_innerLimitingSubdiff_comp_linearIsometryEquiv e.symm).2 (by simpa [e] using hrs)
  · intro hzv; rw [mem_setValuedGraph_iff] at hzv
    exact ⟨(e.symm z, e.symm v),
      mem_setValuedGraph_iff.2 ((mem_innerLimitingSubdiff_comp_linearIsometryEquiv e.symm).1 hzv),
      by simp [e]⟩

private lemma inGamma0_comp_negFinOne {f : ℝ → EReal} (hf : InGamma0 f) :
    InGamma0 (f ∘ negFinOneLinearIsometry.symm) := by
  let e := negFinOneLinearIsometry
  rw [inGamma0_iff, isProperPotential_iff]; obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
  refine ⟨⟨fun z ↦ hf.ne_bot (e.symm z), e x₀, by simpa [e] using hx₀⟩,
    hf.lowerSemicontinuous.comp e.symm.continuous, ?_⟩
  let L : (ℝ × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    LinearMap.prodMap e.toLinearEquiv.toLinearMap LinearMap.id
  have himg : L '' epigraph f = epigraph (f ∘ e.symm) := image_negFinOne_epigraph f
  rw [show {p : EuclideanSpace ℝ (Fin 1) × ℝ | (f ∘ e.symm) p.1 ≤ (p.2 : EReal)} =
      epigraph (f ∘ e.symm) from rfl, ← himg]
  exact hf.convex_epigraph.linear_image L

private lemma infDist_zero_epigraph_comp_negFinOne (f : ℝ → EReal) :
    Metric.infDist 0 (epigraph (f ∘ negFinOneLinearIsometry.symm)) =
      Metric.infDist 0 (epigraph f) := by
  let Φ := prodIsometryEquiv negFinOneLinearIsometry.toIsometryEquiv (IsometryEquiv.refl ℝ)
  have h0 : Φ 0 = 0 := Prod.ext (by simp [Φ, negFinOneLinearIsometry]) rfl
  have hf : Φ '' epigraph f = epigraph (f ∘ negFinOneLinearIsometry.symm) :=
    image_negFinOne_epigraph f
  rw [← h0, ← hf, Metric.infDist_image Φ.isometry]

private lemma isometryEquiv_truncEdistExcess {X Y : Type*} [PseudoMetricSpace X] [Zero X]
    [PseudoMetricSpace Y] [Zero Y] (Φ : X ≃ᵢ Y) (h0 : Φ 0 = 0) (ρ : ℝ) (C D : Set X) :
    Metric.truncEdistExcess ρ (Φ '' C) (Φ '' D) = Metric.truncEdistExcess ρ C D := by
  refine le_antisymm (Metric.truncEdistExcess_le_iff.2 ?_) (Metric.truncEdistExcess_le_iff.2 ?_)
  · rintro _ ⟨x, hxC, rfl⟩ hxρ; rw [← h0, Φ.isometry.dist_eq] at hxρ
    rw [Metric.infEDist_image Φ.isometry]; exact Metric.infEDist_le_truncEdistExcess hxC hxρ
  · intro x hxC hxρ; have hxρ' : dist (Φ x) 0 ≤ ρ := by rwa [← h0, Φ.isometry.dist_eq]
    have h1 := Metric.infEDist_le_truncEdistExcess (D := Φ '' D) (mem_image_of_mem Φ hxC) hxρ'
    rwa [Metric.infEDist_image Φ.isometry] at h1

private lemma truncHausdorffEDist_epigraph_comp_negFinOne (ρ : ℝ) (f g : ℝ → EReal) :
    Metric.truncHausdorffEDist ρ (epigraph (f ∘ negFinOneLinearIsometry.symm))
        (epigraph (g ∘ negFinOneLinearIsometry.symm)) =
      Metric.truncHausdorffEDist ρ (epigraph f) (epigraph g) := by
  let Φ := prodIsometryEquiv negFinOneLinearIsometry.toIsometryEquiv (IsometryEquiv.refl ℝ)
  have h0 : Φ 0 = 0 := Prod.ext (by simp [Φ, negFinOneLinearIsometry]) rfl
  have hf : Φ '' epigraph f = epigraph (f ∘ negFinOneLinearIsometry.symm) :=
    image_negFinOne_epigraph f
  have hg : Φ '' epigraph g = epigraph (g ∘ negFinOneLinearIsometry.symm) :=
    image_negFinOne_epigraph g
  rw [← hf, ← hg, Metric.truncHausdorffEDist_def, Metric.truncHausdorffEDist_def,
    isometryEquiv_truncEdistExcess Φ h0, isometryEquiv_truncEdistExcess Φ h0]

private lemma truncEdistExcess_subdiffGraph_comp_negFinOne (ρ : ℝ) (f g : ℝ → EReal) :
    Metric.truncEdistExcess ρ
        (setValuedGraph (innerLimitingSubdiff (f ∘ negFinOneLinearIsometry.symm)))
        (setValuedGraph (innerLimitingSubdiff (g ∘ negFinOneLinearIsometry.symm))) =
      Metric.truncEdistExcess ρ (setValuedGraph (innerLimitingSubdiff f))
        (setValuedGraph (innerLimitingSubdiff g)) := by
  let Φ := prodIsometryEquiv negFinOneLinearIsometry.toIsometryEquiv
    negFinOneLinearIsometry.toIsometryEquiv
  have h0 : Φ 0 = 0 := by ext <;> simp [Φ, negFinOneLinearIsometry]
  have hf : Φ '' setValuedGraph (innerLimitingSubdiff f) =
      setValuedGraph (innerLimitingSubdiff (f ∘ negFinOneLinearIsometry.symm)) :=
    image_negFinOne_subdiffGraph f
  have hg : Φ '' setValuedGraph (innerLimitingSubdiff g) =
      setValuedGraph (innerLimitingSubdiff (g ∘ negFinOneLinearIsometry.symm)) :=
    image_negFinOne_subdiffGraph g
  rw [← hf, ← hg, isometryEquiv_truncEdistExcess Φ h0]

private lemma truncHausdorffEDist_subdiffGraph_comp_negFinOne (ρ : ℝ) (f g : ℝ → EReal) :
    Metric.truncHausdorffEDist ρ
        (setValuedGraph (innerLimitingSubdiff (f ∘ negFinOneLinearIsometry.symm)))
        (setValuedGraph (innerLimitingSubdiff (g ∘ negFinOneLinearIsometry.symm))) =
      Metric.truncHausdorffEDist ρ (setValuedGraph (innerLimitingSubdiff f))
        (setValuedGraph (innerLimitingSubdiff g)) := by
  rw [Metric.truncHausdorffEDist_def, Metric.truncHausdorffEDist_def,
    truncEdistExcess_subdiffGraph_comp_negFinOne, truncEdistExcess_subdiffGraph_comp_negFinOne]

/-- Two-sided subgradient stability counterexample on `EuclideanSpace ℝ (Fin 1)`: `h = 0` and
`hν(z) = ((ν + 1) * z_0 : EReal)` lie in `InGamma0` with zero origin epigraph distances, yet
`truncHausdorffEDist 1 (setValuedGraph (∂hν)) (setValuedGraph (∂h)) = ν + 1`. -/
theorem subdiffStability_counterexample_twoSided :
    let h0 : EuclideanSpace ℝ (Fin 1) → EReal := fun _ ↦ 0
    let hSeq : ℕ → EuclideanSpace ℝ (Fin 1) → EReal :=
      fun ν z ↦ ((((ν : ℝ) + 1) * z.ofLp 0 : ℝ) : EReal)
    InGamma0 h0 ∧ (∀ ν, InGamma0 (hSeq ν)) ∧ Metric.infDist 0 (epigraph h0) = 0 ∧
      (∀ ν, Metric.infDist 0 (epigraph (hSeq ν)) = 0) ∧
      (∀ (ν : ℕ) {ρBar : ℝ}, 0 ≤ ρBar →
        Metric.truncHausdorffEDist ρBar (epigraph (hSeq ν)) (epigraph h0) ≤ ENNReal.ofReal ρBar) ∧
      (∀ ν : ℕ, Metric.truncHausdorffEDist 1 (setValuedGraph (innerLimitingSubdiff (hSeq ν)))
        (setValuedGraph (innerLimitingSubdiff h0)) = ENNReal.ofReal ((ν : ℝ) + 1)) := by
  intro h0 hSeq; let e := negFinOneLinearIsometry
  obtain ⟨hg0, hf_gam, hg_dist, hf_dist, hepi_le, hgph_eq⟩ := attouchWets_sharpness_twoSided_seq
  have hfn_eq : ∀ ν : ℕ, ((fun r : ℝ ↦ ((-(((ν : ℝ) + 1) * r) : ℝ) : EReal)) ∘ e.symm) = hSeq ν :=
    fun ν ↦ by ext z; simp [e, hSeq, negFinOneLinearIsometry_symm_apply]
  have hg_eq : ((fun _ : ℝ ↦ (0 : EReal)) ∘ e.symm) = h0 := rfl
  refine ⟨hg_eq ▸ inGamma0_comp_negFinOne hg0,
    fun ν ↦ hfn_eq ν ▸ inGamma0_comp_negFinOne (hf_gam ν),
    by rw [← hg_eq, infDist_zero_epigraph_comp_negFinOne, hg_dist],
    fun ν ↦ by rw [← hfn_eq ν, infDist_zero_epigraph_comp_negFinOne, hf_dist ν],
    fun ν {ρBar} hρBar ↦ ?_, fun ν ↦ ?_⟩
  · rw [← hfn_eq ν, ← hg_eq, truncHausdorffEDist_epigraph_comp_negFinOne]; exact hepi_le ν hρBar
  · rw [← hfn_eq ν, ← hg_eq, truncHausdorffEDist_subdiffGraph_comp_negFinOne]; exact hgph_eq ν

/-- Refutation on `EuclideanSpace ℝ (Fin 1)` of `hν`-independent constants `(α, ρBar)` for the
two-sided truncated Hausdorff subgradient bound without conjugate origin-distance control. -/
theorem not_exists_subdiff_hausdorff_bound_without_conjugate :
    ¬ ∃ α ≥ (0 : ℝ), ∃ ρBar ≥ (0 : ℝ), ∀ hν : EuclideanSpace ℝ (Fin 1) → EReal, InGamma0 hν →
      max (Metric.infDist 0 (epigraph hν))
        (Metric.infDist 0 (epigraph (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EReal)))) < 1 →
      Metric.truncHausdorffEDist 1 (setValuedGraph (innerLimitingSubdiff hν))
        (setValuedGraph (innerLimitingSubdiff (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EReal)))) ≤
      ENNReal.ofReal α * Metric.truncHausdorffEDist ρBar (epigraph hν)
        (epigraph (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EReal))) ^ (1 / 2 : ℝ) := by
  rintro ⟨α, hα, ρBar, hρBar, hbound⟩
  refine not_exists_truncHausdorffEDist_graph_bound_without_conjugate ⟨α, hα, ρBar, hρBar, ?_⟩
  intro f hf hdist; let e := negFinOneLinearIsometry
  have h0_eq : ((fun _ : ℝ ↦ (0 : EReal)) ∘ e.symm) =
      fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EReal) := rfl
  have hmax : max (Metric.infDist 0 (epigraph (f ∘ e.symm)))
      (Metric.infDist 0 (epigraph (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : EReal)))) < 1 := by
    rwa [← h0_eq, infDist_zero_epigraph_comp_negFinOne, infDist_zero_epigraph_comp_negFinOne]
  have hineq := hbound (f ∘ e.symm) (inGamma0_comp_negFinOne hf) hmax
  rwa [← h0_eq, truncHausdorffEDist_subdiffGraph_comp_negFinOne,
    truncHausdorffEDist_epigraph_comp_negFinOne] at hineq

/-- Refutation on `EuclideanSpace ℝ (Fin 1)` of `h`-independent (`ρ`-only) constants `(α, ρBar)`
for the one-sided subgradient excess bound without conjugate origin-distance control. -/
theorem not_exists_subdiff_excess_universal_const :
    ¬ ∃ α ≥ (0 : ℝ), ∃ ρBar ≥ (0 : ℝ), ∀ hν h : EuclideanSpace ℝ (Fin 1) → EReal,
      InGamma0 hν → InGamma0 h → max (Metric.infDist 0 (epigraph hν))
        (Metric.infDist 0 (epigraph h)) < 1 →
      Metric.truncEdistExcess 1 (setValuedGraph (innerLimitingSubdiff hν))
        (setValuedGraph (innerLimitingSubdiff h)) ≤
      ENNReal.ofReal α * Metric.truncHausdorffEDist ρBar (epigraph hν) (epigraph h) ^ (1 / 2 : ℝ) :=
  fun ⟨α, hα, ρBar, hρBar, hbound⟩ ↦ not_exists_truncEdistExcess_graph_bound_without_conjugate
    ⟨α, hα, ρBar, hρBar, fun f g hf hg hdist ↦ by
      let e := negFinOneLinearIsometry
      have hmax : max (Metric.infDist 0 (epigraph (f ∘ e.symm)))
          (Metric.infDist 0 (epigraph (g ∘ e.symm))) < 1 := by
        rwa [infDist_zero_epigraph_comp_negFinOne, infDist_zero_epigraph_comp_negFinOne]
      have hineq := hbound (f ∘ e.symm) (g ∘ e.symm) (inGamma0_comp_negFinOne hf)
        (inGamma0_comp_negFinOne hg) hmax
      rwa [truncEdistExcess_subdiffGraph_comp_negFinOne,
        truncHausdorffEDist_epigraph_comp_negFinOne] at hineq⟩

/-- Extended-real indicator domain discrepancy on `EuclideanSpace ℝ (Fin 1)` for `0 < δ < 1` and
`δ ≤ ρBar`: `charIndicator {0}` and `charIndicator {single 0 δ}` have small epigraph distance yet
attain `⊤` at opposite points inside `closedBall 0 ρBar`. -/
theorem indicator_distinct_domains_discrepancy {δ ρBar : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1) (hδ_bar : δ ≤ ρBar) :
    let h : EuclideanSpace ℝ (Fin 1) → EReal := charIndicator {0}
    let hν : EuclideanSpace ℝ (Fin 1) → EReal :=
      charIndicator {EuclideanSpace.single (0 : Fin 1) δ}
    InGamma0 h ∧ InGamma0 hν ∧
      max (Metric.infDist 0 (epigraph hν)) (Metric.infDist 0 (epigraph h)) < 1 ∧
      Metric.truncHausdorffEDist ρBar (epigraph hν) (epigraph h) ≤ ENNReal.ofReal δ ∧
      (∃ z ∈ Metric.closedBall 0 ρBar, h z = 0 ∧ hν z = ⊤) ∧
      (∃ z ∈ Metric.closedBall 0 ρBar, h z = ⊤ ∧ hν z = 0) := by
  intro h hν; let zδ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) δ
  have hzδ_norm : ‖zδ‖ = δ := by simp [zδ, abs_of_pos hδ_pos]
  have hh0 : h 0 = 0 := charIndicator_of_mem (mem_singleton 0)
  have hhνδ : hν zδ = 0 := charIndicator_of_mem (mem_singleton zδ)
  have h0_epi : ((0 : EuclideanSpace ℝ (Fin 1)), (0 : ℝ)) ∈ epigraph h :=
    mem_epigraph_iff.2 (by dsimp only; rw [hh0]; rfl)
  have hd_h : Metric.infDist 0 (epigraph h) = 0 := Metric.infDist_zero_of_mem h0_epi
  have hzδ_epi : (zδ, (0 : ℝ)) ∈ epigraph hν := mem_epigraph_iff.2 (by dsimp only; rw [hhνδ]; rfl)
  have hd_hν : Metric.infDist 0 (epigraph hν) ≤ δ :=
    (Metric.infDist_le_dist_of_mem hzδ_epi).trans_eq
      (by rw [dist_zero_left, Prod.norm_def, norm_zero, hzδ_norm, max_eq_left hδ_pos.le])
  have hepi : Metric.truncHausdorffEDist ρBar (epigraph hν) (epigraph h) ≤ ENNReal.ofReal δ := by
    rw [Metric.truncHausdorffEDist_le_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨z, t⟩ hzt _; rw [mem_epigraph_iff] at hzt; dsimp only at hzt; by_cases hz : z = zδ
      · subst hz; rw [hhνδ] at hzt
        refine (Metric.infEDist_le_edist_of_mem (y := ((0 : EuclideanSpace ℝ (Fin 1)), t))
          (mem_epigraph_iff.2 (by dsimp only; rwa [hh0]))).trans_eq ?_
        rw [Prod.edist_eq, edist_self, max_eq_left zero_le, edist_dist, dist_zero_right, hzδ_norm]
      · rw [show hν z = ⊤ from charIndicator_of_notMem (mt mem_singleton_iff.1 hz)] at hzt
        exact absurd hzt (not_le_of_gt (EReal.coe_lt_top t))
    · rintro ⟨z, t⟩ hzt _; rw [mem_epigraph_iff] at hzt; dsimp only at hzt; by_cases hz : z = 0
      · subst hz; rw [hh0] at hzt
        refine (Metric.infEDist_le_edist_of_mem (y := (zδ, t))
          (mem_epigraph_iff.2 (by dsimp only; rwa [hhνδ]))).trans_eq ?_
        rw [Prod.edist_eq, edist_self, max_eq_left zero_le, edist_dist, dist_zero_left, hzδ_norm]
      · rw [show h z = ⊤ from charIndicator_of_notMem (mt mem_singleton_iff.1 hz)] at hzt
        exact absurd hzt (not_le_of_gt (EReal.coe_lt_top t))
  have h0_ne : (0 : EuclideanSpace ℝ (Fin 1)) ≠ zδ := fun heq ↦
    hδ_pos.ne (by have hn := congrArg (‖·‖) heq; rwa [norm_zero, hzδ_norm] at hn)
  exact ⟨inGamma0_charIndicator_iff.2 ⟨singleton_nonempty 0, isClosed_singleton,
      convex_singleton 0⟩,
    inGamma0_charIndicator_iff.2 ⟨singleton_nonempty zδ, isClosed_singleton, convex_singleton zδ⟩,
    max_lt (hd_hν.trans_lt hδ_lt) (hd_h ▸ zero_lt_one), hepi,
    ⟨0, Metric.mem_closedBall_self (hδ_pos.le.trans hδ_bar), hh0,
      charIndicator_of_notMem (mt mem_singleton_iff.1 h0_ne)⟩,
    ⟨zδ, Metric.mem_closedBall.2 (by rw [dist_zero_right, hzδ_norm]; exact hδ_bar),
      charIndicator_of_notMem (mt mem_singleton_iff.1 h0_ne.symm), hhνδ⟩⟩

variable {m : ℕ}

/-- Repaired two-sided quantitative Attouch–Wets subgradient stability on `EuclideanSpace ℝ (Fin m)`
with `ρ`-only constants `(attouchWetsConst ρ, attouchWetsRadius ρ)` under conjugate origin bounds.
-/
theorem subdiff_twoSided_stability_of_conjugate_bound {hν h : EuclideanSpace ℝ (Fin m) → EReal}
    {ρ : ℝ} (hhν : InGamma0 hν) (hh : InGamma0 h)
    (hρ : max (max (Metric.infDist 0 (epigraph hν)) (Metric.infDist 0 (epigraph h)))
      (max (Metric.infDist 0
          (epigraph (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) hν)))
        (Metric.infDist 0
          (epigraph (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) h)))) < ρ) :
    Metric.truncEdistExcess ρ (setValuedGraph (innerLimitingSubdiff hν))
      (setValuedGraph (innerLimitingSubdiff h)) ≤
    Metric.truncHausdorffEDist ρ (setValuedGraph (innerLimitingSubdiff hν))
      (setValuedGraph (innerLimitingSubdiff h)) ∧
    Metric.truncHausdorffEDist ρ (setValuedGraph (innerLimitingSubdiff hν))
      (setValuedGraph (innerLimitingSubdiff h)) ≤
    ENNReal.ofReal (attouchWetsConst ρ) *
      Metric.truncHausdorffEDist (attouchWetsRadius ρ) (epigraph hν) (epigraph h) ^ (1 / 2 : ℝ) :=
  attouch_wets_subdiff_stability hhν hh hρ

/-- Repaired two-sided uniform-supremum `Real.sqrt` subgradient bound on `EuclideanSpace ℝ (Fin m)`
for real-valued potentials `hν₀, h₀` under conjugate origin-distance bounds. -/
theorem subdiff_twoSided_stability_coe_le_ofReal_sqrt {hν₀ h₀ : EuclideanSpace ℝ (Fin m) → ℝ}
    {ρ M : ℝ} (hhν : InGamma0 (fun z ↦ (hν₀ z : EReal))) (hh : InGamma0 (fun z ↦ (h₀ z : EReal)))
    (hρ : max (max (Metric.infDist 0 (epigraph (fun z ↦ (hν₀ z : EReal))))
          (Metric.infDist 0 (epigraph (fun z ↦ (h₀ z : EReal)))))
      (max (Metric.infDist 0 (epigraph (TauCeti.fenchelConjugate
            (innerₗ (EuclideanSpace ℝ (Fin m))) (fun z ↦ (hν₀ z : EReal)))))
        (Metric.infDist 0 (epigraph (TauCeti.fenchelConjugate
            (innerₗ (EuclideanSpace ℝ (Fin m))) (fun z ↦ (h₀ z : EReal)))))) < ρ)
    (hsup : ∀ z ∈ Metric.closedBall 0 (attouchWetsRadius ρ), |hν₀ z - h₀ z| ≤ M) :
    Metric.truncHausdorffEDist ρ
      (setValuedGraph (innerLimitingSubdiff (fun z ↦ (hν₀ z : EReal))))
      (setValuedGraph (innerLimitingSubdiff (fun z ↦ (h₀ z : EReal)))) ≤
    ENNReal.ofReal (attouchWetsConst ρ * Real.sqrt M) :=
  truncHausdorffEDist_graph_innerLimitingSubdiff_coe_le_ofReal_sqrt hhν hh hρ hsup

/-- Repaired one-sided quantitative subgradient excess stability on `EuclideanSpace ℝ (Fin m)` for
fixed `h ∈ InGamma0` with `(ρ, h)`-dependent constants `(α, ρBar)`. -/
theorem exists_subdiff_excess_stability {h : EuclideanSpace ℝ (Fin m) → EReal} (hh : InGamma0 h)
    (ρ : ℝ) : ∃ α ≥ (0 : ℝ), ∃ ρBar ≥ (0 : ℝ), ∀ {hν : EuclideanSpace ℝ (Fin m) → EReal},
      InGamma0 hν → max (Metric.infDist 0 (epigraph hν)) (Metric.infDist 0 (epigraph h)) < ρ →
      Metric.truncEdistExcess ρ (setValuedGraph (innerLimitingSubdiff hν))
        (setValuedGraph (innerLimitingSubdiff h)) ≤
      ENNReal.ofReal α * Metric.truncHausdorffEDist ρBar (epigraph hν) (epigraph h) ^ (1 / 2 : ℝ) :=
  exists_truncEdistExcess_graph_innerLimitingSubdiff_le hh ρ

/-- Repaired one-sided uniform-supremum `Real.sqrt` subgradient excess bound on
`EuclideanSpace ℝ (Fin m)` for real-valued potentials with `(ρ, h₀)`-dependent constants. -/
theorem exists_subdiff_excess_stability_coe_le_ofReal_sqrt {h₀ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : InGamma0 (fun z ↦ (h₀ z : EReal))) (ρ : ℝ) :
    ∃ α ≥ (0 : ℝ), ∃ ρBar ≥ (0 : ℝ), ∀ {hν₀ : EuclideanSpace ℝ (Fin m) → ℝ} {M : ℝ},
      InGamma0 (fun z ↦ (hν₀ z : EReal)) →
      max (Metric.infDist 0 (epigraph (fun z ↦ (hν₀ z : EReal))))
        (Metric.infDist 0 (epigraph (fun z ↦ (h₀ z : EReal)))) < ρ →
      (∀ z ∈ Metric.closedBall 0 ρBar, |hν₀ z - h₀ z| ≤ M) →
      Metric.truncEdistExcess ρ (setValuedGraph (innerLimitingSubdiff (fun z ↦ (hν₀ z : EReal))))
        (setValuedGraph (innerLimitingSubdiff (fun z ↦ (h₀ z : EReal)))) ≤
      ENNReal.ofReal (α * Real.sqrt M) :=
  exists_truncEdistExcess_graph_innerLimitingSubdiff_coe_le_ofReal_sqrt hh ρ

end SubdiffStabilityAndRepairs
end Papers.arxiv_2201_05250
