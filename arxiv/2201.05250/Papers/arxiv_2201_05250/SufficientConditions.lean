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

public import PaperLib.Optimization.VariationalStability.InteriorConvergence
public import Papers.arxiv_2201_05250.Consistency

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Continuous
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Sufficient Conditions for Weakly Consistent Composite Approximations

This module formalizes coordinate subdifferential stability (including fixed-coordinate and convex
epi-convergent automatic stability), shared objective/optimality-mapping limit inclusions, block
coordinate projections, and sufficient conditions `(a)`–`(d)` for weakly consistent composite
approximations in Johannes O. Royset, *Consistent approximations in composite optimization*
(`arXiv:2201.05250`, Section 2b; separable condition `(e)`, its blockwise epi-convergence
counterexample, fixed-constraint and smooth consistency refinements, and sublevel/near-solution
corollaries continue in `Papers.arxiv_2201_05250.SufficientConditionsRefinements`).

## Main declarations

- `Papers.arxiv_2201_05250.IsCoordSubdiffStable`,
  `Papers.arxiv_2201_05250.isCoordSubdiffStable_of_eq`,
  `Papers.arxiv_2201_05250.isCoordSubdiffStable_of_convexOn_of_tendstoGamma`,
  `Papers.arxiv_2201_05250.compositeObj_le_liminf`,
  `Papers.arxiv_2201_05250.seqSetLimsup_graph_compositeOptMap_subset`.
- `Papers.arxiv_2201_05250.isWeaklyConsistentApprox_of_ne_top`,
  `Papers.arxiv_2201_05250.isWeaklyConsistentApprox_of_tendsto_relDomBdry`,
  `Papers.arxiv_2201_05250.isWeaklyConsistentApprox_of_mono`,
  `Papers.arxiv_2201_05250.isWeaklyConsistentApprox_of_relDomBdry_approx_interior`,
  `Papers.arxiv_2201_05250.coordBlockProj`.

## Source correspondence

Read against `Royset_consistency_approx_rev.tex`:
- Section 2 (`\eqref{eqn:suffFconv}` and coordinate refinements, lines 265–275, 296–298, 368–386):
  `IsCoordSubdiffStable`, `IsCoordSubdiffStable.comp`, `isCoordSubdiffStable_of_eq`,
  `isCoordSubdiffStable_of_convexOn_of_tendstoGamma`.
- Section 2 ( `(a)`–`(d)` and shared stability, lines 263–290,
  308–366): `compositeObj_le_liminf`, `seqSetLimsup_graph_compositeOptMap_subset`,
  `tendstoGamma_compositeObj_of_ne_top` through `coordBlockProj`.

## Formalization Notes

None in this file (see `Papers.arxiv_2201_05250.SufficientConditionsRefinements` for item `(e)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2201_05250

open Filter Set Topology VariationalAnalysis
open scoped NNReal Pointwise InnerProductSpace

/-! ### Coordinate Subdifferential Stability and Subsequence Splicing -/

section CoordSubdiffStability

variable {n m : ℕ}

/-- Coordinatewise value and limiting-subgradient stability of `fSeq` toward `f` relative to
`XSeq` and `X`: along every `xSeq ν ∈ XSeq ν → x ∈ X` and `vSeq ν ∈ ∂(fSeq ν)(xSeq ν)`, values
converge to `f x` and `Set.range vSeq` is bounded with cluster points in `convexHull ℝ (∂f(x))`. -/
def IsCoordSubdiffStable (XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (X : Set (EuclideanSpace ℝ (Fin n))) (fSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ X, ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin n),
    (∀ ν, xSeq ν ∈ XSeq ν) → Tendsto xSeq atTop (𝓝 x) →
    ∀ vSeq : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ ν, vSeq ν ∈ innerLimitingSubdiff (fun y ↦ (fSeq ν y : EReal)) (xSeq ν)) →
      Tendsto (fun ν ↦ fSeq ν (xSeq ν)) atTop (𝓝 (f x)) ∧ Bornology.IsBounded (Set.range vSeq) ∧
      ∀ (φ : ℕ → ℕ) (vBar : EuclideanSpace ℝ (Fin n)), StrictMono φ →
        Tendsto (fun k ↦ vSeq (φ k)) atTop (𝓝 vBar) →
        vBar ∈ convexHull ℝ (innerLimitingSubdiff (fun y ↦ (f y : EReal)) x)

@[simp, grind =] theorem isCoordSubdiffStable_iff {XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {X : Set (EuclideanSpace ℝ (Fin n))} {fSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsCoordSubdiffStable XSeq X fSeq f ↔ ∀ x ∈ X, ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ ν, xSeq ν ∈ XSeq ν) → Tendsto xSeq atTop (𝓝 x) →
      ∀ vSeq : ℕ → EuclideanSpace ℝ (Fin n),
        (∀ ν, vSeq ν ∈ innerLimitingSubdiff (fun y ↦ (fSeq ν y : EReal)) (xSeq ν)) →
        Tendsto (fun ν ↦ fSeq ν (xSeq ν)) atTop (𝓝 (f x)) ∧ Bornology.IsBounded (Set.range vSeq) ∧
        ∀ (φ : ℕ → ℕ) (vBar : EuclideanSpace ℝ (Fin n)), StrictMono φ →
          Tendsto (fun k ↦ vSeq (φ k)) atTop (𝓝 vBar) →
          vBar ∈ convexHull ℝ (innerLimitingSubdiff (fun y ↦ (f y : EReal)) x) := by
  unfold IsCoordSubdiffStable; rfl

/-- Definitional unfolding of `IsCoordSubdiffStable`. -/
theorem isCoordSubdiffStable_def (XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (X : Set (EuclideanSpace ℝ (Fin n))) (fSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsCoordSubdiffStable XSeq X fSeq f = (∀ x ∈ X, ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ ν, xSeq ν ∈ XSeq ν) → Tendsto xSeq atTop (𝓝 x) →
      ∀ vSeq : ℕ → EuclideanSpace ℝ (Fin n),
        (∀ ν, vSeq ν ∈ innerLimitingSubdiff (fun y ↦ (fSeq ν y : EReal)) (xSeq ν)) →
        Tendsto (fun ν ↦ fSeq ν (xSeq ν)) atTop (𝓝 (f x)) ∧ Bornology.IsBounded (Set.range vSeq) ∧
        ∀ (φ : ℕ → ℕ) (vBar : EuclideanSpace ℝ (Fin n)), StrictMono φ →
          Tendsto (fun k ↦ vSeq (φ k)) atTop (𝓝 vBar) →
          vBar ∈ convexHull ℝ (innerLimitingSubdiff (fun y ↦ (f y : EReal)) x)) :=
  propext isCoordSubdiffStable_iff

private lemma nonempty_innerLimitingSubdiff_of_isLocallyLipschitzAt
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : IsLocallyLipschitzAt g x) :
    (innerLimitingSubdiff (fun y ↦ (g y : EReal)) x).Nonempty := by
  have hne := hg.nonempty_clarkeGradSubdiff
  rwa [clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hg, convexHull_nonempty_iff] at hne

private lemma exists_mem_seq_tendsto_of_tendstoPK
    {XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : TopologicalSpace.TendstoPK XSeq X) (hX_ne : ∀ ν, (XSeq ν).Nonempty)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    ∃ u : ℕ → EuclideanSpace ℝ (Fin n), (∀ ν, u ν ∈ XSeq ν) ∧ Tendsto u atTop (𝓝 x) := by
  classical
  obtain ⟨u₀, hu₀_lim, hu₀_ev⟩ :=
    (TopologicalSpace.tendstoPK_iff_forall_subseq_and_exists_tendsto.1 hX).2 x hx
  let u : ℕ → EuclideanSpace ℝ (Fin n) := fun ν ↦ if u₀ ν ∈ XSeq ν then u₀ ν else (hX_ne ν).some
  refine ⟨u, fun ν ↦ ?_, hu₀_lim.congr' (hu₀_ev.mono fun ν hmem ↦ by simp [u, hmem])⟩
  dsimp [u]; split_ifs with hmem <;> [exact hmem; exact (hX_ne ν).some_mem]

private lemma exists_spliced_seq_of_strictMono {α : Type*} [TopologicalSpace α]
    {XSeq : ℕ → Set α} {u₀ xSub : ℕ → α} {x : α} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hu₀_mem : ∀ ν, u₀ ν ∈ XSeq ν) (hu₀_lim : Tendsto u₀ atTop (𝓝 x))
    (hxSub_mem : ∀ k, xSub k ∈ XSeq (φ k)) (hxSub_lim : Tendsto xSub atTop (𝓝 x)) :
    ∃ xFull : ℕ → α, (∀ ν, xFull ν ∈ XSeq ν) ∧ (∀ k, xFull (φ k) = xSub k) ∧
      Tendsto xFull atTop (𝓝 x) := by
  classical
  let xFull : ℕ → α := fun ν ↦ if h : ∃ k, φ k = ν then xSub h.choose else u₀ ν
  have hφ_eq : ∀ k, xFull (φ k) = xSub k := fun k ↦ by
    dsimp [xFull]; split_ifs with h <;>
      [exact congrArg xSub (hφ.injective h.choose_spec); exact absurd ⟨k, rfl⟩ h]
  refine ⟨xFull, fun ν ↦ ?_, hφ_eq, tendsto_atTop'.2 fun U hU ↦ ?_⟩
  · dsimp [xFull]; split_ifs with hex
    · let k := hex.choose; have hk : φ k = ν := hex.choose_spec
      change xSub k ∈ XSeq ν; rw [← hk]; exact hxSub_mem k
    · exact hu₀_mem ν
  · obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hu₀_lim.eventually hU)
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hxSub_lim.eventually hU)
    refine ⟨max N₁ (φ K), fun ν hν ↦ ?_⟩; dsimp [xFull]; split_ifs with hex
    · refine hK hex.choose (le_of_not_gt fun hlt ↦ ?_)
      have hφ_lt : φ hex.choose < φ K := hφ hlt; rw [hex.choose_spec] at hφ_lt
      exact not_le_of_gt hφ_lt ((le_max_right N₁ (φ K)).trans hν)
    · exact hN₁ ν ((le_max_left N₁ (φ K)).trans hν)

/-- When each `fSeq ν` is locally Lipschitz, `IsCoordSubdiffStable` yields value convergence
`fSeq ν (xSeq ν) → f x` along any `xSeq ν ∈ XSeq ν` converging to `x ∈ X`. -/
theorem IsCoordSubdiffStable.tendsto_apply
    {XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))} {X : Set (EuclideanSpace ℝ (Fin n))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsCoordSubdiffStable XSeq X fSeq f) (hf_lip : ∀ ν y, IsLocallyLipschitzAt (fSeq ν) y)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hxSeq : ∀ ν, xSeq ν ∈ XSeq ν)
    (hlim : Tendsto xSeq atTop (𝓝 x)) :
    Tendsto (fun ν ↦ fSeq ν (xSeq ν)) atTop (𝓝 (f x)) := by
  choose vSeq hvSeq using fun ν ↦
    nonempty_innerLimitingSubdiff_of_isLocallyLipschitzAt (hf_lip ν (xSeq ν))
  exact (h x hx xSeq hxSeq hlim vSeq hvSeq).1

/-- Subsequence stability via splicing: under `TendstoPK XSeq X`, nonemptiness of `XSeq ν`, and
local Lipschitzness of `fSeq ν`, `IsCoordSubdiffStable` is preserved along any strictly increasing
index map `φ : ℕ → ℕ`. -/
theorem IsCoordSubdiffStable.comp
    {XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))} {X : Set (EuclideanSpace ℝ (Fin n))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsCoordSubdiffStable XSeq X fSeq f)
    (hX : TopologicalSpace.TendstoPK XSeq X) (hX_ne : ∀ ν, (XSeq ν).Nonempty)
    (hf_lip : ∀ ν y, IsLocallyLipschitzAt (fSeq ν) y) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsCoordSubdiffStable (fun k ↦ XSeq (φ k)) X (fun k ↦ fSeq (φ k)) f := by
  classical
  intro x hx xSub hxSub hxSub_lim vSub hvSub
  obtain ⟨u₀, hu₀_mem, hu₀_lim⟩ := exists_mem_seq_tendsto_of_tendstoPK hX hX_ne hx
  obtain ⟨xFull, hxFull_mem, hxFull_φ, hxFull_lim⟩ :=
    exists_spliced_seq_of_strictMono hφ hu₀_mem hu₀_lim hxSub hxSub_lim
  choose w₀ hw₀ using fun ν ↦
    nonempty_innerLimitingSubdiff_of_isLocallyLipschitzAt (hf_lip ν (xFull ν))
  let vFull : ℕ → EuclideanSpace ℝ (Fin n) := fun ν ↦
    if hex : ∃ k, φ k = ν then vSub hex.choose else w₀ ν
  have hvFull_φ : ∀ k, vFull (φ k) = vSub k := fun k ↦ by
    dsimp [vFull]; split_ifs with h <;>
      [exact congrArg vSub (hφ.injective h.choose_spec); exact absurd ⟨k, rfl⟩ h]
  have hvFull_mem : ∀ ν,
      vFull ν ∈ innerLimitingSubdiff (fun y ↦ (fSeq ν y : EReal)) (xFull ν) := fun ν ↦ by
    dsimp [vFull]; split_ifs with hex
    · obtain ⟨k, rfl⟩ := hex
      have hch : (⟨k, rfl⟩ : ∃ j, φ j = φ k).choose = k :=
        hφ.injective (⟨k, rfl⟩ : ∃ j, φ j = φ k).choose_spec
      rw [hch, hxFull_φ k]; exact hvSub k
    · exact hw₀ ν
  obtain ⟨hf_conv, hv_bdd, hv_cl⟩ := h x hx xFull hxFull_mem hxFull_lim vFull hvFull_mem
  refine ⟨(hf_conv.comp hφ.tendsto_atTop).congr fun k ↦ by simp [hxFull_φ k],
    hv_bdd.subset (by rintro _ ⟨k, rfl⟩; exact ⟨φ k, hvFull_φ k⟩), fun ψ vBar hψ hv_lim ↦
      hv_cl (φ ∘ ψ) vBar (hφ.comp hψ)
        (hv_lim.congr fun j ↦ by simp [Function.comp_apply, hvFull_φ (ψ j)])⟩

/-- Vector inner-mapping convergence along constraint sequences `xSeq ν ∈ XSeq ν` converging to
`x ∈ X` when all coordinates satisfy `IsCoordSubdiffStable`. -/
theorem tendsto_innerMap_of_isCoordSubdiffStable
    {XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))} {hSeq : ℕ → EuclideanSpace ℝ (Fin m) → EReal}
    {FSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν))
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hxSeq : ∀ ν, xSeq ν ∈ XSeq ν)
    (hlim : Tendsto xSeq atTop (𝓝 x)) :
    Tendsto (fun ν ↦ FSeq ν (xSeq ν)) atTop (𝓝 (F x)) :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).tendsto (F x).ofLp).comp
    (tendsto_pi_nhds.2 fun i ↦
      (hF i).tendsto_apply (fun ν y ↦ (hpSeq ν).isLocallyLipschitzAt_coord i y) hx hxSeq hlim)

/-- Refinement 2: when `fSeq ν = f` for all `ν` and `f` is locally Lipschitz at every point of `X`,
`IsCoordSubdiffStable XSeq X fSeq f` holds automatically. -/
theorem isCoordSubdiffStable_of_eq
    {XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))} {X : Set (EuclideanSpace ℝ (Fin n))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_lip : ∀ x ∈ X, IsLocallyLipschitzAt f x) (hf_eq : ∀ ν, fSeq ν = f) :
    IsCoordSubdiffStable XSeq X fSeq f := by
  rw [isCoordSubdiffStable_iff]; intro x hx xSeq _ hx_lim vSeq hv
  obtain ⟨K, hK_nn, U, hU, hU_lip⟩ := hf_lip x hx
  have hev_clarke : ∀ᶠ ν in atTop, vSeq ν ∈ clarkeGradSubdiff f (xSeq ν) ∧ ‖vSeq ν‖ ≤ K :=
    (hx_lim.eventually (interior_mem_nhds.2 hU)).mono fun ν hν ↦ by
      have hK_ν : IsLocallyLipschitzWithAt K f (xSeq ν) :=
        ⟨hK_nn, U, mem_interior_iff_mem_nhds.1 hν, hU_lip⟩
      have hcl : vSeq ν ∈ clarkeGradSubdiff f (xSeq ν) :=
        (clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hK_ν.isLocallyLipschitzAt).symm ▸
          subset_convexHull ℝ _ (hf_eq ν ▸ hv ν)
      exact ⟨hcl, hK_ν.norm_le_of_mem_clarkeGradSubdiff hcl⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev_clarke
  refine ⟨(((hf_lip x hx).continuousAt.tendsto).comp hx_lim).congr fun ν ↦ by simp [hf_eq ν],
    (((Set.finite_lt_nat N).image vSeq).isBounded.union
      (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := K))).subset ?_,
    fun φ vBar hφ hv_lim ↦ ?_⟩
  · rintro _ ⟨ν, rfl⟩
    refine if hlt : ν < N then Or.inl ⟨ν, hlt, rfl⟩ else Or.inr ?_
    simpa [Metric.mem_closedBall, dist_zero_right] using (hN ν (not_lt.1 hlt)).2
  · rw [← clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff (hf_lip x hx)]
    exact mem_clarkeGradSubdiff_of_tendsto (hf_lip x hx) (hx_lim.comp hφ.tendsto_atTop) hv_lim
      ((hφ.tendsto_atTop.eventually_ge_atTop N).mono fun k hk ↦ (hN (φ k) hk).1)

/-- Proper lower semicontinuous convex sum `(g · : EReal) + charIndicator C` for continuous convex
`g : E → ℝ` and nonempty closed convex `C : Set E`. -/
theorem inGamma0_coe_add_charIndicator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {C : Set E} {z₀ : E} (hg_cont : Continuous g) (hg_conv : ConvexOn ℝ Set.univ g)
    (hz₀ : z₀ ∈ C) (hC_cl : IsClosed C) (hC_conv : Convex ℝ C) :
    InGamma0 (fun z ↦ (g z : EReal) + charIndicator C z) := by
  refine inGamma0_iff.2 ⟨isProperPotential_iff.2 ⟨fun z ↦ EReal.add_ne_bot_iff.2
    ⟨EReal.coe_ne_bot _, charIndicator_ne_bot C z⟩, ⟨z₀, by simp [charIndicator_of_mem hz₀]⟩⟩,
    (EReal.continuous_coe_iff.2 hg_cont).lowerSemicontinuous.add'
      (lowerSemicontinuous_charIndicator_iff.2 hC_cl) fun z ↦
        EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _)), ?_⟩
  rintro ⟨w₁, r₁⟩ hw₁ ⟨w₂, r₂⟩ hw₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hw₁ hw₂ ⊢
  have hc₁ : w₁ ∈ C := by by_contra hnot; simp [charIndicator_of_notMem hnot] at hw₁
  have hc₂ : w₂ ∈ C := by by_contra hnot; simp [charIndicator_of_notMem hnot] at hw₂
  simp only [charIndicator_of_mem hc₁, charIndicator_of_mem hc₂,
    charIndicator_of_mem (hC_conv hc₁ hc₂ ha hb hab), add_zero, EReal.coe_le_coe_iff] at hw₁ hw₂ ⊢
  exact (hg_conv.2 (mem_univ w₁) (mem_univ w₂) ha hb hab).trans
    (add_le_add (mul_le_mul_of_nonneg_left hw₁ ha) (mul_le_mul_of_nonneg_left hw₂ hb))

/-- Refinement 3: convex coordinates whose `EReal` coercions epi-converge satisfy
`IsCoordSubdiffStable` automatically. -/
theorem isCoordSubdiffStable_of_convexOn_of_tendstoGamma
    {XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))} {X : Set (EuclideanSpace ℝ (Fin n))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfSeq_conv : ∀ ν, ConvexOn ℝ Set.univ (fSeq ν)) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_gamma : TauCeti.TendstoGamma (fun ν y ↦ (fSeq ν y : EReal)) (fun y ↦ (f y : EReal))) :
    IsCoordSubdiffStable XSeq X fSeq f := by
  have hfSeq_g0 : ∀ ν, InGamma0 (fun y ↦ (fSeq ν y : EReal)) := fun ν ↦ by
    simpa using inGamma0_coe_add_charIndicator (continuousOn_univ.1 ((hfSeq_conv ν).continuousOn
      isOpen_univ)) (hfSeq_conv ν) (mem_univ 0) isClosed_univ convex_univ
  have hf_g0 : InGamma0 (fun y ↦ (f y : EReal)) := by
    simpa using inGamma0_coe_add_charIndicator (continuousOn_univ.1 (hf_conv.continuousOn
      isOpen_univ)) hf_conv (mem_univ 0) isClosed_univ convex_univ
  rw [isCoordSubdiffStable_iff]; intro x _ xSeq _ hx_lim vSeq hv
  have hval := hf_gamma.tendsto_toReal_of_ne_top (fun _ _ ↦ EReal.coe_ne_bot _)
    (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_top _)
    (fun ν ↦ (hfSeq_g0 ν).convex_epigraph) hx_lim
  simp only [EReal.toReal_coe] at hval
  have hint : x ∈ interior {y : EuclideanSpace ℝ (Fin n) | (f y : EReal) < ⊤} := by
    simp [EReal.coe_lt_top]
  have hgr := hf_gamma.tendstoGraphical_innerLimitingSubdiff hfSeq_g0 hf_g0
  exact ⟨hval, hf_gamma.isBounded_range_innerLimitingSubdiff_of_mem_interior
    (fun _ _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _)
    (fun ν ↦ (hfSeq_g0 ν).convex_epigraph) hint hx_lim (Eventually.of_forall hv),
    fun φ vBar hφ hv_lim ↦ subset_convexHull ℝ _ (hgr.1
      (TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.2
        ⟨φ, fun k ↦ (xSeq (φ k), vSeq (φ k)), hφ,
          (hx_lim.comp hφ.tendsto_atTop).prodMk_nhds hv_lim, fun k ↦ hv (φ k)⟩))⟩

end CoordSubdiffStability

/-! ### Shared Lower-Limit and Outer-Graph Stability -/

section SharedStability

variable {n m : ℕ}
  {XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))} {hSeq : ℕ → EuclideanSpace ℝ (Fin m) → EReal}
  {FSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {X : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin m) → EReal}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- Objective lower-limit inequality for composite approximations without convexity of `XSeq` or
`X`: along every `xSeq → x`, `compositeObj X h F x ≤ liminf (compositeObj (XSeq ν) ...)`. -/
theorem compositeObj_le_liminf
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν))
    (hh : TauCeti.TendstoGamma hSeq h) (hX : TopologicalSpace.TendstoPK XSeq X)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i))
    {x : EuclideanSpace ℝ (Fin n)} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hxSeq : Tendsto xSeq atTop (𝓝 x)) :
    compositeObj X h F x ≤
      liminf (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν) (xSeq ν)) atTop := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨t, hlim_lt, ht_lt⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨φ, hφ, hφ_lt⟩ :=
    extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hlim_lt)
  have hx_mem_sub : ∀ k, xSeq (φ k) ∈ XSeq (φ k) := fun k ↦ by
    by_contra hnot
    have htop := compositeObj_of_notMem_of_ne_bot hnot
      ((hpSeq (φ k)).inGamma0.ne_bot (FSeq (φ k) (xSeq (φ k))))
    have hlt_k := hφ_lt k; rw [htop] at hlt_k; exact not_top_lt hlt_k
  have hx_mem : x ∈ X :=
    (TopologicalSpace.tendstoPK_iff_forall_subseq_and_exists_tendsto.1 hX).1 x φ
      (fun k ↦ xSeq (φ k)) hφ (hxSeq.comp hφ.tendsto_atTop) hx_mem_sub
  have hF_sub : Tendsto (fun k ↦ FSeq (φ k) (xSeq (φ k))) atTop (𝓝 (F x)) :=
    tendsto_innerMap_of_isCoordSubdiffStable (fun k ↦ hpSeq (φ k))
      (fun i ↦ (hF i).comp hX (fun ν ↦ (hpSeq ν).nonempty)
        (fun ν y ↦ (hpSeq ν).isLocallyLipschitzAt_coord i y) hφ)
      hx_mem hx_mem_sub (hxSeq.comp hφ.tendsto_atTop)
  have hh_liminf : h (F x) ≤ liminf (fun k ↦ hSeq (φ k) (FSeq (φ k) (xSeq (φ k)))) atTop :=
    (hh.comp hφ.tendsto_atTop).le_liminf hF_sub
  have hliminf_le : liminf (fun k ↦ hSeq (φ k) (FSeq (φ k) (xSeq (φ k)))) atTop ≤ (t : EReal) := by
    refine (liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)).trans_eq (liminf_const _)
    rw [← compositeObj_of_mem (h := hSeq (φ k)) (F := FSeq (φ k)) (hx_mem_sub k)]
    exact (hφ_lt k).le
  have hcontra : compositeObj X h F x ≤ (t : EReal) :=
    (compositeObj_of_mem hx_mem).trans_le (hh_liminf.trans hliminf_le)
  exact not_lt_of_ge hcontra ht_lt

private lemma exists_fin_convex_comb_of_mem_convexHull
    {S : Set (EuclideanSpace ℝ (Fin n))} {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ convexHull ℝ S) :
    ∃ (lam : Fin (n + 1) → ℝ) (b : Fin (n + 1) → EuclideanSpace ℝ (Fin n)),
      (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 ∧ (∀ j, b j ∈ S) ∧ ∑ j, lam j • b j = a := by
  classical
  obtain ⟨ι, hfin, z, w, hz_sub, haff, hw_pos, hw_sum, hz_sum⟩ :=
    eq_pos_convex_span_of_mem_convexHull ha
  have hne : Nonempty ι := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have h0 : (∑ j : ι, w j) = 0 := Finset.sum_eq_zero fun j _ ↦ hemp.elim j; linarith [hw_sum]
  have hcard : Fintype.card ι ≤ n + 1 :=
    haff.card_le_finrank_succ.trans (Nat.add_le_add_right
      ((Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))) 1)
  let e : ι ↪ Fin (n + 1) := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
  let s₀ : EuclideanSpace ℝ (Fin n) := z hne.some
  have hs₀ : s₀ ∈ S := hz_sub ⟨hne.some, rfl⟩
  let lam : Fin (n + 1) → ℝ := fun j ↦ if hex : ∃ t : ι, e t = j then w hex.choose else 0
  let b : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun j ↦
    if hex : ∃ t : ι, e t = j then z hex.choose else s₀
  have hlam_e : ∀ t : ι, lam (e t) = w t := fun t ↦ by
    dsimp [lam]; split_ifs with h <;>
      [exact congrArg w (e.injective h.choose_spec); exact absurd ⟨t, rfl⟩ h]
  have hb_e : ∀ t : ι, b (e t) = z t := fun t ↦ by
    dsimp [b]; split_ifs with h <;>
      [exact congrArg z (e.injective h.choose_spec); exact absurd ⟨t, rfl⟩ h]
  have hsum_lam : ∑ j : Fin (n + 1), lam j = ∑ t : ι, w t := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
    · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun t _ ↦ hlam_e t
    · intro j _ hj; simp only [Finset.mem_map, Finset.mem_univ, true_and] at hj; simp [lam, hj]
  have hsum_b : ∑ j : Fin (n + 1), lam j • b j = ∑ t : ι, w t • z t := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e))]
    · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun t _ ↦ by rw [hlam_e t, hb_e t]
    · intro j _ hj; simp only [Finset.mem_map, Finset.mem_univ, true_and] at hj; simp [lam, hj]
  refine ⟨lam, b, fun j ↦ ?_, hsum_lam.trans hw_sum, fun j ↦ ?_, hsum_b.trans hz_sum⟩
  · dsimp [lam]; split_ifs with hex <;> [exact (hw_pos hex.choose).le; exact le_rfl]
  · dsimp [b]; split_ifs with hex <;> [exact hz_sub ⟨hex.choose, rfl⟩; exact hs₀]

/-- Outer graphical stability of `compositeOptMap`: under `TendstoGamma hSeq h`,
`TendstoPK XSeq X`, and coordinatewise `IsCoordSubdiffStable`, if either all `XSeq ν` and `X` are
convex or `XSeq ν = X` for all `ν`, then every cluster point of
`setValuedGraph (compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν))` lies in
`setValuedGraph (compositeOptMap X h F)`. -/
theorem seqSetLimsup_graph_compositeOptMap_subset
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν))
    (hp : IsCompositeProblem X h F) (hh : TauCeti.TendstoGamma hSeq h)
    (hX : TopologicalSpace.TendstoPK XSeq X)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i))
    (hXConvOrEq : ((∀ ν, Convex ℝ (XSeq ν)) ∧ Convex ℝ X) ∨ (∀ ν, XSeq ν = X)) :
    TopologicalSpace.seqSetLimsup
      (fun ν ↦ setValuedGraph (compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν))) ⊆
      setValuedGraph (compositeOptMap X h F) := by
  rintro ⟨⟨xBar, yBar, zBar⟩, ⟨uBar, vBar, wBar⟩⟩ hmem_sup
  obtain ⟨φ, pt, hφ, hlim, hpt⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.1 hmem_sup
  have hx := (continuous_fst.comp continuous_fst |>.tendsto _).comp hlim
  have hy := (continuous_fst.comp (continuous_snd.comp continuous_fst) |>.tendsto _).comp hlim
  have hz := (continuous_snd.comp (continuous_snd.comp continuous_fst) |>.tendsto _).comp hlim
  have hu := (continuous_fst.comp continuous_snd |>.tendsto _).comp hlim
  have hv := (continuous_fst.comp (continuous_snd.comp continuous_snd) |>.tendsto _).comp hlim
  have hw := (continuous_snd.comp (continuous_snd.comp continuous_snd) |>.tendsto _).comp hlim
  choose ak bk hak hbk hwk using fun k ↦ (hpt k).2.2
  have hx_mem_seq : ∀ k, (pt k).1.1 ∈ XSeq (φ k) := fun k ↦ by
    by_contra hnot; have hmem_b := hbk k
    rw [mem_innerLimitingSubdiff_iff,
      limitingSubdiff_eq_empty_of_eq_top (charIndicator_of_notMem hnot)] at hmem_b; exact hmem_b
  have hxBar : xBar ∈ X := (TopologicalSpace.tendstoPK_iff_forall_subseq_and_exists_tendsto.1
    hX).1 xBar φ (fun k ↦ (pt k).1.1) hφ hx hx_mem_seq
  have hF_sub : ∀ i : Fin m, IsCoordSubdiffStable (fun k ↦ XSeq (φ k)) X
      (fun k y ↦ (FSeq (φ k) y).ofLp i) (fun y ↦ (F y).ofLp i) :=
    fun i ↦ (hF i).comp hX (fun ν ↦ (hpSeq ν).nonempty)
      (fun ν y ↦ (hpSeq ν).isLocallyLipschitzAt_coord i y) hφ
  have hF_lim : Tendsto (fun k ↦ FSeq (φ k) (pt k).1.1) atTop (𝓝 (F xBar)) :=
    tendsto_innerMap_of_isCoordSubdiffStable (fun k ↦ hpSeq (φ k)) hF_sub hxBar hx_mem_seq hx
  have huBar : uBar = F xBar - zBar :=
    tendsto_nhds_unique hu ((hF_lim.sub hz).congr fun k ↦ ((hpt k).1).symm)
  have hh_graph := hh.tendstoGraphical_innerLimitingSubdiff
    (fun ν ↦ (hpSeq ν).inGamma0) hp.inGamma0
  have hvBar : vBar + yBar ∈ innerLimitingSubdiff h zBar :=
    hh_graph.1 (TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.2
      ⟨φ, fun k ↦ ((pt k).1.2.2, (pt k).2.2.1 + (pt k).1.2.1), hφ, hz.prodMk_nhds (hv.add hy),
        fun k ↦ (hpt k).2.1⟩)
  choose lam bVec hlam_nn hlam_sum hbVec_mem hbVec_comb using
    fun (k : ℕ) (i : Fin m) ↦ exists_fin_convex_comb_of_mem_convexHull (hak k i)
  have hbVec_bdd : ∀ (i : Fin m) (j : Fin (n + 1)),
      Bornology.IsBounded (Set.range fun k ↦ bVec k i j) :=
    fun i j ↦ ((hF_sub i) xBar hxBar (fun k ↦ (pt k).1.1) hx_mem_seq hx
      (fun k ↦ bVec k i j) (fun k ↦ hbVec_mem k i j)).2.1
  choose R hR using fun (i : Fin m) (j : Fin (n + 1)) ↦
    (hbVec_bdd i j).subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let K_lam : Set (Fin m → Fin (n + 1) → ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  let K_b : Set (Fin m → Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :=
    Set.univ.pi fun i ↦ Set.univ.pi fun j ↦ Metric.closedBall 0 (R i j)
  have hK_cpt : IsCompact (K_lam ×ˢ K_b) :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun i ↦ isCompact_univ_pi fun j ↦ isCompact_closedBall 0 (R i j))
  obtain ⟨⟨lamBar, bBar⟩, ⟨hlamBar_K, _⟩, ψ, hψ, hpair_lim⟩ :=
    hK_cpt.tendsto_subseq (x := fun k ↦ (lam k, bVec k)) fun k ↦
      ⟨fun i _ j _ ↦ ⟨hlam_nn k i j, (Finset.single_le_sum (fun j' _ ↦ hlam_nn k i j')
        (Finset.mem_univ j)).trans_eq (hlam_sum k i)⟩, fun i _ j _ ↦ hR i j ⟨k, rfl⟩⟩
  have hlam_lim : ∀ i j, Tendsto (fun l ↦ lam (ψ l) i j) atTop (𝓝 (lamBar i j)) := fun i j ↦
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hpair_lim) i) j
  have hb_lim : ∀ i j, Tendsto (fun l ↦ bVec (ψ l) i j) atTop (𝓝 (bBar i j)) := fun i j ↦
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hpair_lim) i) j
  have hlamBar_sum : ∀ i, ∑ j : Fin (n + 1), lamBar i j = 1 := fun i ↦
    tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun j _ ↦ hlam_lim i j)
      (tendsto_const_nhds.congr fun l ↦ (hlam_sum (ψ l) i).symm)
  have hbBar_mem : ∀ i j, bBar i j ∈
      convexHull ℝ (innerLimitingSubdiff (fun x' ↦ ((F x').ofLp i : EReal)) xBar) :=
    fun i j ↦ ((hF_sub i) xBar hxBar (fun k ↦ (pt k).1.1) hx_mem_seq hx
      (fun k ↦ bVec k i j) (fun k ↦ hbVec_mem k i j)).2.2 ψ (bBar i j) hψ (hb_lim i j)
  let aBar : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ ∑ j : Fin (n + 1), lamBar i j • bBar i j
  have haBar_mem : ∀ i, aBar i ∈
      convexHull ℝ (innerLimitingSubdiff (fun x' ↦ ((F x').ofLp i : EReal)) xBar) := fun i ↦
    (convex_convexHull ℝ _).sum_mem (fun j _ ↦ (hlamBar_K i (mem_univ i) j (mem_univ j)).1)
      (hlamBar_sum i) (fun j _ ↦ hbBar_mem i j)
  have hak_lim : ∀ i, Tendsto (fun l ↦ ak (ψ l) i) atTop (𝓝 (aBar i)) := fun i ↦
    (tendsto_finsetSum Finset.univ fun j _ ↦ (hlam_lim i j).smul (hb_lim i j)).congr fun l ↦
      hbVec_comb (ψ l) i
  let bBarX : EuclideanSpace ℝ (Fin n) := wBar - ∑ i, yBar.ofLp i • aBar i
  have hsum_y_lim : Tendsto (fun l ↦ ∑ i, ((pt (ψ l)).1.2.1).ofLp i • ak (ψ l) i) atTop
      (𝓝 (∑ i, yBar.ofLp i • aBar i)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦
      (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).tendsto yBar).comp
        (hy.comp hψ.tendsto_atTop)).smul (hak_lim i)
  have hbk_lim : Tendsto (fun l ↦ bk (ψ l)) atTop (𝓝 bBarX) :=
    ((hw.comp hψ.tendsto_atTop).sub hsum_y_lim).congr fun l ↦ by
      dsimp only [Function.comp_apply]; rw [hwk (ψ l), add_sub_cancel_left]
  have hbBarX_mem : bBarX ∈ innerLimitingSubdiff (charIndicator X) xBar := by
    rcases hXConvOrEq with ⟨hXSeq_conv, _⟩ | hXEq
    · exact (hX.tendstoGraphical_innerLimitingSubdiff_charIndicator (fun ν ↦ (hpSeq ν).nonempty)
        (fun ν ↦ (hpSeq ν).isClosed) hXSeq_conv hp.nonempty).1
        (TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.2
          ⟨φ ∘ ψ, fun l ↦ ((pt (ψ l)).1.1, bk (ψ l)), hφ.comp hψ,
            (hx.comp hψ.tendsto_atTop).prodMk_nhds hbk_lim, fun l ↦ hbk (ψ l)⟩)
    · rw [mem_innerLimitingSubdiff_iff]
      refine mem_limitingSubdiff_of_tendsto (charIndicator_ne_bot X xBar) (by simp [hxBar])
        (fun l ↦ by simpa [hXEq (φ (ψ l))] using hbk (ψ l)) (hx.comp hψ.tendsto_atTop) ?_
        (((innerSL ℝ).continuous.tendsto bBarX).comp hbk_lim)
      simp only [charIndicator_of_mem hxBar]; exact tendsto_const_nhds.congr fun l ↦ by
        simp [charIndicator_of_mem (hXEq (φ (ψ l)) ▸ hx_mem_seq (ψ l))]
  exact ⟨huBar, hvBar, aBar, bBarX, haBar_mem, hbBarX_mem, by simp [bBarX]⟩

end SharedStability

/-! ### Sufficient Conditions `(a)`–`(e)` for Epi-Convergence and Weak Consistency -/

section SufficientConditions

variable {n m : ℕ}
  {XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))} {hSeq : ℕ → EuclideanSpace ℝ (Fin m) → EReal}
  {FSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {X : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin m) → EReal}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- Reduction of composite objective epi-convergence to feasible limsup recovery at finite-value
points `x ∈ X` with `h (F x) < ⊤`. -/
theorem tendstoGamma_compositeObj_of_recovery
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν))
    (hp : IsCompositeProblem X h F) (hh : TauCeti.TendstoGamma hSeq h)
    (hX : TopologicalSpace.TendstoPK XSeq X)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i))
    (hrec : ∀ x ∈ X, h (F x) < ⊤ → ∃ u : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ ν, u ν ∈ XSeq ν) ∧ Tendsto u atTop (𝓝 x) ∧
      limsup (fun ν ↦ hSeq ν (FSeq ν (u ν))) atTop ≤ h (F x)) :
    TauCeti.TendstoGamma (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν))
      (compositeObj X h F) where
  le_liminf _ _ hu := compositeObj_le_liminf hpSeq hh hX hF hu
  exists_tendsto_limsup_le x := by
    rcases eq_or_ne (compositeObj X h F x) ⊤ with htop | hntop
    · exact ⟨fun _ ↦ x, tendsto_const_nhds, htop ▸ le_top⟩
    · have hx : x ∈ X := by
        by_contra hnot
        exact hntop (compositeObj_of_notMem_of_ne_bot hnot (hp.inGamma0.ne_bot (F x)))
      have hFx_lt : h (F x) < ⊤ := by
        rw [compositeObj_of_mem hx] at hntop; exact lt_top_iff_ne_top.2 hntop
      obtain ⟨u, hu_mem, hu_lim, hu_sup⟩ := hrec x hx hFx_lt
      refine ⟨u, hu_lim, ?_⟩
      rw [compositeObj_of_mem hx]
      simpa only [compositeObj_of_mem (hu_mem _)] using hu_sup

/-- Sufficient condition `(a)` (real-valuedness of `h`) for composite objective epi-convergence
without convexity of `XSeq` or `X`. -/
theorem tendstoGamma_compositeObj_of_ne_top
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) (hp : IsCompositeProblem X h F)
    (hh : TauCeti.TendstoGamma hSeq h) (hX : TopologicalSpace.TendstoPK XSeq X)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i)) (hh_fin : ∀ z, h z ≠ ⊤) :
    TauCeti.TendstoGamma (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν))
      (compositeObj X h F) := by
  refine tendstoGamma_compositeObj_of_recovery hpSeq hp hh hX hF fun x hx _ ↦ ?_
  obtain ⟨u, hu_mem, hu_lim⟩ :=
    exists_mem_seq_tendsto_of_tendstoPK hX (fun ν ↦ (hpSeq ν).nonempty) hx
  have hh_lim := hh.tendsto_apply_of_ne_top (fun ν z ↦ (hpSeq ν).inGamma0.ne_bot z)
    hp.inGamma0.ne_bot hh_fin (fun ν ↦ (hpSeq ν).inGamma0.convex_epigraph)
    (tendsto_innerMap_of_isCoordSubdiffStable hpSeq hF hx hu_mem hu_lim)
  exact ⟨u, hu_mem, hu_lim, hh_lim.limsup_eq.le⟩

/-- Sufficient condition `(a)` (real-valuedness of `h`) for weakly consistent composite
approximations under convex `XSeq` and `X`. -/
theorem isWeaklyConsistentApprox_of_ne_top
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) (hp : IsCompositeProblem X h F)
    (hh : TauCeti.TendstoGamma hSeq h) (hX : TopologicalSpace.TendstoPK XSeq X)
    (hXSeq_conv : ∀ ν, Convex ℝ (XSeq ν)) (hX_conv : Convex ℝ X)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i)) (hh_fin : ∀ z, h z ≠ ⊤) :
    IsWeaklyConsistentApprox (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν))
      (fun ν ↦ compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν))
      (compositeObj X h F) (compositeOptMap X h F) :=
  ⟨tendstoGamma_compositeObj_of_ne_top hpSeq hp hh hX hF hh_fin,
    seqSetLimsup_graph_compositeOptMap_subset hpSeq hp hh hX hF (.inl ⟨hXSeq_conv, hX_conv⟩)⟩

/-- Sufficient condition `(b)` (relative-boundary pointwise convergence of `hSeq`, `FSeq ν = F` on
`X`, and `X ⊆ XSeq ν`) for composite objective epi-convergence without convexity of `XSeq` or
`X`. -/
theorem tendstoGamma_compositeObj_of_tendsto_relDomBdry
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) (hp : IsCompositeProblem X h F)
    (hh : TauCeti.TendstoGamma hSeq h) (hX : TopologicalSpace.TendstoPK XSeq X)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i))
    (hBdry : ∀ z ∈ relDomBdry {z | h z < ⊤}, Tendsto (fun ν ↦ hSeq ν z) atTop (𝓝 (h z)))
    (hFEq : ∀ ν, ∀ x ∈ X, FSeq ν x = F x) (hXSub : ∀ ν, X ⊆ XSeq ν) :
    TauCeti.TendstoGamma (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν))
      (compositeObj X h F) := by
  refine tendstoGamma_compositeObj_of_recovery hpSeq hp hh hX hF fun x hx hFx_lt ↦
    ⟨fun _ ↦ x, fun ν ↦ hXSub ν hx, tendsto_const_nhds, ?_⟩
  have hh_lim : Tendsto (fun ν ↦ hSeq ν (F x)) atTop (𝓝 (h (F x))) := by
    by_cases hint : F x ∈ interior {z | h z < ⊤}
    · exact hh.tendsto_apply_of_mem_interior (fun ν z ↦ (hpSeq ν).inGamma0.ne_bot z)
        hp.inGamma0.ne_bot (fun ν ↦ (hpSeq ν).inGamma0.convex_epigraph) hint tendsto_const_nhds
    · exact hBdry (F x) ⟨hFx_lt, hint⟩
  simpa only [hFEq _ x hx] using hh_lim.limsup_eq.le

/-- Sufficient condition `(b)` (relative-boundary pointwise convergence) for weakly consistent
composite approximations under convex `XSeq` and `X`. -/
theorem isWeaklyConsistentApprox_of_tendsto_relDomBdry
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) (hp : IsCompositeProblem X h F)
    (hh : TauCeti.TendstoGamma hSeq h) (hX : TopologicalSpace.TendstoPK XSeq X)
    (hXSeq_conv : ∀ ν, Convex ℝ (XSeq ν)) (hX_conv : Convex ℝ X)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i))
    (hBdry : ∀ z ∈ relDomBdry {z | h z < ⊤}, Tendsto (fun ν ↦ hSeq ν z) atTop (𝓝 (h z)))
    (hFEq : ∀ ν, ∀ x ∈ X, FSeq ν x = F x) (hXSub : ∀ ν, X ⊆ XSeq ν) :
    IsWeaklyConsistentApprox (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν))
      (fun ν ↦ compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν))
      (compositeObj X h F) (compositeOptMap X h F) :=
  ⟨tendstoGamma_compositeObj_of_tendsto_relDomBdry hpSeq hp hh hX hF hBdry hFEq hXSub,
    seqSetLimsup_graph_compositeOptMap_subset hpSeq hp hh hX hF (.inl ⟨hXSeq_conv, hX_conv⟩)⟩

/-- Sufficient condition `(c)` (coordinatewise monotonicity) for composite objective
epi-convergence without convexity of `XSeq` or `X`. -/
theorem tendstoGamma_compositeObj_of_mono
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) (hp : IsCompositeProblem X h F)
    (hh : TauCeti.TendstoGamma hSeq h) (hX : TopologicalSpace.TendstoPK XSeq X)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i))
    (hMono : ∀ ν (z z' : EuclideanSpace ℝ (Fin m)),
      (∀ i, z.ofLp i ≤ z'.ofLp i) → hSeq ν z ≤ hSeq ν z')
    (hhLe : ∀ ν z, hSeq ν z ≤ h z) (hXSub : ∀ ν, X ⊆ XSeq ν)
    (hFLe : ∀ ν, ∀ x ∈ X, ∀ i, (FSeq ν x).ofLp i ≤ (F x).ofLp i) :
    TauCeti.TendstoGamma (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν))
      (compositeObj X h F) := by
  refine tendstoGamma_compositeObj_of_recovery hpSeq hp hh hX hF fun x hx _ ↦
    ⟨fun _ ↦ x, fun ν ↦ hXSub ν hx, tendsto_const_nhds, ?_⟩
  exact (limsup_le_limsup (Eventually.of_forall fun ν ↦
    (hMono ν (FSeq ν x) (F x) (hFLe ν x hx)).trans (hhLe ν (F x)))).trans_eq (limsup_const _)

/-- Sufficient condition `(c)` (coordinatewise monotonicity) for weakly consistent composite
approximations under convex `XSeq` and `X`. -/
theorem isWeaklyConsistentApprox_of_mono
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) (hp : IsCompositeProblem X h F)
    (hh : TauCeti.TendstoGamma hSeq h) (hX : TopologicalSpace.TendstoPK XSeq X)
    (hXSeq_conv : ∀ ν, Convex ℝ (XSeq ν)) (hX_conv : Convex ℝ X)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i))
    (hMono : ∀ ν (z z' : EuclideanSpace ℝ (Fin m)),
      (∀ i, z.ofLp i ≤ z'.ofLp i) → hSeq ν z ≤ hSeq ν z')
    (hhLe : ∀ ν z, hSeq ν z ≤ h z) (hXSub : ∀ ν, X ⊆ XSeq ν)
    (hFLe : ∀ ν, ∀ x ∈ X, ∀ i, (FSeq ν x).ofLp i ≤ (F x).ofLp i) :
    IsWeaklyConsistentApprox (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν))
      (fun ν ↦ compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν))
      (compositeObj X h F) (compositeOptMap X h F) :=
  ⟨tendstoGamma_compositeObj_of_mono hpSeq hp hh hX hF hMono hhLe hXSub hFLe,
    seqSetLimsup_graph_compositeOptMap_subset hpSeq hp hh hX hF (.inl ⟨hXSeq_conv, hX_conv⟩)⟩

/-- Sufficient condition `(d)` (continuity of `h` on its effective domain and interior domain
approximation of relative-boundary points) for composite objective epi-convergence without
convexity of `XSeq` or `X`. -/
theorem tendstoGamma_compositeObj_of_relDomBdry_approx_interior
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν))
    (hp : IsCompositeProblem X h F) (hh : TauCeti.TendstoGamma hSeq h)
    (hX : TopologicalSpace.TendstoPK XSeq X)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i))
    (hContOn : ContinuousOn h {z | h z < ⊤}) (hXSub : ∀ ν, X ⊆ XSeq ν)
    (hIntApprox : ∀ x ∈ X, F x ∈ relDomBdry {z | h z < ⊤} →
      ∃ u : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, u k ∈ X) ∧ Tendsto u atTop (𝓝 x) ∧
        ∀ k, F (u k) ∈ interior {z | h z < ⊤}) :
    TauCeti.TendstoGamma (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν))
      (compositeObj X h F) := by
  refine tendstoGamma_compositeObj_of_recovery hpSeq hp hh hX hF fun x hx hFx_lt ↦ ?_
  by_cases hint : F x ∈ interior {z | h z < ⊤}
  · have hF_lim := tendsto_innerMap_of_isCoordSubdiffStable hpSeq hF hx
      (fun ν ↦ hXSub ν hx) tendsto_const_nhds
    exact ⟨fun _ ↦ x, fun ν ↦ hXSub ν hx, tendsto_const_nhds,
      (hh.tendsto_apply_of_mem_interior (fun ν z ↦ (hpSeq ν).inGamma0.ne_bot z) hp.inGamma0.ne_bot
        (fun ν ↦ (hpSeq ν).inGamma0.convex_epigraph) hint hF_lim).limsup_eq.le⟩
  · obtain ⟨xBar, hxBar_mem, hxBar_lim, hF_int⟩ := hIntApprox x hx ⟨hFx_lt, hint⟩
    have hex_N : ∀ k : ℕ, ∃ N : ℕ, ∀ ν ≥ N,
        hSeq ν (FSeq ν (xBar k)) ≤ h (F (xBar k)) + ((1 / ((k : ℝ) + 1) : ℝ) : EReal) := fun k ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds (hF_int k))
      have hcball : Metric.closedBall (F (xBar k)) (δ / 2) ⊆ interior {z | h z < ⊤} :=
        (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball
      obtain ⟨hev_fin, hunif⟩ := hh.tendstoUniformlyOn_of_isCompact_subset_interior
        (fun ν z ↦ (hpSeq ν).inGamma0.ne_bot z) hp.inGamma0.ne_bot
        (fun ν ↦ (hpSeq ν).inGamma0.convex_epigraph) (isCompact_closedBall _ (δ / 2)) hcball
      have hFk_lim := tendsto_innerMap_of_isCoordSubdiffStable hpSeq hF (hxBar_mem k)
        (fun ν ↦ hXSub ν (hxBar_mem k)) tendsto_const_nhds
      have hev_in := hFk_lim.eventually (Metric.closedBall_mem_nhds (F (xBar k)) (half_pos hδ))
      have hev_unif := Metric.tendstoUniformlyOn_iff.1 hunif
        (1 / (2 * ((k : ℝ) + 1))) (by positivity)
      have hh_Fk : Tendsto (fun ν ↦ h (FSeq ν (xBar k))) atTop (𝓝 (h (F (xBar k)))) :=
        (hContOn (F (xBar k)) (interior_subset (hF_int k))).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hFk_lim, hev_in.mono fun _ hz ↦ interior_subset (hcball hz)⟩)
      have hh_real : Tendsto (fun ν ↦ (h (FSeq ν (xBar k))).toReal) atTop
          (𝓝 ((h (F (xBar k))).toReal)) := by
        rw [(EReal.coe_toReal (interior_subset (hF_int k)).ne (hp.inGamma0.ne_bot _)).symm] at hh_Fk
        exact EReal.tendsto_coe.1 (hh_Fk.congr' (hev_in.mono fun _ hz ↦
          (EReal.coe_toReal (interior_subset (hcball hz)).ne (hp.inGamma0.ne_bot _)).symm))
      have hev_cont := hh_real.eventually
        (Metric.ball_mem_nhds _ (by positivity : 0 < 1 / (2 * ((k : ℝ) + 1))))
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hev_fin.and (hev_in.and (hev_unif.and hev_cont)))
      refine ⟨N, fun ν hν ↦ ?_⟩
      obtain ⟨hfin, hin, hunif_ν, hcont_ν⟩ := hN ν hν
      have hd1 := hunif_ν (FSeq ν (xBar k)) hin; rw [Real.dist_eq] at hd1 hcont_ν
      rw [← EReal.coe_toReal (hfin _ hin) ((hpSeq ν).inGamma0.ne_bot _),
        ← EReal.coe_toReal (interior_subset (hF_int k)).ne (hp.inGamma0.ne_bot _),
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [(abs_lt.1 hd1).1, (abs_lt.1 hcont_ν).2,
        show 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) by
          field_simp; ring]
    choose N hN using hex_N
    let νBar : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
    have hνBar_mono : StrictMono νBar := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (νBar k)) (le_max_left _ _)
    have hN_le : ∀ k, N k ≤ νBar k := fun k ↦ by cases k <;> [exact le_rfl; exact le_max_right _ _]
    let stepIdx : ℕ → ℕ → ℕ := fun (ν k : ℕ) ↦ if Nat.ble (νBar k) ν then k else 0
    let idx : ℕ → ℕ := fun (ν : ℕ) ↦ (Finset.range (ν + 1)).sup (stepIdx ν)
    have hidx_atTop : Tendsto idx atTop atTop := tendsto_atTop_atTop.2 fun K ↦
      ⟨νBar K, fun ν hν ↦ by
        have hK := Finset.mem_range.2 (Nat.lt_succ_of_le ((hνBar_mono.id_le K).trans hν))
        simpa [idx, stepIdx, Nat.ble_eq, hν] using Finset.le_sup (f := stepIdx ν) hK⟩
    have hidx_ge : ∀ ν ≥ νBar 0, N (idx ν) ≤ ν := fun ν h0 ↦ by
      obtain ⟨k, -, hk_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (ν + 1))
        ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ ν)⟩ (stepIdx ν)
      refine (hN_le (idx ν)).trans ?_; dsimp [idx]; rw [hk_eq]; dsimp [stepIdx]
      split_ifs with hk <;> [exact Nat.ble_eq ▸ hk; exact h0]
    refine ⟨fun ν ↦ xBar (idx ν), fun ν ↦ hXSub ν (hxBar_mem (idx ν)),
      hxBar_lim.comp hidx_atTop, ?_⟩
    have hh_sub : Tendsto (fun k ↦ h (F (xBar k))) atTop (𝓝 (h (F x))) :=
      (hContOn (F x) hFx_lt).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(hp.locallyLipschitz.continuous.tendsto x).comp hxBar_lim,
          Eventually.of_forall fun k ↦ interior_subset (hF_int k)⟩)
    have h1_div : Tendsto (fun ν ↦ ((1 / ((idx ν : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 0) :=
      EReal.coe_zero ▸ EReal.tendsto_coe.2
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hidx_atTop)
    have hRHS_lim : Tendsto (fun ν ↦ h (F (xBar (idx ν))) +
        ((1 / ((idx ν : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 (h (F x))) := by
      simpa only [Function.comp_def, add_zero] using
        (EReal.continuousAt_add (.inr EReal.zero_ne_bot) (.inr EReal.zero_ne_top)).tendsto.comp
          ((hh_sub.comp hidx_atTop).prodMk_nhds h1_div)
    exact (limsup_le_limsup ((eventually_ge_atTop (νBar 0)).mono fun ν hν ↦
      hN (idx ν) ν (hidx_ge ν hν))).trans_eq hRHS_lim.limsup_eq

/-- Sufficient condition `(d)` (interior domain approximation) for weakly consistent composite
approximations under convex `XSeq` and `X`. -/
theorem isWeaklyConsistentApprox_of_relDomBdry_approx_interior
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) (hp : IsCompositeProblem X h F)
    (hh : TauCeti.TendstoGamma hSeq h) (hX : TopologicalSpace.TendstoPK XSeq X)
    (hXSeq_conv : ∀ ν, Convex ℝ (XSeq ν)) (hX_conv : Convex ℝ X)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i))
    (hContOn : ContinuousOn h {z | h z < ⊤}) (hXSub : ∀ ν, X ⊆ XSeq ν)
    (hIntApprox : ∀ x ∈ X, F x ∈ relDomBdry {z | h z < ⊤} →
      ∃ u : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, u k ∈ X) ∧ Tendsto u atTop (𝓝 x) ∧
        ∀ k, F (u k) ∈ interior {z | h z < ⊤}) :
    IsWeaklyConsistentApprox (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν))
      (fun ν ↦ compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν))
      (compositeObj X h F) (compositeOptMap X h F) :=
  ⟨tendstoGamma_compositeObj_of_relDomBdry_approx_interior hpSeq hp hh hX hF hContOn hXSub
      hIntApprox,
    seqSetLimsup_graph_compositeOptMap_subset hpSeq hp hh hX hF (.inl ⟨hXSeq_conv, hX_conv⟩)⟩

/-- Coordinate block projection onto block `k : Fin r` along `Fin m ≃ Σ k, Fin (mBlock k)`. -/
@[expose] def coordBlockProj {r : ℕ} {mBlock : Fin r → ℕ}
    (idxEquiv : Fin m ≃ Σ k : Fin r, Fin (mBlock k)) (k : Fin r)
    (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (mBlock k)) :=
  WithLp.toLp 2 fun j ↦ z.ofLp (idxEquiv.symm ⟨k, j⟩)

/-- Definitional unfolding of `coordBlockProj`. -/
theorem coordBlockProj_def {r : ℕ} {mBlock : Fin r → ℕ}
    (idxEquiv : Fin m ≃ Σ k : Fin r, Fin (mBlock k)) (k : Fin r) :
    coordBlockProj idxEquiv k = fun z ↦ WithLp.toLp 2 fun j ↦ z.ofLp (idxEquiv.symm ⟨k, j⟩) := rfl

@[simp, grind =] theorem coordBlockProj_ofLp {r : ℕ} {mBlock : Fin r → ℕ}
    (idxEquiv : Fin m ≃ Σ k : Fin r, Fin (mBlock k)) (k : Fin r)
    (z : EuclideanSpace ℝ (Fin m)) (j : Fin (mBlock k)) :
    (coordBlockProj idxEquiv k z).ofLp j = z.ofLp (idxEquiv.symm ⟨k, j⟩) := rfl

/-- Continuity of `coordBlockProj`. -/
theorem continuous_coordBlockProj {r : ℕ} {mBlock : Fin r → ℕ}
    (idxEquiv : Fin m ≃ Σ k : Fin r, Fin (mBlock k)) (k : Fin r) :
    Continuous (coordBlockProj idxEquiv k) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) (idxEquiv.symm ⟨k, j⟩))

end SufficientConditions

end Papers.arxiv_2201_05250
