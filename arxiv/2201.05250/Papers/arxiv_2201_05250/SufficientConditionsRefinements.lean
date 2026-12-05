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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2201_05250.SufficientConditions

import PaperLib.Optimization.VariationalAnalysis.SecondOrderSubdifferential
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Separable Condition, Refinements, and Sublevel/Near-Solution Corollaries

Completes Section 2b of Johannes O. Royset, *Consistent approximations in composite optimization*
(`arXiv:2201.05250`, lines 289–420): separable condition `(e)` with blockwise epi-convergence and
its two-block counterexample, coordinate/consistency refinements, and sublevel/near-solution bounds.

## Main declarations
- `Papers.arxiv_2201_05250.tendstoGamma_compositeObj_of_separable`,
  `Papers.arxiv_2201_05250.isWeaklyConsistentApprox_of_separable`,
  `Papers.arxiv_2201_05250.not_tendstoGamma_compositeObj_separable_without_block_tendstoGamma`,
  `Papers.arxiv_2201_05250.IsCoordLowerSubdiffStable`,
  `Papers.arxiv_2201_05250.CompositeEpiCond`,
  `Papers.arxiv_2201_05250.isCoordSubdiffStable_iff_tendsto_and_tendsto_gradient_of_contDiff`,
  `Papers.arxiv_2201_05250.isWeaklyConsistentApprox_of_eq_set`,
  `Papers.arxiv_2201_05250.isConsistentApprox_of_eq_set_of_eq_map`,
  `Papers.arxiv_2201_05250.isConsistentApprox_of_contDiff`,
  `Papers.arxiv_2201_05250.seqSetLimsup_sublevel_and_approxSolSet_subset_of_convex`,
  `Papers.arxiv_2201_05250.seqSetLimsup_sublevel_and_approxSolSet_subset_of_eq_set`,
  `Papers.arxiv_2201_05250.exists_nontrivial_composite_consistentApprox`.

## Source correspondence
Read against `Royset_consistency_approx_rev.tex`:
-  `(e)` (lines 289–291, 327–336):
  `tendstoGamma_compositeObj_of_separable`, `isWeaklyConsistentApprox_of_separable`,
  `not_tendstoGamma_compositeObj_separable_without_block_tendstoGamma`.
-  refinements (lines 294–306, 366–407): `IsCoordLowerSubdiffStable`,
  `isCoordSubdiffStable_iff_tendsto_and_tendsto_gradient_of_contDiff`,
  `isWeaklyConsistentApprox_of_eq_set`, `isConsistentApprox_of_eq_set_of_eq_map`,
  `isConsistentApprox_of_contDiff`.
-  (lines 413–420): `seqSetLimsup_sublevel_and_approxSolSet_subset_of_convex`,
  `seqSetLimsup_sublevel_and_approxSolSet_subset_of_eq_set`,
  `exists_nontrivial_composite_consistentApprox`.

## Formalization Notes
In  item `(e)` (lines 289–290, 331–335 of `arXiv:2201.05250`), sum
epi-convergence `h^\nu \xrightarrow{e} h` for `h^\nu(z) = \sum_{k=1}^r h_k^\nu(z_k)` does not force
`h_k^\nu \xrightarrow{e} h_k`: `h_1^\nu(z_1) = \nu + 1` cancels against
`h_2^\nu(z_2) = \max(-(\nu+1)^2 z_2, -(\nu+1)) + \iota_{[0,\infty)}(z_2)` with `h_2^\nu(0) = 0` on
`\mathrm{bdry}(\mathrm{dom}\,h_2) = \{0\}`, giving `\phi^\nu(x) = \nu + 1 \neq 0 = \phi(x)`
(`not_tendstoGamma_compositeObj_separable_without_block_tendstoGamma`); adding
`\forall k,\; h_k^\nu \xrightarrow{e} h_k` restores item `(e)`. -/

public section
noncomputable section
namespace Papers.arxiv_2201_05250
open Filter Set Topology VariationalAnalysis
open scoped NNReal Pointwise InnerProductSpace

section SeparableAndCoordRefinements
private lemma ereal_finset_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ k ∈ s, f k ≠ ⊥) : ∑ k ∈ s, f k ≠ ⊥ := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact EReal.add_ne_bot_iff.2 ⟨hf a (Finset.mem_insert_self a s),
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)⟩
private lemma ereal_lt_top_of_finset_sum_lt_top {ι : Type*} {s : Finset ι} {f : ι → EReal}
    (hf_bot : ∀ k ∈ s, f k ≠ ⊥) (hsum : ∑ k ∈ s, f k < ⊤) {k : ι} (hk : k ∈ s) : f k < ⊤ := by
  classical
  rw [← Finset.insert_erase hk, Finset.sum_insert (Finset.notMem_erase k s)] at hsum; by_contra hnot
  have hrest := ereal_finset_sum_ne_bot (s.erase k) fun j hj ↦ hf_bot j (Finset.mem_of_mem_erase hj)
  rw [top_unique (le_of_not_gt hnot), EReal.top_add_of_ne_bot hrest] at hsum; exact not_top_lt hsum
private lemma tendsto_ereal_finset_sum_of_finite {ι : Type*} (s : Finset ι) {a : ι → ℕ → EReal}
    {b : ι → EReal} (hb_bot : ∀ k ∈ s, b k ≠ ⊥) (hb_top : ∀ k ∈ s, b k ≠ ⊤)
    (hlim : ∀ k ∈ s, Tendsto (a k) atTop (𝓝 (b k))) : (∑ k ∈ s, b k ≠ ⊥) ∧ (∑ k ∈ s, b k ≠ ⊤) ∧
      Tendsto (fun ν ↦ ∑ k ∈ s, a k ν) atTop (𝓝 (∑ k ∈ s, b k)) := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨hs_bot, hs_top, hs_lim⟩ := ih (fun k hk ↦ hb_bot k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ hb_top k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ hlim k (Finset.mem_insert_of_mem hk))
    have hj_mem := Finset.mem_insert_self j s; simp only [Finset.sum_insert hj]
    exact ⟨EReal.add_ne_bot_iff.2 ⟨hb_bot j hj_mem, hs_bot⟩,
      EReal.add_ne_top (hb_top j hj_mem) hs_top,
      (EReal.continuousAt_add (.inl (hb_top j hj_mem)) (.inl (hb_bot j hj_mem))).tendsto.comp
        ((hlim j hj_mem).prodMk_nhds hs_lim)⟩
section SeparableTheorems
variable {n m r : ℕ} {mBlock : Fin r → ℕ} (idxEquiv : Fin m ≃ Σ k : Fin r, Fin (mBlock k))
  {XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))} {X : Set (EuclideanSpace ℝ (Fin n))}
  {hSeq : ℕ → EuclideanSpace ℝ (Fin m) → EReal} {h : EuclideanSpace ℝ (Fin m) → EReal}
  {FSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {FBlockSeq : (k : Fin r) → ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (mBlock k))}
  {FBlock : (k : Fin r) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (mBlock k))}
  {hBlockSeq : (k : Fin r) → ℕ → EuclideanSpace ℝ (Fin (mBlock k)) → EReal}
  {hBlock : (k : Fin r) → EuclideanSpace ℝ (Fin (mBlock k)) → EReal}

/-- Sufficient condition `(e)` (separable blocks) for composite objective epi-convergence. -/
theorem tendstoGamma_compositeObj_of_separable
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) (hp : IsCompositeProblem X h F)
    (hh : TauCeti.TendstoGamma hSeq h) (hX : TopologicalSpace.TendstoPK XSeq X)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i))
    (hhBlockSeq : ∀ k ν, InGamma0 (hBlockSeq k ν)) (hhBlock : ∀ k, InGamma0 (hBlock k))
    (hhBlockGamma : ∀ k, TauCeti.TendstoGamma (hBlockSeq k) (hBlock k))
    (hFSeq_decomp : ∀ ν k x, coordBlockProj idxEquiv k (FSeq ν x) = FBlockSeq k ν x)
    (hF_decomp : ∀ k x, coordBlockProj idxEquiv k (F x) = FBlock k x)
    (hhSeq_decomp : ∀ ν z, hSeq ν z = ∑ k : Fin r, hBlockSeq k ν (coordBlockProj idxEquiv k z))
    (hh_decomp : ∀ z, h z = ∑ k : Fin r, hBlock k (coordBlockProj idxEquiv k z))
    (hXSub : ∀ ν, X ⊆ XSeq ν) (hBlockCond : ∀ k : Fin r, (∀ z_k, hBlock k z_k ≠ ⊤) ∨
      ((∀ z_k ∈ relDomBdry {w | hBlock k w < ⊤},
        Tendsto (fun ν ↦ hBlockSeq k ν z_k) atTop (𝓝 (hBlock k z_k))) ∧
        (∀ ν, ∀ x ∈ X, FBlockSeq k ν x = FBlock k x))) :
    TauCeti.TendstoGamma (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν))
      (compositeObj X h F) := by
  refine tendstoGamma_compositeObj_of_recovery hpSeq hp hh hX hF fun x hx hFx_lt ↦
    ⟨fun _ ↦ x, fun ν ↦ hXSub ν hx, tendsto_const_nhds, ?_⟩
  have hF_lim := tendsto_innerMap_of_isCoordSubdiffStable hpSeq hF hx (fun ν ↦ hXSub ν hx)
    tendsto_const_nhds
  have hsum_lt : ∑ k : Fin r, hBlock k (FBlock k x) < ⊤ := by
    simpa only [hh_decomp (F x), hF_decomp _ x] using hFx_lt
  have hFk_lt : ∀ k : Fin r, hBlock k (FBlock k x) < ⊤ := fun k ↦
    ereal_lt_top_of_finset_sum_lt_top (fun j _ ↦ (hhBlock j).ne_bot _) hsum_lt (Finset.mem_univ k)
  have hterm_lim : ∀ k : Fin r,
      Tendsto (fun ν ↦ hBlockSeq k ν (FBlockSeq k ν x)) atTop (𝓝 (hBlock k (FBlock k x))) := by
    intro k; rcases hBlockCond k with hfin_k | ⟨hbdry_k, hFEq_k⟩
    · exact (hhBlockGamma k).tendsto_apply_of_ne_top (fun ν z ↦ (hhBlockSeq k ν).ne_bot z)
        (hhBlock k).ne_bot hfin_k (fun ν ↦ (hhBlockSeq k ν).convex_epigraph)
        (by simpa only [Function.comp_def, hFSeq_decomp _ k x, hF_decomp k x] using
          ((continuous_coordBlockProj idxEquiv k).tendsto (F x)).comp hF_lim)
    · simp only [hFEq_k _ x hx]; by_cases hint_k : FBlock k x ∈ interior {w | hBlock k w < ⊤}
      · exact (hhBlockGamma k).tendsto_apply_of_mem_interior (fun ν z ↦ (hhBlockSeq k ν).ne_bot z)
          (hhBlock k).ne_bot (fun ν ↦ (hhBlockSeq k ν).convex_epigraph) hint_k tendsto_const_nhds
      · exact hbdry_k (FBlock k x) ⟨hFk_lt k, hint_k⟩
  have hsum_lim := (tendsto_ereal_finset_sum_of_finite Finset.univ
    (fun k _ ↦ (hhBlock k).ne_bot _) (fun k _ ↦ (hFk_lt k).ne) (fun k _ ↦ hterm_lim k)).2.right
  have hh_conv : Tendsto (fun ν ↦ hSeq ν (FSeq ν x)) atTop (𝓝 (h (F x))) := by
    simpa only [hhSeq_decomp _ (FSeq _ x), hFSeq_decomp _ _ x, hh_decomp (F x), hF_decomp _ x]
      using hsum_lim
  exact hh_conv.limsup_eq.le

/-- Sufficient condition `(e)` (separable blocks) for weak consistency under convex `XSeq, X`. -/
theorem isWeaklyConsistentApprox_of_separable
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) (hp : IsCompositeProblem X h F)
    (hh : TauCeti.TendstoGamma hSeq h) (hX : TopologicalSpace.TendstoPK XSeq X)
    (hXSeq_conv : ∀ ν, Convex ℝ (XSeq ν)) (hX_conv : Convex ℝ X)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i))
    (hhBlockSeq : ∀ k ν, InGamma0 (hBlockSeq k ν)) (hhBlock : ∀ k, InGamma0 (hBlock k))
    (hhBlockGamma : ∀ k, TauCeti.TendstoGamma (hBlockSeq k) (hBlock k))
    (hFSeq_decomp : ∀ ν k x, coordBlockProj idxEquiv k (FSeq ν x) = FBlockSeq k ν x)
    (hF_decomp : ∀ k x, coordBlockProj idxEquiv k (F x) = FBlock k x)
    (hhSeq_decomp : ∀ ν z, hSeq ν z = ∑ k : Fin r, hBlockSeq k ν (coordBlockProj idxEquiv k z))
    (hh_decomp : ∀ z, h z = ∑ k : Fin r, hBlock k (coordBlockProj idxEquiv k z))
    (hXSub : ∀ ν, X ⊆ XSeq ν) (hBlockCond : ∀ k : Fin r, (∀ z_k, hBlock k z_k ≠ ⊤) ∨
      ((∀ z_k ∈ relDomBdry {w | hBlock k w < ⊤},
        Tendsto (fun ν ↦ hBlockSeq k ν z_k) atTop (𝓝 (hBlock k z_k))) ∧
        (∀ ν, ∀ x ∈ X, FBlockSeq k ν x = FBlock k x))) :
    IsWeaklyConsistentApprox (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν))
      (fun ν ↦ compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν))
      (compositeObj X h F) (compositeOptMap X h F) :=
  ⟨tendstoGamma_compositeObj_of_separable idxEquiv hpSeq hp hh hX hF hhBlockSeq hhBlock
      hhBlockGamma hFSeq_decomp hF_decomp hhSeq_decomp hh_decomp hXSub hBlockCond,
    seqSetLimsup_graph_compositeOptMap_subset hpSeq hp hh hX hF (.inl ⟨hXSeq_conv, hX_conv⟩)⟩
end SeparableTheorems

/-- Two-block counterexample (`n = 1, r = 2, m_1 = m_2 = 1, m = 2`) showing that without blockwise
epi-convergence `∀ k, TendstoGamma (hBlockSeq k) (hBlock k)`, all standing composite assumptions,
sum epi-convergence `TendstoGamma hSeq h`, convex `TendstoPK XSeq X`, `IsCoordSubdiffStable`, and
all verbatim hypotheses of `(e)` hold while `compositeObj (XSeq ν) (hSeq ν) (FSeq ν) x = ν + 1`
and `compositeObj X h F x = 0` for all `x`. -/
theorem not_tendstoGamma_compositeObj_separable_without_block_tendstoGamma :
    ∃ (mBlock : Fin 2 → ℕ) (idxEquiv : Fin 2 ≃ Σ k : Fin 2, Fin (mBlock k))
      (XSeq : ℕ → Set (EuclideanSpace ℝ (Fin 1))) (X : Set (EuclideanSpace ℝ (Fin 1)))
      (hSeq : ℕ → EuclideanSpace ℝ (Fin 2) → EReal) (h : EuclideanSpace ℝ (Fin 2) → EReal)
      (FSeq : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2))
      (FBlockSeq : (k : Fin 2) → ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (mBlock k)))
      (FBlock : (k : Fin 2) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (mBlock k)))
      (hBlockSeq : (k : Fin 2) → ℕ → EuclideanSpace ℝ (Fin (mBlock k)) → EReal)
      (hBlock : (k : Fin 2) → EuclideanSpace ℝ (Fin (mBlock k)) → EReal),
      mBlock 0 = 1 ∧ mBlock 1 = 1 ∧ (∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) ∧
      IsCompositeProblem X h F ∧ TauCeti.TendstoGamma hSeq h ∧ TopologicalSpace.TendstoPK XSeq X ∧
      (∀ ν, Convex ℝ (XSeq ν)) ∧ Convex ℝ X ∧ (∀ i : Fin 2, IsCoordSubdiffStable XSeq X
        (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i)) ∧
      (∀ k ν, LocallyLipschitz (FBlockSeq k ν)) ∧ (∀ k, LocallyLipschitz (FBlock k)) ∧
      (∀ k ν, InGamma0 (hBlockSeq k ν)) ∧ (∀ k, InGamma0 (hBlock k)) ∧
      (∀ ν k x, coordBlockProj idxEquiv k (FSeq ν x) = FBlockSeq k ν x) ∧
      (∀ k x, coordBlockProj idxEquiv k (F x) = FBlock k x) ∧
      (∀ ν z, hSeq ν z = ∑ k : Fin 2, hBlockSeq k ν (coordBlockProj idxEquiv k z)) ∧
      (∀ z, h z = ∑ k : Fin 2, hBlock k (coordBlockProj idxEquiv k z)) ∧ (∀ ν, X ⊆ XSeq ν) ∧
      (∀ k : Fin 2, (∀ z_k, hBlock k z_k ≠ ⊤) ∨ ((∀ z_k ∈ relDomBdry {w | hBlock k w < ⊤},
        Tendsto (fun ν ↦ hBlockSeq k ν z_k) atTop (𝓝 (hBlock k z_k))) ∧
          (∀ ν, ∀ x ∈ X, FBlockSeq k ν x = FBlock k x))) ∧
      (∀ ν x, compositeObj (XSeq ν) (hSeq ν) (FSeq ν) x = (((ν : ℝ) + 1 : ℝ) : EReal)) ∧
      (∀ x, compositeObj X h F x = 0) ∧ ¬ TauCeti.TendstoGamma
        (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν)) (compositeObj X h F) ∧
      ¬ IsWeaklyConsistentApprox (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν))
        (fun ν ↦ compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν))
        (compositeObj X h F) (compositeOptMap X h F) := by
  let mBlock : Fin 2 → ℕ := fun _ ↦ 1
  let idxEquiv : Fin 2 ≃ Σ k : Fin 2, Fin (mBlock k) := ⟨fun i ↦ ⟨i, 0⟩, fun p ↦ p.1, fun _ ↦ rfl,
    fun ⟨_, j⟩ ↦ Sigma.ext rfl (heq_of_eq (Fin.eq_zero j).symm)⟩
  let S₁ : Set (EuclideanSpace ℝ (Fin 1)) := {w | 0 ≤ w.ofLp 0}
  let S₂ : Set (EuclideanSpace ℝ (Fin 2)) := {w | 0 ≤ w.ofLp 1}
  have hHalf : ∀ {d : ℕ} (i : Fin d), (0 : EuclideanSpace ℝ (Fin d)) ∈ {w | 0 ≤ w.ofLp i} ∧
      IsClosed {w : EuclideanSpace ℝ (Fin d) | 0 ≤ w.ofLp i} ∧
      Convex ℝ {w : EuclideanSpace ℝ (Fin d) | 0 ≤ w.ofLp i} := fun i ↦
    ⟨by simp, isClosed_le continuous_const (PiLp.continuous_apply 2 _ i),
      fun _ h₁ _ h₂ _ _ ha hb _ ↦ add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)⟩
  let g₂ : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun ν w ↦ max (-(((ν : ℝ) + 1) ^ 2) * w.ofLp 0) (-((ν : ℝ) + 1))
  have hconv_max : ∀ {d : ℕ} (i : Fin d) (p q r : ℝ),
      ConvexOn ℝ Set.univ (fun z : EuclideanSpace ℝ (Fin d) ↦ max (p * z.ofLp i + q) r) :=
    fun i p q r ↦ (((p • (EuclideanSpace.proj i).toLinearMap).convexOn convex_univ).add_const q).sup
      (convexOn_const r convex_univ)
  let hBlockSeq : (k : Fin 2) → ℕ → EuclideanSpace ℝ (Fin (mBlock k)) → EReal := fun k ↦
    if k = 0 then fun ν _ ↦ (((ν : ℝ) + 1 : ℝ) : EReal)
    else fun ν w ↦ (g₂ ν w : EReal) + charIndicator S₁ w
  let hBlock : (k : Fin 2) → EuclideanSpace ℝ (Fin (mBlock k)) → EReal :=
    fun k ↦ if k = 0 then fun _ ↦ 0 else fun w ↦ charIndicator S₁ w
  let hSeq : ℕ → EuclideanSpace ℝ (Fin 2) → EReal :=
    fun ν z ↦ ∑ k : Fin 2, hBlockSeq k ν (coordBlockProj idxEquiv k z)
  let h : EuclideanSpace ℝ (Fin 2) → EReal :=
    fun z ↦ ∑ k : Fin 2, hBlock k (coordBlockProj idxEquiv k z)
  have hhSeq_eq : ∀ ν (z : EuclideanSpace ℝ (Fin 2)), hSeq ν z = if 0 ≤ z.ofLp 1 then
      ((max (((ν : ℝ) + 1) - ((ν : ℝ) + 1) ^ 2 * z.ofLp 1) 0 : ℝ) : EReal) else ⊤ := fun ν z ↦ by
    rw [show hSeq ν z = _ + _ from Fin.sum_univ_two _]
    simp only [hBlockSeq, Fin.isValue, ↓reduceIte, one_ne_zero]; split_ifs with hz
    · rw [charIndicator_of_mem (show coordBlockProj idxEquiv 1 z ∈ S₁ from hz), add_zero,
        ← EReal.coe_add, EReal.coe_eq_coe_iff]
      change ((ν : ℝ) + 1) + max (-(((ν : ℝ) + 1) ^ 2) * z.ofLp 1) (-((ν : ℝ) + 1)) = _
      rw [add_max (((ν : ℝ) + 1)), show ((ν : ℝ) + 1) + -(((ν : ℝ) + 1) ^ 2) * z.ofLp 1 =
        ((ν : ℝ) + 1) - ((ν : ℝ) + 1) ^ 2 * z.ofLp 1 by ring, add_neg_cancel]
    · rw [charIndicator_of_notMem (show coordBlockProj idxEquiv 1 z ∉ S₁ from hz),
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  have hh_eq : h = charIndicator S₂ := funext fun z ↦ by
    rw [show h z = _ + _ from Fin.sum_univ_two _]
    simp only [hBlock, Fin.isValue, ↓reduceIte, one_ne_zero, zero_add]; by_cases hz : 0 ≤ z.ofLp 1
    · rw [charIndicator_of_mem (show coordBlockProj idxEquiv 1 z ∈ S₁ from hz),
        charIndicator_of_mem (show z ∈ S₂ from hz)]
    · rw [charIndicator_of_notMem (show coordBlockProj idxEquiv 1 z ∉ S₁ from hz),
        charIndicator_of_notMem (show z ∉ S₂ from hz)]
  have hhBlockSeq_g0 : ∀ k ν, InGamma0 (hBlockSeq k ν) := fun k ν ↦ by
    by_cases hk : k = 0 <;> simp only [hBlockSeq, hk, ↓reduceIte]
    · simpa using inGamma0_coe_add_charIndicator (g := fun _ : EuclideanSpace ℝ (Fin (mBlock k)) ↦
        (ν : ℝ) + 1) continuous_const (convexOn_const _ convex_univ) (mem_univ 0)
        isClosed_univ convex_univ
    · exact inGamma0_coe_add_charIndicator
        ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).max continuous_const)
        (by simpa [g₂] using hconv_max 0 (-(((ν : ℝ) + 1) ^ 2)) 0 (-((ν : ℝ) + 1)))
        (hHalf 0).1 (hHalf 0).2.left (hHalf 0).2.right
  have hhBlock_g0 : ∀ k, InGamma0 (hBlock k) := fun k ↦ by
    by_cases hk : k = 0 <;> simp only [hBlock, hk, ↓reduceIte]
    · simpa using inGamma0_coe_add_charIndicator (g := fun _ : EuclideanSpace ℝ (Fin (mBlock k)) ↦
        (0 : ℝ)) continuous_const (convexOn_const _ convex_univ) (mem_univ 0)
        isClosed_univ convex_univ
    · exact inGamma0_charIndicator_iff.2 ⟨⟨0, (hHalf 0).1⟩, (hHalf 0).2.left, (hHalf 0).2.right⟩
  have hhSeq_g0 : ∀ ν, InGamma0 (hSeq ν) := fun ν ↦ by
    let gSum : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ max (((ν : ℝ) + 1) - ((ν : ℝ) + 1) ^ 2 * z.ofLp 1) 0
    have hfun : hSeq ν = fun z ↦ (gSum z : EReal) + charIndicator S₂ z := funext fun z ↦ by
      rw [hhSeq_eq]; split_ifs with hz
      · rw [charIndicator_of_mem (show z ∈ S₂ from hz), add_zero]
      · rw [charIndicator_of_notMem (show z ∉ S₂ from hz),
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    rw [hfun]; exact inGamma0_coe_add_charIndicator
      ((continuous_const.sub (continuous_const.mul (PiLp.continuous_apply 2 _ 1))).max
        continuous_const)
      (by simpa [gSum, sub_eq_add_neg, add_comm, neg_mul] using
        hconv_max 1 (-(((ν : ℝ) + 1) ^ 2)) ((ν : ℝ) + 1) 0)
      (hHalf 1).1 (hHalf 1).2.left (hHalf 1).2.right
  have hh_g0 : InGamma0 h :=
    hh_eq ▸ inGamma0_charIndicator_iff.2 ⟨⟨0, (hHalf 1).1⟩, (hHalf 1).2.left, (hHalf 1).2.right⟩
  have hh_gamma : TauCeti.TendstoGamma hSeq h := ⟨fun z u hu ↦ by
    have hu1 := ((PiLp.continuous_apply 2 _ 1).tendsto z).comp hu; by_cases hz : 0 ≤ z.ofLp 1
    · rw [hh_eq, charIndicator_of_mem hz, ← liminf_const (f := (atTop : Filter ℕ)) (0 : EReal)]
      refine liminf_le_liminf (Eventually.of_forall fun ν ↦ ?_)
      rw [hhSeq_eq]; split_ifs <;> [exact EReal.coe_nonneg.2 (le_max_right _ 0); exact le_top]
    · have hev : ∀ᶠ ν in atTop, hSeq ν (u ν) = ⊤ :=
        (hu1.eventually (Iio_mem_nhds (lt_of_not_ge hz))).mono fun ν hν ↦ by
          rw [hhSeq_eq]; split_ifs with hge <;> [exact absurd hν (not_lt_of_ge hge); rfl]
      rw [hh_eq, charIndicator_of_notMem hz, Filter.liminf_congr hev,
        liminf_const (f := (atTop : Filter ℕ))], fun z ↦ by
    by_cases hz : 0 ≤ z.ofLp 1
    · have h0 : h z = 0 := by rw [hh_eq, charIndicator_of_mem hz]
      rcases eq_or_lt_of_le hz with hz_eq | hz_pos
      · let u : ℕ → EuclideanSpace ℝ (Fin 2) :=
          fun ν ↦ WithLp.toLp 2 ![z.ofLp 0, (((ν : ℝ) + 1))⁻¹]
        have hu_lim : Tendsto u atTop (𝓝 z) :=
          ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).tendsto z.ofLp).comp
            (tendsto_pi_nhds.2 fun i ↦ by fin_cases i <;> [exact tendsto_const_nhds;
              simpa [← hz_eq] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)])
        have hu_val : ∀ ν, hSeq ν (u ν) = 0 := fun ν ↦ by
          have hnn : 0 ≤ (u ν).ofLp 1 := inv_nonneg.2 (by positivity)
          have hc : ((ν : ℝ) + 1) - ((ν : ℝ) + 1) ^ 2 * (((ν : ℝ) + 1))⁻¹ = 0 := by field_simp; ring
          rw [hhSeq_eq]; split_ifs; simp [u, hc]
        exact ⟨u, hu_lim, by simp [hu_val, h0]⟩
      · obtain ⟨N, hN⟩ := exists_nat_gt ((z.ofLp 1)⁻¹)
        have hev : ∀ᶠ ν in atTop, hSeq ν z = 0 := (eventually_ge_atTop N).mono fun ν hν ↦ by
          have hprod : 1 ≤ ((ν : ℝ) + 1) * z.ofLp 1 := (div_le_iff₀ hz_pos).1
            (by simpa [one_div] using hN.le.trans ((Nat.cast_le.2 hν).trans (by linarith)))
          rw [hhSeq_eq]; split_ifs; simp [max_eq_right (show
            ((ν : ℝ) + 1) - ((ν : ℝ) + 1) ^ 2 * z.ofLp 1 ≤ 0 by
              nlinarith [show (0 : ℝ) ≤ (ν : ℝ) + 1 by positivity])]
        exact ⟨fun _ ↦ z, tendsto_const_nhds,
          by rw [h0, Filter.limsup_congr hev, limsup_const (f := (atTop : Filter ℕ))]⟩
    · exact ⟨fun _ ↦ z, tendsto_const_nhds,
        by rw [hh_eq, charIndicator_of_notMem hz]; exact le_top⟩⟩
  have hbdry_1 : ∀ z₁ ∈ relDomBdry {w : EuclideanSpace ℝ (Fin 1) | hBlock 1 w < ⊤},
      Tendsto (fun ν ↦ hBlockSeq 1 ν z₁) atTop (𝓝 (hBlock 1 z₁)) := fun z₁ ⟨hz₁_lt, hz₁_nint⟩ ↦ by
    have hh1 : ∀ w, hBlock 1 w = charIndicator S₁ w := fun _ ↦ rfl
    have hz₁_nn : 0 ≤ z₁.ofLp 0 := by
      by_contra hlt; rw [mem_ofPred_eq, hh1, charIndicator_of_notMem (show z₁ ∉ S₁ from hlt)]
        at hz₁_lt; exact not_top_lt hz₁_lt
    have hz₁_zero : z₁.ofLp 0 = 0 := (eq_or_lt_of_le hz₁_nn).elim Eq.symm fun hpos ↦ False.elim <|
      hz₁_nint (mem_interior.2 ⟨{w | 0 < w.ofLp 0}, fun w (hw : 0 < w.ofLp 0) ↦ by
        rw [mem_ofPred_eq, hh1, charIndicator_of_mem (show w ∈ S₁ from hw.le)]
        exact EReal.coe_lt_top 0, isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0), hpos⟩)
    rw [hh1, charIndicator_of_mem (show z₁ ∈ S₁ from hz₁_nn)]
    refine tendsto_const_nhds.congr fun ν ↦ (Eq.symm ?_)
    change (g₂ ν z₁ : EReal) + charIndicator S₁ z₁ = 0
    rw [charIndicator_of_mem (show z₁ ∈ S₁ from hz₁_nn), add_zero]
    simp only [g₂, hz₁_zero, mul_zero, EReal.coe_eq_zero, max_eq_left_iff]
    linarith [(Nat.cast_nonneg ν : (0 : ℝ) ≤ ν)]
  have hcomp_seq : ∀ ν x, compositeObj (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) (hSeq ν)
      (fun _ ↦ 0) x = (((ν : ℝ) + 1 : ℝ) : EReal) := fun ν x ↦ by
    rw [compositeObj_of_mem (mem_univ x), hhSeq_eq]
    simp [max_eq_left (show (0 : ℝ) ≤ (ν : ℝ) + 1 by positivity)]
  have hcomp_lim : ∀ x, compositeObj (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) h (fun _ ↦ 0) x =
      0 := fun x ↦ by rw [compositeObj_of_mem (mem_univ x), hh_eq]; exact
        charIndicator_of_mem (hHalf 1).1
  have hnot_gamma : ¬ TauCeti.TendstoGamma
      (fun ν ↦ compositeObj (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) (hSeq ν) (fun _ ↦ 0))
      (compositeObj Set.univ h (fun _ ↦ 0)) := fun hG ↦ by
    obtain ⟨u, -, hsup⟩ := hG.exists_tendsto_limsup_le 0; rw [hcomp_lim 0] at hsup
    refine not_lt_of_ge ((?_ : (1 : EReal) ≤ _).trans hsup) zero_lt_one
    rw [← limsup_const (f := (atTop : Filter ℕ)) (1 : EReal)]
    refine limsup_le_limsup (Eventually.of_forall fun ν ↦ ?_)
    rw [hcomp_seq ν (u ν), ← EReal.coe_one, EReal.coe_le_coe_iff]
    linarith [(Nat.cast_nonneg ν : (0 : ℝ) ≤ ν)]
  refine ⟨mBlock, idxEquiv, fun _ ↦ Set.univ, Set.univ, hSeq, h, fun _ _ ↦ 0, fun _ ↦ 0,
    fun _ _ _ ↦ 0, fun _ _ ↦ 0, hBlockSeq, hBlock, rfl, rfl,
    fun ν ↦ ⟨univ_nonempty, isClosed_univ, hhSeq_g0 ν, LocallyLipschitz.const 0⟩,
    ⟨univ_nonempty, isClosed_univ, hh_g0, LocallyLipschitz.const 0⟩, hh_gamma,
    isClosed_univ.tendstoPK_const, fun _ ↦ convex_univ, convex_univ,
    fun _ ↦ isCoordSubdiffStable_of_eq (fun y _ ↦ locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      (LocallyLipschitz.const (0 : ℝ)) y) fun _ ↦ rfl,
    fun _ _ ↦ LocallyLipschitz.const 0, fun _ ↦ LocallyLipschitz.const 0, hhBlockSeq_g0, hhBlock_g0,
    fun _ _ _ ↦ by ext j; simp, fun _ _ ↦ by ext j; simp, fun _ _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ Subset.rfl, (fun k ↦ by
      fin_cases k; exacts [.inl fun _ ↦ EReal.zero_ne_top, .inr ⟨hbdry_1, fun _ _ _ ↦ rfl⟩]),
    hcomp_seq, hcomp_lim, hnot_gamma, fun hw ↦ hnot_gamma hw.1⟩

/-- Lower-limit coordinate subdifferential stability: relaxes value convergence in
`IsCoordSubdiffStable` to `(f x : EReal) ≤ liminf (fSeq ν (xSeq ν) : EReal)`. -/
def IsCoordLowerSubdiffStable {n : ℕ} (XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (X : Set (EuclideanSpace ℝ (Fin n))) (fSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ X, ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin n), (∀ ν, xSeq ν ∈ XSeq ν) →
    Tendsto xSeq atTop (𝓝 x) → ∀ vSeq : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ ν, vSeq ν ∈ innerLimitingSubdiff (fun y ↦ (fSeq ν y : EReal)) (xSeq ν)) →
      (f x : EReal) ≤ liminf (fun ν ↦ (fSeq ν (xSeq ν) : EReal)) atTop ∧
      Bornology.IsBounded (Set.range vSeq) ∧ ∀ (φ : ℕ → ℕ) (vBar : EuclideanSpace ℝ (Fin n)),
        StrictMono φ → Tendsto (fun k ↦ vSeq (φ k)) atTop (𝓝 vBar) →
        vBar ∈ convexHull ℝ (innerLimitingSubdiff (fun y ↦ (f y : EReal)) x)

@[simp, grind =] theorem isCoordLowerSubdiffStable_iff {n : ℕ}
    {XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))} {X : Set (EuclideanSpace ℝ (Fin n))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsCoordLowerSubdiffStable XSeq X fSeq f ↔ ∀ x ∈ X, ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ ν, xSeq ν ∈ XSeq ν) → Tendsto xSeq atTop (𝓝 x) → ∀ vSeq : ℕ → EuclideanSpace ℝ (Fin n),
        (∀ ν, vSeq ν ∈ innerLimitingSubdiff (fun y ↦ (fSeq ν y : EReal)) (xSeq ν)) →
        (f x : EReal) ≤ liminf (fun ν ↦ (fSeq ν (xSeq ν) : EReal)) atTop ∧
        Bornology.IsBounded (Set.range vSeq) ∧ ∀ (φ : ℕ → ℕ) (vBar : EuclideanSpace ℝ (Fin n)),
          StrictMono φ → Tendsto (fun k ↦ vSeq (φ k)) atTop (𝓝 vBar) →
          vBar ∈ convexHull ℝ (innerLimitingSubdiff (fun y ↦ (f y : EReal)) x) := by rfl

/-- Definitional unfolding of `IsCoordLowerSubdiffStable`. -/
theorem isCoordLowerSubdiffStable_def {n : ℕ} (XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (X : Set (EuclideanSpace ℝ (Fin n))) (fSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsCoordLowerSubdiffStable XSeq X fSeq f = (∀ x ∈ X, ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ ν, xSeq ν ∈ XSeq ν) → Tendsto xSeq atTop (𝓝 x) → ∀ vSeq : ℕ → EuclideanSpace ℝ (Fin n),
        (∀ ν, vSeq ν ∈ innerLimitingSubdiff (fun y ↦ (fSeq ν y : EReal)) (xSeq ν)) →
        (f x : EReal) ≤ liminf (fun ν ↦ (fSeq ν (xSeq ν) : EReal)) atTop ∧
        Bornology.IsBounded (Set.range vSeq) ∧ ∀ (φ : ℕ → ℕ) (vBar : EuclideanSpace ℝ (Fin n)),
          StrictMono φ → Tendsto (fun k ↦ vSeq (φ k)) atTop (𝓝 vBar) →
          vBar ∈ convexHull ℝ (innerLimitingSubdiff (fun y ↦ (f y : EReal)) x)) := by rfl

/-- Refinement 4 upgrade: when `XSeq ν = X`, `f` is continuous on `X`, and `fSeq ν ≤ f` on `X`,
`IsCoordLowerSubdiffStable` implies `IsCoordSubdiffStable`. -/
theorem IsCoordLowerSubdiffStable.isCoordSubdiffStable_of_eq_set_of_le {n : ℕ}
    {XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))} {X : Set (EuclideanSpace ℝ (Fin n))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsCoordLowerSubdiffStable XSeq X fSeq f) (hXEq : ∀ ν, XSeq ν = X)
    (hf_cont : ContinuousOn f X) (hf_le : ∀ ν, ∀ y ∈ X, fSeq ν y ≤ f y) :
    IsCoordSubdiffStable XSeq X fSeq f := by
  rw [isCoordSubdiffStable_iff]; intro x hx xSeq hxSeq hx_lim vSeq hv
  obtain ⟨hliminf, hbdd, hcl⟩ := h x hx xSeq hxSeq hx_lim vSeq hv
  have hxX : ∀ ν, xSeq ν ∈ X := fun ν ↦ hXEq ν ▸ hxSeq ν
  have hf_lim : Tendsto (fun ν ↦ (f (xSeq ν) : EReal)) atTop (𝓝 (f x : EReal)) :=
    EReal.tendsto_coe.2 ((hf_cont x hx).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hx_lim, Eventually.of_forall hxX⟩))
  have hlimsup : limsup (fun ν ↦ (fSeq ν (xSeq ν) : EReal)) atTop ≤ (f x : EReal) :=
    (limsup_le_limsup (Eventually.of_forall fun ν ↦
      EReal.coe_le_coe_iff.2 (hf_le ν (xSeq ν) (hxX ν)))).trans_eq hf_lim.limsup_eq
  exact ⟨EReal.tendsto_coe.1 (tendsto_of_le_liminf_of_limsup_le hliminf hlimsup), hbdd, hcl⟩

/-- Refinement 6: for `C¹` smooth coordinates `fSeq ν` and `f`, `IsCoordSubdiffStable` is
equivalent to continuous convergence of values and gradients along `xSeq ν ∈ XSeq ν → x ∈ X`. -/
theorem isCoordSubdiffStable_iff_tendsto_and_tendsto_gradient_of_contDiff {n : ℕ}
    {XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))} {X : Set (EuclideanSpace ℝ (Fin n))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfSeq : ∀ ν, ContDiff ℝ 1 (fSeq ν)) (hf : ContDiff ℝ 1 f) :
    IsCoordSubdiffStable XSeq X fSeq f ↔ ∀ x ∈ X, ∀ xSeq : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ ν, xSeq ν ∈ XSeq ν) → Tendsto xSeq atTop (𝓝 x) →
      Tendsto (fun ν ↦ fSeq ν (xSeq ν)) atTop (𝓝 (f x)) ∧
      Tendsto (fun ν ↦ gradient (fSeq ν) (xSeq ν)) atTop (𝓝 (gradient f x)) := by
  rw [isCoordSubdiffStable_iff]
  have hsub_seq : ∀ ν y, innerLimitingSubdiff (fun z ↦ (fSeq ν z : EReal)) y =
      {gradient (fSeq ν) y} :=
    fun ν y ↦ innerLimitingSubdiff_coe_eq_singleton_gradient_of_contDiffAt (hfSeq ν).contDiffAt
  have hsub_lim : ∀ y, innerLimitingSubdiff (fun z ↦ (f z : EReal)) y = {gradient f y} :=
    fun y ↦ innerLimitingSubdiff_coe_eq_singleton_gradient_of_contDiffAt hf.contDiffAt
  refine ⟨fun h x hx xSeq hxSeq hx_lim ↦ ?_, fun h x hx xSeq hxSeq hx_lim vSeq hv ↦ ?_⟩
  · obtain ⟨hval, hbdd, hcl⟩ := h x hx xSeq hxSeq hx_lim
      (fun ν ↦ gradient (fSeq ν) (xSeq ν)) (fun ν ↦ by rw [hsub_seq]; rfl)
    refine ⟨hval, ?_⟩; by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    obtain ⟨φ, hφ, hφ_dist⟩ := extraction_of_frequently_atTop (frequently_atTop.2 hfreq)
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    obtain ⟨vBar, -, ψ, hψ, hv_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).tendsto_subseq fun k ↦ hR ⟨φ k, rfl⟩
    have hv_eq : vBar = gradient f x := by
      have hm := hcl (φ ∘ ψ) vBar (hφ.comp hψ) hv_lim
      rwa [hsub_lim, convexHull_singleton, mem_singleton_iff] at hm
    subst hv_eq; obtain ⟨j, hj⟩ := (hv_lim.eventually (Metric.ball_mem_nhds _ hε)).exists
    exact (Metric.mem_ball.1 hj).not_ge (hφ_dist (ψ j))
  · obtain ⟨hval, hgrad⟩ := h x hx xSeq hxSeq hx_lim
    have hv_lim : Tendsto vSeq atTop (𝓝 (gradient f x)) := hgrad.congr fun ν ↦ by
      have hm := hv ν; rw [hsub_seq, mem_singleton_iff] at hm; exact hm.symm
    refine ⟨hval, Metric.isBounded_range_of_tendsto vSeq hv_lim, fun φ vBar hφ hsub ↦ ?_⟩
    rw [hsub_lim, convexHull_singleton, mem_singleton_iff]
    exact tendsto_nhds_unique hsub (hv_lim.comp hφ.tendsto_atTop)

end SeparableAndCoordRefinements
section ConsistencyRefinements
private lemma tendstoPK_of_eq_set {α : Type*} [TopologicalSpace α] {XSeq : ℕ → Set α}
    {X : Set α} (hX_cl : IsClosed X) (hXEq : ∀ ν, XSeq ν = X) :
    TopologicalSpace.TendstoPK XSeq X := funext hXEq ▸ hX_cl.tendstoPK_const
variable {n m : ℕ} {XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))}
  {X : Set (EuclideanSpace ℝ (Fin n))} {hSeq : ℕ → EuclideanSpace ℝ (Fin m) → EReal}
  {h : EuclideanSpace ℝ (Fin m) → EReal}
  {FSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- Sufficient condition branches `(a)`–`(e)` ensuring composite objective epi-convergence:
`realValued`, `relDomBdry`, `mono`, `interiorApprox`, and `separable`. -/
inductive CompositeEpiCond (XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (hSeq : ℕ → EuclideanSpace ℝ (Fin m) → EReal)
    (FSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin n))) (h : EuclideanSpace ℝ (Fin m) → EReal)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop where
  | realValued (hh_fin : ∀ z, h z ≠ ⊤)
  | relDomBdry (hBdry : ∀ z ∈ relDomBdry {z | h z < ⊤}, Tendsto (fun ν ↦ hSeq ν z) atTop (𝓝 (h z)))
      (hFEq : ∀ ν, ∀ x ∈ X, FSeq ν x = F x) (hXSub : ∀ ν, X ⊆ XSeq ν)
  | mono (hMono : ∀ ν (z z' : EuclideanSpace ℝ (Fin m)),
        (∀ i, z.ofLp i ≤ z'.ofLp i) → hSeq ν z ≤ hSeq ν z')
      (hhLe : ∀ ν z, hSeq ν z ≤ h z) (hXSub : ∀ ν, X ⊆ XSeq ν)
      (hFLe : ∀ ν, ∀ x ∈ X, ∀ i, (FSeq ν x).ofLp i ≤ (F x).ofLp i)
  | interiorApprox (hContOn : ContinuousOn h {z | h z < ⊤}) (hXSub : ∀ ν, X ⊆ XSeq ν)
      (hIntApprox : ∀ x ∈ X, F x ∈ relDomBdry {z | h z < ⊤} →
        ∃ u : ℕ → EuclideanSpace ℝ (Fin n), (∀ k, u k ∈ X) ∧ Tendsto u atTop (𝓝 x) ∧
          ∀ k, F (u k) ∈ interior {z | h z < ⊤})
  | separable {r : ℕ} {mBlock : Fin r → ℕ} (idxEquiv : Fin m ≃ Σ k : Fin r, Fin (mBlock k))
      {FBlockSeq : (k : Fin r) → ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (mBlock k))}
      {FBlock : (k : Fin r) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (mBlock k))}
      {hBlockSeq : (k : Fin r) → ℕ → EuclideanSpace ℝ (Fin (mBlock k)) → EReal}
      {hBlock : (k : Fin r) → EuclideanSpace ℝ (Fin (mBlock k)) → EReal}
      (hhBlockSeq : ∀ k ν, InGamma0 (hBlockSeq k ν)) (hhBlock : ∀ k, InGamma0 (hBlock k))
      (hhBlockGamma : ∀ k, TauCeti.TendstoGamma (hBlockSeq k) (hBlock k))
      (hFSeq_decomp : ∀ ν k x, coordBlockProj idxEquiv k (FSeq ν x) = FBlockSeq k ν x)
      (hF_decomp : ∀ k x, coordBlockProj idxEquiv k (F x) = FBlock k x)
      (hhSeq_decomp : ∀ ν z, hSeq ν z = ∑ k : Fin r, hBlockSeq k ν (coordBlockProj idxEquiv k z))
      (hh_decomp : ∀ z, h z = ∑ k : Fin r, hBlock k (coordBlockProj idxEquiv k z))
      (hXSub : ∀ ν, X ⊆ XSeq ν)
      (hBlockCond : ∀ k : Fin r, (∀ z_k, hBlock k z_k ≠ ⊤) ∨
        ((∀ z_k ∈ relDomBdry {w | hBlock k w < ⊤},
          Tendsto (fun ν ↦ hBlockSeq k ν z_k) atTop (𝓝 (hBlock k z_k))) ∧
          (∀ ν, ∀ x ∈ X, FBlockSeq k ν x = FBlock k x)))

/-- Unified composite objective epi-convergence under any branch of `CompositeEpiCond`. -/
theorem CompositeEpiCond.tendstoGamma_compositeObj (hCond : CompositeEpiCond XSeq hSeq FSeq X h F)
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) (hp : IsCompositeProblem X h F)
    (hh : TauCeti.TendstoGamma hSeq h) (hX : TopologicalSpace.TendstoPK XSeq X)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i)) :
    TauCeti.TendstoGamma (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν))
      (compositeObj X h F) := by
  rcases hCond with ⟨ha⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hc1, hc2, hc3, hc4⟩ | ⟨hd1, hd2, hd3⟩ |
    ⟨idxEquiv, he1, he2, he3, he4, he5, he6, he7, he8, he9⟩
  · exact tendstoGamma_compositeObj_of_ne_top hpSeq hp hh hX hF ha
  · exact tendstoGamma_compositeObj_of_tendsto_relDomBdry hpSeq hp hh hX hF hb1 hb2 hb3
  · exact tendstoGamma_compositeObj_of_mono hpSeq hp hh hX hF hc1 hc2 hc3 hc4
  · exact tendstoGamma_compositeObj_of_relDomBdry_approx_interior hpSeq hp hh hX hF hd1 hd2 hd3
  · exact tendstoGamma_compositeObj_of_separable idxEquiv hpSeq hp hh hX hF he1 he2 he3 he4 he5
      he6 he7 he8 he9

/-- Refinement 1: when `XSeq ν = X` for all `ν`, each of `(a)`–`(e)` yields weak consistency. -/
theorem isWeaklyConsistentApprox_of_eq_set
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) (hp : IsCompositeProblem X h F)
    (hh : TauCeti.TendstoGamma hSeq h) (hXEq : ∀ ν, XSeq ν = X)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i))
    (hCond : CompositeEpiCond XSeq hSeq FSeq X h F) :
    IsWeaklyConsistentApprox (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν))
      (fun ν ↦ compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν))
      (compositeObj X h F) (compositeOptMap X h F) :=
  ⟨hCond.tendstoGamma_compositeObj hpSeq hp hh (tendstoPK_of_eq_set hp.isClosed hXEq) hF,
    seqSetLimsup_graph_compositeOptMap_subset hpSeq hp hh (tendstoPK_of_eq_set hp.isClosed hXEq) hF
      (.inr hXEq)⟩

/-- Refinement 4: under `XSeq ν = X` and `(c)`, `IsCoordLowerSubdiffStable` yields consistency. -/
theorem isWeaklyConsistentApprox_of_mono_of_eq_set_of_isCoordLowerSubdiffStable
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) (hp : IsCompositeProblem X h F)
    (hh : TauCeti.TendstoGamma hSeq h) (hXEq : ∀ ν, XSeq ν = X)
    (hFLow : ∀ i : Fin m, IsCoordLowerSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i))
    (hMono : ∀ ν (z z' : EuclideanSpace ℝ (Fin m)),
      (∀ i, z.ofLp i ≤ z'.ofLp i) → hSeq ν z ≤ hSeq ν z')
    (hhLe : ∀ ν z, hSeq ν z ≤ h z) (hFLe : ∀ ν, ∀ x ∈ X, ∀ i, (FSeq ν x).ofLp i ≤ (F x).ofLp i) :
    IsWeaklyConsistentApprox (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν))
      (fun ν ↦ compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν))
      (compositeObj X h F) (compositeOptMap X h F) :=
  isWeaklyConsistentApprox_of_eq_set hpSeq hp hh hXEq (fun i ↦
    (hFLow i).isCoordSubdiffStable_of_eq_set_of_le hXEq
      (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp
        hp.locallyLipschitz.continuous).continuousOn) fun ν y hy ↦ hFLe ν y hy i)
    (.mono hMono hhLe (fun ν ↦ (hXEq ν).symm.subset) hFLe)

private lemma exists_tendsto_subdiff_shift
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) (hp : IsCompositeProblem X h F)
    (hh : TauCeti.TendstoGamma hSeq h) {yBar zBar vBar : EuclideanSpace ℝ (Fin m)}
    (hvBar : vBar + yBar ∈ innerLimitingSubdiff h zBar) :
    ∃ (zSeq vSeq : ℕ → EuclideanSpace ℝ (Fin m)), Tendsto zSeq atTop (𝓝 zBar) ∧
      Tendsto vSeq atTop (𝓝 vBar) ∧
      ∀ᶠ ν in atTop, vSeq ν + yBar ∈ innerLimitingSubdiff (hSeq ν) (zSeq ν) := by
  have hh_gr := hh.tendstoGraphical_innerLimitingSubdiff (fun ν ↦ (hpSeq ν).inGamma0) hp.inGamma0
  obtain ⟨zv, hzv_lim, hzv_ev⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.1
    (hh_gr.2 (show (zBar, vBar + yBar) ∈ setValuedGraph (innerLimitingSubdiff h) from hvBar))
  refine ⟨fun ν ↦ (zv ν).1, fun ν ↦ (zv ν).2 - yBar, (continuous_fst.tendsto _).comp hzv_lim, ?_,
    hzv_ev.mono fun ν hmem ↦ by simpa using hmem⟩
  simpa only [Function.comp_def, add_sub_cancel_right] using
    (((continuous_snd.tendsto _).comp hzv_lim).sub (tendsto_const_nhds (x := yBar)))

/-- Refinement 5 core: graphical convergence of `compositeOptMap` for fixed `X` and `F`. -/
theorem tendstoGraphical_compositeOptMap_of_eq_set_of_eq_map
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) (hp : IsCompositeProblem X h F)
    (hh : TauCeti.TendstoGamma hSeq h) (hXEq : ∀ ν, XSeq ν = X) (hFEq : ∀ ν, FSeq ν = F) :
    TendstoGraphical (fun ν ↦ compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν))
      (compositeOptMap X h F) := by
  refine ⟨seqSetLimsup_graph_compositeOptMap_subset hpSeq hp hh
    (tendstoPK_of_eq_set hp.isClosed hXEq) (fun i ↦ isCoordSubdiffStable_of_eq
      (fun y _ ↦ hp.isLocallyLipschitzAt_coord i y) fun ν ↦ by simp [hFEq ν]) (.inr hXEq), ?_⟩
  rintro ⟨⟨xBar, yBar, zBar⟩, ⟨uBar, vBar, wBar⟩⟩ ⟨huBar, hvBar, a, b, ha, hb, hwBar⟩
  dsimp only at huBar hvBar ha hb hwBar
  obtain ⟨zSeq, vSeq, hz_lim, hv_lim, hzv_ev⟩ := exists_tendsto_subdiff_shift hpSeq hp hh hvBar
  exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.2
    ⟨fun ν ↦ ((xBar, yBar, zSeq ν), (F xBar - zSeq ν, vSeq ν, wBar)),
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hz_lim)).prodMk_nhds
        ((huBar ▸ tendsto_const_nhds.sub hz_lim).prodMk_nhds
          (hv_lim.prodMk_nhds tendsto_const_nhds)),
      hzv_ev.mono fun ν hm ↦ ⟨by simp [hFEq ν], hm, a, b, fun i ↦ by simpa [hFEq ν] using ha i,
        by simpa [hXEq ν] using hb, hwBar⟩⟩

/-- Refinement 5: when `XSeq ν = X` and `FSeq ν = F`, `(a)`–`(e)` yield `IsConsistentApprox`. -/
theorem isConsistentApprox_of_eq_set_of_eq_map
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) (hp : IsCompositeProblem X h F)
    (hh : TauCeti.TendstoGamma hSeq h) (hXEq : ∀ ν, XSeq ν = X) (hFEq : ∀ ν, FSeq ν = F)
    (hCond : CompositeEpiCond XSeq hSeq FSeq X h F) :
    IsConsistentApprox (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν))
      (fun ν ↦ compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν))
      (compositeObj X h F) (compositeOptMap X h F) :=
  ⟨hCond.tendstoGamma_compositeObj hpSeq hp hh (tendstoPK_of_eq_set hp.isClosed hXEq) fun i ↦
      isCoordSubdiffStable_of_eq (fun y _ ↦ hp.isLocallyLipschitzAt_coord i y)
        fun ν ↦ by simp [hFEq ν],
    tendstoGraphical_compositeOptMap_of_eq_set_of_eq_map hpSeq hp hh hXEq hFEq⟩

/-- Refinement 7 core: graphical convergence of `compositeOptMap` for `C¹` smooth coordinates. -/
theorem tendstoGraphical_compositeOptMap_of_contDiff
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) (hp : IsCompositeProblem X h F)
    (hh : TauCeti.TendstoGamma hSeq h) (hX : TopologicalSpace.TendstoPK XSeq X)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i))
    (hXConvOrEq : ((∀ ν, Convex ℝ (XSeq ν)) ∧ Convex ℝ X) ∨ (∀ ν, XSeq ν = X))
    (hfSeq : ∀ ν (i : Fin m), ContDiff ℝ 1 (fun y ↦ (FSeq ν y).ofLp i))
    (hf : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ (F y).ofLp i)) :
    TendstoGraphical (fun ν ↦ compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν))
      (compositeOptMap X h F) := by
  refine ⟨seqSetLimsup_graph_compositeOptMap_subset hpSeq hp hh hX hF hXConvOrEq, ?_⟩
  rintro ⟨⟨xBar, yBar, zBar⟩, ⟨uBar, vBar, wBar⟩⟩ ⟨huBar, hvBar, a, b, ha, hb, hwBar⟩
  dsimp only at huBar hvBar ha hb hwBar; have hxBar : xBar ∈ X := by
    by_contra hnot; have hm := hb; rw [mem_innerLimitingSubdiff_iff,
      limitingSubdiff_eq_empty_of_eq_top (charIndicator_of_notMem hnot)] at hm; exact hm
  have ha_eq : ∀ i, a i = gradient (fun y ↦ (F y).ofLp i) xBar := fun i ↦ by
    have hm := ha i; rwa [innerLimitingSubdiff_coe_eq_singleton_gradient_of_contDiffAt
      (hf i).contDiffAt, convexHull_singleton, mem_singleton_iff] at hm
  obtain ⟨zSeq, vSeq, hz_lim, hv_lim, hzv_ev⟩ := exists_tendsto_subdiff_shift hpSeq hp hh hvBar
  have hxt : ∃ (xSeq tSeq : ℕ → EuclideanSpace ℝ (Fin n)), (∀ ν, xSeq ν ∈ XSeq ν) ∧
      Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto tSeq atTop (𝓝 b) ∧
      ∀ᶠ ν in atTop, tSeq ν ∈ innerLimitingSubdiff (charIndicator (XSeq ν)) (xSeq ν) := by
    classical
    rcases hXConvOrEq with ⟨hXSeq_conv, _⟩ | hXEq
    · obtain ⟨xt, hxt_lim, hxt_ev⟩ := TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.1
        ((hX.tendstoGraphical_innerLimitingSubdiff_charIndicator (fun ν ↦ (hpSeq ν).nonempty)
          (fun ν ↦ (hpSeq ν).isClosed) hXSeq_conv hp.nonempty).2
          (show (xBar, b) ∈ setValuedGraph (innerLimitingSubdiff (charIndicator X)) from hb))
      have hm_ev : ∀ᶠ ν in atTop, (xt ν).1 ∈ XSeq ν := hxt_ev.mono fun ν hm ↦ by
        by_contra hnot; replace hm : (xt ν).2 ∈ innerLimitingSubdiff _ (xt ν).1 := hm
        rw [mem_innerLimitingSubdiff_iff,
          limitingSubdiff_eq_empty_of_eq_top (charIndicator_of_notMem hnot)] at hm; exact hm
      let xSeq : ℕ → EuclideanSpace ℝ (Fin n) :=
        fun ν ↦ if (xt ν).1 ∈ XSeq ν then (xt ν).1 else (hpSeq ν).nonempty.some
      refine ⟨xSeq, fun ν ↦ (xt ν).2, fun ν ↦ ?_, (((continuous_fst.tendsto _).comp hxt_lim).congr'
        (hm_ev.mono fun ν hm ↦ by simp [xSeq, hm])), (continuous_snd.tendsto _).comp hxt_lim,
        (hxt_ev.and hm_ev).mono fun ν ⟨h1, h2⟩ ↦ by simpa [xSeq, h2] using h1⟩
      dsimp [xSeq]; split_ifs with hm <;> [exact hm; exact (hpSeq ν).nonempty.some_mem]
    · exact ⟨fun _ ↦ xBar, fun _ ↦ b, fun ν ↦ (hXEq ν).symm ▸ hxBar, tendsto_const_nhds,
        tendsto_const_nhds, Eventually.of_forall fun ν ↦ by simpa [hXEq ν] using hb⟩
  obtain ⟨xSeq, tSeq, hxSeq, hx_lim, ht_lim, ht_ev⟩ := hxt
  have hF_lim := tendsto_innerMap_of_isCoordSubdiffStable hpSeq hF hxBar hxSeq hx_lim
  have hg_lim : ∀ i : Fin m, Tendsto (fun ν ↦ gradient (fun y ↦ (FSeq ν y).ofLp i) (xSeq ν))
      atTop (𝓝 (a i)) := fun i ↦ ha_eq i ▸
    ((isCoordSubdiffStable_iff_tendsto_and_tendsto_gradient_of_contDiff
      (fun ν ↦ hfSeq ν i) (hf i)).1 (hF i) xBar hxBar xSeq hxSeq hx_lim).2
  let wSeq : ℕ → EuclideanSpace ℝ (Fin n) := fun ν ↦
    ∑ i : Fin m, yBar.ofLp i • gradient (fun y ↦ (FSeq ν y).ofLp i) (xSeq ν) + tSeq ν
  have hw_lim : Tendsto wSeq atTop (𝓝 wBar) := hwBar ▸
    ((tendsto_finsetSum Finset.univ fun i _ ↦ (hg_lim i).const_smul (yBar.ofLp i)).add ht_lim)
  exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.2
    ⟨fun ν ↦ ((xSeq ν, yBar, zSeq ν), (FSeq ν (xSeq ν) - zSeq ν, vSeq ν, wSeq ν)),
      (hx_lim.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hz_lim)).prodMk_nhds
        ((huBar ▸ hF_lim.sub hz_lim).prodMk_nhds (hv_lim.prodMk_nhds hw_lim)),
      (hzv_ev.and ht_ev).mono fun ν ⟨h1, h2⟩ ↦ ⟨rfl, h1,
        fun i ↦ gradient (fun y ↦ (FSeq ν y).ofLp i) (xSeq ν), tSeq ν, fun i ↦ subset_convexHull ℝ _
          (by rw [innerLimitingSubdiff_coe_eq_singleton_gradient_of_contDiffAt
                (hfSeq ν i).contDiffAt]; rfl), h2, rfl⟩⟩

/-- Refinement 7: for `C¹` coordinates under convex `XSeq, X`, `(a)`–`(e)` yield consistency. -/
theorem isConsistentApprox_of_contDiff
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) (hp : IsCompositeProblem X h F)
    (hh : TauCeti.TendstoGamma hSeq h) (hX : TopologicalSpace.TendstoPK XSeq X)
    (hXSeq_conv : ∀ ν, Convex ℝ (XSeq ν)) (hX_conv : Convex ℝ X)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i))
    (hfSeq : ∀ ν (i : Fin m), ContDiff ℝ 1 (fun y ↦ (FSeq ν y).ofLp i))
    (hf : ∀ i : Fin m, ContDiff ℝ 1 (fun y ↦ (F y).ofLp i))
    (hCond : CompositeEpiCond XSeq hSeq FSeq X h F) :
    IsConsistentApprox (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν))
      (fun ν ↦ compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν))
      (compositeObj X h F) (compositeOptMap X h F) :=
  ⟨hCond.tendstoGamma_compositeObj hpSeq hp hh hX hF, tendstoGraphical_compositeOptMap_of_contDiff
    hpSeq hp hh hX hF (.inl ⟨hXSeq_conv, hX_conv⟩) hfSeq hf⟩

private lemma seqSetLimsup_sublevel_and_approxSolSet_subset_aux
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) (hp : IsCompositeProblem X h F)
    (hh : TauCeti.TendstoGamma hSeq h) (hX : TopologicalSpace.TendstoPK XSeq X)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i))
    (hXConvOrEq : ((∀ ν, Convex ℝ (XSeq ν)) ∧ Convex ℝ X) ∨ (∀ ν, XSeq ν = X))
    (α : EReal) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    TopologicalSpace.seqSetLimsup (fun ν ↦ {x | compositeObj (XSeq ν) (hSeq ν) (FSeq ν) x ≤ α}) ⊆
        {x | compositeObj X h F x ≤ α} ∧ TopologicalSpace.seqSetLimsup
        (fun ν ↦ approxSolSet (compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν)) (δ ν)) ⊆
        {p | 0 ∈ compositeOptMap X h F p} := by
  have h0 : LowerSemicontinuous fun _ : Unit ↦ (0 : EReal) := lowerSemicontinuous_const
  refine ⟨fun x hx ↦ ?_, IsWeaklyConsistentApprox.seqSetLimsup_approxSolSet_subset
    ⟨h0.tendstoGamma_const, seqSetLimsup_graph_compositeOptMap_subset hpSeq hp hh hX hF hXConvOrEq⟩
    hδ⟩
  obtain ⟨φ, u, hφ, hu_lim, hu_le⟩ := TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.1 hx
  exact (compositeObj_le_liminf (fun k ↦ hpSeq (φ k)) (hh.comp hφ.tendsto_atTop) (hX.comp hφ)
    (fun i ↦ (hF i).comp hX (fun ν ↦ (hpSeq ν).nonempty)
      (fun ν y ↦ (hpSeq ν).isLocallyLipschitzAt_coord i y) hφ) hu_lim).trans
    ((liminf_le_liminf (Eventually.of_forall hu_le)).trans_eq
      (liminf_const (f := (atTop : Filter ℕ)) α))

/-- Outer sublevel and `δ ν`-solution inclusions without `(a)`–`(e)` under convex `XSeq` and `X`. -/
theorem seqSetLimsup_sublevel_and_approxSolSet_subset_of_convex
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) (hp : IsCompositeProblem X h F)
    (hh : TauCeti.TendstoGamma hSeq h) (hX : TopologicalSpace.TendstoPK XSeq X)
    (hXSeq_conv : ∀ ν, Convex ℝ (XSeq ν)) (hX_conv : Convex ℝ X)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i))
    (α : EReal) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    TopologicalSpace.seqSetLimsup (fun ν ↦ {x | compositeObj (XSeq ν) (hSeq ν) (FSeq ν) x ≤ α}) ⊆
        {x | compositeObj X h F x ≤ α} ∧ TopologicalSpace.seqSetLimsup
        (fun ν ↦ approxSolSet (compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν)) (δ ν)) ⊆
        {p | 0 ∈ compositeOptMap X h F p} :=
  seqSetLimsup_sublevel_and_approxSolSet_subset_aux hpSeq hp hh hX hF
    (.inl ⟨hXSeq_conv, hX_conv⟩) α hδ

/-- Outer sublevel and `δ ν`-solution inclusions without `(a)`–`(e)` when `XSeq ν = X`. -/
theorem seqSetLimsup_sublevel_and_approxSolSet_subset_of_eq_set
    (hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) (hp : IsCompositeProblem X h F)
    (hh : TauCeti.TendstoGamma hSeq h) (hXEq : ∀ ν, XSeq ν = X)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i))
    (α : EReal) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    TopologicalSpace.seqSetLimsup (fun ν ↦ {x | compositeObj (XSeq ν) (hSeq ν) (FSeq ν) x ≤ α}) ⊆
        {x | compositeObj X h F x ≤ α} ∧ TopologicalSpace.seqSetLimsup
        (fun ν ↦ approxSolSet (compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν)) (δ ν)) ⊆
        {p | 0 ∈ compositeOptMap X h F p} :=
  seqSetLimsup_sublevel_and_approxSolSet_subset_aux hpSeq hp hh
    (tendstoPK_of_eq_set hp.isClosed hXEq) hF (.inr hXEq) α hδ

/-- Non-degenerate intended-domain instantiation (`n ≥ 1`, `m ≥ 1`): nonconstant `C¹` convex inner
mappings `FSeq ν x = x_0 • u_0 + (1 / (ν + 1)) • u_0 ≠ F x` with `halfNormSq` yield consistency. -/
theorem exists_nontrivial_composite_consistentApprox (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ (XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))) (X : Set (EuclideanSpace ℝ (Fin n)))
      (hSeq : ℕ → EuclideanSpace ℝ (Fin m) → EReal) (h : EuclideanSpace ℝ (Fin m) → EReal)
      (FSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x₀ x₁ : EuclideanSpace ℝ (Fin n)),
      (∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (FSeq ν)) ∧ IsCompositeProblem X h F ∧
      F x₀ ≠ F x₁ ∧ (∀ ν, FSeq ν ≠ F) ∧
      IsConsistentApprox (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (FSeq ν))
        (fun ν ↦ compositeOptMap (XSeq ν) (hSeq ν) (FSeq ν))
        (compositeObj X h F) (compositeOptMap X h F) := by
  let i₀ : Fin n := ⟨0, hn⟩; let j₀ : Fin m := ⟨0, hm⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  let u₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j₀ 1
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) := (innerSL ℝ e₀).smulRight u₀
  let FSeq : ℕ → _ → _ := fun ν x ↦ L x + (1 / ((ν : ℝ) + 1)) • u₀
  let Lj : Fin m → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun j ↦ u₀.ofLp j • innerSL ℝ e₀
  have hLj : ∀ (j : Fin m) x, (L x).ofLp j = Lj j x := fun _ _ ↦ mul_comm _ _
  have hf_cd : ∀ j, ContDiff ℝ 1 (fun x ↦ (L x).ofLp j) := fun j ↦ funext (hLj j) ▸ (Lj j).contDiff
  have hfSeq_cd : ∀ ν (j : Fin m), ContDiff ℝ 1 (fun x ↦ (FSeq ν x).ofLp j) := fun ν j ↦
    (show (fun x ↦ (FSeq ν x).ofLp j) = fun x ↦ (L x).ofLp j + 1 / ((ν : ℝ) + 1) * u₀.ofLp j
      from rfl) ▸ (hf_cd j).add contDiff_const
  have hF_st : ∀ j : Fin m, IsCoordSubdiffStable (fun _ ↦ Set.univ) Set.univ
      (fun ν y ↦ (FSeq ν y).ofLp j) (fun y ↦ (L y).ofLp j) := fun j ↦ by
    refine isCoordSubdiffStable_of_convexOn_of_tendstoGamma
      (fun ν ↦ (funext fun x ↦ congrArg (· + 1 / ((ν : ℝ) + 1) * u₀.ofLp j) (hLj j x)).symm ▸
        ((Lj j).toLinearMap.convexOn convex_univ).add_const _)
      ((funext (hLj j)).symm ▸ (Lj j).toLinearMap.convexOn convex_univ) ?_
    have h0 : TauCeti.TendstoGamma (fun _ (_ : EuclideanSpace ℝ (Fin n)) ↦ (0 : EReal))
        (fun _ ↦ 0) := lowerSemicontinuous_const.tendstoGamma_const
    simpa only [zero_add] using h0.add_tendsto fun x u hu ↦ by
      simpa only [Function.comp_def, FSeq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_mul,
        add_zero] using (((hf_cd j).continuous.tendsto x).comp hu).add
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (u₀.ofLp j))
  have hpSeq : ∀ ν, IsCompositeProblem Set.univ halfNormSq (FSeq ν) := fun ν ↦ ⟨univ_nonempty,
    isClosed_univ, inGamma0_halfNormSq, L.lipschitzWith.locallyLipschitz.add (.const _)⟩
  have hp : IsCompositeProblem Set.univ halfNormSq L :=
    ⟨univ_nonempty, isClosed_univ, inGamma0_halfNormSq, L.lipschitzWith.locallyLipschitz⟩
  refine ⟨fun _ ↦ Set.univ, Set.univ, fun _ ↦ halfNormSq, halfNormSq, FSeq, L, 0, e₀, hpSeq, hp,
    fun heq ↦ ?_, fun ν heq ↦ ?_, isConsistentApprox_of_contDiff hpSeq hp
      inGamma0_halfNormSq.lowerSemicontinuous.tendstoGamma_const isClosed_univ.tendstoPK_const
      (fun _ ↦ convex_univ) convex_univ hF_st hfSeq_cd hf_cd (.realValued halfNormSq_ne_top)⟩
  · have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp j₀) heq; simp [L, e₀, u₀] at h1
  · have h1 := congrArg (fun G : _ → EuclideanSpace ℝ (Fin m) ↦ (G 0).ofLp j₀) heq
    simp [FSeq, L, u₀] at h1; linarith [(Nat.cast_nonneg ν : (0 : ℝ) ≤ ν)]
end ConsistencyRefinements
end Papers.arxiv_2201_05250
