module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Charpenay, Maël le Treust, Aline
   Roumy, "Optimal Zero-Error Coding for Computing under Pairwise Shared Side Information",
   arXiv:2211.03649 (v2), https://arxiv.org/abs/2211.03649. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TrianglePacking.Multipartite
public import Papers.arxiv_2211_03649.PairwiseShared

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Full-Support Analytic Optimal Rate Formula

Section 4 (full-support refinement) of Charpenay–le Treust–Roumy (`arXiv:2211.03649v2`): when
$P_{X, Y}$ has full support on $\mathcal{X} \times \mathcal{Y}$, every auxiliary graph $G^f_z$ is a
complete multipartite pullback along $x \mapsto j(x, z) = (f(x, y'))_{y' \in g^{-1}(z)}$, and the
optimal rate equals the conditional entropy $R^* = H_2(j(X, g(Y)) \mid g(Y))$.

## Main declarations

- `Papers.arxiv_2211_03649.fullSupportWordList`, `Papers.arxiv_2211_03649.fullSupportWord`,
  `Papers.arxiv_2211_03649.fullSupportWordRange`, `Papers.arxiv_2211_03649.fullSupportCode`:
  the fiber word $j(x, z) = (f(x, y'))_{y' \in g^{-1}(z)} \in \mathcal{U}^*$ and its finite range.
- `Papers.arxiv_2211_03649.auxGraph_eq_comap_top_of_fullSupport`,
  `Papers.arxiv_2211_03649.auxGraph_isCompleteMultipartite_of_fullSupport`: $G^f_z$ is a complete
  multipartite pullback of `⊤` along `fullSupportCode f g · z`.
- `Papers.arxiv_2211_03649.optimalRate_of_fullSupport_eq_sum`,
  `Papers.arxiv_2211_03649.optimalRate_of_fullSupport`: the analytic full-support optimal rate
  $R^* = H_2(j(X, g(Y)) \mid g(Y))$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.03649v2`), Section 4:
- `\label{cor:fullsupp}`: `fullSupportWord`, `fullSupportCode`,
  `auxGraph_eq_comap_top_of_fullSupport`, `auxGraph_isCompleteMultipartite_of_fullSupport`,
  `optimalRate_of_fullSupport_eq_sum`, `optimalRate_of_fullSupport`.

## Formalization Notes

None in the full-support theorem (in Lean, the support-restricted hypothesis
`PairwiseSharedSIOnPos` applies directly without requiring `g` to be surjective).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset Function InformationTheory MeasureTheory Set SimpleGraph

namespace Papers.arxiv_2211_03649

section FullSupport

variable {X Y Z U : Type*}

/-- Canonical enumeration of the fiber $g^{-1}(z) \subseteq \mathcal{Y}$ as a list. -/
def fullSupportWordList [Fintype Y] (g : Y → Z) (z : Z) : List Y := by
  classical
  exact ((List.finRange (Fintype.card Y)).map (Fintype.equivFin Y).symm).filter
    fun y ↦ decide (g y = z)

/-- Definitional unfolding of `fullSupportWordList`. -/
lemma fullSupportWordList_def [Fintype Y] (g : Y → Z) (z : Z) :
    fullSupportWordList g z = by
      classical
      exact ((List.finRange (Fintype.card Y)).map (Fintype.equivFin Y).symm).filter
        fun y ↦ decide (g y = z) := rfl

/-- Membership characterization for `fullSupportWordList`. -/
@[simp] lemma mem_fullSupportWordList [Fintype Y] (g : Y → Z) (z : Z) (y : Y) :
    y ∈ fullSupportWordList g z ↔ g y = z := by
  classical
  simp only [fullSupportWordList_def, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    decide_eq_true_eq, and_iff_right_iff_imp]
  intro _
  exact ⟨Fintype.equivFin Y y, (Fintype.equivFin Y).symm_apply_apply y⟩

/-- The word $j(x, z) = (f(x, y'))_{y' \in g^{-1}(z)} \in \mathcal{U}^*$ associated with $x$
and $z$ in the full-support formula. -/
def fullSupportWord [Fintype Y] (f : X × Y → U) (g : Y → Z) (x : X) (z : Z) : List U :=
  (fullSupportWordList g z).map fun y ↦ f (x, y)

/-- Definitional unfolding of `fullSupportWord`. -/
lemma fullSupportWord_def [Fintype Y] (f : X × Y → U) (g : Y → Z) (x : X) (z : Z) :
    fullSupportWord f g x z = (fullSupportWordList g z).map fun y ↦ f (x, y) := rfl

/-- Equality characterization for `fullSupportWord`: $j(x, z) = j(x', z)$ iff
$f(x, y) = f(x', y)$ for all $y \in g^{-1}(z)$. -/
theorem fullSupportWord_eq_iff [Fintype Y] (f : X × Y → U) (g : Y → Z) (x x' : X) (z : Z) :
    fullSupportWord f g x z = fullSupportWord f g x' z ↔
      ∀ y : Y, g y = z → f (x, y) = f (x', y) := by
  rw [fullSupportWord_def, fullSupportWord_def, List.map_inj_left]
  simp only [mem_fullSupportWordList]

/-- Finite range of words $\{j(x, z) \mid (x, z) \in \mathcal{X} \times \mathcal{Z}\}$. -/
def fullSupportWordRange [Fintype X] [Fintype Y] [Fintype Z] (f : X × Y → U) (g : Y → Z) :
    Finset (List U) := by
  classical
  exact Finset.univ.image fun xz : X × Z ↦ fullSupportWord f g xz.1 xz.2

/-- Definitional unfolding of `fullSupportWordRange`. -/
lemma fullSupportWordRange_def [Fintype X] [Fintype Y] [Fintype Z] (f : X × Y → U) (g : Y → Z) :
    fullSupportWordRange f g = by
      classical
      exact Finset.univ.image fun xz : X × Z ↦ fullSupportWord f g xz.1 xz.2 := rfl

/-- Total encoding of `fullSupportWord f g x z` into the finite subtype
`↥(fullSupportWordRange f g)`. -/
def fullSupportCode [Fintype X] [Fintype Y] [Fintype Z] (f : X × Y → U) (g : Y → Z)
    (x : X) (z : Z) : ↥(fullSupportWordRange f g) :=
  ⟨fullSupportWord f g x z, by
    classical
    exact Finset.mem_image.mpr ⟨(x, z), Finset.mem_univ (x, z), rfl⟩⟩

@[simp] lemma fullSupportCode_val [Fintype X] [Fintype Y] [Fintype Z] (f : X × Y → U)
    (g : Y → Z) (x : X) (z : Z) :
    (fullSupportCode f g x z).1 = fullSupportWord f g x z := rfl

lemma fullSupportCode_eq_iff [Fintype X] [Fintype Y] [Fintype Z] (f : X × Y → U) (g : Y → Z)
    (x x' : X) (z : Z) :
    fullSupportCode f g x z = fullSupportCode f g x' z ↔
      ∀ y : Y, g y = z → f (x, y) = f (x', y) := by
  rw [Subtype.ext_iff, fullSupportCode_val, fullSupportCode_val, fullSupportWord_eq_iff]

/-- Under full support of $P_{X, Y}$, every auxiliary graph $G^f_z$ is a complete multipartite
pullback of the complete graph along `x ↦ fullSupportCode f g x z`. -/
theorem auxGraph_eq_comap_top_of_fullSupport [Fintype X] [Fintype Y] [Fintype Z]
    {P_XY : PMF (X × Y)} (hsupp : ∀ xy : X × Y, P_XY xy ≠ 0) (f : X × Y → U) (g : Y → Z)
    (z : Z) :
    auxGraph P_XY f g z = SimpleGraph.comap (fun x ↦ fullSupportCode f g x z) ⊤ := by
  ext x x'
  simp only [auxGraph_adj, SimpleGraph.comap_adj, SimpleGraph.top_adj, ne_eq,
    fullSupportCode_eq_iff]
  constructor
  · rintro ⟨y, hy, _, _, hf⟩ hall
    exact hf (hall y hy)
  · intro hnot
    push Not at hnot
    obtain ⟨y, hy, hf⟩ := hnot
    exact ⟨y, hy, hsupp (x, y), hsupp (x', y), hf⟩

/-- Under full support of $P_{X, Y}$, every auxiliary graph $G^f_z$ is complete multipartite. -/
theorem auxGraph_isCompleteMultipartite_of_fullSupport {P_XY : PMF (X × Y)}
    (hsupp : ∀ xy : X × Y, P_XY xy ≠ 0) (f : X × Y → U) (g : Y → Z) (z : Z) :
    (auxGraph P_XY f g z).IsCompleteMultipartite := by
  have heq : auxGraph P_XY f g z =
      SimpleGraph.comap (fun (x : X) (y : {y : Y // g y = z}) ↦ f (x, y.1)) ⊤ := by
    ext x x'
    simp only [auxGraph_adj, SimpleGraph.comap_adj, SimpleGraph.top_adj, ne_eq, funext_iff,
      Subtype.forall, not_forall]
    exact ⟨fun ⟨y, hy, _, _, hf⟩ ↦ ⟨y, hy, hf⟩,
      fun ⟨y, hy, hf⟩ ↦ ⟨y, hy, hsupp (x, y), hsupp (x', y), hf⟩⟩
  rw [heq]
  exact SimpleGraph.isCompleteMultipartite_comap_top _

/-- Explicit weighted-sum optimal rate formula when $P_{X, Y}$ has full support. -/
theorem optimalRate_of_fullSupport_eq_sum [Fintype X] [Fintype Y] [Fintype Z]
    {P_XY : PMF (X × Y)} (hsupp : ∀ xy : X × Y, P_XY xy ≠ 0) (f : X × Y → U) (g : Y → Z) :
    optimalRate P_XY f g =
      ∑ z : Z, (P_XY.map (g ∘ Prod.snd) z).toReal *
        pmfEntropyBase 2 ((auxGraphPMF P_XY g z).map fun x ↦ fullSupportCode f g x z) := by
  rw [optimalRate_of_pairwiseSharedSIOnPos (pairwiseSharedSIOnPos_of_fullSupport hsupp g) f]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [auxGraph_eq_comap_top_of_fullSupport hsupp f g z, kornerEntropy_comap_top]

private lemma condEntropyRVReal_eq_sum_fiberCond_pmf {Ω α β : Type*}
    [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF Ω) (u : Ω → α) (v : Ω → β) (hu : Measurable u) (hv : Measurable v) :
    condEntropyRVReal u v p.toMeasure =
      ∑ b : β, if hb : p.map v b ≠ 0 then
        (p.map v b).toReal * pmfShannonEntropyReal ((p.fiberCond v b hb).map u)
      else 0 := by
  classical
  have hchain :=
    shannonEntropyRVReal_prod_eq_right hu.aemeasurable hv.aemeasurable (P := p.toMeasure)
  let q : PMF (α × β) := p.map fun ω ↦ (u ω, v ω)
  have hq_snd : q.map Prod.snd = p.map v := by rw [PMF.map_comp]; rfl
  have h1 : shannonEntropyRVReal (fun ω ↦ (u ω, v ω)) p.toMeasure = pmfShannonEntropyReal q := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ (hu.prodMk hv),
      shannonEntropyReal_toMeasure]
  have h2 : shannonEntropyRVReal v p.toMeasure = pmfShannonEntropyReal (q.map Prod.snd) := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ hv, shannonEntropyReal_toMeasure, hq_snd]
  have hgrp := pmfShannonEntropyReal_grouping q Prod.snd
  have hfib : ∀ (b : β) (hb : q.map Prod.snd b ≠ 0),
      pmfShannonEntropyReal (q.fiberCond Prod.snd b hb) =
        pmfShannonEntropyReal ((p.fiberCond v b (hq_snd ▸ hb)).map u) := fun b hb ↦ by
    have hinj : Set.InjOn Prod.fst (q.fiberCond Prod.snd b hb).support := by
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      rw [PMF.support_fiberCond, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        at h1 h2
      dsimp only at heq
      have hb_eq : b₁ = b₂ := h1.1.trans h2.1.symm
      subst heq
      subst hb_eq
      rfl
    have hmap : (q.fiberCond Prod.snd b hb).map Prod.fst =
        (p.fiberCond v b (hq_snd ▸ hb)).map u := by
      ext a
      rw [PMF.map_apply, PMF.map_apply]
      have hlhs : (∑' ab : α × β, if a = ab.1 then q.fiberCond Prod.snd b hb ab else 0) =
          q.fiberCond Prod.snd b hb (a, b) := by
        rw [tsum_eq_single (a, b)]
        · simp
        · rintro ⟨a', b'⟩ hne
          by_cases ha : a = a'
          · subst ha
            have hb' : b' ≠ b := fun h ↦ hne (congrArg (Prod.mk a) h)
            simp [PMF.fiberCond_apply, Set.mem_preimage, Set.mem_singleton_iff, hb']
          · simp [ha]
      rw [hlhs, PMF.fiberCond_apply, Set.indicator_of_mem (by simp), PMF.map_apply,
        ← ENNReal.tsum_mul_right]
      simp_rw [PMF.fiberCond_apply]
      rw [hq_snd]
      refine tsum_congr fun ω ↦ ?_
      by_cases huω : a = u ω <;> by_cases hvω : v ω = b
      · simp [huω, hvω]
      · simp [huω, hvω, Ne.symm hvω]
      · simp [huω]
      · simp [huω]
    rw [← hmap, (pmfShannonEntropyReal_map_eq_iff _ Prod.fst).mpr hinj]
  have hsum_eq : (∑ b : β, if hb : q.map Prod.snd b ≠ 0 then
        (q.map Prod.snd b).toReal * pmfShannonEntropyReal (q.fiberCond Prod.snd b hb) else 0) =
      ∑ b : β, if hb : p.map v b ≠ 0 then
        (p.map v b).toReal * pmfShannonEntropyReal ((p.fiberCond v b hb).map u) else 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : p.map v b = 0
    · have hqb : q.map Prod.snd b = 0 := hq_snd.symm ▸ hb
      simp [hb, hqb]
    · have hqb : q.map Prod.snd b ≠ 0 := hq_snd.symm ▸ hb
      simp only [ne_eq, not_false_eq_true, ↓reduceDIte, hb, hfib b hqb, hq_snd]
  linarith

/-- Analytic optimal rate under full support of $P_{X, Y}$:
$R^* = H_2(j(X, g(Y)) \mid g(Y))$ in bits, where $j(x, z) = (f(x, y'))_{y' \in g^{-1}(z)}$. -/
theorem optimalRate_of_fullSupport [Fintype X] [Fintype Y] [Fintype Z]
    {P_XY : PMF (X × Y)} (hsupp : ∀ xy : X × Y, P_XY xy ≠ 0) (f : X × Y → U) (g : Y → Z) :
    optimalRate P_XY f g =
      (@condEntropyRVReal (X × Y) ↥(fullSupportWordRange f g) Z ⊤ _ _ ⊤ ⊤
        (fun xy ↦ fullSupportCode f g xy.1 (g xy.2)) (g ∘ Prod.snd)
        (@PMF.toMeasure (X × Y) ⊤ P_XY)) / Real.log 2 := by
  let _ : MeasurableSpace (X × Y) := ⊤
  let _ : MeasurableSpace ↥(fullSupportWordRange f g) := ⊤
  let _ : MeasurableSpace Z := ⊤
  let _ : MeasurableSingletonClass ↥(fullSupportWordRange f g) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  have hcond := condEntropyRVReal_eq_sum_fiberCond_pmf P_XY
    (fun xy ↦ fullSupportCode f g xy.1 (g xy.2)) (g ∘ Prod.snd)
    Measurable.of_discrete Measurable.of_discrete
  rw [optimalRate_of_fullSupport_eq_sum hsupp f g, hcond, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : P_XY.map (g ∘ Prod.snd) z = 0
  · simp [hz]
  · simp only [hz, ne_eq, not_false_eq_true, ↓reduceDIte, mul_div_assoc, pmfEntropyBase_two_eq]
    congr 2
    have hmap_eq : ((P_XY.fiberCond (g ∘ Prod.snd) z hz).map
          fun xy ↦ fullSupportCode f g xy.1 (g xy.2)) =
        (auxGraphPMF P_XY g z).map fun x ↦ fullSupportCode f g x z := by
      rw [auxGraphPMF_of_ne_zero P_XY g hz, PMF.map_comp]
      ext w
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ⟨x, y⟩ ↦ ?_
      by_cases hy : g y = z
      · rw [hy]; rfl
      · simp [PMF.fiberCond_apply, Set.mem_preimage, Set.mem_singleton_iff, hy]
    rw [hmap_eq]

end FullSupport

end Papers.arxiv_2211_03649

end
