module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Sankar, "Homotopy and the Homomorphism
   Threshold of Odd Cycles", arXiv:2206.07525v1, https://arxiv.org/abs/2206.07525.
   Copyright © 2022 Maya Sankar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import PaperLib.Topology.BorsukUlam.KuhnParity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2206_07525.EdgePathComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Compact
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import TauCeti.Order.Chain

/-!
# Connectivity and Lovász's Chromatic Lower Bound Theorem

Under standard Lean axioms, this module formalizes topological $k$-connectedness
(`IsKConnected`), order-preserving homotopies on order complexes (`orderComplexMonotoneHomotopy`),
Lovász's bipartite poset `BipartitePoset`, the equivariant coloring map to the sphere
(`coloringSphereMap`), and Lovász's chromatic lower bound theorem (`lovasz_chromaticNumber_ge`)
from Section 1.2 of Maya Sankar, *Homotopy and the Homomorphism Threshold of Odd Cycles*
(`arXiv:2206.07525v1`).

## Main declarations

* `IsKConnected`, `isKConnected_def`, `IsKConnected.of_homeomorph`, `not_isKConnected_of_isEmpty`,
  `sphereExtension_vacuous_of_isEmpty`, `neighborhoodPrecomplex_bot_isEmpty_and_colorable`:
  $k$-connectedness of a topological space and empty-space witnesses for Theorem 1.2.
* `orderComplexMonotoneHomotopy`: continuous homotopy between realizations of comparable monotone
  maps on order complexes.
* `BipartitePoset`, `bipartiteSwap`, `bipartiteSwapReal`, `bipartiteFstProj`,
  `coloringSphereMap`: Lovász's poset $\mathcal{B}(G)$, its antipodal involution, projection to
  $|\mathcal{N}(G)|$, and $\mathbb{Z}/2\mathbb{Z}$-equivariant coloring map to $S^k$.
* `not_colorable_of_isKConnected`, `lovasz_chromaticNumber_ge`,
  `lovasz_chromaticNumber_ge_of_neighborhoodComplex`: Lovász's theorem $\chi(G) \ge k + 3$.

## Source correspondence

* `main.tex`, Section 1.2 (lines 205–210):
  * Definition of $k$-connected space (lines 205–206): `IsKConnected`.
  * Theorem 1.2 (lines 207–209): `lovasz_chromaticNumber_ge`,
    `lovasz_chromaticNumber_ge_of_neighborhoodComplex`.

## Formalization notes

* Section 1.2, lines 205–209 (`arXiv:2206.07525v1`): the prose definition of $k$-connectedness
  states the sphere-to-ball extension property for $0 \le \ell \le k$ without explicitly stating
  nonemptiness. Following standard algebraic topology convention (where $k$-connectedness for
  $k \ge 0$ includes $(-1)$-connectedness / nonemptiness), `IsKConnected` explicitly requires
  `Nonempty X`. Without `Nonempty X`, any empty space satisfies the extension property vacuously
  because $S^\ell$ is nonempty (`sphereExtension_vacuous_of_isEmpty`), including the empty
  neighborhood complex of the edgeless graph `⊥ : SimpleGraph (Fin 2)` whose chromatic number is
  `1 < k + 3` (`neighborhoodPrecomplex_bot_isEmpty_and_colorable`), which would violate Theorem 1.2.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2206_07525

open Set Topology SimpleGraph AbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open scoped BigOperators

/-! ### 1. k-Connected Topological Spaces -/

section KConnected

/-- A topological space `X` is `k`-connected if it is nonempty and for every `0 ≤ l ≤ k`,
every continuous map `S^l → X` extends continuously to the closed unit ball `B^{l+1}`. -/
def IsKConnected (k : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ ∀ l ≤ k,
    ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1, X),
      ∃ F : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (l + 1))) 1, X),
        ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1,
          F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = f x

/-- Definitional unfolding of `IsKConnected`. -/
lemma isKConnected_def (k : ℕ) (X : Type*) [TopologicalSpace X] :
    IsKConnected k X ↔ Nonempty X ∧ ∀ l ≤ k,
      ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1, X),
        ∃ F : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (l + 1))) 1, X),
          ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1,
            F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = f x := Iff.rfl

/-- `IsKConnected` gives nonemptiness of `X`. -/
lemma IsKConnected.nonempty {k : ℕ} {X : Type*} [TopologicalSpace X]
    (h : IsKConnected k X) : Nonempty X := h.1

/-- `IsKConnected` is preserved under homeomorphisms. -/
theorem IsKConnected.of_homeomorph {k : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : IsKConnected k X) : IsKConnected k Y := by
  refine ⟨h.1.map e, fun l hl f ↦ ?_⟩
  obtain ⟨F, hF⟩ := h.2 l hl ((e.symm : C(Y, X)).comp f)
  exact ⟨(e : C(X, Y)).comp F, fun x ↦ by simp [hF x]⟩

/-- Lower-degree connectivity follows from higher-degree connectivity. -/
theorem IsKConnected.mono {k₁ k₂ : ℕ} {X : Type*} [TopologicalSpace X]
    (h12 : k₁ ≤ k₂) (h : IsKConnected k₂ X) : IsKConnected k₁ X :=
  ⟨h.1, fun l hl ↦ h.2 l (hl.trans h12)⟩

/-- An empty topological space is never `k`-connected. -/
theorem not_isKConnected_of_isEmpty (k : ℕ) {X : Type*} [TopologicalSpace X] [IsEmpty X] :
    ¬ IsKConnected k X :=
  fun h ↦ let ⟨x⟩ := h.1; isEmptyElim x

/-- Every empty topological space satisfies the sphere-to-ball extension property vacuously for all
`l ≤ k`, because `Metric.sphere 0 1` in `ℝ^{l+1}` is nonempty. -/
theorem sphereExtension_vacuous_of_isEmpty (k : ℕ) {X : Type*} [TopologicalSpace X] [IsEmpty X] :
    ∀ l ≤ k,
      ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1, X),
        ∃ F : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (l + 1))) 1, X),
          ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1,
            F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = f x := by
  intro l _ f
  exact False.elim (isEmptyElim (f ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩))

/-- Witness showing why `IsKConnected` requires `Nonempty X` for Theorem 1.2: for the edgeless
graph `G = ⊥` on `Fin 2`, `|(neighborhoodPrecomplex G).Realization|` is empty (`IsEmpty`),
vacuously satisfies the sphere-to-ball extension property for all `k`, and yet `G` is
`1`-colorable (`χ(G) = 1 < k + 3`). -/
theorem neighborhoodPrecomplex_bot_isEmpty_and_colorable (k : ℕ) :
    let G : SimpleGraph (Fin 2) := ⊥
    IsEmpty (neighborhoodPrecomplex G).Realization ∧
      (∀ l ≤ k,
        ∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1,
            (neighborhoodPrecomplex G).Realization),
          ∃ F : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (l + 1))) 1,
              (neighborhoodPrecomplex G).Realization),
            ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (l + 1))) 1,
              F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = f x) ∧
      G.Colorable 1 := by
  intro G
  have hEmpty : IsEmpty (neighborhoodPrecomplex G).Realization :=
    ⟨fun x ↦ by
      obtain ⟨⟨v, hv⟩, w, hw⟩ := mem_neighborhoodPrecomplex_iff.mp x.2
      exact (hw v hv).elim⟩
  exact ⟨hEmpty, sphereExtension_vacuous_of_isEmpty k,
    ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) (fun hadj ↦ hadj.elim)⟩⟩

end KConnected

/-! ### 2. Order Homotopy on Order Complexes -/

section OrderHomotopy

section
variable {Q P : Type*} [PartialOrder Q] [DecidableLT Q]

private noncomputable def cutLt (σ : Finset Q) (a : Q →₀ ℝ) (q : Q) : ℝ :=
  ∑ q' ∈ σ.filter (· < q), a q'
private noncomputable def cutLe (σ : Finset Q) (a : Q →₀ ℝ) (q : Q) : ℝ := cutLt σ a q + a q
private noncomputable def cutWeightF (σ : Finset Q) (a : Q →₀ ℝ) (t : unitInterval) (q : Q) : ℝ :=
  max 0 (min (t : ℝ) (cutLe σ a q) - cutLt σ a q)
private noncomputable def cutWeightG (σ : Finset Q) (a : Q →₀ ℝ) (t : unitInterval) (q : Q) : ℝ :=
  max 0 (cutLe σ a q - max (t : ℝ) (cutLt σ a q))

private lemma cutLt_eq_support {σ : Finset Q} {a : Q →₀ ℝ} (hsub : a.support ⊆ σ) (q : Q) :
    cutLt σ a q = cutLt a.support a q := by
  refine (Finset.sum_subset (Finset.filter_subset_filter _ hsub) fun q' hq' hnot ↦ ?_).symm
  rw [Finset.mem_filter] at hq' hnot
  exact by_contra fun h0 ↦ hnot ⟨Finsupp.mem_support_iff.mpr h0, hq'.2⟩

private lemma cutWeightF_add_cutWeightG (σ : Finset Q) {a : Q →₀ ℝ} (ha : ∀ q, 0 ≤ a q)
    (t : unitInterval) (q : Q) : cutWeightF σ a t q + cutWeightG σ a t q = a q := by
  simp only [cutWeightF, cutWeightG, cutLe]
  have hle : cutLt σ a q ≤ cutLt σ a q + a q := le_add_of_nonneg_right (ha q)
  rcases le_total (t : ℝ) (cutLt σ a q) with ht1 | ht1
  · rw [max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans ht1)), max_eq_right ht1,
      max_eq_right (sub_nonneg.mpr hle), zero_add]; ring
  · rcases le_total (t : ℝ) (cutLt σ a q + a q) with ht2 | ht2
    · rw [min_eq_left ht2, max_eq_left ht1, max_eq_right (sub_nonneg.mpr ht1),
        max_eq_right (sub_nonneg.mpr ht2)]; ring
    · rw [min_eq_right ht2, max_eq_left ht1, max_eq_right (sub_nonneg.mpr hle),
        max_eq_left (sub_nonpos.mpr ht2), add_zero]; ring

private lemma cutLe_eq_sum_insert [DecidableEq Q] (σ : Finset Q) (a : Q →₀ ℝ) (q : Q) :
    cutLe σ a q = ∑ q' ∈ insert q (σ.filter (· < q)), a q' := by
  rw [Finset.sum_insert fun h ↦ (Finset.mem_filter.mp h).2.false, cutLe, cutLt, add_comm]

private lemma cutLe_le_sum {σ : Finset Q} {a : Q →₀ ℝ} (ha : ∀ q, 0 ≤ a q) {q : Q} (hq : q ∈ σ) :
    cutLe σ a q ≤ ∑ q' ∈ σ, a q' := by
  classical
  rw [cutLe_eq_sum_insert]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.insert_subset hq (Finset.filter_subset _ _)) fun _ _ _ ↦ ha _

private lemma cutLe_le_cutLt_of_lt {σ : Finset Q} {a : Q →₀ ℝ} (ha : ∀ q, 0 ≤ a q) {q₂ q₁ : Q}
    (hq₂ : q₂ ∈ σ) (hlt : q₂ < q₁) : cutLe σ a q₂ ≤ cutLt σ a q₁ := by
  classical
  rw [cutLe_eq_sum_insert]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset
    (Finset.mem_filter.mpr ⟨hq₂, hlt⟩) fun z hz ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans hlt⟩) fun _ _ _ ↦ ha _

private noncomputable def cutFinsupp [Preorder P] (f g : Q →o P) (t : unitInterval)
    (a : Q →₀ ℝ) : P →₀ ℝ :=
  ∑ q ∈ a.support, (cutWeightF a.support a t q • Finsupp.single (f q) (1 : ℝ) +
    cutWeightG a.support a t q • Finsupp.single (g q) (1 : ℝ))

private lemma cutFinsupp_eq_sum_of_subset [Preorder P] (f g : Q →o P) (t : unitInterval)
    {σ : Finset Q} {a : Q →₀ ℝ} (hsub : a.support ⊆ σ) : cutFinsupp f g t a = ∑ q ∈ σ,
      (cutWeightF σ a t q • Finsupp.single (f q) 1 +
       cutWeightG σ a t q • Finsupp.single (g q) 1) := by
  classical
  refine Finset.sum_subset_zero_on_sdiff hsub (fun q hq ↦ ?_) fun q _ ↦ ?_
  · have ha0 : a q = 0 := Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hq).2
    simp only [cutWeightF, cutWeightG, cutLe, ha0, add_zero]
    rw [max_eq_left (sub_nonpos.mpr (min_le_right _ _)),
      max_eq_left (sub_nonpos.mpr (le_max_right _ _)), zero_smul, zero_smul, add_zero]
  · simp only [cutWeightF, cutWeightG, cutLe, cutLt_eq_support hsub q]

private lemma cutFinsupp_zero [Preorder P] (f g : Q →o P) {a : Q →₀ ℝ} (ha : ∀ q, 0 ≤ a q) :
    cutFinsupp f g 0 a = Finsupp.mapDomain g a := by
  rw [cutFinsupp, Finsupp.mapDomain, Finsupp.sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have h0 : 0 ≤ cutLt a.support a q := Finset.sum_nonneg fun _ _ ↦ ha _
  simp only [cutWeightF, cutWeightG, show ((0 : unitInterval) : ℝ) = 0 from rfl,
    max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans h0)), max_eq_right h0]
  simp [cutLe, max_eq_right (ha q)]

private lemma cutFinsupp_one [Preorder P] (f g : Q →o P) {a : Q →₀ ℝ} (ha : ∀ q, 0 ≤ a q)
    (hsum : a.sum (fun _ r ↦ r) = 1) : cutFinsupp f g 1 a = Finsupp.mapDomain f a := by
  rw [cutFinsupp, Finsupp.mapDomain, Finsupp.sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hle1 : cutLe a.support a q ≤ 1 := (cutLe_le_sum ha hq).trans hsum.le
  simp only [cutWeightF, cutWeightG, show ((1 : unitInterval) : ℝ) = 1 from rfl,
    min_eq_right hle1, max_eq_left ((le_add_of_nonneg_right (ha q)).trans hle1),
    max_eq_left (sub_nonpos.mpr hle1)]
  simp [cutLe, max_eq_right (ha q)]

private lemma cutFinsupp_nonneg [Preorder P] (f g : Q →o P) (t : unitInterval) (a : Q →₀ ℝ)
    (p : P) : 0 ≤ cutFinsupp f g t a p := by
  classical
  rw [cutFinsupp, Finset.sum_apply']
  refine Finset.sum_nonneg fun q _ ↦ add_nonneg ?_ ?_ <;>
    exact mul_nonneg (le_max_left _ _) (by simp [Finsupp.single_apply]; split_ifs <;> norm_num)

private lemma cutFinsupp_sum_eq_one [Preorder P] (f g : Q →o P) (t : unitInterval) {a : Q →₀ ℝ}
    (ha : ∀ q, 0 ≤ a q) (hsum : a.sum (fun _ r ↦ r) = 1) :
    (cutFinsupp f g t a).sum (fun _ r ↦ r) = 1 := by
  classical
  let S : (P →₀ ℝ) →+ ℝ :=
    { toFun := fun c ↦ c.sum fun _ r ↦ r, map_zero' := by simp,
      map_add' := fun _ _ ↦ Finsupp.sum_add_index (fun _ _ ↦ rfl) fun _ _ _ _ ↦ rfl }
  change S (cutFinsupp f g t a) = 1
  rw [cutFinsupp, map_sum, Finset.sum_congr rfl fun q _ ↦ ?_]
  · exact (Finset.sum_congr rfl fun q _ ↦ cutWeightF_add_cutWeightG a.support ha t q).trans hsum
  · rw [map_add]
    change (cutWeightF a.support a t q • Finsupp.single (f q) 1).sum (fun _ r ↦ r) +
      (cutWeightG a.support a t q • Finsupp.single (g q) 1).sum (fun _ r ↦ r) =
      cutWeightF a.support a t q + cutWeightG a.support a t q
    simp [Finsupp.smul_single]

private lemma cutFinsupp_support_subset [Preorder P] [DecidableEq P] (f g : Q →o P)
    (t : unitInterval) {σ : Finset Q} {a : Q →₀ ℝ} (hsub : a.support ⊆ σ) :
    (cutFinsupp f g t a).support ⊆ σ.image f ∪ σ.image g := fun p hp ↦ by
  rw [cutFinsupp_eq_sum_of_subset f g t hsub, Finsupp.mem_support_iff, Finset.sum_apply'] at hp
  obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply] at hne
  by_cases hf : f q = p; · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, hq, hf⟩)
  by_cases hg : g q = p; · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hq, hg⟩)
  simp [hf, hg] at hne

private lemma cutFinsupp_support_mem_orderComplex [PartialOrder P] (f g : Q →o P)
    (hfg : ∀ q, f q ≤ g q) (t : unitInterval) {a : Q →₀ ℝ} (ha : ∀ q, 0 ≤ a q)
    (hsum : a.sum (fun _ r ↦ r) = 1) (hchain : IsChain (· ≤ ·) (a.support : Set Q)) :
    (cutFinsupp f g t a).support ∈ orderComplex P := by
  classical
  rw [mem_orderComplex_iff']
  refine ⟨Finsupp.support_nonempty_iff.mpr fun h0 ↦ ?_, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  · have h1 := cutFinsupp_sum_eq_one f g t ha hsum
    rw [h0, Finsupp.sum_zero_index] at h1; norm_num at h1
  have mem_fg : ∀ p ∈ (cutFinsupp f g t a).support,
      (∃ q ∈ a.support, f q = p ∧ 0 < cutWeightF a.support a t q) ∨
      (∃ q ∈ a.support, g q = p ∧ 0 < cutWeightG a.support a t q) := fun p hp ↦ by
    rw [cutFinsupp, Finsupp.mem_support_iff, Finset.sum_apply'] at hp
    obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply] at hne
    by_contra hnot
    have h01 : cutWeightF a.support a t q * (if f q = p then 1 else 0) = 0 := by
      split_ifs with hfp
      · rw [le_antisymm (not_lt.mp fun hp ↦ hnot (Or.inl ⟨q, hq, hfp, hp⟩)) (le_max_left _ _),
          zero_mul]
      · exact mul_zero _
    have h02 : cutWeightG a.support a t q * (if g q = p then 1 else 0) = 0 := by
      split_ifs with hgp
      · rw [le_antisymm (not_lt.mp fun hp ↦ hnot (Or.inr ⟨q, hq, hgp, hp⟩)) (le_max_left _ _),
          zero_mul]
      · exact mul_zero _
    exact hne (by rw [h01, h02, add_zero])
  have cross : ∀ q₁ ∈ a.support, ∀ q₂ ∈ a.support,
      0 < cutWeightF a.support a t q₁ → 0 < cutWeightG a.support a t q₂ →
      f q₁ ≤ g q₂ := fun q₁ hq₁ q₂ hq₂ hfpos hgpos ↦ by
    have ht1 : cutLt a.support a q₁ < (t : ℝ) := lt_of_lt_of_le
      (sub_pos.mp ((lt_max_iff.mp hfpos).resolve_left (lt_irrefl _))) (min_le_left _ _)
    have ht2 : (t : ℝ) < cutLe a.support a q₂ := lt_of_le_of_lt (le_max_left _ _)
      (sub_pos.mp ((lt_max_iff.mp hgpos).resolve_left (lt_irrefl _)))
    exact (hfg q₁).trans (g.monotone <| by_contra fun hnot ↦ absurd (ht1.trans ht2) (not_lt.mpr
      (cutLe_le_cutLt_of_lt ha hq₂ ((hchain.total hq₁ hq₂).elim (fun h ↦ absurd h hnot)
        fun h ↦ lt_of_le_of_ne h fun heq ↦ hnot (le_of_eq heq.symm)))))
  rcases mem_fg p₁ hp₁ with ⟨q₁, hq₁, rfl, hpos₁⟩ | ⟨q₁, hq₁, rfl, hpos₁⟩ <;>
    rcases mem_fg p₂ hp₂ with ⟨q₂, hq₂, rfl, hpos₂⟩ | ⟨q₂, hq₂, rfl, hpos₂⟩
  · exact (hchain.total hq₁ hq₂).imp (fun h ↦ f.monotone h) (fun h ↦ f.monotone h)
  · exact Or.inl (cross q₁ hq₁ q₂ hq₂ hpos₁ hpos₂)
  · exact Or.inr (cross q₂ hq₂ q₁ hq₁ hpos₂ hpos₁)
  · exact (hchain.total hq₁ hq₂).imp (fun h ↦ g.monotone h) (fun h ↦ g.monotone h)

end

private lemma cutFinsupp_mem_realization {Q P : Type*} [PartialOrder Q] [DecidableLT Q]
    [PartialOrder P] (f g : Q →o P) (hfg : ∀ q, f q ≤ g q) (t : unitInterval)
    {σ : Finset Q} (hσ : σ ∈ orderComplex Q) (x : StandardSimplex σ) :
    let _ := Classical.decEq P
    ∃ s ∈ orderComplex P, cutFinsupp f g t x.1 ∈
      convexHull ℝ (s.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (P →₀ ℝ)) := by
  classical
  refine ⟨(cutFinsupp f g t x.1).support,
    cutFinsupp_support_mem_orderComplex f g hfg t (StandardSimplex.nonneg x)
      (StandardSimplex.sum_eq_one x) ((mem_orderComplex_iff.mp hσ).2.mono
        (Finset.coe_subset.mpr (StandardSimplex.support_subset x))), ?_⟩
  rw [Finset.coe_image]
  exact mem_standardSimplex_iff.mpr ⟨cutFinsupp_nonneg f g t x.1,
    cutFinsupp_sum_eq_one f g t (StandardSimplex.nonneg x) (StandardSimplex.sum_eq_one x),
    Subset.rfl⟩

/-- **Order-homotopy on order complexes**: if `f g : Q →o P` are monotone maps between partial
orders satisfying `∀ q, f q ≤ g q`, their induced simplicial realization maps on
`|(orderComplex Q)| → |(orderComplex P)|` are homotopic. -/
noncomputable def orderComplexMonotoneHomotopy {Q P : Type*} [PartialOrder Q]
    [DecidableLT Q] [PartialOrder P] [DecidableEq P] (f g : Q →o P) (hfg : ∀ q, f q ≤ g q) :
    ContinuousMap.Homotopy (orderComplexMap f).realizationMap
      (orderComplexMap g).realizationMap :=
  (homotopyOfFaces (orderComplex Q)
    (fun σ ↦
      { toFun := fun p ↦ ⟨cutFinsupp f g p.1 p.2.1,
          mem_realization_iff.mpr (cutFinsupp_mem_realization f g hfg p.1 σ.2 p.2)⟩
        continuous_toFun := by
          have hind : IsInducing (realizationMap (le_top : orderComplex P ≤ ⊤)) :=
            (isClosedEmbedding_realizationMap
              (le_top : orderComplex P ≤ ⊤)).isEmbedding.isInducing
          rw [hind.continuous_iff]
          let τ : Finset P := σ.1.image f ∪ σ.1.image g
          have hτ : τ ∈ (⊤ : AbstractSimplicialComplex P) :=
            TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
              (Finset.Nonempty.inl ((mem_orderComplex_iff.mp σ.2).1.image f))
          let mapTop : unitInterval × StandardSimplex σ.1 → StandardSimplex τ := fun p ↦
            ⟨cutFinsupp f g p.1 p.2.1, by
              have hmem := mem_standardSimplex_iff.mpr
                ⟨cutFinsupp_nonneg f g p.1 p.2.1, cutFinsupp_sum_eq_one f g p.1
                  (StandardSimplex.nonneg p.2) (StandardSimplex.sum_eq_one p.2),
                  cutFinsupp_support_subset f g p.1 (StandardSimplex.support_subset p.2)⟩
              simpa only [Finset.coe_image] using hmem⟩
          have hmapTop : Continuous mapTop := by
            refine continuous_induced_rng.mpr (continuous_pi fun b ↦ ?_)
            have hcoe : Continuous (fun p : unitInterval × StandardSimplex σ.1 ↦
                (p.2.1 : Q → ℝ)) :=
              (continuous_induced_dom :
                Continuous (fun y : StandardSimplex σ.1 ↦ (y.1 : Q → ℝ))).comp continuous_snd
            have ht : Continuous (fun p : unitInterval × StandardSimplex σ.1 ↦ (p.1 : ℝ)) :=
              continuous_subtype_val.comp continuous_fst
            have heq : (fun p : unitInterval × StandardSimplex σ.1 ↦ (mapTop p).1 b) =
                fun p ↦ ∑ q ∈ σ.1,
                  (cutWeightF σ.1 p.2.1 p.1 q * (if f q = b then 1 else 0) +
                   cutWeightG σ.1 p.2.1 p.1 q * (if g q = b then 1 else 0)) := funext fun p ↦ by
              simp only [mapTop, cutFinsupp_eq_sum_of_subset f g p.1
                (StandardSimplex.support_subset p.2), Finset.sum_apply', Finsupp.add_apply,
                Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
            dsimp only [Function.comp_def]; rw [heq]
            refine continuous_finsetSum σ.1 fun q _ ↦ ?_
            have hlt : Continuous (fun p : unitInterval × StandardSimplex σ.1 ↦
                cutLt σ.1 p.2.1 q) :=
              continuous_finsetSum _ fun q' _ ↦ (continuous_apply q').comp hcoe
            have hle := hlt.add ((continuous_apply q).comp hcoe)
            exact ((continuous_const.max ((ht.min hle).sub hlt)).mul continuous_const).add
              ((continuous_const.max (hle.sub (ht.max hlt))).mul continuous_const)
          exact ((continuous_faceInclusion ⊤ ⟨τ, hτ⟩).comp hmapTop).congr fun p ↦
            Subtype.ext (by simp [mapTop])
        map_zero_left := fun x ↦ Subtype.ext <| by
          simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
            PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
            coe_orderComplexMap, faceInclusion_val]
          exact cutFinsupp_zero f g (StandardSimplex.nonneg x)
        map_one_left := fun x ↦ Subtype.ext <| by
          simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
            PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
            coe_orderComplexMap, faceInclusion_val]
          exact cutFinsupp_one f g (StandardSimplex.nonneg x) (StandardSimplex.sum_eq_one x) })
    (fun _ _ x y hxy t ↦ Subtype.ext <| congrArg (cutFinsupp f g t)
      (by simpa only [faceInclusion_val] using congrArg Subtype.val hxy))).symm

end OrderHomotopy

/-! ### 3. Lovász's Poset, Projection to the Neighborhood Complex, and Coloring Map -/

section BipartitePoset

/-- Lovász's poset $\mathcal{B}(G)$ of nonempty disjoint vertex pairs `(A, B)` whose cross-edges
all belong to `G`, ordered by `A₁ ⊆ A₂ ∧ B₂ ⊆ B₁`. -/
@[expose] def BipartitePoset {V : Type*} (G : SimpleGraph V) : Type _ :=
  {p : Finset V × Finset V // p.1.Nonempty ∧ p.2.Nonempty ∧ ∀ a ∈ p.1, ∀ b ∈ p.2, G.Adj a b}

instance instPartialOrderBipartitePoset {V : Type*} (G : SimpleGraph V) :
    PartialOrder (BipartitePoset G) where
  le p q := p.1.1 ⊆ q.1.1 ∧ q.1.2 ⊆ p.1.2
  le_refl _ := ⟨Subset.rfl, Subset.rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
  le_antisymm _ _ h1 h2 := Subtype.ext (Prod.ext (Finset.Subset.antisymm h1.1 h2.1)
    (Finset.Subset.antisymm h2.2 h1.2))

/-- Ordering characterization on `BipartitePoset G`. -/
@[simp, grind =]
lemma bipartitePoset_le_iff {V : Type*} {G : SimpleGraph V} {p q : BipartitePoset G} :
    p ≤ q ↔ p.1.1 ⊆ q.1.1 ∧ q.1.2 ⊆ p.1.2 := Iff.rfl

/-- The antipodal swap involution `(A, B) ↦ (B, A)` on `BipartitePoset G`. -/
@[expose] def bipartiteSwap {V : Type*} {G : SimpleGraph V} (p : BipartitePoset G) :
    BipartitePoset G :=
  ⟨(p.1.2, p.1.1), p.2.2.1, p.2.1, fun b hb a ha ↦ (p.2.2.2 a ha b hb).symm⟩

@[simp, grind =] lemma bipartiteSwap_fst {V : Type*} {G : SimpleGraph V} (p : BipartitePoset G) :
    (bipartiteSwap p).1.1 = p.1.2 := rfl

@[simp, grind =] lemma bipartiteSwap_snd {V : Type*} {G : SimpleGraph V} (p : BipartitePoset G) :
    (bipartiteSwap p).1.2 = p.1.1 := rfl

@[simp, grind =] lemma bipartiteSwap_bipartiteSwap {V : Type*} {G : SimpleGraph V}
    (p : BipartitePoset G) : bipartiteSwap (bipartiteSwap p) = p := rfl

lemma bipartiteSwap_le_iff {V : Type*} {G : SimpleGraph V} {p q : BipartitePoset G} :
    bipartiteSwap p ≤ bipartiteSwap q ↔ q ≤ p := by simp [bipartitePoset_le_iff, and_comm]

private noncomputable def bipartiteSwapSimplicialMap {V : Type*} (G : SimpleGraph V)
    [DecidableEq (BipartitePoset G)] :
    PreAbstractSimplicialComplex.SimplicialMap
      (orderComplex (BipartitePoset G)).toPreAbstractSimplicialComplex
      (orderComplex (BipartitePoset G)).toPreAbstractSimplicialComplex where
  toFun := bipartiteSwap
  map_face' σ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_orderComplex_iff'] at hσ ⊢
    refine ⟨hσ.1.image bipartiteSwap, fun p hp q hq ↦ ?_⟩
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
    exact (hσ.2 p' hp' q' hq').elim
      (fun h ↦ Or.inr (bipartiteSwap_le_iff.mpr h)) (fun h ↦ Or.inl (bipartiteSwap_le_iff.mpr h))

/-- The continuous involution on `|orderComplex (BipartitePoset G)|` from `bipartiteSwap`. -/
noncomputable def bipartiteSwapReal {V : Type*} (G : SimpleGraph V) :
    C(Realization (orderComplex (BipartitePoset G)),
      Realization (orderComplex (BipartitePoset G))) :=
  let _ := Classical.decEq (BipartitePoset G)
  (bipartiteSwapSimplicialMap G).realizationMap

lemma bipartiteSwapReal_val {V : Type*} (G : SimpleGraph V)
    (x : Realization (orderComplex (BipartitePoset G))) :
    (bipartiteSwapReal G x).1 = Finsupp.mapDomain bipartiteSwap x.1 := by
  classical
  have heq : bipartiteSwapReal G =
      @PreAbstractSimplicialComplex.SimplicialMap.realizationMap _ _
        (Classical.decEq (BipartitePoset G)) _ _ (bipartiteSwapSimplicialMap G) := rfl
  rw [heq, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val]; rfl

@[simp] lemma bipartiteSwapReal_vertex {V : Type*} (G : SimpleGraph V) (p : BipartitePoset G) :
    bipartiteSwapReal G (vertex (orderComplex (BipartitePoset G)) p) =
      vertex (orderComplex (BipartitePoset G)) (bipartiteSwap p) :=
  Subtype.ext (by rw [bipartiteSwapReal_val, vertex_val, vertex_val, Finsupp.mapDomain_single])

@[simp] lemma bipartiteSwapReal_bipartiteSwapReal {V : Type*} (G : SimpleGraph V)
    (x : Realization (orderComplex (BipartitePoset G))) :
    bipartiteSwapReal G (bipartiteSwapReal G x) = x := by
  apply Subtype.ext
  rw [bipartiteSwapReal_val, bipartiteSwapReal_val, ← Finsupp.mapDomain_comp]
  exact (congrArg (fun f ↦ Finsupp.mapDomain f x.1) (funext fun _ ↦ rfl)).trans
    Finsupp.mapDomain_id

private abbrev BipartiteReal {V : Type*} (G : SimpleGraph V) : Type _ :=
  Realization (orderComplex (BipartitePoset G))

private noncomputable def bipartiteFstVal {V : Type*} {G : SimpleGraph V}
    (a : BipartitePoset G →₀ ℝ) : V →₀ ℝ :=
  a.sum fun p r ↦ r • faceBarycenter (⊤ : AbstractSimplicialComplex V)
    ⟨p.1.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr p.2.1⟩

private lemma bipartiteFstVal_support_eq {V : Type*} {G : SimpleGraph V} (x : BipartiteReal G) :
    ∃ pmax ∈ x.1.support, (∀ p ∈ x.1.support, p ≤ pmax) ∧
      (bipartiteFstVal x.1).support = pmax.1.1 := by
  have hchain := mem_orderComplex_iff.mp (support_mem (orderComplex (BipartitePoset G)) x)
  obtain ⟨pmax, hpmax, hgreat⟩ := hchain.2.exists_isGreatest x.1.support.finite_toSet hchain.1
  refine ⟨pmax, hpmax, hgreat, Finset.ext fun v ↦ ?_⟩
  rw [Finsupp.mem_support_iff, bipartiteFstVal, Finsupp.sum, Finset.sum_apply']
  simp only [Finsupp.smul_apply, smul_eq_mul, faceBarycenter_apply]
  refine ⟨fun hne ↦ by_contra fun hv ↦ hne (Finset.sum_eq_zero fun p hp ↦ by
    have hv' : v ∉ p.1.1 := fun h ↦ hv ((hgreat hp).1 h); simp [hv']), fun hv ↦ ?_⟩
  refine ne_of_gt (Finset.sum_pos' (fun p _ ↦ mul_nonneg (Realization.nonneg _ x p)
    (by split_ifs <;> positivity)) ⟨pmax, hpmax, ?_⟩)
  have hpos : 0 < x.1 pmax := Realization.pos_of_mem_support _ x hpmax
  have hcard : 0 < (pmax.1.1.card : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr pmax.2.1))
  simp [hv, hpos, hcard]

private lemma bipartiteFstVal_mem_standardSimplex {V : Type*} {G : SimpleGraph V}
    {a : BipartitePoset G →₀ ℝ} (ha : ∀ p, 0 ≤ a p) (hsum : a.sum (fun _ r ↦ r) = 1)
    {pmax : BipartitePoset G} (hle : ∀ p ∈ a.support, p ≤ pmax) :
    let _ := Classical.decEq V
    bipartiteFstVal a ∈
      convexHull ℝ (pmax.1.1.image (fun v ↦ Finsupp.single v (1 : ℝ)) : Set (V →₀ ℝ)) := by
  classical
  rw [bipartiteFstVal, Finsupp.sum]
  refine (convex_convexHull ℝ _).sum_mem (fun p _ ↦ ha p) hsum fun p hp ↦ convexHull_mono
    (Finset.coe_subset.mpr (Finset.image_mono _ (hle p hp).1))
    (faceBarycenter_mem ⊤ ⟨p.1.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr p.2.1⟩)

/-- Canonical continuous projection
`|orderComplex (BipartitePoset G)| → |(neighborhoodPrecomplex G)|`
mapping `(A, B)` to the barycenter of `A`. -/
noncomputable def bipartiteFstProj {V : Type*} (G : SimpleGraph V) :
    C(Realization (orderComplex (BipartitePoset G)), (neighborhoodPrecomplex G).Realization) where
  toFun x :=
    ⟨⟨bipartiteFstVal x.1, by
      classical
      obtain ⟨pmax, _, hgreat, _⟩ := bipartiteFstVal_support_eq x
      exact mem_realization_iff.mpr ⟨pmax.1.1,
        TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr pmax.2.1,
        bipartiteFstVal_mem_standardSimplex (Realization.nonneg _ x) (Realization.sum_eq_one _ x)
          hgreat⟩⟩, by
      obtain ⟨pmax, _, _, hsupp⟩ := bipartiteFstVal_support_eq x
      rw [hsupp, mem_neighborhoodPrecomplex_iff]
      obtain ⟨w, hw⟩ := pmax.2.2.1
      exact ⟨pmax.2.1, w, fun a ha ↦ pmax.2.2.2 a ha w hw⟩⟩
  continuous_toFun := by
    classical
    refine Continuous.subtype_mk (continuous_iff_faceInclusion.mpr fun σ ↦ ?_) _
    have hch := mem_orderComplex_iff.mp σ.2
    let pmax' : BipartitePoset G := (hch.2.exists_isGreatest σ.1.finite_toSet hch.1).choose
    have hpmax' := (hch.2.exists_isGreatest σ.1.finite_toSet hch.1).choose_spec
    let mapS : StandardSimplex σ.1 → StandardSimplex pmax'.1.1 := fun y ↦
      ⟨bipartiteFstVal y.1, bipartiteFstVal_mem_standardSimplex (StandardSimplex.nonneg y)
        (StandardSimplex.sum_eq_one y) fun _ hp ↦ hpmax'.2 (StandardSimplex.support_subset y hp)⟩
    have hmapS : Continuous mapS := by
      refine continuous_induced_rng.mpr (continuous_pi fun v ↦ ?_)
      have hcoe : Continuous (fun y : StandardSimplex σ.1 ↦ (y.1 : BipartitePoset G → ℝ)) :=
        continuous_induced_dom
      have heq : (fun y : StandardSimplex σ.1 ↦ (mapS y).1 v) = fun y ↦ ∑ p ∈ σ.1, y.1 p *
          faceBarycenter (⊤ : AbstractSimplicialComplex V)
            ⟨p.1.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr p.2.1⟩ v :=
        funext fun y ↦ by
          simp only [mapS, bipartiteFstVal]
          rw [Finsupp.sum_of_support_subset _ (StandardSimplex.support_subset y) _
            (fun _ _ ↦ by simp), Finset.sum_apply']
          simp [Finsupp.smul_apply, smul_eq_mul]
      dsimp only [Function.comp_def]; rw [heq]
      exact continuous_finsetSum σ.1 fun p _ ↦
        ((continuous_apply p).comp hcoe).mul continuous_const
    exact ((continuous_faceInclusion ⊤
      ⟨pmax'.1.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr pmax'.2.1⟩).comp
      hmapS).congr fun y ↦ Subtype.ext (by simp [mapS])

private lemma bipartiteFstProj_val {V : Type*} (G : SimpleGraph V) (x : BipartiteReal G) :
    (bipartiteFstProj G x).1.1 = bipartiteFstVal x.1 := rfl

lemma mem_bipartiteFstProj_support {V : Type*} {G : SimpleGraph V}
    {x : Realization (orderComplex (BipartitePoset G))} {p : BipartitePoset G}
    (hp : p ∈ x.1.support) : p.1.1 ⊆ (bipartiteFstProj G x).1.1.support := by
  obtain ⟨pmax, _, hgreat, hsupp⟩ := bipartiteFstVal_support_eq x
  rw [bipartiteFstProj_val, hsupp]; exact (hgreat p hp).1

section
variable {V : Type*} {G : SimpleGraph V} {k : ℕ} (c : G.Coloring (Fin (k + 2)))

private noncomputable def colorWeightVec (p : BipartitePoset G) :
    EuclideanSpace ℝ (Fin (k + 2)) :=
  WithLp.toLp 2 fun i ↦
    (if i ∈ p.1.1.image c then ((p.1.1.image c).card : ℝ)⁻¹ else 0) -
    (if i ∈ p.1.2.image c then ((p.1.2.image c).card : ℝ)⁻¹ else 0)

private lemma sum_colorWeightVec (p : BipartitePoset G) : ∑ i, colorWeightVec c p i = 0 := by
  simp only [colorWeightVec, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (p.2.1.image c)).ne'),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (p.2.2.1.image c)).ne'), sub_self]

private noncomputable def colorLinear (x : BipartiteReal G) : EuclideanSpace ℝ (Fin (k + 2)) :=
  x.1.sum fun p r ↦ r • colorWeightVec c p

private lemma continuous_colorLinear : Continuous (colorLinear c) := by
  refine continuous_iff_faceInclusion.mpr fun σ ↦ ?_
  have heq : (colorLinear c ∘ faceInclusion (orderComplex (BipartitePoset G)) σ) =
      fun y : StandardSimplex σ.1 ↦ ∑ p ∈ σ.1, y.1 p • colorWeightVec c p := funext fun y ↦ by
    simp only [Function.comp_apply, colorLinear, faceInclusion_val]
    exact Finsupp.sum_of_support_subset _ (StandardSimplex.support_subset y) _
      (fun _ _ ↦ zero_smul ℝ _)
  rw [heq]
  have hcoe : Continuous (fun y : StandardSimplex σ.1 ↦ (y.1 : BipartitePoset G → ℝ)) :=
    continuous_induced_dom
  exact continuous_finsetSum σ.1 fun p _ ↦ ((continuous_apply p).comp hcoe).smul continuous_const

private lemma colorLinear_bipartiteSwapReal (x : BipartiteReal G) :
    colorLinear c (bipartiteSwapReal G x) = -colorLinear c x := by
  rw [colorLinear, bipartiteSwapReal_val,
    Finsupp.sum_mapDomain_index (fun p ↦ zero_smul ℝ (colorWeightVec c p))
      (fun p r₁ r₂ ↦ add_smul r₁ r₂ (colorWeightVec c p))]
  have hswap : ∀ p, colorWeightVec c (bipartiteSwap p) = -colorWeightVec c p :=
    fun p ↦ by ext i; simp [colorWeightVec, bipartiteSwap]
  simp only [hswap, smul_neg, Finsupp.sum_neg, colorLinear]

private lemma colorLinear_ne_zero (x : BipartiteReal G) : colorLinear c x ≠ 0 := by
  have hchain := mem_orderComplex_iff.mp (support_mem (orderComplex (BipartitePoset G)) x)
  obtain ⟨p₀, hp₀, hleast⟩ := hchain.2.exists_isLeast x.1.support.finite_toSet hchain.1
  obtain ⟨a₀, ha₀⟩ := p₀.2.1
  have hw_pos : ∀ p ∈ x.1.support, 0 < colorWeightVec c p (c a₀) := fun p hp ↦ by
    have hc1 : c a₀ ∈ p.1.1.image c := Finset.mem_image_of_mem c ((hleast hp).1 ha₀)
    have hc2 : c a₀ ∉ p.1.2.image c := fun hmem ↦
      let ⟨b, hb, hcb⟩ := Finset.mem_image.mp hmem
      c.valid (p₀.2.2.2 a₀ ha₀ b ((hleast hp).2 hb)) hcb.symm
    have hcard : 0 < (p.1.1.image c).card := Finset.card_pos.mpr (p.2.1.image c)
    simp only [colorWeightVec, WithLp.ofLp_toLp, hc1, ↓reduceIte, hc2, sub_zero]; positivity
  have hpos_sum : 0 < colorLinear c x (c a₀) := by
    simp only [colorLinear, Finsupp.sum, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul]
    exact Finset.sum_pos' (fun p hp ↦ mul_nonneg (Realization.nonneg _ x p) (hw_pos p hp).le)
      ⟨p₀, hp₀, mul_pos (Realization.pos_of_mem_support _ x hp₀) (hw_pos p₀ hp₀)⟩
  intro h0; rw [h0] at hpos_sum; simp at hpos_sum

end

private noncomputable def onesVec (k : ℕ) : EuclideanSpace ℝ (Fin (k + 2)) :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ)
private noncomputable def orthBasis (k : ℕ) : OrthonormalBasis (Fin (k + 1)) ℝ (ℝ ∙ onesVec k)ᗮ :=
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 2))) = (k + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  OrthonormalBasis.fromOrthogonalSpanSingleton (k + 1) fun h ↦ by
    simpa [onesVec] using congrArg (fun v : EuclideanSpace ℝ (Fin (k + 2)) ↦ v 0) h

private noncomputable def colorProj {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (c : G.Coloring (Fin (k + 2))) : C(BipartiteReal G, EuclideanSpace ℝ (Fin (k + 1))) where
  toFun x := (orthBasis k).repr ⟨colorLinear c x, by
    have hsum : ∑ i : Fin (k + 2), colorLinear c x i = 0 := by
      simp only [colorLinear, Finsupp.sum, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun p _ ↦ by
        rw [← Finset.mul_sum]; change x.1 p * ∑ i, colorWeightVec c p i = 0
        rw [sum_colorWeightVec, mul_zero]
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, PiLp.inner_apply]
    simpa [onesVec] using hsum⟩
  continuous_toFun := (orthBasis k).repr.continuous.comp ((continuous_colorLinear c).subtype_mk _)

private lemma colorProj_ne_zero {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (c : G.Coloring (Fin (k + 2))) (x : BipartiteReal G) : colorProj c x ≠ 0 := fun hx ↦
  colorLinear_ne_zero c x (congrArg Subtype.val
    ((orthBasis k).repr.injective (hx.trans (map_zero (orthBasis k).repr).symm)))

/-- Continuous $\mathbb{Z}/2\mathbb{Z}$-equivariant map from `|orderComplex (BipartitePoset G)|`
to `AntipodalSphere (k + 1)` induced by a `(k + 2)`-coloring `c : G.Coloring (Fin (k + 2))`. -/
noncomputable def coloringSphereMap {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (c : G.Coloring (Fin (k + 2))) :
    C(Realization (orderComplex (BipartitePoset G)), AntipodalSphere (k + 1)) where
  toFun x := ⟨‖colorProj c x‖⁻¹ • colorProj c x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (colorProj_ne_zero c x))]⟩
  continuous_toFun := (((colorProj c).continuous.norm.inv₀
    fun x ↦ norm_ne_zero_iff.mpr (colorProj_ne_zero c x)).smul
    (colorProj c).continuous).subtype_mk _

lemma coloringSphereMap_bipartiteSwapReal {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (c : G.Coloring (Fin (k + 2))) (x : Realization (orderComplex (BipartitePoset G))) :
    coloringSphereMap c (bipartiteSwapReal G x) =
      Multiplicative.ofAdd (1 : ZMod 2) • coloringSphereMap c x := by
  have hproj : colorProj c (bipartiteSwapReal G x) = -colorProj c x := by
    change (orthBasis k).repr ⟨colorLinear c (bipartiteSwapReal G x), _⟩ =
      -(orthBasis k).repr ⟨colorLinear c x, _⟩
    rw [← map_neg]
    exact congrArg (orthBasis k).repr (Subtype.ext (colorLinear_bipartiteSwapReal c x))
  have hL : (coloringSphereMap c (bipartiteSwapReal G x)).1 =
      ‖colorProj c (bipartiteSwapReal G x)‖⁻¹ • colorProj c (bipartiteSwapReal G x) := rfl
  have hR : (coloringSphereMap c x).1 = ‖colorProj c x‖⁻¹ • colorProj c x := rfl
  ext i
  rw [AntipodalSphere.val_smul_apply, AntipodalSphere.zmod2Sign_def,
    AntipodalSphere.zmod2SignInt_gen, hL, hR, hproj, norm_neg, smul_neg, PiLp.neg_apply]; simp

end BipartitePoset

/-! ### 4. Inductive Antipodal Map Construction and Lovász's Theorem -/

section LovaszTheorem

private noncomputable abbrev UnitBall (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
private noncomputable abbrev UnitSphere (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
private noncomputable abbrev SimpMap {α β : Type*} [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) :=
  PreAbstractSimplicialComplex.SimplicialMap K L
private noncomputable abbrev BarySub {α : Type*} (K : AbstractSimplicialComplex α) :=
  TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K.toPreAbstractSimplicialComplex

private noncomputable def unitSpherePt {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ ≠ 0) :
    AntipodalSphere n := ⟨‖v‖⁻¹ • v, by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hv]⟩

private noncomputable def tailBall {n : ℕ} (y : AntipodalSphere (n + 2)) : UnitBall (n + 1) :=
  ⟨AntipodalSphere.euclideanTail y.1, mem_closedBall_zero_iff.mpr <| by
    have hsq := AntipodalSphere.head_sq_add_norm_tail_sq y
    have h1 : ‖AntipodalSphere.euclideanTail y.1‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (y.1 0)]
    nlinarith [norm_nonneg (AntipodalSphere.euclideanTail y.1)]⟩

private lemma reflectEquivariantStep {V : Type*} (G : SimpleGraph V) {l : ℕ}
    (g : C(AntipodalSphere (l + 1), BipartiteReal G))
    (hg_anti : ∀ u, g (Multiplicative.ofAdd (1 : ZMod 2) • u) = bipartiteSwapReal G (g u))
    (Gplus : C(UnitBall (l + 1), BipartiteReal G))
    (hGplus : ∀ x : UnitSphere (l + 1), Gplus ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = g x) :
    ∃ g' : C(AntipodalSphere (l + 2), BipartiteReal G),
      ∀ y, g' (Multiplicative.ofAdd (1 : ZMod 2) • y) = bipartiteSwapReal G (g' y) := by
  let γ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let fn (y : AntipodalSphere (l + 2)) : BipartiteReal G :=
    if 0 ≤ y.1 0 then Gplus (tailBall y) else bipartiteSwapReal G (Gplus (tailBall (γ • y)))
  have htail : Continuous (tailBall (n := l)) :=
    (AntipodalSphere.continuous_euclideanTail.comp AntipodalSphere.continuous_val).subtype_mk _
  have heq_eq : ∀ y : AntipodalSphere (l + 2), 0 = y.1 0 →
      Gplus (tailBall y) = bipartiteSwapReal G (Gplus (tailBall (γ • y))) := fun y hy0 ↦ by
    have hnorm : ‖AntipodalSphere.euclideanTail y.1‖ = 1 := by
      have hsq := AntipodalSphere.head_sq_add_norm_tail_sq y
      rw [← hy0, zero_pow two_ne_zero, zero_add] at hsq
      nlinarith [norm_nonneg (AntipodalSphere.euclideanTail y.1)]
    let u : AntipodalSphere (l + 1) :=
      ⟨AntipodalSphere.euclideanTail y.1, mem_sphere_zero_iff_norm.mpr hnorm⟩
    have hsm : tailBall (γ • y) = ⟨(γ • u).1, Metric.sphere_subset_closedBall (γ • u).2⟩ := by
      apply Subtype.ext; change AntipodalSphere.euclideanTail (γ • y).1 = (γ • u).1
      rw [AntipodalSphere.val_smul, AntipodalSphere.val_smul, AntipodalSphere.zmod2Sign_def,
        AntipodalSphere.zmod2SignInt_gen, AntipodalSphere.euclideanTail_smul]
    rw [show Gplus (tailBall y) = g u from hGplus u,
      show Gplus (tailBall (γ • y)) = g (γ • u) from hsm ▸ hGplus (γ • u),
      hg_anti u, bipartiteSwapReal_bipartiteSwapReal]
  refine ⟨⟨fn, continuous_if_le continuous_const
    ((EuclideanSpace.proj 0).continuous.comp AntipodalSphere.continuous_val)
    (Gplus.continuous.comp htail).continuousOn
    ((bipartiteSwapReal G).continuous.comp (Gplus.continuous.comp (htail.comp
      (continuous_const_smul γ)))).continuousOn heq_eq⟩, fun y ↦ ?_⟩
  have hdouble : γ • (γ • y) = y := by ext i; simp [γ, AntipodalSphere.zmod2Sign_def]
  have hcoord : (γ • y).1 0 = -y.1 0 := by
    rw [AntipodalSphere.val_smul_apply, AntipodalSphere.zmod2Sign_def]
    simp [γ, AntipodalSphere.zmod2SignInt_gen]
  change fn (γ • y) = bipartiteSwapReal G (fn y); dsimp only [fn]
  rcases lt_trichotomy 0 (y.1 0) with hpos | hzero | hneg
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)), hdouble,
      ite_eq_left_iff.mpr (fun h ↦ absurd hpos.le h)]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hzero.le h), heq_eq (γ • y) (by linarith), hdouble]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith) h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hneg)),
      bipartiteSwapReal_bipartiteSwapReal]

private lemma glueBallHomotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {l : ℕ}
    {g : C(AntipodalSphere (l + 1), X)} {gQ : C(AntipodalSphere (l + 1), Y)}
    {q incl : C(Y, X)} (H : ContinuousMap.Homotopy q incl) (hincl : ∀ x, incl (gQ x) = g x)
    (liftF : C(UnitBall (l + 1), X))
    (hmatch : ∀ x : UnitSphere (l + 1),
      liftF ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = q (gQ ⟨x.1, x.2⟩)) :
    ∃ Gplus : C(UnitBall (l + 1), X), ∀ x : UnitSphere (l + 1),
      Gplus ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = g ⟨x.1, x.2⟩ := by
  classical
  let innerPt (z : UnitBall (l + 1)) : UnitBall (l + 1) :=
    ⟨(max 1 (2 * ‖z.1‖))⁻¹ • ((2 : ℝ) • z.1), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hm : 0 < max 1 (2 * ‖z.1‖) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [abs_of_pos (inv_pos.mpr hm), abs_of_pos (by norm_num : (0 : ℝ) < 2), inv_mul_eq_div]
      exact (div_le_one hm).mpr (le_max_right _ _)⟩
  have hinner_cont : Continuous innerPt := Continuous.subtype_mk
    (((continuous_const.max (continuous_const.mul continuous_subtype_val.norm)).inv₀
      fun z ↦ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne').smul
      ((continuous_const (y := (2 : ℝ))).smul continuous_subtype_val)) _
  let outerT (z : UnitBall (l + 1)) : unitInterval :=
    ⟨max 0 (min 1 (2 * ‖z.1‖ - 1)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have houterT_cont : Continuous outerT := (continuous_const.max (continuous_const.min
    ((continuous_const.mul continuous_subtype_val.norm).sub continuous_const))).subtype_mk _
  let outerFn (z : UnitBall (l + 1)) : X :=
    if hz : 1 / 2 ≤ ‖z.1‖ then H (outerT z, gQ (unitSpherePt z.1 (by linarith)))
    else liftF ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have houter_cont : ContinuousOn outerFn {z | 1 / 2 ≤ ‖z.1‖} := by
    rw [continuousOn_iff_continuous_domRestrict]
    let domMap : {z : UnitBall (l + 1) // 1 / 2 ≤ ‖z.1‖} → X :=
      fun z ↦ H (outerT z.1, gQ (unitSpherePt z.1.1 (by linarith [z.2])))
    have hdom : Continuous domMap :=
      H.continuous.comp ((houterT_cont.comp continuous_subtype_val).prodMk
        (gQ.continuous.comp (Continuous.subtype_mk
          (((continuous_subtype_val.comp continuous_subtype_val).norm.inv₀
            fun z ↦ ne_of_gt (lt_of_lt_of_le (by norm_num) z.2)).smul
            (continuous_subtype_val.comp continuous_subtype_val)) _)))
    exact hdom.congr fun z ↦ by
      dsimp only [Set.domRestrict, outerFn, domMap]; split_ifs with h
      · rfl
      · exact absurd z.2 h
  let GplusFn (z : UnitBall (l + 1)) : X := if ‖z.1‖ ≤ 1 / 2 then liftF (innerPt z) else outerFn z
  have hGplus_cont : Continuous GplusFn := by
    refine continuous_if_le continuous_subtype_val.norm continuous_const
      (liftF.continuous.comp hinner_cont).continuousOn houter_cont fun z hz ↦ ?_
    have hm : max 1 (2 * ‖z.1‖) = 1 := max_eq_left (by linarith)
    have ht0 : outerT z = 0 := Subtype.ext (by simp [outerT, hz])
    let u2 : UnitSphere (l + 1) := ⟨(2 : ℝ) • z.1, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hz]; norm_num)⟩
    have hin : innerPt z = ⟨u2.1, Metric.sphere_subset_closedBall u2.2⟩ := by
      apply Subtype.ext; change (max 1 (2 * ‖z.1‖))⁻¹ • ((2 : ℝ) • z.1) = (2 : ℝ) • z.1
      rw [hm]; simp
    have hsph : unitSpherePt z.1 (by linarith) = ⟨u2.1, u2.2⟩ :=
      Subtype.ext (by simp [unitSpherePt, hz, u2])
    have houter_eq : outerFn z = H (outerT z, gQ (unitSpherePt z.1 (by linarith))) := by
      dsimp only [outerFn]; split_ifs with h
      · rfl
      · exact absurd hz.ge h
    exact (congrArg liftF hin).trans ((hmatch u2).trans
      ((H.apply_zero _).symm.trans (by rw [houter_eq, ht0, hsph])))
  refine ⟨⟨GplusFn, hGplus_cont⟩, fun x ↦ ?_⟩
  have hxnorm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hnot : ¬ ‖(⟨x.1, Metric.sphere_subset_closedBall x.2⟩ : UnitBall (l + 1)).1‖ ≤ 1 / 2 := by
    change ¬ ‖x.1‖ ≤ 1 / 2; linarith
  have ht1 : outerT ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = 1 :=
    Subtype.ext (by simp [outerT, hxnorm]; norm_num)
  have hx1 : unitSpherePt x.1 (by linarith) = ⟨x.1, x.2⟩ :=
    Subtype.ext (by simp [unitSpherePt, hxnorm])
  have houter_x : outerFn ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ =
      H (outerT ⟨x.1, Metric.sphere_subset_closedBall x.2⟩, gQ ⟨x.1, x.2⟩) := by
    dsimp only [outerFn]; split_ifs with h
    · rw [hx1]
    · exact absurd (by linarith : 1 / 2 ≤ ‖x.1‖) h
  change GplusFn ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = g ⟨x.1, x.2⟩; dsimp only [GplusFn]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), houter_x, ht1]
  exact (H.apply_one _).trans (hincl ⟨x.1, x.2⟩)

private lemma extendBallFromBipartite {V : Type*} (G : SimpleGraph V) {k l : ℕ}
    (hk : IsKConnected k (neighborhoodPrecomplex G).Realization) (hl : l ≤ k)
    (g : C(AntipodalSphere (l + 1), BipartiteReal G)) :
    ∃ Gplus : C(UnitBall (l + 1), BipartiteReal G), ∀ x : UnitSphere (l + 1),
      Gplus ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = g x := by
  classical
  obtain ⟨F, hF⟩ := hk.2 l hl ((bipartiteFstProj G).comp g)
  let _ : CompactSpace (UnitBall (l + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨U, hU⟩ := exists_finset_support_subset_of_isCompact
    (K := (⊤ : AbstractSimplicialComplex V)) (s := Set.range fun z ↦ (F z).1)
    (isCompact_range (continuous_subtype_val.comp F.continuous))
  obtain ⟨S_P0, hS_P0⟩ := exists_finset_support_subset_of_isCompact
    (K := orderComplex (BipartitePoset G)) (s := Set.range g) (isCompact_range g.continuous)
  let S_P : Finset (BipartitePoset G) := S_P0.filter (fun p ↦ p.1.1 ⊆ U)
  have hS_P : ∀ x, (g x).1.support ⊆ S_P := fun x p hp ↦ Finset.mem_filter.mpr
    ⟨hS_P0 (g x) ⟨x, rfl⟩ hp, fun v hv ↦ by
      have hv1 : v ∈ (bipartiteFstProj G (g x)).1.1.support := mem_bipartiteFstProj_support hp hv
      rw [← show F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = bipartiteFstProj G (g x) from
        hF ⟨x.1, x.2⟩] at hv1
      exact hU (F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩).1 ⟨_, rfl⟩ hv1⟩
  let commonNbr (σ : Finset V) : Finset V :=
    if h : σ ∈ neighborhoodPrecomplex G then {(mem_neighborhoodPrecomplex_iff.mp h).2.choose}
    else ∅
  let W₀ : Finset V :=
    U ∪ S_P.biUnion (fun p ↦ p.1.1 ∪ p.1.2) ∪ U.powerset.biUnion commonNbr
  let nbrW (A : Finset V) : Finset V := W₀.filter fun w ↦ ∀ a ∈ A, G.Adj a w
  have hS_P_W₀ : ∀ p ∈ S_P, p.1.2 ⊆ W₀ := fun p hp w hw ↦ Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_union_right _ hw⟩))
  have hcommon_W₀ : ∀ {σ : Finset V}, σ ⊆ U → σ ∈ neighborhoodPrecomplex G →
      (nbrW σ).Nonempty := fun {σ} hσU hσ ↦
    ⟨(mem_neighborhoodPrecomplex_iff.mp hσ).2.choose, Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨σ, Finset.mem_powerset.mpr hσU, by
        dsimp [commonNbr]; split_ifs; exact Finset.mem_singleton_self _⟩),
        (mem_neighborhoodPrecomplex_iff.mp hσ).2.choose_spec⟩⟩
  let Ω_U : PreAbstractSimplicialComplex V :=
    { faces := {σ | σ ∈ neighborhoodPrecomplex G ∧ σ ⊆ U}
      isRelLowerSet_faces := fun _ ⟨hσ, hσU⟩ ↦
        let h := (neighborhoodPrecomplex G).isRelLowerSet_faces
        ⟨h.prop_of_mem hσ, fun _ hτσ hτ ↦ ⟨h.mem_of_le hσ hτσ hτ, hτσ.trans hσU⟩⟩ }
  have hΩ_U : Ω_U ≤ (⊤ : AbstractSimplicialComplex V).toPreAbstractSimplicialComplex :=
    fun _ hσ ↦ TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
      ((neighborhoodPrecomplex G).isRelLowerSet_faces.prop_of_mem hσ.1)
  let K_U := Ω_U.vertexComplex
  let F_to : C(UnitBall (l + 1), {z : Realization (⊤ : AbstractSimplicialComplex V) //
      z.1.support ∈ Ω_U}) := ⟨fun z ↦ ⟨(F z).1, (F z).2, hU (F z).1 ⟨z, rfl⟩⟩,
    (continuous_subtype_val.comp F.continuous).subtype_mk _⟩
  let hbary : C(Realization K_U, Realization (BarySub K_U)) :=
    (barycentricSubdivisionRealizationHomeomorph K_U).symm
  let hsubU : C({z : Realization (⊤ : AbstractSimplicialComplex V) // z.1.support ∈ Ω_U},
      Realization K_U) := (subcomplexPolyhedronHomeomorph hΩ_U).symm
  let F_sub := hbary.comp (hsubU.comp F_to)
  let ψ : TauCeti.SetLike.Face K_U →o BipartitePoset G :=
    { toFun := fun σ ↦
        have hσ : σ.1.image Subtype.val ∈ Ω_U := σ.2
        ⟨(σ.1.image Subtype.val, nbrW (σ.1.image Subtype.val)),
          (neighborhoodPrecomplex G).isRelLowerSet_faces.prop_of_mem hσ.1,
          hcommon_W₀ hσ.2 hσ.1, fun a _ b hb ↦ (Finset.mem_filter.mp hb).2 a ‹_›⟩
      monotone' := fun _ _ hστ ↦ ⟨Finset.image_mono _ hστ, fun w hw ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hw).1, fun a ha ↦
          (Finset.mem_filter.mp hw).2 a (Finset.image_mono _ hστ ha)⟩⟩ }
  let ψ_bary : SimpMap (BarySub K_U).toPreAbstractSimplicialComplex
      (orderComplex (BipartitePoset G)).toPreAbstractSimplicialComplex :=
    { toFun := ψ, map_face' := fun ρ hρ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff] at hρ
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff]
        exact ⟨hρ.1.image ψ, by
          simpa only [Finset.coe_image] using ψ.monotone.isChain_image hρ.2⟩ }
  let Ω_Q : PreAbstractSimplicialComplex (BipartitePoset G) :=
    { faces := {τ | τ ∈ orderComplex (BipartitePoset G) ∧ τ ⊆ S_P}
      isRelLowerSet_faces := fun _ ⟨hτ, hτS⟩ ↦
        let h := (orderComplex (BipartitePoset G)).isRelLowerSet_faces
        ⟨h.prop_of_mem hτ, fun _ hρτ hρ ↦ ⟨h.mem_of_le hτ hρτ hρ, hρτ.trans hτS⟩⟩ }
  have hΩ_Q : Ω_Q ≤ (orderComplex (BipartitePoset G)).toPreAbstractSimplicialComplex :=
    fun _ h ↦ h.1
  let ι_Q : SimpMap Ω_Q.vertexComplex.toPreAbstractSimplicialComplex
      (orderComplex Ω_Q.vertices).toPreAbstractSimplicialComplex :=
    { toFun := id, map_face' := fun τ hτ ↦ by
        rw [Finset.image_id, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          mem_orderComplex_iff']
        have hτ' := mem_orderComplex_iff'.mp hτ.1
        exact ⟨Finset.image_nonempty.mp hτ'.1, fun p hp q hq ↦
          hτ'.2 p.1 (Finset.mem_image_of_mem _ hp) q.1 (Finset.mem_image_of_mem _ hq)⟩ }
  let hsubQ : C({z : BipartiteReal G // z.1.support ∈ Ω_Q}, Realization Ω_Q.vertexComplex) :=
    (subcomplexPolyhedronHomeomorph hΩ_Q).symm
  let g_Q : C(AntipodalSphere (l + 1), Realization (orderComplex Ω_Q.vertices)) :=
    ι_Q.realizationMap.comp (hsubQ.comp
      ⟨fun x ↦ ⟨g x, support_mem _ (g x), hS_P x⟩, g.continuous.subtype_mk _⟩)
  let incl_Q : Ω_Q.vertices →o BipartitePoset G := ⟨Subtype.val, fun _ _ h ↦ h⟩
  let q_Q : Ω_Q.vertices →o BipartitePoset G :=
    { toFun := fun p ↦ ⟨(p.1.1.1, nbrW p.1.1.1), p.1.2.1,
        let ⟨w, hw⟩ := p.1.2.2.1
        ⟨w, Finset.mem_filter.mpr ⟨hS_P_W₀ p.1 (Finset.singleton_subset_iff.mp p.2.2) hw,
          fun a ha ↦ p.1.2.2.2 a ha w hw⟩⟩,
        fun a _ b hb ↦ (Finset.mem_filter.mp hb).2 a ‹_›⟩
      monotone' := fun _ _ h12 ↦ ⟨h12.1, fun w hw ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hw).1, fun a ha ↦ (Finset.mem_filter.mp hw).2 a (h12.1 ha)⟩⟩ }
  have hq_le : ∀ p : Ω_Q.vertices, q_Q p ≤ incl_Q p := fun p ↦ ⟨Subset.rfl, fun w hw ↦
    Finset.mem_filter.mpr ⟨hS_P_W₀ p.1 (Finset.singleton_subset_iff.mp p.2.2) hw,
      fun a ha ↦ p.1.2.2.2 a ha w hw⟩⟩
  have hincl_gQ : ∀ x, (orderComplexMap incl_Q).realizationMap (g_Q x) = g x := fun x ↦ by
    have hcomp : (orderComplexMap incl_Q).comp ι_Q =
        PreAbstractSimplicialComplex.vertexComplexInclusion (orderComplex (BipartitePoset G))
          hΩ_Q := DFunLike.ext _ _ fun _ ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply, coe_orderComplexMap]; rfl
    change (orderComplexMap incl_Q).realizationMap (ι_Q.realizationMap _) = g x
    rw [← ContinuousMap.comp_apply (orderComplexMap incl_Q).realizationMap ι_Q.realizationMap,
      ← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp, hcomp]
    exact congrArg (fun m : C(_, _) ↦ m _)
      (vertexComplexInclusion_realizationMap_comp_symm
        (K := orderComplex (BipartitePoset G)) hΩ_Q)
  have hp_mem_ΩU : ∀ p : Ω_Q.vertices, p.1.1.1 ∈ Ω_U := fun p ↦
    ⟨mem_neighborhoodPrecomplex_iff.mpr (let ⟨w, hw⟩ := p.1.2.2.1;
        ⟨p.1.2.1, w, fun a ha ↦ p.1.2.2.2 a ha w hw⟩),
      (Finset.mem_filter.mp (Finset.singleton_subset_iff.mp p.2.2)).2⟩
  have hsub_img : ∀ p : Ω_Q.vertices,
      (p.1.1.1.subtype (· ∈ Ω_U.vertices)).image Subtype.val = p.1.1.1 := fun p ↦ by
    ext v; simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun hv ↦
      ⟨PreAbstractSimplicialComplex.mem_vertices_of_mem (hp_mem_ΩU p) hv, hv⟩⟩
  let φ : Ω_Q.vertices →o TauCeti.SetLike.Face K_U :=
    { toFun := fun p ↦ ⟨p.1.1.1.subtype (· ∈ Ω_U.vertices), by
        rw [PreAbstractSimplicialComplex.mem_vertexComplex, hsub_img p]; exact hp_mem_ΩU p⟩
      monotone' := fun _ _ h12 _ hv ↦ Finset.mem_subtype.mpr (h12.1 (Finset.mem_subtype.mp hv)) }
  let φ_bary : SimpMap (orderComplex Ω_Q.vertices).toPreAbstractSimplicialComplex
      (BarySub K_U).toPreAbstractSimplicialComplex :=
    { toFun := φ, map_face' := fun τ hτ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff]
          at hτ
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff]
        refine ⟨hτ.1.image φ, fun σ₁ h₁ σ₂ h₂ _ ↦ ?_⟩
        rw [Finset.mem_coe, Finset.mem_image] at h₁ h₂
        obtain ⟨p₁, hp₁, rfl⟩ := h₁; obtain ⟨p₂, hp₂, rfl⟩ := h₂
        exact (hτ.2.total hp₁ hp₂).imp (fun h ↦ show (φ p₁).1 ⊆ (φ p₂).1 from φ.monotone h)
          (fun h ↦ show (φ p₂).1 ⊆ (φ p₁).1 from φ.monotone h) }
  have hψφ : ψ_bary.comp φ_bary = orderComplexMap q_Q := DFunLike.ext _ _ fun p ↦ by
    rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply, coe_orderComplexMap]
    apply Subtype.ext; apply Prod.ext
    · exact hsub_img p
    · have himg : (φ p).1.image Subtype.val = p.1.1.1 := hsub_img p
      change nbrW ((φ p).1.image Subtype.val) = nbrW p.1.1.1; rw [himg]
  have hmatch : ∀ x : UnitSphere (l + 1),
      (ψ_bary.realizationMap.comp F_sub) ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ =
        (orderComplexMap q_Q).realizationMap (g_Q ⟨x.1, x.2⟩) := fun x ↦ by
    let xB : UnitBall (l + 1) := ⟨x.1, Metric.sphere_subset_closedBall x.2⟩
    let xA : AntipodalSphere (l + 1) := ⟨x.1, x.2⟩
    rw [← hψφ, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
      ContinuousMap.comp_apply, ContinuousMap.comp_apply]
    change ψ_bary.realizationMap (F_sub xB) =
      ψ_bary.realizationMap (φ_bary.realizationMap (g_Q xA))
    congr 1; apply barycentricSubdivisionRealizationMap_injective K_U
    have hL : barycentricSubdivisionRealizationMap K_U (F_sub xB) =
        (subcomplexPolyhedronHomeomorph hΩ_U).symm (F_to xB) := by
      dsimp only [F_sub, hbary, hsubU, ContinuousMap.comp_apply]
      rw [← barycentricSubdivisionRealizationHomeomorph_apply]
      exact (barycentricSubdivisionRealizationHomeomorph K_U).apply_symm_apply _
    rw [hL]; apply Subtype.ext; apply Finsupp.mapDomain_injective Subtype.val_injective
    have hFx : F xB = bipartiteFstProj G (g xA) := hF x
    have hL_val : Finsupp.mapDomain Subtype.val
        ((subcomplexPolyhedronHomeomorph hΩ_U).symm (F_to xB)).1 =
        (bipartiteFstProj G (g xA)).1.1 := by
      have h1 := congrArg (fun m : C(_, _) ↦ (m (F_to xB)).1)
        (vertexComplexInclusion_realizationMap_comp_symm hΩ_U)
      rw [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass, ContinuousMap.subtypeVal_apply,
        PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
        PreAbstractSimplicialComplex.coe_vertexComplexInclusion] at h1
      simpa only [F_to, ContinuousMap.coe_mk, hFx] using h1
    have hg_eq : (g xA).1 = Finsupp.mapDomain Subtype.val (g_Q xA).1 := by
      have h := congrArg Subtype.val (hincl_gQ xA)
      rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap] at h
      exact h.symm
    let fb : BipartitePoset G → V →₀ ℝ := fun p ↦ faceBarycenter (⊤ : AbstractSimplicialComplex V)
      ⟨p.1.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr p.2.1⟩
    rw [hL_val, bipartiteFstProj_val, bipartiteFstVal, hg_eq]
    change (Finsupp.mapDomain Subtype.val (g_Q xA).1).sum (fun p r ↦ r • fb p) = _
    rw [Finsupp.sum_mapDomain_index (fun p ↦ zero_smul ℝ (fb p))
      (fun p r₁ r₂ ↦ add_smul r₁ r₂ (fb p)), barycentricSubdivisionRealizationMap_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      barycentricSubdivisionLinearMap_eq_linearCombination, Finsupp.linearCombination_apply,
      Finsupp.sum_mapDomain_index (fun i ↦ zero_smul ℝ (K_U.faceBarycenter i))
        (fun i r₁ r₂ ↦ add_smul r₁ r₂ (K_U.faceBarycenter i))]
    ext v; by_cases hv : ∃ u : Ω_U.vertices, u.1 = v
    · obtain ⟨u, rfl⟩ := hv
      rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective,
        Finsupp.sum, Finsupp.sum, Finset.sum_apply', Finset.sum_apply']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hcard : (φ p).1.card = p.1.1.1.card :=
        (Finset.card_image_of_injective (φ p).1 Subtype.val_injective).symm.trans
          (congrArg Finset.card (hsub_img p))
      have hu_mem : u ∈ (φ p).1 ↔ u.1 ∈ p.1.1.1 := Finset.mem_subtype
      change (g_Q xA).1 p * fb p.1 u.1 = (g_Q xA).1 p * faceBarycenter K_U (φ p) u
      congr 1; simp only [fb, faceBarycenter_apply]
      split_ifs with h1 h2 h3
      · rw [hcard]
      · exact absurd (hu_mem.mpr h1) h2
      · exact absurd (hu_mem.mp h3) h1
      · rfl
    · rw [Finsupp.mapDomain_of_notMem_range _ v hv, Finsupp.sum, Finset.sum_apply']
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hv_not : v ∉ p.1.1.1 := fun hmem ↦ hv
        ⟨⟨v, PreAbstractSimplicialComplex.mem_vertices_of_mem (hp_mem_ΩU p) hmem⟩, rfl⟩
      simp [fb, hv_not]
  exact glueBallHomotopy (orderComplexMonotoneHomotopy q_Q incl_Q hq_le) hincl_gQ
    (ψ_bary.realizationMap.comp F_sub) hmatch

private lemma exists_equivariant_sphere_map_bipartitePoset {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (hk : IsKConnected k (neighborhoodPrecomplex G).Realization) :
    ∀ l ≤ k + 1, ∃ g : C(AntipodalSphere (l + 1), BipartiteReal G),
      ∀ x, g (Multiplicative.ofAdd (1 : ZMod 2) • x) = bipartiteSwapReal G (g x) := by
  intro l hl; induction l with
  | zero =>
    obtain ⟨y₀⟩ := hk.1
    obtain ⟨hne, w₀, hw₀⟩ := mem_neighborhoodPrecomplex_iff.mp y₀.2
    let p₀ : BipartitePoset G := ⟨(y₀.1.1.support, {w₀}), hne, Finset.singleton_nonempty w₀,
      fun a ha b hb ↦ by rw [Finset.mem_singleton.mp hb]; exact hw₀ a ha⟩
    let pick (z : Multiplicative (ZMod 2)) : BipartiteReal G :=
      if z = 1 then vertex (orderComplex (BipartitePoset G)) p₀
      else vertex (orderComplex (BipartitePoset G)) (bipartiteSwap p₀)
    refine ⟨⟨pick ∘ AntipodalSphere.sphereToZMod2Fun,
      continuous_of_discreteTopology.comp AntipodalSphere.continuous_sphereToZMod2Fun⟩,
      fun x ↦ ?_⟩
    change pick (AntipodalSphere.sphereToZMod2Fun (Multiplicative.ofAdd (1 : ZMod 2) • x)) =
      bipartiteSwapReal G (pick (AntipodalSphere.sphereToZMod2Fun x))
    rw [AntipodalSphere.sphereToZMod2Fun_smul]
    rcases eq_or_ne (AntipodalSphere.sphereToZMod2Fun x) 1 with h | h
    · have hne1 : Multiplicative.ofAdd (1 : ZMod 2) • AntipodalSphere.sphereToZMod2Fun x ≠ 1 := by
        rw [h]; decide
      simp only [pick, ite_eq_right_iff.mpr (fun he ↦ absurd he hne1),
        ite_eq_left_iff.mpr (fun he ↦ absurd h he), bipartiteSwapReal_vertex]
    · have heq1 : Multiplicative.ofAdd (1 : ZMod 2) • AntipodalSphere.sphereToZMod2Fun x = 1 := by
        rw [_root_.eq_ofAdd_one_of_ne_one h]; decide
      simp only [pick, ite_eq_left_iff.mpr (fun he ↦ absurd heq1 he),
        ite_eq_right_iff.mpr (fun he ↦ absurd he h), bipartiteSwapReal_vertex,
        bipartiteSwap_bipartiteSwap]
  | succ l ih =>
    obtain ⟨g, hg⟩ := ih (Nat.le_of_succ_le hl)
    obtain ⟨Gplus, hGplus⟩ := extendBallFromBipartite G hk (Nat.le_of_succ_le_succ hl) g
    exact reflectEquivariantStep G g hg Gplus hGplus

/-- If `|(neighborhoodPrecomplex G)|` is `k`-connected, then `G` is not `(k + 2)`-colorable. -/
theorem not_colorable_of_isKConnected {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : IsKConnected k (neighborhoodPrecomplex G).Realization) : ¬ G.Colorable (k + 2) := by
  rintro ⟨c⟩
  obtain ⟨g, hg⟩ := exists_equivariant_sphere_map_bipartitePoset G hk (k + 1) le_rfl
  exact no_antipodal_map_sphere_succ (k + 1) ((coloringSphereMap c).comp g)
    ((coloringSphereMap c).continuous.comp g.continuous) fun γ x ↦ by
      rcases eq_or_ne γ 1 with rfl | hγ
      · simp
      · rw [_root_.eq_ofAdd_one_of_ne_one hγ, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
          hg x, coloringSphereMap_bipartiteSwapReal]

/-- **Lovász's Theorem**: if the realization of the neighborhood precomplex of `G` is
`k`-connected, then `χ(G) ≥ k + 3`. -/
theorem lovasz_chromaticNumber_ge {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : IsKConnected k (neighborhoodPrecomplex G).Realization) :
    ((k + 3 : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  rw [SimpleGraph.le_chromaticNumber_iff_colorable]
  intro m hm; by_contra! hlt
  exact not_colorable_of_isKConnected hk (hm.mono (Nat.lt_succ_iff.mp hlt))

/-- **Lovász's Theorem** on the abstract simplicial complex `neighborhoodComplex G hG` for graphs
with no isolated vertices. -/
theorem lovasz_chromaticNumber_ge_of_neighborhoodComplex {V : Type*} {G : SimpleGraph V}
    (hG : ∀ v : V, ∃ w : V, G.Adj v w) {k : ℕ}
    (hk : IsKConnected k (neighborhoodComplex G hG).Realization) :
    ((k + 3 : ℕ) : ℕ∞) ≤ G.chromaticNumber :=
  lovasz_chromaticNumber_ge
    (IsKConnected.of_homeomorph (neighborhoodComplexRealizationHomeomorph G hG) hk)

end LovaszTheorem

end Papers.arxiv_2206_07525
