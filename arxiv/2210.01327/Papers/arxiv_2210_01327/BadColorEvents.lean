/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work): Deepak Bal, Alan Frieze, and Paweł Prałat,
"Rainbow spanning trees in randomly coloured $G_{k-out}$", arXiv:2210.01327 (v2),
https://arxiv.org/abs/2210.01327. Copyright © 2022 Deepak Bal, Alan Frieze, and Paweł Prałat.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). This Lean 4 formalization is an
AI-generated adaptation with modifications of the original preprint, provided without warranties
(CC BY 4.0 Section 5) and without endorsement by the authors.
-/

public import Papers.arxiv_2210_01327.Defs
public import PaperLib.Combinatorics.Graph.RainbowSpanningTreeExt

import Papers.arxiv_2210_01327.OutGraphProb
import PaperLib.Combinatorics.Graph.Tree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# FFMS Bad Colour Events $\mathcal{A}_\ell$ in $G_{k,q}(n)$

This module formalizes the Fenner–Frieze–McKay–Suzuki bad colour events $\mathcal{A}_\ell$
from Deepak Bal, Alan Frieze, and Paweł Prałat, *Rainbow spanning trees in randomly coloured
$G_{k-out}$* (`arXiv:2210.01327v2`):

- `badColorEvent`, `badColorEvent_def`, `mem_badColorEvent_iff`: bad colour
  event $\mathcal{A}_\ell$ where some $\ell$-subset of colours yields at least $q - \ell + 2$
  components.
- `rainbowSpanningTree_of_not_mem_badColorEvent`: avoiding
  $\bigcup_{\ell=0}^q \mathcal{A}_\ell$ yields a rainbow spanning tree.
- `badColorEvent_of_le_sub`, `badColorEvent_one_eq_empty`,
  `badColorEvent_two_three_eq_empty_of_k_ge_three`: deterministic vanishing of
  $\mathcal{A}_0$, $\mathcal{A}_1$, and (for $k \ge 3$) $\mathcal{A}_2, \mathcal{A}_3$.
- `hasMonochromaticMultiEdge`, `hasMonochromaticMultiEdge_def`,
  `hasTwoMultiEdgesInThreeColors`, `hasTwoMultiEdgesInThreeColors_def`,
  `no_monochromatic_multiEdge_whp`, `no_two_multiEdges_in_three_colors_whp`,
  `not_mem_badColorEvent_two_three_whp`: parallel-edge colour collisions for $k = 2$ and
  vanishing of $\mathcal{A}_2 \cup \mathcal{A}_3$ w.h.p.
- `not_mem_badColorEvent_q_of_connected`, `not_mem_badColorEvent_q_whp`: vanishing
  of $\mathcal{A}_{q(n)}$ w.h.p. for all $k \ge 2$.

## Source correspondence

- `Rkout.tex` (Section 1, line 238; Section 3, lines 311–338).
  Note on line 337 for $k = 2, q = n - 1$: since each colour appears at least
  $\lfloor 2n / (n - 1) \rfloor = 2$ times, $|I| = 3$ gives $|C_I| \ge 6 \ge 5$, so the source
  inequality holds cleanly.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Graph

namespace Papers.arxiv_2210_01327

open Graph
open scoped Papers.arxiv_2210_01327

/-! ### Part 1: FFMS Bad Colour Events `badColorEvent` -/

section BadColorEvents

/-- The FFMS bad colour event $\mathcal{A}_\ell$: there exists a colour subset $I$ of size $\ell$
whose induced subgraph in $G_{k,q}(n)$ has at least $q - |I| + 2$ connected components. -/
def badColorEvent (n k q ℓ : ℕ) (hq : 0 < q) : Set (ColouredOutConfig n k) :=
  {ω | ∃ I : Finset (Fin q), I.card = ℓ ∧
    q - I.card + 2 ≤
      ((outGraph ω.1).restrict
        ((outGraph ω.1).colorEdges (colouredOutColoring hq ω) (I : Set (Fin q)))).componentCount}

/-- Unfolding characterization of `badColorEvent`. -/
theorem badColorEvent_def (n k q ℓ : ℕ) (hq : 0 < q) :
    badColorEvent n k q ℓ hq =
      {ω | ∃ I : Finset (Fin q), I.card = ℓ ∧
        q - I.card + 2 ≤
          ((outGraph ω.1).restrict
            ((outGraph ω.1).colorEdges (colouredOutColoring hq ω)
              (I : Set (Fin q)))).componentCount} := rfl

/-- Membership characterization of `badColorEvent`. -/
@[simp, grind =]
theorem mem_badColorEvent_iff {n k q ℓ : ℕ} (hq : 0 < q) (ω : ColouredOutConfig n k) :
    ω ∈ badColorEvent n k q ℓ hq ↔
      ∃ I : Finset (Fin q), I.card = ℓ ∧
        q - I.card + 2 ≤
          ((outGraph ω.1).restrict
            ((outGraph ω.1).colorEdges (colouredOutColoring hq ω)
              (I : Set (Fin q)))).componentCount := Iff.rfl

/-- Avoiding $\bigcup_{\ell=0}^q \mathcal{A}_\ell$ guarantees a rainbow spanning tree in
$G_{k,q}(n)$. -/
theorem rainbowSpanningTree_of_not_mem_badColorEvent {n k q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (ω : ColouredOutConfig n k)
    (hnot : ω ∉ ⋃ ℓ ∈ Finset.range (q + 1), badColorEvent n k q ℓ hq) :
    (outGraph ω.1).HasRainbowSpanningTree (colouredOutColoring hq ω) := by
  have _ : Finite V(outGraph ω.1) := finite_vertexSet_outGraph ω.1
  have _ : Finite E(outGraph ω.1) := finite_edgeSet_outGraph ω.1
  have hVne : V(outGraph ω.1).Nonempty := by
    rw [vertexSet_outGraph]; exact ⟨⟨0, hn⟩, Set.mem_univ _⟩
  rw [hasRainbowSpanningTree_iff_fintype hVne]
  intro I; by_contra hlt; push Not at hlt
  have hIcard : I.card ≤ q := by simpa [Fintype.card_fin] using I.card_le_univ
  rw [Fintype.card_fin] at hlt
  exact hnot (Set.mem_biUnion (Finset.mem_range.mpr (by omega)) ⟨I, rfl, by omega⟩)

private lemma componentCount_restrict_outGraph_le {n k : ℕ} (S : OutChoice n k)
    (E₀ : Set (Fin n × Fin k)) : ((outGraph S).restrict E₀).componentCount ≤ n := by
  have _ : Finite V((outGraph S).restrict E₀) := by
    rw [vertexSet_restrict]; exact finite_vertexSet_outGraph S
  have hle := ((outGraph S).restrict E₀).componentCount_le_ncard_vertexSet
  rwa [vertexSet_restrict, ncard_vertexSet_outGraph] at hle

/-- Deterministic vanishing of $\mathcal{A}_\ell$ when $\ell \le q + 1 - n$ and $n - 1 \le q$. -/
theorem badColorEvent_of_le_sub {n k q ℓ : ℕ} (hq : 0 < q) (hnq : n - 1 ≤ q)
    (hℓ : ℓ ≤ q + 1 - n) : badColorEvent n k q ℓ hq = ∅ := by
  ext ω
  simp only [Set.mem_empty_iff_false, iff_false, mem_badColorEvent_iff, not_exists, not_and]
  intro I hI hcomp
  have hle := componentCount_restrict_outGraph_le ω.1
    ((outGraph ω.1).colorEdges (colouredOutColoring hq ω) (I : Set (Fin q)))
  have hI_le : I.card ≤ q := by simpa [Fintype.card_fin] using I.card_le_univ
  omega

private lemma card_colorEdges_ge_of_equitable {n k q : ℕ} (hq : 0 < q)
    (ω : ColouredOutConfig n k) (I : Finset (Fin q)) :
    I.card * (k * n / q) ≤
      E((outGraph ω.1).restrict
        ((outGraph ω.1).colorEdges (colouredOutColoring hq ω) (I : Set (Fin q)))).ncard := by
  classical
  rw [edgeSet_restrict, Set.inter_eq_right.mpr (colorEdges_subset_edgeSet _ _ _)]
  let E_I : Finset (Fin n × Fin k) := Finset.univ.filter fun e ↦ colouredOutColoring hq ω e ∈ I
  rw [show (outGraph ω.1).colorEdges (colouredOutColoring hq ω) (I : Set (Fin q)) =
      (E_I : Set (Fin n × Fin k)) from by ext e; simp [E_I, mem_colorEdges_iff, edgeSet_outGraph],
    Set.ncard_coe_finset]
  have hpart : E_I.card = ∑ c ∈ I, (Finset.univ.filter fun e : Fin n × Fin k ↦
      colouredOutColoring hq ω e = c).card := by
    refine (Finset.card_eq_sum_card_fiberwise (s := E_I) (t := I)
      (f := colouredOutColoring hq ω) (fun e he ↦ (Finset.mem_filter.mp he).2)).trans ?_
    refine Finset.sum_congr rfl fun c hc ↦ congrArg Finset.card ?_
    ext e; simp only [E_I, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hc, h⟩⟩
  rw [hpart]
  calc I.card * (k * n / q) = ∑ _c ∈ I, (k * n / q) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ c ∈ I, (Finset.univ.filter fun e : Fin n × Fin k ↦
          colouredOutColoring hq ω e = c).card := Finset.sum_le_sum fun c _ ↦ by
        have hbij : (Finset.univ.filter fun e : Fin n × Fin k ↦
            colouredOutColoring hq ω e = c).card =
            (Finset.univ.filter fun i : Fin (k * n) ↦
              equitableColor (k * n) q hq i = c).card :=
          Finset.card_bij (fun e _ ↦ ω.2.symm e)
            (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa [colouredOutColoring_def] using (Finset.mem_filter.mp he).2⟩)
            (fun _ _ _ _ h ↦ ω.2.symm.injective h)
            (fun i hi ↦ ⟨ω.2 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa [colouredOutColoring_def] using (Finset.mem_filter.mp hi).2⟩, by simp⟩)
        rw [hbij]; exact card_filter_equitableColor_ge (k * n) q hq c

private lemma card_directedReachablePairs_le {n k : ℕ} (S : OutChoice n k)
    {H : Graph (Fin n) (Fin n × Fin k)} (hHS : H ≤ outGraph S) (hV : V(H) = Set.univ) :
    E(H).ncard ≤ (n - H.componentCount + 1) * (n - H.componentCount) ∧
      (H.componentCount = n - 2 → E(H).ncard = 6 →
        ∃ (e₁ e₂ e₃ e₄ : Fin n × Fin k) (x₁ y₁ x₂ y₂ : Fin n),
          e₁ ∈ E(H) ∧ e₂ ∈ E(H) ∧ e₃ ∈ E(H) ∧ e₄ ∈ E(H) ∧
          e₁ ≠ e₂ ∧ e₃ ≠ e₄ ∧ s(x₁, y₁) ≠ s(x₂, y₂) ∧
          (outGraph S).IsLink e₁ x₁ y₁ ∧ (outGraph S).IsLink e₂ x₁ y₁ ∧
          (outGraph S).IsLink e₃ x₂ y₂ ∧ (outGraph S).IsLink e₄ x₂ y₂) := by
  classical
  let E_fin : Finset (Fin n × Fin k) := Finset.univ.filter fun e ↦ e ∈ E(H)
  have hE_ncard : E(H).ncard = E_fin.card := by
    rw [show E(H) = (E_fin : Set (Fin n × Fin k)) from by ext e; simp [E_fin], Set.ncard_coe_finset]
  let pairs : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ H.Reachable p.1 p.2
  let φ : Fin n × Fin k → Fin n × Fin n := fun e ↦ (e.1, outNeighbor S e.1 e.2)
  have hφ_inj : Function.Injective φ := fun e₁ e₂ h ↦ by
    have hp := Prod.ext_iff.mp h
    have h1 : e₁.1 = e₂.1 := hp.1
    have h2 : outNeighbor S e₁.1 e₁.2 = outNeighbor S e₂.1 e₂.2 := hp.2
    rw [h1] at h2; exact Prod.ext h1 (outNeighbor_injective S e₂.1 h2)
  have hφ_maps : ∀ e ∈ E_fin, φ e ∈ pairs := fun e he ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (outNeighbor_ne S e.1 e.2).symm,
      ((hHS.isLink_iff (Finset.mem_filter.mp he).2).mpr
        ((outGraph_isLink S e e.1 _).mpr (Or.inl ⟨rfl, rfl⟩))).reachable⟩
  have hE_le_pairs : E_fin.card ≤ pairs.card :=
    Finset.card_le_card_of_injOn φ hφ_maps (fun _ _ _ _ h ↦ hφ_inj h)
  have hVfin : Finite V(H) := by rw [hV]; infer_instance
  have hFintypeC : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let Cs : Finset H.ConnectedComponent := Finset.univ
  have hCs_card : Cs.card = H.componentCount := by
    rw [componentCount_def, Finset.card_univ, Nat.card_eq_fintype_card]
  let compV (C : H.ConnectedComponent) : Finset (Fin n) := Finset.univ.filter fun x ↦ x ∈ V(C.1)
  have hcomp_ne : ∀ C ∈ Cs, 1 ≤ (compV C).card := fun C _ ↦ by
    obtain ⟨x, hx⟩ := C.property.nonempty
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hcomp_sum : ∑ C ∈ Cs, (compV C).card = n := by
    have hpart : (Finset.univ : Finset (Fin n)).card = ∑ C ∈ Cs, (compV C).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun x : Fin n ↦ H.connectedComponentOf x (hV ▸ Set.mem_univ x))
        (fun x _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun C _ ↦ congrArg Finset.card ?_
      ext x; simp only [compV, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx ↦ hx ▸ mem_vertexSet_connectedComponentOf_self _,
        fun hx ↦ (C.eq_connectedComponentOf hx).symm⟩
    simpa [Finset.card_univ, Fintype.card_fin] using hpart.symm
  have hsum_sub : ∑ C ∈ Cs, ((compV C).card - 1) = n - H.componentCount := by
    have h1 : ∑ C ∈ Cs, ((compV C).card - 1 + 1) = ∑ C ∈ Cs, (compV C).card :=
      Finset.sum_congr rfl fun C hC ↦ Nat.sub_add_cancel (hcomp_ne C hC)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hCs_card, hcomp_sum] at h1
    omega
  have hpairs_le : pairs.card ≤ (n - H.componentCount + 1) * (n - H.componentCount) := by
    have hsub : pairs ⊆ Cs.biUnion (fun C ↦ (compV C).offDiag) := fun ⟨x, y⟩ hp ↦ by
      rw [Finset.mem_filter] at hp
      exact Finset.mem_biUnion.mpr ⟨H.connectedComponentOf x (hV ▸ Set.mem_univ x),
        Finset.mem_univ _, Finset.mem_offDiag.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_vertexSet_connectedComponentOf_self _⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (mem_vertexSet_connectedComponentOf_iff _).mpr hp.2.2⟩, hp.2.1⟩⟩
    calc pairs.card ≤ (Cs.biUnion (fun C ↦ (compV C).offDiag)).card := Finset.card_le_card hsub
      _ ≤ ∑ C ∈ Cs, ((compV C).offDiag).card := Finset.card_biUnion_le
      _ = ∑ C ∈ Cs, ((compV C).card * ((compV C).card - 1)) := Finset.sum_congr rfl fun C _ ↦ by
            rw [Finset.offDiag_card]; cases (compV C).card <;> simp [Nat.mul_succ]
      _ ≤ ∑ C ∈ Cs, ((n - H.componentCount + 1) * ((compV C).card - 1)) :=
          Finset.sum_le_sum fun C hC ↦ Nat.mul_le_mul_right _ (by
            have : (compV C).card - 1 ≤ n - H.componentCount := by
              rw [← hsum_sub]
              exact Finset.single_le_sum (f := fun C ↦ (compV C).card - 1)
                (fun _ _ ↦ Nat.zero_le _) hC
            omega)
      _ = (n - H.componentCount + 1) * (n - H.componentCount) := by rw [← Finset.mul_sum, hsum_sub]
  refine ⟨hE_ncard ▸ hE_le_pairs.trans hpairs_le, fun hcomp hE6 ↦ ?_⟩
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hp_le : pairs.card ≤ 0 := by
      have : pairs ⊆ (Finset.univ : Finset (Fin n)).offDiag := fun p hp ↦
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
      have hc := (Finset.card_le_card this).trans (Finset.offDiag_card _).le
      rw [Finset.card_univ, Fintype.card_fin] at hc
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simpa using hc
    omega
  have hpairs_le6 : pairs.card ≤ 6 := by
    rw [hcomp] at hpairs_le
    rwa [show n - (n - 2) = 2 by omega] at hpairs_le
  have hpairs_eq6 : pairs.card = 6 := by omega
  have himg : E_fin.image φ = pairs := Finset.eq_of_subset_of_card_le
    (fun p hp ↦ let ⟨e, he, h⟩ := Finset.mem_image.mp hp; h ▸ hφ_maps e he)
    (by rw [Finset.card_image_of_injective _ hφ_inj]; omega)
  obtain ⟨⟨x₁, y₁⟩, hp1⟩ := Finset.card_pos.mp (by omega : 0 < pairs.card)
  have hrem_pos : 0 < (pairs.filter fun p ↦ s(p.1, p.2) ≠ s(x₁, y₁)).card := by
    have hsub : pairs \ {(x₁, y₁), (y₁, x₁)} ⊆ pairs.filter fun p ↦ s(p.1, p.2) ≠ s(x₁, y₁) := by
      intro ⟨a, b⟩ hab
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hab
      refine Finset.mem_filter.mpr ⟨hab.1, fun heq ↦ ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    have := (Finset.card_le_card_sdiff_add_card :
      pairs.card ≤ (pairs \ {(x₁, y₁), (y₁, x₁)}).card + ({(x₁, y₁), (y₁, x₁)} : Finset _).card)
    have h2_le : ({(x₁, y₁), (y₁, x₁)} : Finset (Fin n × Fin n)).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    have := Finset.card_le_card hsub; omega
  obtain ⟨⟨x₂, y₂⟩, hp2⟩ := Finset.card_pos.mp hrem_pos
  rw [Finset.mem_filter] at hp2
  have hp1' : (y₁, x₁) ∈ pairs := by
    rw [Finset.mem_filter] at hp1 ⊢; exact ⟨Finset.mem_univ _, hp1.2.1.symm, hp1.2.2.symm⟩
  have hp2' : (y₂, x₂) ∈ pairs := by
    rw [Finset.mem_filter] at hp2 ⊢; exact ⟨Finset.mem_univ _, hp2.1.2.1.symm, hp2.1.2.2.symm⟩
  have hx₁y₁ : x₁ ≠ y₁ := (Finset.mem_filter.mp hp1).2.1
  have hx₂y₂ : x₂ ≠ y₂ := (Finset.mem_filter.mp hp2.1).2.1
  rw [← himg] at hp1 hp1' hp2'
  obtain ⟨e₁, he₁, hφ₁⟩ := Finset.mem_image.mp hp1
  obtain ⟨e₂, he₂, hφ₂⟩ := Finset.mem_image.mp hp1'
  obtain ⟨e₃, he₃, hφ₃⟩ := Finset.mem_image.mp (himg ▸ hp2.1)
  obtain ⟨e₄, he₄, hφ₄⟩ := Finset.mem_image.mp hp2'
  have h1 := Prod.ext_iff.mp hφ₁; have h2 := Prod.ext_iff.mp hφ₂
  have h3 := Prod.ext_iff.mp hφ₃; have h4 := Prod.ext_iff.mp hφ₄
  refine ⟨e₁, e₂, e₃, e₄, x₁, y₁, x₂, y₂, (Finset.mem_filter.mp he₁).2,
    (Finset.mem_filter.mp he₂).2, (Finset.mem_filter.mp he₃).2, (Finset.mem_filter.mp he₄).2,
    fun heq ↦ hx₁y₁ (h1.1.symm.trans (congrArg Prod.fst heq |>.trans h2.1)),
    fun heq ↦ hx₂y₂ (h3.1.symm.trans (congrArg Prod.fst heq |>.trans h4.1)),
    hp2.2.symm,
    (outGraph_isLink S e₁ x₁ y₁).mpr (Or.inl ⟨h1.1.symm, h1.2.symm⟩),
    (outGraph_isLink S e₂ x₁ y₁).mpr (Or.inr ⟨h2.1.symm, h2.2.symm⟩),
    (outGraph_isLink S e₃ x₂ y₂).mpr (Or.inl ⟨h3.1.symm, h3.2.symm⟩),
    (outGraph_isLink S e₄ x₂ y₂).mpr (Or.inr ⟨h4.1.symm, h4.2.symm⟩)⟩

/-- Deterministic vanishing of $\mathcal{A}_1$ for `2 ≤ n`, `n - 1 ≤ q`, `q ≤ k * n`. -/
theorem badColorEvent_one_eq_empty {n k q : ℕ} (hn : 2 ≤ n) (hq : 0 < q)
    (hnq : n - 1 ≤ q) (hqk : q ≤ k * n) :
    badColorEvent n k q 1 hq = ∅ := by
  ext ω; simp only [Set.mem_empty_iff_false, iff_false, mem_badColorEvent_iff, not_exists, not_and]
  intro I hI hcomp
  let E_I := (outGraph ω.1).colorEdges (colouredOutColoring hq ω) (I : Set (Fin q))
  let H := (outGraph ω.1).restrict E_I
  change q - I.card + 2 ≤ H.componentCount at hcomp
  have hle_n := componentCount_restrict_outGraph_le ω.1 E_I; change H.componentCount ≤ n at hle_n
  have hdiv : 1 ≤ k * n / q := Nat.div_pos hqk hq
  have hE_ge : 1 ≤ E(H).ncard := by
    have hc := card_colorEdges_ge_of_equitable hq ω I; rw [hI] at hc; nlinarith
  have hbound := (card_directedReachablePairs_le ω.1 (H := H) restrict_le
    (by rw [vertexSet_restrict, vertexSet_outGraph])).1
  by_cases hqn : n ≤ q
  · have hmem : ω ∈ badColorEvent n k q 1 hq := ⟨I, hI, hcomp⟩
    rw [badColorEvent_of_le_sub (n := n) (k := k) hq hnq (by omega)] at hmem; exact hmem
  · have hcn : H.componentCount = n := by omega
    rw [hcn, Nat.sub_self] at hbound; omega

/-- Deterministic vanishing of $\mathcal{A}_2$ and $\mathcal{A}_3$ whenever $k \ge 3$ and
$n \ge 6$. -/
theorem badColorEvent_two_three_eq_empty_of_k_ge_three {n k q : ℕ} (hn : 6 ≤ n) (hq : 0 < q)
    (hk : 3 ≤ k) (hnq : n - 1 ≤ q) :
    badColorEvent n k q 2 hq = ∅ ∧ badColorEvent n k q 3 hq = ∅ := by
  constructor <;>
  · ext ω
    simp only [Set.mem_empty_iff_false, iff_false, mem_badColorEvent_iff, not_exists, not_and]
    intro I hI hcomp
    let E_I := (outGraph ω.1).colorEdges (colouredOutColoring hq ω) (I : Set (Fin q))
    let H := (outGraph ω.1).restrict E_I
    change q - I.card + 2 ≤ H.componentCount at hcomp
    have hle_n := componentCount_restrict_outGraph_le ω.1 E_I; change H.componentCount ≤ n at hle_n
    have hbound := (card_directedReachablePairs_le ω.1 (H := H) restrict_le
      (by rw [vertexSet_restrict, vertexSet_outGraph])).1
    have hc_ge := card_colorEdges_ge_of_equitable hq ω I
    change I.card * (k * n / q) ≤ E(H).ncard at hc_ge; rw [hI] at hc_ge
    first
    | { by_cases hqn : n + 1 ≤ q
        · omega
        · have hq_le : q ≤ n := by omega
          have h3 : 3 ≤ k * n / q := (Nat.le_div_iff_mul_le hq).mpr (by nlinarith)
          have hcn : n - H.componentCount ≤ 1 := by omega
          have hle2 : E(H).ncard ≤ 2 :=
            hbound.trans (Nat.mul_le_mul (Nat.add_le_add_right hcn 1) hcn)
          omega }
    | { by_cases hqn : n + 2 ≤ q
        · omega
        · by_cases hqn1 : q = n + 1
          · have h2 : 2 ≤ k * n / q := (Nat.le_div_iff_mul_le hq).mpr (by nlinarith)
            have hcn : H.componentCount = n := by omega
            rw [hcn, Nat.sub_self] at hbound; omega
          · have hq_le : q ≤ n := by omega
            have h3 : 3 ≤ k * n / q := (Nat.le_div_iff_mul_le hq).mpr (by nlinarith)
            have hcn : n - H.componentCount ≤ 2 := by omega
            have hle6 : E(H).ncard ≤ 6 :=
              hbound.trans (Nat.mul_le_mul (Nat.add_le_add_right hcn 1) hcn)
            omega }

/-- Event that `ω : ColouredOutConfig n k` contains a monochromatic pair of parallel edges. -/
def hasMonochromaticMultiEdge {n k q : ℕ} (hq : 0 < q) (ω : ColouredOutConfig n k) : Prop :=
  ∃ (e₁ e₂ : Fin n × Fin k) (x y : Fin n),
    e₁ ≠ e₂ ∧ (outGraph ω.1).IsLink e₁ x y ∧ (outGraph ω.1).IsLink e₂ x y ∧
    colouredOutColoring hq ω e₁ = colouredOutColoring hq ω e₂

/-- Unfolding characterization of `hasMonochromaticMultiEdge`. -/
theorem hasMonochromaticMultiEdge_def {n k q : ℕ} (hq : 0 < q) (ω : ColouredOutConfig n k) :
    hasMonochromaticMultiEdge hq ω ↔
      ∃ (e₁ e₂ : Fin n × Fin k) (x y : Fin n),
        e₁ ≠ e₂ ∧ (outGraph ω.1).IsLink e₁ x y ∧ (outGraph ω.1).IsLink e₂ x y ∧
        colouredOutColoring hq ω e₁ = colouredOutColoring hq ω e₂ := Iff.rfl

/-- Event that `ω : ColouredOutConfig n k` contains two distinct unordered pairs of vertices,
each joined by two parallel edges, whose four edges use at most three colours. -/
def hasTwoMultiEdgesInThreeColors {n k q : ℕ} (hq : 0 < q)
    (ω : ColouredOutConfig n k) : Prop :=
  ∃ (e₁ e₂ e₃ e₄ : Fin n × Fin k) (x₁ y₁ x₂ y₂ : Fin n) (I : Finset (Fin q)),
    e₁ ≠ e₂ ∧ e₃ ≠ e₄ ∧ s(x₁, y₁) ≠ s(x₂, y₂) ∧
    (outGraph ω.1).IsLink e₁ x₁ y₁ ∧ (outGraph ω.1).IsLink e₂ x₁ y₁ ∧
    (outGraph ω.1).IsLink e₃ x₂ y₂ ∧ (outGraph ω.1).IsLink e₄ x₂ y₂ ∧
    I.card ≤ 3 ∧
    colouredOutColoring hq ω e₁ ∈ I ∧ colouredOutColoring hq ω e₂ ∈ I ∧
    colouredOutColoring hq ω e₃ ∈ I ∧ colouredOutColoring hq ω e₄ ∈ I

/-- Unfolding characterization of `hasTwoMultiEdgesInThreeColors`. -/
theorem hasTwoMultiEdgesInThreeColors_def {n k q : ℕ} (hq : 0 < q)
    (ω : ColouredOutConfig n k) :
    hasTwoMultiEdgesInThreeColors hq ω ↔
      ∃ (e₁ e₂ e₃ e₄ : Fin n × Fin k) (x₁ y₁ x₂ y₂ : Fin n) (I : Finset (Fin q)),
        e₁ ≠ e₂ ∧ e₃ ≠ e₄ ∧ s(x₁, y₁) ≠ s(x₂, y₂) ∧
        (outGraph ω.1).IsLink e₁ x₁ y₁ ∧ (outGraph ω.1).IsLink e₂ x₁ y₁ ∧
        (outGraph ω.1).IsLink e₃ x₂ y₂ ∧ (outGraph ω.1).IsLink e₄ x₂ y₂ ∧
        I.card ≤ 3 ∧
        colouredOutColoring hq ω e₁ ∈ I ∧ colouredOutColoring hq ω e₂ ∈ I ∧
        colouredOutColoring hq ω e₃ ∈ I ∧ colouredOutColoring hq ω e₄ ∈ I := Iff.rfl

private lemma parallel_pair_iff_outChoice {n : ℕ} (S : OutChoice n 2) {x y : Fin n} (hxy : x ≠ y) :
    (y ∈ (S x).1 ∧ x ∈ (S y).1) ↔
      ∃ e₁ e₂ : Fin n × Fin 2, e₁ ≠ e₂ ∧
        (outGraph S).IsLink e₁ x y ∧ (outGraph S).IsLink e₂ x y := by
  constructor
  · rintro ⟨hyx, hxy'⟩
    obtain ⟨j₁, hj₁⟩ := (outNeighbor_mem_iff_exists S x y).mp hyx
    obtain ⟨j₂, hj₂⟩ := (outNeighbor_mem_iff_exists S y x).mp hxy'
    exact ⟨(x, j₁), (y, j₂), fun h ↦ hxy (congrArg Prod.fst h),
      (outGraph_isLink S _ x y).mpr (Or.inl ⟨rfl, hj₁.symm⟩),
      (outGraph_isLink S _ x y).mpr (Or.inr ⟨rfl, hj₂.symm⟩)⟩
  · rintro ⟨e₁, e₂, hne, h1, h2⟩
    have hfst : ∀ e : Fin n × Fin 2, (outGraph S).IsLink e x y →
        (e.1 = x ∧ outNeighbor S x e.2 = y) ∨ (e.1 = y ∧ outNeighbor S y e.2 = x) := fun e h ↦ by
      rcases (outGraph_isLink S e x y).mp h with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · exact Or.inl ⟨hx.symm, hx ▸ hy.symm⟩
      · exact Or.inr ⟨hy.symm, hy ▸ hx.symm⟩
    rcases hfst e₁ h1 with ⟨h1x, h1y⟩ | ⟨h1y, h1x⟩ <;>
      rcases hfst e₂ h2 with ⟨h2x, h2y⟩ | ⟨h2y, h2x⟩
    · exact absurd (Prod.ext (h1x.trans h2x.symm)
        (outNeighbor_injective S x (h1y.trans h2y.symm))) hne
    · exact ⟨(outNeighbor_mem_iff_exists S x y).mpr ⟨e₁.2, h1y⟩,
        (outNeighbor_mem_iff_exists S y x).mpr ⟨e₂.2, h2x⟩⟩
    · exact ⟨(outNeighbor_mem_iff_exists S x y).mpr ⟨e₂.2, h2y⟩,
        (outNeighbor_mem_iff_exists S y x).mpr ⟨e₁.2, h1x⟩⟩
    · exact absurd (Prod.ext (h1y.trans h2y.symm)
        (outNeighbor_injective S y (h1x.trans h2x.symm))) hne

private lemma outGraph_parallel_edges_unique {n : ℕ} (S : OutChoice n 2)
    {x y : Fin n} (hxy : x ≠ y) (hyx : y ∈ (S x).1) (hxy' : x ∈ (S y).1) :
    ∃ (e₁ e₂ : Fin n × Fin 2), e₁ ≠ e₂ ∧
      (outGraph S).IsLink e₁ x y ∧ (outGraph S).IsLink e₂ x y ∧
      ∀ e : Fin n × Fin 2, (outGraph S).IsLink e x y → e = e₁ ∨ e = e₂ := by
  obtain ⟨j₁, hj₁⟩ := (outNeighbor_mem_iff_exists S x y).mp hyx
  obtain ⟨j₂, hj₂⟩ := (outNeighbor_mem_iff_exists S y x).mp hxy'
  refine ⟨(x, j₁), (y, j₂), fun h ↦ hxy (congrArg Prod.fst h),
    (outGraph_isLink S _ x y).mpr (Or.inl ⟨rfl, hj₁.symm⟩),
    (outGraph_isLink S _ x y).mpr (Or.inr ⟨rfl, hj₂.symm⟩), fun e he ↦ ?_⟩
  rcases (outGraph_isLink S e x y).mp he with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · left; have hnb : outNeighbor S e.1 e.2 = outNeighbor S x j₁ := hy.symm.trans hj₁.symm
    rw [← hx] at hnb; exact Prod.ext hx.symm (outNeighbor_injective S x hnb)
  · right; have hnb : outNeighbor S e.1 e.2 = outNeighbor S y j₂ := hx.symm.trans hj₂.symm
    rw [← hy] at hnb; exact Prod.ext hy.symm (outNeighbor_injective S y hnb)

private lemma equitableColor_card_le_three {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q) (hnq : n - 1 ≤ q)
    (c : Fin q) :
    (Finset.univ.filter fun i : Fin (2 * n) ↦ equitableColor (2 * n) q hq i = c).card ≤ 3 := by
  refine (card_filter_equitableColor_le (2 * n) q hq c).trans ?_
  have : 2 * n / q < 3 := Nat.div_lt_of_lt_mul (by omega)
  omega

private lemma colorAssign_four_le_three_colors {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q) (hnq : n - 1 ≤ q)
    {es : Fin 4 → Fin n × Fin 2} (hinj : Function.Injective es) :
    ((Finset.univ.filter fun π : ColorAssign n 2 ↦
        ∃ I : Finset (Fin q), I.card ≤ 3 ∧ ∀ m : Fin 4,
          equitableColor (2 * n) q hq (π.symm (es m)) ∈ I).card : ℝ) /
      (Fintype.card (ColorAssign n 2) : ℝ) ≤ 12 / (2 * (n : ℝ) - 1) := by
  classical
  let pairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hpairs_card : pairs.card = 6 := by decide
  have hsub : (Finset.univ.filter fun π : ColorAssign n 2 ↦
        ∃ I : Finset (Fin q), I.card ≤ 3 ∧ ∀ m : Fin 4,
          equitableColor (2 * n) q hq (π.symm (es m)) ∈ I) ⊆
      pairs.biUnion fun p ↦ Finset.univ.filter fun π : ColorAssign n 2 ↦
        equitableColor (2 * n) q hq (π.symm (es p.1)) =
          equitableColor (2 * n) q hq (π.symm (es p.2)) := fun π hπ ↦ by
    obtain ⟨I, hIc, hmem⟩ := (Finset.mem_filter.mp hπ).2
    have hnot_inj : ¬ Function.Injective (fun m : Fin 4 ↦
        equitableColor (2 * n) q hq (π.symm (es m))) := fun hinj' ↦ by
      have himg : ((Finset.univ : Finset (Fin 4)).image
          fun m ↦ equitableColor (2 * n) q hq (π.symm (es m))) ⊆ I :=
        Finset.image_subset_iff.mpr fun m _ ↦ hmem m
      have hc := Finset.card_le_card himg
      rw [Finset.card_image_of_injective _ hinj', Finset.card_univ, Fintype.card_fin] at hc; omega
    rw [Function.Injective] at hnot_inj; push Not at hnot_inj
    obtain ⟨a, b, hcol, hab⟩ := hnot_inj
    rcases hab.lt_or_gt with hlt | hlt
    · exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol.symm⟩⟩
  calc ((Finset.univ.filter _).card : ℝ) / (Fintype.card (ColorAssign n 2) : ℝ)
      ≤ (∑ p ∈ pairs, ((Finset.univ.filter fun π : ColorAssign n 2 ↦
          equitableColor (2 * n) q hq (π.symm (es p.1)) =
            equitableColor (2 * n) q hq (π.symm (es p.2))).card : ℝ)) /
          (Fintype.card (ColorAssign n 2) : ℝ) := by
          gcongr; exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = ∑ p ∈ pairs, ((Finset.univ.filter fun π : ColorAssign n 2 ↦
          equitableColor (2 * n) q hq (π.symm (es p.1)) =
            equitableColor (2 * n) q hq (π.symm (es p.2))).card : ℝ) /
          (Fintype.card (ColorAssign n 2) : ℝ) := Finset.sum_div _ _ _
    _ ≤ ∑ _p ∈ pairs, (2 / (2 * (n : ℝ) - 1)) := Finset.sum_le_sum fun p hp ↦ by
          have hne : es p.1 ≠ es p.2 := fun h ↦ (Finset.mem_filter.mp hp).2.ne (hinj h)
          simpa using card_colorAssign_eq_color_le hq (equitableColor_card_le_three hn hq hnq) hne
    _ = 12 / (2 * (n : ℝ) - 1) := by rw [Finset.sum_const, hpairs_card, nsmul_eq_mul]; ring

private lemma colouredOutProb_mono_le {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q) (hnq : n - 1 ≤ q) :
    (colouredOutProb n 2).real {ω | hasMonochromaticMultiEdge hq ω} ≤ 32 / (2 * (n : ℝ) - 1) := by
  classical
  have hk2 : 2 ≤ n - 1 := by omega
  have : IsProbabilityMeasure (colouredOutProb n 2) := isProbabilityMeasure_colouredOutProb hk2
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hsub : {ω : ColouredOutConfig n 2 | hasMonochromaticMultiEdge hq ω} ⊆
      ⋃ p : Fin n × Fin n, {ω | (p.1 ≠ p.2 ∧ p.2 ∈ (ω.1 p.1).1 ∧ p.1 ∈ (ω.1 p.2).1) ∧
        ∃ e₁ e₂ : Fin n × Fin 2, e₁ ≠ e₂ ∧ (outGraph ω.1).IsLink e₁ p.1 p.2 ∧
          (outGraph ω.1).IsLink e₂ p.1 p.2 ∧
          colouredOutColoring hq ω e₁ = colouredOutColoring hq ω e₂} := by
    rintro ⟨S, π⟩ ⟨e₁, e₂, x, y, hne, h1, h2, hc⟩
    have h1' : (outGraph S).IsLink e₁ x y := h1
    have hxy : x ≠ y := fun h ↦ by
      subst h; exact (instLooplessOutGraph S).not_isLoopAt e₁ x (isLink_self_iff.mpr h1')
    have hmem := (parallel_pair_iff_outChoice S hxy).mpr ⟨e₁, e₂, hne, h1, h2⟩
    exact Set.mem_iUnion.mpr ⟨(x, y), ⟨hxy, hmem.1, hmem.2⟩, e₁, e₂, hne, h1, h2, hc⟩
  calc (colouredOutProb n 2).real {ω | hasMonochromaticMultiEdge hq ω}
      ≤ ∑ p : Fin n × Fin n, (colouredOutProb n 2).real _ :=
        (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ _p : Fin n × Fin n, ((2 / ((n : ℝ) - 1)) ^ 2 * (2 / (2 * (n : ℝ) - 1))) := by
        refine Finset.sum_le_sum fun ⟨u, v⟩ _ ↦ ?_
        by_cases huv : u = v
        · subst huv
          simp only [ne_eq, not_true_eq_false, false_and, Set.ofPred_false, measureReal_empty]
          positivity
        · have hcond := colouredOutProb_cond_le hk2
            (fun S : OutChoice n 2 ↦ u ≠ v ∧ v ∈ (S u).1 ∧ u ∈ (S v).1)
            (fun S π ↦ ∃ e₁ e₂ : Fin n × Fin 2, e₁ ≠ e₂ ∧ (outGraph S).IsLink e₁ u v ∧
              (outGraph S).IsLink e₂ u v ∧
              colouredOutColoring hq (S, π) e₁ = colouredOutColoring hq (S, π) e₂)
            (2 / (2 * (n : ℝ) - 1)) (fun S ⟨_, hvu, huv'⟩ ↦ by
              obtain ⟨e₁, e₂, hne, _, _, huniq⟩ := outGraph_parallel_edges_unique S huv hvu huv'
              have hsub_π : (Finset.univ.filter fun π : ColorAssign n 2 ↦
                  ∃ d₁ d₂ : Fin n × Fin 2, d₁ ≠ d₂ ∧ (outGraph S).IsLink d₁ u v ∧
                    (outGraph S).IsLink d₂ u v ∧
                    colouredOutColoring hq (S, π) d₁ = colouredOutColoring hq (S, π) d₂) ⊆
                  Finset.univ.filter fun π : ColorAssign n 2 ↦
                    equitableColor (2 * n) q hq (π.symm e₁) =
                      equitableColor (2 * n) q hq (π.symm e₂) := fun π hπ ↦ by
                obtain ⟨d₁, d₂, hdne, hd1, hd2, hdc⟩ := (Finset.mem_filter.mp hπ).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simp only [colouredOutColoring_def] at hdc
                rcases huniq d₁ hd1 with rfl | rfl <;> rcases huniq d₂ hd2 with rfl | rfl
                exacts [(hdne rfl).elim, hdc, hdc.symm, (hdne rfl).elim]
              have hdiv_le : ((Finset.univ.filter fun π : ColorAssign n 2 ↦
                  ∃ d₁ d₂ : Fin n × Fin 2, d₁ ≠ d₂ ∧ (outGraph S).IsLink d₁ u v ∧
                    (outGraph S).IsLink d₂ u v ∧
                    colouredOutColoring hq (S, π) d₁ = colouredOutColoring hq (S, π) d₂).card : ℝ) /
                  (Fintype.card (ColorAssign n 2) : ℝ) ≤
                  ((Finset.univ.filter fun π : ColorAssign n 2 ↦
                    equitableColor (2 * n) q hq (π.symm e₁) =
                      equitableColor (2 * n) q hq (π.symm e₂)).card : ℝ) /
                  (Fintype.card (ColorAssign n 2) : ℝ) :=
                div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub_π))
                  (Nat.cast_nonneg _)
              refine hdiv_le.trans ?_
              have hle := card_colorAssign_eq_color_le hq
                (equitableColor_card_le_three hn hq hnq) hne
              simpa [Nat.cast_mul, Nat.cast_ofNat] using hle)
          refine hcond.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
          let D : Finset (Fin n × Fin n) := {(u, v), (v, u)}
          have hD : D.card = 2 := Finset.card_pair (fun h ↦ huv (congrArg Prod.fst h))
          rw [show {S : OutChoice n 2 | u ≠ v ∧ v ∈ (S u).1 ∧ u ∈ (S v).1} =
              {S : OutChoice n 2 | ∀ p ∈ D, p.2 ∈ (S p.1).1} from by ext S; simp [D, huv]]
          refine (kOutProb_directed_edges_le hk2 D (fun p hp ↦ ?_)
            (fun w ↦ (Finset.card_filter_le _ _).trans hD.le)).trans_eq
            (by rw [hD]; norm_num)
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> [exact huv; exact Ne.symm huv]
    _ = ((n : ℝ) ^ 2 * (2 / ((n : ℝ) - 1)) ^ 2) * (2 / (2 * (n : ℝ) - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]; ring
    _ ≤ (4 * 2 ^ 2) * (2 / (2 * (n : ℝ) - 1)) := by
        have hrat : (n : ℝ) / ((n : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hn1_pos]; linarith
        rw [show (n : ℝ) ^ 2 * (2 / ((n : ℝ) - 1)) ^ 2 = 4 * ((n : ℝ) / ((n : ℝ) - 1)) ^ 2 by ring]
        gcongr
    _ = 32 / (2 * (n : ℝ) - 1) := by ring

private def twoParAt {n q : ℕ} (hq : 0 < q) (u₁ v₁ u₂ v₂ : Fin n)
    (ω : ColouredOutConfig n 2) : Prop :=
  (u₁ ≠ v₁ ∧ u₂ ≠ v₂ ∧ s(u₁, v₁) ≠ s(u₂, v₂) ∧
    v₁ ∈ (ω.1 u₁).1 ∧ u₁ ∈ (ω.1 v₁).1 ∧ v₂ ∈ (ω.1 u₂).1 ∧ u₂ ∈ (ω.1 v₂).1) ∧
  ∃ (e₁ e₂ e₃ e₄ : Fin n × Fin 2) (I : Finset (Fin q)),
    e₁ ≠ e₂ ∧ e₃ ≠ e₄ ∧ (outGraph ω.1).IsLink e₁ u₁ v₁ ∧ (outGraph ω.1).IsLink e₂ u₁ v₁ ∧
    (outGraph ω.1).IsLink e₃ u₂ v₂ ∧ (outGraph ω.1).IsLink e₄ u₂ v₂ ∧ I.card ≤ 3 ∧
    colouredOutColoring hq ω e₁ ∈ I ∧ colouredOutColoring hq ω e₂ ∈ I ∧
    colouredOutColoring hq ω e₃ ∈ I ∧ colouredOutColoring hq ω e₄ ∈ I

private lemma twoParAt_prob_le {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q) (hnq : n - 1 ≤ q)
    {u₁ v₁ u₂ v₂ : Fin n} (huv1 : u₁ ≠ v₁) (huv2 : u₂ ≠ v₂) (hsym : s(u₁, v₁) ≠ s(u₂, v₂)) :
    (colouredOutProb n 2).real {ω | twoParAt hq u₁ v₁ u₂ v₂ ω} ≤
      (2 / ((n : ℝ) - 1)) ^ 4 * (12 / (2 * (n : ℝ) - 1)) := by
  classical
  have hk2 : 2 ≤ n - 1 := by omega
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  let P : OutChoice n 2 → Prop := fun S ↦
    v₁ ∈ (S u₁).1 ∧ u₁ ∈ (S v₁).1 ∧ v₂ ∈ (S u₂).1 ∧ u₂ ∈ (S v₂).1
  let Q : OutChoice n 2 → ColorAssign n 2 → Prop := fun S π ↦
    ∃ (e₁ e₂ e₃ e₄ : Fin n × Fin 2) (I : Finset (Fin q)),
      e₁ ≠ e₂ ∧ e₃ ≠ e₄ ∧ (outGraph S).IsLink e₁ u₁ v₁ ∧ (outGraph S).IsLink e₂ u₁ v₁ ∧
      (outGraph S).IsLink e₃ u₂ v₂ ∧ (outGraph S).IsLink e₄ u₂ v₂ ∧ I.card ≤ 3 ∧
      colouredOutColoring hq (S, π) e₁ ∈ I ∧ colouredOutColoring hq (S, π) e₂ ∈ I ∧
      colouredOutColoring hq (S, π) e₃ ∈ I ∧ colouredOutColoring hq (S, π) e₄ ∈ I
  have heq : {ω : ColouredOutConfig n 2 | twoParAt hq u₁ v₁ u₂ v₂ ω} =
      {ω | P ω.1 ∧ Q ω.1 ω.2} := by
    ext ⟨S, π⟩; simp [twoParAt, P, Q, huv1, huv2, hsym]
  rw [heq]
  refine (colouredOutProb_cond_le hk2 P Q (12 / (2 * (n : ℝ) - 1)) ?_).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · rintro S ⟨hm1a, hm1b, hm2a, hm2b⟩
    obtain ⟨e₁, e₂, hne1, hl1, hl2, hu1⟩ := outGraph_parallel_edges_unique S huv1 hm1a hm1b
    obtain ⟨e₃, e₄, hne2, hl3, hl4, hu2⟩ := outGraph_parallel_edges_unique S huv2 hm2a hm2b
    let es : Fin 4 → Fin n × Fin 2 := ![e₁, e₂, e₃, e₄]
    have hdiff : ∀ {a b : Fin n × Fin 2}, (outGraph S).IsLink a u₁ v₁ →
        (outGraph S).IsLink b u₂ v₂ → a ≠ b := fun ha hb hab ↦ by
      subst hab; rcases ha.eq_and_eq_or_eq_and_eq hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hsym (by rw [h1, h2])
      · exact hsym (by rw [h1, h2, Sym2.eq_swap])
    have hinj : Function.Injective es := fun i j hij ↦ by
      have hd13 := hdiff hl1 hl3; have hd14 := hdiff hl1 hl4
      have hd23 := hdiff hl2 hl3; have hd24 := hdiff hl2 hl4
      fin_cases i <;> fin_cases j <;> dsimp [es] at hij <;>
        ( first
          | rfl
          | exact absurd hij hne1 | exact absurd hij.symm hne1
          | exact absurd hij hne2 | exact absurd hij.symm hne2
          | exact absurd hij hd13 | exact absurd hij.symm hd13
          | exact absurd hij hd14 | exact absurd hij.symm hd14
          | exact absurd hij hd23 | exact absurd hij.symm hd23
          | exact absurd hij hd24 | exact absurd hij.symm hd24 )
    have hsub_π : Finset.univ.filter (fun π : ColorAssign n 2 ↦ Q S π) ⊆
        Finset.univ.filter fun π : ColorAssign n 2 ↦ ∃ I : Finset (Fin q), I.card ≤ 3 ∧
          ∀ m : Fin 4, equitableColor (2 * n) q hq (π.symm (es m)) ∈ I := fun π hπ ↦ by
      obtain ⟨d₁, d₂, d₃, d₄, I, hd12, hd34, hdl1, hdl2, hdl3, hdl4, hIc,
        hc1, hc2, hc3, hc4⟩ := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, I, hIc, fun m ↦ ?_⟩
      have h12 : colouredOutColoring hq (S, π) e₁ ∈ I ∧ colouredOutColoring hq (S, π) e₂ ∈ I := by
        rcases hu1 d₁ hdl1 with rfl | rfl <;> rcases hu1 d₂ hdl2 with rfl | rfl
        exacts [(hd12 rfl).elim, ⟨hc1, hc2⟩, ⟨hc2, hc1⟩, (hd12 rfl).elim]
      have h34 : colouredOutColoring hq (S, π) e₃ ∈ I ∧ colouredOutColoring hq (S, π) e₄ ∈ I := by
        rcases hu2 d₃ hdl3 with rfl | rfl <;> rcases hu2 d₄ hdl4 with rfl | rfl
        exacts [(hd34 rfl).elim, ⟨hc3, hc4⟩, ⟨hc4, hc3⟩, (hd34 rfl).elim]
      fin_cases m <;> dsimp [es] <;> rw [← colouredOutColoring_def (ω := (S, π))]
      exacts [h12.1, h12.2, h34.1, h34.2]
    have hdiv_le : ((Finset.univ.filter fun π : ColorAssign n 2 ↦ Q S π).card : ℝ) /
        (Fintype.card (ColorAssign n 2) : ℝ) ≤
        ((Finset.univ.filter fun π : ColorAssign n 2 ↦ ∃ I : Finset (Fin q), I.card ≤ 3 ∧
          ∀ m : Fin 4, equitableColor (2 * n) q hq (π.symm (es m)) ∈ I).card : ℝ) /
        (Fintype.card (ColorAssign n 2) : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub_π)) (Nat.cast_nonneg _)
    refine hdiv_le.trans ?_
    have hle := colorAssign_four_le_three_colors hn hq hnq hinj
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hle
  · let D : Finset (Fin n × Fin n) := {(u₁, v₁), (v₁, u₁), (u₂, v₂), (v₂, u₂)}
    have hp12 : (u₁, v₁) ≠ (v₁, u₁) := fun h ↦ huv1 (congrArg Prod.fst h)
    have hp34 : (u₂, v₂) ≠ (v₂, u₂) := fun h ↦ huv2 (congrArg Prod.fst h)
    have hD : D.card = 4 := by
      have hn13 : (u₁, v₁) ≠ (u₂, v₂) := fun h ↦ by
        rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact hsym rfl
      have hn14 : (u₁, v₁) ≠ (v₂, u₂) := fun h ↦ by
        rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact hsym Sym2.eq_swap
      have hn23 : (v₁, u₁) ≠ (u₂, v₂) := fun h ↦ by
        rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact hsym Sym2.eq_swap
      have hn24 : (v₁, u₁) ≠ (v₂, u₂) := fun h ↦ by
        rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact hsym rfl
      rw [Finset.card_insert_of_notMem (by simp [hp12, hn13, hn14]),
        Finset.card_insert_of_notMem (by simp [hn23, hn24]), Finset.card_pair hp34]
    rw [show {S : OutChoice n 2 | P S} = {S : OutChoice n 2 | ∀ p ∈ D, p.2 ∈ (S p.1).1}
      from by ext S; simp [P, D]]
    refine (kOutProb_directed_edges_le hk2 D (fun p hp ↦ ?_) (fun w ↦ ?_)).trans_eq
      (by rw [hD]; norm_num)
    · simp only [D, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        [exact huv1; exact huv1.symm; exact huv2; exact huv2.symm]
    · have hsub : D.filter (fun p ↦ p.1 = w) ⊆
          (({(u₁, v₁), (v₁, u₁)} : Finset (Fin n × Fin n)).filter fun p ↦ p.1 = w) ∪
          (({(u₂, v₂), (v₂, u₂)} : Finset (Fin n × Fin n)).filter fun p ↦ p.1 = w) := by
        intro p hp; rw [Finset.mem_filter] at hp
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp.1 with rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by simp, hp.2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨by simp, hp.2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by simp, hp.2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by simp, hp.2⟩)
      have hle2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h1 : (({(u₁, v₁), (v₁, u₁)} : Finset (Fin n × Fin n)).filter fun p ↦ p.1 = w).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb ↦ by
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha.1 with rfl | rfl <;> rcases hb.1 with rfl | rfl <;> simp_all
      have h2 : (({(u₂, v₂), (v₂, u₂)} : Finset (Fin n × Fin n)).filter fun p ↦ p.1 = w).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb ↦ by
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha.1 with rfl | rfl <;> rcases hb.1 with rfl | rfl <;> simp_all
      omega

private lemma colouredOutProb_twoMulti_le {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q) (hnq : n - 1 ≤ q) :
    (colouredOutProb n 2).real {ω | hasTwoMultiEdgesInThreeColors hq ω} ≤
      3072 / (2 * (n : ℝ) - 1) := by
  classical
  have hk2 : 2 ≤ n - 1 := by omega
  have : IsProbabilityMeasure (colouredOutProb n 2) := isProbabilityMeasure_colouredOutProb hk2
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  let E4 (t : Fin n × Fin n × Fin n × Fin n) : Set (ColouredOutConfig n 2) :=
    {ω | twoParAt hq t.1 t.2.1 t.2.2.1 t.2.2.2 ω}
  have hsub : {ω : ColouredOutConfig n 2 | hasTwoMultiEdgesInThreeColors hq ω} ⊆ ⋃ t, E4 t := by
    rintro ⟨S, π⟩ ⟨e₁, e₂, e₃, e₄, x₁, y₁, x₂, y₂, I, hne1, hne2, hsym, hl1, hl2, hl3, hl4,
      hIc, hc1, hc2, hc3, hc4⟩
    have hl1' : (outGraph S).IsLink e₁ x₁ y₁ := hl1
    have hl3' : (outGraph S).IsLink e₃ x₂ y₂ := hl3
    have hx₁y₁ : x₁ ≠ y₁ := fun h ↦ by
      subst h; exact (instLooplessOutGraph S).not_isLoopAt e₁ x₁ (isLink_self_iff.mpr hl1')
    have hx₂y₂ : x₂ ≠ y₂ := fun h ↦ by
      subst h; exact (instLooplessOutGraph S).not_isLoopAt e₃ x₂ (isLink_self_iff.mpr hl3')
    have hm1 := (parallel_pair_iff_outChoice S hx₁y₁).mpr ⟨e₁, e₂, hne1, hl1, hl2⟩
    have hm2 := (parallel_pair_iff_outChoice S hx₂y₂).mpr ⟨e₃, e₄, hne2, hl3, hl4⟩
    exact Set.mem_iUnion.mpr ⟨(x₁, y₁, x₂, y₂),
      ⟨⟨hx₁y₁, hx₂y₂, hsym, hm1.1, hm1.2, hm2.1, hm2.2⟩,
        e₁, e₂, e₃, e₄, I, hne1, hne2, hl1, hl2, hl3, hl4, hIc, hc1, hc2, hc3, hc4⟩⟩
  calc (colouredOutProb n 2).real {ω | hasTwoMultiEdgesInThreeColors hq ω}
      ≤ ∑ t : Fin n × Fin n × Fin n × Fin n, (colouredOutProb n 2).real (E4 t) :=
        (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ _t : Fin n × Fin n × Fin n × Fin n,
          ((2 / ((n : ℝ) - 1)) ^ 4 * (12 / (2 * (n : ℝ) - 1))) := by
        refine Finset.sum_le_sum fun ⟨u₁, v₁, u₂, v₂⟩ _ ↦ ?_
        by_cases hc : u₁ ≠ v₁ ∧ u₂ ≠ v₂ ∧ s(u₁, v₁) ≠ s(u₂, v₂)
        · exact twoParAt_prob_le hn hq hnq hc.1 hc.2.1 hc.2.2
        · have hem : E4 (u₁, v₁, u₂, v₂) = ∅ := by
            ext ω; simp only [E4, Set.mem_empty_iff_false, iff_false]
            intro ht; exact hc ⟨ht.1.1, ht.1.2.1, ht.1.2.2.1⟩
          rw [hem, measureReal_empty]; positivity
    _ = ((n : ℝ) ^ 4 * (2 / ((n : ℝ) - 1)) ^ 4) * (12 / (2 * (n : ℝ) - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; simp [Nat.cast_mul]; ring
    _ ≤ (16 * 2 ^ 4) * (12 / (2 * (n : ℝ) - 1)) := by
        have hrat : (n : ℝ) / ((n : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hn1_pos]; linarith
        rw [show (n : ℝ) ^ 4 * (2 / ((n : ℝ) - 1)) ^ 4 =
            16 * ((n : ℝ) / ((n : ℝ) - 1)) ^ 4 by ring]; gcongr
    _ = 3072 / (2 * (n : ℝ) - 1) := by ring

private lemma tendsto_const_div_two_mul_sub_one (C : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ C / (2 * (n : ℝ) - 1)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop
    ((Filter.Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop).atTop_add
      tendsto_const_nhds)

/-- For $k = 2$ and any colour sequence $q(n) \ge n - 1$, w.h.p. $G_{2, q(n)}$ contains no
monochromatic pair of parallel edges. -/
theorem no_monochromatic_multiEdge_whp (qn : ℕ → ℕ) (hqn : ∀ n, 0 < qn n)
    (hqlb : ∀ᶠ n in Filter.atTop, n - 1 ≤ qn n) :
    Whp fun n ↦ (colouredOutProb n 2).real {ω | ¬ hasMonochromaticMultiEdge (hqn n) ω} := by
  apply Whp.of_one_sub_tendsto_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_two_mul_sub_one 32) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have : IsProbabilityMeasure (colouredOutProb n 2) :=
      isProbabilityMeasure_colouredOutProb (by omega)
    linarith [measureReal_le_one (μ := colouredOutProb n 2)
      (s := {ω | ¬ hasMonochromaticMultiEdge (hqn n) ω})]
  · filter_upwards [Filter.eventually_ge_atTop 4, hqlb] with n hn hnq
    have : IsProbabilityMeasure (colouredOutProb n 2) :=
      isProbabilityMeasure_colouredOutProb (by omega)
    rw [show {ω : ColouredOutConfig n 2 | ¬ hasMonochromaticMultiEdge (hqn n) ω} =
        ({ω : ColouredOutConfig n 2 | hasMonochromaticMultiEdge (hqn n) ω})ᶜ from rfl,
      measureReal_compl MeasurableSet.of_discrete, measureReal_def, measure_univ,
      ENNReal.toReal_one]
    have hle := colouredOutProb_mono_le hn (hqn n) hnq
    simp only [measureReal_def] at hle ⊢; linarith

/-- For $k = 2$ and any colour sequence $q(n) \ge n - 1$, w.h.p. $G_{2, q(n)}$ contains no two
distinct parallel pairs whose four edges use at most three colours. -/
theorem no_two_multiEdges_in_three_colors_whp (qn : ℕ → ℕ) (hqn : ∀ n, 0 < qn n)
    (hqlb : ∀ᶠ n in Filter.atTop, n - 1 ≤ qn n) :
    Whp fun n ↦ (colouredOutProb n 2).real
      {ω | ¬ hasTwoMultiEdgesInThreeColors (hqn n) ω} := by
  apply Whp.of_one_sub_tendsto_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_two_mul_sub_one 3072) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have : IsProbabilityMeasure (colouredOutProb n 2) :=
      isProbabilityMeasure_colouredOutProb (by omega)
    linarith [measureReal_le_one (μ := colouredOutProb n 2)
      (s := {ω | ¬ hasTwoMultiEdgesInThreeColors (hqn n) ω})]
  · filter_upwards [Filter.eventually_ge_atTop 4, hqlb] with n hn hnq
    have : IsProbabilityMeasure (colouredOutProb n 2) :=
      isProbabilityMeasure_colouredOutProb (by omega)
    rw [show {ω : ColouredOutConfig n 2 | ¬ hasTwoMultiEdgesInThreeColors (hqn n) ω} =
        ({ω : ColouredOutConfig n 2 | hasTwoMultiEdgesInThreeColors (hqn n) ω})ᶜ from rfl,
      measureReal_compl MeasurableSet.of_discrete, measureReal_def, measure_univ,
      ENNReal.toReal_one]
    have hle := colouredOutProb_twoMulti_le hn (hqn n) hnq
    simp only [measureReal_def] at hle ⊢; linarith

/-- For $k = 2$ and any colour sequence $q(n) \ge n - 1$ (in particular $q(n) = n - 1$ and
$q(n) = n$), neither $\mathcal{A}_2$ nor $\mathcal{A}_3$ occurs w.h.p. -/
theorem not_mem_badColorEvent_two_three_whp (qn : ℕ → ℕ) (hqn : ∀ n, 0 < qn n)
    (hqlb : ∀ᶠ n in Filter.atTop, n - 1 ≤ qn n) :
    Whp fun n ↦ (colouredOutProb n 2).real
      (badColorEvent n 2 (qn n) 2 (hqn n) ∪ badColorEvent n 2 (qn n) 3 (hqn n))ᶜ := by
  refine Whp.mono (no_two_multiEdges_in_three_colors_whp qn hqn hqlb) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 6, hqlb] with n hn hnq
    have : IsProbabilityMeasure (colouredOutProb n 2) :=
      isProbabilityMeasure_colouredOutProb (by omega)
    refine measureReal_mono (h₂ := measure_ne_top _ _) fun ω hnot hmem ↦ hnot ?_
    rcases hmem with ⟨I, hI, hcomp⟩ | ⟨I, hI, hcomp⟩
    · exfalso
      let E_I := (outGraph ω.1).colorEdges (colouredOutColoring (hqn n) ω) (I : Set (Fin (qn n)))
      let H := (outGraph ω.1).restrict E_I
      change qn n - I.card + 2 ≤ H.componentCount at hcomp
      have hle_n := componentCount_restrict_outGraph_le ω.1 E_I
      change H.componentCount ≤ n at hle_n
      have hbound := (card_directedReachablePairs_le ω.1 (H := H) restrict_le
        (by rw [vertexSet_restrict, vertexSet_outGraph])).1
      have hc_ge := card_colorEdges_ge_of_equitable (hqn n) ω I
      change I.card * (2 * n / qn n) ≤ E(H).ncard at hc_ge; rw [hI] at hc_ge
      by_cases hqn1 : n + 1 ≤ qn n
      · omega
      · have hqn_le : qn n ≤ n := by omega
        have h2 : 2 ≤ 2 * n / qn n := (Nat.le_div_iff_mul_le (hqn n)).mpr (by omega)
        have h4 : 4 ≤ E(H).ncard := by omega
        have hcn : n - H.componentCount ≤ 1 := by omega
        have hle2 : E(H).ncard ≤ 2 :=
          hbound.trans (Nat.mul_le_mul (Nat.add_le_add_right hcn 1) hcn)
        omega
    · let E_I := (outGraph ω.1).colorEdges (colouredOutColoring (hqn n) ω) (I : Set (Fin (qn n)))
      let H := (outGraph ω.1).restrict E_I
      change qn n - I.card + 2 ≤ H.componentCount at hcomp
      have hle_n := componentCount_restrict_outGraph_le ω.1 E_I
      change H.componentCount ≤ n at hle_n
      have hpair := card_directedReachablePairs_le ω.1 (H := H) restrict_le
        (by rw [vertexSet_restrict, vertexSet_outGraph])
      have hc_ge := card_colorEdges_ge_of_equitable (hqn n) ω I
      change I.card * (2 * n / qn n) ≤ E(H).ncard at hc_ge; rw [hI] at hc_ge
      by_cases hqn2 : n + 2 ≤ qn n
      · exfalso; omega
      · by_cases hqn1 : qn n = n + 1
        · exfalso
          have h1 : 1 ≤ 2 * n / qn n := Nat.div_pos (by omega) (hqn n)
          have h3 : 3 ≤ E(H).ncard := by omega
          have hcn : H.componentCount = n := by omega
          have hb1 := hpair.1; rw [hcn, Nat.sub_self] at hb1; omega
        · have hqn_le : qn n ≤ n := by omega
          have h2 : 2 ≤ 2 * n / qn n := (Nat.le_div_iff_mul_le (hqn n)).mpr (by omega)
          have h6 : 6 ≤ E(H).ncard := by omega
          have hcn_ge : n - 2 ≤ H.componentCount := by omega
          have hsub2 : n - H.componentCount ≤ 2 := by omega
          have hle6 : E(H).ncard ≤ 6 :=
            hpair.1.trans (Nat.mul_le_mul (Nat.add_le_add_right hsub2 1) hsub2)
          have hcn_eq : H.componentCount = n - 2 := by
            by_contra hne
            have hsub1 : n - H.componentCount ≤ 1 := by omega
            have : E(H).ncard ≤ 2 :=
              hpair.1.trans (Nat.mul_le_mul (Nat.add_le_add_right hsub1 1) hsub1)
            omega
          obtain ⟨e₁, e₂, e₃, e₄, x₁, y₁, x₂, y₂, he1, he2, he3, he4,
            hne1, hne2, hsym, hl1, hl2, hl3, hl4⟩ := hpair.2 hcn_eq (by omega)
          rw [edgeSet_restrict, Set.inter_eq_right.mpr (colorEdges_subset_edgeSet _ _ _)]
            at he1 he2 he3 he4
          exact ⟨e₁, e₂, e₃, e₄, x₁, y₁, x₂, y₂, I, hne1, hne2, hsym, hl1, hl2, hl3, hl4,
            hI.le, he1.2, he2.2, he3.2, he4.2⟩
  · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have : IsProbabilityMeasure (colouredOutProb n 2) :=
      isProbabilityMeasure_colouredOutProb (by omega)
    exact measureReal_le_one

/-- If $G_{k\text{-out}}$ is connected, then $\mathcal{A}_q$ does not occur. -/
theorem not_mem_badColorEvent_q_of_connected {n k q : ℕ} (hq : 0 < q)
    (ω : ColouredOutConfig n k) (hconn : (outGraph ω.1).Connected) :
    ω ∉ badColorEvent n k q q hq := by
  rintro ⟨I, hI, hcomp⟩
  have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa [Fintype.card_fin] using hI)
  have hsub : ((outGraph ω.1).colorEdges (colouredOutColoring hq ω) (I : Set (Fin q))) =
      E(outGraph ω.1) := by
    rw [hIuniv, Finset.coe_univ]
    ext e; simp [mem_colorEdges_iff]
  have hres : (outGraph ω.1).restrict E(outGraph ω.1) = outGraph ω.1 := by
    ext v
    · simp
    · simp [restrict_isLink]
  rw [hsub, hres, componentCount_eq_one_iff.mpr hconn, hI, Nat.sub_self] at hcomp
  omega

/-- For every fixed $k \ge 2$ and colour sequence $q(n) > 0$, $\mathcal{A}_{q(n)}$ fails w.h.p. -/
theorem not_mem_badColorEvent_q_whp (k : ℕ) (hk : 2 ≤ k) (qn : ℕ → ℕ) (hqn : ∀ n, 0 < qn n) :
    Whp fun n ↦ (colouredOutProb n k).real (badColorEvent n k (qn n) (qn n) (hqn n))ᶜ := by
  classical
  refine Whp.mono (outGraph_connected_whp k hk) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
    have hkn : k ≤ n - 1 := by omega
    have : IsProbabilityMeasure (colouredOutProb n k) := isProbabilityMeasure_colouredOutProb hkn
    rw [← colouredOutProb_real_fst hkn (fun S ↦ (outGraph S).Connected)]
    exact measureReal_mono (h₂ := measure_ne_top _ _) fun ω hconn ↦
      not_mem_badColorEvent_q_of_connected (hqn n) ω hconn
  · filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
    have : IsProbabilityMeasure (colouredOutProb n k) :=
      isProbabilityMeasure_colouredOutProb (by omega)
    exact measureReal_le_one

end BadColorEvents

end Papers.arxiv_2210_01327
