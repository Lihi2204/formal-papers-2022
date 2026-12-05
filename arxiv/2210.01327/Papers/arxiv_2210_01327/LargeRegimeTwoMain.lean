/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work): Deepak Bal, Alan Frieze, and Paweł Prałat,
"Rainbow spanning trees in randomly coloured $G_{k-out}$", arXiv:2210.01327 (v1),
https://arxiv.org/abs/2210.01327. Copyright © 2022 Deepak Bal, Alan Frieze, and Paweł Prałat.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). This Lean 4 formalization is an
AI-generated adaptation with modifications of the original preprint, provided without warranties
(CC BY 4.0 Section 5) and without endorsement by the authors.
-/

public import Papers.arxiv_2210_01327.Defs
public import Papers.arxiv_2210_01327.BadColorEvents
public import Papers.arxiv_2210_01327.ExpansionSmall

import Papers.arxiv_2210_01327.OutGraphProb
import Papers.arxiv_2210_01327.Expansion
import Papers.arxiv_2210_01327.LargeRegimeBounds
import Papers.arxiv_2210_01327.LargeRegimeTwo
import PaperLib.Combinatorics.Graph.Tree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Large Bad-Colour Regime for $k = 2$: Main Theorem

Proof of the large bad-colour regime for $k = 2$ and $q \in \{n - 1, n\}$,
$n - m_0(n, 2) + 1 \le \ell \le q - 1$, from Section 3.3 (`Rkout.tex`, lines 485–648) of Deepak
Bal, Alan Frieze, and Paweł Prałat, *Rainbow spanning trees
in randomly coloured $G_{k-out}$* (`arXiv:2210.01327v1`):

- `large_regime_two_tendsto_zero`: uniformly over $q \in \{n - 1, n\}$, the probability in
  $G_{2, q}(n)$ of $\bigcup_{\ell = n - m_0(n, 2) + 1}^{q - 1} \mathcal{A}_\ell$ tends to $0$.
- `not_mem_badColorEvent_large_two_whp`: w.h.p. avoidance of the large bad-colour union for any
  sequence $q(n) \in \{n - 1, n\}$.

## Source correspondence

- `Rkout.tex` (Section 3.3, lines 485–648):
  `large_regime_two_tendsto_zero`, `not_mem_badColorEvent_large_two_whp`.

## Formalization Notes

- Replaces the step-by-step $\Psi$-ratio bound (`Rkout.tex`, lines 615–617) by the canonical
  `min'` partition ordering (`card_canon_sum_le`). See `LargeRegimeBounds.lean` and
  `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Graph

namespace Papers.arxiv_2210_01327

open Graph
open scoped Papers.arxiv_2210_01327

section LargeRegimeTwoMain

private lemma mZero_two_div_tendsto_zero' :
    Filter.Tendsto (fun n : ℕ ↦ (mZero n 2 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hlog) :
      Filter.Tendsto (fun n : ℕ ↦ 10002 / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hlog.eventually (eventually_ge_atTop 1), eventually_ge_atTop 3] with n hlog1 _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hloglog : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos hsqrt_pos; rw [Real.log_sqrt hlog_pos.le] at h1; linarith
  have hm_le : (mZero n 2 : ℝ) ≤
      5001 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
    rw [mZero_def]; have := Real.log_nonneg hlog1
    refine (Nat.floor_le (by positivity)).trans_eq ?_; push_cast; field_simp [hlog_pos.ne']; ring
  exact ((div_le_div_of_nonneg_right hm_le hn_pos.le).trans_eq
    (by field_simp [hn_pos.ne', hlog_pos.ne'] : _ = 5001 * (Real.log (Real.log (n : ℝ)) /
      Real.log (n : ℝ)))).trans ((by gcongr : _ ≤ 5001 * (2 * Real.sqrt (Real.log (n : ℝ)) /
      Real.log (n : ℝ))).trans_eq (by
      rw [← mul_div_assoc, div_eq_div_iff hlog_pos.ne' hsqrt_pos.ne']
      nlinarith [Real.mul_self_sqrt hlog_pos.le]))

private lemma outGraph_connected_restrict_comp_card_le {n m : ℕ} {S : OutChoice n 2}
    {H : Graph (Fin n) (Fin n × Fin 2)} (hV : V(H) = Set.univ)
    (hconn : (outGraph S).Connected)
    (hcut_bound : {e : Fin n × Fin 2 | ¬ H.Reachable e.1 (outNeighbor S e.1 e.2)}.ncard ≤
      2 * m + 2) :
    H.componentCount ≤ 2 * m + 3 := by
  classical
  have hVfin : Finite V(H) := by rw [hV]; infer_instance
  have hCfin : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let E_cross : Finset (Fin n × Fin 2) := Finset.univ.filter fun e : Fin n × Fin 2 ↦
    ¬ H.Reachable e.1 (outNeighbor S e.1 e.2)
  let compOf (x : Fin n) : H.ConnectedComponent := H.connectedComponentOf x (hV ▸ Set.mem_univ x)
  let Gc : Graph H.ConnectedComponent (Fin n × Fin 2) :=
    { vertexSet := Set.univ
      IsLink e C₁ C₂ := e ∈ E_cross ∧
        ((C₁ = compOf e.1 ∧ C₂ = compOf (outNeighbor S e.1 e.2)) ∨
          (C₂ = compOf e.1 ∧ C₁ = compOf (outNeighbor S e.1 e.2)))
      isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1, h.2.symm⟩⟩
      eq_or_eq_of_isLink_of_isLink e x y x' y' h₁ h₂ := by
        rcases h₁.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h1.symm
        · exact Or.inr h1.symm
        · exact Or.inr h2.symm
        · exact Or.inl h2.symm
      left_mem_of_isLink _ _ _ _ := Set.mem_univ _ }
  have hGc_V : V(Gc) = Set.univ := rfl
  have hGc_E : E(Gc) ⊆ (E_cross : Set (Fin n × Fin 2)) := by
    rintro e ⟨C₁, C₂, h⟩; exact h.1
  have _ : Finite V(Gc) := by rw [hGc_V]; infer_instance
  have _ : Finite E(Gc) := Set.Finite.subset (Finset.finite_toSet E_cross) hGc_E
  have hGc_conn : Gc.Connected := by
    rw [connected_iff_forall_reachable]
    obtain ⟨v₀, _⟩ := hconn.nonempty
    refine ⟨⟨compOf v₀, Set.mem_univ _⟩, fun C₁ C₂ _ _ ↦ ?_⟩
    obtain ⟨u, hu⟩ := C₁.property.nonempty
    obtain ⟨v, hv⟩ := C₂.property.nonempty
    have hC1 : C₁ = compOf u := C₁.eq_connectedComponentOf hu
    have hC2 : C₂ = compOf v := C₂.eq_connectedComponentOf hv
    rw [hC1, hC2]
    have hreachS : (outGraph S).Reachable u v :=
      hconn.reachable (by rw [vertexSet_outGraph]; exact Set.mem_univ _)
        (by rw [vertexSet_outGraph]; exact Set.mem_univ _)
    have hwalk : ∀ {a b : Fin n} (w : (outGraph S).Walk a b),
        Gc.Reachable (compOf a) (compOf b) := by
      intro a b w
      induction w with
      | nil => exact Reachable.refl (Set.mem_univ _)
      | @cons x z y e hxy rest ih =>
        by_cases hH : H.Reachable x z
        · have heq : compOf x = compOf z :=
            (connectedComponentOf_eq_connectedComponentOf_iff
              (hV ▸ Set.mem_univ x) (hV ▸ Set.mem_univ z)).mpr hH
          rwa [heq]
        · have he_cross : e ∈ E_cross := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hr ↦ by
            rcases (outGraph_isLink S e x z).mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hH hr
            · exact hH hr.symm⟩
          have hlink : Gc.IsLink e (compOf x) (compOf z) := by
            refine ⟨he_cross, ?_⟩
            rcases (outGraph_isLink S e x z).mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          exact hlink.reachable.trans ih
    exact hreachS.elim hwalk
  have hcomp1 : Gc.componentCount = 1 := componentCount_eq_one_iff.mpr hGc_conn
  have hncard := Gc.ncard_vertexSet_le_ncard_edgeSet_add_componentCount
  rw [hcomp1] at hncard
  have hV_eq : V(Gc).ncard = H.componentCount := by
    rw [hGc_V, Set.ncard_univ, componentCount_def]
  have hE_le : E(Gc).ncard ≤
      {e : Fin n × Fin 2 | ¬ H.Reachable e.1 (outNeighbor S e.1 e.2)}.ncard := by
    refine Set.ncard_le_ncard (fun e he ↦ ?_) (Set.toFinite _)
    simpa [E_cross] using hGc_E he
  omega

private lemma restrict_comp_outCut_le {n : ℕ} {S : OutChoice n 2}
    {H : Graph (Fin n) (Fin n × Fin 2)} (hHS : H ≤ outGraph S)
    (C : H.ConnectedComponent) (VC : Finset (Fin n)) (hVC : V(C.1) = (VC : Set (Fin n))) :
    ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e : Fin n × Fin 2 ↦
      e.1 ∈ VC ∧ outNeighbor S e.1 e.2 ∉ VC).card ≤ VC.card + 1 := by
  classical
  let slots : Finset (Fin n × Fin 2) := VC ×ˢ (Finset.univ : Finset (Fin 2))
  have hslots : slots.card = 2 * VC.card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hadd := Finset.card_filter_add_card_filter_not (s := slots)
    (fun e ↦ outNeighbor S e.1 e.2 ∈ VC)
  have hSout_eq : slots.filter (fun e ↦ ¬ outNeighbor S e.1 e.2 ∈ VC) =
      Finset.univ.filter fun e : Fin n × Fin 2 ↦ e.1 ∈ VC ∧ outNeighbor S e.1 e.2 ∉ VC := by
    ext e; simp [slots]
  have hE_C1 : E(C.1) ⊆ ((slots.filter fun e ↦ outNeighbor S e.1 e.2 ∈ VC : Finset _) :
      Set (Fin n × Fin 2)) := by
    intro e he
    obtain ⟨x, y, hlinkC⟩ := exists_isLink_of_mem_edgeSet he
    have hxC : x ∈ VC := by simpa [hVC] using hlinkC.left_mem
    have hyC : y ∈ VC := by simpa [hVC] using hlinkC.right_mem
    have hlinkS : (outGraph S).IsLink e x y := hlinkC.mono (C.property.le.trans hHS)
    rcases (outGraph_isLink S e x y).mp hlinkS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxC, Finset.mem_univ _⟩, hyC⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyC, Finset.mem_univ _⟩, hxC⟩
  have _ : Finite V(C.1) := by rw [hVC]; exact Finset.finite_toSet VC
  have _ : Finite E(C.1) := Set.Finite.subset (Finset.finite_toSet _) hE_C1
  have htree := C.1.ncard_vertexSet_le_ncard_edgeSet_add_componentCount
  rw [componentCount_eq_one_iff.mpr C.property.connected, hVC, Set.ncard_coe_finset] at htree
  have hE_le : E(C.1).ncard ≤ (slots.filter fun e ↦ outNeighbor S e.1 e.2 ∈ VC).card := by
    rw [← Set.ncard_coe_finset (slots.filter fun e ↦ outNeighbor S e.1 e.2 ∈ VC)]
    exact Set.ncard_le_ncard hE_C1 (Finset.finite_toSet _)
  rw [← hSout_eq]
  omega

private lemma large_two_extract {n q m : ℕ} (hn90 : 90 * m ≤ n) (hm1 : 1 ≤ m) (hmm0 : m ≤ mZero n 2)
    (hq : 0 < q) (hq_cases : q = n - 1 ∨ q = n) {ω : ColouredOutConfig n 2}
    (hexp : ∀ (m' : ℕ) (U : Finset (Fin n)), 1 ≤ m' → m' ≤ mZero n 2 →
      9 * m' ≤ U.card → U.card ≤ n / 2 → 2 * m' + 2 < outEdgeCutCount ω.1 U)
    (hconn : (outGraph ω.1).Connected)
    (hbad : ω ∈ badColorEvent n 2 q (q - m) hq) :
    ∃ (p : ℕ), m + 2 ≤ p ∧ p ≤ 2 * m + 3 ∧
      ∃ (s : ℕ), p - 1 ≤ s ∧ s ≤ 9 * m ∧
      ∃ (c : Fin (p - 1) → ℕ), c ∈ Comp (p - 1) s ∧
      ∃ (V_sub : Fin (p - 1) → Finset (Fin n)),
        Pairwise (fun i j ↦ Disjoint (V_sub i) (V_sub j)) ∧
        (∀ j, (V_sub j).card = c j) ∧
        (∃ hne : ∀ j, (V_sub j).Nonempty, StrictMono fun j ↦ (V_sub j).min' (hne j)) ∧
        let V₀ : Finset (Fin n) := Finset.univ \ (Finset.univ.biUnion V_sub)
        let V : Fin p → Finset (Fin n) := fun i ↦
          if h0 : i.1 = 0 then V₀ else V_sub ⟨i.1 - 1, by omega⟩
        (∀ i, 1 ≤ (V i).card) ∧ (V₀.card = n - s) ∧ (∑ i : Fin p, (V i).card = n) ∧
        Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧
        ∃ (Δ : Fin p → ℕ),
          (∀ i, Δ i ≤ (V i).card + 1) ∧
          (∑ i : Fin p, Δ i ≤ 2 * m + 2) ∧
          (∀ i : Fin p, ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
            e.1 ∈ V i ∧ outNeighbor ω.1 e.1 e.2 ∉ V i).card = Δ i) ∧
          ∃ J ∈ (Finset.univ : Finset (Fin q)).powersetCard m,
            ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
              ∃ i : Fin p, e.1 ∈ V i ∧ outNeighbor ω.1 e.1 e.2 ∉ V i) ⊆
              (compTokensTwo n hq J).image ω.2 := by
  classical
  obtain ⟨I, hIc, hcomp⟩ := hbad
  have hqm : m ≤ q := by omega
  let H := (outGraph ω.1).restrict
    ((outGraph ω.1).colorEdges (colouredOutColoring hq ω) (I : Set (Fin q)))
  have hV_H : V(H) = Set.univ := by rw [vertexSet_restrict, vertexSet_outGraph]
  have _ : Finite V(H) := by rw [hV_H]; infer_instance
  have _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let J : Finset (Fin q) := Iᶜ
  have hJc : J.card = m := by rw [Finset.card_compl, Fintype.card_fin, hIc]; omega
  have hCT_card : (compTokensTwo n hq J).card ≤ 2 * m + 2 := by
    rw [card_compTokensTwo (by omega) hq hq_cases J, hJc]
    rcases hq_cases with rfl | rfl <;> omega
  let V_C (C : H.ConnectedComponent) : Finset (Fin n) := Finset.univ.filter fun v ↦ v ∈ V(C.1)
  have hVC_disj : ∀ C₁ C₂ : H.ConnectedComponent, C₁ ≠ C₂ → Disjoint (V_C C₁) (V_C C₂) :=
    fun C₁ C₂ hne ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦ hne
      ((C₁.eq_connectedComponentOf (mem_filter.mp h1).2).trans
        (C₂.eq_connectedComponentOf (mem_filter.mp h2).2).symm)
  have hVC_ne : ∀ C : H.ConnectedComponent, 1 ≤ (V_C C).card := fun C ↦ by
    obtain ⟨v, hv⟩ := C.property.nonempty
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  have hVC_sum : ∑ C : H.ConnectedComponent, (V_C C).card = n := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := fun v : Fin n ↦ H.connectedComponentOf v (hV_H ▸ Set.mem_univ v))
      (s := (univ : Finset (Fin n))) (t := (univ : Finset H.ConnectedComponent))
      (fun _ _ ↦ Finset.mem_univ _)
    rw [card_univ, Fintype.card_fin] at hpart
    calc ∑ C : H.ConnectedComponent, (V_C C).card
        = ∑ C : H.ConnectedComponent, (univ.filter fun v : Fin n ↦
            H.connectedComponentOf v (hV_H ▸ Set.mem_univ v) = C).card := by
          refine sum_congr rfl fun C _ ↦ congrArg card ?_
          ext v; simp only [V_C, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hv ↦ (C.eq_connectedComponentOf hv).symm,
            fun hv ↦ hv ▸ mem_vertexSet_connectedComponentOf_self _⟩
      _ = n := hpart.symm
  have hbi_card (A : Finset H.ConnectedComponent) :
      (A.biUnion V_C).card = ∑ C ∈ A, (V_C C).card :=
    card_biUnion fun C₁ _ C₂ _ hne ↦ hVC_disj C₁ C₂ hne
  have hcut_all_sub :
      ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
        ¬ H.Reachable e.1 (outNeighbor ω.1 e.1 e.2)).image ω.2.symm ⊆ compTokensTwo n hq J := by
    rintro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    refine mem_compTokensTwo_of_mem hq (Finset.mem_compl.mpr fun hcolI ↦ ?_)
    have hnot := (Finset.mem_filter.mp he).2
    have he_H : H.IsLink e e.1 (outNeighbor ω.1 e.1 e.2) := by
      rw [restrict_isLink]
      exact ⟨mem_colorEdges_iff.mpr ⟨by simp [edgeSet_outGraph], by
        simpa [colouredOutColoring_def] using hcolI⟩,
        (outGraph_isLink ω.1 e e.1 _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    exact hnot he_H.reachable
  have hcut_card :
      ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
        ¬ H.Reachable e.1 (outNeighbor ω.1 e.1 e.2)).card ≤ 2 * m + 2 := by
    calc _ = (((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
          ¬ H.Reachable e.1 (outNeighbor ω.1 e.1 e.2)).image ω.2.symm).card :=
          (Finset.card_image_of_injective _ ω.2.symm.injective).symm
      _ ≤ (compTokensTwo n hq J).card := Finset.card_le_card hcut_all_sub
      _ ≤ 2 * m + 2 := hCT_card
  have hcomp_lb : m + 2 ≤ H.componentCount := by
    change q - I.card + 2 ≤ H.componentCount at hcomp; rw [hIc] at hcomp; omega
  have hcomp_ub : H.componentCount ≤ 2 * m + 3 :=
    outGraph_connected_restrict_comp_card_le hV_H hconn (by
      simpa only [← Set.ncard_coe_finset, Finset.coe_filter, Finset.mem_univ, true_and]
        using hcut_card)
  have hcut_A (A : Finset H.ConnectedComponent) :
      outEdgeCutCount ω.1 (A.biUnion V_C) ≤ 2 * m + 2 := by
    let W := A.biUnion V_C
    have hsub_e : ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
          (e.1 ∈ W ∧ outNeighbor ω.1 e.1 e.2 ∉ W) ∨
          (e.1 ∉ W ∧ outNeighbor ω.1 e.1 e.2 ∈ W)) ⊆
        ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
          ¬ H.Reachable e.1 (outNeighbor ω.1 e.1 e.2)) := by
      intro e he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hr ↦ ?_⟩
      have hsame : ∀ C : H.ConnectedComponent,
          e.1 ∈ V_C C ↔ outNeighbor ω.1 e.1 e.2 ∈ V_C C := fun C ↦ by
        simp only [V_C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h1 ↦ (C.eq_connectedComponentOf h1 ▸
            (mem_vertexSet_connectedComponentOf_iff (hV_H ▸ Set.mem_univ _)).mpr hr),
          fun h2 ↦ (C.eq_connectedComponentOf h2 ▸
            (mem_vertexSet_connectedComponentOf_iff (hV_H ▸ Set.mem_univ _)).mpr hr.symm)⟩
      have hW_iff : e.1 ∈ W ↔ outNeighbor ω.1 e.1 e.2 ∈ W := by
        simp only [W, Finset.mem_biUnion]
        exact ⟨fun ⟨C, hCA, hC1⟩ ↦ ⟨C, hCA, (hsame C).mp hC1⟩,
          fun ⟨C, hCA, hC2⟩ ↦ ⟨C, hCA, (hsame C).mpr hC2⟩⟩
      rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (hW_iff.mp h1)
      · exact h1 (hW_iff.mpr h2)
    rw [outEdgeCutCount_def]
    exact (Finset.card_le_card hsub_e).trans hcut_card
  have hexists_big : ∃ C₁ : H.ConnectedComponent, n / 2 < (V_C C₁).card := by
    by_contra hno; push Not at hno
    have hlt9 : ∀ C : H.ConnectedComponent, (V_C C).card < 9 * m := fun C ↦ by
      by_contra hge; push Not at hge
      have hcut : outEdgeCutCount ω.1 (V_C C) ≤ 2 * m + 2 := by
        simpa [Finset.biUnion_singleton] using hcut_A {C}
      have hexpC := hexp m (V_C C) hm1 hmm0 hge (hno C)
      omega
    let S_A : Finset (Finset H.ConnectedComponent) :=
      (Finset.univ : Finset H.ConnectedComponent).powerset.filter
        fun A ↦ (A.biUnion V_C).card < 9 * m
    have hSA_ne : S_A.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by
      simp only [Finset.biUnion_empty, Finset.card_empty]; omega⟩⟩
    obtain ⟨A₀, hA₀_mem, hA₀_max⟩ := exists_max_image S_A Finset.card hSA_ne
    have hA₀_card : (A₀.biUnion V_C).card < 9 * m := (mem_filter.mp hA₀_mem).2
    have hA₀_ne_univ : A₀ ≠ Finset.univ := fun h ↦ by
      rw [h, hbi_card, hVC_sum] at hA₀_card; omega
    obtain ⟨C₀, hC₀⟩ : ∃ C₀ : H.ConnectedComponent, C₀ ∉ A₀ := by
      by_contra hall; push Not at hall; exact hA₀_ne_univ (eq_univ_of_forall hall)
    have hnot_ins : insert C₀ A₀ ∉ S_A := fun hmem ↦ by
      have := hA₀_max _ hmem; rw [card_insert_of_notMem hC₀] at this; omega
    have hge9 : 9 * m ≤ ((insert C₀ A₀).biUnion V_C).card := by
      by_contra hlt
      exact hnot_ins (mem_filter.mpr ⟨mem_powerset.mpr (Finset.subset_univ _), not_le.mp hlt⟩)
    have hle_half : ((insert C₀ A₀).biUnion V_C).card ≤ n / 2 := by
      rw [Finset.biUnion_insert, card_union_of_disjoint (Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
        obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hv2
        exact Finset.disjoint_left.mp (hVC_disj C₀ C fun h ↦ hC₀ (h ▸ hC)) hv1 hvC)]
      have := hlt9 C₀; omega
    have hexp_ins := hexp m ((insert C₀ A₀).biUnion V_C) hm1 hmm0 hge9 hle_half
    have hcut_ins := hcut_A (insert C₀ A₀)
    omega
  obtain ⟨C₁, hC₁_big⟩ := hexists_big
  let p := H.componentCount
  have hp_ge : m + 2 ≤ p := hcomp_lb
  have hp_le : p ≤ 2 * m + 3 := hcomp_ub
  let Cs_rem : Finset H.ConnectedComponent := Finset.univ.erase C₁
  have hCs_rem_card : Cs_rem.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ C₁), Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← componentCount_def]
  let minVert (C : H.ConnectedComponent) : Fin n :=
    (V_C C).min' (Finset.card_pos.mp (hVC_ne C))
  have hminVert_inj : Set.InjOn minVert (Cs_rem : Set H.ConnectedComponent) :=
    fun C_a _ C_b _ heq ↦ by
      have hma : minVert C_a ∈ V_C C_a := Finset.min'_mem _ _
      have hmb : minVert C_a ∈ V_C C_b := heq ▸ Finset.min'_mem _ _
      by_contra hne
      exact Finset.disjoint_left.mp (hVC_disj C_a C_b hne) hma hmb
  let M_rem : Finset (Fin n) := Cs_rem.image minVert
  have hM_rem_card : M_rem.card = p - 1 :=
    (Finset.card_image_of_injOn hminVert_inj).trans hCs_rem_card
  let emb := M_rem.orderEmbOfFin hM_rem_card
  let C_rem (j : Fin (p - 1)) : H.ConnectedComponent :=
    Classical.choose (Finset.mem_image.mp (Finset.orderEmbOfFin_mem M_rem hM_rem_card j))
  have hC_rem_spec (j : Fin (p - 1)) :
      C_rem j ∈ Cs_rem ∧ minVert (C_rem j) = emb j :=
    Classical.choose_spec (Finset.mem_image.mp (Finset.orderEmbOfFin_mem M_rem hM_rem_card j))
  have hC_rem_inj : Function.Injective C_rem := fun j₁ j₂ heq ↦ emb.injective
    ((hC_rem_spec j₁).2.symm.trans ((congrArg minVert heq).trans (hC_rem_spec j₂).2))
  let V_sub : Fin (p - 1) → Finset (Fin n) := fun j ↦ V_C (C_rem j)
  have hVsub_ne : ∀ j : Fin (p - 1), (V_sub j).Nonempty := fun j ↦
    Finset.card_pos.mp (hVC_ne _)
  have hVsub_mono : StrictMono fun j : Fin (p - 1) ↦ (V_sub j).min' (hVsub_ne j) := by
    intro j₁ j₂ hj
    dsimp only
    rw [show (V_sub j₁).min' (hVsub_ne j₁) = minVert (C_rem j₁) from rfl,
      show (V_sub j₂).min' (hVsub_ne j₂) = minVert (C_rem j₂) from rfl,
      (hC_rem_spec j₁).2, (hC_rem_spec j₂).2]
    exact emb.strictMono hj
  let U : Finset (Fin n) := Cs_rem.biUnion V_C
  let s := U.card
  have hU_compl : U = (V_C C₁)ᶜ := by
    ext v; simp only [U, Cs_rem, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_compl, V_C, Finset.mem_filter, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨C, hne, hvC⟩ hC1
      exact hne ((C.eq_connectedComponentOf hvC).trans (C₁.eq_connectedComponentOf hC1).symm)
    · intro hvC1
      exact ⟨H.connectedComponentOf v (hV_H ▸ Set.mem_univ v),
        fun heq ↦ hvC1 (heq ▸ mem_vertexSet_connectedComponentOf_self _),
        mem_vertexSet_connectedComponentOf_self _⟩
  have hU_half : s ≤ n / 2 := by
    dsimp [s]; rw [hU_compl, Finset.card_compl, Fintype.card_fin]; omega
  have hU_lt9 : s ≤ 9 * m := by
    by_contra hlt; push Not at hlt
    have hexpU := hexp m U hm1 hmm0 hlt.le hU_half
    have hcutU : outEdgeCutCount ω.1 U ≤ 2 * m + 2 := hcut_A Cs_rem
    omega
  have hbi_sub : (Finset.univ : Finset (Fin (p - 1))).biUnion V_sub = U := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, V_sub, U]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨C_rem j, (hC_rem_spec j).1, hj⟩
    · rintro ⟨C, hC, hvC⟩
      have hmC : minVert C ∈ M_rem := Finset.mem_image_of_mem _ hC
      let j : Fin (p - 1) := (M_rem.orderIsoOfFin hM_rem_card).symm ⟨minVert C, hmC⟩
      have hemb : emb j = minVert C := by
        dsimp [emb, j]
        rw [← Finset.coe_orderIsoOfFin_apply M_rem hM_rem_card]
        exact congrArg Subtype.val ((M_rem.orderIsoOfFin hM_rem_card).apply_symm_apply ⟨_, hmC⟩)
      have hCeq : C_rem j = C :=
        hminVert_inj (hC_rem_spec j).1 hC ((hC_rem_spec j).2.trans hemb)
      exact ⟨j, hCeq.symm ▸ hvC⟩
  have hVsub_disj : Pairwise (fun i j ↦ Disjoint (V_sub i) (V_sub j)) := fun i j hij ↦
    hVC_disj _ _ (hC_rem_inj.ne hij)
  have hc_sum : ∑ j : Fin (p - 1), (V_sub j).card = s := by
    dsimp [s]; rw [← hbi_sub, Finset.card_biUnion fun i _ j _ hij ↦ hVsub_disj hij]
  have hs_ge : p - 1 ≤ s := by
    rw [← hc_sum]
    calc p - 1 = ∑ _j : Fin (p - 1), 1 := by simp
      _ ≤ ∑ j : Fin (p - 1), (V_sub j).card := Finset.sum_le_sum fun j _ ↦ hVC_ne _
  let c : Fin (p - 1) → ℕ := fun j ↦ (V_sub j).card
  have hc_mem : c ∈ Comp (p - 1) s := mem_comp_iff.mpr ⟨fun j ↦ hVC_ne _, hc_sum⟩
  let V₀ : Finset (Fin n) := Finset.univ \ (Finset.univ.biUnion V_sub)
  have hV₀_eq : V₀ = V_C C₁ := by
    dsimp [V₀]; rw [hbi_sub, hU_compl, ← Finset.compl_eq_univ_sdiff, compl_compl]
  have hV₀_card : V₀.card = n - s := by
    dsimp [V₀, s]; rw [hbi_sub, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  let C_idx' : Fin p → H.ConnectedComponent := fun i ↦
    if h0 : i.1 = 0 then C₁ else C_rem ⟨i.1 - 1, by omega⟩
  have hC_idx_inj : Function.Injective C_idx' := fun i₁ i₂ h ↦ by
    dsimp [C_idx'] at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (h1.trans h2.symm)
    · exact absurd h.symm (Finset.mem_erase.mp (hC_rem_spec _).1).1
    · exact absurd h (Finset.mem_erase.mp (hC_rem_spec _).1).1
    · have heq := congrArg Fin.val (hC_rem_inj h)
      dsimp at heq; exact Fin.ext (by omega)
  let V : Fin p → Finset (Fin n) := fun i ↦
    if h0 : i.1 = 0 then V₀ else V_sub ⟨i.1 - 1, by omega⟩
  have hV_eq_VC : ∀ i : Fin p, V i = V_C (C_idx' i) := fun i ↦ by
    dsimp [V, C_idx', V_sub]; split_ifs with h0
    · exact hV₀_eq
    · rfl
  have hV_ne : ∀ i : Fin p, 1 ≤ (V i).card := fun i ↦ by rw [hV_eq_VC]; exact hVC_ne _
  have hV_disj : Pairwise (fun i j ↦ Disjoint (V i) (V j)) := fun i j hij ↦ by
    dsimp only; rw [hV_eq_VC, hV_eq_VC]; exact hVC_disj _ _ (hC_idx_inj.ne hij)
  have hV_sum : ∑ i : Fin p, (V i).card = n := by
    let p' := p - 1
    have hp_eq : p = p' + 1 := by omega
    have hsplit : ∑ i : Fin p, (V i).card = V₀.card + ∑ j : Fin p', (V_sub j).card := by
      let eFin : Fin (p' + 1) ≃ Fin p := finCongr hp_eq.symm
      rw [← Equiv.sum_comp eFin, Fin.sum_univ_succ]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ ↦ by dsimp [eFin, V, p'])
    rw [hsplit, hV₀_card, hc_sum]; omega
  let Δ : Fin p → ℕ := fun i ↦
    ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
      e.1 ∈ V i ∧ outNeighbor ω.1 e.1 e.2 ∉ V i).card
  have hΔ_le : ∀ i, Δ i ≤ (V i).card + 1 := fun i ↦ by
    dsimp [Δ]; exact restrict_comp_outCut_le restrict_le (C_idx' i) (V i) (by
      rw [hV_eq_VC]; ext x; simp [V_C])
  let cutSlots (i : Fin p) : Finset (Fin n × Fin 2) :=
    Finset.univ.filter fun e ↦ e.1 ∈ V i ∧ outNeighbor ω.1 e.1 e.2 ∉ V i
  have hcutSlots_disj : Pairwise (fun i j ↦ Disjoint (cutSlots i) (cutSlots j)) := fun i j hij ↦
    Finset.disjoint_left.mpr fun e ha hb ↦
      Finset.disjoint_left.mp (hV_disj hij) (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1
  have hcutUnion_sub :
      (Finset.univ.filter fun e : Fin n × Fin 2 ↦
        ∃ i : Fin p, e.1 ∈ V i ∧ outNeighbor ω.1 e.1 e.2 ∉ V i) ⊆
      (Finset.univ.filter fun e : Fin n × Fin 2 ↦
        ¬ H.Reachable e.1 (outNeighbor ω.1 e.1 e.2)) := by
    intro e he
    obtain ⟨i, h1, h2⟩ := (Finset.mem_filter.mp he).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hr ↦ ?_⟩
    rw [hV_eq_VC i] at h1 h2
    have hC_eq : C_idx' i = H.connectedComponentOf e.1 (hV_H ▸ Set.mem_univ _) :=
      (C_idx' i).eq_connectedComponentOf (Finset.mem_filter.mp h1).2
    exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC_eq ▸
      (mem_vertexSet_connectedComponentOf_iff _).mpr hr⟩)
  have hsum_Δ : ∑ i : Fin p, Δ i ≤ 2 * m + 2 := by
    have heq_uni : (Finset.univ : Finset (Fin p)).biUnion cutSlots =
        Finset.univ.filter fun e : Fin n × Fin 2 ↦
          ∃ i : Fin p, e.1 ∈ V i ∧ outNeighbor ω.1 e.1 e.2 ∉ V i := by
      ext e; simp [cutSlots]
    calc ∑ i : Fin p, Δ i = ((Finset.univ : Finset (Fin p)).biUnion cutSlots).card :=
          (Finset.card_biUnion fun i _ j _ hij ↦ hcutSlots_disj hij).symm
      _ ≤ ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
            ¬ H.Reachable e.1 (outNeighbor ω.1 e.1 e.2)).card := by
          rw [heq_uni]; exact Finset.card_le_card hcutUnion_sub
      _ ≤ 2 * m + 2 := hcut_card
  exact ⟨p, hp_ge, hp_le, s, hs_ge, hU_lt9, c, hc_mem, V_sub,
    hVsub_disj, fun j ↦ rfl, ⟨hVsub_ne, hVsub_mono⟩, hV_ne, hV₀_card, hV_sum, hV_disj,
    Δ, hΔ_le, hsum_Δ, fun i ↦ rfl, J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJc⟩,
    fun e he ↦ by
      have hi_mem := hcut_all_sub (Finset.mem_image_of_mem _ (hcutUnion_sub he))
      exact Finset.mem_image.mpr ⟨ω.2.symm e, hi_mem, by simp⟩⟩

private lemma large_two_fixed_tuple_prob_le {n q m p : ℕ} (hn90 : 90 * m ≤ n) (hm1 : 1 ≤ m)
    (hq : 0 < q) (hq_cases : q = n - 1 ∨ q = n)
    (J : Finset (Fin q)) (hJ : J.card = m)
    (V : Fin p → Finset (Fin n)) (hV_ne : ∀ i, 1 ≤ (V i).card)
    (hV_sum : ∑ i : Fin p, (V i).card = n)
    (hV_disj : Pairwise (fun i j ↦ Disjoint (V i) (V j)))
    (Δ : Fin p → ℕ) (hΔ_le : ∀ i, Δ i ≤ 2 * (V i).card) :
    (colouredOutProb n 2).real {ω : ColouredOutConfig n 2 |
      (∀ i : Fin p, ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
        e.1 ∈ V i ∧ outNeighbor ω.1 e.1 e.2 ∉ V i).card = Δ i) ∧
      ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
        ∃ i : Fin p, e.1 ∈ V i ∧ outNeighbor ω.1 e.1 e.2 ∉ V i) ⊆
        (compTokensTwo n hq J).image ω.2} ≤
      (4 * (m : ℝ) + 4) ^ 2 / (((2 * n).choose (2 * m) : ℕ) : ℝ) /
        ((n : ℝ) ^ (2 * n - 2 * m)) *
      ∏ i : Fin p, fTerm (V i).card (Δ i) := by
  classical
  have hn3 : 3 ≤ n := by omega
  have hn2 : 2 ≤ n - 1 := by omega
  have : IsProbabilityMeasure (colouredOutProb n 2) := isProbabilityMeasure_colouredOutProb hn2
  have : IsProbabilityMeasure (kOutProb n 2) := isProbabilityMeasure_kOutProb hn2
  have : IsProbabilityMeasure (colorAssignProb n 2) := isProbabilityMeasure_colorAssignProb n 2
  let P_out (S : OutChoice n 2) : Prop :=
    ∀ i : Fin p, ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
      e.1 ∈ V i ∧ outNeighbor S e.1 e.2 ∉ V i).card = Δ i
  let cutSet (S : OutChoice n 2) : Finset (Fin n × Fin 2) :=
    Finset.univ.filter fun e ↦ ∃ i : Fin p, e.1 ∈ V i ∧ outNeighbor S e.1 e.2 ∉ V i
  let Q_col (S : OutChoice n 2) (π : ColorAssign n 2) : Prop :=
    cutSet S ⊆ (compTokensTwo n hq J).image π
  have hcut_card : ∀ S : OutChoice n 2, P_out S → (cutSet S).card = ∑ i : Fin p, Δ i := by
    intro S hP
    let cutSlots (i : Fin p) : Finset (Fin n × Fin 2) :=
      Finset.univ.filter fun e ↦ e.1 ∈ V i ∧ outNeighbor S e.1 e.2 ∉ V i
    have heq_uni : (Finset.univ : Finset (Fin p)).biUnion cutSlots = cutSet S := by
      ext e; simp [cutSlots, cutSet]
    have hdisj : Pairwise (fun i j ↦ Disjoint (cutSlots i) (cutSlots j)) := fun i j hij ↦
      Finset.disjoint_left.mpr fun e ha hb ↦
        Finset.disjoint_left.mp (hV_disj hij) (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1
    rw [← heq_uni, Finset.card_biUnion fun i _ j _ hij ↦ hdisj hij]
    exact Finset.sum_congr rfl fun i _ ↦ hP i
  by_cases hfit : ∑ i : Fin p, Δ i ≤ (compTokensTwo n hq J).card
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let M_col : ℝ :=
      ((4 * (m : ℝ) + 4) ^ 2 / (((2 * n).choose (2 * m) : ℕ) : ℝ) / ((n : ℝ) ^ (2 * n - 2 * m))) *
        ((n : ℝ) ^ (2 * n - ∑ i : Fin p, Δ i))
    have hcond : (colouredOutProb n 2).real
          {ω : ColouredOutConfig n 2 | P_out ω.1 ∧ Q_col ω.1 ω.2} ≤
        (kOutProb n 2).real {S : OutChoice n 2 | P_out S} * M_col := by
      refine colouredOutProb_cond_le hn2 P_out Q_col M_col fun S hPS ↦ ?_
      have hC_card : (cutSet S).card = ∑ i : Fin p, Δ i := hcut_card S hPS
      have hC_le : (cutSet S).card ≤ (compTokensTwo n hq J).card := hC_card ▸ hfit
      have hcol := colorAssign_subset_image_prob_le hn3 hm1 hn90 hq hq_cases J hJ (cutSet S) hC_le
      rw [hC_card] at hcol
      have heq_pi : (Finset.univ.filter fun π : ColorAssign n 2 ↦ Q_col S π) =
          Finset.univ.filter fun π : ColorAssign n 2 ↦
            cutSet S ⊆ (compTokensTwo n hq J).image π := rfl
      have hprob_pi : ((Finset.univ.filter fun π : ColorAssign n 2 ↦ Q_col S π).card : ℝ) /
            (Fintype.card (ColorAssign n 2) : ℝ) =
          (colorAssignProb n 2).real {π : ColorAssign n 2 |
            cutSet S ⊆ (compTokensTwo n hq J).image π} := by
        rw [show {π : ColorAssign n 2 | cutSet S ⊆ (compTokensTwo n hq J).image π} =
            ((Finset.univ.filter fun π : ColorAssign n 2 ↦
              cutSet S ⊆ (compTokensTwo n hq J).image π : Finset _) : Set _) from by
                ext π; simp, colorAssignProb_real_finset, heq_pi]
      rw [hprob_pi]
      exact (div_le_iff₀ (pow_pos hn_pos _)).mp hcol
    have hout := outChoice_part_prob_le hn3 V hV_ne hV_disj Δ hΔ_le
    have hpow_tot : ∏ i : Fin p, ((n : ℝ) ^ (2 * (V i).card - Δ i)) =
        (n : ℝ) ^ (2 * n - ∑ i : Fin p, Δ i) := by
      have hsum_eq :
          ∑ i : Fin p, (2 * (V i).card - Δ i) = 2 * n - ∑ i : Fin p, Δ i := by
        have h_mul_sum : ∑ i : Fin p, (2 * (V i).card) = 2 * n := by
          rw [← Finset.mul_sum Finset.univ (fun i ↦ (V i).card) 2, hV_sum]
        zify [Finset.sum_le_sum fun i _ ↦ hΔ_le i,
          show ∑ i : Fin p, Δ i ≤ 2 * n from by
            rw [← h_mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hΔ_le i]
        simp_rw [Nat.cast_sub (hΔ_le _)]
        rw [Finset.sum_sub_distrib, ← Nat.cast_sum, h_mul_sum, Nat.cast_mul, Nat.cast_ofNat]
      rw [← hsum_eq, Finset.prod_pow_eq_pow_sum]
    have hprod_eq : ∏ i : Fin p, ((Nat.choose (2 * (V i).card) (Δ i) : ℝ) *
          (((V i).card : ℝ) / (n : ℝ)) ^ (2 * (V i).card - Δ i)) =
        (∏ i : Fin p, fTerm (V i).card (Δ i)) /
          (n : ℝ) ^ (2 * n - ∑ i : Fin p, Δ i) := by
      rw [← hpow_tot, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [fTerm_def, div_pow]; ring
    have hm_nonneg : 0 ≤ M_col := by dsimp [M_col]; positivity
    have hpow_ne : (n : ℝ) ^ (2 * n - ∑ i : Fin p, Δ i) ≠ 0 := (pow_pos hn_pos _).ne'
    calc (colouredOutProb n 2).real {ω : ColouredOutConfig n 2 | P_out ω.1 ∧ Q_col ω.1 ω.2}
        ≤ (kOutProb n 2).real {S : OutChoice n 2 | P_out S} * M_col := hcond
      _ ≤ (∏ i : Fin p, ((Nat.choose (2 * (V i).card) (Δ i) : ℝ) *
            (((V i).card : ℝ) / (n : ℝ)) ^ (2 * (V i).card - Δ i))) * M_col :=
          mul_le_mul_of_nonneg_right hout hm_nonneg
      _ = ((∏ i : Fin p, fTerm (V i).card (Δ i)) / (n : ℝ) ^ (2 * n - ∑ i : Fin p, Δ i)) *
            M_col := by rw [hprod_eq]
      _ = (4 * (m : ℝ) + 4) ^ 2 / (((2 * n).choose (2 * m) : ℕ) : ℝ) /
            ((n : ℝ) ^ (2 * n - 2 * m)) *
            ∏ i : Fin p, fTerm (V i).card (Δ i) := by
          dsimp [M_col]; field_simp [hpow_ne]
  · have hemp : {ω : ColouredOutConfig n 2 | P_out ω.1 ∧ Q_col ω.1 ω.2} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hP, hQ⟩
      have h1 := hcut_card ω.1 hP
      have h2 := (Finset.card_le_card hQ).trans Finset.card_image_le
      omega
    rw [hemp, measureReal_empty]
    have hf_nn : ∀ i : Fin p, 0 ≤ fTerm (V i).card (Δ i) := fun i ↦ by rw [fTerm_def]; positivity
    have hprod_nn : 0 ≤ ∏ i : Fin p, fTerm (V i).card (Δ i) := Finset.prod_nonneg fun i _ ↦ hf_nn i
    positivity

private lemma strictMono_perm_eq_id {q : ℕ} (τ : Equiv.Perm (Fin q)) (hτ : StrictMono τ) :
    ∀ i : Fin q, τ i = i := fun i ↦ by
  classical
  have hbij : (Finset.univ.filter fun j : Fin q ↦ j < i).card =
      (Finset.univ.filter fun k : Fin q ↦ k < τ i).card :=
    Finset.card_bij (fun j _ ↦ τ j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ τ.injective h)
      (fun k hk ↦ ⟨τ.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hτ.lt_iff_lt.mp (by simpa using (Finset.mem_filter.mp hk).2)⟩, by simp⟩)
  have hcard : ∀ x : Fin q, (Finset.univ.filter fun y : Fin q ↦ y < x).card = x.1 := fun x ↦
    (Finset.card_bij (fun y _ ↦ y.1)
      (fun y hy ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun t ht ↦ ⟨⟨t, lt_trans (Finset.mem_range.mp ht) x.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)).trans
      (Finset.card_range x.1)
  rw [hcard i, hcard (τ i)] at hbij
  exact Fin.ext hbij.symm

private lemma card_canon_sum_le {n q s : ℕ} (hsn : s ≤ n) :
    ∑ c ∈ Comp q s,
      (Nat.card {V : Fin q → Finset (Fin n) //
          Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧
          (∀ j, (V j).card = c j) ∧
          (∃ hne : ∀ j, (V j).Nonempty, StrictMono fun j ↦ (V j).min' (hne j))} : ℝ) *
        (((n - s : ℕ) : ℝ) ^ (2 * (n - s)) * ∏ j : Fin q, ((c j : ℝ) ^ (2 * c j))) ≤
      ((n.factorial : ℝ) / (q.factorial : ℝ)) *
        ∑ c ∈ Comp q s,
          (((n - s : ℕ) : ℝ) ^ (2 * (n - s)) / ((n - s).factorial : ℝ)) *
            ∏ j : Fin q, ((c j : ℝ) ^ (2 * c j) / ((c j).factorial : ℝ)) := by
  classical
  let CanonSet (c : Fin q → ℕ) := {V : Fin q → Finset (Fin n) //
    Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧
    (∀ j, (V j).card = c j) ∧
    (∃ hne : ∀ j, (V j).Nonempty, StrictMono fun j ↦ (V j).min' (hne j))}
  let DisjSet (c : Fin q → ℕ) := {V : Fin q → Finset (Fin n) //
    Pairwise (fun i j ↦ Disjoint (V i) (V j)) ∧
    (∀ j, V j ⊆ Finset.univ ∧ (V j).card = c j)}
  let Dom := Σ (c : ↥(Comp q s)), CanonSet c.1 × Equiv.Perm (Fin q)
  let Cod := Σ (c' : ↥(Comp q s)), DisjSet c'.1
  let Φ (x : Dom) : Cod :=
    have hc' : x.1.1 ∘ x.2.2 ∈ Comp q s := mem_comp_iff.mpr ⟨
      fun j ↦ (mem_comp_iff.mp x.1.2).1 (x.2.2 j),
      (Equiv.sum_comp x.2.2 x.1.1).trans (mem_comp_iff.mp x.1.2).2⟩
    ⟨⟨x.1.1 ∘ x.2.2, hc'⟩, ⟨x.2.1.1 ∘ x.2.2,
      fun _ _ hij ↦ x.2.1.2.1 (x.2.2.injective.ne hij),
      fun j ↦ ⟨Finset.subset_univ _, x.2.1.2.2.1 (x.2.2 j)⟩⟩⟩
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨⟨c₁, hc₁⟩, V₁, σ₁⟩ ⟨⟨c₂, hc₂⟩, V₂, σ₂⟩ heq
    have hV_fun : V₁.1 ∘ σ₁ = V₂.1 ∘ σ₂ := congrArg (fun z : Cod ↦ z.2.1) heq
    let τ : Equiv.Perm (Fin q) := σ₁.symm.trans σ₂
    have hne₁ := V₁.2.2.2.choose
    have hm₁ := V₁.2.2.2.choose_spec
    have hne₂ := V₂.2.2.2.choose
    have hm₂ := V₂.2.2.2.choose_spec
    have hV_eq_τ : ∀ i : Fin q, V₁.1 i = V₂.1 (τ i) := fun i ↦ by
      have := congrFun hV_fun (σ₁.symm i)
      simpa [τ] using this
    have hmin_eq : ∀ i : Fin q, (V₁.1 i).min' (hne₁ i) = (V₂.1 (τ i)).min' (hne₂ (τ i)) :=
      fun i ↦ le_antisymm
        (Finset.min'_le _ _ (Finset.mem_of_subset (hV_eq_τ i).symm.subset (Finset.min'_mem _ _)))
        (Finset.min'_le _ _ (Finset.mem_of_subset (hV_eq_τ i).subset (Finset.min'_mem _ _)))
    have hτ_mono : StrictMono τ := fun i₁ i₂ hi ↦ hm₂.lt_iff_lt.mp <| by
      rw [← hmin_eq i₁, ← hmin_eq i₂]; exact hm₁ hi
    have hτ_id := strictMono_perm_eq_id τ hτ_mono
    have hσ_eq : σ₁ = σ₂ := Equiv.ext fun j ↦ by
      have := hτ_id (σ₁ j)
      have h' : σ₂ j = σ₁ j := by simpa [τ] using this
      exact h'.symm
    subst hσ_eq
    have hV_eq : V₁.1 = V₂.1 := funext fun j ↦ by
      have := congrFun hV_fun (σ₁.symm j)
      simpa using this
    have hc_eq : c₁ = c₂ := funext fun j ↦
      (V₁.2.2.1 j).symm.trans ((congrArg Finset.card (congrFun hV_eq j)).trans (V₂.2.2.1 j))
    subst hc_eq
    have hV_sub : V₁ = V₂ := Subtype.ext hV_eq
    subst hV_sub; rfl
  let w (y : Cod) : ℝ :=
    ((n - s : ℕ) : ℝ) ^ (2 * (n - s)) * ∏ j : Fin q, ((y.1.1 j : ℝ) ^ (2 * y.1.1 j))
  let fDom (x : Dom) : ℝ :=
    ((n - s : ℕ) : ℝ) ^ (2 * (n - s)) * ∏ j : Fin q, ((x.1.1 j : ℝ) ^ (2 * x.1.1 j))
  have hw_eq : ∀ x : Dom, w (Φ x) = fDom x := fun ⟨⟨c, hc⟩, V, σ⟩ ↦ by
    dsimp [w, Φ, fDom]
    congr 1
    exact Fintype.prod_equiv σ _ (fun j ↦ (c j : ℝ) ^ (2 * c j)) fun _ ↦ rfl
  have hsum_ineq : ∑ x : Dom, fDom x ≤ ∑ y : Cod, w y := by
    calc ∑ x : Dom, fDom x = ∑ x : Dom, w (Φ x) := Finset.sum_congr rfl fun x _ ↦ (hw_eq x).symm
      _ = ∑ y ∈ Finset.univ.image Φ, w y := (Finset.sum_image fun _ _ _ _ h ↦ hΦ_inj h).symm
      _ ≤ ∑ y : Cod, w y := Finset.sum_le_univ_sum_of_nonneg fun y ↦ by dsimp [w]; positivity
  have hLHS : ∑ x : Dom, fDom x = (q.factorial : ℝ) * ∑ c ∈ Comp q s,
      (Nat.card (CanonSet c) : ℝ) *
        (((n - s : ℕ) : ℝ) ^ (2 * (n - s)) * ∏ j : Fin q, ((c j : ℝ) ^ (2 * c j))) := by
    dsimp [Dom, fDom]
    rw [Fintype.sum_sigma]
    simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (Comp q s)]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  have hRHS : ∑ y : Cod, w y = ∑ c ∈ Comp q s,
      (Nat.card (DisjSet c) : ℝ) *
        (((n - s : ℕ) : ℝ) ^ (2 * (n - s)) * ∏ j : Fin q, ((c j : ℝ) ^ (2 * c j))) := by
    dsimp [Cod, w]
    rw [Fintype.sum_sigma]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    exact Finset.sum_attach (Comp q s) fun c ↦
      (Nat.card (DisjSet c) : ℝ) *
        (((n - s : ℕ) : ℝ) ^ (2 * (n - s)) * ∏ j : Fin q, ((c j : ℝ) ^ (2 * c j)))
  have hRHS_bound : ∑ y : Cod, w y ≤ (n.factorial : ℝ) * ∑ c ∈ Comp q s,
      (((n - s : ℕ) : ℝ) ^ (2 * (n - s)) / ((n - s).factorial : ℝ)) *
        ∏ j : Fin q, ((c j : ℝ) ^ (2 * c j) / ((c j).factorial : ℝ)) := by
    rw [hRHS, Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc ↦ ?_
    have hsum_c : ∑ j : Fin q, c j = s := (mem_comp_iff.mp hc).2
    have hmult := card_disjoint_tuples_mul_factorial_le (Finset.univ : Finset (Fin n)) c
      (by rw [hsum_c, Finset.card_univ, Fintype.card_fin]; exact hsn)
    rw [Finset.card_univ, Fintype.card_fin, hsum_c] at hmult
    have hfac_pos : (0 : ℝ) < (((n - s).factorial : ℝ) * ∏ j : Fin q, ((c j).factorial : ℝ)) :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))
    have hcard_le : (Nat.card (DisjSet c) : ℝ) ≤
        (n.factorial : ℝ) / (((n - s).factorial : ℝ) * ∏ j : Fin q, ((c j).factorial : ℝ)) := by
      rw [le_div_iff₀ hfac_pos]
      exact_mod_cast hmult
    calc (Nat.card (DisjSet c) : ℝ) *
          (((n - s : ℕ) : ℝ) ^ (2 * (n - s)) * ∏ j : Fin q, ((c j : ℝ) ^ (2 * c j)))
        ≤ ((n.factorial : ℝ) / (((n - s).factorial : ℝ) * ∏ j : Fin q, ((c j).factorial : ℝ))) *
            (((n - s : ℕ) : ℝ) ^ (2 * (n - s)) * ∏ j : Fin q, ((c j : ℝ) ^ (2 * c j))) := by
          gcongr
      _ = (n.factorial : ℝ) * ((((n - s : ℕ) : ℝ) ^ (2 * (n - s)) / ((n - s).factorial : ℝ)) *
            ((∏ j : Fin q, ((c j : ℝ) ^ (2 * c j))) /
              (∏ j : Fin q, ((c j).factorial : ℝ)))) := by ring
      _ = (n.factorial : ℝ) * ((((n - s : ℕ) : ℝ) ^ (2 * (n - s)) / ((n - s).factorial : ℝ)) *
            ∏ j : Fin q, ((c j : ℝ) ^ (2 * c j) / ((c j).factorial : ℝ))) := by
          rw [← Finset.prod_div_distrib]
  have hqfac_pos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_mul_eq_mul_div, le_div_iff₀' hqfac_pos]
  exact hLHS ▸ hsum_ineq.trans hRHS_bound

private lemma large_two_prob_le {n q : ℕ} (hn90 : 90 * (mZero n 2 + 1) ≤ n) (hq : 0 < q)
    (hq_cases : q = n - 1 ∨ q = n) :
    (colouredOutProb n 2).real (⋃ ℓ ∈ Finset.Icc (n - mZero n 2 + 1) (q - 1),
        badColorEvent n 2 q ℓ hq) ≤
      (1 - (kOutProb n 2).real {S : OutChoice n 2 |
        (∀ (m : ℕ) (U : Finset (Fin n)), 1 ≤ m → m ≤ mZero n 2 →
          9 * m ≤ U.card → U.card ≤ n / 2 → 2 * m + 2 < outEdgeCutCount S U) ∧
        (outGraph S).Connected}) +
      ∑ m ∈ Finset.Icc 1 (mZero n 2),
        (4 * (m : ℝ) + 4) ^ 2 * ∑ p ∈ Finset.Icc (m + 2) (2 * m + 3), cmTerm n m p := by
  classical
  have hn3 : 3 ≤ n := by omega
  have hk2 : 2 ≤ n - 1 := by omega
  have : IsProbabilityMeasure (colouredOutProb n 2) := isProbabilityMeasure_colouredOutProb hk2
  have : IsProbabilityMeasure (kOutProb n 2) := isProbabilityMeasure_kOutProb hk2
  let Bad := ⋃ ℓ ∈ Finset.Icc (n - mZero n 2 + 1) (q - 1), badColorEvent n 2 q ℓ hq
  let GoodG : Set (OutChoice n 2) := {S |
    (∀ (m : ℕ) (U : Finset (Fin n)), 1 ≤ m → m ≤ mZero n 2 →
      9 * m ≤ U.card → U.card ≤ n / 2 → 2 * m + 2 < outEdgeCutCount S U) ∧
    (outGraph S).Connected}
  let CanonSet (p : ℕ) (c : Fin (p - 1) → ℕ) : Finset (Fin (p - 1) → Finset (Fin n)) :=
    Finset.univ.filter fun V_sub : Fin (p - 1) → Finset (Fin n) ↦
      Pairwise (fun i j ↦ Disjoint (V_sub i) (V_sub j)) ∧
      (∀ j, (V_sub j).card = c j) ∧
      (∃ hne : ∀ j, (V_sub j).Nonempty, StrictMono fun j ↦ (V_sub j).min' (hne j))
  let ns (p s : ℕ) (c : Fin (p - 1) → ℕ) : Fin p → ℕ := fun i ↦
    if h0 : i.1 = 0 then n - s else c ⟨i.1 - 1, by omega⟩
  let DeltaSet (m p s : ℕ) (c : Fin (p - 1) → ℕ) : Finset (Fin p → ℕ) :=
    (Fintype.piFinset fun i : Fin p ↦ Finset.range (ns p s c i + 2)).filter
      fun Δ ↦ ∑ i, Δ i ≤ 2 * m + 2
  let V_of (p : ℕ) (V_sub : Fin (p - 1) → Finset (Fin n)) : Fin p → Finset (Fin n) := fun i ↦
    if h0 : i.1 = 0 then Finset.univ \ (Finset.univ.biUnion V_sub) else V_sub ⟨i.1 - 1, by omega⟩
  let Ev (p : ℕ) (V_sub : Fin (p - 1) → Finset (Fin n)) (Δ : Fin p → ℕ)
      (J : Finset (Fin q)) : Set (ColouredOutConfig n 2) :=
    {ω | (∀ i : Fin p, ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
        e.1 ∈ V_of p V_sub i ∧ outNeighbor ω.1 e.1 e.2 ∉ V_of p V_sub i).card = Δ i) ∧
      ((Finset.univ : Finset (Fin n × Fin 2)).filter fun e ↦
        ∃ i : Fin p, e.1 ∈ V_of p V_sub i ∧ outNeighbor ω.1 e.1 e.2 ∉ V_of p V_sub i) ⊆
        (compTokensTwo n hq J).image ω.2}
  let BigUnion : Set (ColouredOutConfig n 2) :=
    ⋃ m ∈ Finset.Icc 1 (mZero n 2),
    ⋃ J ∈ (Finset.univ : Finset (Fin q)).powersetCard m,
    ⋃ p ∈ Finset.Icc (m + 2) (2 * m + 3),
    ⋃ s ∈ Finset.Icc (p - 1) (9 * m),
    ⋃ c ∈ Comp (p - 1) s,
    ⋃ V_sub ∈ CanonSet p c,
    ⋃ Δ ∈ DeltaSet m p s c, Ev p V_sub Δ J
  have hsub : Bad ⊆ {ω : ColouredOutConfig n 2 | ω.1 ∉ GoodG} ∪ BigUnion := fun ω hω ↦ by
    by_cases hg : ω.1 ∈ GoodG
    · right
      obtain ⟨ℓ, hℓ_mem, hbad_ℓ⟩ := Set.mem_iUnion₂.mp hω
      obtain ⟨hℓ_lb, hℓ_ub⟩ := Finset.mem_Icc.mp hℓ_mem
      let m := q - ℓ
      have hm1 : 1 ≤ m := by omega
      have hmm0 : m ≤ mZero n 2 := by omega
      have hn90_m : 90 * m ≤ n := by omega
      have hbad_m : ω ∈ badColorEvent n 2 q (q - m) hq := by
        simpa [show q - m = ℓ by omega] using hbad_ℓ
      obtain ⟨p, hp1, hp2, s, hs1, hs2, c, hc, V_sub, hVsub_disj, hVsub_card, hVsub_mono,
        -, -, -, -, Δ, hΔ_le, hΔ_sum, hΔ_eq, J, hJ, hJ_sub⟩ :=
        large_two_extract hn90_m hm1 hmm0 hq hq_cases hg.1 hg.2 hbad_m
      have hVsub_mem : V_sub ∈ CanonSet p c :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hVsub_disj, hVsub_card, hVsub_mono⟩
      have hΔ_mem : Δ ∈ DeltaSet m p s c := by
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_,
          hΔ_sum⟩
        have hlen : (V_of p V_sub i).card = ns p s c i := by
          dsimp [V_of, ns]
          split_ifs with h0
          · have hbi : ((Finset.univ : Finset (Fin (p - 1))).biUnion V_sub).card = s := by
              rw [Finset.card_biUnion fun i _ j _ hij ↦ hVsub_disj hij]
              exact (Finset.sum_congr rfl fun j _ ↦ hVsub_card j).trans (mem_comp_iff.mp hc).2
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin, hbi]
          · exact hVsub_card _
        have h1 := hΔ_le i
        rw [hlen] at h1
        omega
      exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hm1, hmm0⟩) <|
        Set.mem_biUnion hJ <|
        Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hp1, hp2⟩) <|
        Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hs1, hs2⟩) <|
        Set.mem_biUnion hc <|
        Set.mem_biUnion hVsub_mem <|
        Set.mem_biUnion hΔ_mem ⟨hΔ_eq, hJ_sub⟩
    · exact Or.inl hg
  have h1_good : (colouredOutProb n 2).real {ω : ColouredOutConfig n 2 | ω.1 ∉ GoodG} =
      1 - (kOutProb n 2).real GoodG := by
    rw [colouredOutProb_real_fst hk2 (fun S ↦ S ∉ GoodG),
      show {S : OutChoice n 2 | S ∉ GoodG} = GoodGᶜ from rfl,
      measureReal_compl MeasurableSet.of_discrete, measureReal_def, measure_univ,
      ENNReal.toReal_one]
  have hBig_le : (colouredOutProb n 2).real BigUnion ≤
      ∑ m ∈ Finset.Icc 1 (mZero n 2),
        (4 * (m : ℝ) + 4) ^ 2 * ∑ p ∈ Finset.Icc (m + 2) (2 * m + 3), cmTerm n m p := by
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmm0⟩
    have hn90_m : 90 * m ≤ n := by omega
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hJ_bound : ∀ J ∈ (Finset.univ : Finset (Fin q)).powersetCard m,
        (colouredOutProb n 2).real
          (⋃ p ∈ Finset.Icc (m + 2) (2 * m + 3),
           ⋃ s ∈ Finset.Icc (p - 1) (9 * m),
           ⋃ c ∈ Comp (p - 1) s,
           ⋃ V_sub ∈ CanonSet p c,
           ⋃ Δ ∈ DeltaSet m p s c, Ev p V_sub Δ J) ≤
        ((Nat.choose (2 * n) (2 * m) : ℕ) : ℝ)⁻¹ *
          ((n : ℝ) ^ (2 * n - 2 * m))⁻¹ * (4 * (m : ℝ) + 4) ^ 2 * (n.factorial : ℝ) *
          ∑ p ∈ Finset.Icc (m + 2) (2 * m + 3),
            sec33ConstB ^ p / ((p - 1).factorial : ℝ) *
            Real.exp (80 * (m : ℝ) ^ 2 / (n : ℝ)) *
            (((n - p + 1 : ℕ) : ℝ) ^ (2 * (n - p + 1)) / ((n - p + 1).factorial : ℝ)) := by
      intro J hJ
      have hJc : J.card = m := (Finset.mem_powersetCard.mp hJ).2
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      have hp_bound : ∀ p ∈ Finset.Icc (m + 2) (2 * m + 3),
          (colouredOutProb n 2).real
            (⋃ s ∈ Finset.Icc (p - 1) (9 * m),
             ⋃ c ∈ Comp (p - 1) s,
             ⋃ V_sub ∈ CanonSet p c,
             ⋃ Δ ∈ DeltaSet m p s c, Ev p V_sub Δ J) ≤
          ((4 * (m : ℝ) + 4) ^ 2 / (((2 * n).choose (2 * m) : ℕ) : ℝ) /
              ((n : ℝ) ^ (2 * n - 2 * m))) *
            (sec33ConstB ^ p * ((n.factorial : ℝ) / ((p - 1).factorial : ℝ)) *
              (Real.exp (80 * (m : ℝ) ^ 2 / (n : ℝ)) *
                (((n - p + 1 : ℕ) : ℝ) ^ (2 * (n - p + 1)) / ((n - p + 1).factorial : ℝ)))) := by
        intro p hp
        rcases Finset.mem_Icc.mp hp with ⟨hp1, hp2⟩
        have hs_bound : ∀ s ∈ Finset.Icc (p - 1) (9 * m),
            (colouredOutProb n 2).real
              (⋃ c ∈ Comp (p - 1) s, ⋃ V_sub ∈ CanonSet p c, ⋃ Δ ∈ DeltaSet m p s c,
                Ev p V_sub Δ J) ≤
            ((4 * (m : ℝ) + 4) ^ 2 / (((2 * n).choose (2 * m) : ℕ) : ℝ) /
                ((n : ℝ) ^ (2 * n - 2 * m))) *
              (sec33ConstB ^ p * ((n.factorial : ℝ) / ((p - 1).factorial : ℝ) *
                ∑ c ∈ Comp (p - 1) s,
                  (((n - s : ℕ) : ℝ) ^ (2 * (n - s)) / ((n - s).factorial : ℝ)) *
                    ∏ j : Fin (p - 1), ((c j : ℝ) ^ (2 * c j) / ((c j).factorial : ℝ)))) := by
          intro s hs
          rcases Finset.mem_Icc.mp hs with ⟨hs1, hs2⟩
          have hc_bound : ∀ c ∈ Comp (p - 1) s,
              (colouredOutProb n 2).real
                (⋃ V_sub ∈ CanonSet p c, ⋃ Δ ∈ DeltaSet m p s c, Ev p V_sub Δ J) ≤
              ((4 * (m : ℝ) + 4) ^ 2 / (((2 * n).choose (2 * m) : ℕ) : ℝ) /
                  ((n : ℝ) ^ (2 * n - 2 * m))) *
                (sec33ConstB ^ p * ((CanonSet p c).card : ℝ) *
                  (((n - s : ℕ) : ℝ) ^ (2 * (n - s)) *
                    ∏ j : Fin (p - 1), ((c j : ℝ) ^ (2 * c j)))) := by
            intro c hc
            have hV_bound : ∀ V_sub ∈ CanonSet p c,
                (colouredOutProb n 2).real (⋃ Δ ∈ DeltaSet m p s c, Ev p V_sub Δ J) ≤
                ((4 * (m : ℝ) + 4) ^ 2 / (((2 * n).choose (2 * m) : ℕ) : ℝ) /
                    ((n : ℝ) ^ (2 * n - 2 * m))) *
                  (sec33ConstB ^ p * (((n - s : ℕ) : ℝ) ^ (2 * (n - s)) *
                    ∏ j : Fin (p - 1), ((c j : ℝ) ^ (2 * c j)))) := by
              intro V_sub hV_sub
              obtain ⟨-, hVsub_disj, hVsub_card, -⟩ := Finset.mem_filter.mp hV_sub
              let V := V_of p V_sub
              have hV_len : ∀ i : Fin p, (V i).card = ns p s c i := fun i ↦ by
                dsimp [V, V_of, ns]; split_ifs with h0
                · have hbi : ((Finset.univ : Finset (Fin (p - 1))).biUnion V_sub).card = s := by
                    rw [Finset.card_biUnion fun i _ j _ hij ↦ hVsub_disj hij]
                    exact (Finset.sum_congr rfl fun j _ ↦ hVsub_card j).trans (mem_comp_iff.mp hc).2
                  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                    Fintype.card_fin, hbi]
                · exact hVsub_card _
              have hV_ne : ∀ i : Fin p, 1 ≤ (V i).card := fun i ↦ by
                rw [hV_len i]; dsimp [ns]; split_ifs with h0
                · omega
                · exact (mem_comp_iff.mp hc).1 _
              have hV_sum : ∑ i : Fin p, (V i).card = n := by
                let p' := p - 1
                have hp_eq : p = p' + 1 := by omega
                let eFin : Fin (p' + 1) ≃ Fin p := finCongr hp_eq.symm
                have hsplit : ∑ i : Fin p, (V i).card =
                    (V ⟨0, by omega⟩).card + ∑ j : Fin p', (V_sub j).card := by
                  rw [← Equiv.sum_comp eFin, Fin.sum_univ_succ]
                  refine congrArg₂ (· + ·) (by congr 1) (Finset.sum_congr rfl fun j _ ↦ ?_)
                  dsimp [eFin, V, V_of, p']
                rw [hsplit, hV_len ⟨0, by omega⟩]
                dsimp [ns]
                have hc_s : ∑ j : Fin p', (V_sub j).card = s := by
                  simpa [p'] using
                    (Finset.sum_congr rfl fun j _ ↦ hVsub_card j).trans (mem_comp_iff.mp hc).2
                rw [hc_s]; omega
              have hV_disj : Pairwise (fun i j ↦ Disjoint (V i) (V j)) := fun i j hij ↦ by
                dsimp [V, V_of]; split_ifs with hi hj hj
                · exact absurd (Fin.ext (hi.trans hj.symm)) hij
                · refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦
                    (Finset.mem_sdiff.mp hx1).2 (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hx2⟩)
                · refine Finset.disjoint_right.mpr fun x hx2 hx1 ↦
                    (Finset.mem_sdiff.mp hx2).2 (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hx1⟩)
                · exact hVsub_disj fun heq ↦ hij (Fin.ext (by
                    have := congrArg Fin.val heq; dsimp at this; omega))
              have hΔ_each : ∀ Δ ∈ DeltaSet m p s c,
                  (colouredOutProb n 2).real (Ev p V_sub Δ J) ≤
                    (4 * (m : ℝ) + 4) ^ 2 / (((2 * n).choose (2 * m) : ℕ) : ℝ) /
                      ((n : ℝ) ^ (2 * n - 2 * m)) *
                    ∏ i : Fin p, fTerm (ns p s c i) (Δ i) := fun Δ hΔ ↦ by
                have hΔf := Finset.mem_filter.mp hΔ
                have hΔ_box := fun i ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hΔf.1 i)
                have hΔ_le2 : ∀ i, Δ i ≤ 2 * (V i).card := fun i ↦ by
                  have h1 := hΔ_box i; rw [hV_len i]; have h2 := hV_ne i; rw [hV_len i] at h2; omega
                have hfix := large_two_fixed_tuple_prob_le hn90_m hm1 hq hq_cases J hJc
                  V hV_ne hV_sum hV_disj Δ hΔ_le2
                refine hfix.trans_eq ?_; congr 1
                exact Finset.prod_congr rfl fun i _ ↦ by rw [hV_len i]
              have hns_ge : ∀ i : Fin p, 1 ≤ ns p s c i := fun i ↦ by
                rw [← hV_len i]; exact hV_ne i
              have hns_sum : ∑ i : Fin p, (if i.1 = 0 then 0 else ns p s c i) ≤ 9 * m := by
                let p' := p - 1
                have hp_eq : p = p' + 1 := by omega
                let eFin : Fin (p' + 1) ≃ Fin p := finCongr hp_eq.symm
                have heq : ∑ i : Fin p, (if i.1 = 0 then 0 else ns p s c i) =
                    ∑ j : Fin p', c j := by
                  rw [← Equiv.sum_comp eFin, Fin.sum_univ_succ]
                  have h0 : (if (eFin 0).1 = 0 then 0 else ns p s c (eFin 0)) = 0 := by
                    simp [eFin]
                  rw [h0, zero_add]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  dsimp [eFin, ns, p']
                rw [heq]; exact (mem_comp_iff.mp hc).2 ▸ hs2
              have hΔ_s := delta_sum_fTerm_le hp1 (ns p s c) hns_ge hns_sum (DeltaSet m p s c)
                (fun Δ hΔ i ↦ by
                  have := Finset.mem_range.mp
                    (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hΔ).1 i)
                  omega)
              have hprod_ns : ∏ i : Fin p, ((ns p s c i : ℝ) ^ (2 * ns p s c i)) =
                  ((n - s : ℕ) : ℝ) ^ (2 * (n - s)) *
                    ∏ j : Fin (p - 1), ((c j : ℝ) ^ (2 * c j)) := by
                let p' := p - 1
                have hp_eq : p = p' + 1 := by omega
                let eFin : Fin (p' + 1) ≃ Fin p := finCongr hp_eq.symm
                rw [← Equiv.prod_comp eFin, Fin.prod_univ_succ]
                refine congrArg₂ (· * ·) (by dsimp [eFin, ns])
                  (Finset.prod_congr rfl fun j _ ↦ ?_)
                dsimp [eFin, ns, p']
              refine (measureReal_biUnion_finset_le _ _).trans
                ((Finset.sum_le_sum hΔ_each).trans ?_)
              rw [← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left (hΔ_s.trans_eq (by rw [hprod_ns])) (by positivity)
            refine (measureReal_biUnion_finset_le _ _).trans ?_
            refine (Finset.sum_le_sum hV_bound).trans_eq ?_
            rw [Finset.sum_const, nsmul_eq_mul]; ring
          refine (measureReal_biUnion_finset_le _ _).trans ?_
          refine (Finset.sum_le_sum hc_bound).trans ?_
          have hcan := card_canon_sum_le (n := n) (q := p - 1) (s := s) (by omega)
          have hB_nn : 0 ≤ sec33ConstB := by rw [sec33ConstB_def]; positivity
          let C₀ : ℝ := (4 * (m : ℝ) + 4) ^ 2 / (((2 * n).choose (2 * m) : ℕ) : ℝ) /
            ((n : ℝ) ^ (2 * n - 2 * m))
          calc ∑ c ∈ Comp (p - 1) s, C₀ * (sec33ConstB ^ p * ((CanonSet p c).card : ℝ) *
                  (((n - s : ℕ) : ℝ) ^ (2 * (n - s)) * ∏ j : Fin (p - 1), ((c j : ℝ) ^ (2 * c j))))
              = C₀ * (sec33ConstB ^ p * ∑ c ∈ Comp (p - 1) s,
                  ((CanonSet p c).card : ℝ) * (((n - s : ℕ) : ℝ) ^ (2 * (n - s)) *
                    ∏ j : Fin (p - 1), ((c j : ℝ) ^ (2 * c j)))) := by
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ ↦ by ring
            _ ≤ C₀ * (sec33ConstB ^ p * (((n.factorial : ℝ) / ((p - 1).factorial : ℝ)) *
                  ∑ c ∈ Comp (p - 1) s,
                    (((n - s : ℕ) : ℝ) ^ (2 * (n - s)) / ((n - s).factorial : ℝ)) *
                      ∏ j : Fin (p - 1), ((c j : ℝ) ^ (2 * c j) / ((c j).factorial : ℝ)))) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hB_nn p))
                  (by positivity)
                refine le_trans (Finset.sum_le_sum fun c _ ↦ ?_) hcan
                rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            _ = C₀ * (sec33ConstB ^ p * ((n.factorial : ℝ) / ((p - 1).factorial : ℝ) *
                  ∑ c ∈ Comp (p - 1) s,
                    (((n - s : ℕ) : ℝ) ^ (2 * (n - s)) / ((n - s).factorial : ℝ)) *
                      ∏ j : Fin (p - 1), ((c j : ℝ) ^ (2 * c j) / ((c j).factorial : ℝ)))) := rfl
        refine (measureReal_biUnion_finset_le _ _).trans ?_
        refine (Finset.sum_le_sum hs_bound).trans ?_
        have hpart := partition_sum_le hm1 hp1 hp2 hn90_m
        have hB_nn : 0 ≤ sec33ConstB := by rw [sec33ConstB_def]; positivity
        calc ∑ s ∈ Finset.Icc (p - 1) (9 * m),
              ((4 * (m : ℝ) + 4) ^ 2 / (((2 * n).choose (2 * m) : ℕ) : ℝ) /
                  ((n : ℝ) ^ (2 * n - 2 * m))) *
                (sec33ConstB ^ p * ((n.factorial : ℝ) / ((p - 1).factorial : ℝ) *
                  ∑ c ∈ Comp (p - 1) s,
                    (((n - s : ℕ) : ℝ) ^ (2 * (n - s)) / ((n - s).factorial : ℝ)) *
                      ∏ j : Fin (p - 1), ((c j : ℝ) ^ (2 * c j) / ((c j).factorial : ℝ))))
            = ((4 * (m : ℝ) + 4) ^ 2 / (((2 * n).choose (2 * m) : ℕ) : ℝ) /
                  ((n : ℝ) ^ (2 * n - 2 * m))) *
                (sec33ConstB ^ p * ((n.factorial : ℝ) / ((p - 1).factorial : ℝ)) *
                  ∑ s ∈ Finset.Icc (p - 1) (9 * m), ∑ c ∈ Comp (p - 1) s,
                    (((n - s : ℕ) : ℝ) ^ (2 * (n - s)) / ((n - s).factorial : ℝ)) *
                      ∏ j : Fin (p - 1), ((c j : ℝ) ^ (2 * c j) / ((c j).factorial : ℝ))) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              ring
          _ ≤ ((4 * (m : ℝ) + 4) ^ 2 / (((2 * n).choose (2 * m) : ℕ) : ℝ) /
                  ((n : ℝ) ^ (2 * n - 2 * m))) *
                (sec33ConstB ^ p * ((n.factorial : ℝ) / ((p - 1).factorial : ℝ)) *
                  (Real.exp (80 * (m : ℝ) ^ 2 / (n : ℝ)) *
                    (((n - p + 1 : ℕ) : ℝ) ^ (2 * (n - p + 1)) /
                      ((n - p + 1).factorial : ℝ)))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpart (by positivity))
                (by positivity)
      refine (Finset.sum_le_sum hp_bound).trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    refine (Finset.sum_le_sum hJ_bound).trans ?_
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hqn : (q.choose m : ℝ) ≤ (n.choose m : ℝ) := by
      exact_mod_cast Nat.choose_le_choose m (by omega)
    have hB_nn : 0 ≤ sec33ConstB := by rw [sec33ConstB_def]; positivity
    have hsum_nn : 0 ≤ ∑ p ∈ Finset.Icc (m + 2) (2 * m + 3),
        sec33ConstB ^ p / ((p - 1).factorial : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 / (n : ℝ)) *
          (((n - p + 1 : ℕ) : ℝ) ^ (2 * (n - p + 1)) / ((n - p + 1).factorial : ℝ)) :=
      Finset.sum_nonneg fun p _ ↦ by positivity
    calc (q.choose m : ℝ) *
          (((Nat.choose (2 * n) (2 * m) : ℕ) : ℝ)⁻¹ * ((n : ℝ) ^ (2 * n - 2 * m))⁻¹ *
            (4 * (m : ℝ) + 4) ^ 2 * (n.factorial : ℝ) *
            ∑ p ∈ Finset.Icc (m + 2) (2 * m + 3),
              sec33ConstB ^ p / ((p - 1).factorial : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 / (n : ℝ)) *
              (((n - p + 1 : ℕ) : ℝ) ^ (2 * (n - p + 1)) / ((n - p + 1).factorial : ℝ)))
        ≤ (n.choose m : ℝ) *
            (((Nat.choose (2 * n) (2 * m) : ℕ) : ℝ)⁻¹ * ((n : ℝ) ^ (2 * n - 2 * m))⁻¹ *
              (4 * (m : ℝ) + 4) ^ 2 * (n.factorial : ℝ) *
              ∑ p ∈ Finset.Icc (m + 2) (2 * m + 3),
                sec33ConstB ^ p / ((p - 1).factorial : ℝ) * Real.exp (80 * (m : ℝ) ^ 2 / (n : ℝ)) *
                (((n - p + 1 : ℕ) : ℝ) ^ (2 * (n - p + 1)) /
                  ((n - p + 1).factorial : ℝ))) := by gcongr
      _ = ∑ p ∈ Finset.Icc (m + 2) (2 * m + 3), (4 * (m : ℝ) + 4) ^ 2 * cmTerm n m p := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [cmTerm_def]; ring
      _ = (4 * (m : ℝ) + 4) ^ 2 * ∑ p ∈ Finset.Icc (m + 2) (2 * m + 3), cmTerm n m p :=
            (Finset.mul_sum _ _ _).symm
  have hunion := (measureReal_mono hsub (measure_ne_top (colouredOutProb n 2) _)).trans
    (measureReal_union_le _ _)
  rw [h1_good] at hunion
  exact hunion.trans (by
    simpa [Bad, GoodG] using add_le_add_left hBig_le (1 - (kOutProb n 2).real GoodG))

/-- Uniformly over $q \in \{n - 1, n\}$, the probability in $G_{2, q}(n)$ of the large bad-colour
union $\bigcup_{\ell = n - m_0(n, 2) + 1}^{q - 1} \mathcal{A}_\ell$ tends to $0$ as
$n \to \infty$. -/
theorem large_regime_two_tendsto_zero : Filter.Tendsto
    (fun n : ℕ ↦ sSup {p : ℝ | ∃ (q : ℕ) (hq : 0 < q), (q = n - 1 ∨ q = n) ∧
      p = (colouredOutProb n 2).real
        (⋃ ℓ ∈ Finset.Icc (n - mZero n 2 + 1) (q - 1), badColorEvent n 2 q ℓ hq)})
    Filter.atTop (nhds 0) := by
  have hexp_good : Whp fun n ↦ (kOutProb n 2).real {S : OutChoice n 2 |
      (∀ (m : ℕ) (U : Finset (Fin n)), 1 ≤ m → m ≤ mZero n 2 →
        9 * m ≤ U.card → U.card ≤ n / 2 → 2 * m + 2 < outEdgeCutCount S U) ∧
      (outGraph S).Connected} := by
    have hprob : ∀ᶠ n : ℕ in Filter.atTop, IsProbabilityMeasure (kOutProb n 2) := by
      filter_upwards [eventually_ge_atTop 3] with n hn
      exact isProbabilityMeasure_kOutProb (by omega)
    have hboth := Whp.and_prob (fun n ↦ kOutProb n 2) hprob
      (Filter.Eventually.of_forall fun _ ↦ MeasurableSet.of_discrete)
      (expansion_small_sets_whp 2 (by decide)) (outGraph_connected_whp 2 (by decide))
    refine hboth.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    congr 1
  have h1_good : Tendsto (fun n : ℕ ↦ 1 - (kOutProb n 2).real {S : OutChoice n 2 |
      (∀ (m : ℕ) (U : Finset (Fin n)), 1 ≤ m → m ≤ mZero n 2 →
        9 * m ≤ U.card → U.card ≤ n / 2 → 2 * m + 2 < outEdgeCutCount S U) ∧
      (outGraph S).Connected}) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub hexp_good
  have hsum0 : Tendsto (fun n : ℕ ↦ (1 - (kOutProb n 2).real {S : OutChoice n 2 |
      (∀ (m : ℕ) (U : Finset (Fin n)), 1 ≤ m → m ≤ mZero n 2 →
        9 * m ≤ U.card → U.card ≤ n / 2 → 2 * m + 2 < outEdgeCutCount S U) ∧
      (outGraph S).Connected}) +
      ∑ m ∈ Finset.Icc 1 (mZero n 2),
        (4 * (m : ℝ) + 4) ^ 2 * ∑ p ∈ Finset.Icc (m + 2) (2 * m + 3), cmTerm n m p)
      Filter.atTop (nhds 0) := by
    simpa only [add_zero] using h1_good.add sum_mul_cmTerm_tendsto_zero
  have hm0_div : Tendsto (fun n : ℕ ↦ ((mZero n 2 + 1 : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 := mZero_two_div_tendsto_zero'.add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0))
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    push_cast; rw [add_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum0 ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have : IsProbabilityMeasure (colouredOutProb n 2) :=
      isProbabilityMeasure_colouredOutProb (by omega)
    refine le_trans measureReal_nonneg (le_csSup ⟨1, ?_⟩ ⟨n, by omega, Or.inr rfl, rfl⟩)
    rintro p ⟨q, hq, -, rfl⟩; exact measureReal_le_one
  · filter_upwards [eventually_ge_atTop 4,
      hm0_div.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 90))]
      with n hn hm0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn90 : 90 * (mZero n 2 + 1) ≤ n := by
      have : ((mZero n 2 + 1 : ℕ) : ℝ) < (1 / 90 : ℝ) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hm0
      exact_mod_cast (by linarith : 90 * ((mZero n 2 + 1 : ℕ) : ℝ) ≤ (n : ℝ))
    have : IsProbabilityMeasure (colouredOutProb n 2) :=
      isProbabilityMeasure_colouredOutProb (by omega)
    refine csSup_le ⟨_, ⟨n, by omega, Or.inr rfl, rfl⟩⟩ ?_
    rintro p ⟨q, hq, hq_cases, rfl⟩
    exact large_two_prob_le hn90 hq hq_cases

/-- For any positive colour sequence $q(n)$ eventually taking values in $\{n - 1, n\}$, with high
probability $G_{2, q(n)}(n)$ avoids
$\bigcup_{\ell = n - m_0(n, 2) + 1}^{q(n) - 1} \mathcal{A}_\ell$. -/
theorem not_mem_badColorEvent_large_two_whp (qn : ℕ → ℕ) (hqn : ∀ n, 0 < qn n)
    (hq_eq : ∀ᶠ n in Filter.atTop, qn n = n - 1 ∨ qn n = n) :
    Whp fun n ↦ (colouredOutProb n 2).real (⋃ ℓ ∈ Finset.Icc (n - mZero n 2 + 1) (qn n - 1),
      badColorEvent n 2 (qn n) ℓ (hqn n))ᶜ := by
  apply Whp.of_one_sub_tendsto_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    large_regime_two_tendsto_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have := isProbabilityMeasure_colouredOutProb (n := n) (k := 2) (by omega)
    exact sub_nonneg.mpr measureReal_le_one
  · filter_upwards [eventually_ge_atTop 4, hq_eq] with n hn hq_n
    have := isProbabilityMeasure_colouredOutProb (n := n) (k := 2) (by omega)
    rw [measureReal_compl MeasurableSet.of_discrete, measureReal_def, measure_univ,
      ENNReal.toReal_one, sub_sub_cancel]
    refine le_csSup ⟨1, ?_⟩ ⟨qn n, hqn n, hq_n, rfl⟩
    rintro p ⟨q, hq, -, rfl⟩; exact measureReal_le_one

end LargeRegimeTwoMain

end Papers.arxiv_2210_01327
