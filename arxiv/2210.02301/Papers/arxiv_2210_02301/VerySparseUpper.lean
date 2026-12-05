module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Bennett, Ryan Cushman, Andrzej
   Dudek, Elizabeth Sprangel, "A note on non-isomorphic edge-color classes in random graphs",
   arXiv:2210.02301, https://arxiv.org/abs/2210.02301, DOI:
   https://doi.org/10.1007/s00373-024-02861-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Papers.arxiv_2210_02301.Defs
public import Papers.arxiv_2210_02301.VerySparsePacking

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2210_02301.UpperBound
import Papers.arxiv_2210_02301.VerySparseMoment
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Very Sparse Regime: Upper Bound and Theorem 1.4 for $2 \le k \le 6$

Formalizes the small-order tree classification, forest isomorphism criterion for acyclic graphs
with components of order at most $3$, deterministic edge-budget and optimization upper bounds,
first-moment Markov bounds on large-component edges, and the upper bound and full two-sided
Theorem 1.4 (`thm:main_very_sparse`) for all $2 \le k \le 6$ (where $\ell(k) \in \{2, 3\}$).

## Main declarations

- `Papers.arxiv_2210_02301.tendsto_verySparse_upper_bound_le_six`: upper bound of Theorem 1.4
  for every $2 \le k \le 6$ in the regime $n^{-k/(k-1)} \ll p \ll n^{-(k+1)/k}$.
- `Papers.arxiv_2210_02301.thm_main_very_sparse_le_six`: full two-sided Theorem 1.4
  ($\tau(G) = \Theta(n^{(\ell+2)(\ell-1)/(2\ell)} p^{(\ell-1)/2})$) for every $2 \le k \le 6$.

## Source correspondence

- `main.tex` (`arXiv:2210.02301`), Section 1, Theorem 1.4
  (lines 295–301), Section 4.1 (lines 695–714), and Section 4.3 (lines 769–885), restricted to
  $2 \le k \le 6$ where $\ell(k) \in \{2, 3\}$.

## Formalization Notes

None for $2 \le k \le 6$; the disproof of the universal Theorem 1.4 upper bound for
$k \ge 7$ is formalized in `VerySparseRefutation.lean`.
-/

public section

namespace Papers.arxiv_2210_02301

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Asymptotics Finset Function ProbabilityTheory Topology unitInterval

/-! ### 1. Small-Order Tree Classification and Forest Isomorphism -/

section ForestIsomorphism

private lemma isTree_iso_pathGraph_two {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (hW : Nat.card W = 2) : Nonempty (T ≃g SimpleGraph.pathGraph 2) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have hcard : Fintype.card W = 2 := by rwa [← Nat.card_eq_fintype_card]
  have hadj_iff : ∀ u v : W, T.Adj u v ↔ u ≠ v := fun u v ↦ by
    refine ⟨T.ne_of_adj, fun huv ↦ ?_⟩
    obtain ⟨p⟩ := hT.connected u v
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ w _ hadj _ =>
      have hsub : ({u, v} : Finset W) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair huv, hcard])
      have hw : w ∈ ({u, v} : Finset W) := hsub ▸ Finset.mem_univ w
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact (T.ne_of_adj hadj rfl).elim
      · rwa [Finset.mem_singleton.mp hw'] at hadj
  let e : W ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  have hpath : ∀ x y : Fin 2, (SimpleGraph.pathGraph 2).Adj x y ↔ x ≠ y := by decide
  rw [hpath, hadj_iff, ne_eq, ne_eq, e.injective.eq_iff]

private lemma isTree_iso_pathGraph_three {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (hW : Nat.card W = 3) : Nonempty (T ≃g SimpleGraph.pathGraph 3) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have hcard : Fintype.card W = 3 := by rwa [← Nat.card_eq_fintype_card]
  have hedges : T.edgeFinset.card = 2 := by
    have h1 := hT.ncard_edgeSet_add_one; rw [hW] at h1
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]; omega
  have hsum : ∑ v : W, T.degree v = 4 := by rw [T.sum_degrees_eq_twice_card_edges, hedges]
  have hdeg_le : ∀ v : W, T.degree v ≤ 2 := fun v ↦ by have := T.degree_lt_card_verts v; omega
  have hex_deg2 : ∃ b : W, T.degree b = 2 := by
    by_contra! hall
    have hle : ∑ v : W, T.degree v ≤ ∑ _v : W, 1 :=
      Finset.sum_le_sum fun v _ ↦ by have := hdeg_le v; have := hall v; omega
    simp only [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_one] at hle; omega
  obtain ⟨b, hb_deg⟩ := hex_deg2
  obtain ⟨a, c, hac, hnb_eq⟩ := Finset.card_eq_two.mp
    (by rwa [SimpleGraph.card_neighborFinset_eq_degree] : (T.neighborFinset b).card = 2)
  have hba : T.Adj b a := (SimpleGraph.mem_neighborFinset T b a).mp (by rw [hnb_eq]; simp)
  have hbc : T.Adj b c := (SimpleGraph.mem_neighborFinset T b c).mp (by rw [hnb_eq]; simp)
  have hab : a ≠ b := (T.ne_of_adj hba).symm
  have hcb : c ≠ b := (T.ne_of_adj hbc).symm
  have hnot_ac : ¬ T.Adj a c := fun h_ac ↦ by
    have hdeg_ge {x y z : W} (hyz : y ≠ z) (hxy : T.Adj x y) (hxz : T.Adj x z) :
        2 ≤ T.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_pair hyz]
      refine Finset.card_le_card fun w hw ↦ ?_
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hxy
      · rwa [Finset.mem_singleton.mp hw']
    have hda : 2 ≤ T.degree a := hdeg_ge hcb.symm hba.symm h_ac
    have hdc : 2 ≤ T.degree c := hdeg_ge hab.symm hbc.symm h_ac.symm
    have huniv : ({a, b, c} : Finset W) = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hcb.symm, hcard])
    have hsum' : ∑ v : W, T.degree v = T.degree a + (T.degree b + T.degree c) := by
      rw [← huniv, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hcb.symm]
    omega
  have hnot_ca : ¬ T.Adj c a := fun h ↦ hnot_ac h.symm
  let f : Fin 3 → W := fun i ↦ match i with | 0 => a | 1 => b | 2 => c
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij
    · rfl
    · exact (hab hij).elim
    · exact (hac hij).elim
    · exact (hab hij.symm).elim
    · rfl
    · exact (hcb hij.symm).elim
    · exact (hac hij.symm).elim
    · exact (hcb hij).elim
    · rfl
  let e : Fin 3 ≃ W := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcard]⟩)
  refine ⟨{ toEquiv := e.symm, map_rel_iff' := fun {x y} ↦ ?_ }⟩
  have h1 : ∀ i j : Fin 3, (SimpleGraph.pathGraph 3).Adj i j ↔ T.Adj (e i) (e j) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [e, f, SimpleGraph.pathGraph_adj, hba, hba.symm, hbc, hbc.symm, hnot_ac, hnot_ca]
  simpa only [Equiv.apply_symm_apply] using h1 (e.symm x) (e.symm y)

private lemma isTree_induce_supp {V : Type*} {H : SimpleGraph V} (hH : H.IsAcyclic)
    (c : H.ConnectedComponent) : (H.induce c.supp).IsTree := by
  refine ⟨?_, hH.induce c.supp⟩
  let φ : c.toSimpleGraph ≃g H.induce c.supp :=
    { toEquiv := Equiv.refl _, map_rel_iff' := fun {a b} ↦ c.toSimpleGraph_adj a.2 b.2 }
  exact φ.connected_iff.mp c.connected_toSimpleGraph

private noncomputable def compCount {V : Type*} (H : SimpleGraph V) (r : ℕ) : ℕ :=
  {c : H.ConnectedComponent | c.supp.ncard = r}.ncard

private lemma compCount_eq_card_filter {V : Type*} (H : SimpleGraph V) (r : ℕ)
    [Fintype H.ConnectedComponent] [DecidablePred fun c : H.ConnectedComponent ↦ c.supp.ncard = r] :
    compCount H r = (Finset.univ.filter fun c : H.ConnectedComponent ↦ c.supp.ncard = r).card := by
  rw [compCount, ← Set.ncard_coe_finset]; congr 1; ext c
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]

private lemma nonempty_iso_of_compCount_eq {V : Type*} [Finite V] {H₁ H₂ : SimpleGraph V}
    (h1 : H₁.IsAcyclic) (h2 : H₂.IsAcyclic)
    (hle1 : ∀ c : H₁.ConnectedComponent, c.supp.ncard ≤ 3)
    (hle2 : ∀ c : H₂.ConnectedComponent, c.supp.ncard ≤ 3)
    (hc2 : compCount H₁ 2 = compCount H₂ 2) (hc3 : compCount H₁ 3 = compCount H₂ 3) :
    Nonempty (H₁ ≃g H₂) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype H₁.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype H₂.ConnectedComponent := Fintype.ofFinite _
  have hsum_decomp : ∀ (H : SimpleGraph V),
      (∀ c : H.ConnectedComponent, c.supp.ncard ≤ 3) →
      compCount H 1 + 2 * compCount H 2 + 3 * compCount H 3 = Nat.card V := fun H hle ↦ by
    let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
    let dH : V ≃ Σ c : H.ConnectedComponent, c.supp :=
      { toFun := fun v ↦ ⟨H.connectedComponentMk v, ⟨v, rfl⟩⟩, invFun := fun p ↦ p.2.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨c, ⟨v, hv⟩⟩ ↦ by
          have hEq : H.connectedComponentMk v = c := hv; subst hEq; rfl }
    have hcardV : ∑ c : H.ConnectedComponent, c.supp.ncard = Nat.card V := by
      calc ∑ c : H.ConnectedComponent, c.supp.ncard
          = ∑ c : H.ConnectedComponent, Fintype.card c.supp := Finset.sum_congr rfl fun c _ ↦ by
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        _ = Fintype.card (Σ c : H.ConnectedComponent, c.supp) := (Fintype.card_sigma).symm
        _ = Fintype.card V := Fintype.card_congr dH.symm
        _ = Nat.card V := (Nat.card_eq_fintype_card).symm
    rw [← hcardV, ← Finset.sum_fiberwise_of_maps_to
      (g := fun c : H.ConnectedComponent ↦ c.supp.ncard) (t := ({1, 2, 3} : Finset ℕ))
      (fun c _ ↦ by
        have hpos := c.nonempty_supp.ncard_pos (Set.toFinite _); have := hle c
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega)]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    have hconst (r : ℕ) :
        ∑ c ∈ Finset.univ.filter (fun c : H.ConnectedComponent ↦ c.supp.ncard = r),
          c.supp.ncard = r * compCount H r := by
      rw [compCount_eq_card_filter,
        Finset.sum_eq_card_nsmul (fun c hc ↦ (Finset.mem_filter.mp hc).2),
        smul_eq_mul, mul_comm]
    rw [hconst 1, hconst 2, hconst 3]; ring
  have hc1 : compCount H₁ 1 = compCount H₂ 1 := by
    have := hsum_decomp H₁ hle1; have := hsum_decomp H₂ hle2; omega
  have hc_all (r : ℕ) : compCount H₁ r = compCount H₂ r := by
    have hzero (H : SimpleGraph V) (hr : ∀ c : H.ConnectedComponent, c.supp.ncard ≠ r) :
        compCount H r = 0 := by
      rw [compCount, Set.ncard_eq_zero (Set.toFinite _)]
      ext c; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact hr c
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ 4 ≤ r by omega) with
      rfl | rfl | rfl | rfl | hr4
    · rw [hzero H₁ fun c ↦ (c.nonempty_supp.ncard_pos (Set.toFinite _)).ne',
        hzero H₂ fun c ↦ (c.nonempty_supp.ncard_pos (Set.toFinite _)).ne']
    · exact hc1
    · exact hc2
    · exact hc3
    · rw [hzero H₁ fun c ↦ by have := hle1 c; omega, hzero H₂ fun c ↦ by have := hle2 c; omega]
  let ψr (r : ℕ) :
      {c : H₁.ConnectedComponent // c.supp.ncard = r} ≃
        {c : H₂.ConnectedComponent // c.supp.ncard = r} :=
    Fintype.equivOfCardEq <| by
      have hEq := hc_all r
      rw [compCount, compCount, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hEq
      exact hEq
  let s1 : H₁.ConnectedComponent ≃ Σ r : ℕ, {c : H₁.ConnectedComponent // c.supp.ncard = r} :=
    { toFun := fun c ↦ ⟨c.supp.ncard, ⟨c, rfl⟩⟩, invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, ⟨_, hc⟩⟩ ↦ by subst hc; rfl }
  let s2 : H₂.ConnectedComponent ≃ Σ r : ℕ, {c : H₂.ConnectedComponent // c.supp.ncard = r} :=
    { toFun := fun c ↦ ⟨c.supp.ncard, ⟨c, rfl⟩⟩, invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, ⟨_, hc⟩⟩ ↦ by subst hc; rfl }
  let ψ : H₁.ConnectedComponent ≃ H₂.ConnectedComponent :=
    (s1.trans (Equiv.sigmaCongrRight ψr)).trans s2.symm
  have hψ_card (c : H₁.ConnectedComponent) : (ψ c).supp.ncard = c.supp.ncard :=
    (ψr c.supp.ncard ⟨c, rfl⟩).2
  have hiso_c (c : H₁.ConnectedComponent) :
      Nonempty (H₁.induce c.supp ≃g H₂.induce (ψ c).supp) := by
    have hpos := c.nonempty_supp.ncard_pos (Set.toFinite _)
    have hle := hle1 c
    rcases (show c.supp.ncard = 1 ∨ c.supp.ncard = 2 ∨ c.supp.ncard = 3 by omega) with
      hr | hr | hr
    · have h1c : Fintype.card c.supp = 1 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hr]
      have h2c : Fintype.card (ψ c).supp = 1 := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hψ_card c, hr]
      have : Subsingleton c.supp := Fintype.card_le_one_iff_subsingleton.mp h1c.le
      have : Subsingleton (ψ c).supp := Fintype.card_le_one_iff_subsingleton.mp h2c.le
      refine ⟨{ toEquiv := Fintype.equivOfCardEq (h1c.trans h2c.symm)
                map_rel_iff' := fun {a b} ↦ ?_ }⟩
      rw [Subsingleton.elim a b]; simp
    · exact ⟨(isTree_iso_pathGraph_two (isTree_induce_supp h1 c)
        (by rw [Nat.card_coe_set_eq, hr])).some.trans
        (isTree_iso_pathGraph_two (isTree_induce_supp h2 (ψ c))
          (by rw [Nat.card_coe_set_eq, hψ_card c, hr])).some.symm⟩
    · exact ⟨(isTree_iso_pathGraph_three (isTree_induce_supp h1 c)
        (by rw [Nat.card_coe_set_eq, hr])).some.trans
        (isTree_iso_pathGraph_three (isTree_induce_supp h2 (ψ c))
          (by rw [Nat.card_coe_set_eq, hψ_card c, hr])).some.symm⟩
  let φ (c : H₁.ConnectedComponent) := (hiso_c c).some
  let d1 : V ≃ Σ c : H₁.ConnectedComponent, c.supp :=
    { toFun := fun v ↦ ⟨H₁.connectedComponentMk v, ⟨v, rfl⟩⟩, invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨c, ⟨v, hv⟩⟩ ↦ by
        have hEq : H₁.connectedComponentMk v = c := hv; subst hEq; rfl }
  let d2 : V ≃ Σ c : H₂.ConnectedComponent, c.supp :=
    { toFun := fun v ↦ ⟨H₂.connectedComponentMk v, ⟨v, rfl⟩⟩, invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨c, ⟨v, hv⟩⟩ ↦ by
        have hEq : H₂.connectedComponentMk v = c := hv; subst hEq; rfl }
  let e : V ≃ V := (d1.trans (Equiv.sigmaCongr ψ fun c ↦ (φ c).toEquiv)).trans d2.symm
  have he_apply (v : V) : e v = (φ (H₁.connectedComponentMk v) ⟨v, rfl⟩).1 := rfl
  have he_comp (v : V) : H₂.connectedComponentMk (e v) = ψ (H₁.connectedComponentMk v) :=
    (φ (H₁.connectedComponentMk v) ⟨v, rfl⟩).2
  have hφ_eq : ∀ {c₁ c₂ : H₁.ConnectedComponent} (_ : c₁ = c₂) (x : V)
      (hx₁ : x ∈ c₁.supp) (hx₂ : x ∈ c₂.supp), (φ c₁ ⟨x, hx₁⟩).1 = (φ c₂ ⟨x, hx₂⟩).1 :=
    fun {_ _} hc _ _ _ ↦ by subst hc; rfl
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {u v} ↦ ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩ }⟩
  · have hcomp1 : H₁.connectedComponentMk u = H₁.connectedComponentMk v := ψ.injective <| by
      rw [← he_comp u, ← he_comp v]; exact SimpleGraph.ConnectedComponent.sound huv.reachable
    have hu' : u ∈ (H₁.connectedComponentMk u).supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
    have hv' : v ∈ (H₁.connectedComponentMk u).supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr hcomp1.symm
    have hrew : (φ (H₁.connectedComponentMk u) ⟨v, hv'⟩).1 = e v :=
      hφ_eq hcomp1 v hv' ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl)
    have hadj_ind : (H₂.induce (ψ (H₁.connectedComponentMk u)).supp).Adj
        (φ (H₁.connectedComponentMk u) ⟨u, hu'⟩) (φ (H₁.connectedComponentMk u) ⟨v, hv'⟩) := by
      change H₂.Adj (φ (H₁.connectedComponentMk u) ⟨u, hu'⟩).1
        (φ (H₁.connectedComponentMk u) ⟨v, hv'⟩).1
      rw [hrew]; exact huv
    exact (φ (H₁.connectedComponentMk u)).map_rel_iff.mp hadj_ind
  · have hcomp1 : H₁.connectedComponentMk u = H₁.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.sound huv.reachable
    have hu' : u ∈ (H₁.connectedComponentMk u).supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
    have hv' : v ∈ (H₁.connectedComponentMk u).supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr hcomp1.symm
    have hrew : (φ (H₁.connectedComponentMk u) ⟨v, hv'⟩).1 = e v :=
      hφ_eq hcomp1 v hv' ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl)
    have hadj : H₂.Adj (φ (H₁.connectedComponentMk u) ⟨u, hu'⟩).1
        (φ (H₁.connectedComponentMk u) ⟨v, hv'⟩).1 :=
      (φ (H₁.connectedComponentMk u)).map_rel_iff.mpr huv
    rwa [hrew] at hadj

end ForestIsomorphism

/-! ### 2. Resource Accounting and Deterministic Upper Bounds -/

section DeterministicUpper

private def largeCompEdges {V : Type*} (G : SimpleGraph V) (m : ℕ) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∀ v ∈ e, m ≤ (G.connectedComponentMk v).supp.ncard}

private lemma ncard_biUnion_finset_eq_sum {α ι : Type*} (T : Finset ι)
    (f : ι → Set α) (hfin : ∀ i ∈ T, (f i).Finite) (hd : Set.PairwiseDisjoint (T : Set ι) f) :
    (⋃ i ∈ T, f i).ncard = ∑ i ∈ T, (f i).ncard := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have hdisj : Disjoint (f a) (⋃ b ∈ T, f b) :=
      Set.disjoint_iUnion₂_right.mpr fun b hb ↦
        hd (Finset.mem_insert_self a T) (Finset.mem_insert_of_mem hb) (fun h ↦ ha (h ▸ hb))
    have hfinU : (⋃ b ∈ T, f b).Finite :=
      T.finite_toSet.biUnion fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha,
      Set.ncard_union_eq hdisj (hfin a (Finset.mem_insert_self a T)) hfinU,
      ih (fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)) (hd.subset (by simp))]

private lemma isAcyclic_mono {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G)
    (hG : G.IsAcyclic) : H.IsAcyclic := fun _ p hp ↦
  hG (p.map (SimpleGraph.Hom.ofLE hle)) (hp.map Function.injective_id)

private lemma supp_subset_of_le {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G) (v : V) :
    (H.connectedComponentMk v).supp ⊆ (G.connectedComponentMk v).supp := fun _ hw ↦
  (SimpleGraph.ConnectedComponent.sound
    ((SimpleGraph.ConnectedComponent.exact hw.symm).mono hle)).symm

private lemma largeCompEdges_mono {V : Type*} [Finite V] {H G : SimpleGraph V} (hle : H ≤ G)
    (m : ℕ) : largeCompEdges H m ⊆ largeCompEdges G m := fun _ ⟨he, hm⟩ ↦
  ⟨SimpleGraph.edgeSet_mono hle he, fun v hv ↦
    (hm v hv).trans (Set.ncard_le_ncard (supp_subset_of_le hle v) (Set.toFinite _))⟩

private lemma ncard_largeCompEdges_eq_sum {V : Type*} [Finite V] {H : SimpleGraph V}
    (hH : H.IsAcyclic) (m : ℕ) [Fintype H.ConnectedComponent]
    [DecidablePred fun c : H.ConnectedComponent ↦ m ≤ c.supp.ncard] :
    (largeCompEdges H m).ncard =
      ∑ c ∈ (Finset.univ : Finset H.ConnectedComponent).filter (fun c ↦ m ≤ c.supp.ncard),
        (c.supp.ncard - 1) := by
  classical
  let compE (c : H.ConnectedComponent) : Set (Sym2 V) := {e ∈ H.edgeSet | ∀ v ∈ e, v ∈ c.supp}
  let S : Finset H.ConnectedComponent := Finset.univ.filter fun c ↦ m ≤ c.supp.ncard
  have hunion : largeCompEdges H m = ⋃ c ∈ S, compE c := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [largeCompEdges, compE, S, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp,
      forall_eq, SimpleGraph.ConnectedComponent.mem_supp_iff]
    refine ⟨fun ⟨huv, hu, _⟩ ↦ ⟨H.connectedComponentMk u, hu, huv, rfl,
      (SimpleGraph.ConnectedComponent.sound huv.reachable).symm⟩,
      fun ⟨c, hmc, huv, hu, hv⟩ ↦ ⟨huv, hu.symm ▸ hmc, hv.symm ▸ hmc⟩⟩
  have hdisj : Set.PairwiseDisjoint (S : Set H.ConnectedComponent) compE := by
    intro c₁ _ c₂ _ hne
    change Disjoint (compE c₁) (compE c₂)
    rw [Set.disjoint_left]
    intro e he₁ he₂; induction e using Sym2.ind with | _ u v =>
    have hu₁ : H.connectedComponentMk u = c₁ := he₁.2 u (Sym2.mem_mk_left u v)
    have hu₂ : H.connectedComponentMk u = c₂ := he₂.2 u (Sym2.mem_mk_left u v)
    exact hne (hu₁.symm.trans hu₂)
  have hcard_c (c : H.ConnectedComponent) : (compE c).ncard = c.supp.ncard - 1 := by
    have hedge_eq : compE c = (H.induce c.supp).spanningCoe.edgeSet := by
      ext e; induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeSet]
      change s(u, v) ∈ compE c ↔
        (SimpleGraph.map (Function.Embedding.subtype fun x ↦ x ∈ c.supp)
          (H.induce c.supp)).Adj u v
      rw [SimpleGraph.map_adj]
      simp only [compE, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp,
        forall_eq, SimpleGraph.induce_adj, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨huv, hu, hv⟩ ↦ ⟨⟨u, hu⟩, ⟨v, hv⟩, huv, rfl, rfl⟩,
        fun ⟨⟨_, hu⟩, ⟨_, hv⟩, huv, rfl, rfl⟩ ↦ ⟨huv, hu, hv⟩⟩
    rw [hedge_eq, SimpleGraph.edgeSet_map,
      Set.ncard_image_of_injective _ (Function.Embedding.injective _)]
    have h1 := (isTree_induce_supp hH c).ncard_edgeSet_add_one
    rw [Nat.card_coe_set_eq] at h1; omega
  rw [hunion, ncard_biUnion_finset_eq_sum S compE (fun _ _ ↦ Set.toFinite _) hdisj]
  convert Finset.sum_congr rfl fun c _ ↦ hcard_c c

private lemma two_mul_compCount_three_le {V : Type*} [Finite V] {H : SimpleGraph V}
    (hH : H.IsAcyclic) : 2 * compCount H 3 ≤ (largeCompEdges H 3).ncard := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  rw [ncard_largeCompEdges_eq_sum hH 3]
  have hsub : (Finset.univ.filter fun c : H.ConnectedComponent ↦ c.supp.ncard = 3) ⊆
      (Finset.univ.filter fun c : H.ConnectedComponent ↦ 3 ≤ c.supp.ncard) :=
    fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2.ge⟩
  calc 2 * compCount H 3
      = ∑ _c ∈ Finset.univ.filter (fun c : H.ConnectedComponent ↦ c.supp.ncard = 3), 2 := by
        rw [compCount_eq_card_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ c ∈ Finset.univ.filter (fun c : H.ConnectedComponent ↦ c.supp.ncard = 3),
          (c.supp.ncard - 1) :=
        Finset.sum_le_sum fun c hc ↦ by have := (Finset.mem_filter.mp hc).2; omega
    _ ≤ ∑ c ∈ Finset.univ.filter (fun c : H.ConnectedComponent ↦ 3 ≤ c.supp.ncard),
          (c.supp.ncard - 1) := Finset.sum_le_sum_of_subset hsub

private lemma compCount_two_le_ncard_edgeSet {V : Type*} [Finite V] {H : SimpleGraph V}
    (hH : H.IsAcyclic) : compCount H 2 ≤ H.edgeSet.ncard := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hall : largeCompEdges H 0 = H.edgeSet := by ext e; simp [largeCompEdges]
  rw [← hall, ncard_largeCompEdges_eq_sum hH 0]
  have hsub : (Finset.univ.filter fun c : H.ConnectedComponent ↦ c.supp.ncard = 2) ⊆
      (Finset.univ.filter fun c : H.ConnectedComponent ↦ 0 ≤ c.supp.ncard) :=
    fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩
  calc compCount H 2
      = ∑ _c ∈ Finset.univ.filter (fun c : H.ConnectedComponent ↦ c.supp.ncard = 2), 1 := by
        rw [compCount_eq_card_filter, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ c ∈ Finset.univ.filter (fun c : H.ConnectedComponent ↦ c.supp.ncard = 2),
          (c.supp.ncard - 1) :=
        Finset.sum_le_sum fun c hc ↦ by have := (Finset.mem_filter.mp hc).2; omega
    _ ≤ ∑ c ∈ Finset.univ.filter (fun c : H.ConnectedComponent ↦ 0 ≤ c.supp.ncard),
          (c.supp.ncard - 1) := Finset.sum_le_sum_of_subset hsub

private lemma one_le_compCount_two_of_ne_bot {V : Type*} [Finite V] {H : SimpleGraph V}
    (hne : H ≠ ⊥) (hle : ∀ c : H.ConnectedComponent, c.supp.ncard ≤ 3) (hc3 : compCount H 3 = 0) :
    1 ≤ compCount H 2 := by
  have hex : ∃ u v : V, H.Adj u v := by
    by_contra! hall; exact hne (SimpleGraph.eq_bot_iff_forall_not_adj.mpr hall)
  obtain ⟨u, v, huv⟩ := hex
  let c := H.connectedComponentMk u
  have hge2 : 2 ≤ c.supp.ncard := by
    have hsub : ({u, v} : Set V) ⊆ c.supp := fun x hx ↦ by
      rcases hx with rfl | rfl
      · rfl
      · exact (SimpleGraph.ConnectedComponent.sound huv.reachable).symm
    exact (Set.ncard_pair (H.ne_of_adj huv)) ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  have hne3 : c.supp.ncard ≠ 3 := fun h3 ↦ by
    have hpos : 0 < compCount H 3 := (Set.ncard_pos (Set.toFinite _)).mpr ⟨c, h3⟩
    omega
  have hc2 : c.supp.ncard = 2 := by have := hle c; omega
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨c, hc2⟩

private lemma sum_ncard_largeCompEdges_labelGraph_le {V K : Type*} [Finite V] [Fintype K]
    {G : SimpleGraph V} (C : G.EdgeLabeling K) (m : ℕ) :
    ∑ i : K, (largeCompEdges (C.labelGraph i) m).ncard ≤ (largeCompEdges G m).ncard := by
  classical
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset K) : Set K)
      (fun i ↦ largeCompEdges (C.labelGraph i) m) := fun i _ j _ hij ↦
    (SimpleGraph.disjoint_edgeSet.mpr (disjoint_labelGraph C hij)).mono
      (fun _ h ↦ h.1) (fun _ h ↦ h.1)
  rw [← ncard_biUnion_finset_eq_sum Finset.univ _ (fun _ _ ↦ Set.toFinite _) hdisj]
  exact Set.ncard_le_ncard (Set.iUnion₂_subset fun i _ ↦ largeCompEdges_mono C.labelGraph_le m)
    (Set.toFinite _)

private lemma card_mul_succ_le_two_mul_sum_of_injOn {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hinj : Set.InjOn f s) (hpos : ∀ i ∈ s, 1 ≤ f i) :
    s.card * (s.card + 1) ≤ 2 * ∑ i ∈ s, f i := by
  classical
  have haux : ∀ (n : ℕ) (t : Finset ℕ), t.card = n → (∀ m ∈ t, 1 ≤ m) →
      t.card * (t.card + 1) ≤ 2 * ∑ m ∈ t, m := fun n ↦ by
    induction n with
    | zero => intro t ht _; rw [ht]; simp
    | succ k ih =>
      intro t ht h1
      have hne : t.Nonempty := Finset.card_pos.mp (by omega)
      let M := t.max' hne
      have hM_mem : M ∈ t := Finset.max'_mem t hne
      have hcard_le_M : t.card ≤ M := by
        simpa [Nat.card_Icc] using Finset.card_le_card (show t ⊆ Finset.Icc 1 M from
          fun m hm ↦ Finset.mem_Icc.mpr ⟨h1 m hm, Finset.le_max' t m hm⟩)
      have ht'_card : (t.erase M).card = k := by rw [Finset.card_erase_of_mem hM_mem, ht]; omega
      have hih := ih (t.erase M) ht'_card (fun m hm ↦ h1 m (Finset.mem_of_mem_erase hm))
      have hsum : ∑ m ∈ t, m = M + ∑ m ∈ t.erase M, m := (Finset.add_sum_erase t id hM_mem).symm
      rw [ht'_card] at hih; rw [ht] at hcard_le_M; rw [hsum, ht]; nlinarith
  have hsum : ∑ m ∈ s.image f, m = ∑ i ∈ s, f i :=
    Finset.sum_image (fun _ hx _ hy h ↦ hinj hx hy h)
  rw [← Finset.card_image_of_injOn hinj, ← hsum]
  exact haux (s.image f).card (s.image f) rfl fun m hm ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm; exact hpos i hi

private lemma deterministic_upper_bounds {V : Type*} [Finite V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) :
    ((maxNonIsoColors G : ℝ) ≤
      ((largeCompEdges G 4).ncard : ℝ) + Real.sqrt (2 * (G.edgeSet.ncard : ℝ)) +
        ((largeCompEdges G 3).ncard : ℝ)) ∧
    (∀ {r s : ℝ}, 0 < r → 0 < s →
      (maxNonIsoColors G : ℝ) ≤
        ((largeCompEdges G 4).ncard : ℝ) + Real.sqrt (2 * (G.edgeSet.ncard : ℝ)) +
          (((largeCompEdges G 3).ncard : ℝ) + 2 * r * (G.edgeSet.ncard : ℝ) +
            s ^ 2 * (s / r + 1)) / (2 * s)) := by
  classical
  set M := maxNonIsoColors G
  obtain ⟨C, hC⟩ := (mem_colorCountSet_iff).mp (maxNonIsoColors_mem_colorCountSet G)
  have hC_pair := ((isNonIsoEdgeColoring_def G C).mp hC).2
  have hHi_acyc (i : Fin M) : (C.labelGraph i).IsAcyclic := isAcyclic_mono C.labelGraph_le hacyc
  let G0 : Finset (Fin M) :=
    Finset.univ.filter fun i ↦ ∃ c : (C.labelGraph i).ConnectedComponent, 4 ≤ c.supp.ncard
  let G1 : Finset (Fin M) := Finset.univ.filter fun i ↦
    (∀ c : (C.labelGraph i).ConnectedComponent, c.supp.ncard ≤ 3) ∧
      compCount (C.labelGraph i) 3 = 0
  let G2 : Finset (Fin M) := Finset.univ.filter fun i ↦
    (∀ c : (C.labelGraph i).ConnectedComponent, c.supp.ncard ≤ 3) ∧
      1 ≤ compCount (C.labelGraph i) 3
  have hpart : M = G0.card + G1.card + G2.card := by
    have hd01 : Disjoint G0 G1 := Finset.disjoint_filter.mpr fun _ _ ⟨c, hc⟩ ⟨hle, _⟩ ↦ by
      have := hle c; omega
    have hd02 : Disjoint G0 G2 := Finset.disjoint_filter.mpr fun _ _ ⟨c, hc⟩ ⟨hle, _⟩ ↦ by
      have := hle c; omega
    have hd12 : Disjoint G1 G2 := Finset.disjoint_filter.mpr fun _ _ ⟨_, h0⟩ ⟨_, h1⟩ ↦ by omega
    have hunion : G0 ∪ G1 ∪ G2 = Finset.univ := by
      ext i
      simp only [G0, G1, G2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      by_cases h : ∀ c : (C.labelGraph i).ConnectedComponent, c.supp.ncard ≤ 3
      · by_cases h3 : compCount (C.labelGraph i) 3 = 0
        · exact Or.inl (Or.inr ⟨h, h3⟩)
        · exact Or.inr ⟨h, by omega⟩
      · push Not at h; obtain ⟨c, hc⟩ := h; exact Or.inl (Or.inl ⟨c, by omega⟩)
    rw [← Finset.card_union_of_disjoint hd01,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      hunion, Finset.card_univ, Fintype.card_fin]
  have hG0_real : (G0.card : ℝ) ≤ ((largeCompEdges G 4).ncard : ℝ) := by
    exact_mod_cast show G0.card ≤ (largeCompEdges G 4).ncard by
      calc G0.card = ∑ _i ∈ G0, 1 := by simp
        _ ≤ ∑ i ∈ G0, (largeCompEdges (C.labelGraph i) 4).ncard := Finset.sum_le_sum fun i hi ↦ by
            obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hi).2
            let _ : Fintype (C.labelGraph i).ConnectedComponent := Fintype.ofFinite _
            rw [ncard_largeCompEdges_eq_sum (hHi_acyc i) 4]
            exact (show 1 ≤ c.supp.ncard - 1 by omega).trans (Finset.single_le_sum
              (f := fun c : (C.labelGraph i).ConnectedComponent ↦ c.supp.ncard - 1)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
        _ ≤ ∑ i : Fin M, (largeCompEdges (C.labelGraph i) 4).ncard :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ ≤ (largeCompEdges G 4).ncard := sum_ncard_largeCompEdges_labelGraph_le C 4
  have hG1_real : (G1.card : ℝ) ≤ Real.sqrt (2 * (G.edgeSet.ncard : ℝ)) := by
    have hinj : Set.InjOn (fun i ↦ compCount (C.labelGraph i) 2) G1 := fun i hi j hj hEq ↦ by
      by_contra hne
      have h1 := (Finset.mem_filter.mp hi).2; have h2 := (Finset.mem_filter.mp hj).2
      exact (hC_pair hne).false (nonempty_iso_of_compCount_eq (hHi_acyc i) (hHi_acyc j) h1.1 h2.1
        hEq (by rw [h1.2, h2.2])).some
    have hpos : ∀ i ∈ G1, 1 ≤ compCount (C.labelGraph i) 2 := fun i hi ↦ by
      have h1 := (Finset.mem_filter.mp hi).2
      exact one_le_compCount_two_of_ne_bot (labelGraph_ne_bot_of_isNonIsoEdgeColoring hC i)
        h1.1 h1.2
    have hsq : G1.card * G1.card ≤ 2 * G.edgeSet.ncard := by
      have h1 := card_mul_succ_le_two_mul_sum_of_injOn G1 _ hinj hpos
      have h2 : ∑ i ∈ G1, compCount (C.labelGraph i) 2 ≤ G.edgeSet.ncard := by
        rw [← sum_ncard_edgeSet_labelGraph C]
        exact (Finset.sum_le_sum fun i _ ↦ compCount_two_le_ncard_edgeSet (hHi_acyc i)).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
      nlinarith
    refine Real.le_sqrt_of_sq_le ?_
    have hcast : ((G1.card * G1.card : ℕ) : ℝ) ≤ ((2 * G.edgeSet.ncard : ℕ) : ℝ) := by
      exact_mod_cast hsq
    push_cast at hcast; linarith [sq (G1.card : ℝ)]
  have hM_real : (M : ℝ) = (G0.card : ℝ) + (G1.card : ℝ) + (G2.card : ℝ) := by exact_mod_cast hpart
  refine ⟨?_, fun {r s} hr hs ↦ ?_⟩
  · have hG2_real : (G2.card : ℝ) ≤ ((largeCompEdges G 3).ncard : ℝ) := by
      exact_mod_cast show G2.card ≤ (largeCompEdges G 3).ncard by
        calc G2.card = ∑ _i ∈ G2, 1 := by simp
          _ ≤ ∑ i ∈ G2, (largeCompEdges (C.labelGraph i) 3).ncard := Finset.sum_le_sum fun i hi ↦ by
              have := (Finset.mem_filter.mp hi).2.2
              have := two_mul_compCount_three_le (hHi_acyc i); omega
          _ ≤ ∑ i : Fin M, (largeCompEdges (C.labelGraph i) 3).ncard :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
          _ ≤ (largeCompEdges G 3).ncard := sum_ncard_largeCompEdges_labelGraph_le C 3
    linarith
  · let X : Finset ℕ := G2.image (fun i ↦ compCount (C.labelGraph i) 2)
    let fiber (t : ℕ) : Finset (Fin M) := G2.filter fun i ↦ compCount (C.labelGraph i) 2 = t
    let x (t : ℕ) : ℝ := ((fiber t).card : ℝ)
    have hsum_x : ∑ t ∈ X, x t = (G2.card : ℝ) := by
      have hnat : ∑ t ∈ X, (fiber t).card = G2.card :=
        (Finset.card_eq_sum_card_fiberwise
          (f := fun i ↦ compCount (C.labelGraph i) 2) (s := G2) (t := X)
          (fun i hi ↦ Finset.mem_image_of_mem _ hi)).symm
      simpa only [x, Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ) hnat
    have hA_bound : ∑ t ∈ X, (t : ℝ) * x t ≤ (G.edgeSet.ncard : ℝ) := by
      have hnat : ∑ t ∈ X, t * (fiber t).card ≤ G.edgeSet.ncard := by
        have hfib : ∑ t ∈ X, t * (fiber t).card = ∑ i ∈ G2, compCount (C.labelGraph i) 2 := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun i ↦ compCount (C.labelGraph i) 2)
            (s := G2) (t := X) (fun i hi ↦ Finset.mem_image_of_mem _ hi)]
          exact Finset.sum_congr rfl fun t _ ↦ by
            rw [Finset.sum_eq_card_nsmul (fun i hi ↦ (Finset.mem_filter.mp hi).2), smul_eq_mul,
              mul_comm]
        rw [hfib, ← sum_ncard_edgeSet_labelGraph C]
        exact (Finset.sum_le_sum fun i _ ↦ compCount_two_le_ncard_edgeSet (hHi_acyc i)).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
      have hcast : ((∑ t ∈ X, t * (fiber t).card : ℕ) : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by
        exact_mod_cast hnat
      simpa only [x, Nat.cast_sum, Nat.cast_mul] using hcast
    have hB_bound : ∑ t ∈ X, (x t) ^ 2 ≤ ((largeCompEdges G 3).ncard : ℝ) := by
      have hnat : ∑ t ∈ X, (fiber t).card * (fiber t).card ≤ (largeCompEdges G 3).ncard := by
        have hfib_le (t : ℕ) : (fiber t).card * (fiber t).card ≤
            ∑ i ∈ fiber t, (largeCompEdges (C.labelGraph i) 3).ncard := by
          have hinj : Set.InjOn (fun i ↦ compCount (C.labelGraph i) 3) (fiber t) :=
            fun i hi j hj hEq ↦ by
              by_contra hne
              have hi' := Finset.mem_filter.mp hi; have hj' := Finset.mem_filter.mp hj
              exact (hC_pair hne).false (nonempty_iso_of_compCount_eq (hHi_acyc i) (hHi_acyc j)
                (Finset.mem_filter.mp hi'.1).2.1 (Finset.mem_filter.mp hj'.1).2.1
                (hi'.2.trans hj'.2.symm) hEq).some
          have h1 := card_mul_succ_le_two_mul_sum_of_injOn (fiber t)
            (fun i ↦ compCount (C.labelGraph i) 3) hinj
            (fun i hi ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.2)
          have h2 : 2 * ∑ i ∈ fiber t, compCount (C.labelGraph i) 3 ≤
              ∑ i ∈ fiber t, (largeCompEdges (C.labelGraph i) 3).ncard := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ ↦ two_mul_compCount_three_le (hHi_acyc i)
          nlinarith
        calc ∑ t ∈ X, (fiber t).card * (fiber t).card
            ≤ ∑ t ∈ X, ∑ i ∈ fiber t, (largeCompEdges (C.labelGraph i) 3).ncard :=
              Finset.sum_le_sum fun t _ ↦ hfib_le t
          _ = ∑ i ∈ G2, (largeCompEdges (C.labelGraph i) 3).ncard :=
              Finset.sum_fiberwise_of_maps_to (g := fun i ↦ compCount (C.labelGraph i) 2)
                (s := G2) (t := X) (fun i hi ↦ Finset.mem_image_of_mem _ hi) _
          _ ≤ ∑ i : Fin M, (largeCompEdges (C.labelGraph i) 3).ncard :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
          _ ≤ (largeCompEdges G 3).ncard := sum_ncard_largeCompEdges_labelGraph_le C 3
      have hcast : ((∑ t ∈ X, (fiber t).card * (fiber t).card : ℕ) : ℝ) ≤
          ((largeCompEdges G 3).ncard : ℝ) := by exact_mod_cast hnat
      simpa only [x, Nat.cast_sum, Nat.cast_mul, sq] using hcast
    have hG2_real : (G2.card : ℝ) ≤
        (((largeCompEdges G 3).ncard : ℝ) + 2 * r * (G.edgeSet.ncard : ℝ) +
          s ^ 2 * (s / r + 1)) / (2 * s) := by
      rw [← hsum_x]
      exact section43_optimization_bound_one X x (fun _ _ ↦ Nat.cast_nonneg _) hr hA_bound
        hB_bound hs
    linarith

end DeterministicUpper

/-! ### 3. Probabilistic Edge-Budget, Isolated $P_3$, and Markov Bounds -/

section ProbabilisticBounds

private lemma tendsto_probReal_one_of_compl_zero {p : ℕ → unitInterval}
    (P : ∀ n : ℕ, Set (SimpleGraph (Fin n)))
    (hbad : Tendsto (fun n ↦ (G(Fin n, p n)).real (P n)ᶜ) Filter.atTop (nhds 0)) :
    Tendsto (fun n ↦ (G(Fin n, p n)).real (P n)) Filter.atTop (nhds 1) := by
  have hcompl (n : ℕ) : (G(Fin n, p n)).real (P n) = 1 - (G(Fin n, p n)).real (P n)ᶜ := by
    linarith [probReal_compl_eq_one_sub (μ := G(Fin n, p n)) (Set.toFinite (P n)).measurableSet]
  simp_rw [hcompl]; simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hbad

private lemma compCount_three_eq_isolatedCopyCount_pathGraph_three {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hacyc : G.IsAcyclic) :
    compCount G 3 = isolatedCopyCount (SimpleGraph.pathGraph 3) G := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [compCount_eq_card_filter, isolatedCopyCount_def]
  let B : Finset (Finset V) := (Finset.univ.powersetCard 3).filter fun S : Finset V ↦
    Nonempty (G.induce (S : Set V) ≃g SimpleGraph.pathGraph 3) ∧
      Disjoint ((⊤ : SimpleGraph V).between (S : Set V) (S : Set V)ᶜ).edgeSet G.edgeSet
  have hB : {S : Finset V | S.card = 3 ∧
      Nonempty (G.induce (S : Set V) ≃g SimpleGraph.pathGraph 3) ∧
      Disjoint ((⊤ : SimpleGraph V).between (S : Set V) (S : Set V)ᶜ).edgeSet G.edgeSet}.ncard =
      B.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext S; simp [B, Finset.mem_powersetCard]
  rw [hB]
  refine Finset.card_bij (fun c _ ↦ c.supp.toFinset) ?_ ?_ ?_
  · intro c hc
    have hc3 : c.supp.ncard = 3 := (Finset.mem_filter.mp hc).2
    have hcoe : (c.supp.toFinset : Set V) = c.supp := Set.coe_toFinset c.supp
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rwa [← Set.ncard_eq_toFinset_card']⟩, ?_, ?_⟩
    · rw [hcoe]
      exact isTree_iso_pathGraph_three (isTree_induce_supp hacyc c)
        (by rw [Nat.card_coe_set_eq, hc3])
    · rw [hcoe, Set.disjoint_left]; intro e he1 he2; induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.between_adj] at he1
      have hadj : G.Adj u v := he2
      have hsame : G.connectedComponentMk u = G.connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.sound hadj.reachable
      rcases he1.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hv (hsame.symm.trans hu)
      · exact hu (hsame.trans hv)
  · intro c₁ _ c₂ _ hEq
    have hsupp : c₁.supp = c₂.supp := by
      simpa only [Set.coe_toFinset] using congrArg (fun S : Finset V ↦ (S : Set V)) hEq
    obtain ⟨v, hv⟩ := c₁.nonempty_supp
    have hv₂ : v ∈ c₂.supp := hsupp ▸ hv
    exact hv.symm.trans hv₂
  · intro S hS
    have hm := Finset.mem_filter.mp hS
    have hS3 : S.card = 3 := (Finset.mem_powersetCard.mp hm.1).2
    obtain ⟨⟨φ⟩, hdisj⟩ := hm.2
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let c := G.connectedComponentMk v
    have hsupp_eq : c.supp = (S : Set V) := by
      ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
      · obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hw.symm
        have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ S → b ∈ S := fun q ha ↦ by
          induction q with
          | nil => exact ha
          | @cons a z _ hadj _ ih =>
            apply ih; by_contra hz
            exact Set.disjoint_left.mp hdisj
              (by rw [SimpleGraph.mem_edgeSet, SimpleGraph.between_adj]
                  exact ⟨G.ne_of_adj hadj, Or.inl ⟨ha, hz⟩⟩) hadj
        exact hwalk p hv
      · obtain ⟨p⟩ := (φ.symm.connected_iff.mp (isTree_pathGraph (by omega)).connected)
          ⟨v, hv⟩ ⟨w, hw⟩
        exact (SimpleGraph.ConnectedComponent.sound
          (p.map (SimpleGraph.Embedding.induce (S : Set V)).toHom).reachable).symm
    exact ⟨c, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [hsupp_eq, Set.ncard_coe_finset, hS3]⟩,
      by ext x; simp [hsupp_eq]⟩

private lemma ncard_largeCompEdges_three_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hacyc : G.IsAcyclic) :
    (largeCompEdges G 3).ncard =
      2 * isolatedCopyCount (SimpleGraph.pathGraph 3) G + (largeCompEdges G 4).ncard := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [ncard_largeCompEdges_eq_sum hacyc 3, ncard_largeCompEdges_eq_sum hacyc 4,
    ← compCount_three_eq_isolatedCopyCount_pathGraph_three hacyc]
  let S3 : Finset G.ConnectedComponent := Finset.univ.filter fun c ↦ c.supp.ncard = 3
  let S4 : Finset G.ConnectedComponent := Finset.univ.filter fun c ↦ 4 ≤ c.supp.ncard
  have hd : Disjoint S3 S4 := Finset.disjoint_filter.mpr fun _ _ h3 h4 ↦ by omega
  have hu : S3 ∪ S4 = Finset.univ.filter fun c : G.ConnectedComponent ↦ 3 ≤ c.supp.ncard := by
    ext c; simp only [S3, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [← hu, Finset.sum_union hd]; congr 1
  rw [compCount_eq_card_filter, Finset.sum_eq_card_nsmul (b := 2)
    (fun c hc ↦ by have := (Finset.mem_filter.mp hc).2; omega), smul_eq_mul, mul_comm]

private noncomputable def treeSubgraphCount (n r m : ℕ) (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
    ∑ H₀ ∈ (Finset.univ : Finset (SimpleGraph (S : Set (Fin n)))).filter
      (fun H₀ ↦ H₀.edgeSet.ncard = m),
      if H₀.spanningCoe ≤ G then 1 else 0

private lemma integral_treeSubgraphCount_le (n r m : ℕ) (p : unitInterval) :
    ∫ G, (treeSubgraphCount n r m G : ℝ) ∂G(Fin n, p) ≤
      (2 ^ (r.choose 2) : ℝ) * (n : ℝ) ^ r * (p : ℝ) ^ m := by
  classical
  let P := (Finset.univ : Finset (Fin n)).powersetCard r
  let F (S : Finset (Fin n)) := (Finset.univ : Finset (SimpleGraph (S : Set (Fin n)))).filter
    fun H₀ ↦ H₀.edgeSet.ncard = m
  have hfun : (fun G : SimpleGraph (Fin n) ↦ (treeSubgraphCount n r m G : ℝ)) =
      fun G ↦ ∑ S ∈ P, ∑ H₀ ∈ F S,
        ({G' : SimpleGraph (Fin n) | H₀.spanningCoe ≤ G'}).indicator
          (fun _ : SimpleGraph (Fin n) ↦ (1 : ℝ)) G := by
    funext G
    simp only [treeSubgraphCount, P, F, Nat.cast_sum, Set.indicator_apply, Set.mem_ofPred_eq,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hsum_int :
      ∫ G, (∑ S ∈ P, ∑ H₀ ∈ F S,
        ({G' : SimpleGraph (Fin n) | H₀.spanningCoe ≤ G'}).indicator
          (fun _ : SimpleGraph (Fin n) ↦ (1 : ℝ)) G) ∂G(Fin n, p) =
      ∑ S ∈ P, ∫ G, (∑ H₀ ∈ F S,
        ({G' : SimpleGraph (Fin n) | H₀.spanningCoe ≤ G'}).indicator
          (fun _ : SimpleGraph (Fin n) ↦ (1 : ℝ)) G) ∂G(Fin n, p) :=
    integral_finsetSum P (fun _ _ ↦ Integrable.of_finite)
  rw [hfun, hsum_int]
  have hinner (S : Finset (Fin n)) :
      ∫ G, (∑ H₀ ∈ F S, ({G' : SimpleGraph (Fin n) | H₀.spanningCoe ≤ G'}).indicator
        (fun _ : SimpleGraph (Fin n) ↦ (1 : ℝ)) G) ∂G(Fin n, p) =
        ∑ H₀ ∈ F S, (G(Fin n, p)).real {G' : SimpleGraph (Fin n) | H₀.spanningCoe ≤ G'} := by
    rw [integral_finsetSum (F S) fun _ _ ↦ Integrable.of_finite]
    exact Finset.sum_congr rfl fun _ _ ↦ integral_indicator_one (Set.toFinite _).measurableSet
  simp_rw [hinner]
  have hsingle : ∀ S ∈ P,
      (∑ H₀ ∈ F S, (G(Fin n, p)).real {G' : SimpleGraph (Fin n) | H₀.spanningCoe ≤ G'}) ≤
        (2 ^ (r.choose 2) : ℝ) * (p : ℝ) ^ m := fun S hS ↦ by
    have hSr : Fintype.card (S : Set (Fin n)) = r := by
      simpa [Fintype.card_coe] using (Finset.mem_powersetCard.mp hS).2
    have hsum_eq : (∑ H₀ ∈ F S, (G(Fin n, p)).real {G' | H₀.spanningCoe ≤ G'}) =
        ((F S).card : ℝ) * (p : ℝ) ^ m := by
      rw [← nsmul_eq_mul]; refine Finset.sum_eq_card_nsmul fun H₀ hH₀ ↦ ?_
      rw [SimpleGraph.binomialRandom_real_le p (Set.toFinite _), SimpleGraph.edgeSet_map,
        Set.ncard_image_of_injective _ (Function.Embedding.injective _),
        (Finset.mem_filter.mp hH₀).2]
    have hcard_le : (F S).card ≤ 2 ^ (r.choose 2) := (Finset.card_filter_le _ _).trans_eq <| by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, SimpleGraph.natCard_simpleGraph, hSr]
    exact hsum_eq ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (pow_nonneg p.2.1 m)
  have hP : (P.card : ℝ) ≤ (n : ℝ) ^ r := by
    exact_mod_cast (by simpa [P, Finset.card_powersetCard] using Nat.choose_le_pow n r)
  calc ∑ S ∈ P, ∑ H₀ ∈ F S, (G(Fin n, p)).real {G' | H₀.spanningCoe ≤ G'}
      ≤ ∑ _S ∈ P, (2 ^ (r.choose 2) : ℝ) * (p : ℝ) ^ m := Finset.sum_le_sum hsingle
    _ ≤ (n : ℝ) ^ r * ((2 ^ (r.choose 2) : ℝ) * (p : ℝ) ^ m) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hP (mul_nonneg (by positivity) (pow_nonneg p.2.1 m))
    _ = (2 ^ (r.choose 2) : ℝ) * (n : ℝ) ^ r * (p : ℝ) ^ m := by ring

private lemma ncard_largeCompEdges_le_mul_treeSubgraphCount {n k r : ℕ} (hr1 : 1 ≤ r)
    {G : SimpleGraph (Fin n)} (hacyc : G.IsAcyclic)
    (hcomp : ∀ c : G.ConnectedComponent, c.supp.ncard ≤ k) :
    (largeCompEdges G r).ncard ≤ k * treeSubgraphCount n r (r - 1) G := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let bigC : Finset G.ConnectedComponent := Finset.univ.filter fun c ↦ r ≤ c.supp.ncard
  have h1 : (largeCompEdges G r).ncard ≤ k * bigC.card := by
    rw [ncard_largeCompEdges_eq_sum hacyc r]
    calc ∑ c ∈ bigC, (c.supp.ncard - 1)
        ≤ ∑ _c ∈ bigC, k := Finset.sum_le_sum fun c _ ↦ by have := hcomp c; omega
      _ = k * bigC.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hpick : ∀ c ∈ bigC, ∃ S : Finset (Fin n),
      S.card = r ∧ (S : Set (Fin n)) ⊆ c.supp ∧
      ∃ H₀ : SimpleGraph (S : Set (Fin n)), H₀.edgeSet.ncard = r - 1 ∧ H₀.spanningCoe ≤ G := by
    intro c hc
    obtain ⟨S', T', hS', hT', hT'le⟩ := connected_exists_tree_card_eq c.connected_toSimpleGraph
      hr1 (by rw [← c.ncard_supp]; exact (Finset.mem_filter.mp hc).2)
    let S : Finset (Fin n) := S'.image Subtype.val
    let f : (S' : Set c) ↪ (S : Set (Fin n)) :=
      ⟨fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ x.2)⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : (S : Set (Fin n)) ↦ z.1) h))⟩
    refine ⟨S, by rw [Finset.card_image_of_injective _ Subtype.val_injective, hS'],
      fun _ hv ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv; exact x.2, T'.map f, ?_, ?_⟩
    · have heq := hT'.ncard_edgeSet_add_one
      rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ f.sym2Map.injective]
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, hS'] at heq; omega
    · rintro _ _ huv
      obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp huv
      obtain ⟨x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj f T' a b).mp hab
      exact (c.toSimpleGraph_adj _ _).mp (hT'le hxy)
  choose Sfn hS_card hS_sub hH0 using hpick
  let P := (Finset.univ : Finset (Fin n)).powersetCard r
  let F (S : Finset (Fin n)) := (Finset.univ : Finset (SimpleGraph (S : Set (Fin n)))).filter
    fun H₀ ↦ H₀.edgeSet.ncard = r - 1
  have hS_inj : ∀ c₁ (hc₁ : c₁ ∈ bigC) c₂ (hc₂ : c₂ ∈ bigC),
      Sfn c₁ hc₁ = Sfn c₂ hc₂ → c₁ = c₂ := fun c₁ hc₁ c₂ hc₂ hEq ↦ by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hS_card c₁ hc₁]; omega : 0 < (Sfn c₁ hc₁).card)
    exact (hS_sub c₁ hc₁ hv).symm.trans (hS_sub c₂ hc₂ (hEq ▸ hv))
  let imgS : Finset (Finset (Fin n)) := bigC.attach.image fun c ↦ Sfn c.1 c.2
  have hcard_img : imgS.card = bigC.card := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (hS_inj a.1 a.2 b.1 b.2 h)),
      Finset.card_attach]
  have himg_sub : imgS ⊆ P := fun S hS ↦ by
    obtain ⟨⟨c, hc⟩, _, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card c hc⟩
  have h2 : bigC.card ≤ treeSubgraphCount n r (r - 1) G := by
    rw [← hcard_img, treeSubgraphCount]
    calc imgS.card = ∑ _S ∈ imgS, 1 := by simp
      _ ≤ ∑ S ∈ imgS, ∑ H₀ ∈ F S, (if H₀.spanningCoe ≤ G then 1 else 0) := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          obtain ⟨⟨c, hc⟩, _, rfl⟩ := Finset.mem_image.mp hS
          obtain ⟨H₀, hH₀_e, hH₀_le⟩ := hH0 c hc
          have hmem : H₀ ∈ F (Sfn c hc) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH₀_e⟩
          have h1le : 1 ≤ (if H₀.spanningCoe ≤ G then 1 else 0) := by simp [hH₀_le]
          exact h1le.trans (Finset.single_le_sum
            (f := fun H' : SimpleGraph ((Sfn c hc : Finset (Fin n)) : Set (Fin n)) ↦
              if H'.spanningCoe ≤ G then 1 else 0) (fun _ _ ↦ Nat.zero_le _) hmem)
      _ ≤ ∑ S ∈ P, ∑ H₀ ∈ F S, (if H₀.spanningCoe ≤ G then 1 else 0) :=
          Finset.sum_le_sum_of_subset himg_sub
  exact h1.trans (Nat.mul_le_mul_left k h2)

private lemma tendsto_markov_treeSubgraphCount_le {k r : ℕ} {p : ℕ → unitInterval}
    {t : ℕ → ℝ} (ht_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < t n)
    (hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ r * (p n : ℝ) ^ (r - 1) / t n)
      Filter.atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
      {G : SimpleGraph (Fin n) | (k : ℝ) * (treeSubgraphCount n r (r - 1) G : ℝ) ≤ t n})
      Filter.atTop (nhds 1) := by
  refine tendsto_probReal_one_of_compl_zero _ ?_
  have hlim : Tendsto (fun n : ℕ ↦
      ((k : ℝ) * (2 ^ (r.choose 2) : ℝ)) * ((n : ℝ) ^ r * (p n : ℝ) ^ (r - 1) / t n))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (k : ℝ) * (2 ^ (r.choose 2) : ℝ))).mul hratio
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
  filter_upwards [ht_pos] with n ht
  have hsub :
      ({G : SimpleGraph (Fin n) | (k : ℝ) * (treeSubgraphCount n r (r - 1) G : ℝ) ≤ t n} :
        Set (SimpleGraph (Fin n)))ᶜ ⊆
      {G : SimpleGraph (Fin n) | t n ≤ (k : ℝ) * (treeSubgraphCount n r (r - 1) G : ℝ)} :=
    fun G hG ↦ by change t n ≤ _; exact le_of_lt (not_le.mp hG)
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun G ↦ mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _))
    (Integrable.of_finite : Integrable (fun G : SimpleGraph (Fin n) ↦
      (k : ℝ) * (treeSubgraphCount n r (r - 1) G : ℝ)) (G(Fin n, p n))) (t n)
  have hint_le : ∫ G, (k : ℝ) * (treeSubgraphCount n r (r - 1) G : ℝ) ∂G(Fin n, p n) ≤
      (k : ℝ) * ((2 ^ (r.choose 2) : ℝ) * (n : ℝ) ^ r * (p n : ℝ) ^ (r - 1)) := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_treeSubgraphCount_le n r (r - 1) (p n))
      (Nat.cast_nonneg k)
  calc (G(Fin n, p n)).real _
      ≤ (G(Fin n, p n)).real
          {G : SimpleGraph (Fin n) | t n ≤ (k : ℝ) * (treeSubgraphCount n r (r - 1) G : ℝ)} :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ((k : ℝ) * ((2 ^ (r.choose 2) : ℝ) * (n : ℝ) ^ r * (p n : ℝ) ^ (r - 1))) / t n :=
        (le_div_iff₀' ht).mpr (hmarkov.trans hint_le)
    _ = ((k : ℝ) * (2 ^ (r.choose 2) : ℝ)) * ((n : ℝ) ^ r * (p n : ℝ) ^ (r - 1) / t n) := by ring

private lemma tendsto_edgeCount_le_sq_mul_p {k : ℕ} (hk : 2 ≤ k) {p : ℕ → unitInterval}
    (hp_lo : (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ))) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
      {G : SimpleGraph (Fin n) | (G.edgeSet.ncard : ℝ) ≤ (n : ℝ) ^ 2 * (p n : ℝ)})
      Filter.atTop (nhds 1) := by
  refine tendsto_probReal_one_of_compl_zero _ ?_
  have hn2p : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (p n : ℝ)) Filter.atTop Filter.atTop := by
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    refine (tendsto_rpow_mul_p_rpow_atTop hp_lo (a := 2) (b := 1) one_pos (by
      rw [mul_one, show (2 : ℝ) + -(k : ℝ) / ((k : ℝ) - 1) = ((k : ℝ) - 2) / ((k : ℝ) - 1) by
        field_simp [hk1_pos.ne']; ring]
      exact div_nonneg (by linarith) hk1_pos.le)).congr' ?_
    filter_upwards with n
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one]
  have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-((n : ℝ) ^ 2 * (p n : ℝ)) / 48))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun M ↦
      ((tendsto_atTop.mp hn2p) (-48 * M)).mono fun _ hn ↦ by linarith)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hexp_zero
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
  have hlaw := hasLaw_ncard_edgeSet_binomialRandom (V := Fin n) (p n)
  rw [Fintype.card_fin] at hlaw
  set μ : ℝ := ((n.choose 2 : ℕ) : ℝ) * (p n : ℝ)
  have hch_up : (G(Fin n, p n)).real {G | (1 + 1 / 2 : ℝ) * μ ≤ (G.edgeSet.ncard : ℝ)} ≤
      Real.exp (-μ * (1 / 2 : ℝ) ^ 2 / 3) :=
    ((chernoff_binomial_bounds hlaw).1 (1 / 2 : ℝ) (by norm_num) (by norm_num)).1
  have hchoose_le : ((n.choose 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    rw [Nat.choose_two_right]
    have hmul : 2 * (n * (n - 1) / 2) ≤ n * n :=
      (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    have hcast : ((2 * (n * (n - 1) / 2) : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hmul
    push_cast at hcast; linarith [sq (n : ℝ)]
  have hchoose_ge : (n : ℝ) ^ 2 / 4 ≤ ((n.choose 2 : ℕ) : ℝ) := by
    rw [Nat.choose_two_right]
    have hdiv : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact dvd_mul_of_dvd_left ⟨m, by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨m, by omega⟩ _
    have hmul : n * n ≤ 4 * (n * (n - 1) / 2) := by
      have h2 := Nat.mul_div_cancel' hdiv
      have : n * n ≤ 2 * (n * (n - 1)) := by
        zify [show 1 ≤ n by omega]
        have : (2 : ℤ) ≤ n := by exact_mod_cast hn2
        nlinarith
      omega
    have hcast : ((n * n : ℕ) : ℝ) ≤ ((4 * (n * (n - 1) / 2) : ℕ) : ℝ) := by exact_mod_cast hmul
    push_cast at hcast; linarith [sq (n : ℝ)]
  have hsub :
      ({G : SimpleGraph (Fin n) | (G.edgeSet.ncard : ℝ) ≤ (n : ℝ) ^ 2 * (p n : ℝ)} :
        Set (SimpleGraph (Fin n)))ᶜ ⊆
      {G : SimpleGraph (Fin n) | (1 + 1 / 2 : ℝ) * μ ≤ (G.edgeSet.ncard : ℝ)} := fun G hG ↦ by
    have hgt : (n : ℝ) ^ 2 * (p n : ℝ) < (G.edgeSet.ncard : ℝ) := not_le.mp hG
    have h1 : μ ≤ (n : ℝ) ^ 2 / 2 * (p n : ℝ) := mul_le_mul_of_nonneg_right hchoose_le (p n).2.1
    have hnn : 0 ≤ (n : ℝ) ^ 2 * (p n : ℝ) := mul_nonneg (sq_nonneg _) (p n).2.1
    change (1 + 1 / 2 : ℝ) * μ ≤ (G.edgeSet.ncard : ℝ); linarith
  have hμ_ge : (n : ℝ) ^ 2 * (p n : ℝ) / 4 ≤ μ := by
    have := mul_le_mul_of_nonneg_right hchoose_ge (p n).2.1; linarith
  exact ((measureReal_mono hsub (measure_ne_top _ _)).trans hch_up).trans
    (Real.exp_le_exp.mpr (by linarith))

private lemma tendsto_rpow_mul_p_zero_of_le {k : ℕ} {a : ℝ} (ha : a ≤ ((k : ℝ) + 1) / (k : ℝ))
    {p : ℕ → unitInterval}
    (hp_hi : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / (k : ℝ))))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ a * (p n : ℝ)) Filter.atTop (nhds 0) := by
  have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((k : ℝ) + 1) / (k : ℝ)) * (p n : ℝ))
      Filter.atTop (nhds 0) := by
    refine hp_hi.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
    rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n), neg_neg, mul_comm]
  refine squeeze_zero'
    (Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (p n).2.1)
    ?_ hbase
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1 : (1 : ℝ) ≤ n) ha) (p n).2.1

end ProbabilisticBounds

/-! ### 4. Theorem 1.4 Upper Bound and Two-Sided Bound for `2 ≤ k ≤ 6` -/

section MainTheorems

private lemma tendsto_verySparse_upper_le_three {k : ℕ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3)
    {p : ℕ → unitInterval}
    (hp_lo : (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ)))
    (hp_hi : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / (k : ℝ))))) :
    ∃ K : ℝ, 0 < K ∧
      Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) |
          (maxNonIsoColors G : ℝ) ≤ K * (n : ℝ) * (p n : ℝ) ^ (1 / 2 : ℝ)})
        Filter.atTop (nhds 1) := by
  have hrat3 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 3 * (p n : ℝ) ^ 2 /
      ((n : ℝ) * (p n : ℝ) ^ (1 / 2 : ℝ))) Filter.atTop (nhds 0) := by
    have ha : (4 / 3 : ℝ) ≤ ((k : ℝ) + 1) / (k : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk_le3 : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
      rw [div_le_div_iff₀ (by norm_num) hk_pos]; linarith
    have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (4 / 3 : ℝ) * (p n : ℝ)) ^ (3 / 2 : ℝ))
        Filter.atTop (nhds 0) := by
      have hcont := Real.continuousAt_rpow_const (0 : ℝ) (3 / 2 : ℝ) (Or.inr (by norm_num))
      simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using
        hcont.tendsto.comp (tendsto_rpow_mul_p_zero_of_le ha hp_hi)
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_p_pos_of_verySparse_lo hp_lo]
      with n hn1 hp_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.mul_rpow (Real.rpow_nonneg hn_pos.le _) hp_pos.le, ← Real.rpow_mul hn_pos.le,
      show (4 / 3 : ℝ) * (3 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      mul_div_mul_comm, ← Real.rpow_natCast (p n : ℝ) 2, ← Real.rpow_sub hp_pos]
    congr 1
    · field_simp [hn_pos.ne']
    · congr 1; norm_num
  have ht_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < (n : ℝ) * (p n : ℝ) ^ (1 / 2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_p_pos_of_verySparse_lo hp_lo]
      with n hn1 hp_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hev_all := tendsto_probReal_inter_one
    (tendsto_probReal_inter_one (tendsto_isAcyclic_binomialRandom hk2 hp_hi)
      (tendsto_forall_connectedComponent_ncard_le_binomialRandom hk2 hp_hi))
    (tendsto_probReal_inter_one (tendsto_edgeCount_le_sq_mul_p hk2 hp_lo)
      (tendsto_markov_treeSubgraphCount_le (k := k) (r := 3) ht_pos hrat3))
  refine ⟨Real.sqrt 2 + 1, by positivity,
    tendsto_probReal_one_of_eventually_subset hev_all ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_p_pos_of_verySparse_lo hp_lo]
    with n hn1 hp_pos G ⟨⟨hacyc, hcomp⟩, hedge, hmark⟩
  rw [Set.mem_ofPred_eq] at hacyc hcomp hedge hmark
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdet := (deterministic_upper_bounds hacyc).1
  have h4zero : (largeCompEdges G 4).ncard = 0 := by
    rw [Set.ncard_eq_zero (Set.toFinite _)]; ext e
    simp only [largeCompEdges, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      not_forall, not_le]
    intro he; induction e using Sym2.ind with | _ u v =>
    exact ⟨u, Sym2.mem_mk_left u v, by have := hcomp (G.connectedComponentMk u); omega⟩
  have hsqrt : Real.sqrt (2 * (G.edgeSet.ncard : ℝ)) ≤
      Real.sqrt 2 * (n : ℝ) * (p n : ℝ) ^ (1 / 2 : ℝ) := by
    calc Real.sqrt (2 * (G.edgeSet.ncard : ℝ))
        ≤ Real.sqrt (2 * ((n : ℝ) ^ 2 * (p n : ℝ))) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 2 * Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (p n : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (sq_nonneg _), mul_assoc]
      _ = Real.sqrt 2 * (n : ℝ) * (p n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_sq hn_pos.le, Real.sqrt_eq_rpow (p n : ℝ)]
  have hbig : ((largeCompEdges G 3).ncard : ℝ) ≤ (n : ℝ) * (p n : ℝ) ^ (1 / 2 : ℝ) := by
    have hcast : ((largeCompEdges G 3).ncard : ℝ) ≤
        (k : ℝ) * (treeSubgraphCount n 3 2 G : ℝ) := by
      exact_mod_cast ncard_largeCompEdges_le_mul_treeSubgraphCount (r := 3) (by omega) hacyc hcomp
    exact hcast.trans hmark
  rw [h4zero, Nat.cast_zero, zero_add] at hdet
  change (maxNonIsoColors G : ℝ) ≤ (Real.sqrt 2 + 1) * (n : ℝ) * (p n : ℝ) ^ (1 / 2 : ℝ)
  linarith

private lemma tendsto_verySparse_upper_four_to_six {k : ℕ} (hk4 : 4 ≤ k) (hk6 : k ≤ 6)
    {p : ℕ → unitInterval}
    (hp_lo : (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ)))
    (hp_hi : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / (k : ℝ))))) :
    ∃ K : ℝ, 0 < K ∧
      Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) |
          (maxNonIsoColors G : ℝ) ≤ K * (n : ℝ) ^ (5 / 3 : ℝ) * (p n : ℝ)})
        Filter.atTop (nhds 1) := by
  have hk2 : 2 ≤ k := by omega
  have hch := tendsto_chebyshev_isolatedCopyCount (k := k) (r := 3) (by omega) (by omega)
    (isTree_pathGraph (by omega)) hp_lo (isLittleO_inv_of_verySparse_hi hk2 hp_hi)
  obtain ⟨_, C3, _, hC3_pos, hsand⟩ := hch.1
  have hev_p3 : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
      {G : SimpleGraph (Fin n) | (isolatedCopyCount (SimpleGraph.pathGraph 3) G : ℝ) ≤
        (3 / 2 : ℝ) * C3 * (n : ℝ) ^ 3 * (p n : ℝ) ^ 2}) Filter.atTop (nhds 1) := by
    refine tendsto_probReal_one_of_eventually_subset hch.2 ?_
    filter_upwards [hsand] with n hn G hG
    have h1 := hn.2; rw [show (3 - 1 : ℕ) = 2 by norm_num] at h1
    have h2 := hG.2
    change (isolatedCopyCount (SimpleGraph.pathGraph 3) G : ℝ) ≤
      (3 / 2 : ℝ) * C3 * (n : ℝ) ^ 3 * (p n : ℝ) ^ 2
    linarith
  have ht_pos_a : ∀ᶠ n : ℕ in Filter.atTop, 0 < (n : ℝ) ^ 3 * (p n : ℝ) ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_p_pos_of_verySparse_lo hp_lo]
      with n hn1 hp_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hrat4a : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 4 * (p n : ℝ) ^ 3 /
      ((n : ℝ) ^ 3 * (p n : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
    refine (tendsto_np_zero_of_verySparse_hi hk2 hp_hi).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_p_pos_of_verySparse_lo hp_lo]
      with n hn1 hp_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hmul : (n : ℝ) ^ 4 * (p n : ℝ) ^ 3 =
        ((n : ℝ) * (p n : ℝ)) * ((n : ℝ) ^ 3 * (p n : ℝ) ^ 2) := by ring
    rw [hmul, mul_div_cancel_right₀ _ (by positivity)]
  have ht_pos_b : ∀ᶠ n : ℕ in Filter.atTop, 0 < (n : ℝ) ^ (5 / 3 : ℝ) * (p n : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_p_pos_of_verySparse_lo hp_lo]
      with n hn1 hp_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hrat4b : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 4 * (p n : ℝ) ^ 3 /
      ((n : ℝ) ^ (5 / 3 : ℝ) * (p n : ℝ))) Filter.atTop (nhds 0) := by
    have ha : (7 / 6 : ℝ) ≤ ((k : ℝ) + 1) / (k : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk_le6 : (k : ℝ) ≤ 6 := by exact_mod_cast hk6
      rw [div_le_div_iff₀ (by norm_num) hk_pos]; linarith
    have h0 := (tendsto_rpow_mul_p_zero_of_le ha hp_hi).pow 2
    rw [zero_pow (by norm_num)] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_p_pos_of_verySparse_lo hp_lo]
      with n hn1 hp_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (7 / 6 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
      mul_div_mul_comm, ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_sub hn_pos]
    congr 1
    · congr 1; norm_num
    · field_simp [hp_pos.ne']
  have hev_all := tendsto_probReal_inter_one
    (tendsto_probReal_inter_one
      (tendsto_probReal_inter_one (tendsto_isAcyclic_binomialRandom hk2 hp_hi)
        (tendsto_forall_connectedComponent_ncard_le_binomialRandom hk2 hp_hi))
      (tendsto_edgeCount_le_sq_mul_p hk2 hp_lo))
    (tendsto_probReal_inter_one hev_p3
      (tendsto_probReal_inter_one
        (tendsto_markov_treeSubgraphCount_le (k := k) (r := 4) ht_pos_a hrat4a)
        (tendsto_markov_treeSubgraphCount_le (k := k) (r := 4) ht_pos_b hrat4b)))
  have hn43p : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (4 / 3 : ℝ) * (p n : ℝ))
      Filter.atTop Filter.atTop := by
    have hk_ge4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    refine (tendsto_rpow_mul_p_rpow_atTop hp_lo (a := 4 / 3) (b := 1) one_pos (by
      rw [mul_one, show (4 / 3 : ℝ) + -(k : ℝ) / ((k : ℝ) - 1) =
        ((k : ℝ) - 4) / (3 * ((k : ℝ) - 1)) by field_simp [hk1_pos.ne']; ring]
      exact div_nonneg (by linarith) (by positivity))).congr' ?_
    filter_upwards with n; rw [Real.rpow_one]
  let CB : ℝ := 3 * C3 + 1
  let K : ℝ := 1 + Real.sqrt 2 + (CB / 2 + 2)
  refine ⟨K, by positivity, tendsto_probReal_one_of_eventually_subset hev_all ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_p_pos_of_verySparse_lo hp_lo,
    (tendsto_atTop.mp hn43p) 1] with n hn1 hp_pos hn43 G ⟨⟨⟨hacyc, hcomp⟩, hedge⟩, hp3, hm4a, hm4b⟩
  rw [Set.mem_ofPred_eq] at hacyc hcomp hedge hp3 hm4a hm4b
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  set r₀ : ℝ := (n : ℝ) * (p n : ℝ)
  set s₀ : ℝ := (n : ℝ) ^ (4 / 3 : ℝ) * (p n : ℝ)
  have hr_pos : 0 < r₀ := mul_pos hn_pos hp_pos
  have hs_pos : 0 < s₀ := by positivity
  have hdet := (deterministic_upper_bounds hacyc).2 hr_pos hs_pos
  have h4cast : ((largeCompEdges G 4).ncard : ℝ) ≤ (k : ℝ) * (treeSubgraphCount n 4 3 G : ℝ) := by
    exact_mod_cast ncard_largeCompEdges_le_mul_treeSubgraphCount (r := 4) (by omega) hacyc hcomp
  have h4a : ((largeCompEdges G 4).ncard : ℝ) ≤ (n : ℝ) ^ 3 * (p n : ℝ) ^ 2 := h4cast.trans hm4a
  have h4b : ((largeCompEdges G 4).ncard : ℝ) ≤ (n : ℝ) ^ (5 / 3 : ℝ) * (p n : ℝ) :=
    h4cast.trans hm4b
  have h3le : ((largeCompEdges G 3).ncard : ℝ) ≤ CB * (n : ℝ) ^ 3 * (p n : ℝ) ^ 2 := by
    have heq : ((largeCompEdges G 3).ncard : ℝ) =
        2 * (isolatedCopyCount (SimpleGraph.pathGraph 3) G : ℝ) +
          ((largeCompEdges G 4).ncard : ℝ) := by
      exact_mod_cast ncard_largeCompEdges_three_eq hacyc
    dsimp only [CB]; linarith
  have hsqrt : Real.sqrt (2 * (G.edgeSet.ncard : ℝ)) ≤
      Real.sqrt 2 * (n : ℝ) ^ (5 / 3 : ℝ) * (p n : ℝ) := by
    have h1 : Real.sqrt (2 * (G.edgeSet.ncard : ℝ)) ≤
        Real.sqrt 2 * (n : ℝ) * (p n : ℝ) ^ (1 / 2 : ℝ) := by
      calc Real.sqrt (2 * (G.edgeSet.ncard : ℝ))
          ≤ Real.sqrt (2 * ((n : ℝ) ^ 2 * (p n : ℝ))) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 2 * Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (p n : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (sq_nonneg _), mul_assoc]
        _ = Real.sqrt 2 * (n : ℝ) * (p n : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_sq hn_pos.le, Real.sqrt_eq_rpow (p n : ℝ)]
    have hge1 : 1 ≤ (n : ℝ) ^ (2 / 3 : ℝ) * (p n : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq := Real.sqrt_le_sqrt hn43
      rw [Real.sqrt_one, Real.sqrt_mul (Real.rpow_nonneg hn_pos.le _), Real.sqrt_eq_rpow,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le,
        show (4 / 3 : ℝ) * (1 / 2 : ℝ) = 2 / 3 by norm_num] at hsq
      exact hsq
    have hfac : (n : ℝ) ^ (5 / 3 : ℝ) * (p n : ℝ) =
        ((n : ℝ) * (p n : ℝ) ^ (1 / 2 : ℝ)) *
          ((n : ℝ) ^ (2 / 3 : ℝ) * (p n : ℝ) ^ (1 / 2 : ℝ)) := by
      calc (n : ℝ) ^ (5 / 3 : ℝ) * (p n : ℝ)
          = ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) *
              ((p n : ℝ) ^ (1 / 2 : ℝ) * (p n : ℝ) ^ (1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hn_pos, ← Real.rpow_add hp_pos]; norm_num
        _ = ((n : ℝ) * (p n : ℝ) ^ (1 / 2 : ℝ)) *
              ((n : ℝ) ^ (2 / 3 : ℝ) * (p n : ℝ) ^ (1 / 2 : ℝ)) := by rw [Real.rpow_one]; ring
    calc Real.sqrt (2 * (G.edgeSet.ncard : ℝ))
        ≤ Real.sqrt 2 * ((n : ℝ) * (p n : ℝ) ^ (1 / 2 : ℝ)) := by linarith
      _ ≤ Real.sqrt 2 * (((n : ℝ) * (p n : ℝ) ^ (1 / 2 : ℝ)) *
            ((n : ℝ) ^ (2 / 3 : ℝ) * (p n : ℝ) ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hge1) (by positivity)
      _ = Real.sqrt 2 * (n : ℝ) ^ (5 / 3 : ℝ) * (p n : ℝ) := by rw [← hfac]; ring
  have hsr : s₀ / r₀ = (n : ℝ) ^ (1 / 3 : ℝ) := by
    dsimp only [r₀, s₀]
    rw [mul_div_mul_right _ _ hp_pos.ne', ← Real.rpow_sub_one hn_pos.ne']; congr 1; norm_num
  have h1_le_n13 : 1 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
  have hn3 : (n : ℝ) ^ 3 / (n : ℝ) ^ (4 / 3 : ℝ) = (n : ℝ) ^ (5 / 3 : ℝ) := by
    rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_sub hn_pos]; congr 1; norm_num
  have hterm3 : (s₀ ^ 2 * (s₀ / r₀ + 1)) / (2 * s₀) ≤ (n : ℝ) ^ (5 / 3 : ℝ) * (p n : ℝ) := by
    rw [hsr, show (s₀ ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ) + 1)) / (2 * s₀) =
      s₀ * (((n : ℝ) ^ (1 / 3 : ℝ) + 1) / 2) by field_simp [hs_pos.ne']]
    calc s₀ * (((n : ℝ) ^ (1 / 3 : ℝ) + 1) / 2)
        ≤ s₀ * (n : ℝ) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
      _ = (n : ℝ) ^ (5 / 3 : ℝ) * (p n : ℝ) := by
          dsimp only [s₀]; rw [mul_right_comm, ← Real.rpow_add hn_pos]; norm_num
  have hterm1 : ((largeCompEdges G 3).ncard : ℝ) / (2 * s₀) ≤
      (CB / 2) * (n : ℝ) ^ (5 / 3 : ℝ) * (p n : ℝ) := by
    have hpow : (CB * (n : ℝ) ^ 3 * (p n : ℝ) ^ 2) / (2 * s₀) =
        (CB / 2) * (n : ℝ) ^ (5 / 3 : ℝ) * (p n : ℝ) := by
      dsimp only [s₀]
      calc (CB * (n : ℝ) ^ 3 * (p n : ℝ) ^ 2) / (2 * ((n : ℝ) ^ (4 / 3 : ℝ) * (p n : ℝ)))
          = (CB / 2) * ((n : ℝ) ^ 3 / (n : ℝ) ^ (4 / 3 : ℝ)) * ((p n : ℝ) ^ 2 / (p n : ℝ)) := by
            field_simp [hs_pos.ne', hn_pos.ne', hp_pos.ne']
        _ = (CB / 2) * (n : ℝ) ^ (5 / 3 : ℝ) * (p n : ℝ) := by rw [hn3]; field_simp [hp_pos.ne']
    exact (div_le_div_of_nonneg_right h3le (by positivity)).trans_eq hpow
  have hterm2 : (2 * r₀ * (G.edgeSet.ncard : ℝ)) / (2 * s₀) ≤
      (n : ℝ) ^ (5 / 3 : ℝ) * (p n : ℝ) := by
    have hpow : (2 * r₀ * ((n : ℝ) ^ 2 * (p n : ℝ))) / (2 * s₀) =
        (n : ℝ) ^ (5 / 3 : ℝ) * (p n : ℝ) := by
      dsimp only [r₀, s₀]
      calc (2 * ((n : ℝ) * (p n : ℝ)) * ((n : ℝ) ^ 2 * (p n : ℝ))) /
            (2 * ((n : ℝ) ^ (4 / 3 : ℝ) * (p n : ℝ)))
          = ((n : ℝ) ^ 3 / (n : ℝ) ^ (4 / 3 : ℝ)) * (p n : ℝ) := by
            field_simp [hs_pos.ne', hn_pos.ne', hp_pos.ne']
        _ = (n : ℝ) ^ (5 / 3 : ℝ) * (p n : ℝ) := by rw [hn3]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hedge (by positivity)) (by positivity)).trans_eq hpow
  have hopt_split :
      (((largeCompEdges G 3).ncard : ℝ) + 2 * r₀ * (G.edgeSet.ncard : ℝ) +
        s₀ ^ 2 * (s₀ / r₀ + 1)) / (2 * s₀) =
      ((largeCompEdges G 3).ncard : ℝ) / (2 * s₀) +
        (2 * r₀ * (G.edgeSet.ncard : ℝ)) / (2 * s₀) +
        (s₀ ^ 2 * (s₀ / r₀ + 1)) / (2 * s₀) := by ring
  change (maxNonIsoColors G : ℝ) ≤ K * (n : ℝ) ^ (5 / 3 : ℝ) * (p n : ℝ)
  dsimp only [K]; linarith

/-- **Upper bound of Theorem 1.4 (`main.tex`, Section 4.1 & 4.3) for $2 \le k \le 6$**: for every
integer $k$ with $2 \le k \le 6$ and $p : \mathbb{N} \to [0, 1]$ satisfying
$n^{-k/(k-1)} \ll p \ll n^{-(k+1)/k}$, setting $\ell = \text{verySparseEll } k \in \{2, 3\}$,
there exists $K > 0$ such that asymptotically almost surely
$\tau(G) \le K \cdot n^{(\ell+2)(\ell-1)/(2\ell)} p(n)^{(\ell-1)/2}$. -/
theorem tendsto_verySparse_upper_bound_le_six {k : ℕ} (hk2 : 2 ≤ k) (hk6 : k ≤ 6)
    {p : ℕ → unitInterval}
    (hp_lo : (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ)))
    (hp_hi : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / (k : ℝ))))) :
    ∃ K : ℝ, 0 < K ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            (maxNonIsoColors G : ℝ) ≤
              K * (n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
                  (2 * (verySparseEll k : ℝ))) *
                (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2)})
        Filter.atTop (nhds 1) := by
  by_cases hk3 : k ≤ 3
  · have hℓ : verySparseEll k = 2 := by
      rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
      · exact verySparseEll_two
      · exact verySparseEll_three
    obtain ⟨K, hK_pos, hlim⟩ := tendsto_verySparse_upper_le_three hk2 hk3 hp_lo hp_hi
    refine ⟨K, hK_pos, ?_⟩; rw [hℓ]
    have hexp1 : (((2 : ℕ) + 2) * ((2 : ℕ) - 1) : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 1 := by norm_num
    have hexp2 : (((2 : ℕ) - 1 : ℝ)) / 2 = 1 / 2 := by norm_num
    simp_rw [hexp1, hexp2, Real.rpow_one]; exact hlim
  · have hk4 : 4 ≤ k := by omega
    have hℓ : verySparseEll k = 3 := by
      rcases (show k = 4 ∨ k = 5 ∨ k = 6 by omega) with rfl | rfl | rfl
      · exact verySparseEll_four
      · exact verySparseEll_five
      · exact verySparseEll_six
    obtain ⟨K, hK_pos, hlim⟩ := tendsto_verySparse_upper_four_to_six hk4 hk6 hp_lo hp_hi
    refine ⟨K, hK_pos, ?_⟩; rw [hℓ]
    have hexp1 : (((3 : ℕ) + 2) * ((3 : ℕ) - 1) : ℝ) / (2 * ((3 : ℕ) : ℝ)) = 5 / 3 := by norm_num
    have hexp2 : (((3 : ℕ) - 1 : ℝ)) / 2 = 1 := by norm_num
    simp_rw [hexp1, hexp2, Real.rpow_one]; exact hlim

/-- **Theorem 1.4 (`thm:main_very_sparse`) for $2 \le k \le 6$**: for every integer $k$ with
$2 \le k \le 6$ and $p : \mathbb{N} \to [0, 1]$ satisfying
$n^{-k/(k-1)} \ll p \ll n^{-(k+1)/k}$, setting $\ell = \text{verySparseEll } k$, there exist
constants $c, K > 0$ such that asymptotically almost surely
$c \cdot n^{(\ell+2)(\ell-1)/(2\ell)} p(n)^{(\ell-1)/2} \le \tau(G) \le
K \cdot n^{(\ell+2)(\ell-1)/(2\ell)} p(n)^{(\ell-1)/2}$. -/
theorem thm_main_very_sparse_le_six {k : ℕ} (hk2 : 2 ≤ k) (hk6 : k ≤ 6)
    {p : ℕ → unitInterval}
    (hp_lo : (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ)))
    (hp_hi : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / (k : ℝ))))) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            c * (n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
                (2 * (verySparseEll k : ℝ))) *
              (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2) ≤ (maxNonIsoColors G : ℝ) ∧
            (maxNonIsoColors G : ℝ) ≤
              K * (n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
                  (2 * (verySparseEll k : ℝ))) *
                (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2)})
        Filter.atTop (nhds 1) := by
  obtain ⟨c, hc_pos, hlo⟩ := tendsto_verySparse_lower_bound hk2 hp_lo hp_hi
  obtain ⟨K, hK_pos, hhi⟩ := tendsto_verySparse_upper_bound_le_six hk2 hk6 hp_lo hp_hi
  exact ⟨c, K, hc_pos, hK_pos, tendsto_probReal_inter_one hlo hhi⟩

end MainTheorems

end Papers.arxiv_2210_02301
