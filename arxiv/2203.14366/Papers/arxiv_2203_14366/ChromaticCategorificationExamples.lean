module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himadri Shekhar Chakraborty, Tsuyoshi
   Miezaki, Chong Zheng, "Weighted Tutte-Grothendieck polynomials of graphs", arXiv:2203.14366,
   https://arxiv.org/abs/2203.14366, DOI: https://doi.org/10.1007/s00373-023-02702-3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14366.ChromaticCategorificationHomology
import Mathlib.Tactic.FinCases

/-!
# Chromatic Categorification Counterexamples and Example 7.1

Companion examples and discrepancy witnesses for Section 7.1 of `arXiv:2203.14366` under standard
Lean axioms, continuing `Papers/arxiv-2203.14366/ChromaticCategorificationHomology.lean`:
1. Formalization Note #4 counterexamples (`d = 0` on `deg0BridgeGraph`, `d = 2` on
   `doubleTriangleGraph`) refuting the literal sign `(-1)^(i+1)` and missing `q = λ - 1`
   substitution in `\label{Thm:ChromaticCate}`.
2. Example 7.1 (`ex71Graph`): full weighted `q`-dimension computation for general linear weights,
   record of the minor `(1 + q)^4` exponent typo at `i = 4`, and harmonic specialization.
-/

public section

namespace Papers.arxiv_2203_14366

open Finset Johnson
open scoped Graph

/-! ### 1. Source discrepancy #4 counterexamples (`d = 0` and `d = 2`) -/
section ChromaticCategorificationCounterexamples

private lemma poly_ne_of_eval_two {p q : Polynomial ℝ} (hp : p.eval 2 ≠ q.eval 2) : p ≠ q :=
  fun h ↦ hp (congrArg _ h)

/-- Single-bridge 2-vertex, 1-edge graph for the `d = 0` source discrepancy #4 counterexamples. -/
def deg0BridgeGraph : Graph Bool Unit := Graph.banana false true {()}
@[simp] theorem vertexSet_deg0BridgeGraph : V(deg0BridgeGraph) = {false, true} := by
  simp [deg0BridgeGraph]
@[simp] theorem edgeSet_deg0BridgeGraph : E(deg0BridgeGraph) = {()} := by simp [deg0BridgeGraph]

/-- Canonical bijective edge labeling `↥E(deg0BridgeGraph) ≃ Unit`. -/
def deg0BridgeLabel : ↥E(deg0BridgeGraph) ≃ Unit :=
  ⟨fun e ↦ e.1, fun u ↦ ⟨u, by cases u; simp⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma deg0Bridge_chromCochainFQDim (q : ℕ) :
    chromCochainFQDim deg0BridgeGraph deg0BridgeLabel (constOne Unit) q =
      if q = 0 then (1 + Polynomial.X) ^ 2 else if q = 1 then 1 + Polynomial.X else 0 := by
  classical
  let _ := Fintype.ofFinite ↥E(deg0BridgeGraph)
  rw [chromCochainFQDim_eq_sum, show (univ : Finset ↥E(deg0BridgeGraph)) = {⟨(), by simp⟩} by
    ext ⟨e, _⟩; cases e; simp]
  rcases q with _ | _ | q
  · rw [powersetCard_zero, sum_singleton, show (chromSubgraph deg0BridgeGraph ∅).componentCount = 2
      by rw [chromSubgraph_def, Finset.coe_empty, Set.image_empty,
        show deg0BridgeGraph.restrict (∅ : Set Unit) = Graph.noEdge {false, true} Unit by
          ext <;> simp, Graph.componentCount_noEdge, Set.ncard_pair Bool.false_ne_true]]; simp
  · rw [show ({⟨(), by simp⟩} : Finset ↥E(deg0BridgeGraph)).powersetCard 1 = {{⟨(), by simp⟩}} by
        ext S; simp [mem_powersetCard, subset_singleton_iff]; aesop,
      sum_singleton, show (chromSubgraph deg0BridgeGraph {⟨(), by simp⟩}).componentCount = 1 by
        rw [show chromSubgraph deg0BridgeGraph {⟨(), by simp⟩} = deg0BridgeGraph by
          ext x y e <;> simp [chromSubgraph_isLink], deg0BridgeGraph,
          Graph.componentCount_banana (Set.singleton_nonempty ())]]
    simp
  · rw [powersetCard_eq_empty.mpr (by simp), sum_empty]; simp

/-- **Source discrepancy #4 (`d = 0`, polynomial form)**: refutes literal
`\label{Thm:ChromaticCate}` on `deg0BridgeGraph` with `constOne Unit ∈ harmonicSpace Unit 0`. -/
theorem chromaticCate_counterexample_deg0 :
    constOne Unit ∈ harmonicSpace Unit 0 ∧
      weightedChromaticPoly (constOne Unit) deg0BridgeGraph (⇑deg0BridgeLabel) =
        Polynomial.X ^ 2 - Polynomial.X ∧
      (∑ q ∈ range (E(deg0BridgeGraph).ncard + 1), (-1 : Polynomial ℝ) ^ (q + 1) *
          chromCochainFQDim deg0BridgeGraph deg0BridgeLabel (constOne Unit) q) =
        -Polynomial.X ^ 2 - Polynomial.X ∧
      (∑ q ∈ range (E(deg0BridgeGraph).ncard + 1), (-1 : Polynomial ℝ) ^ (q + 1) *
          (chromCochainFQDim deg0BridgeGraph deg0BridgeLabel (constOne Unit) q).comp
            (Polynomial.X - 1)) = -Polynomial.X ^ 2 + Polynomial.X ∧
      weightedChromaticPoly (constOne Unit) deg0BridgeGraph (⇑deg0BridgeLabel) ≠
        ∑ q ∈ range (E(deg0BridgeGraph).ncard + 1), (-1 : Polynomial ℝ) ^ (q + 1) *
          chromCochainFQDim deg0BridgeGraph deg0BridgeLabel (constOne Unit) q ∧
      weightedChromaticPoly (constOne Unit) deg0BridgeGraph (⇑deg0BridgeLabel) ≠
        ∑ q ∈ range (E(deg0BridgeGraph).ncard + 1), (-1 : Polynomial ℝ) ^ (q + 1) *
          (chromCochainFQDim deg0BridgeGraph deg0BridgeLabel (constOne Unit) q).comp
            (Polynomial.X - 1) := by
  have hnc : E(deg0BridgeGraph).ncard = 1 := by simp
  have hpoly : weightedChromaticPoly (constOne Unit) deg0BridgeGraph (⇑deg0BridgeLabel) =
      Polynomial.X ^ 2 - Polynomial.X := by
    have hdel : (deg0BridgeGraph.deleteEdges {()}).chromaticPolynomial = Polynomial.X ^ 2 := by
      rw [Graph.chromaticPolynomial_of_edgeSet_eq_empty (by simp), Graph.vertexSet_deleteEdges]
      simp [Set.ncard_pair Bool.false_ne_true]
    have hb : (deg0BridgeGraph.deleteEdges {()}).chromaticPolynomial =
        Polynomial.X * (deg0BridgeGraph.contractEdges {()}).chromaticPolynomial :=
      (Graph.isBridge_banana_singleton Bool.false_ne_true
        ()).chromaticPolynomial_deleteEdges_eq_X_mul_contractEdges
    have hc : (deg0BridgeGraph.contractEdges {()}).chromaticPolynomial = Polynomial.X :=
      mul_left_cancel₀ Polynomial.X_ne_zero (by rw [← hb, hdel, sq])
    rw [weightedChromaticPoly_constOne, deg0BridgeGraph.chromaticPolynomial_delete_sub_contract
      (e := ()) (by simp), hdel, hc]; simp
  have hlit1 : (∑ q ∈ range (E(deg0BridgeGraph).ncard + 1), (-1 : Polynomial ℝ) ^ (q + 1) *
        chromCochainFQDim deg0BridgeGraph deg0BridgeLabel (constOne Unit) q) =
      -Polynomial.X ^ 2 - Polynomial.X := by
    rw [hnc, sum_range_succ, sum_range_succ, sum_range_zero]
    simp_rw [deg0Bridge_chromCochainFQDim]; norm_num; ring
  have hlit2 : (∑ q ∈ range (E(deg0BridgeGraph).ncard + 1), (-1 : Polynomial ℝ) ^ (q + 1) *
        (chromCochainFQDim deg0BridgeGraph deg0BridgeLabel (constOne Unit) q).comp
          (Polynomial.X - 1)) = -Polynomial.X ^ 2 + Polynomial.X := by
    rw [hnc, sum_range_succ, sum_range_succ, sum_range_zero]; simp_rw [deg0Bridge_chromCochainFQDim]
    simp only [↓reduceIte, one_ne_zero, pow_one, zero_add, neg_mul, one_mul,
      Polynomial.pow_comp, Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]; ring
  exact ⟨constOne_mem_harmonicSpace, hpoly, hlit1, hlit2,
    poly_ne_of_eval_two (by rw [hpoly, hlit1]; norm_num),
    poly_ne_of_eval_two (by rw [hpoly, hlit2]; norm_num)⟩

/-- **Source discrepancy #4 (`d = 0`, invariant form)**: refutes literal `\label{Thm:ChromaticCate}`
on `deg0BridgeGraph` with `constOne Unit ∈ harmonicSpace Unit 0`. -/
theorem chromaticCate_counterexample_inv_deg0 :
    constOne Unit ∈ harmonicSpace Unit 0 ∧
      weightedChromaticInv (constOne Unit) deg0BridgeGraph = Polynomial.X ^ 2 - Polynomial.X ∧
      weightedChromaticInv (constOne Unit) deg0BridgeGraph ≠
        ∑ᶠ s : ↥E(deg0BridgeGraph) ≃ Unit, ∑ q ∈ range (E(deg0BridgeGraph).ncard + 1),
          (-1 : Polynomial ℝ) ^ (q + 1) * chromCochainFQDim deg0BridgeGraph s (constOne Unit) q ∧
      weightedChromaticInv (constOne Unit) deg0BridgeGraph ≠
        ∑ᶠ s : ↥E(deg0BridgeGraph) ≃ Unit, ∑ q ∈ range (E(deg0BridgeGraph).ncard + 1),
          (-1 : Polynomial ℝ) ^ (q + 1) *
            (chromCochainFQDim deg0BridgeGraph s (constOne Unit) q).comp (Polynomial.X - 1) := by
  let _ : Unique (↥E(deg0BridgeGraph) ≃ Unit) := ⟨⟨deg0BridgeLabel⟩, fun s ↦ by ext e⟩
  let _ := Fintype.ofSubsingleton deg0BridgeLabel
  obtain ⟨hf, hpoly, _, _, hne1, hne2⟩ := chromaticCate_counterexample_deg0
  have hinv : weightedChromaticInv (constOne Unit) deg0BridgeGraph =
      Polynomial.X ^ 2 - Polynomial.X := by
    rw [weightedChromaticInv_def, finsum_eq_sum_of_fintype, Fintype.sum_unique]; exact hpoly
  refine ⟨hf, hinv, fun h ↦ hne1 ?_, fun h ↦ hne2 ?_⟩ <;>
    · rw [finsum_eq_sum_of_fintype, Fintype.sum_unique] at h
      exact hpoly.trans (hinv.symm.trans h)

private lemma chromCochainFQDim_univ4 {V : Type*} [Finite V]
    (G : Graph V (Fin 4)) (hE : E(G) = Set.univ) (s : ↥E(G) ≃ Fin 4)
    (hs : ∀ e, s e = e.1) {d : ℕ} (f : Space (Fin 4) d) (q : ℕ) :
    chromCochainFQDim G s f q = ∑ S ∈ (univ : Finset (Fin 4)).powersetCard q,
      Polynomial.C (upwardExt f S) *
        (1 + Polynomial.X) ^ (G.restrict (S : Set (Fin 4))).componentCount := by
  classical
  let _ := Fintype.ofFinite ↥E(G); rw [chromCochainFQDim_eq_sum]
  refine sum_bij (fun S _ ↦ S.image Subtype.val)
    (fun S hS ↦ mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_image_of_injective _ Subtype.coe_injective, (mem_powersetCard.mp hS).2]⟩)
    (fun _ _ _ _ h ↦ by ext ⟨e, he⟩; simpa [he] using congrArg (e ∈ ·) h)
    (fun S hS ↦ ⟨S.image fun i ↦ ⟨i, hE ▸ Set.mem_univ i⟩, mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_image_of_injective _ (fun _ _ h ↦ congrArg Subtype.val h),
        (mem_powersetCard.mp hS).2]⟩, by ext i; simp⟩) fun S _ ↦ ?_
  rw [show labelImage (⇑s) ((↑) '' (S : Set ↥E(G))) = S.image Subtype.val by ext i; simp [hs],
    show chromSubgraph G S = G.restrict ((S.image Subtype.val : Finset (Fin 4)) : Set (Fin 4)) by
      rw [chromSubgraph_def]; congr 1; ext i; simp]

private def graphFin4 (n : ℕ) (p : Fin 4 → Fin n × Fin n) : Graph (Fin n) (Fin 4) where
  vertexSet := Set.univ; edgeSet := Set.univ
  IsLink e x y := (x = (p e).1 ∧ y = (p e).2) ∨ (x = (p e).2 ∧ y = (p e).1)
  isLink_symm _ _ := ⟨fun {_ _} h ↦ h.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) fun h ↦ Or.inl ⟨h.2, h.1⟩⟩
  eq_or_eq_of_isLink_of_isLink {e _ _ _ _} h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]; exact ⟨(p e).1, (p e).2, Or.inl ⟨rfl, rfl⟩⟩
  left_mem_of_isLink _ x _ _ := Set.mem_univ x

private lemma forall_fin4_iff (P : Fin 4 → Prop) : (∀ e : Fin 4, P e) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ e ↦ by fin_cases e <;> assumption⟩

private lemma isMonochromaticOn_iff_endpoints {n : ℕ} {G : Graph (Fin n) (Fin 4)}
    (p : Fin 4 → Fin n × Fin n)
    (hlink : ∀ e x y, G.IsLink e x y ↔
      (x = (p e).1 ∧ y = (p e).2) ∨ (x = (p e).2 ∧ y = (p e).1))
    (hV : V(G) = Set.univ) (S : Finset (Fin 4)) (c : V(G) → Bool) :
    G.IsMonochromaticOn (S : Set (Fin 4)) c ↔ ∀ e : Fin 4, e ∈ S →
      c ⟨(p e).1, hV ▸ Set.mem_univ _⟩ = c ⟨(p e).2, hV ▸ Set.mem_univ _⟩ := by
  rw [Graph.isMonochromaticOn_iff]
  refine ⟨fun hc e he ↦ hc he ((hlink e _ _).mpr (Or.inl ⟨rfl, rfl⟩)),
    fun hc e ⟨x, _⟩ ⟨y, _⟩ he hl ↦ ?_⟩
  rcases (hlink e x y).mp hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hc e he; exact (hc e he).symm]

private def dtPairs : Fin 4 → Fin 3 × Fin 3
  | 0 | 1 => (0, 1) | 2 => (1, 2) | 3 => (0, 2)

/-- Loopless 3-vertex, 4-edge multigraph with doubled edge `{0, 1}` for `d = 2` counterexample. -/
def doubleTriangleGraph : Graph (Fin 3) (Fin 4) := graphFin4 3 dtPairs
@[simp] theorem vertexSet_doubleTriangleGraph : V(doubleTriangleGraph) = Set.univ := by rfl
@[simp] theorem edgeSet_doubleTriangleGraph : E(doubleTriangleGraph) = Set.univ := by rfl
@[simp] theorem doubleTriangleGraph_isLink (e : Fin 4) (x y : Fin 3) :
    doubleTriangleGraph.IsLink e x y ↔ match e with
      | 0 | 1 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
      | 2 => (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
      | 3 => (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) := by fin_cases e <;> rfl

/-- Canonical edge labeling `↥E(doubleTriangleGraph) ≃ Fin 4`. -/
def doubleTriangleLabel : ↥E(doubleTriangleGraph) ≃ Fin 4 :=
  ⟨fun e ↦ e.1, fun i ↦ ⟨i, Set.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] theorem doubleTriangleLabel_apply (e : ↥E(doubleTriangleGraph)) :
    doubleTriangleLabel e = e.1 := by rfl

/-- Explicit nonzero degree-2 harmonic witness in `harmonicSpace (Fin 4) 2`. -/
noncomputable def harmTwoFin4 : Space (Fin 4) 2 :=
  WithLp.toLp 2 fun Z ↦
    ((if (0 : Fin 4) ∈ Z.1 then (1 : ℝ) else 0) - (if (3 : Fin 4) ∈ Z.1 then 1 else 0)) *
      ((if (1 : Fin 4) ∈ Z.1 then (1 : ℝ) else 0) - (if (2 : Fin 4) ∈ Z.1 then 1 else 0))
@[simp] theorem harmTwoFin4_apply (Z : Slice (Fin 4) 2) : harmTwoFin4 Z =
    ((if (0 : Fin 4) ∈ Z.1 then (1 : ℝ) else 0) - (if (3 : Fin 4) ∈ Z.1 then 1 else 0)) *
      ((if (1 : Fin 4) ∈ Z.1 then (1 : ℝ) else 0) - (if (2 : Fin 4) ∈ Z.1 then 1 else 0)) := by rfl

theorem harmTwoFin4_mem_harmonicSpace : harmTwoFin4 ∈ harmonicSpace (Fin 4) 2 := by
  rw [mem_harmonicSpace_succ_iff]; ext Y; rw [diffOp_apply]
  simp only [WithLp.ofLp_zero, Pi.zero_apply]
  rcases card_eq_one.mp Y.2 with ⟨v, hv⟩; rw [hv, ← sum_filter]
  have hbij : (∑ Z ∈ univ.filter (fun Z : Slice (Fin 4) 2 ↦ ({v} : Finset (Fin 4)) ⊆ Z.1),
      harmTwoFin4 Z) = ∑ w ∈ univ.erase v,
        ((if (0 : Fin 4) ∈ ({v, w} : Finset (Fin 4)) then (1 : ℝ) else 0) -
          (if (3 : Fin 4) ∈ ({v, w} : Finset (Fin 4)) then 1 else 0)) *
        ((if (1 : Fin 4) ∈ ({v, w} : Finset (Fin 4)) then (1 : ℝ) else 0) -
          (if (2 : Fin 4) ∈ ({v, w} : Finset (Fin 4)) then 1 else 0)) :=
    (sum_bij (fun w hw ↦ ⟨{v, w}, card_pair (ne_of_mem_erase hw).symm⟩) (fun _ _ ↦ by simp)
      (fun w₁ hw₁ w₂ _ heq ↦ mem_singleton.mp ((mem_insert.mp (by
        have h : ({v, w₁} : Finset (Fin 4)) = {v, w₂} := Subtype.ext_iff.mp heq
        have hw : w₁ ∈ ({v, w₁} : Finset (Fin 4)) := by simp
        rwa [h] at hw)).resolve_left (ne_of_mem_erase hw₁)))
      (fun Z hZ ↦ by
        simp only [mem_filter, mem_univ, true_and, singleton_subset_iff] at hZ
        rcases card_eq_one.mp (by rw [card_erase_of_mem hZ, Z.2] : #(Z.1.erase v) = 1) with ⟨w, hw⟩
        exact ⟨w, mem_erase.mpr ⟨ne_of_mem_erase (hw ▸ mem_singleton_self w), mem_univ w⟩,
          Subtype.ext <| by change insert v {w} = Z.1; rw [← hw, insert_erase hZ]⟩)
      fun _ _ ↦ rfl).symm
  rw [hbij, sum_erase_eq_sub (mem_univ v), Fin.sum_univ_four]; fin_cases v <;> norm_num

private lemma upwardExt_harmTwoFin4_eq_zero_of_card_ne_two {S : Finset (Fin 4)}
    (hS : #S ≠ 2) : upwardExt harmTwoFin4 S = 0 := by
  rcases lt_trichotomy #S 2 with hlt | heq | hgt
  · exact upwardExt_eq_zero_of_card_lt hlt
  · exact absurd heq hS
  · by_cases h4 : #S = 4
    · rw [eq_univ_of_card S (by simpa using h4), upwardExt_def]
      simpa using sum_slice_eq_zero_of_mem_harmonicSpace (by decide) harmTwoFin4_mem_harmonicSpace
    · exact upwardExt_eq_zero_of_card_add_gt harmTwoFin4_mem_harmonicSpace (by simp; omega)

private def monoDT (S : Finset (Fin 4)) (v : Bool × Bool × Bool) : Bool :=
  (!decide ((0 : Fin 4) ∈ S) || (v.1 == v.2.1)) &&
    (!decide ((1 : Fin 4) ∈ S) || (v.1 == v.2.1)) &&
    (!decide ((2 : Fin 4) ∈ S) || (v.2.1 == v.2.2)) &&
    (!decide ((3 : Fin 4) ∈ S) || (v.1 == v.2.2))

private lemma componentCount_restrict_of_boolCard {α β κ : Type*} {G : Graph α β} [Finite V(G)]
    [Fintype κ] {A : Set β} {p : κ → Bool} {k : ℕ}
    (e : {c : V(G) → Bool // G.IsMonochromaticOn A c} ≃ {v : κ // p v = true})
    (hp : #(univ.filter fun v ↦ p v = true) = 2 ^ k) : (G.restrict A).componentCount = k := by
  have hcard := G.natCard_isMonochromaticOn A Bool
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.card_eq_fintype_card, Fintype.card_bool, hp] at hcard
  exact (Nat.pow_right_injective (by decide : 2 ≤ 2) hcard).symm

private lemma componentCount_doubleTriangleGraph_pair {S : Finset (Fin 4)} (hS : #S = 2) :
    (doubleTriangleGraph.restrict (S : Set (Fin 4))).componentCount =
      if S = {0, 1} then 2 else 1 := by
  let eqv : {c : V(doubleTriangleGraph) → Bool //
      doubleTriangleGraph.IsMonochromaticOn (S : Set (Fin 4)) c} ≃
      {v : Bool × Bool × Bool // monoDT S v = true} :=
    Equiv.subtypeEquiv
      ⟨fun c ↦ (c ⟨0, Set.mem_univ _⟩, c ⟨1, Set.mem_univ _⟩, c ⟨2, Set.mem_univ _⟩),
        fun v x ↦ match x.1 with | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2,
        fun c ↦ funext fun ⟨x, _⟩ ↦ by fin_cases x <;> rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
      (fun c ↦ by
        rw [isMonochromaticOn_iff_endpoints dtPairs (fun _ _ _ ↦ Iff.rfl) rfl, forall_fin4_iff]
        simp only [dtPairs, monoDT, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, beq_iff_eq, and_assoc, ← imp_iff_not_or, Equiv.coe_fn_mk])
  refine componentCount_restrict_of_boolCard eqv ?_
  have hsub : S ∈ (univ : Finset (Fin 4)).powersetCard 2 := mem_powersetCard.mpr ⟨subset_univ _, hS⟩
  rw [show (univ : Finset (Fin 4)).powersetCard 2 =
    {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} by decide] at hsub
  simp only [mem_insert, mem_singleton] at hsub
  rcases hsub with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Source discrepancy #4 (`d = 2`, polynomial form)**: refutes literal
`\label{Thm:ChromaticCate}` for `harmTwoFin4 ∈ harmonicSpace (Fin 4) 2` on
`doubleTriangleGraph`. -/
theorem chromaticCate_counterexample_deg2 :
    harmTwoFin4 ∈ harmonicSpace (Fin 4) 2 ∧
      weightedChromaticPoly harmTwoFin4 doubleTriangleGraph (⇑doubleTriangleLabel) =
        Polynomial.X ^ 2 - Polynomial.X ∧
      (∑ q ∈ range (E(doubleTriangleGraph).ncard + 1), (-1 : Polynomial ℝ) ^ (q + 1) *
          chromCochainFQDim doubleTriangleGraph doubleTriangleLabel harmTwoFin4 q) =
        -(Polynomial.X ^ 2 + Polynomial.X) ∧
      (∑ q ∈ range (E(doubleTriangleGraph).ncard + 1), (-1 : Polynomial ℝ) ^ (q + 1) *
          (chromCochainFQDim doubleTriangleGraph doubleTriangleLabel harmTwoFin4 q).comp
            (Polynomial.X - 1)) = -(Polynomial.X ^ 2 - Polynomial.X) ∧
      weightedChromaticPoly harmTwoFin4 doubleTriangleGraph (⇑doubleTriangleLabel) ≠
        ∑ q ∈ range (E(doubleTriangleGraph).ncard + 1), (-1 : Polynomial ℝ) ^ (q + 1) *
          chromCochainFQDim doubleTriangleGraph doubleTriangleLabel harmTwoFin4 q ∧
      weightedChromaticPoly harmTwoFin4 doubleTriangleGraph (⇑doubleTriangleLabel) ≠
        ∑ q ∈ range (E(doubleTriangleGraph).ncard + 1), (-1 : Polynomial ℝ) ^ (q + 1) *
          (chromCochainFQDim doubleTriangleGraph doubleTriangleLabel harmTwoFin4 q).comp
            (Polynomial.X - 1) := by
  have hnc : E(doubleTriangleGraph).ncard = 4 := by simp
  have hfq (q : ℕ) : chromCochainFQDim doubleTriangleGraph doubleTriangleLabel harmTwoFin4 q =
      if q = 2 then (1 + Polynomial.X) ^ 2 - (1 + Polynomial.X) else 0 := by
    rw [chromCochainFQDim_univ4 doubleTriangleGraph edgeSet_doubleTriangleGraph
      doubleTriangleLabel (fun _ ↦ rfl)]
    split_ifs with hq2
    · subst hq2
      have hterm : ∀ S ∈ (univ : Finset (Fin 4)).powersetCard 2,
          Polynomial.C (upwardExt harmTwoFin4 S) *
            (1 + Polynomial.X) ^
              (doubleTriangleGraph.restrict (S : Set (Fin 4))).componentCount =
          Polynomial.C (((if (0 : Fin 4) ∈ S then (1 : ℝ) else 0) -
              (if (3 : Fin 4) ∈ S then 1 else 0)) *
            ((if (1 : Fin 4) ∈ S then (1 : ℝ) else 0) -
              (if (2 : Fin 4) ∈ S then 1 else 0))) *
            (1 + Polynomial.X) ^ (if S = {0, 1} then 2 else 1) := fun S hS ↦ by
        rw [upwardExt_slice_self harmTwoFin4 ⟨S, (mem_powersetCard.mp hS).2⟩, harmTwoFin4_apply,
          componentCount_doubleTriangleGraph_pair (mem_powersetCard.mp hS).2]
      rw [sum_congr rfl hterm, show (univ : Finset (Fin 4)).powersetCard 2 =
        {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} by decide]
      repeat rw [sum_insert (by decide)]
      rw [sum_singleton]
      simp (config := { decide := true }) only [↓reduceIte, sub_zero, zero_sub, sub_self,
        mul_zero, zero_mul, mul_one, one_mul, neg_mul, map_neg, map_one, map_zero]
      ring
    · exact sum_eq_zero fun S hS ↦ by
        rw [upwardExt_harmTwoFin4_eq_zero_of_card_ne_two
          (by rw [(mem_powersetCard.mp hS).2]; exact hq2), map_zero, zero_mul]
  have hlit1 : (∑ q ∈ range (E(doubleTriangleGraph).ncard + 1), (-1 : Polynomial ℝ) ^ (q + 1) *
        chromCochainFQDim doubleTriangleGraph doubleTriangleLabel harmTwoFin4 q) =
      -(Polynomial.X ^ 2 + Polynomial.X) := by
    rw [hnc, sum_eq_single 2 (fun q _ hq ↦ by simp [hfq q, hq]) (by simp), hfq]; norm_num; ring
  have hsumc : (∑ q ∈ range (E(doubleTriangleGraph).ncard + 1), (-1 : Polynomial ℝ) ^ q *
        (chromCochainFQDim doubleTriangleGraph doubleTriangleLabel harmTwoFin4 q).comp
          (Polynomial.X - 1)) = Polynomial.X ^ 2 - Polynomial.X := by
    rw [hnc, sum_eq_single 2 (fun q _ hq ↦ by simp [hfq q, hq]) (by simp), hfq]
    simp only [↓reduceIte, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.add_comp,
      Polynomial.one_comp, Polynomial.X_comp]; ring
  have hlit2 : (∑ q ∈ range (E(doubleTriangleGraph).ncard + 1), (-1 : Polynomial ℝ) ^ (q + 1) *
        (chromCochainFQDim doubleTriangleGraph doubleTriangleLabel harmTwoFin4 q).comp
          (Polynomial.X - 1)) = -(Polynomial.X ^ 2 - Polynomial.X) := by
    rw [← hsumc, ← sum_neg_distrib]; exact sum_congr rfl fun q _ ↦ by rw [pow_succ]; ring
  have hpoly : weightedChromaticPoly harmTwoFin4 doubleTriangleGraph (⇑doubleTriangleLabel) =
      Polynomial.X ^ 2 - Polynomial.X := by
    rw [weightedChromaticPoly_eq_chromCochainFQDim harmTwoFin4_mem_harmonicSpace
      doubleTriangleGraph doubleTriangleLabel, hsumc]; norm_num
  exact ⟨harmTwoFin4_mem_harmonicSpace, hpoly, hlit1, hlit2,
    poly_ne_of_eval_two (by rw [hpoly, hlit1]; norm_num),
    poly_ne_of_eval_two (by rw [hpoly, hlit2]; norm_num)⟩

end ChromaticCategorificationCounterexamples

/-! ### 2. Example 7.1 -/
section Example71

private def ex71Pairs : Fin 4 → Fin 4 × Fin 4
  | 0 => (0, 2) | 1 => (0, 1) | 2 => (1, 2) | 3 => (1, 3)

/-- Four-vertex, four-edge graph of Example 7.1 (Figure 3): triangle `{0, 1, 2}` with
`0 : {0, 2}` (`a₁`), `1 : {0, 1}` (`a₂`), `2 : {1, 2}` (`a₃`), and pendant `3 : {1, 3}` (`a₄`). -/
def ex71Graph : Graph (Fin 4) (Fin 4) := graphFin4 4 ex71Pairs
@[simp] theorem vertexSet_ex71Graph : V(ex71Graph) = Set.univ := by rfl
@[simp] theorem edgeSet_ex71Graph : E(ex71Graph) = Set.univ := by rfl
@[simp] theorem ex71Graph_isLink (e x y : Fin 4) : ex71Graph.IsLink e x y ↔ match e with
    | 0 => (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) | 1 => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
    | 2 => (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) | 3 => (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) := by
  fin_cases e <;> rfl

/-- Canonical edge labeling `↥E(ex71Graph) ≃ Fin 4`. -/
def ex71Label : ↥E(ex71Graph) ≃ Fin 4 :=
  ⟨fun e ↦ e.1, fun i ↦ ⟨i, Set.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] theorem ex71Label_apply (e : ↥E(ex71Graph)) : ex71Label e = e.1 := by rfl

private def monoEx71 (S : Finset (Fin 4)) (v : Bool × Bool × Bool × Bool) : Bool :=
  (!decide ((0 : Fin 4) ∈ S) || (v.1 == v.2.2.1)) &&
    (!decide ((1 : Fin 4) ∈ S) || (v.1 == v.2.1)) &&
    (!decide ((2 : Fin 4) ∈ S) || (v.2.1 == v.2.2.1)) &&
    (!decide ((3 : Fin 4) ∈ S) || (v.2.1 == v.2.2.2))

private lemma componentCount_restrict_ex71Graph (S : Finset (Fin 4)) :
    (ex71Graph.restrict (S : Set (Fin 4))).componentCount =
      if S = univ then 1 else if S = {0, 1, 2} then 2 else 4 - #S := by
  let eqv : {c : V(ex71Graph) → Bool // ex71Graph.IsMonochromaticOn (S : Set (Fin 4)) c} ≃
      {v : Bool × Bool × Bool × Bool // monoEx71 S v = true} :=
    Equiv.subtypeEquiv
      ⟨fun c ↦ (c ⟨0, Set.mem_univ _⟩, c ⟨1, Set.mem_univ _⟩,
          c ⟨2, Set.mem_univ _⟩, c ⟨3, Set.mem_univ _⟩),
        fun v x ↦ match x.1 with | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2.1 | 3 => v.2.2.2,
        fun c ↦ funext fun ⟨x, _⟩ ↦ by fin_cases x <;> rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩
      (fun c ↦ by
        rw [isMonochromaticOn_iff_endpoints ex71Pairs (fun _ _ _ ↦ Iff.rfl) rfl, forall_fin4_iff]
        simp only [ex71Pairs, monoEx71, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, beq_iff_eq, and_assoc, ← imp_iff_not_or, Equiv.coe_fn_mk])
  refine componentCount_restrict_of_boolCard eqv ?_
  let bFin : Bool × Bool × Bool × Bool → Finset (Fin 4) := fun b ↦ (if b.1 then {0} else ∅) ∪
    (if b.2.1 then {1} else ∅) ∪ (if b.2.2.1 then {2} else ∅) ∪ (if b.2.2.2 then {3} else ∅)
  rw [← (by ext x; fin_cases x <;> (simp [bFin]; split_ifs <;> simp_all) :
    bFin (decide ((0 : Fin 4) ∈ S), decide ((1 : Fin 4) ∈ S),
      decide ((2 : Fin 4) ∈ S), decide ((3 : Fin 4) ∈ S)) = S)]
  generalize decide ((0 : Fin 4) ∈ S) = b0; generalize decide ((1 : Fin 4) ∈ S) = b1
  generalize decide ((2 : Fin 4) ∈ S) = b2; generalize decide ((3 : Fin 4) ∈ S) = b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private lemma chromCochainFQDim_ex71Graph_eq_sum_powerset (a₁ a₂ a₃ a₄ : ℝ) (q : ℕ) :
    chromCochainFQDim ex71Graph ex71Label (linWeightFin4 a₁ a₂ a₃ a₄) q =
      ∑ S ∈ (univ : Finset (Fin 4)).powersetCard q,
        Polynomial.C (∑ i ∈ S, ![a₁, a₂, a₃, a₄] i) *
          (1 + Polynomial.X) ^ (if S = univ then 1 else if S = {0, 1, 2} then 2 else 4 - #S) := by
  rw [chromCochainFQDim_univ4 ex71Graph edgeSet_ex71Graph ex71Label (fun _ ↦ rfl)]
  exact sum_congr rfl fun S _ ↦ by rw [upwardExt_linWeightFin4, componentCount_restrict_ex71Graph]

/-- Example 7.1 computation for general `linWeightFin4 a₁ a₂ a₃ a₄`. -/
theorem chromCochainFQDim_ex71Graph_all (a₁ a₂ a₃ a₄ : ℝ) :
    chromCochainFQDim ex71Graph ex71Label (linWeightFin4 a₁ a₂ a₃ a₄) 0 = 0 ∧
      chromCochainFQDim ex71Graph ex71Label (linWeightFin4 a₁ a₂ a₃ a₄) 1 =
        Polynomial.C (a₁ + a₂ + a₃ + a₄) * (1 + Polynomial.X) ^ 3 ∧
      chromCochainFQDim ex71Graph ex71Label (linWeightFin4 a₁ a₂ a₃ a₄) 2 =
        Polynomial.C (3 * (a₁ + a₂ + a₃ + a₄)) * (1 + Polynomial.X) ^ 2 ∧
      chromCochainFQDim ex71Graph ex71Label (linWeightFin4 a₁ a₂ a₃ a₄) 3 =
        Polynomial.C (a₁ + a₂ + a₃) * (1 + Polynomial.X) ^ 2 +
          Polynomial.C (2 * (a₁ + a₂ + a₃) + 3 * a₄) * (1 + Polynomial.X) ∧
      chromCochainFQDim ex71Graph ex71Label (linWeightFin4 a₁ a₂ a₃ a₄) 4 =
        Polynomial.C (a₁ + a₂ + a₃ + a₄) * (1 + Polynomial.X) := by
  simp_rw [chromCochainFQDim_ex71Graph_eq_sum_powerset]; refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [show (univ : Finset (Fin 4)).powersetCard 1 = {{0}, {1}, {2}, {3}} by decide]
    repeat rw [sum_insert (by decide)]
    rw [sum_singleton]; simp (config := { decide := true }) [map_add]; ring
  · rw [show (univ : Finset (Fin 4)).powersetCard 2 =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} by decide]
    repeat rw [sum_insert (by decide)]
    rw [sum_singleton]; simp (config := { decide := true }) [map_add, map_mul, map_ofNat]; ring
  · rw [show (univ : Finset (Fin 4)).powersetCard 3 =
      {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} by decide]
    repeat rw [sum_insert (by decide)]
    rw [sum_singleton]; simp (config := { decide := true }) [map_add, map_mul, map_ofNat]; ring
  · rw [show (univ : Finset (Fin 4)).powersetCard 4 = {univ} by decide, sum_singleton]
    simp [Fin.sum_univ_four, add_assoc]

/-- Records the minor `(1 + q)^4` exponent typo in Example 7.1. -/
theorem chromCochainFQDim_ex71Graph_four_ne_pow_four {a₁ a₂ a₃ a₄ : ℝ}
    (hne : a₁ + a₂ + a₃ + a₄ ≠ 0) :
    chromCochainFQDim ex71Graph ex71Label (linWeightFin4 a₁ a₂ a₃ a₄) 4 ≠
      Polynomial.C (a₁ + a₂ + a₃ + a₄) * (1 + Polynomial.X) ^ 4 := by
  rw [(chromCochainFQDim_ex71Graph_all a₁ a₂ a₃ a₄).2.2.2.2]
  intro h; have he := congrArg (Polynomial.eval (1 : ℝ)) h
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X] at he; norm_num at he; exact hne he

/-- Harmonic specialization of Example 7.1. -/
theorem chromWeightedEulerChar_ex71Graph_harmonic {a₁ a₂ a₃ a₄ : ℝ}
    (hf : linWeightFin4 a₁ a₂ a₃ a₄ ∈ harmonicSpace (Fin 4) 1) :
    chromCochainFQDim ex71Graph ex71Label (linWeightFin4 a₁ a₂ a₃ a₄) 0 = 0 ∧
      chromCochainFQDim ex71Graph ex71Label (linWeightFin4 a₁ a₂ a₃ a₄) 1 = 0 ∧
      chromCochainFQDim ex71Graph ex71Label (linWeightFin4 a₁ a₂ a₃ a₄) 2 = 0 ∧
      chromCochainFQDim ex71Graph ex71Label (linWeightFin4 a₁ a₂ a₃ a₄) 3 =
        -Polynomial.C a₄ * (1 + Polynomial.X) ^ 2 + Polynomial.C a₄ * (1 + Polynomial.X) ∧
      chromCochainFQDim ex71Graph ex71Label (linWeightFin4 a₁ a₂ a₃ a₄) 4 = 0 ∧
      chromWeightedEulerChar ex71Graph ex71Label (linWeightFin4 a₁ a₂ a₃ a₄) =
        Polynomial.C a₄ * (1 + Polynomial.X) ^ 2 - Polynomial.C a₄ * (1 + Polynomial.X) ∧
      (chromWeightedEulerChar ex71Graph ex71Label (linWeightFin4 a₁ a₂ a₃ a₄)).comp
          (Polynomial.X - 1) =
        -weightedChromaticPoly (linWeightFin4 a₁ a₂ a₃ a₄) ex71Graph (⇑ex71Label) ∧
      weightedChromaticPoly (linWeightFin4 a₁ a₂ a₃ a₄) ex71Graph (⇑ex71Label) =
        -Polynomial.C a₄ * Polynomial.X ^ 2 + Polynomial.C a₄ * Polynomial.X := by
  have hsum : a₁ + a₂ + a₃ + a₄ = 0 := (linWeightFin4_mem_harmonicSpace_iff a₁ a₂ a₃ a₄).mp hf
  obtain ⟨h0, h1, h2, h3f, h4⟩ := chromCochainFQDim_ex71Graph_all a₁ a₂ a₃ a₄
  rw [hsum] at h1 h2 h4; simp only [mul_zero, map_zero, zero_mul] at h1 h2 h4
  rw [show a₁ + a₂ + a₃ = -a₄ by linarith, show 2 * (-a₄) + 3 * a₄ = a₄ by ring, map_neg] at h3f
  have heuler : chromWeightedEulerChar ex71Graph ex71Label (linWeightFin4 a₁ a₂ a₃ a₄) =
      Polynomial.C a₄ * (1 + Polynomial.X) ^ 2 - Polynomial.C a₄ * (1 + Polynomial.X) := by
    rw [chromWeightedEulerChar_def, show E(ex71Graph).ncard = 4 by simp, sum_range_succ,
      sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero,
      h0, h1, h2, h3f, h4]; ring
  have hcomp : (chromWeightedEulerChar ex71Graph ex71Label (linWeightFin4 a₁ a₂ a₃ a₄)).comp
        (Polynomial.X - 1) =
      -weightedChromaticPoly (linWeightFin4 a₁ a₂ a₃ a₄) ex71Graph (⇑ex71Label) := by
    rw [weightedChromaticPoly_eq_neg_one_pow_mul_chromWeightedEulerChar_comp hf ex71Graph]; simp
  refine ⟨h0, h1, h2, h3f, h4, heuler, hcomp, ?_⟩
  rw [← neg_neg (weightedChromaticPoly _ _ _), ← hcomp, heuler]
  simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]; ring

end Example71

end Papers.arxiv_2203_14366
