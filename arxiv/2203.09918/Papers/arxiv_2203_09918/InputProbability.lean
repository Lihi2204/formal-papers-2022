module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josep Fàbrega, Jaume Martí-Farré, Xavier
   Munoz, "Distance-layer structure of the De Bruijn and Kautz digraphs: analysis and
   application to deflection routing (with examples and remarks)", arXiv:2203.09918,
   https://arxiv.org/abs/2203.09918. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09918.EquivalenceClasses
public import Mathlib.Probability.UniformOn

import Mathlib.Data.Fintype.BigOperators

/-!
# Input Probabilities in De Bruijn and Kautz Networks

This module formalizes the input probability `P_in(i)` (`inputProb`) from Section 2.3 and
Section 4.2 of the paper using `ProbabilityTheory.uniformOn`, proves its equivalence to the
two-stage conditional uniform model over distinct vertex pairs, proves `Theorem p_in` via vertex
equivalence classes and Proposition `propo 2.3`, and proves invariance under alphabet bijections.

## Main declarations

- `distinctVertexPairs`, `card_distinctVertexPairs`: ordered pairs `(v, v')` of distinct vertices.
- `inputProb`, `inputProb_def`, `inputProb_nonneg`, `inputProb_zero`, `inputProb_of_diam_lt`:
  uniform probability `P_in(i)` that two uniformly chosen distinct vertices are at distance `i`.
- `inputProb_eq_sum_distLayer_card`, `inputProb_eq_avg_uniformOn`, `sum_inputProb_eq_one`:
  distance-layer sum formula, two-stage conditional uniform probability equivalence, and total
  probability sum over `1 ≤ i ≤ D`.
- `inputProb_eq_sum_classes`, `inputProb_eq_poly_classes`: `Theorem p_in` (class-representative
  formula and polynomial rational expression in `d`).
- `inputProb_eq_of_equiv`, `inputProb_eq_of_card_eq`: invariance under alphabet equivalences.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.09918`), Sections 2.3 and
4.2:
- Definition of `P_in(i)` (lines 345–347): `inputProb`, `inputProb_eq_avg_uniformOn`.
- `Theorem p_in` (lines 382–394, proof lines 1298–1306): `inputProb_eq_sum_classes`,
  `inputProb_eq_poly_classes`.

## Formalization Notes

- In `main.tex` line 393 (`Theorem p_in`), the equivalence `a_k = 1 ↔ S_{k,i}(v) ≠ ∅` holds
  unconditionally, whereas the subsequence criterion `v_{[k+1, D-(i-k)]} = v_{[i+1, D]} ∧ ...`
  additionally requires `i < D ∨ G = B(d, D) ∨ k + 1 < D` (matching `Remark rem_S_kj-seq`).
-/

@[expose] public section

namespace Papers.arxiv_2203_09918

open Finset

section InputProbDefs

/-- Finset of all ordered pairs `(v, v')` of distinct vertices in `networkDigraph kind α D`. -/
noncomputable def distinctVertexPairs (kind : NetworkKind) (α : Type*) [Fintype α] (D : ℕ) :
    Finset (NetworkVertex kind α D × NetworkVertex kind α D) := by
  classical
  exact Finset.univ.filter (fun p ↦ p.1 ≠ p.2)

lemma mem_distinctVertexPairs {kind : NetworkKind} {α : Type*} [Fintype α] {D : ℕ}
    {p : NetworkVertex kind α D × NetworkVertex kind α D} :
    p ∈ distinctVertexPairs kind α D ↔ p.1 ≠ p.2 := by
  classical
  simp [distinctVertexPairs]

/-- Exact cardinality `|V| * (|V| - 1)` of ordered pairs of distinct vertices. -/
theorem card_distinctVertexPairs (kind : NetworkKind) (α : Type*) [Fintype α] (D : ℕ) :
    (distinctVertexPairs kind α D).card =
      Fintype.card (NetworkVertex kind α D) * (Fintype.card (NetworkVertex kind α D) - 1) := by
  classical
  have hpart : distinctVertexPairs kind α D =
      Finset.univ.biUnion (fun v : NetworkVertex kind α D ↦
        (Finset.univ.erase v).map ⟨fun u ↦ (v, u), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
    ext ⟨u, v⟩
    simp only [mem_distinctVertexPairs, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map,
      Finset.mem_erase, true_and]
    constructor
    · intro hne
      exact ⟨u, v, ⟨hne.symm, trivial⟩, rfl⟩
    · rintro ⟨x, y, ⟨hyx, _⟩, hxy⟩
      have hx : x = u := congrArg Prod.fst hxy
      have hy : y = v := congrArg Prod.snd hxy
      subst hx; subst hy
      exact hyx.symm
  have hdisj : ((Finset.univ : Finset (NetworkVertex kind α D)) :
        Set (NetworkVertex kind α D)).PairwiseDisjoint
      (fun v : NetworkVertex kind α D ↦
        (Finset.univ.erase v).map ⟨fun u ↦ (v, u), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
    intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true] at hp₁ hp₂
    obtain ⟨_, _, h1⟩ := hp₁
    obtain ⟨_, _, h2⟩ := hp₂
    exact hne (congrArg Prod.fst (h1.trans h2.symm))
  rw [hpart, Finset.card_biUnion hdisj]
  simp only [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Finset.sum_const, smul_eq_mul]

/-- The input probability `P_in(i)`: the uniform probability that an ordered pair `(v, v')` of
distinct vertices in `networkDigraph kind α D` satisfies `dist v v' = i`. -/
noncomputable def inputProb (kind : NetworkKind) (α : Type*) [Fintype α] (D i : ℕ) : ℝ :=
  (@ProbabilityTheory.uniformOn (NetworkVertex kind α D × NetworkVertex kind α D) ⊤
    (distinctVertexPairs kind α D : Set (NetworkVertex kind α D × NetworkVertex kind α D))
    { p | (networkDigraph kind α D).dist p.1 p.2 = i }).toReal

lemma inputProb_def (kind : NetworkKind) (α : Type*) [Fintype α] (D i : ℕ) :
    inputProb kind α D i =
      (@ProbabilityTheory.uniformOn (NetworkVertex kind α D × NetworkVertex kind α D) ⊤
        (distinctVertexPairs kind α D : Set (NetworkVertex kind α D × NetworkVertex kind α D))
        { p | (networkDigraph kind α D).dist p.1 p.2 = i }).toReal :=
  rfl

lemma inputProb_nonneg (kind : NetworkKind) (α : Type*) [Fintype α] (D i : ℕ) :
    0 ≤ inputProb kind α D i :=
  ENNReal.toReal_nonneg

private lemma inputProb_eq_card_filter_div (kind : NetworkKind) (α : Type*) [Fintype α]
    (D i : ℕ) :
    inputProb kind α D i =
      (((distinctVertexPairs kind α D).filter
          (fun p ↦ (networkDigraph kind α D).dist p.1 p.2 = i)).card : ℝ) /
        ((distinctVertexPairs kind α D).card : ℝ) := by
  classical
  let m : MeasurableSpace (NetworkVertex kind α D × NetworkVertex kind α D) := ⊤
  let t : Finset (NetworkVertex kind α D × NetworkVertex kind α D) :=
    Finset.univ.filter (fun p ↦ (networkDigraph kind α D).dist p.1 p.2 = i)
  have ht_coe : (t : Set (NetworkVertex kind α D × NetworkVertex kind α D)) =
      { p | (networkDigraph kind α D).dist p.1 p.2 = i } := by
    ext p; simp [t]
  have hinter : (distinctVertexPairs kind α D ∩ t) =
      (distinctVertexPairs kind α D).filter
        (fun p ↦ (networkDigraph kind α D).dist p.1 p.2 = i) := by
    ext p; simp [t]
  rw [inputProb_def, ← ht_coe,
    @ProbabilityTheory.uniformOn_apply_finset' _ (inferInstance) m
      (distinctVertexPairs kind α D) t trivial trivial,
    hinter, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- For distinct vertices, the distance is strictly positive, so `P_in(0) = 0`. -/
@[simp]
theorem inputProb_zero (kind : NetworkKind) (α : Type*) [Fintype α] (D : ℕ) :
    inputProb kind α D 0 = 0 := by
  rw [inputProb_eq_card_filter_div]
  have hempty : (distinctVertexPairs kind α D).filter
      (fun p ↦ (networkDigraph kind α D).dist p.1 p.2 = 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp hdist
    rw [mem_distinctVertexPairs] at hp
    have hsc := isStronglyConnected_networkDigraph kind α D
    exact hp (hsc.dist_eq_zero_iff.mp hdist)
  simp [hempty]

/-- No two vertices have distance exceeding the diameter `D`, so `P_in(i) = 0` for `D < i`. -/
theorem inputProb_of_diam_lt (kind : NetworkKind) (α : Type*) [Fintype α] {D i : ℕ}
    (hi : D < i) : inputProb kind α D i = 0 := by
  rw [inputProb_eq_card_filter_div]
  have hempty : (distinctVertexPairs kind α D).filter
      (fun p ↦ (networkDigraph kind α D).dist p.1 p.2 = i) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _ hdist
    have hsc := isStronglyConnected_networkDigraph kind α D
    have hle : (networkDigraph kind α D).dist p.1 p.2 ≤ D := by
      rw [← Nat.cast_le (α := ℕ∞), hsc.natCast_dist_eq_edist]
      exact Digraph.edist_le_ediam.trans (ediam_networkDigraph_le kind α D)
    omega
  simp [hempty]

/-- For `1 ≤ i`, `P_in(i)` equals `(∑ v, |S_i^⋆(v)|) / (|V| (|V| - 1))`. -/
theorem inputProb_eq_sum_distLayer_card (kind : NetworkKind) (α : Type*) [Fintype α]
    {D i : ℕ} (hi : 1 ≤ i) :
    inputProb kind α D i =
      (∑ v : NetworkVertex kind α D, ((distLayerFinset kind D v i).card : ℝ)) /
        ((Fintype.card (NetworkVertex kind α D) : ℝ) *
          ((Fintype.card (NetworkVertex kind α D) : ℝ) - 1)) := by
  classical
  have hcard_num :
      ((distinctVertexPairs kind α D).filter
          (fun p ↦ (networkDigraph kind α D).dist p.1 p.2 = i)).card =
        ∑ v : NetworkVertex kind α D, (distLayerFinset kind D v i).card := by
    have hsc := isStronglyConnected_networkDigraph kind α D
    have hset : (distinctVertexPairs kind α D).filter
          (fun p ↦ (networkDigraph kind α D).dist p.1 p.2 = i) =
        Finset.univ.biUnion (fun v : NetworkVertex kind α D ↦
          (distLayerFinset kind D v i).map ⟨fun u ↦ (v, u), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, mem_distinctVertexPairs, Finset.mem_biUnion, Finset.mem_univ,
        Finset.mem_map, mem_distLayerFinset, hsc.mem_distLayer_iff_dist, true_and]
      constructor
      · rintro ⟨_, hdist⟩
        exact ⟨u, v, hdist, rfl⟩
      · rintro ⟨x, y, hdist, hxy⟩
        have hx : x = u := congrArg Prod.fst hxy
        have hy : y = v := congrArg Prod.snd hxy
        subst hx; subst hy
        refine ⟨fun hxy' ↦ ?_, hdist⟩
        rw [hxy', Digraph.dist_self] at hdist
        omega
    have hdisj : ((Finset.univ : Finset (NetworkVertex kind α D)) :
          Set (NetworkVertex kind α D)).PairwiseDisjoint
        (fun v : NetworkVertex kind α D ↦
          (distLayerFinset kind D v i).map ⟨fun u ↦ (v, u), fun _ _ h ↦ (Prod.mk.inj h).2⟩) := by
      intro u₁ _ u₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_map] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, h2⟩ := hp₂
      exact hne (congrArg Prod.fst h2).symm
    rw [hset, Finset.card_biUnion hdisj]
    simp only [Finset.card_map]
  rw [inputProb_eq_card_filter_div, hcard_num, card_distinctVertexPairs]
  push_cast
  rcases Nat.eq_zero_or_pos (Fintype.card (NetworkVertex kind α D)) with h0 | hpos
  · simp [h0]
  · rw [Nat.cast_sub hpos, Nat.cast_one]

/-- Two-stage conditional uniform probability equivalence: when `2 ≤ |V|` and `1 ≤ i`, `P_in(i)`
equals the uniform average over `v ∈ V` of the uniform probability on `V \ {v}` of landing in
`S_i^⋆(v)`. -/
theorem inputProb_eq_avg_uniformOn (kind : NetworkKind) (α : Type*) [Fintype α] {D i : ℕ}
    (hV : 2 ≤ Fintype.card (NetworkVertex kind α D)) (hi : 1 ≤ i) :
    inputProb kind α D i =
      ((Fintype.card (NetworkVertex kind α D) : ℝ))⁻¹ *
        ∑ v : NetworkVertex kind α D,
          (@ProbabilityTheory.uniformOn (NetworkVertex kind α D) ⊤
            (Set.univ \ {v} : Set (NetworkVertex kind α D))
            ((networkDigraph kind α D).distLayer v i)).toReal := by
  classical
  let m : MeasurableSpace (NetworkVertex kind α D) := ⊤
  have hterm : ∀ v : NetworkVertex kind α D,
      (@ProbabilityTheory.uniformOn (NetworkVertex kind α D) m
        (Set.univ \ {v} : Set (NetworkVertex kind α D))
        ((networkDigraph kind α D).distLayer v i)).toReal =
        ((distLayerFinset kind D v i).card : ℝ) /
          ((Fintype.card (NetworkVertex kind α D) : ℝ) - 1) := by
    intro v
    have hset_erase :
        ((Finset.univ.erase v : Finset (NetworkVertex kind α D)) :
          Set (NetworkVertex kind α D)) =
          (Set.univ \ {v} : Set (NetworkVertex kind α D)) := by
      ext u; simp
    have hcoe : (distLayerFinset kind D v i : Set (NetworkVertex kind α D)) =
        (networkDigraph kind α D).distLayer v i := coe_distLayerFinset v i
    have hinter : Finset.univ.erase v ∩ distLayerFinset kind D v i =
        distLayerFinset kind D v i := by
      rw [Finset.inter_eq_right]
      intro u hu
      rw [Finset.mem_erase]
      refine ⟨fun huv ↦ ?_, Finset.mem_univ _⟩
      rw [mem_distLayerFinset, (isStronglyConnected_networkDigraph kind α D).mem_distLayer_iff_dist,
        huv, Digraph.dist_self] at hu
      omega
    rw [← hset_erase, ← hcoe, @ProbabilityTheory.uniformOn_apply_finset' _ (inferInstance) m
      (Finset.univ.erase v) (distLayerFinset kind D v i) trivial trivial,
      hinter, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      Nat.cast_sub (by omega), Nat.cast_one]
  simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul, inputProb_eq_sum_distLayer_card kind α hi,
    div_eq_mul_inv, mul_inv]
  ring

/-- Total probability over `1 ≤ i ≤ D`: `∑_{i=1}^D P_in(i) = 1` when `2 ≤ d` and `1 ≤ D`. -/
theorem sum_inputProb_eq_one (kind : NetworkKind) {α : Type*} [Fintype α] {d D : ℕ}
    (hd : 2 ≤ d) (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D) :
    ∑ i ∈ Finset.Icc 1 D, inputProb kind α D i = 1 := by
  classical
  have hsum : ∀ i ∈ Finset.Icc 1 D, inputProb kind α D i =
      (∑ v : NetworkVertex kind α D, ((distLayerFinset kind D v i).card : ℝ)) /
        ((Fintype.card (NetworkVertex kind α D) : ℝ) *
          ((Fintype.card (NetworkVertex kind α D) : ℝ) - 1)) := by
    intro i hi
    exact inputProb_eq_sum_distLayer_card kind α (Finset.mem_Icc.mp hi).1
  rw [Finset.sum_congr rfl hsum]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_comm]
  have hlayer_sum : ∀ v : NetworkVertex kind α D,
      (∑ i ∈ Finset.Icc 1 D, ((distLayerFinset kind D v i).card : ℝ)) =
        (Fintype.card (NetworkVertex kind α D) : ℝ) - 1 := by
    intro v
    have huniv := biUnion_distLayerFinset_eq_univ v
    have hrange : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0_not : (0 : ℕ) ∉ Finset.Icc 1 D := by simp
    have hdisj : (Finset.range (D + 1) : Set ℕ).PairwiseDisjoint
        (distLayerFinset kind D v) := by
      intro i _ j _ hne
      exact disjoint_distLayerFinset v hne
    have hcard_univ := congrArg Finset.card huniv
    rw [Finset.card_biUnion hdisj, Finset.card_univ, hrange, Finset.sum_insert h0_not] at hcard_univ
    have hzero : (distLayerFinset kind D v 0).card = 1 := by
      have hsing : distLayerFinset kind D v 0 = {v} := by
        ext u; simp [Digraph.distLayer_zero, eq_comm]
      rw [hsing, Finset.card_singleton]
    rw [hzero] at hcard_univ
    have hpos : 1 ≤ Fintype.card (NetworkVertex kind α D) := by
      have := nonempty_networkVertex kind hd hD hcard
      exact Fintype.card_pos
    have hnat : ∑ i ∈ Finset.Icc 1 D, (distLayerFinset kind D v i).card =
        Fintype.card (NetworkVertex kind α D) - 1 := by omega
    rw [← Nat.cast_sum, hnat, Nat.cast_sub hpos, Nat.cast_one]
  simp_rw [hlayer_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hV2 : 2 ≤ Fintype.card (NetworkVertex kind α D) := by
    rw [card_networkVertex kind hD hcard]
    cases kind with
    | deBruijn =>
      rw [vertexCount_deBruijn]
      exact (Nat.le_self_pow (by omega) d).trans' hd
    | kautz =>
      rw [vertexCount_kautz]
      have hpow : d ≤ d ^ D := Nat.le_self_pow (by omega) d
      have hpos : 1 ≤ d ^ (D - 1) := Nat.one_le_pow _ _ (by omega)
      omega
  have hV0 : (Fintype.card (NetworkVertex kind α D) : ℝ) ≠ 0 := by positivity
  have hV1 : (Fintype.card (NetworkVertex kind α D) : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card (NetworkVertex kind α D) := by exact_mod_cast hV2
    linarith
  exact mul_inv_cancel₀ (mul_ne_zero hV0 hV1)

end InputProbDefs

section TheoremPIn

/-- **Theorem `p_in` (class-representative form)**: For `1 ≤ i` and any choice of representatives
`rep C ∈ C` across the alphabet-permutation equivalence classes `C ∈ vertexClassesFinset`,
`P_in(i) = ∑_r (|S_i^⋆(v^{(r)})| / (|V| - 1)) * (|V_r| / |V|)`. -/
theorem inputProb_eq_sum_classes (kind : NetworkKind) (α : Type*) [Fintype α] {D i : ℕ}
    (hi : 1 ≤ i) (rep : Finset (NetworkVertex kind α D) → NetworkVertex kind α D)
    (hrep : ∀ C ∈ vertexClassesFinset kind α D, rep C ∈ C) :
    inputProb kind α D i =
      ∑ C ∈ vertexClassesFinset kind α D,
        ((distLayerFinset kind D (rep C) i).card : ℝ) /
            ((Fintype.card (NetworkVertex kind α D) : ℝ) - 1) *
          ((C.card : ℝ) / (Fintype.card (NetworkVertex kind α D) : ℝ)) := by
  classical
  rw [inputProb_eq_sum_distLayer_card kind α hi,
    ← sum_vertexClassesFinset_eq_univ (fun v ↦ ((distLayerFinset kind D v i).card : ℝ))]
  have hclass : ∀ C ∈ vertexClassesFinset kind α D,
      (∑ v ∈ C, ((distLayerFinset kind D v i).card : ℝ)) =
        (C.card : ℝ) * ((distLayerFinset kind D (rep C) i).card : ℝ) := by
    intro C hC
    have hconst : ∀ v ∈ C,
        ((distLayerFinset kind D v i).card : ℝ) =
          ((distLayerFinset kind D (rep C) i).card : ℝ) := by
      intro v hv
      obtain ⟨u, rfl⟩ := mem_vertexClassesFinset.mp hC
      have hru : vertexPermEquiv kind D u (rep (vertexClass kind D u)) :=
        mem_vertexClass.mp (hrep _ hC)
      have hvu : vertexPermEquiv kind D u v := mem_vertexClass.mp hv
      have heqv := equivalence_vertexPermEquiv kind α D
      obtain ⟨σ, hσ⟩ := heqv.trans (heqv.symm hru) hvu
      rw [← hσ, card_distLayerFinset_mapEquiv]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hclass, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [mul_inv, mul_comm ((Fintype.card (NetworkVertex kind α D) : ℝ)⁻¹)]
  simp only [div_eq_mul_inv]
  ring

/-- **Theorem `p_in` (rational polynomial expression and `a_k^{(r,i)}` characterization)**:
For `2 ≤ d`, `Fintype.card α = alphabetCard kind d`, and `1 ≤ i ≤ D`, `P_in(i)` has the
explicit rational expression in `d` via `distLayerCoeff`, with `a_k^{(r,i)} ∈ {0, 1}` equal
to `1` iff `S_{k,i}(v^{(r)}) ≠ ∅` (and iff the subsequence condition holds whenever
`i < D ∨ kind = .deBruijn ∨ k + 1 < D`). -/
theorem inputProb_eq_poly_classes (kind : NetworkKind) {α : Type*} [Fintype α] {d D i : ℕ}
    (hd : 2 ≤ d) (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (hi1 : 1 ≤ i) (hiD : i ≤ D)
    (rep : Finset (NetworkVertex kind α D) → NetworkVertex kind α D)
    (hrep : ∀ C ∈ vertexClassesFinset kind α D, rep C ∈ C) :
    inputProb kind α D i =
      ∑ C ∈ vertexClassesFinset kind α D,
        ((C.card : ℝ) /
            ((Fintype.card (NetworkVertex kind α D) : ℝ) *
              ((Fintype.card (NetworkVertex kind α D) : ℝ) - 1))) *
          ((d : ℝ) ^ i -
            ∑ k ∈ Finset.range i,
              (distLayerCoeff kind D (rep C) i k : ℝ) * (d : ℝ) ^ k) ∧
      (∀ v : NetworkVertex kind α D, ∀ k < i,
        (distLayerCoeff kind D v i k = 0 ∨ distLayerCoeff kind D v i k = 1) ∧
          (distLayerCoeff kind D v i k = 1 ↔ (minimalWalkLayer kind D v k i).Nonempty) ∧
          ((i < D ∨ kind = .deBruijn ∨ k + 1 < D) →
            (distLayerCoeff kind D v i k = 1 ↔
              v.subseq (k + 1) (D - (i - k)) = v.subseq (i + 1) D ∧
                ∀ j, k < j → j < i →
                  v.subseq (k + 1) (D - (j - k)) ≠ v.subseq (j + 1) D))) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [inputProb_eq_sum_classes kind α hi1 rep hrep]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    have hpoly_add := card_distLayerFinset_add_sum hcard hD (rep C) hiD
    have hpoly_real : ((distLayerFinset kind D (rep C) i).card : ℝ) =
        (d : ℝ) ^ i -
          ∑ k ∈ Finset.range i, (distLayerCoeff kind D (rep C) i k : ℝ) * (d : ℝ) ^ k := by
      have hcast := congrArg (Nat.cast : ℕ → ℝ) hpoly_add
      push_cast at hcast
      linarith
    rw [hpoly_real]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · intro v k hk
    refine ⟨distLayerCoeff_mem_zero_one v i k, distLayerCoeff_eq_one_iff, fun hvalid ↦ ?_⟩
    rw [distLayerCoeff_eq_one_iff]
    have hne_k : (walkLayer kind D v k).Nonempty := by
      have hpos : 0 < (walkLayerFinset kind D v k).card := by
        rw [card_walkLayerFinset hcard v (hk.le.trans hiD)]
        exact pow_pos (by omega) k
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      exact ⟨w, mem_walkLayerFinset.mp hw⟩
    have heq_iff : (minimalWalkLayer kind D v k i).Nonempty ↔
        minimalWalkLayer kind D v k i = walkLayer kind D v k :=
      ⟨minimalWalkLayer_eq_walkLayer_of_nonempty, fun h ↦ by rw [h]; exact hne_k⟩
    rw [heq_iff]
    have hvalid' : i < D ∨ kind = .deBruijn ∨ k + 1 < D ∨ k = D := by
      rcases hvalid with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    exact minimalWalkLayer_eq_walkLayer_iff_subseq hd hcard hD v hk.le hiD hvalid'

end TheoremPIn

section AlphabetInvariance

/-- Alphabet bijections preserve `inputProb`. -/
theorem inputProb_eq_of_equiv (kind : NetworkKind) {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (D i : ℕ) : inputProb kind α D i = inputProb kind β D i := by
  classical
  let φ : (networkDigraph kind α D).Iso (networkDigraph kind β D) :=
    match kind with
    | .deBruijn =>
        { toEquiv := NetworkVertex.mapEquiv e .deBruijn D
          map_rel_iff' := by
            intro (u : DeBruijnVertex α D) (v : DeBruijnVertex α D)
            constructor
            · rintro ⟨x, a, b, hu, hv⟩
              have hu' : u.val.map e = a :: x := hu
              have hv' : v.val.map e = x ++ [b] := hv
              refine ⟨x.map e.symm, e.symm a, e.symm b, ?_, ?_⟩
              · have h := congrArg (List.map e.symm) hu'
                simpa using h
              · have h := congrArg (List.map e.symm) hv'
                simpa using h
            · rintro ⟨x, a, b, hu, hv⟩
              refine ⟨x.map e, e a, e b, ?_, ?_⟩
              · change u.val.map e = e a :: x.map e
                simpa using congrArg (List.map e) hu
              · change v.val.map e = x.map e ++ [e b]
                simpa using congrArg (List.map e) hv }
    | .kautz => Digraph.kautzDigraphMapEquivIso e D
  rw [inputProb_eq_card_filter_div, inputProb_eq_card_filter_div]
  have hcard_V : (distinctVertexPairs kind α D).card = (distinctVertexPairs kind β D).card := by
    rw [card_distinctVertexPairs, card_distinctVertexPairs, Fintype.card_congr φ.toEquiv]
  have hcard_num :
      ((distinctVertexPairs kind α D).filter
          (fun p ↦ (networkDigraph kind α D).dist p.1 p.2 = i)).card =
        ((distinctVertexPairs kind β D).filter
          (fun p ↦ (networkDigraph kind β D).dist p.1 p.2 = i)).card := by
    refine Finset.card_bij (fun p _ ↦ (φ p.1, φ p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, mem_distinctVertexPairs] at hp ⊢
      exact ⟨φ.injective.ne hp.1, (φ.dist_eq p.1 p.2).trans hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (φ.injective (congrArg Prod.fst h)) (φ.injective (congrArg Prod.snd h))
    · intro q hq
      simp only [Finset.mem_filter, mem_distinctVertexPairs] at hq
      refine ⟨(φ.symm q.1, φ.symm q.2), Finset.mem_filter.mpr
        ⟨mem_distinctVertexPairs.mpr (φ.symm.injective.ne hq.1), ?_⟩, by simp⟩
      have hde := φ.dist_eq (φ.symm q.1) (φ.symm q.2)
      simp only [RelIso.apply_symm_apply] at hde
      exact hde.symm.trans hq.2
  rw [hcard_num, hcard_V]

/-- Two finite alphabets of the same cardinality have identical input probabilities. -/
theorem inputProb_eq_of_card_eq (kind : NetworkKind) {α β : Type*} [Fintype α] [Fintype β]
    (h : Fintype.card α = Fintype.card β) (D i : ℕ) :
    inputProb kind α D i = inputProb kind β D i :=
  inputProb_eq_of_equiv kind (Fintype.equivOfCardEq h) D i

end AlphabetInvariance

end Papers.arxiv_2203_09918
