module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Barát, Dániel Gerbner, Anastasia
   Halfpap, "On the number of $A$-transversals in hypergraphs", arXiv:2211.14101 (v1, 2022-11-25),
   https://arxiv.org/abs/2211.14101. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14101.Defs
public import Mathlib.Analysis.Asymptotics.Theta

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General $r$-Uniform Hypergraph $A$-Transversal Bounds

This module formalizes the general $r$-uniform hypergraph extremal results on $A$-transversals
and maximal $A$-transversals under standard Lean axioms on `TauCeti.UniformHypergraph`:

1. **Minimum-degree decomposition**: For any `r`-uniform hypergraph `H` (`1 ≤ r`) without isolated
   vertices, deleting a vertex `v` of minimum degree together with the vertices `Q` whose incident
   edges all contain `v` yields a smaller no-isolated-vertex `r`-uniform hypergraph `H'` and a
   fiberwise `shiftedBinomSum` upper bound on `aTransversalCount H A`.
2. **Order of magnitude for general `A`**: Existence of a maximizer `(p, i)` (`1 ≤ p ≤ r`,
   `i ≤ r - p`) of `shiftedBinomSum q j A ^ (1 / q)` and the asymptotic equivalence
   `g_A^{(r)}(n) = Θ(f(p, i, A)^{n / p})`.
3. **Exact parity bounds**: Exact evaluation of `maxATransversalsNoIso` for `evenNatSet` and
   `oddNatSet` (`2 ^ (((r - 1) * n) / r) = 2 ^ ⌊((r - 1) / r) * n⌋₊` for all `1 ≤ r ≤ n`).
4. **Monotonicity and cone bounds for `{0, ..., a}`-transversals**: The `k`-shadow upper bounds
   and `(r - k)`-vertex cone lower bounds for both `g_{\{0, ..., a\}}^{(r)}(n)` and
   `h_{\{0, ..., a\}}^{(r)}(n)` (`a < k < r`).
5. **Intended-domain non-vacuity checks**: Concrete instantiations for `3`-uniform hypergraphs,
   strong independent sets (`{0, 1}`), parity (`r = 3, n = 7`), and `{0, 1}`-chains.

## Main declarations

- **Core decomposition**: `aTransversalCount_le_sum_fiber_of_hasNoIsolatedVertices`.
- **Asymptotic order of magnitude**: `exists_maximizer_shiftedBinomSum_rpow`,
  `maxATransversalsNoIso_isTheta`.
- **Parity bounds**: `evenNatSet`, `oddNatSet`, `shiftedBinomSum_evenNatSet`,
  `shiftedBinomSum_oddNatSet`, `maxATransversalsNoIso_evenNatSet`,
  `maxATransversalsNoIso_oddNatSet`, `maxATransversalsNoIso_evenNatSet_eq_oddNatSet`,
  `maxATransversalsNoIso_evenNatSet_eq_two_pow_floor`,
  `maxATransversalsNoIso_oddNatSet_eq_two_pow_floor`.
- **`{0, ..., a}` monotonicity and cone bounds**: `kShadow`, `coneHypergraph`,
  `maxATransversalsNoIso_Iic_le_of_lt`, `maxMaximalATransversals_Iic_le_of_lt`,
  `maxATransversalsNoIso_Iic_sub_le`, `maxMaximalATransversals_Iic_sub_le`,
  `maxMaximalATransversals_Iic_sub_add_le`, `maxATransversalsNoIso_Iic_bounds`,
  `maxMaximalATransversals_Iic_bounds`, `maxMaximalATransversals_Iic_bounds_of_le`.

## Source correspondence

- `main.tex` (`arXiv:2211.14101v1`):
  -  (i) (`exists_maximizer_shiftedBinomSum_rpow`,
    `maxATransversalsNoIso_isTheta`, Section 2 proof lines 477–511).
  -  (ii) (`evenNatSet`, `oddNatSet`, `maxATransversalsNoIso_evenNatSet`,
    `maxATransversalsNoIso_oddNatSet`, `maxATransversalsNoIso_evenNatSet_eq_oddNatSet`,
    `maxATransversalsNoIso_evenNatSet_eq_two_pow_floor`,
    `maxATransversalsNoIso_oddNatSet_eq_two_pow_floor`, Section 2 proof lines 512–524).
  -  (iii) (`kShadow`, `coneHypergraph`, `maxATransversalsNoIso_Iic_le_of_lt`,
    `maxMaximalATransversals_Iic_le_of_lt`, `maxATransversalsNoIso_Iic_sub_le`,
    `maxMaximalATransversals_Iic_sub_le`, `maxATransversalsNoIso_Iic_bounds`,
    `maxMaximalATransversals_Iic_bounds`, `maxMaximalATransversals_Iic_bounds_of_le`,
    Section 2 proof lines 527–536).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14101

open Filter Finset TauCeti

/-! ### 1. Minimum-Degree Neighborhood Decomposition -/

section Decomposition

private lemma map_preimage_subtype {V : Type*} [DecidableEq V] (s U : Finset V) :
    (s.preimage (Subtype.val : {w : V // w ∈ U} → V) Subtype.val_injective.injOn).map
        (Function.Embedding.subtype _) = s ∩ U := by
  ext x
  simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coe_subtype, Finset.mem_inter]
  exact ⟨fun ⟨w, hw, hwx⟩ ↦ hwx ▸ ⟨hw, w.2⟩, fun ⟨hxs, hxU⟩ ↦ ⟨⟨x, hxU⟩, hxs, rfl⟩⟩

private lemma map_preimage_subtype_of_subset {V : Type*} {s U : Finset V} (hs : s ⊆ U) :
    (s.preimage (Subtype.val : {w : V // w ∈ U} → V) Subtype.val_injective.injOn).map
        (Function.Embedding.subtype _) = s := by
  ext x
  simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coe_subtype]
  exact ⟨fun ⟨_, hw, hwx⟩ ↦ hwx ▸ hw, fun hxs ↦ ⟨⟨x, hs hxs⟩, hxs, rfl⟩⟩

private lemma card_preimage_subtype_of_subset {V : Type*} {s U : Finset V} (hs : s ⊆ U) :
    #(s.preimage (Subtype.val : {w : V // w ∈ U} → V) Subtype.val_injective.injOn) = #s := by
  rw [← Finset.card_map (Function.Embedding.subtype _), map_preimage_subtype_of_subset hs]

/-- Minimum-degree vertex-neighborhood decomposition for an `r`-uniform hypergraph `H` without
isolated vertices on a nonempty finite vertex type `V`. Choosing a vertex `v` of minimum degree and
setting `Q` to the vertices whose incident edges all lie in `H.incEdges v`, we obtain `q = #Q`
(`1 ≤ q ≤ r`), an incident hyperedge `H₁`, and an `r`-uniform hypergraph `H'` on
`U = Finset.univ \ Q` without isolated vertices such that `aTransversalCount H A` is bounded by
the sum over `T ∈ aTransversalFinsets H' A` of `shiftedBinomSum q #(T ∩ H₁) A`, with
`#(T ∩ H₁) ≤ r - q`. -/
theorem aTransversalCount_le_sum_fiber_of_hasNoIsolatedVertices
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {r : ℕ} (H : UniformHypergraph r V) (hH : HasNoIsolatedVertices H)
    (A : Set ℕ) :
    ∃ (q : ℕ) (U : Finset V) (H' : UniformHypergraph r {w : V // w ∈ U})
      (H₁ : Finset V),
      1 ≤ q ∧ q ≤ r ∧ Fintype.card {w : V // w ∈ U} = Fintype.card V - q ∧
      HasNoIsolatedVertices H' ∧
      #H₁ = r ∧ (Fintype.card V - q = 0 → q = r) ∧
      (∀ T ∈ aTransversalFinsets H' A,
        #(T.map (Function.Embedding.subtype _) ∩ H₁) ≤ r - q) ∧
      aTransversalCount H A ≤
        ∑ T ∈ aTransversalFinsets H' A,
          shiftedBinomSum q #(T.map (Function.Embedding.subtype _) ∩ H₁) A := by
  classical
  have hmin_mem : H.minDegree ∈ Finset.univ.image H.degree := by
    rw [H.minDegree_def]; exact Finset.min'_mem _ (Finset.univ_nonempty.image H.degree)
  obtain ⟨v, _, hvdeg⟩ := Finset.mem_image.mp hmin_mem
  let E_v : Finset (Finset V) := H.incEdges v
  have hEv_pos : 0 < #E_v := by
    rw [← H.degree_def]; exact hasNoIsolatedVertices_iff_degree_pos.mp hH v
  obtain ⟨H₁, hH₁_inc⟩ := Finset.card_pos.mp hEv_pos
  have hH₁_edges : H₁ ∈ H.edges := (H.mem_incEdges_iff.mp hH₁_inc).1
  have hH₁_card : #H₁ = r := H.edge_card H₁ hH₁_edges
  let Q : Finset V := Finset.univ.filter fun u ↦ H.incEdges u ⊆ E_v
  have hvQ : v ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ v, Finset.Subset.rfl⟩
  have hq1 : 1 ≤ #Q := Finset.card_pos.mpr ⟨v, hvQ⟩
  have hQ_inc : ∀ u ∈ Q, H.incEdges u = E_v := fun u hu ↦ by
    refine Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp hu).2 ?_
    rw [← H.degree_def, ← H.degree_def, hvdeg]; exact H.minDegree_le_degree u
  have hQH₁ : Q ⊆ H₁ := fun u hu ↦
    (H.mem_incEdges_iff.mp ((hQ_inc u hu).symm ▸ hH₁_inc)).2
  have hqr : #Q ≤ r := (Finset.card_le_card hQH₁).trans hH₁_card.le
  let U : Finset V := Finset.univ \ Q
  have hcardU : Fintype.card {w : V // w ∈ U} = Fintype.card V - #Q := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ Q), Finset.card_univ]
  have hzero : Fintype.card V - #Q = 0 → #Q = r := fun _ ↦ by
    have hrV : r ≤ Fintype.card V := hH₁_card ▸ H₁.card_le_univ; omega
  have hedge_sub_U : ∀ e ∈ H.edges \ E_v, e ⊆ U := fun e he x hxe ↦ by
    rcases Finset.mem_sdiff.mp he with ⟨heH, heEv⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxQ ↦
      heEv ((Finset.mem_filter.mp hxQ).2 (H.mem_incEdges_iff.mpr ⟨heH, hxe⟩))⟩
  let H' : UniformHypergraph r {w : V // w ∈ U} :=
    { edges := (H.edges \ E_v).image fun e ↦
        e.preimage (Subtype.val : {w : V // w ∈ U} → V) Subtype.val_injective.injOn
      edge_card := fun e' he' ↦ by
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        rw [card_preimage_subtype_of_subset (hedge_sub_U e he)]
        exact H.edge_card e (Finset.mem_sdiff.mp he).1 }
  have hH' : HasNoIsolatedVertices H' := by
    rw [hasNoIsolatedVertices_iff]
    rintro ⟨w, hwU⟩
    have hwQ : w ∉ Q := (Finset.mem_sdiff.mp hwU).2
    have hnsub : ¬ H.incEdges w ⊆ E_v := fun hsub ↦
      hwQ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hsub⟩)
    obtain ⟨e, hew, heEv⟩ := Finset.not_subset.mp hnsub
    exact ⟨e.preimage Subtype.val Subtype.val_injective.injOn,
      Finset.mem_image.mpr ⟨e, Finset.mem_sdiff.mpr ⟨(H.mem_incEdges_iff.mp hew).1, heEv⟩, rfl⟩,
      Finset.mem_preimage.mpr (H.mem_incEdges_iff.mp hew).2⟩
  let π : Finset V → Finset {w : V // w ∈ U} :=
    fun S ↦ S.preimage Subtype.val Subtype.val_injective.injOn
  have hπ_mem : ∀ S ∈ aTransversalFinsets H A, π S ∈ aTransversalFinsets H' A := by
    intro S hS
    rw [mem_aTransversalFinsets_iff, isATransversal_iff_card_inter] at hS ⊢
    intro e' he'
    rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
    have heU : e ⊆ U := hedge_sub_U e he
    have hinter : ((e.preimage Subtype.val Subtype.val_injective.injOn) ∩ π S).map
        (Function.Embedding.subtype _) = e ∩ S := by
      ext x
      simp only [Finset.mem_map, Finset.mem_inter, Finset.mem_preimage,
        Function.Embedding.coe_subtype, π]
      exact ⟨fun ⟨_, ⟨hxe, hxS⟩, hwx⟩ ↦ hwx ▸ ⟨hxe, hxS⟩,
        fun ⟨hxe, hxS⟩ ↦ ⟨⟨x, heU hxe⟩, ⟨hxe, hxS⟩, rfl⟩⟩
    rw [← Finset.card_map (Function.Embedding.subtype _), hinter]
    exact hS e (Finset.mem_sdiff.mp he).1
  have hfib_le : ∀ T ∈ aTransversalFinsets H' A,
      #(T.map (Function.Embedding.subtype _) ∩ H₁) ≤ r - #Q ∧
      #((aTransversalFinsets H A).filter fun S ↦ π S = T) ≤
        shiftedBinomSum #Q #(T.map (Function.Embedding.subtype _) ∩ H₁) A := by
    intro T _
    let S₀ : Finset V := T.map (Function.Embedding.subtype _)
    have hS₀_sub_U : S₀ ⊆ U := fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨⟨w, hwU⟩, _, rfl⟩; exact hwU
    have hdisj_QS₀ : Disjoint Q S₀ := Finset.disjoint_left.mpr fun x hxQ hxS₀ ↦
      (Finset.mem_sdiff.mp (hS₀_sub_U hxS₀)).2 hxQ
    have hdisj_Q_inter : Disjoint Q (S₀ ∩ H₁) :=
      Finset.disjoint_of_subset_right Finset.inter_subset_left hdisj_QS₀
    have hS₀H₁_sub : S₀ ∩ H₁ ⊆ H₁ \ Q := fun x hx ↦
      Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2,
        Finset.disjoint_right.mp hdisj_QS₀ (Finset.mem_inter.mp hx).1⟩
    have hi₀_le : #(S₀ ∩ H₁) ≤ r - #Q := by
      calc #(S₀ ∩ H₁) ≤ #(H₁ \ Q) := Finset.card_le_card hS₀H₁_sub
        _ = #H₁ - #Q := Finset.card_sdiff_of_subset hQH₁
        _ = r - #Q := by rw [hH₁_card]
    refine ⟨hi₀_le, ?_⟩
    have hdecomp : ∀ S : Finset V, π S = T → S = S₀ ∪ (S ∩ Q) := fun S hπS ↦ by
      have hSU : S ∩ U = S₀ := by
        rw [← map_preimage_subtype S U]; change (π S).map _ = S₀; rw [hπS]
      ext x; simp only [Finset.mem_union, Finset.mem_inter]
      by_cases hxQ : x ∈ Q
      · refine ⟨fun hxS ↦ Or.inr ⟨hxS, hxQ⟩, ?_⟩
        rintro (hxS₀ | ⟨hxS, _⟩)
        · exact absurd hxQ (Finset.mem_sdiff.mp (hS₀_sub_U hxS₀)).2
        · exact hxS
      · have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxQ⟩
        refine ⟨fun hxS ↦ Or.inl (hSU ▸ Finset.mem_inter.mpr ⟨hxS, hxU⟩), ?_⟩
        rintro (hxS₀ | ⟨_, hxQ'⟩)
        · exact (Finset.mem_inter.mp (hSU.symm ▸ hxS₀)).1
        · exact absurd hxQ' hxQ
    have hcard_le : #((aTransversalFinsets H A).filter fun S ↦ π S = T) ≤
        #(Q.powerset.filter fun R ↦ #(R ∪ (S₀ ∩ H₁)) ∈ A) := by
      refine Finset.card_le_card_of_injOn (fun S ↦ S ∩ Q) ?_ ?_
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hSA, hπS⟩
        rw [mem_aTransversalFinsets_iff, isATransversal_iff_card_inter] at hSA
        have hEq : H₁ ∩ S = (S ∩ Q) ∪ (S₀ ∩ H₁) := by
          conv_lhs => rw [hdecomp S hπS]
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          refine ⟨?_, ?_⟩
          · rintro ⟨hxH₁, hxS₀ | ⟨hxS, hxQ⟩⟩
            · exact Or.inr ⟨hxS₀, hxH₁⟩
            · exact Or.inl ⟨hxS, hxQ⟩
          · rintro (⟨hxS, hxQ⟩ | ⟨hxS₀, hxH₁⟩)
            · exact ⟨hQH₁ hxQ, Or.inr ⟨hxS, hxQ⟩⟩
            · exact ⟨hxH₁, Or.inl hxS₀⟩
        dsimp only
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.inter_subset_right, hEq ▸ hSA H₁ hH₁_edges⟩
      · intro S₁ hS₁ S₂ hS₂ hEq
        dsimp only at hEq
        rw [hdecomp S₁ (Finset.mem_filter.mp hS₁).2, hdecomp S₂ (Finset.mem_filter.mp hS₂).2, hEq]
    exact hcard_le.trans_eq (card_powerset_filter_union_mem hdisj_Q_inter rfl rfl)
  refine ⟨#Q, U, H', H₁, hq1, hqr, hcardU, hH', hH₁_card, hzero,
    fun T hT ↦ (hfib_le T hT).1, ?_⟩
  rw [aTransversalCount_def, Finset.card_eq_sum_card_fiberwise hπ_mem]
  exact Finset.sum_le_sum fun T hT ↦ (hfib_le T hT).2

end Decomposition

/-! ### 2. Asymptotic Order of Magnitude for General $A$ -/

section OrderOfMagnitude

/-- For any `1 ≤ r` and `A : Set ℕ`, there exist `p` and `i` with `1 ≤ p ≤ r` and `i ≤ r - p`
maximizing `shiftedBinomSum q j A ^ (1 / q)` over all `1 ≤ q ≤ r` and `j ≤ r - q`. -/
theorem exists_maximizer_shiftedBinomSum_rpow {r : ℕ} (hr : 1 ≤ r) (A : Set ℕ) :
    ∃ p i : ℕ, 1 ≤ p ∧ p ≤ r ∧ i ≤ r - p ∧
      ∀ q j : ℕ, 1 ≤ q → q ≤ r → j ≤ r - q →
        (shiftedBinomSum q j A : ℝ) ^ (1 / (q : ℝ)) ≤
          (shiftedBinomSum p i A : ℝ) ^ (1 / (p : ℝ)) := by
  let S : Finset (ℕ × ℕ) :=
    ((Finset.Icc 1 r) ×ˢ (Finset.range (r + 1))).filter fun x ↦ x.2 ≤ r - x.1
  have hS_ne : S.Nonempty := ⟨(1, 0), by simp [S, hr]⟩
  obtain ⟨⟨p, i⟩, hpiS, hmax⟩ :=
    Finset.exists_max_image S (fun x ↦ (shiftedBinomSum x.1 x.2 A : ℝ) ^ (1 / (x.1 : ℝ))) hS_ne
  simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hpiS
  refine ⟨p, i, hpiS.1.1.1, hpiS.1.1.2, hpiS.2, fun q j hq1 hqr hj ↦ hmax (q, j) ?_⟩
  simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  exact ⟨⟨⟨hq1, hqr⟩, by omega⟩, hj⟩

private lemma forall_gt_of_shiftedBinomSum_eq_zero {r p i : ℕ} {A : Set ℕ}
    (hr : 1 ≤ r) (hp1 : 1 ≤ p)
    (hmax : ∀ q j : ℕ, 1 ≤ q → q ≤ r → j ≤ r - q →
      (shiftedBinomSum q j A : ℝ) ^ (1 / (q : ℝ)) ≤
        (shiftedBinomSum p i A : ℝ) ^ (1 / (p : ℝ)))
    (h0 : shiftedBinomSum p i A = 0) : ∀ a ∈ A, r < a := by
  intro a ha; by_contra hle
  have har : a ≤ r := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hle)
  let j : ℕ := min a (r - 1)
  have hpos : 0 < shiftedBinomSum 1 j A := by
    rw [shiftedBinomSum_pos_iff]
    refine ⟨a - j, ?_, by rwa [Nat.sub_add_cancel (min_le_left a (r - 1))]⟩
    rcases le_or_gt a (r - 1) with ha1 | ha1
    · have : j = a := min_eq_left ha1; omega
    · have : j = r - 1 := min_eq_right (by omega); omega
  have h1 : (1 : ℝ) ≤ (shiftedBinomSum 1 j A : ℝ) ^ (1 / (1 : ℝ)) := by
    have h1n : (1 : ℝ) ≤ (shiftedBinomSum 1 j A : ℝ) := by exact_mod_cast hpos
    simpa using h1n
  have hbound := hmax 1 j le_rfl hr (min_le_right a (r - 1))
  have hp_pos : (0 : ℝ) < 1 / (p : ℝ) := by positivity
  have hrhs : (shiftedBinomSum p i A : ℝ) ^ (1 / (p : ℝ)) = 0 := by
    rw [h0, Nat.cast_zero, Real.zero_rpow hp_pos.ne']
  linarith

private lemma mem_r_and_shiftedBinomSum_eq_one_of_not_exists_lt {r p i : ℕ} {A : Set ℕ}
    (hpr : p ≤ r) (hi : i ≤ r - p)
    (hne0 : shiftedBinomSum p i A ≠ 0) (hnlt : ¬ ∃ a ∈ A, a < r) :
    r ∈ A ∧ (∀ a ∈ A, r ≤ a) ∧ shiftedBinomSum p i A = 1 := by
  have hall : ∀ a ∈ A, r ≤ a := fun a ha ↦ Nat.ge_of_not_lt fun hlt ↦ hnlt ⟨a, ha, hlt⟩
  have hrA : r ∈ A := by
    by_contra hrnA
    have hgt : ∀ a ∈ A, r < a := fun a ha ↦ Nat.lt_of_le_of_ne (hall a ha) fun h ↦ hrnA (h ▸ ha)
    obtain ⟨b, hbp, hbA⟩ := shiftedBinomSum_pos_iff.mp (Nat.pos_of_ne_zero hne0)
    have hlt := hgt (b + i) hbA; omega
  have hle1 : shiftedBinomSum p i A ≤ 1 := by
    classical
    rw [shiftedBinomSum_eq_sum_range]
    have hsub : (Finset.range (p + 1)).filter (· ∈ shiftedSet A i) ⊆ {p} := fun b hb ↦ by
      rw [Finset.mem_filter, Finset.mem_range, mem_shiftedSet_iff] at hb
      have hge := hall (b + i) hb.2
      exact Finset.mem_singleton.mpr (by omega)
    calc ∑ b ∈ (Finset.range (p + 1)).filter (· ∈ shiftedSet A i), p.choose b
        ≤ ∑ b ∈ ({p} : Finset ℕ), p.choose b := Finset.sum_le_sum_of_subset hsub
      _ = 1 := by simp
  exact ⟨hrA, hall, le_antisymm hle1 (Nat.pos_of_ne_zero hne0)⟩

private lemma maxATransversalsNoIso_isTheta_upper {r p i : ℕ} {A : Set ℕ}
    (hr : 1 ≤ r) (hp1 : 1 ≤ p)
    (hmax : ∀ q j : ℕ, 1 ≤ q → q ≤ r → j ≤ r - q →
      (shiftedBinomSum q j A : ℝ) ^ (1 / (q : ℝ)) ≤
        (shiftedBinomSum p i A : ℝ) ^ (1 / (p : ℝ)))
    (hpos : 1 ≤ shiftedBinomSum p i A) :
    (fun n : ℕ ↦ (maxATransversalsNoIso A r n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (shiftedBinomSum p i A : ℝ) ^ ((n : ℝ) / (p : ℝ))) := by
  let M : ℝ := (shiftedBinomSum p i A : ℝ) ^ (1 / (p : ℝ))
  have hM_ge : 1 ≤ M := Real.one_le_rpow (by exact_mod_cast hpos) (by positivity)
  have hM_nonneg : 0 ≤ M := by positivity
  have hind : ∀ n : ℕ, r ≤ n →
      (maxATransversalsNoIso A r n : ℝ) ≤ (2 : ℝ) ^ (2 * r) * M ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hrn
      by_cases hlt : n < 2 * r
      · calc (maxATransversalsNoIso A r n : ℝ) ≤ (2 : ℝ) ^ n := by
              exact_mod_cast maxATransversalsNoIso_le_two_pow A r n
          _ ≤ (2 : ℝ) ^ (2 * r) := pow_le_pow_right₀ (by norm_num) hlt.le
          _ = (2 : ℝ) ^ (2 * r) * 1 := (mul_one _).symm
          _ ≤ (2 : ℝ) ^ (2 * r) * M ^ n :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ hM_ge) (by positivity)
      · have h2r : 2 * r ≤ n := Nat.le_of_not_lt hlt
        obtain ⟨H, hH, hEq⟩ := exists_hasNoIsolatedVertices_aTransversalCount_eq A hr (by omega)
        rw [← hEq]
        have hneV : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        obtain ⟨q, U, H', H₁, hq1, hqr, hcardU, hH', _, _, hi₀_le, hsum_le⟩ :=
          aTransversalCount_le_sum_fiber_of_hasNoIsolatedVertices H hH A
        have hH'_count :
            (aTransversalCount H' A : ℝ) ≤ (maxATransversalsNoIso A r (n - q) : ℝ) := by
          have hle_nat := aTransversalCount_le_maxATransversalsNoIso (A := A) hH'
          rw [hcardU, Fintype.card_fin] at hle_nat
          exact_mod_cast hle_nat
        have hH'_bound : (aTransversalCount H' A : ℝ) ≤ (2 : ℝ) ^ (2 * r) * M ^ (n - q) :=
          hH'_count.trans (ih (n - q) (by omega) (by omega))
        have hterm : ∀ T ∈ aTransversalFinsets H' A,
            (shiftedBinomSum q #(T.map (Function.Embedding.subtype _) ∩ H₁) A : ℝ) ≤
              M ^ q := fun T hT ↦ by
          let i₀ := #(T.map (Function.Embedding.subtype _) ∩ H₁)
          have hpow := pow_le_pow_left₀ (by positivity) (hmax q i₀ hq1 hqr (hi₀_le T hT)) q
          have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hleft :
              ((shiftedBinomSum q i₀ A : ℝ) ^ (1 / (q : ℝ))) ^ q =
                (shiftedBinomSum q i₀ A : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; simp [hq_ne]
          calc (shiftedBinomSum q i₀ A : ℝ)
              = ((shiftedBinomSum q i₀ A : ℝ) ^ (1 / (q : ℝ))) ^ q := hleft.symm
            _ ≤ ((shiftedBinomSum p i A : ℝ) ^ (1 / (p : ℝ))) ^ q := hpow
            _ = M ^ q := rfl
        have hsum_cast : (aTransversalCount H A : ℝ) ≤
            ∑ T ∈ aTransversalFinsets H' A,
              (shiftedBinomSum q #(T.map (Function.Embedding.subtype _) ∩ H₁) A : ℝ) := by
          exact_mod_cast hsum_le
        calc (aTransversalCount H A : ℝ)
            ≤ ∑ _T ∈ aTransversalFinsets H' A, M ^ q := hsum_cast.trans (Finset.sum_le_sum hterm)
          _ = (aTransversalCount H' A : ℝ) * M ^ q := by
              rw [Finset.sum_const, aTransversalCount_def, nsmul_eq_mul]
          _ ≤ ((2 : ℝ) ^ (2 * r) * M ^ (n - q)) * M ^ q :=
              mul_le_mul_of_nonneg_right hH'_bound (pow_nonneg hM_nonneg q)
          _ = (2 : ℝ) ^ (2 * r) * (M ^ (n - q) * M ^ q) := by ring
          _ = (2 : ℝ) ^ (2 * r) * M ^ n := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (2 * r)) ?_
  rw [Filter.eventually_atTop]
  refine ⟨r, fun n hn ↦ ?_⟩
  have hM_rpow : M ^ n = (shiftedBinomSum p i A : ℝ) ^ ((n : ℝ) / (p : ℝ)) := by
    rw [← Real.rpow_natCast M n, ← Real.rpow_mul (by positivity)]; congr 1; ring
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), ← hM_rpow]
  exact hind n hn

private lemma maxATransversalsNoIso_isTheta_lower {r p i a : ℕ} {A : Set ℕ}
    (hr : 1 ≤ r) (hp1 : 1 ≤ p) (hpr : p ≤ r) (hi : i ≤ r - p)
    (haA : a ∈ A) (har : a < r) (hpos : 1 ≤ shiftedBinomSum p i A) :
    (fun n : ℕ ↦ (shiftedBinomSum p i A : ℝ) ^ ((n : ℝ) / (p : ℝ))) =O[Filter.atTop]
      (fun n : ℕ ↦ (maxATransversalsNoIso A r n : ℝ)) := by
  have hlower : ∀ n : ℕ, 2 * r ≤ n →
      (shiftedBinomSum p i A : ℝ) ^ ((n : ℝ) / (p : ℝ)) ≤
        (shiftedBinomSum p i A : ℝ) ^ ((2 * (r : ℝ)) / (p : ℝ)) *
          (maxATransversalsNoIso A r n : ℝ) := by
    intro n hn
    classical
    let m : ℕ := (n - 2 * r + p) / p
    let k : ℕ := (n - 2 * r + p) % p
    have hm_mul : m * p + k = n - 2 * r + p := by
      dsimp only [m, k]; rw [mul_comm, Nat.div_add_mod]
    have hk_lt : k < p := Nat.mod_lt _ hp1
    have hm_pos : 1 ≤ m := Nat.div_pos (by omega) hp1
    let rem : ℕ := n - (r - p) - m * p
    have hcard_eq : (r - p) + (m * p + rem) = n := by omega
    have hrem_ge : r ≤ rem := by omega
    let W := Fin (r - p) ⊕ (Fin m × Fin p) ⊕ Fin rem
    have hW_card : Fintype.card W = n := by
      simp [W, Fintype.card_sum, Fintype.card_prod, hcard_eq]
    let U : Finset W := Finset.univ.image Sum.inl
    let P : Fin m → Finset W := fun ℓ ↦ Finset.univ.image fun x : Fin p ↦ Sum.inr (Sum.inl (ℓ, x))
    let R : Finset W := Finset.univ.image fun y : Fin rem ↦ Sum.inr (Sum.inr y)
    have hU_card : #U = r - p := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    have hP_card : ∀ ℓ, #(P ℓ) = p := fun ℓ ↦ by
      rw [Finset.card_image_of_injective _
          (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2),
        Finset.card_univ, Fintype.card_fin]
    have hR_card : #R = rem := by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h),
        Finset.card_univ, Fintype.card_fin]
    have hdisj_UP : ∀ ℓ, Disjoint U (P ℓ) := fun ℓ ↦ Finset.disjoint_left.mpr fun _ hwU hwP ↦ by
      rcases Finset.mem_image.mp hwU with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hwP with ⟨_, _, h⟩; cases h
    have hdisj_UR : Disjoint U R := Finset.disjoint_left.mpr fun _ hwU hwR ↦ by
      rcases Finset.mem_image.mp hwU with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hwR with ⟨_, _, h⟩; cases h
    have hdisj_PR : ∀ ℓ, Disjoint (P ℓ) R := fun ℓ ↦ Finset.disjoint_left.mpr fun _ hwP hwR ↦ by
      rcases Finset.mem_image.mp hwP with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hwR with ⟨_, _, h⟩; cases Sum.inr.inj h
    obtain ⟨R₀, hR₀R, hR₀_card⟩ :=
      Finset.exists_subset_card_eq (show a ≤ #R by rw [hR_card]; omega)
    obtain ⟨U₀, hU₀U, hU₀_card⟩ :=
      Finset.exists_subset_card_eq (show i ≤ #U by rw [hU_card]; exact hi)
    let H₀ : UniformHypergraph r W :=
      { edges := (Finset.univ.image fun ℓ : Fin m ↦ U ∪ P ℓ) ∪ ((R.powersetCard r).filter (R₀ ⊆ ·))
        edge_card := fun e he ↦ by
          rcases Finset.mem_union.mp he with he₁ | he₂
          · rcases Finset.mem_image.mp he₁ with ⟨ℓ, _, rfl⟩
            rw [Finset.card_union_of_disjoint (hdisj_UP ℓ), hU_card, hP_card ℓ]; omega
          · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he₂).1).2 }
    have hH₀ : HasNoIsolatedVertices H₀ := by
      rw [hasNoIsolatedVertices_iff]
      rintro (u | ⟨⟨ℓ, x⟩ | y⟩)
      · let ℓ₀ : Fin m := ⟨0, by omega⟩
        exact ⟨U ∪ P ℓ₀,
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ℓ₀, Finset.mem_univ _, rfl⟩),
          Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)⟩
      · exact ⟨U ∪ P ℓ, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ _, rfl⟩),
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)⟩
      · let w : W := Sum.inr (Sum.inr y)
        let X : Finset W := insert w R₀
        have hXR : X ⊆ R :=
          Finset.insert_subset (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩) hR₀R
        have hX_le : #X ≤ r := (Finset.card_insert_le w R₀).trans (by rw [hR₀_card]; omega)
        obtain ⟨Y, hYR, hY_card⟩ := Finset.exists_subset_card_eq
          (show r - #X ≤ #(R \ X) by rw [Finset.card_sdiff_of_subset hXR, hR_card]; omega)
        have hdisj_XY : Disjoint X Y :=
          Finset.disjoint_of_subset_right hYR disjoint_sdiff_self_right
        refine ⟨X ∪ Y, Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset hXR (hYR.trans Finset.sdiff_subset),
            by rw [Finset.card_union_of_disjoint hdisj_XY, hY_card, Nat.add_sub_of_le hX_le]⟩,
            (Finset.subset_insert w R₀).trans Finset.subset_union_left⟩),
          Finset.mem_union_left _ (Finset.mem_insert_self w R₀)⟩
    let F : Finset (Finset (Fin p)) :=
      (Finset.univ : Finset (Fin p)).powerset.filter fun S ↦ #S ∈ shiftedSet A i
    have hF_card : #F = shiftedBinomSum p i A :=
      card_powerset_filter_mem_shiftedSet (Finset.card_fin p)
    let choices : Finset (Fin m → Finset (Fin p)) := Fintype.piFinset fun _ ↦ F
    have hchoices_card : #choices = shiftedBinomSum p i A ^ m := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hF_card]
    let Φ : (Fin m → Finset (Fin p)) → Finset W := fun f ↦
      R₀ ∪ U₀ ∪ Finset.univ.biUnion fun ℓ : Fin m ↦
        (f ℓ).image fun x : Fin p ↦ Sum.inr (Sum.inl (ℓ, x))
    have hΦ_mem : ∀ f ∈ choices, Φ f ∈ aTransversalFinsets H₀ A := by
      intro f hf
      have hfF : ∀ ℓ, f ℓ ∈ F := fun ℓ ↦ (Fintype.mem_piFinset.mp hf) ℓ
      rw [mem_aTransversalFinsets_iff, isATransversal_iff_card_inter]
      intro e he
      rcases Finset.mem_union.mp he with he₁ | he₂
      · rcases Finset.mem_image.mp he₁ with ⟨ℓ, _, rfl⟩
        let fℓ_img : Finset W := (f ℓ).image fun x : Fin p ↦ Sum.inr (Sum.inl (ℓ, x))
        have hinter : (U ∪ P ℓ) ∩ Φ f = U₀ ∪ fℓ_img := by
          ext w
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
            Finset.mem_image, true_and, Φ, fℓ_img]
          refine ⟨?_, ?_⟩
          · rintro ⟨hwU | hwP, (hwR₀ | hwU₀) | ⟨ℓ', x, hx, rfl⟩⟩
            · exact absurd hwU (Finset.disjoint_right.mp hdisj_UR (hR₀R hwR₀))
            · exact Or.inl hwU₀
            · exact absurd hwU (Finset.disjoint_right.mp (hdisj_UP ℓ')
                (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩))
            · exact absurd hwP (Finset.disjoint_right.mp (hdisj_PR ℓ) (hR₀R hwR₀))
            · exact absurd hwP (Finset.disjoint_left.mp (hdisj_UP ℓ) (hU₀U hwU₀))
            · rcases Finset.mem_image.mp hwP with ⟨_, _, hy⟩
              have hℓ : ℓ' = ℓ := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hy))).1.symm
              subst hℓ; exact Or.inr ⟨x, hx, rfl⟩
          · rintro (hwU₀ | ⟨x, hx, rfl⟩)
            · exact ⟨Or.inl (hU₀U hwU₀), Or.inl (Or.inr hwU₀)⟩
            · exact ⟨Or.inr (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩),
                Or.inr ⟨ℓ, x, hx, rfl⟩⟩
        have hdisj_U₀_img : Disjoint U₀ fℓ_img := Finset.disjoint_of_subset_left hU₀U <|
          Finset.disjoint_of_subset_right (fun w hw ↦ by
            rcases Finset.mem_image.mp hw with ⟨x, _, rfl⟩
            exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩) (hdisj_UP ℓ)
        rw [hinter, Finset.card_union_of_disjoint hdisj_U₀_img, hU₀_card,
          Finset.card_image_of_injective _
            (fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2), add_comm]
        exact mem_shiftedSet_iff.mp (Finset.mem_filter.mp (hfF ℓ)).2
      · rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp he₂).1 with ⟨heR, _⟩
        have hinter : e ∩ Φ f = R₀ := by
          ext w
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
            Finset.mem_image, true_and, Φ]
          refine ⟨?_, fun hwR₀ ↦ ⟨(Finset.mem_filter.mp he₂).2 hwR₀, Or.inl (Or.inl hwR₀)⟩⟩
          rintro ⟨hwe, (hwR₀ | hwU₀) | ⟨ℓ, x, _, rfl⟩⟩
          · exact hwR₀
          · exact absurd (heR hwe) (Finset.disjoint_left.mp hdisj_UR (hU₀U hwU₀))
          · exact absurd (heR hwe) (Finset.disjoint_left.mp (hdisj_PR ℓ)
              (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩))
        rwa [hinter, hR₀_card]
    have hΦ_inj : Set.InjOn Φ (choices : Set (Fin m → Finset (Fin p))) := fun f₁ _ f₂ _ hEq ↦ by
      funext ℓ; ext x
      have hmem : ∀ f : Fin m → Finset (Fin p), Sum.inr (Sum.inl (ℓ, x)) ∈ Φ f ↔ x ∈ f ℓ :=
        fun f ↦ by
          simp only [Φ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
            true_and]
          refine ⟨?_, fun hx ↦ Or.inr ⟨ℓ, x, hx, rfl⟩⟩
          rintro ((hwR₀ | hwU₀) | ⟨ℓ', x', hx', h⟩)
          · rcases Finset.mem_image.mp (hR₀R hwR₀) with ⟨_, _, h'⟩; cases Sum.inr.inj h'
          · rcases Finset.mem_image.mp (hU₀U hwU₀) with ⟨_, _, h'⟩; cases h'
          · simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; exact hx'
      rw [← hmem f₁, hEq, hmem f₂]
    let φ : W ≃ Fin n := Fintype.equivFinOfCardEq hW_card
    have hg_ge : shiftedBinomSum p i A ^ m ≤ maxATransversalsNoIso A r n := by
      calc shiftedBinomSum p i A ^ m = #choices := hchoices_card.symm
        _ ≤ aTransversalCount H₀ A := by
            rw [aTransversalCount_def]; exact Finset.card_le_card_of_injOn Φ hΦ_mem hΦ_inj
        _ = aTransversalCount (H₀.mapEquiv φ) A := (aTransversalCount_mapEquiv φ H₀ A).symm
        _ ≤ maxATransversalsNoIso A r n :=
            aTransversalCount_le_maxATransversalsNoIso_fin
              ((hasNoIsolatedVertices_mapEquiv_iff φ H₀).mpr hH₀)
    have hsub_le : (n : ℝ) ≤ (2 * r : ℕ) + (m * p : ℕ) := by
      exact_mod_cast (show n ≤ 2 * r + m * p by omega)
    push_cast at hsub_le
    have hp_pos_real : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
    have hmul_div : (m : ℝ) = ((m : ℝ) * (p : ℝ)) / (p : ℝ) :=
      (mul_div_cancel_right₀ _ hp_pos_real.ne').symm
    have hexp_le : (n : ℝ) / (p : ℝ) ≤ (2 * (r : ℝ)) / (p : ℝ) + (m : ℝ) := by
      rw [hmul_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hp_pos_real.le
    calc (shiftedBinomSum p i A : ℝ) ^ ((n : ℝ) / (p : ℝ))
        ≤ (shiftedBinomSum p i A : ℝ) ^ ((2 * (r : ℝ)) / (p : ℝ) + (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos) hexp_le
      _ = (shiftedBinomSum p i A : ℝ) ^ ((2 * (r : ℝ)) / (p : ℝ)) *
            (shiftedBinomSum p i A : ℝ) ^ m := by
          rw [Real.rpow_add (by positivity), Real.rpow_natCast]
      _ ≤ (shiftedBinomSum p i A : ℝ) ^ ((2 * (r : ℝ)) / (p : ℝ)) *
            (maxATransversalsNoIso A r n : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hg_ge) (by positivity)
  refine Asymptotics.IsBigO.of_bound ((shiftedBinomSum p i A : ℝ) ^ ((2 * (r : ℝ)) / (p : ℝ))) ?_
  rw [Filter.eventually_atTop]
  exact ⟨2 * r, fun n hn ↦ by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hlower n hn⟩

private lemma aTransversalCount_eq_one_of_forall_ge {r n : ℕ} {A : Set ℕ}
    {H : UniformHypergraph r (Fin n)} (hH : HasNoIsolatedVertices H)
    (hrA : r ∈ A) (hall : ∀ a ∈ A, r ≤ a) : aTransversalCount H A = 1 := by
  have hsub : aTransversalFinsets H A = {Finset.univ} := by
    ext S; simp only [mem_aTransversalFinsets_iff, Finset.mem_singleton]
    refine ⟨fun hS ↦ Finset.eq_univ_of_forall fun v ↦ ?_,
      fun hEq ↦ hEq ▸ isATransversal_univ_of_mem hrA⟩
    obtain ⟨e, he, hve⟩ := (hasNoIsolatedVertices_iff.mp hH) v
    have hge : r ≤ #(e ∩ S) := hall _ ((isATransversal_iff_card_inter.mp hS) e he)
    have heq : e ∩ S = e := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      ((H.edge_card e he).trans_le hge)
    exact (Finset.mem_inter.mp (heq ▸ hve)).2
  rw [aTransversalCount_def, hsub, Finset.card_singleton]

/-- Order of magnitude of `g_A^{(r)}(n)`: if `(p, i)` (`1 ≤ p ≤ r`, `i ≤ r - p`) maximizes
`shiftedBinomSum q j A ^ (1 / q)` over all `1 ≤ q ≤ r` and `j ≤ r - q`, then
`(fun n ↦ (maxATransversalsNoIso A r n : ℝ)) =Θ[Filter.atTop]
  (fun n ↦ (shiftedBinomSum p i A : ℝ) ^ ((n : ℝ) / (p : ℝ)))`. -/
theorem maxATransversalsNoIso_isTheta {r p i : ℕ} {A : Set ℕ}
    (hr : 1 ≤ r) (hp1 : 1 ≤ p) (hpr : p ≤ r) (hi : i ≤ r - p)
    (hmax : ∀ q j : ℕ, 1 ≤ q → q ≤ r → j ≤ r - q →
      (shiftedBinomSum q j A : ℝ) ^ (1 / (q : ℝ)) ≤
        (shiftedBinomSum p i A : ℝ) ^ (1 / (p : ℝ))) :
    (fun n : ℕ ↦ (maxATransversalsNoIso A r n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (shiftedBinomSum p i A : ℝ) ^ ((n : ℝ) / (p : ℝ))) := by
  by_cases h0 : shiftedBinomSum p i A = 0
  · have hgt := forall_gt_of_shiftedBinomSum_eq_zero hr hp1 hmax h0
    have hev : (fun n : ℕ ↦ (maxATransversalsNoIso A r n : ℝ)) =ᶠ[Filter.atTop]
        (fun n : ℕ ↦ (shiftedBinomSum p i A : ℝ) ^ ((n : ℝ) / (p : ℝ))) := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨Set.Ici r, Filter.mem_atTop r, fun n hn ↦ ?_⟩
      have hrn : r ≤ n := hn
      have hg0 : maxATransversalsNoIso A r n = 0 := by
        rw [← Nat.le_zero, maxATransversalsNoIso_le_iff]
        intro H hH; rw [Nat.le_zero, aTransversalCount_def, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro S hS
        rw [mem_aTransversalFinsets_iff, isATransversal_iff_card_inter] at hS
        obtain ⟨e, he, _⟩ := (hasNoIsolatedVertices_iff.mp hH) ⟨0, by omega⟩
        have hle : #(e ∩ S) ≤ r := (Finset.card_le_card Finset.inter_subset_left).trans_eq
          (H.edge_card e he)
        have hgt_e := hgt #(e ∩ S) (hS e he); omega
      have hexp_ne : (n : ℝ) / (p : ℝ) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
      dsimp only; rw [hg0, h0, Nat.cast_zero, Real.zero_rpow hexp_ne]
    exact hev.isTheta
  · by_cases hex : ∃ a ∈ A, a < r
    · rcases hex with ⟨a, haA, har⟩
      have hpos : 1 ≤ shiftedBinomSum p i A := Nat.pos_of_ne_zero h0
      exact ⟨maxATransversalsNoIso_isTheta_upper hr hp1 hmax hpos,
        maxATransversalsNoIso_isTheta_lower hr hp1 hpr hi haA har hpos⟩
    · obtain ⟨hrA, hall, h1⟩ :=
        mem_r_and_shiftedBinomSum_eq_one_of_not_exists_lt hpr hi h0 hex
      have hev : (fun n : ℕ ↦ (maxATransversalsNoIso A r n : ℝ)) =ᶠ[Filter.atTop]
          (fun n : ℕ ↦ (shiftedBinomSum p i A : ℝ) ^ ((n : ℝ) / (p : ℝ))) := by
        rw [Filter.eventuallyEq_iff_exists_mem]
        refine ⟨Set.Ici r, Filter.mem_atTop r, fun n hn ↦ ?_⟩
        have hrn : r ≤ n := hn
        have hg1 : maxATransversalsNoIso A r n = 1 :=
          (maxATransversalsNoIso_eq_iff (Or.inl ⟨hr, hrn⟩)).mpr
            ⟨fun _ hH ↦ (aTransversalCount_eq_one_of_forall_ge hH hrA hall).le,
              UniformHypergraph.complete r (Fin n), hasNoIsolatedVertices_complete hr (by simpa),
              aTransversalCount_eq_one_of_forall_ge (hasNoIsolatedVertices_complete hr (by simpa))
                hrA hall⟩
        dsimp only; rw [hg1, h1, Nat.cast_one, Real.one_rpow]
      exact hev.isTheta

end OrderOfMagnitude

/-! ### 3. Exact Parity Bounds -/

section ParityBounds

/-- The set of even natural numbers. -/
def evenNatSet : Set ℕ := {m : ℕ | Even m}

lemma evenNatSet_def : evenNatSet = {m : ℕ | Even m} := by rfl

@[simp, grind =] lemma mem_evenNatSet_iff {m : ℕ} : m ∈ evenNatSet ↔ Even m := Iff.rfl

/-- The set of odd natural numbers. -/
def oddNatSet : Set ℕ := {m : ℕ | Odd m}

lemma oddNatSet_def : oddNatSet = {m : ℕ | Odd m} := by rfl

@[simp, grind =] lemma mem_oddNatSet_iff {m : ℕ} : m ∈ oddNatSet ↔ Odd m := Iff.rfl

private lemma card_powerset_filter_parity {V : Type*} {Q : Finset V} (hq : 1 ≤ #Q)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ n, P (n + 1) ↔ ¬ P n) :
    #(Q.powerset.filter fun S ↦ P #S) = 2 ^ (#Q - 1) := by
  classical
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hq
  let Q' := Q.erase x₀
  have hQ'_card : #Q' = #Q - 1 := Finset.card_erase_of_mem hx₀
  rw [← hQ'_card, ← Finset.card_powerset]
  refine Eq.symm (Finset.card_bij (fun T _ ↦ if P #T then T else insert x₀ T) ?_ ?_ ?_)
  · intro T hT
    have hTQ' : T ⊆ Q' := Finset.mem_powerset.mp hT
    have hx₀T : x₀ ∉ T := fun h ↦ Finset.notMem_erase x₀ Q (hTQ' h)
    rw [Finset.mem_filter, Finset.mem_powerset]
    split_ifs with hPT
    · exact ⟨hTQ'.trans (Finset.erase_subset x₀ Q), hPT⟩
    · refine ⟨Finset.insert_subset hx₀ (hTQ'.trans (Finset.erase_subset x₀ Q)), ?_⟩
      rw [Finset.card_insert_of_notMem hx₀T]
      exact (hP #T).mpr hPT
  · intro T₁ hT₁ T₂ hT₂ hEq
    have hx₁ : x₀ ∉ T₁ := fun h ↦ Finset.notMem_erase x₀ Q ((Finset.mem_powerset.mp hT₁) h)
    have hx₂ : x₀ ∉ T₂ := fun h ↦ Finset.notMem_erase x₀ Q ((Finset.mem_powerset.mp hT₂) h)
    have herase : ∀ T : Finset V, x₀ ∉ T → (if P #T then T else insert x₀ T).erase x₀ = T :=
      fun T hxT ↦ by split_ifs; exacts [Finset.erase_eq_of_notMem hxT, Finset.erase_insert hxT]
    simpa [herase T₁ hx₁, herase T₂ hx₂] using congrArg (fun S ↦ S.erase x₀) hEq
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSQ, hPS⟩
    rw [Finset.mem_powerset] at hSQ
    refine ⟨S.erase x₀, Finset.mem_powerset.mpr (Finset.erase_subset_erase x₀ hSQ), ?_⟩
    by_cases hxS : x₀ ∈ S
    · have hcard : #(S.erase x₀) + 1 = #S := Finset.card_erase_add_one hxS
      have hnotP : ¬ P #(S.erase x₀) := (hP #(S.erase x₀)).mp (hcard ▸ hPS)
      split_ifs
      exact Finset.insert_erase hxS
    · rw [Finset.erase_eq_of_notMem hxS]
      split_ifs; rfl

private lemma even_add_one_iff (n : ℕ) : Even (n + 1) ↔ ¬ Even n := Nat.even_add_one

private lemma odd_add_one_iff (n : ℕ) : Odd (n + 1) ↔ ¬ Odd n :=
  ⟨fun h hn ↦ (Nat.not_even_iff_odd.mpr h) hn.add_one,
    fun hn ↦ (Nat.not_odd_iff_even.mp hn).add_one⟩

/-- For every `1 ≤ q` and `i₀ : ℕ`, `shiftedBinomSum q i₀ evenNatSet = 2 ^ (q - 1)`. -/
theorem shiftedBinomSum_evenNatSet {q : ℕ} (hq : 1 ≤ q) (i₀ : ℕ) :
    shiftedBinomSum q i₀ evenNatSet = 2 ^ (q - 1) := by
  classical
  have hcard : #(Finset.range q) = q := Finset.card_range q
  rw [← card_powerset_filter_mem_shiftedSet hcard]
  rcases Nat.even_or_odd i₀ with hi_ev | hi_od
  · have hfilt : (Finset.range q).powerset.filter (fun H ↦ #H ∈ shiftedSet evenNatSet i₀) =
        (Finset.range q).powerset.filter fun H ↦ Even #H := Finset.filter_congr fun H _ ↦ by
      simp [mem_shiftedSet_iff, mem_evenNatSet_iff, Nat.even_add, hi_ev]
    rw [hfilt, card_powerset_filter_parity (by rwa [hcard]) Even even_add_one_iff, hcard]
  · have hnot : ¬ Even i₀ := Nat.not_even_iff_odd.mpr hi_od
    have hfilt : (Finset.range q).powerset.filter (fun H ↦ #H ∈ shiftedSet evenNatSet i₀) =
        (Finset.range q).powerset.filter fun H ↦ Odd #H := Finset.filter_congr fun H _ ↦ by
      simp [mem_shiftedSet_iff, mem_evenNatSet_iff, Nat.even_add, hnot, Nat.not_even_iff_odd]
    rw [hfilt, card_powerset_filter_parity (by rwa [hcard]) Odd odd_add_one_iff, hcard]

/-- For every `1 ≤ q` and `i₀ : ℕ`, `shiftedBinomSum q i₀ oddNatSet = 2 ^ (q - 1)`. -/
theorem shiftedBinomSum_oddNatSet {q : ℕ} (hq : 1 ≤ q) (i₀ : ℕ) :
    shiftedBinomSum q i₀ oddNatSet = 2 ^ (q - 1) := by
  classical
  have hcard : #(Finset.range q) = q := Finset.card_range q
  rw [← card_powerset_filter_mem_shiftedSet hcard]
  rcases Nat.even_or_odd i₀ with hi_ev | hi_od
  · have hfilt : (Finset.range q).powerset.filter (fun H ↦ #H ∈ shiftedSet oddNatSet i₀) =
        (Finset.range q).powerset.filter fun H ↦ Odd #H := Finset.filter_congr fun H _ ↦ by
      simp [mem_shiftedSet_iff, mem_oddNatSet_iff, Nat.odd_add, hi_ev]
    rw [hfilt, card_powerset_filter_parity (by rwa [hcard]) Odd odd_add_one_iff, hcard]
  · have hnot : ¬ Even i₀ := Nat.not_even_iff_odd.mpr hi_od
    have hfilt : (Finset.range q).powerset.filter (fun H ↦ #H ∈ shiftedSet oddNatSet i₀) =
        (Finset.range q).powerset.filter fun H ↦ Even #H := Finset.filter_congr fun H _ ↦ by
      simp [mem_shiftedSet_iff, mem_oddNatSet_iff, Nat.odd_add, hnot, Nat.not_odd_iff_even]
    rw [hfilt, card_powerset_filter_parity (by rwa [hcard]) Even even_add_one_iff, hcard]

private lemma parity_div_exp_le {r q n : ℕ} (hr : 1 ≤ r) (hq1 : 1 ≤ q) (hqr : q ≤ r)
    (hqn : q ≤ n) : ((r - 1) * (n - q)) / r + (q - 1) ≤ ((r - 1) * n) / r := by
  rw [← Nat.add_mul_div_left _ _ hr]
  refine Nat.div_le_div_right ?_
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq1
  obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le hqn
  have hn_eq : n = n' + (q' + 1) := by omega
  have hq'r' : q' ≤ r' := by omega
  rw [hn_eq]; simp only [Nat.add_sub_cancel]; nlinarith

private def singleEdgeHypergraph (r : ℕ) : UniformHypergraph r (Fin r) where
  edges := {Finset.univ}
  edge_card e he := by rw [Finset.mem_singleton.mp he, Finset.card_univ, Fintype.card_fin]

private lemma hasNoIsolatedVertices_singleEdgeHypergraph (r : ℕ) :
    HasNoIsolatedVertices (singleEdgeHypergraph r) := by
  rw [hasNoIsolatedVertices_iff]
  exact fun v ↦ ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ v⟩

private lemma aTransversalCount_singleEdgeHypergraph (r : ℕ) (A : Set ℕ) :
    aTransversalCount (singleEdgeHypergraph r) A = shiftedBinomSum r 0 A := by
  classical
  have hfilt : aTransversalFinsets (singleEdgeHypergraph r) A =
      (Finset.univ : Finset (Fin r)).powerset.filter fun S ↦ #S ∈ shiftedSet A 0 := by
    ext S
    rw [mem_aTransversalFinsets_iff, isATransversal_iff_card_inter, Finset.mem_filter,
      Finset.mem_powerset]
    simp only [singleEdgeHypergraph, Finset.mem_singleton, forall_eq, Finset.univ_inter,
      shiftedSet_zero, Finset.subset_univ, true_and]
  rw [aTransversalCount_def, hfilt]
  exact card_powerset_filter_mem_shiftedSet (Finset.card_fin r)

private def disjointUnionHypergraph (r : ℕ) : (k : ℕ) → UniformHypergraph r (Fin (k * r))
  | 0 => UniformHypergraph.empty r (Fin (0 * r))
  | k + 1 =>
    (disjSumHypergraph (disjointUnionHypergraph r k) (singleEdgeHypergraph r)).mapEquiv
      (finSumFinEquiv.trans (finCongr (Nat.succ_mul k r).symm))

private lemma hasNoIsolatedVertices_disjointUnionHypergraph (r k : ℕ) :
    HasNoIsolatedVertices (disjointUnionHypergraph r k) := by
  induction k with
  | zero =>
    have : IsEmpty (Fin (0 * r)) := ⟨fun x ↦ by have := x.isLt; simp at this⟩
    exact hasNoIsolatedVertices_of_isEmpty _
  | succ k ih =>
    change HasNoIsolatedVertices
      ((disjSumHypergraph (disjointUnionHypergraph r k) (singleEdgeHypergraph r)).mapEquiv _)
    rw [hasNoIsolatedVertices_mapEquiv_iff, hasNoIsolatedVertices_disjSumHypergraph_iff]
    exact ⟨ih, hasNoIsolatedVertices_singleEdgeHypergraph r⟩

private lemma aTransversalCount_disjointUnionHypergraph (r k : ℕ) (A : Set ℕ)
    (hsingle : shiftedBinomSum r 0 A = 2 ^ (r - 1)) :
    aTransversalCount (disjointUnionHypergraph r k) A = 2 ^ (k * (r - 1)) := by
  induction k with
  | zero =>
    rw [disjointUnionHypergraph, aTransversalCount_empty_hypergraph, Fintype.card_fin,
      Nat.zero_mul, Nat.zero_mul, pow_zero]
  | succ k ih =>
    change aTransversalCount
      ((disjSumHypergraph (disjointUnionHypergraph r k) (singleEdgeHypergraph r)).mapEquiv _) A = _
    rw [aTransversalCount_mapEquiv, aTransversalCount_disjSumHypergraph, ih,
      aTransversalCount_singleEdgeHypergraph, hsingle, Nat.succ_mul, pow_add]

private def twoEdgeOverlapHypergraph (r b : ℕ) (hbr : b < r) :
    UniformHypergraph r ((Fin (r - b) ⊕ Fin b) ⊕ Fin b) where
  edges :=
    {Finset.univ.image Sum.inl,
      (Finset.univ.image fun x : Fin (r - b) ↦ Sum.inl (Sum.inl x)) ∪
        Finset.univ.image Sum.inr}
  edge_card e he := by
    rcases Finset.mem_insert.mp he with rfl | he₂
    · rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
        Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
    · rw [Finset.mem_singleton.mp he₂]
      have hdisj : Disjoint
          (Finset.univ.image fun x : Fin (r - b) ↦
            (Sum.inl (Sum.inl x) : (Fin (r - b) ⊕ Fin b) ⊕ Fin b))
          (Finset.univ.image Sum.inr) := Finset.disjoint_left.mpr fun _ hw₁ hw₂ ↦ by
        rcases Finset.mem_image.mp hw₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hw₂ with ⟨_, _, h⟩; cases h
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)),
        Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]; omega

private lemma hasNoIsolatedVertices_twoEdgeOverlapHypergraph {r b : ℕ} (hbr : b < r) :
    HasNoIsolatedVertices (twoEdgeOverlapHypergraph r b hbr) := by
  rw [hasNoIsolatedVertices_iff]
  rintro (x | y)
  · exact ⟨Finset.univ.image Sum.inl, Finset.mem_insert_self _ _,
      Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
  · exact ⟨(Finset.univ.image fun z : Fin (r - b) ↦ Sum.inl (Sum.inl z)) ∪
        Finset.univ.image Sum.inr,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩)⟩

private lemma aTransversalCount_twoEdgeOverlapHypergraph {r b : ℕ} (hbr : b < r) (A : Set ℕ)
    (hsh : ∀ q i₀ : ℕ, 1 ≤ q → q ≤ r → shiftedBinomSum q i₀ A = 2 ^ (q - 1)) (hb1 : 1 ≤ b) :
    aTransversalCount (twoEdgeOverlapHypergraph r b hbr) A = 2 ^ (r - 1) * 2 ^ (b - 1) := by
  classical
  let W₁ := Fin (r - b) ⊕ Fin b
  let H := twoEdgeOverlapHypergraph r b hbr
  let E₁ : Finset (W₁ ⊕ Fin b) := Finset.univ.image Sum.inl
  let E₂ : Finset (W₁ ⊕ Fin b) :=
    (Finset.univ.image fun x : Fin (r - b) ↦ Sum.inl (Sum.inl x)) ∪ Finset.univ.image Sum.inr
  let π₁ : Finset (W₁ ⊕ Fin b) → Finset W₁ := fun S ↦ S.preimage Sum.inl Sum.inl_injective.injOn
  let π₂ : Finset (W₁ ⊕ Fin b) → Finset (Fin b) :=
    fun S ↦ S.preimage Sum.inr Sum.inr_injective.injOn
  let F₁ : Finset (Finset W₁) :=
    (Finset.univ : Finset W₁).powerset.filter fun T ↦ #T ∈ shiftedSet A 0
  have hF₁_card : #F₁ = 2 ^ (r - 1) := by
    have hcard : #(Finset.univ : Finset W₁) = r := by
      rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
    rw [card_powerset_filter_mem_shiftedSet hcard, hsh r 0 (by omega) le_rfl]
  let embInlInl : Fin (r - b) ↪ W₁ ⊕ Fin b :=
    (Function.Embedding.inl : Fin (r - b) ↪ W₁).trans Function.Embedding.inl
  have hinter₁ : ∀ S, E₁ ∩ S = (π₁ S).map Function.Embedding.inl := fun S ↦ by
    ext (x | y) <;> simp [E₁, π₁]
  have hinter₂ : ∀ S, E₂ ∩ S =
      ((π₁ S).preimage Sum.inl Sum.inl_injective.injOn).map embInlInl ∪
      (π₂ S).map Function.Embedding.inr := fun S ↦ by
    ext ((a | c) | y) <;> simp [E₂, π₁, π₂, embInlInl]
  have hdisj₂ : ∀ S, Disjoint (((π₁ S).preimage Sum.inl Sum.inl_injective.injOn).map embInlInl)
      ((π₂ S).map Function.Embedding.inr) := fun S ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨_, _, h⟩; cases h
  have hmem_iff : ∀ S, S ∈ aTransversalFinsets H A ↔
      π₁ S ∈ F₁ ∧ #(π₂ S) ∈ shiftedSet A #((π₁ S).preimage Sum.inl Sum.inl_injective.injOn) := by
    intro S
    rw [mem_aTransversalFinsets_iff, isATransversal_iff_card_inter]
    simp only [H, twoEdgeOverlapHypergraph, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, F₁, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and, mem_shiftedSet_iff, add_zero]
    change (#(E₁ ∩ S) ∈ A ∧ #(E₂ ∩ S) ∈ A) ↔ _
    rw [hinter₁ S, hinter₂ S, Finset.card_map, Finset.card_union_of_disjoint (hdisj₂ S),
      Finset.card_map, Finset.card_map, add_comm]
  rw [aTransversalCount_def,
    Finset.card_eq_sum_card_fiberwise (f := π₁) (t := F₁) fun S hS ↦ ((hmem_iff S).mp hS).1]
  have hfib : ∀ T ∈ F₁, #((aTransversalFinsets H A).filter fun S ↦ π₁ S = T) = 2 ^ (b - 1) := by
    intro T hT
    let iT : ℕ := #(T.preimage Sum.inl Sum.inl_injective.injOn)
    let F₂ : Finset (Finset (Fin b)) :=
      (Finset.univ : Finset (Fin b)).powerset.filter fun S₂ ↦ #S₂ ∈ shiftedSet A iT
    have hF₂_card : #F₂ = 2 ^ (b - 1) := by
      rw [card_powerset_filter_mem_shiftedSet (Finset.card_fin b), hsh b iT hb1 hbr.le]
    rw [← hF₂_card]
    refine Finset.card_bij (fun S _ ↦ π₂ S) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSA, hπ₁⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      dsimp only [iT]; rw [← hπ₁]; exact ((hmem_iff S).mp hSA).2
    · intro S₁ hS₁ S₂ hS₂ hEq
      have hπ₁ : π₁ S₁ = π₁ S₂ :=
        (Finset.mem_filter.mp hS₁).2.trans (Finset.mem_filter.mp hS₂).2.symm
      ext (x | y)
      · exact Finset.ext_iff.mp hπ₁ x |> fun h ↦ by simpa [π₁] using h
      · exact Finset.ext_iff.mp hEq y |> fun h ↦ by simpa [π₂] using h
    · intro S₂ hS₂
      refine ⟨T.disjSum S₂, Finset.mem_filter.mpr ⟨(hmem_iff _).mpr ?_, ?_⟩, ?_⟩
      · have hπ₁ : π₁ (T.disjSum S₂) = T := by ext x; simp [π₁]
        have hπ₂ : π₂ (T.disjSum S₂) = S₂ := by ext y; simp [π₂]
        rw [hπ₁, hπ₂]; exact ⟨hT, (Finset.mem_filter.mp hS₂).2⟩
      · ext x; simp [π₁]
      · ext y; simp [π₂]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hF₁_card]

private lemma maxATransversalsNoIso_eq_of_shiftedBinomSum {r n : ℕ} {A : Set ℕ}
    (hr : 1 ≤ r) (hn : r ≤ n)
    (hsh : ∀ q i₀ : ℕ, 1 ≤ q → q ≤ r → shiftedBinomSum q i₀ A = 2 ^ (q - 1)) :
    maxATransversalsNoIso A r n = 2 ^ (((r - 1) * n) / r) := by
  have hupper : ∀ m : ℕ, r ≤ m → maxATransversalsNoIso A r m ≤ 2 ^ (((r - 1) * m) / r) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hrm
      rw [maxATransversalsNoIso_le_iff]
      intro H hH
      have hne : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
      obtain ⟨q, U, H', H₁, hq1, hqr, hcardU, hH', _, hzero, _, hsum_le⟩ :=
        aTransversalCount_le_sum_fiber_of_hasNoIsolatedVertices H hH A
      have hcount_le : aTransversalCount H A ≤ aTransversalCount H' A * 2 ^ (q - 1) := by
        refine hsum_le.trans_eq ?_
        rw [Finset.sum_congr rfl fun T _ ↦ hsh q _ hq1 hqr, Finset.sum_const, aTransversalCount_def,
          smul_eq_mul]
      by_cases hm_eq : m - q = 0
      · have hqr_eq : q = r := hzero (by simpa using hm_eq)
        have hcard_zero : Fintype.card {w : Fin m // w ∈ U} = 0 := by simpa [hm_eq] using hcardU
        have hH'_le : aTransversalCount H' A ≤ 1 := by
          simpa [hcard_zero] using aTransversalCount_le_two_pow H' A
        have hm_r : m = r := by omega
        calc aTransversalCount H A ≤ 1 * 2 ^ (q - 1) :=
              hcount_le.trans (Nat.mul_le_mul_right _ hH'_le)
          _ = 2 ^ (((r - 1) * m) / r) := by rw [one_mul, hqr_eq, hm_r, Nat.mul_div_left _ hr]
      · have hcard_pos : 1 ≤ Fintype.card {w : Fin m // w ∈ U} := by
          rw [hcardU, Fintype.card_fin]; omega
        have hr_sub : r ≤ m - q := by
          by_contra hlt
          exact not_hasNoIsolatedVertices_of_card_lt hcard_pos
            (by rw [hcardU, Fintype.card_fin]; omega) H' hH'
        have hH'_le : aTransversalCount H' A ≤ maxATransversalsNoIso A r (m - q) := by
          have hle := aTransversalCount_le_maxATransversalsNoIso (A := A) hH'
          rwa [hcardU, Fintype.card_fin] at hle
        calc aTransversalCount H A ≤ maxATransversalsNoIso A r (m - q) * 2 ^ (q - 1) :=
              hcount_le.trans (Nat.mul_le_mul_right _ hH'_le)
          _ ≤ 2 ^ (((r - 1) * (m - q)) / r) * 2 ^ (q - 1) :=
              Nat.mul_le_mul_right _ (ih (m - q) (by omega) hr_sub)
          _ = 2 ^ (((r - 1) * (m - q)) / r + (q - 1)) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ (((r - 1) * m) / r) :=
              Nat.pow_le_pow_right (by omega) (parity_div_exp_le hr hq1 hqr (by omega))
  refine le_antisymm (hupper n hn) ?_
  let a : ℕ := n / r
  let b : ℕ := n % r
  have ha_pos : 1 ≤ a := Nat.div_pos hn hr
  have hb_lt : b < r := Nat.mod_lt n hr
  have hab : a * r + b = n := by simpa [mul_comm] using Nat.div_add_mod n r
  by_cases hb0 : b = 0
  · have hn_eq : n = a * r := by omega
    have hexp : ((r - 1) * n) / r = a * (r - 1) := by
      rw [hn_eq, ← mul_assoc, Nat.mul_div_cancel _ hr, mul_comm]
    let φ : Fin (a * r) ≃ Fin n := finCongr hn_eq.symm
    let H := (disjointUnionHypergraph r a).mapEquiv φ
    have hH : HasNoIsolatedVertices H :=
      (hasNoIsolatedVertices_mapEquiv_iff φ _).mpr
        (hasNoIsolatedVertices_disjointUnionHypergraph r a)
    have hcount : aTransversalCount H A = 2 ^ (a * (r - 1)) := by
      rw [aTransversalCount_mapEquiv]
      exact aTransversalCount_disjointUnionHypergraph r a A (hsh r 0 hr le_rfl)
    rw [hexp, ← hcount]; exact aTransversalCount_le_maxATransversalsNoIso_fin hH
  · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
    have hexp : ((r - 1) * n) / r = a * (r - 1) + (b - 1) := by
      have hnum : (r - 1) * n = (r - b) + (a * (r - 1) + (b - 1)) * r := by
        zify [hr, hb1, hb_lt.le]
        rw [← hab]; push_cast; ring
      rw [hnum, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (by omega), zero_add]
    have hcard_eq : (a - 1) * r + (r - b + b + b) = n := by
      have ha_mul : (a - 1) * r + r = a * r := by
        conv_rhs => rw [← Nat.sub_add_cancel ha_pos, Nat.add_mul, one_mul]
      omega
    let H := disjSumHypergraph (disjointUnionHypergraph r (a - 1))
      (twoEdgeOverlapHypergraph r b hb_lt)
    let φ : (Fin ((a - 1) * r) ⊕ ((Fin (r - b) ⊕ Fin b) ⊕ Fin b)) ≃ Fin n :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, Fintype.card_fin, hcard_eq])
    have hH : HasNoIsolatedVertices (H.mapEquiv φ) := by
      rw [hasNoIsolatedVertices_mapEquiv_iff, hasNoIsolatedVertices_disjSumHypergraph_iff]
      exact ⟨hasNoIsolatedVertices_disjointUnionHypergraph r (a - 1),
        hasNoIsolatedVertices_twoEdgeOverlapHypergraph hb_lt⟩
    have hcount : aTransversalCount (H.mapEquiv φ) A = 2 ^ (a * (r - 1) + (b - 1)) := by
      rw [aTransversalCount_mapEquiv, aTransversalCount_disjSumHypergraph,
        aTransversalCount_disjointUnionHypergraph r (a - 1) A (hsh r 0 hr le_rfl),
        aTransversalCount_twoEdgeOverlapHypergraph hb_lt A hsh hb1, ← pow_add, ← pow_add]
      congr 1
      have hmul : (a - 1) * (r - 1) + (r - 1) = a * (r - 1) := by
        conv_rhs => rw [← Nat.sub_add_cancel ha_pos, Nat.add_mul, one_mul]
      omega
    rw [hexp, ← hcount]; exact aTransversalCount_le_maxATransversalsNoIso_fin hH

/-- Exact parity formula for even transversals: for all `1 ≤ r ≤ n`,
`g_{\mathrm{even}}^{(r)}(n) = 2 ^ (((r - 1) * n) / r)`. -/
theorem maxATransversalsNoIso_evenNatSet {r n : ℕ} (hr : 1 ≤ r) (hn : r ≤ n) :
    maxATransversalsNoIso evenNatSet r n = 2 ^ (((r - 1) * n) / r) :=
  maxATransversalsNoIso_eq_of_shiftedBinomSum hr hn fun _ i₀ hq _ ↦ shiftedBinomSum_evenNatSet hq i₀

/-- Exact parity formula for odd transversals: for all `1 ≤ r ≤ n`,
`g_{\mathrm{odd}}^{(r)}(n) = 2 ^ (((r - 1) * n) / r)`. -/
theorem maxATransversalsNoIso_oddNatSet {r n : ℕ} (hr : 1 ≤ r) (hn : r ≤ n) :
    maxATransversalsNoIso oddNatSet r n = 2 ^ (((r - 1) * n) / r) :=
  maxATransversalsNoIso_eq_of_shiftedBinomSum hr hn fun _ i₀ hq _ ↦ shiftedBinomSum_oddNatSet hq i₀

/-- For all `1 ≤ r ≤ n`, the maximum number of even transversals equals the maximum number of
odd transversals. -/
theorem maxATransversalsNoIso_evenNatSet_eq_oddNatSet {r n : ℕ} (hr : 1 ≤ r) (hn : r ≤ n) :
    maxATransversalsNoIso evenNatSet r n = maxATransversalsNoIso oddNatSet r n := by
  rw [maxATransversalsNoIso_evenNatSet hr hn, maxATransversalsNoIso_oddNatSet hr hn]

private lemma floor_sub_one_div_mul_eq {r n : ℕ} (hr : 1 ≤ r) :
    ⌊(((r : ℝ) - 1) / (r : ℝ)) * (n : ℝ)⌋₊ = ((r - 1) * n) / r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hcast : (((r - 1) * n : ℕ) : ℝ) = ((r : ℝ) - 1) * (n : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one]
  rw [div_mul_eq_mul_div, Nat.floor_eq_iff (div_nonneg (mul_nonneg hr1_nn (Nat.cast_nonneg n))
    hr_pos.le), le_div_iff₀ hr_pos, div_lt_iff₀ hr_pos, ← hcast]
  refine ⟨?_, ?_⟩
  · exact_mod_cast Nat.div_mul_le_self ((r - 1) * n) r
  · have hlt : (r - 1) * n < (((r - 1) * n) / r + 1) * r := by
      rw [mul_comm _ r]; exact Nat.lt_mul_div_succ ((r - 1) * n) hr
    exact_mod_cast hlt

/-- Real-floor form of the even transversal bound:
`g_{\mathrm{even}}^{(r)}(n) = 2 ^ ⌊((r - 1) / r) * n⌋₊` for `1 ≤ r ≤ n`. -/
theorem maxATransversalsNoIso_evenNatSet_eq_two_pow_floor {r n : ℕ} (hr : 1 ≤ r) (hn : r ≤ n) :
    maxATransversalsNoIso evenNatSet r n = 2 ^ ⌊(((r : ℝ) - 1) / (r : ℝ)) * (n : ℝ)⌋₊ := by
  rw [floor_sub_one_div_mul_eq hr, maxATransversalsNoIso_evenNatSet hr hn]

/-- Real-floor form of the odd transversal bound:
`g_{\mathrm{odd}}^{(r)}(n) = 2 ^ ⌊((r - 1) / r) * n⌋₊` for `1 ≤ r ≤ n`. -/
theorem maxATransversalsNoIso_oddNatSet_eq_two_pow_floor {r n : ℕ} (hr : 1 ≤ r) (hn : r ≤ n) :
    maxATransversalsNoIso oddNatSet r n = 2 ^ ⌊(((r : ℝ) - 1) / (r : ℝ)) * (n : ℝ)⌋₊ := by
  rw [floor_sub_one_div_mul_eq hr, maxATransversalsNoIso_oddNatSet hr hn]

end ParityBounds

/-! ### 4. Monotonicity and Cone Bounds for `{0, ..., a}`-Transversals -/

section IicMonotonicity

/-- The `k`-shadow of an `r`-uniform hypergraph `H`: its hyperedges are all `k`-element subsets of
hyperedges of `H`. -/
def kShadow {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) (k : ℕ) :
    UniformHypergraph k V where
  edges := H.edges.biUnion fun e ↦ e.powersetCard k
  edge_card e' he' := by
    rcases Finset.mem_biUnion.mp he' with ⟨_, _, he'e⟩
    exact (Finset.mem_powersetCard.mp he'e).2

lemma kShadow_def {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) (k : ℕ) :
    kShadow H k =
      ⟨H.edges.biUnion fun e ↦ e.powersetCard k, fun _ he' ↦ by
        rcases Finset.mem_biUnion.mp he' with ⟨_, _, he'e⟩
        exact (Finset.mem_powersetCard.mp he'e).2⟩ := by rfl

lemma edges_kShadow {r : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph r V) (k : ℕ) :
    (kShadow H k).edges = H.edges.biUnion fun e ↦ e.powersetCard k := by rfl

@[simp, grind =] lemma mem_kShadow_edges_iff {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {k : ℕ} {e' : Finset V} :
    e' ∈ (kShadow H k).edges ↔ ∃ e ∈ H.edges, e' ⊆ e ∧ #e' = k := by
  simp only [edges_kShadow, Finset.mem_biUnion, Finset.mem_powersetCard]

/-- If `1 ≤ k ≤ r` and `H` has no isolated vertices, then `kShadow H k` has no isolated
vertices. -/
theorem hasNoIsolatedVertices_kShadow {r k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (hk1 : 1 ≤ k) (hkr : k ≤ r) (hH : HasNoIsolatedVertices H) :
    HasNoIsolatedVertices (kShadow H k) := by
  rw [hasNoIsolatedVertices_iff]
  intro v
  obtain ⟨e, he, hve⟩ := (hasNoIsolatedVertices_iff.mp hH) v
  obtain ⟨Y, hYe, hYcard⟩ := Finset.exists_subset_card_eq
    (show k - 1 ≤ #(e.erase v) by rw [Finset.card_erase_of_mem hve, H.edge_card e he]; omega)
  have hvY : v ∉ Y := fun h ↦ Finset.notMem_erase v e (hYe h)
  refine ⟨insert v Y, mem_kShadow_edges_iff.mpr ⟨e, he,
    Finset.insert_subset hve (hYe.trans (Finset.erase_subset v e)), ?_⟩,
    Finset.mem_insert_self v Y⟩
  rw [Finset.card_insert_of_notMem hvY, hYcard]; omega

/-- For `a < k ≤ r`, a vertex subset `S` is a `{0, ..., a}`-transversal of `H` iff it is a
`{0, ..., a}`-transversal of `kShadow H k`. -/
theorem isATransversal_kShadow_Iic_iff {a k r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (hak : a < k) (hkr : k ≤ r) {S : Finset V} :
    IsATransversal H (Set.Iic a) S ↔ IsATransversal (kShadow H k) (Set.Iic a) S := by
  rw [isATransversal_iff_card_inter, isATransversal_iff_card_inter]
  constructor
  · intro hS e' he'
    obtain ⟨e, he, he'e, _⟩ := mem_kShadow_edges_iff.mp he'
    exact Set.mem_Iic.mpr
      ((Finset.card_le_card (Finset.inter_subset_inter he'e Finset.Subset.rfl)).trans
        (Set.mem_Iic.mp (hS e he)))
  · intro hS e he
    by_contra hgt
    have hge : a + 1 ≤ #(e ∩ S) := Nat.lt_of_not_ge hgt
    obtain ⟨X, hXeS, hXcard⟩ := Finset.exists_subset_card_eq hge
    have hXe : X ⊆ e := hXeS.trans Finset.inter_subset_left
    have hXS : X ⊆ S := hXeS.trans Finset.inter_subset_right
    obtain ⟨Y, hYeX, hYcard⟩ := Finset.exists_subset_card_eq
      (show k - (a + 1) ≤ #(e \ X) by
        rw [Finset.card_sdiff_of_subset hXe, H.edge_card e he, hXcard]; omega)
    have hdisj : Disjoint X Y := Finset.disjoint_of_subset_right hYeX disjoint_sdiff_self_right
    let e' : Finset V := X ∪ Y
    have he'_edges : e' ∈ (kShadow H k).edges := by
      refine mem_kShadow_edges_iff.mpr
        ⟨e, he, Finset.union_subset hXe (hYeX.trans Finset.sdiff_subset), ?_⟩
      rw [Finset.card_union_of_disjoint hdisj, hXcard, hYcard]; omega
    have hle_a : #(e' ∩ S) ≤ a := Set.mem_Iic.mp (hS e' he'_edges)
    have hX_le : a + 1 ≤ #(e' ∩ S) :=
      hXcard ▸ Finset.card_le_card (Finset.subset_inter Finset.subset_union_left hXS)
    omega

/-- For `a < k ≤ r`, `S` is a maximal `{0, ..., a}`-transversal of `H` iff it is a maximal
`{0, ..., a}`-transversal of `kShadow H k`. -/
theorem isMaximalATransversal_kShadow_Iic_iff {a k r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (hak : a < k) (hkr : k ≤ r) {S : Finset V} :
    IsMaximalATransversal H (Set.Iic a) S ↔
      IsMaximalATransversal (kShadow H k) (Set.Iic a) S := by
  have heq : IsATransversal H (Set.Iic a) = IsATransversal (kShadow H k) (Set.Iic a) :=
    funext fun _ ↦ propext (isATransversal_kShadow_Iic_iff hak hkr)
  rw [isMaximalATransversal_def, isMaximalATransversal_def, heq]

/-- For `a < k ≤ r`, `H` and `kShadow H k` have the same number of `{0, ..., a}`-transversals. -/
theorem aTransversalCount_kShadow_Iic {a k r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (hak : a < k) (hkr : k ≤ r) :
    aTransversalCount H (Set.Iic a) = aTransversalCount (kShadow H k) (Set.Iic a) := by
  rw [aTransversalCount_def, aTransversalCount_def]
  congr 1; ext S
  simp only [mem_aTransversalFinsets_iff, isATransversal_kShadow_Iic_iff hak hkr]

/-- For `a < k ≤ r`, `H` and `kShadow H k` have the same number of maximal
`{0, ..., a}`-transversals. -/
theorem maximalATransversalCount_kShadow_Iic {a k r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (hak : a < k) (hkr : k ≤ r) :
    maximalATransversalCount H (Set.Iic a) =
      maximalATransversalCount (kShadow H k) (Set.Iic a) := by
  rw [maximalATransversalCount_def, maximalATransversalCount_def]
  congr 1; ext S
  simp only [mem_maximalATransversalFinsets_iff, isMaximalATransversal_kShadow_Iic_iff hak hkr]

/-- Upper monotonicity in uniformity for `g_{\{0, ..., a\}}^{(r)}(n)` when `a < k < r`. -/
theorem maxATransversalsNoIso_Iic_le_of_lt {a k r n : ℕ} (hak : a < k) (hkr : k < r) :
    maxATransversalsNoIso (Set.Iic a) r n ≤ maxATransversalsNoIso (Set.Iic a) k n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · by_cases hlt : n < r
    · rw [maxATransversalsNoIso_eq_zero_of_lt _ (Nat.pos_of_ne_zero hn0) hlt]
      exact Nat.zero_le _
    · rw [maxATransversalsNoIso_le_iff]
      intro H hH
      have hH' := hasNoIsolatedVertices_kShadow (by omega) hkr.le hH
      rw [aTransversalCount_kShadow_Iic H hak hkr.le]
      exact aTransversalCount_le_maxATransversalsNoIso_fin hH'

/-- Upper monotonicity in uniformity for `h_{\{0, ..., a\}}^{(r)}(n)` when `a < k < r`. -/
theorem maxMaximalATransversals_Iic_le_of_lt {a k r n : ℕ} (hak : a < k) (hkr : k < r) :
    maxMaximalATransversals (Set.Iic a) r n ≤ maxMaximalATransversals (Set.Iic a) k n := by
  rw [maxMaximalATransversals_le_iff]
  intro H
  rw [maximalATransversalCount_kShadow_Iic H hak hkr.le]
  exact maximalATransversalCount_le_maxMaximalATransversals_fin (kShadow H k)

/-- The `(r - k)`-vertex cone over a `k`-uniform hypergraph `H₂` on `U` (`k ≤ r`): an `r`-uniform
hypergraph on `U ⊕ Fin (r - k)` formed by adjoining all `r - k` right-hand vertices to every edge
of `H₂`. -/
def coneHypergraph {k : ℕ} {U : Type*} [DecidableEq U] (H₂ : UniformHypergraph k U) (r : ℕ)
    (hkr : k ≤ r) : UniformHypergraph r (U ⊕ Fin (r - k)) where
  edges := H₂.edges.image fun e ↦ e.disjSum Finset.univ
  edge_card e' he' := by
    rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
    rw [Finset.card_disjSum, H₂.edge_card e he, Finset.card_univ, Fintype.card_fin]; omega

lemma coneHypergraph_def {k : ℕ} {U : Type*} [DecidableEq U] (H₂ : UniformHypergraph k U)
    (r : ℕ) (hkr : k ≤ r) :
    coneHypergraph H₂ r hkr =
      ⟨H₂.edges.image fun e ↦ e.disjSum Finset.univ, fun e' he' ↦ by
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        rw [Finset.card_disjSum, H₂.edge_card e he, Finset.card_univ, Fintype.card_fin]
        omega⟩ := by rfl

lemma edges_coneHypergraph {k : ℕ} {U : Type*} [DecidableEq U] (H₂ : UniformHypergraph k U)
    (r : ℕ) (hkr : k ≤ r) :
    (coneHypergraph H₂ r hkr).edges = H₂.edges.image fun e ↦ e.disjSum Finset.univ := by rfl

@[simp, grind =] lemma mem_coneHypergraph_edges_iff {k : ℕ} {U : Type*} [DecidableEq U]
    {H₂ : UniformHypergraph k U} {r : ℕ} {hkr : k ≤ r} {e' : Finset (U ⊕ Fin (r - k))} :
    e' ∈ (coneHypergraph H₂ r hkr).edges ↔ ∃ e ∈ H₂.edges, e.disjSum Finset.univ = e' := by
  rw [edges_coneHypergraph, Finset.mem_image]

/-- If `U` is nonempty and `H₂` has no isolated vertices, then `coneHypergraph H₂ r hkr` has no
isolated vertices. -/
theorem hasNoIsolatedVertices_coneHypergraph {k : ℕ} {U : Type*} [DecidableEq U] [Nonempty U]
    {H₂ : UniformHypergraph k U} {r : ℕ} (hkr : k ≤ r) (hH₂ : HasNoIsolatedVertices H₂) :
    HasNoIsolatedVertices (coneHypergraph H₂ r hkr) := by
  rw [hasNoIsolatedVertices_iff]
  rintro (u | y)
  · obtain ⟨e, he, hue⟩ := (hasNoIsolatedVertices_iff.mp hH₂) u
    exact ⟨e.disjSum Finset.univ, mem_coneHypergraph_edges_iff.mpr ⟨e, he, rfl⟩,
      Finset.mem_disjSum.mpr (Or.inl ⟨u, hue, rfl⟩)⟩
  · obtain ⟨u₀⟩ := ‹Nonempty U›
    obtain ⟨e, he, _⟩ := (hasNoIsolatedVertices_iff.mp hH₂) u₀
    exact ⟨e.disjSum Finset.univ, mem_coneHypergraph_edges_iff.mpr ⟨e, he, rfl⟩,
      Finset.mem_disjSum.mpr (Or.inr ⟨y, Finset.mem_univ y, rfl⟩)⟩

private lemma isATransversal_coneHypergraph_disjSum {k : ℕ} {U : Type*} [DecidableEq U]
    {H₂ : UniformHypergraph k U} {r : ℕ} {hkr : k ≤ r} {A : Set ℕ} {S : Finset U}
    (hS : IsATransversal H₂ A S) :
    IsATransversal (coneHypergraph H₂ r hkr) A (S.disjSum (∅ : Finset (Fin (r - k)))) := by
  rw [isATransversal_iff_card_inter] at hS ⊢
  intro e' he'
  rcases mem_coneHypergraph_edges_iff.mp he' with ⟨e, he, rfl⟩
  have hinter : (e.disjSum Finset.univ) ∩ (S.disjSum (∅ : Finset (Fin (r - k)))) =
      (e ∩ S).disjSum (∅ : Finset (Fin (r - k))) := by ext (u | y) <;> simp
  rw [hinter, Finset.card_disjSum, Finset.card_empty, add_zero]
  exact hS e he

private lemma isATransversal_preimage_inl_of_coneHypergraph {k a r : ℕ} {U : Type*} [DecidableEq U]
    {H₂ : UniformHypergraph k U} {hkr : k ≤ r} {S' : Finset (U ⊕ Fin (r - k))}
    (hS' : IsATransversal (coneHypergraph H₂ r hkr) (Set.Iic a) S') :
    IsATransversal H₂ (Set.Iic a) (S'.preimage Sum.inl Sum.inl_injective.injOn) := by
  rw [isATransversal_iff_card_inter] at hS' ⊢
  intro e he
  have hsub : (e ∩ S'.preimage Sum.inl Sum.inl_injective.injOn).map Function.Embedding.inl ⊆
      (e.disjSum Finset.univ) ∩ S' := fun x hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_inter.mp hu with ⟨hue, huS'⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_disjSum.mpr (Or.inl ⟨u, hue, rfl⟩),
      Finset.mem_preimage.mp huS'⟩
  calc #(e ∩ S'.preimage Sum.inl Sum.inl_injective.injOn)
      = #((e ∩ S'.preimage Sum.inl Sum.inl_injective.injOn).map Function.Embedding.inl) :=
        (Finset.card_map _).symm
    _ ≤ #((e.disjSum Finset.univ) ∩ S') := Finset.card_le_card hsub
    _ ≤ a := Set.mem_Iic.mp (hS' (e.disjSum Finset.univ)
        (mem_coneHypergraph_edges_iff.mpr ⟨e, he, rfl⟩))

/-- Injecting `S ↦ S.disjSum ∅` shows `H₂` has at most as many `A`-transversals as its cone
`coneHypergraph H₂ r hkr`. -/
theorem aTransversalCount_le_aTransversalCount_coneHypergraph {k : ℕ} {U : Type*} [Fintype U]
    [DecidableEq U] (H₂ : UniformHypergraph k U) (r : ℕ) (hkr : k ≤ r) (A : Set ℕ) :
    aTransversalCount H₂ A ≤ aTransversalCount (coneHypergraph H₂ r hkr) A := by
  rw [aTransversalCount_def, aTransversalCount_def]
  refine Finset.card_le_card_of_injOn (fun S ↦ S.disjSum (∅ : Finset (Fin (r - k))))
    (fun S hS ↦ mem_aTransversalFinsets_iff.mpr
      (isATransversal_coneHypergraph_disjSum (mem_aTransversalFinsets_iff.mp hS))) ?_
  intro S₁ _ S₂ _ hEq; ext u
  have hmem := Finset.ext_iff.mp hEq (Sum.inl u); simpa using hmem

/-- Every maximal `{0, ..., a}`-transversal of `H₂` extends to a distinct maximal
`{0, ..., a}`-transversal of `coneHypergraph H₂ r hkr`. -/
theorem maximalATransversalCount_Iic_le_maximalATransversalCount_coneHypergraph {k a : ℕ}
    {U : Type*} [Fintype U] [DecidableEq U] (H₂ : UniformHypergraph k U) (r : ℕ) (hkr : k ≤ r) :
    maximalATransversalCount H₂ (Set.Iic a) ≤
      maximalATransversalCount (coneHypergraph H₂ r hkr) (Set.Iic a) := by
  classical
  let H₂' := coneHypergraph H₂ r hkr
  have hext : ∀ S : Finset U, S ∈ maximalATransversalFinsets H₂ (Set.Iic a) →
      ∃ S' : Finset (U ⊕ Fin (r - k)),
        S.disjSum (∅ : Finset (Fin (r - k))) ⊆ S' ∧
          S' ∈ maximalATransversalFinsets H₂' (Set.Iic a) := fun S hS ↦ by
    obtain ⟨S', hsub, hmax⟩ := exists_isMaximalATransversal_superset
      (isATransversal_coneHypergraph_disjSum
        (mem_maximalATransversalFinsets_iff.mp hS).isATransversal)
    exact ⟨S', hsub, mem_maximalATransversalFinsets_iff.mpr hmax⟩
  let Φ : Finset U → Finset (U ⊕ Fin (r - k)) := fun S ↦
    if hS : S ∈ maximalATransversalFinsets H₂ (Set.Iic a) then Classical.choose (hext S hS)
    else ∅
  have hΦ_eq : ∀ (S : Finset U) (hS : S ∈ maximalATransversalFinsets H₂ (Set.Iic a)),
      Φ S = Classical.choose (hext S hS) := fun S hS ↦ by dsimp only [Φ]; split_ifs; rfl
  have hΦ_mem : ∀ S ∈ maximalATransversalFinsets H₂ (Set.Iic a),
      Φ S ∈ maximalATransversalFinsets H₂' (Set.Iic a) := fun S hS ↦ by
    rw [hΦ_eq S hS]; exact (Classical.choose_spec (hext S hS)).2
  have hΦ_pre : ∀ S ∈ maximalATransversalFinsets H₂ (Set.Iic a),
      (Φ S).preimage Sum.inl Sum.inl_injective.injOn = S := fun S hS ↦ by
    rw [hΦ_eq S hS]
    have hspec := Classical.choose_spec (hext S hS)
    have hT_tr : IsATransversal H₂ (Set.Iic a)
        ((Classical.choose (hext S hS)).preimage Sum.inl Sum.inl_injective.injOn) :=
      isATransversal_preimage_inl_of_coneHypergraph
        (mem_maximalATransversalFinsets_iff.mp hspec.2).isATransversal
    have hS_sub : S ⊆ (Classical.choose (hext S hS)).preimage Sum.inl Sum.inl_injective.injOn :=
      fun u hu ↦ Finset.mem_preimage.mpr (hspec.1 (Finset.mem_disjSum.mpr (Or.inl ⟨u, hu, rfl⟩)))
    exact ((isMaximalATransversal_iff.mp (mem_maximalATransversalFinsets_iff.mp hS)).2
      hT_tr hS_sub).symm
  rw [maximalATransversalCount_def, maximalATransversalCount_def]
  refine Finset.card_le_card_of_injOn Φ hΦ_mem fun S₁ hS₁ S₂ hS₂ hEq ↦ ?_
  rw [← hΦ_pre S₁ hS₁, ← hΦ_pre S₂ hS₂, hEq]

/-- Cone lower bound for `g_{\{0, ..., a\}}^{(r)}(n)` when `a < k < r ≤ n`. -/
theorem maxATransversalsNoIso_Iic_sub_le {a k r n : ℕ} (hak : a < k) (hkr : k < r)
    (hn : r ≤ n) :
    maxATransversalsNoIso (Set.Iic a) k (n - r + k) ≤ maxATransversalsNoIso (Set.Iic a) r n := by
  obtain ⟨H₂, hH₂, hEq⟩ := exists_hasNoIsolatedVertices_aTransversalCount_eq (Set.Iic a)
    (r := k) (n := n - r + k) (by omega) (by omega)
  have hne : Nonempty (Fin (n - r + k)) := ⟨⟨0, by omega⟩⟩
  let H₂' := coneHypergraph H₂ r hkr.le
  have hH₂' : HasNoIsolatedVertices H₂' := hasNoIsolatedVertices_coneHypergraph hkr.le hH₂
  have hcard : Fintype.card (Fin (n - r + k) ⊕ Fin (r - k)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  calc maxATransversalsNoIso (Set.Iic a) k (n - r + k)
      = aTransversalCount H₂ (Set.Iic a) := hEq.symm
    _ ≤ aTransversalCount H₂' (Set.Iic a) :=
        aTransversalCount_le_aTransversalCount_coneHypergraph H₂ r hkr.le (Set.Iic a)
    _ ≤ maxATransversalsNoIso (Set.Iic a) r (Fintype.card (Fin (n - r + k) ⊕ Fin (r - k))) :=
        aTransversalCount_le_maxATransversalsNoIso hH₂'
    _ = maxATransversalsNoIso (Set.Iic a) r n := by rw [hcard]

/-- Cone lower bound for `h_{\{0, ..., a\}}^{(r)}(n)` when `k < r` and `r - k ≤ n`. -/
theorem maxMaximalATransversals_Iic_sub_le {a k r n : ℕ} (hkr : k < r) (hn : r - k ≤ n) :
    maxMaximalATransversals (Set.Iic a) k (n - (r - k)) ≤
      maxMaximalATransversals (Set.Iic a) r n := by
  obtain ⟨H₂, hEq⟩ :=
    exists_maximalATransversalCount_eq_maxMaximalATransversals (Set.Iic a) k (n - (r - k))
  let H₂' := coneHypergraph H₂ r hkr.le
  have hcard : Fintype.card (Fin (n - (r - k)) ⊕ Fin (r - k)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  calc maxMaximalATransversals (Set.Iic a) k (n - (r - k))
      = maximalATransversalCount H₂ (Set.Iic a) := hEq.symm
    _ ≤ maximalATransversalCount H₂' (Set.Iic a) :=
        maximalATransversalCount_Iic_le_maximalATransversalCount_coneHypergraph H₂ r hkr.le
    _ ≤ maxMaximalATransversals (Set.Iic a) r
          (Fintype.card (Fin (n - (r - k)) ⊕ Fin (r - k))) :=
        maximalATransversalCount_le_maxMaximalATransversals H₂'
    _ = maxMaximalATransversals (Set.Iic a) r n := by rw [hcard]

/-- Cone lower bound for `h_{\{0, ..., a\}}^{(r)}(n)` expressed as `n - r + k` when `r ≤ n`. -/
theorem maxMaximalATransversals_Iic_sub_add_le {a k r n : ℕ} (hkr : k < r) (hn : r ≤ n) :
    maxMaximalATransversals (Set.Iic a) k (n - r + k) ≤
      maxMaximalATransversals (Set.Iic a) r n := by
  rw [show n - r + k = n - (r - k) by omega]
  exact maxMaximalATransversals_Iic_sub_le hkr (by omega)

/-- Combined two-sided chain for `g_{\{0, ..., a\}}^{(r)}(n)` when `a < k < r ≤ n`. -/
theorem maxATransversalsNoIso_Iic_bounds {a k r n : ℕ} (hak : a < k) (hkr : k < r) (hn : r ≤ n) :
    maxATransversalsNoIso (Set.Iic a) k n ≥ maxATransversalsNoIso (Set.Iic a) r n ∧
      maxATransversalsNoIso (Set.Iic a) r n ≥ maxATransversalsNoIso (Set.Iic a) k (n - r + k) :=
  ⟨maxATransversalsNoIso_Iic_le_of_lt hak hkr, maxATransversalsNoIso_Iic_sub_le hak hkr hn⟩

/-- Combined two-sided chain for `h_{\{0, ..., a\}}^{(r)}(n)` when `a < k < r` and `r - k ≤ n`. -/
theorem maxMaximalATransversals_Iic_bounds {a k r n : ℕ} (hak : a < k) (hkr : k < r)
    (hn : r - k ≤ n) :
    maxMaximalATransversals (Set.Iic a) k n ≥ maxMaximalATransversals (Set.Iic a) r n ∧
      maxMaximalATransversals (Set.Iic a) r n ≥
        maxMaximalATransversals (Set.Iic a) k (n - (r - k)) :=
  ⟨maxMaximalATransversals_Iic_le_of_lt hak hkr, maxMaximalATransversals_Iic_sub_le hkr hn⟩

/-- Combined two-sided chain for `h_{\{0, ..., a\}}^{(r)}(n)` expressed as `n - r + k` when
`a < k < r ≤ n`. -/
theorem maxMaximalATransversals_Iic_bounds_of_le {a k r n : ℕ} (hak : a < k) (hkr : k < r)
    (hn : r ≤ n) :
    maxMaximalATransversals (Set.Iic a) k n ≥ maxMaximalATransversals (Set.Iic a) r n ∧
      maxMaximalATransversals (Set.Iic a) r n ≥
        maxMaximalATransversals (Set.Iic a) k (n - r + k) :=
  ⟨maxMaximalATransversals_Iic_le_of_lt hak hkr, maxMaximalATransversals_Iic_sub_add_le hkr hn⟩

end IicMonotonicity

/-! ### 5. Intended-Domain Non-Vacuity Checks -/

section NonVacuityChecks

/-- Concrete maximizer check at `r = 3` and `A = {0, 1}`: `(p, i) = (1, 0)` attains
`shiftedBinomSum 1 0 {0, 1} = 2` and maximizes `shiftedBinomSum q j {0, 1} ^ (1 / q)`. -/
theorem shiftedBinomSum_strongIndep_three_maximizer :
    shiftedBinomSum 1 0 ({0, 1} : Set ℕ) = 2 ∧
      ∀ q j : ℕ, 1 ≤ q → q ≤ 3 → j ≤ 3 - q →
        (shiftedBinomSum q j ({0, 1} : Set ℕ) : ℝ) ^ (1 / (q : ℝ)) ≤
          (shiftedBinomSum 1 0 ({0, 1} : Set ℕ) : ℝ) ^ (1 / ((1 : ℕ) : ℝ)) := by
  classical
  have hfilt : (Finset.range 2).filter (· ∈ shiftedSet ({0, 1} : Set ℕ) 0) = {0, 1} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, mem_shiftedSet_iff, add_zero,
      Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
    omega
  have h10 : shiftedBinomSum 1 0 ({0, 1} : Set ℕ) = 2 := by
    rw [shiftedBinomSum_eq_sum_range, hfilt]; norm_num
  refine ⟨h10, fun q j hq1 _ _ ↦ ?_⟩
  rw [h10]
  have hle : (shiftedBinomSum q j ({0, 1} : Set ℕ) : ℝ) ≤ ((2 : ℝ) ^ (q : ℝ)) := by
    have hreal : (shiftedBinomSum q j ({0, 1} : Set ℕ) : ℝ) ≤ ((2 ^ q : ℕ) : ℝ) := by
      exact_mod_cast shiftedBinomSum_le_two_pow q j ({0, 1} : Set ℕ)
    simpa [Real.rpow_natCast] using hreal
  have hpow := Real.rpow_le_rpow (by positivity) hle (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2_eq : ((2 : ℝ) ^ (q : ℝ)) ^ (1 / (q : ℝ)) = ((2 : ℕ) : ℝ) ^ (1 / ((1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_ne]; norm_num
  exact hpow.trans_eq h2_eq

/-- Concrete asymptotic order of magnitude for `3`-uniform strong independent sets:
`g_{\{0, 1\}}^{(3)}(n) = Θ(2 ^ n)`. -/
theorem maxATransversalsNoIso_strongIndep_three_isTheta :
    (fun n : ℕ ↦ (maxATransversalsNoIso ({0, 1} : Set ℕ) 3 n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ (n : ℝ)) := by
  obtain ⟨h10, hmax⟩ := shiftedBinomSum_strongIndep_three_maximizer
  have htheta := maxATransversalsNoIso_isTheta (r := 3) (p := 1) (i := 0) (A := ({0, 1} : Set ℕ))
    (by omega) le_rfl (by omega) (by omega) hmax
  simpa [h10] using htheta

/-- Concrete parity check at `r = 3` and `n = 7`: both `evenNatSet` and `oddNatSet` attain
`16 = 2 ^ 4` extremal transversals. -/
theorem maxATransversalsNoIso_parity_three_seven :
    maxATransversalsNoIso evenNatSet 3 7 = 16 ∧ maxATransversalsNoIso oddNatSet 3 7 = 16 := by
  rw [maxATransversalsNoIso_evenNatSet (by omega) (by omega),
    maxATransversalsNoIso_oddNatSet (by omega) (by omega)]
  norm_num

/-- Concrete `3`-uniform hypergraph on `Fin 6` without isolated vertices (two disjoint triples)
realizing `16` even transversals and `16` odd transversals. -/
theorem exists_hasNoIsolatedVertices_parity_three_six :
    ∃ H : UniformHypergraph 3 (Fin 6),
      HasNoIsolatedVertices H ∧
        aTransversalCount H evenNatSet = 16 ∧ aTransversalCount H oddNatSet = 16 := by
  refine ⟨disjointUnionHypergraph 3 2, hasNoIsolatedVertices_disjointUnionHypergraph 3 2, ?_, ?_⟩
  · simpa using aTransversalCount_disjointUnionHypergraph 3 2 evenNatSet
      (shiftedBinomSum_evenNatSet (by omega) 0)
  · simpa using aTransversalCount_disjointUnionHypergraph 3 2 oddNatSet
      (shiftedBinomSum_oddNatSet (by omega) 0)

/-- Concrete `{0, 1}`-transversal monotonicity chain at `a = 1`, `k = 2`, `r = 3`, `n = 6`. -/
theorem maxATransversalsNoIso_Iic_one_two_three_six :
    maxATransversalsNoIso (Set.Iic 1) 2 5 ≤ maxATransversalsNoIso (Set.Iic 1) 3 6 ∧
      maxATransversalsNoIso (Set.Iic 1) 3 6 ≤ maxATransversalsNoIso (Set.Iic 1) 2 6 := by
  obtain ⟨hup, hlo⟩ := maxATransversalsNoIso_Iic_bounds (a := 1) (k := 2) (r := 3) (n := 6)
    (by omega) (by omega) (by omega)
  exact ⟨by simpa using hlo, hup⟩

/-- Concrete maximal `{0, 1}`-transversal monotonicity chain at `a = 1`, `k = 2`, `r = 3`,
`n = 6`. -/
theorem maxMaximalATransversals_Iic_one_two_three_six :
    maxMaximalATransversals (Set.Iic 1) 2 5 ≤ maxMaximalATransversals (Set.Iic 1) 3 6 ∧
      maxMaximalATransversals (Set.Iic 1) 3 6 ≤ maxMaximalATransversals (Set.Iic 1) 2 6 := by
  obtain ⟨hup, hlo⟩ := maxMaximalATransversals_Iic_bounds_of_le (a := 1) (k := 2) (r := 3)
    (n := 6) (by omega) (by omega) (by omega)
  exact ⟨by simpa using hlo, hup⟩

end NonVacuityChecks

end Papers.arxiv_2211_14101
