module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani,
"Concerning Two Conjectures of Frick and Jafari", arXiv:2206.00836 (v1),
https://arxiv.org/abs/2206.00836v1. Original paper copyright (c) 2022 Saeed Shaebani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2206_00836.FreeParameters

/-!
# Arbitrarily Large Graph Counterexamples with Nonempty `r`-Stable Subgraphs

This module formalizes the final graph construction and theorem of Saeed Shaebani,
*"Concerning Two Conjectures of Frick and Jafari"* (`arXiv:2206.00836v1`) under standard Lean
axioms:

1. **The clique-augmented non-`r`-stable graph**:
   constructing `Papers.arxiv_2206_00836.shaebaniCliqueGraph r l` on
   `Fin (l * r * (2 * r - 1))` by adjoining a `(2 * r - 1)`-clique on the `(l * r)`-spaced grid
   `{x | x.val % (l * r) = 0}` to `Papers.arxiv_2206_00836.nonSStableGraph`, and lifting
   grid-shift rotations (`Papers.arxiv_2206_00836.shaebaniCliqueGraphRotIso`).
2. **Kneser chromatic number and colorability defect bounds**:
   characterizing the `r`-stable edges
   (`Papers.arxiv_2206_00836.sStableSub_toHypergraph_shaebaniCliqueGraph_edgeSet`), proving
   `(((shaebaniCliqueGraph r l).toHypergraph.sStableSub r).kneserHypergraph r).chromaticNumber = 1`
   and `r ≤ ((shaebaniCliqueGraph r l).toHypergraph).colorabilityDefect r`, and deducing
   `Papers.arxiv_2206_00836.exists_graph_kneser_eq_one_and_two_le_ceil_cd` together with its
   equitable companion `Papers.arxiv_2206_00836.exists_graph_kneser_eq_one_and_two_le_ceil_ecd`.
3. **Concrete intended-domain witness**:
   explicit non-vacuity check at `(r, l) = (3, 1)` on `Fin 15`
   (`Papers.arxiv_2206_00836.shaebaniCliqueGraph_three_one_witness`).

## Main declarations

- `Papers.arxiv_2206_00836.shaebaniCliqueGraph`,
  `Papers.arxiv_2206_00836.nonSStableGraph_le_shaebaniCliqueGraph`,
  `Papers.arxiv_2206_00836.shaebaniCliqueGraphRotIso`.
- `Papers.arxiv_2206_00836.sStableSub_toHypergraph_shaebaniCliqueGraph_edgeSet`,
  `Papers.arxiv_2206_00836.chromaticNumber_kneserHypergraph_sStableSub_shaebaniCliqueGraph`,
  `Papers.arxiv_2206_00836.le_colorabilityDefect_shaebaniCliqueGraph`,
  `Papers.arxiv_2206_00836.two_le_ceil_colorabilityDefect_shaebaniCliqueGraph`,
  `Papers.arxiv_2206_00836.exists_graph_kneser_eq_one_and_two_le_ceil_cd`,
  `Papers.arxiv_2206_00836.exists_graph_kneser_eq_one_and_two_le_ceil_ecd`.
- `Papers.arxiv_2206_00836.shaebaniCliqueGraph_three_one_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.00836v1`):
- Final unlabelled graph theorem (`main.tex:675–682`, proof `main.tex:684–742`):
  `Papers.arxiv_2206_00836.shaebaniCliqueGraph`,
  `Papers.arxiv_2206_00836.shaebaniCliqueGraphRotIso`,
  `Papers.arxiv_2206_00836.sStableSub_toHypergraph_shaebaniCliqueGraph_edgeSet`,
  `Papers.arxiv_2206_00836.chromaticNumber_kneserHypergraph_sStableSub_shaebaniCliqueGraph`,
  `Papers.arxiv_2206_00836.le_colorabilityDefect_shaebaniCliqueGraph`,
  `Papers.arxiv_2206_00836.exists_graph_kneser_eq_one_and_two_le_ceil_cd`,
  `Papers.arxiv_2206_00836.exists_graph_kneser_eq_one_and_two_le_ceil_ecd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_00836

open Hypergraph SimpleGraph
open scoped Finset Function Hypergraph

/-! ### 1. Arbitrarily Large Graph Counterexamples with Nonempty `r`-Stable Subgraph -/

section ShaebaniCliqueGraph

/-- Shaebani's counterexample graph on `Fin (l * r * (2 * r - 1))`: the union of
`nonSStableGraph (l * r * (2 * r - 1)) r` with a `(2 * r - 1)`-clique on the
`(l * r)`-spaced grid `{x | x.val % (l * r) = 0}`. -/
@[expose] def shaebaniCliqueGraph (r l : ℕ) : SimpleGraph (Fin (l * r * (2 * r - 1))) where
  Adj x y :=
    (nonSStableGraph (l * r * (2 * r - 1)) r).Adj x y ∨
      (x ≠ y ∧ x.val % (l * r) = 0 ∧ y.val % (l * r) = 0)
  symm.symm _ _ h := h.elim (fun h₁ ↦ Or.inl h₁.symm)
    (fun ⟨hne, hx, hy⟩ ↦ Or.inr ⟨hne.symm, hy, hx⟩)
  loopless := ⟨fun _ h ↦ h.elim (fun h₁ ↦ h₁.1 rfl) (fun h₂ ↦ h₂.1 rfl)⟩

/-- Definitional unfolding of `shaebaniCliqueGraph` adjacency. -/
theorem shaebaniCliqueGraph_def (r l : ℕ) :
    (shaebaniCliqueGraph r l).Adj = fun x y ↦
      (nonSStableGraph (l * r * (2 * r - 1)) r).Adj x y ∨
        (x ≠ y ∧ x.val % (l * r) = 0 ∧ y.val % (l * r) = 0) := rfl

@[simp, grind =]
theorem shaebaniCliqueGraph_adj {r l : ℕ} {x y : Fin (l * r * (2 * r - 1))} :
    (shaebaniCliqueGraph r l).Adj x y ↔
      (nonSStableGraph (l * r * (2 * r - 1)) r).Adj x y ∨
        (x ≠ y ∧ x.val % (l * r) = 0 ∧ y.val % (l * r) = 0) := Iff.rfl

/-- Decidability of adjacency in `shaebaniCliqueGraph`. -/
scoped instance instDecidableRelShaebaniCliqueGraphAdj (r l : ℕ) :
    DecidableRel (shaebaniCliqueGraph r l).Adj :=
  fun _ _ ↦ decidable_of_iff' _ shaebaniCliqueGraph_adj

/-- `nonSStableGraph (l * r * (2 * r - 1)) r` is a spanning subgraph of
`shaebaniCliqueGraph r l`. -/
theorem nonSStableGraph_le_shaebaniCliqueGraph (r l : ℕ) :
    nonSStableGraph (l * r * (2 * r - 1)) r ≤ shaebaniCliqueGraph r l :=
  fun _ _ h ↦ Or.inl h

/-- Cyclic rotation `x ↦ x + c` by any grid multiple `c` (`c.val % (l * r) = 0`) as a graph
automorphism of `shaebaniCliqueGraph r l`, lifted from `nonSStableGraphRotIso`. -/
@[expose] def shaebaniCliqueGraphRotIso {r l : ℕ} [NeZero (l * r * (2 * r - 1))]
    {c : Fin (l * r * (2 * r - 1))} (hc : c.val % (l * r) = 0) :
    shaebaniCliqueGraph r l ≃g shaebaniCliqueGraph r l where
  toEquiv := (nonSStableGraphRotIso (l * r * (2 * r - 1)) r c).toEquiv
  map_rel_iff' {x y} := by
    change (shaebaniCliqueGraph r l).Adj
        (nonSStableGraphRotIso (l * r * (2 * r - 1)) r c x)
        (nonSStableGraphRotIso (l * r * (2 * r - 1)) r c y) ↔ _
    rw [shaebaniCliqueGraph_adj, shaebaniCliqueGraph_adj,
      (nonSStableGraphRotIso (l * r * (2 * r - 1)) r c).map_adj_iff,
      (nonSStableGraphRotIso (l * r * (2 * r - 1)) r c).injective.ne_iff]
    simp only [nonSStableGraphRotIso_apply, add_val_mod_eq_left _ hc]

/-- Definitional unfolding of `shaebaniCliqueGraphRotIso`. -/
theorem shaebaniCliqueGraphRotIso_def {r l : ℕ} [NeZero (l * r * (2 * r - 1))]
    {c : Fin (l * r * (2 * r - 1))} (hc : c.val % (l * r) = 0) :
    (shaebaniCliqueGraphRotIso hc).toEquiv =
      (nonSStableGraphRotIso (l * r * (2 * r - 1)) r c).toEquiv := rfl

@[simp, grind =]
theorem shaebaniCliqueGraphRotIso_apply {r l : ℕ} [NeZero (l * r * (2 * r - 1))]
    {c : Fin (l * r * (2 * r - 1))} (hc : c.val % (l * r) = 0)
    (x : Fin (l * r * (2 * r - 1))) :
    shaebaniCliqueGraphRotIso hc x = x + c := rfl

@[simp, grind =]
theorem shaebaniCliqueGraphRotIso_symm_apply {r l : ℕ} [NeZero (l * r * (2 * r - 1))]
    {c : Fin (l * r * (2 * r - 1))} (hc : c.val % (l * r) = 0)
    (y : Fin (l * r * (2 * r - 1))) :
    (shaebaniCliqueGraphRotIso hc).symm y = y - c := rfl

/-- For `1 ≤ l`, the `r`-stable hyperedges of `(shaebaniCliqueGraph r l).toHypergraph` are
precisely the `2`-element subsets of the `(l * r)`-spaced grid `{x | x.val % (l * r) = 0}`. -/
theorem sStableSub_toHypergraph_shaebaniCliqueGraph_edgeSet {r l : ℕ} (hl : 1 ≤ l) :
    E(((shaebaniCliqueGraph r l).toHypergraph).sStableSub r) =
      {e : Set (Fin (l * r * (2 * r - 1))) |
        ∃ x y : Fin (l * r * (2 * r - 1)),
          x ≠ y ∧ x.val % (l * r) = 0 ∧ y.val % (l * r) = 0 ∧ e = {x, y}} := by
  ext e
  rw [Hypergraph.mem_sStableSub_edgeSet_iff, SimpleGraph.mem_toHypergraph_edgeSet_iff]
  simp only [shaebaniCliqueGraph_adj, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨x, y, hadj | hgrid, rfl⟩, hstab⟩
    · exact False.elim (hadj.2 hstab)
    · exact ⟨x, y, hgrid.1, hgrid.2.1, hgrid.2.2, rfl⟩
  · rintro ⟨x, y, hxy, hx, hy, rfl⟩
    have hgrid_stab : ({z : Fin (l * r * (2 * r - 1)) | z.val % (l * r) = 0}).IsSStable r :=
      isSStable_multiples (d := l * r) (m := 2 * r - 1) (Nat.le_mul_of_pos_left r hl)
    have hpair_sub : ({x, y} : Set (Fin (l * r * (2 * r - 1)))) ⊆
        {z | z.val % (l * r) = 0} := fun z hz ↦ hz.elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ hy)
    exact ⟨⟨x, y, Or.inr ⟨hxy, hx, hy⟩, rfl⟩, hgrid_stab.subset hpair_sub⟩

/-- For `1 ≤ l` and `2 ≤ r`, the general `r`-uniform Kneser hypergraph of
`((shaebaniCliqueGraph r l).toHypergraph).sStableSub r` has chromatic number `1`. -/
theorem chromaticNumber_kneserHypergraph_sStableSub_shaebaniCliqueGraph {r l : ℕ}
    (hl : 1 ≤ l) (hr : 2 ≤ r) :
    ((((shaebaniCliqueGraph r l).toHypergraph).sStableSub r).kneserHypergraph
      r).chromaticNumber = 1 := by
  let n := l * r * (2 * r - 1)
  have hlr_pos : 2 ≤ l * r := by nlinarith
  have hlr_lt : l * r < n := by
    calc l * r = (l * r) * 1 := (mul_one _).symm
      _ < (l * r) * (2 * r - 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  let A : Set (Fin n) := {x | x.val % (l * r) = 0}
  have hAncard : A.ncard = 2 * r - 1 :=
    ncard_multiples (d := l * r) (by omega) (2 * r - 1)
  have hE_eq := sStableSub_toHypergraph_shaebaniCliqueGraph_edgeSet (r := r) hl
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨l * r, hlr_lt⟩
  have hv_ne : v₀ ≠ v₁ := fun h ↦ by
    have hval : 0 = l * r := Fin.mk.inj h
    omega
  have hEne : E(((shaebaniCliqueGraph r l).toHypergraph).sStableSub r).Nonempty :=
    ⟨{v₀, v₁}, hE_eq ▸ ⟨v₀, v₁, hv_ne, Nat.zero_mod _, Nat.mod_self _, rfl⟩⟩
  refine chromaticNumber_kneserHypergraph_eq_one_of_subset_ncard_lt (A := A) (k := 2)
    (Set.toFinite A) hEne (fun e he ↦ ?_) (by rw [hAncard]; omega)
  rw [hE_eq] at he
  obtain ⟨x, y, hxy, hx, hy, rfl⟩ := he
  exact ⟨fun z hz ↦ hz.elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ hy), (Set.ncard_pair hxy).symm.le⟩

/-- **Lower bound on the `r`-colorability defect of `shaebaniCliqueGraph r l`.** For `1 ≤ l` and
`2 ≤ r`, `r ≤ ((shaebaniCliqueGraph r l).toHypergraph).colorabilityDefect r`. -/
theorem le_colorabilityDefect_shaebaniCliqueGraph {r l : ℕ} (hl : 1 ≤ l) (hr : 2 ≤ r) :
    r ≤ ((shaebaniCliqueGraph r l).toHypergraph).colorabilityDefect r := by
  let n := l * r * (2 * r - 1)
  have hlr_pos : 2 ≤ l * r := by nlinarith
  have hlr_lt : l * r < n := by
    calc l * r = (l * r) * 1 := (mul_one _).symm
      _ < (l * r) * (2 * r - 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have : NeZero n := ⟨by omega⟩
  by_contra hlt
  obtain ⟨S₀, -, hS₀card, hcol₀⟩ :=
    Hypergraph.exists_subset_ncard_eq_colorabilityDefect
      (SimpleGraph.hasNonemptyEdges_toHypergraph (shaebaniCliqueGraph r l)) r
  have hS₀_le : S₀.ncard ≤ r - 1 := by omega
  let S : Finset (Fin n) := (Set.toFinite S₀).toFinset
  have hS_coe : (S : Set (Fin n)) = S₀ := Set.Finite.coe_toFinset _
  have hScard : S.card ≤ r - 1 := by
    rw [← Set.ncard_eq_toFinset_card S₀ _]; exact hS₀_le
  rw [← hS_coe, SimpleGraph.colorable_deleteVertices_toHypergraph_iff] at hcol₀
  obtain ⟨col⟩ := hcol₀
  let K : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ x.val % (l * r) = 0)
  have hKcard : K.card = 2 * r - 1 :=
    card_filter_mod_eq_zero (d := l * r) (by omega) (2 * r - 1)
  -- Step 1: `K \ S` is an induced clique properly colored by `Fin r`, forcing `S ⊆ K`.
  have hKsdiff_le : (K \ S).card ≤ r := by
    let φ : ↥(K \ S) → Fin r := fun x ↦ col ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
    have hφ_inj : Function.Injective φ := fun x y hEq ↦ by
      by_contra hne
      have hxK := (Finset.mem_filter.mp (Finset.mem_sdiff.mp x.2).1).2
      have hyK := (Finset.mem_filter.mp (Finset.mem_sdiff.mp y.2).1).2
      have hadj : ((shaebaniCliqueGraph r l).induce (S : Set (Fin n))ᶜ).Adj
          ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩ ⟨y.1, (Finset.mem_sdiff.mp y.2).2⟩ :=
        Or.inr ⟨fun h ↦ hne (Subtype.ext h), hxK, hyK⟩
      exact col.valid hadj hEq
    exact (Fintype.card_coe (K \ S)).symm.trans_le
      ((Fintype.card_le_of_injective φ hφ_inj).trans_eq (Fintype.card_fin r))
  have hSK : S ⊆ K := by
    have hsum := Finset.card_sdiff_add_card_inter K S
    have hinter_le : (K ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
    have hinter_eq : (K ∩ S).card = S.card := by omega
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hinter_eq.symm.le
    exact Finset.inter_eq_right.mp heq
  -- Step 2: Each vertex of `S` blocks at most two grid blocks, leaving an unblocked `x₀ ∈ K`.
  let step : Fin n := ⟨l * r, hlr_lt⟩
  let bad : Finset (Fin n) := S ∪ S.image (· - step)
  have hbad_lt : bad.card < K.card := by
    have himg_le : (S.image (· - step)).card ≤ S.card := Finset.card_image_le
    have hunion_le : bad.card ≤ S.card + (S.image (· - step)).card := Finset.card_union_le _ _
    omega
  have hsdiff_ne : (K \ bad).Nonempty := Finset.nonempty_of_ne_empty fun hemp ↦ by
    have hsub : K ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hbad_lt)
  obtain ⟨x₀, hx₀_mem⟩ := hsdiff_ne
  obtain ⟨hx₀K, hx₀_not_bad⟩ := Finset.mem_sdiff.mp hx₀_mem
  have hx₀_mod : x₀.val % (l * r) = 0 := (Finset.mem_filter.mp hx₀K).2
  -- Step 3: Pull back by `shaebaniCliqueGraphRotIso hx₀_mod` so `0, 1, ..., l * r` avoid `S'`.
  let rot := shaebaniCliqueGraphRotIso (r := r) (l := l) hx₀_mod
  let U₀ : Set (Fin n) := {y : Fin n | rot y ∈ (S : Set (Fin n))ᶜ}
  let col₀ : ((shaebaniCliqueGraph r l).induce U₀).Coloring (Fin r) :=
    SimpleGraph.Coloring.mk (fun y ↦ col ⟨rot y.1, y.2⟩) fun {x y} hadj ↦
      col.valid (rot.map_adj_iff.mpr hadj)
  let c₀ : ((nonSStableGraph n r).induce U₀).Coloring (Fin r) :=
    SimpleGraph.Coloring.mk (fun y ↦ col₀ y) fun {x y} hadj ↦
      col₀.valid (nonSStableGraph_le_shaebaniCliqueGraph r l hadj)
  have hU₀ : ∀ j ≤ l * r,
      (0 : Fin n) + ⟨j % n, Nat.mod_lt j (NeZero.pos n)⟩ ∈ U₀ := by
    intro j hj
    have hj_lt : j < n := lt_of_le_of_lt hj hlr_lt
    have hmod_j : (⟨j % n, Nat.mod_lt j (NeZero.pos n)⟩ : Fin n) = ⟨j, hj_lt⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hj_lt)
    rw [zero_add, hmod_j]
    change rot ⟨j, hj_lt⟩ ∉ (S : Set (Fin n))
    rw [shaebaniCliqueGraphRotIso_apply, add_comm]
    intro hmem_S
    have hmem_K : x₀ + ⟨j, hj_lt⟩ ∈ K := hSK (Finset.mem_coe.mp hmem_S)
    have hj_mod : j % (l * r) = 0 :=
      mod_eq_zero_of_add_mod_eq_zero (d := l * r) (m := 2 * r - 1) hx₀_mod
        (Finset.mem_filter.mp hmem_K).2
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · have hj0 : (⟨0, hj_lt⟩ : Fin n) = 0 := rfl
      rw [hj0, add_zero] at hmem_S
      exact hx₀_not_bad (Finset.mem_union_left _ (Finset.mem_coe.mp hmem_S))
    · have hj_ge : l * r ≤ j := Nat.le_of_dvd hj_pos (Nat.dvd_of_mod_eq_zero hj_mod)
      have hj_eq : j = l * r := le_antisymm hj hj_ge
      subst hj_eq
      have hsub_step : (x₀ + step) - step = x₀ := add_sub_cancel_right x₀ step
      have hx₀_img : x₀ ∈ S.image (· - step) :=
        Finset.mem_image.mpr ⟨x₀ + step, Finset.mem_coe.mp hmem_S, hsub_step⟩
      exact hx₀_not_bad (Finset.mem_union_right _ hx₀_img)
  have hrn : r ≤ n := by
    have : r ≤ l * r := Nat.le_mul_of_pos_left r hl
    omega
  have hper := coloring_periodic_mul_of_interval_mem hrn c₀ 0 l hU₀
  have hstep_eq : (0 : Fin n) + ⟨(l * r) % n, Nat.mod_lt (l * r) (NeZero.pos n)⟩ = step := by
    rw [zero_add]
    exact Fin.ext (Nat.mod_eq_of_lt hlr_lt)
  have h0_mem : (0 : Fin n) ∈ U₀ := (add_zero (0 : Fin n)) ▸ hU₀ 0 (Nat.zero_le _)
  have hstep_mem : step ∈ U₀ := hstep_eq ▸ hU₀ (l * r) le_rfl
  have hcol_eq : col₀ ⟨0, h0_mem⟩ = col₀ ⟨step, hstep_mem⟩ :=
    hper.trans (congrArg c₀ (Subtype.ext hstep_eq))
  have h0_ne_step : (0 : Fin n) ≠ step := fun h ↦ by
    have hval := Fin.mk.inj h
    dsimp [step] at hval
    omega
  have hadj_0_step : ((shaebaniCliqueGraph r l).induce U₀).Adj ⟨0, h0_mem⟩ ⟨step, hstep_mem⟩ :=
    Or.inr ⟨h0_ne_step, Nat.zero_mod _, Nat.mod_self _⟩
  exact col₀.valid hadj_0_step hcol_eq

/-- For `1 ≤ l` and `2 ≤ r`,
`2 ≤ ⌈(((shaebaniCliqueGraph r l).toHypergraph).colorabilityDefect r : ℚ) / (r - 1)⌉₊`. -/
theorem two_le_ceil_colorabilityDefect_shaebaniCliqueGraph {r l : ℕ}
    (hl : 1 ≤ l) (hr : 2 ≤ r) :
    2 ≤ ⌈(((shaebaniCliqueGraph r l).toHypergraph).colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ :=
  two_le_ceil_div_sub_one_of_le hr (le_colorabilityDefect_shaebaniCliqueGraph hl hr)

/-- **Arbitrarily large graph counterexamples with nonempty `r`-stable subgraph.** For all
integers `1 ≤ l` and `2 ≤ r`, there exists a graph `F : SimpleGraph (Fin (l * r * (2 * r - 1)))`
such that `((F.toHypergraph.sStableSub r).kneserHypergraph r).chromaticNumber = 1` while
`2 ≤ ⌈(F.toHypergraph.colorabilityDefect r : ℚ) / (r - 1)⌉₊`. -/
theorem exists_graph_kneser_eq_one_and_two_le_ceil_cd {r l : ℕ} (hl : 1 ≤ l) (hr : 2 ≤ r) :
    ∃ F : SimpleGraph (Fin (l * r * (2 * r - 1))),
      ((F.toHypergraph.sStableSub r).kneserHypergraph r).chromaticNumber = 1 ∧
      2 ≤ ⌈(F.toHypergraph.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ :=
  ⟨shaebaniCliqueGraph r l,
    chromaticNumber_kneserHypergraph_sStableSub_shaebaniCliqueGraph hl hr,
    two_le_ceil_colorabilityDefect_shaebaniCliqueGraph hl hr⟩

/-- **Equitable-defect companion for `shaebaniCliqueGraph`.** For all integers `1 ≤ l` and
`2 ≤ r`, there exists a graph `F : SimpleGraph (Fin (l * r * (2 * r - 1)))` such that
`((F.toHypergraph.sStableSub r).kneserHypergraph r).chromaticNumber = 1` while
`2 ≤ ⌈(F.toHypergraph.equitableColorabilityDefect r : ℚ) / (r - 1)⌉₊`. -/
theorem exists_graph_kneser_eq_one_and_two_le_ceil_ecd {r l : ℕ} (hl : 1 ≤ l) (hr : 2 ≤ r) :
    ∃ F : SimpleGraph (Fin (l * r * (2 * r - 1))),
      ((F.toHypergraph.sStableSub r).kneserHypergraph r).chromaticNumber = 1 ∧
      2 ≤ ⌈(F.toHypergraph.equitableColorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊ :=
  ⟨shaebaniCliqueGraph r l,
    chromaticNumber_kneserHypergraph_sStableSub_shaebaniCliqueGraph hl hr,
    (two_le_ceil_colorabilityDefect_shaebaniCliqueGraph hl hr).trans
      (ceil_colorabilityDefect_le_ceil_equitable (SimpleGraph.hasNonemptyEdges_toHypergraph _) hr)⟩

end ShaebaniCliqueGraph

/-! ### 2. Concrete Intended-Domain Non-Vacuity Witness -/

section ConcreteWitness

/-- Concrete intended-domain witness at `(r, l) = (3, 1)` on `Fin 15`:
`shaebaniCliqueGraph 3 1` has `3`-stable `3`-uniform Kneser chromatic number `1`, `3`-colorability
defect at least `3`, and normalized `3`-colorability defect at least `2`. -/
theorem shaebaniCliqueGraph_three_one_witness :
    ((((shaebaniCliqueGraph 3 1).toHypergraph).sStableSub 3).kneserHypergraph 3).chromaticNumber =
        1 ∧
      3 ≤ ((shaebaniCliqueGraph 3 1).toHypergraph).colorabilityDefect 3 ∧
      2 ≤ ⌈(((shaebaniCliqueGraph 3 1).toHypergraph).colorabilityDefect 3 : ℚ) /
        ((3 : ℚ) - 1)⌉₊ :=
  ⟨chromaticNumber_kneserHypergraph_sStableSub_shaebaniCliqueGraph (by decide) (by decide),
    le_colorabilityDefect_shaebaniCliqueGraph (by decide) (by decide),
    two_le_ceil_colorabilityDefect_shaebaniCliqueGraph (by decide) (by decide)⟩

end ConcreteWitness

end Papers.arxiv_2206_00836
