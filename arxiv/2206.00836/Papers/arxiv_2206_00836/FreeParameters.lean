module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani,
"Concerning Two Conjectures of Frick and Jafari", arXiv:2206.00836 (v1),
https://arxiv.org/abs/2206.00836v1. Original paper copyright (c) 2022 Saeed Shaebani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2206_00836.NonStableGraph

/-!
# Arbitrarily Large Counterexamples for Free Parameters and Nonempty Stable Subhypergraphs

This module formalizes the Subsection 1.2 free-parameter counterexample families of Saeed Shaebani,
*"Concerning Two Conjectures of Frick and Jafari"* (`arXiv:2206.00836v1`) under standard Lean
axioms (the final unlabelled graph theorem is in `Papers.arxiv_2206_00836.CliqueGraph`):

1. **Edgeless `s`-stable graph counterexamples**:
   evaluating `(nonSStableGraph (s * (l + 1) + 1) s).chromaticNumber = s + 1`, deducing
   positive `s`-colorability defect, and proving
   `Papers.arxiv_2206_00836.exists_gt_and_kneser_eq_zero_and_one_le_ceil_cd` and
   `Papers.arxiv_2206_00836.exists_max_lt_and_kneser_eq_zero_and_one_le_ceil_cd`.
2. **Nonempty `s`-stable hypergraph counterexamples**:
   constructing `Papers.arxiv_2206_00836.shaebaniFreeHypergraph r s l` on
   `Fin (l * s * (r * s - 1))`, proving
   `(((shaebaniFreeHypergraph r s l).sStableSub s).kneserHypergraph r).chromaticNumber = 1` and
   `r ≤ (shaebaniFreeHypergraph r s l).colorabilityDefect s`, and deducing
   `Papers.arxiv_2206_00836.exists_gt_and_kneser_eq_one_and_two_le_ceil_cd` and
   `Papers.arxiv_2206_00836.exists_gt_and_kneser_eq_one_and_two_le_ceil_ecd`.
3. **Concrete intended-domain witnesses**:
   non-vacuity checks at `(r, s, l) = (2, 3, 2)` (`n = 10` and `n = 30`).

## Main declarations

- `Papers.arxiv_2206_00836.add_val_mod_eq_left`,
  `Papers.arxiv_2206_00836.mod_eq_zero_of_add_mod_eq_zero`,
  `Papers.arxiv_2206_00836.card_filter_mod_eq_zero`,
  `Papers.arxiv_2206_00836.ncard_multiples`,
  `Papers.arxiv_2206_00836.isSStable_multiples`,
  `Papers.arxiv_2206_00836.chromaticNumber_kneserHypergraph_eq_one_of_subset_ncard_lt`,
  `Papers.arxiv_2206_00836.two_le_ceil_div_sub_one_of_le`,
  `Papers.arxiv_2206_00836.ceil_colorabilityDefect_le_ceil_equitable`.
- `Papers.arxiv_2206_00836.chromaticNumber_nonSStableGraph_mul_succ_add_one`,
  `Papers.arxiv_2206_00836.one_le_colorabilityDefect_nonSStableGraph_mul_succ_add_one`,
  `Papers.arxiv_2206_00836.one_le_ceil_colorabilityDefect_nonSStableGraph_mul_succ_add_one`,
  `Papers.arxiv_2206_00836.exists_gt_and_kneser_eq_zero_and_one_le_ceil_cd`,
  `Papers.arxiv_2206_00836.exists_max_lt_and_kneser_eq_zero_and_one_le_ceil_cd`.
- `Papers.arxiv_2206_00836.shaebaniFreeHypergraph`,
  `Papers.arxiv_2206_00836.hasNonemptyEdges_shaebaniFreeHypergraph`,
  `Papers.arxiv_2206_00836.sStableSub_shaebaniFreeHypergraph_edgeSet`,
  `Papers.arxiv_2206_00836.chromaticNumber_kneserHypergraph_sStableSub_shaebaniFreeHypergraph`,
  `Papers.arxiv_2206_00836.le_colorabilityDefect_shaebaniFreeHypergraph`,
  `Papers.arxiv_2206_00836.two_le_ceil_colorabilityDefect_shaebaniFreeHypergraph`,
  `Papers.arxiv_2206_00836.exists_gt_and_kneser_eq_one_and_two_le_ceil_cd`,
  `Papers.arxiv_2206_00836.exists_gt_and_kneser_eq_one_and_two_le_ceil_ecd`.
- `Papers.arxiv_2206_00836.nonSStableGraph_ten_three_witness`,
  `Papers.arxiv_2206_00836.shaebaniFreeHypergraph_two_three_two_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.00836v1`):
- Problem 1 (`\label{GeneralProblem1}`, `main.tex:287–289`) and Subsection 1.2 first theorem
  (`\label{Freers1}`, `main.tex:371–379`, proof `main.tex:576–587`).
- Problem 2 (`\label{GeneralProblem2}`, `main.tex:291–294`) and Subsection 1.2 second theorem
  (`\label{Freers2}`, `main.tex:381–388`, proof `main.tex:592–632`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_00836

open Hypergraph SimpleGraph
open scoped Finset Function Hypergraph

/-! ### 1. Shared Grid Arithmetic and Kneser Intersection Helpers -/

section GridHelpers

private lemma val_add_mod_left (d m : ℕ) (x y : Fin (d * m)) :
    (x + y).val % d = (x.val % d + y.val % d) % d := by
  rw [Fin.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_right d m), Nat.add_mod]

/-- Adding a grid element `y` (`y.val % d = 0`) in `Fin (d * m)` preserves `x.val % d`. -/
theorem add_val_mod_eq_left {d m : ℕ} (x : Fin (d * m)) {y : Fin (d * m)}
    (hy : y.val % d = 0) : (x + y).val % d = x.val % d := by
  rw [val_add_mod_left, hy, add_zero, Nat.mod_mod]

/-- If `x` and `x + y` both lie in `{z : Fin (d * m) | z.val % d = 0}`, then so does `y`. -/
theorem mod_eq_zero_of_add_mod_eq_zero {d m : ℕ} {x y : Fin (d * m)}
    (hx : x.val % d = 0) (hxy : (x + y).val % d = 0) : y.val % d = 0 := by
  have h := val_add_mod_left d m x y
  rw [hxy, hx, zero_add, Nat.mod_mod] at h
  exact h.symm

/-- For `1 ≤ d`, the filter `{x : Fin (d * m) | x.val % d = 0}` has cardinality `m`. -/
theorem card_filter_mod_eq_zero {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    #{x : Fin (d * m) | x.val % d = 0} = m := by
  let f : Fin m → Fin (d * m) := fun k ↦ ⟨d * k.val, Nat.mul_lt_mul_of_pos_left k.isLt hd⟩
  have hf_inj : Function.Injective f := fun k₁ k₂ hEq ↦
    Fin.ext (Nat.mul_left_cancel hd (Fin.mk.inj hEq))
  have himg : Finset.univ.image f = Finset.univ.filter (fun x : Fin (d * m) ↦ x.val % d = 0) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨k, rfl⟩
      exact Nat.mul_mod_right d k.val
    · intro hx
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hx
      have hlt : q < m := Nat.lt_of_mul_lt_mul_left (hq ▸ x.isLt)
      exact ⟨⟨q, hlt⟩, Fin.ext hq.symm⟩
  change (Finset.univ.filter (fun x : Fin (d * m) ↦ x.val % d = 0)).card = m
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

/-- For `1 ≤ d`, the set `{x : Fin (d * m) | x.val % d = 0}` has `ncard` equal to `m`. -/
theorem ncard_multiples {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    ({x : Fin (d * m) | x.val % d = 0} : Set (Fin (d * m))).ncard = m := by
  have hcoe : ((Finset.univ.filter (fun x : Fin (d * m) ↦ x.val % d = 0) : Finset (Fin (d * m))) :
      Set (Fin (d * m))) = {x : Fin (d * m) | x.val % d = 0} := by
    ext x; simp
  rw [← hcoe, Set.ncard_coe_finset]
  exact card_filter_mod_eq_zero hd m

/-- For `s ≤ d`, the `d`-spaced grid `{x : Fin (d * m) | x.val % d = 0}` is `s`-stable. -/
theorem isSStable_multiples {d m s : ℕ} (hsd : s ≤ d) :
    ({x : Fin (d * m) | x.val % d = 0} : Set (Fin (d * m))).IsSStable s := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hs0 : s = 0 := by omega
    subst hs0
    exact Set.isSStable_zero _
  · rw [Set.isSStable_iff]
    intro x hx y hy hxy
    simp only [Set.mem_ofPred_eq] at hx hy
    obtain ⟨qx, hdx⟩ := Nat.dvd_of_mod_eq_zero hx
    obtain ⟨qy, hdy⟩ := Nat.dvd_of_mod_eq_zero hy
    have hqx_lt : qx < m := Nat.lt_of_mul_lt_mul_left (hdx ▸ x.isLt)
    have hqy_lt : qy < m := Nat.lt_of_mul_lt_mul_left (hdy ▸ y.isLt)
    have hq_ne : qx ≠ qy := fun hEq ↦ hxy (Fin.ext (by rw [hdx, hdy, hEq]))
    have hdiff : ((x.val : ℤ) - (y.val : ℤ)) = (d : ℤ) * ((qx : ℤ) - (qy : ℤ)) := by
      rw [hdx, hdy]; push_cast; ring
    rw [hdiff, abs_mul, Nat.abs_cast]
    have h1 : (1 : ℤ) ≤ |(qx : ℤ) - (qy : ℤ)| := by rw [le_abs]; omega
    have h2 : |(qx : ℤ) - (qy : ℤ)| ≤ (m : ℤ) - 1 := by rw [abs_le]; omega
    exact ⟨by nlinarith, by push_cast; nlinarith⟩

/-- If every hyperedge of a nonempty hypergraph `H` has size at least `k` and lies in a finite set
`A` with `A.ncard < r * k`, then `(H.kneserHypergraph r).chromaticNumber = 1`. -/
theorem chromaticNumber_kneserHypergraph_eq_one_of_subset_ncard_lt {V : Type*}
    {H : Hypergraph V} {A : Set V} {r k : ℕ} (hAfin : A.Finite) (hEne : E(H).Nonempty)
    (hsub : ∀ e ∈ E(H), e ⊆ A ∧ k ≤ e.ncard) (hlt : A.ncard < r * k) :
    (H.kneserHypergraph r).chromaticNumber = 1 := by
  rw [Hypergraph.chromaticNumber_kneserHypergraph_eq_one_iff]
  refine ⟨hEne, fun F hFE hFfin hFcard hFdisj ↦ ?_⟩
  let _ : Fintype ↥F := hFfin.fintype
  classical
  let tb : ↥F → Finset V := fun b ↦ (hAfin.subset (hsub b.1 (hFE b.2)).1).toFinset
  have htb_disj : Pairwise fun b₁ b₂ : ↥F ↦ Disjoint (tb b₁) (tb b₂) := by
    intro b₁ b₂ hbne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact Set.disjoint_left.mp (hFdisj b₁.2 b₂.2 (fun h ↦ hbne (Subtype.ext h)))
      ((Set.Finite.mem_toFinset _).mp hv₁) ((Set.Finite.mem_toFinset _).mp hv₂)
  have htb_card : ∀ b : ↥F, k ≤ (tb b).card := fun b ↦ by
    rw [← Set.ncard_eq_toFinset_card _ (hAfin.subset (hsub b.1 (hFE b.2)).1)]
    exact (hsub b.1 (hFE b.2)).2
  have hbiUnion_sub : Finset.univ.biUnion tb ⊆ hAfin.toFinset := by
    intro v hv
    rw [Finset.mem_biUnion] at hv
    obtain ⟨b, -, hvb⟩ := hv
    exact (hAfin.mem_toFinset).mpr
      ((hsub b.1 (hFE b.2)).1 ((Set.Finite.mem_toFinset _).mp hvb))
  have hF_fintype_card : Fintype.card ↥F = r := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hFcard]
  have hle_tot : r * k ≤ A.ncard := by
    calc r * k
        = ∑ _b : ↥F, k := by simp [hF_fintype_card]
      _ ≤ ∑ b : ↥F, (tb b).card := Finset.sum_le_sum fun b _ ↦ htb_card b
      _ = (Finset.univ.biUnion tb).card :=
          (Finset.card_biUnion fun b₁ _ b₂ _ hbne ↦ htb_disj hbne).symm
      _ ≤ hAfin.toFinset.card := Finset.card_le_card hbiUnion_sub
      _ = A.ncard := (Set.ncard_eq_toFinset_card A hAfin).symm
  omega

/-- If `2 ≤ r` and `r ≤ d`, then `2 ≤ ⌈(d : ℚ) / (r - 1)⌉₊`. -/
theorem two_le_ceil_div_sub_one_of_le {d r : ℕ} (hr : 2 ≤ r) (hrd : r ≤ d) :
    2 ≤ ⌈(d : ℚ) / ((r : ℚ) - 1)⌉₊ := by
  have hr_pos : (0 : ℚ) < (r : ℚ) - 1 := by exact_mod_cast (show (0 : ℤ) < (r : ℤ) - 1 by omega)
  have hlt : (1 : ℕ) < ⌈(d : ℚ) / ((r : ℚ) - 1)⌉₊ := by
    rw [Nat.lt_ceil, Nat.cast_one, lt_div_iff₀ hr_pos, one_mul]
    have hrd_q : (r : ℚ) ≤ (d : ℚ) := Nat.cast_le.mpr hrd
    linarith
  omega

/-- Monotonicity from normalized classical ceiling colorability defect to normalized equitable
ceiling colorability defect for any hypergraph `H` with nonempty edges and `2 ≤ r`. -/
theorem ceil_colorabilityDefect_le_ceil_equitable {V : Type*} {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) {r s : ℕ} (hr : 2 ≤ r) :
    ⌈(H.colorabilityDefect s : ℚ) / ((r : ℚ) - 1)⌉₊ ≤
      ⌈(H.equitableColorabilityDefect s : ℚ) / ((r : ℚ) - 1)⌉₊ := by
  have hr_nn : (0 : ℚ) ≤ (r : ℚ) - 1 := by exact_mod_cast (show (0 : ℤ) ≤ (r : ℤ) - 1 by omega)
  exact Nat.ceil_mono (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Hypergraph.colorabilityDefect_le_equitableColorabilityDefect hne s)) hr_nn)

end GridHelpers

/-! ### 2. Arbitrarily Large Graph Counterexamples with Edgeless `s`-Stable Subgraph -/

section FreeParametersEdgeless

/-- For `2 ≤ s` and `1 ≤ l`, the non-`s`-stable graph `nonSStableGraph (s * (l + 1) + 1) s` has
chromatic number `s + 1`. -/
theorem chromaticNumber_nonSStableGraph_mul_succ_add_one {s l : ℕ} (hs : 2 ≤ s) (hl : 1 ≤ l) :
    (nonSStableGraph (s * (l + 1) + 1) s).chromaticNumber = ((s + 1 : ℕ) : ℕ∞) := by
  rw [chromaticNumber_nonSStableGraph (a := l + 1) (b := 1) (by omega) hs (by ring) (by omega)]
  congr 1
  have hl_pos : (0 : ℚ) < ((l + 1 : ℕ) : ℚ) := by positivity
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ hl_pos]
    exact_mod_cast (show s * (l + 1) + 1 ≤ (s + 1) * (l + 1) by nlinarith)
  · have hlt : s < ⌈((s * (l + 1) + 1 : ℕ) : ℚ) / ((l + 1 : ℕ) : ℚ)⌉₊ := by
      rw [Nat.lt_ceil, lt_div_iff₀ hl_pos]
      exact_mod_cast (show s * (l + 1) < s * (l + 1) + 1 by omega)
    omega

/-- For `2 ≤ s` and `1 ≤ l`, `nonSStableGraph (s * (l + 1) + 1) s` is not `s`-colorable, so its
hypergraph `s`-colorability defect is at least `1`. -/
theorem one_le_colorabilityDefect_nonSStableGraph_mul_succ_add_one {s l : ℕ}
    (hs : 2 ≤ s) (hl : 1 ≤ l) :
    1 ≤ ((nonSStableGraph (s * (l + 1) + 1) s).toHypergraph).colorabilityDefect s := by
  have hpos : 0 < ((nonSStableGraph (s * (l + 1) + 1) s).toHypergraph).colorabilityDefect s := by
    rw [Hypergraph.pos_colorabilityDefect_iff_not_colorable (Set.toFinite _)
      (SimpleGraph.hasNonemptyEdges_toHypergraph _), SimpleGraph.colorable_toHypergraph_iff]
    intro hcol
    have hle := hcol.chromaticNumber_le
    rw [chromaticNumber_nonSStableGraph_mul_succ_add_one hs hl] at hle
    have hnat : s + 1 ≤ s := Nat.cast_le.mp hle
    omega
  omega

/-- For `2 ≤ r`, `2 ≤ s`, and `1 ≤ l`,
`1 ≤ ⌈cd^s(nonSStableGraph (s * (l + 1) + 1) s) / (r - 1)⌉₊`. -/
theorem one_le_ceil_colorabilityDefect_nonSStableGraph_mul_succ_add_one {r s l : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hl : 1 ≤ l) :
    1 ≤ ⌈(((nonSStableGraph (s * (l + 1) + 1) s).toHypergraph).colorabilityDefect s : ℚ) /
      ((r : ℚ) - 1)⌉₊ := by
  have hcd := one_le_colorabilityDefect_nonSStableGraph_mul_succ_add_one hs hl
  have hcd_pos : (0 : ℚ) <
      (((nonSStableGraph (s * (l + 1) + 1) s).toHypergraph).colorabilityDefect s : ℚ) := by
    exact_mod_cast (show 0 < _ by omega)
  have hr_pos : (0 : ℚ) < (r : ℚ) - 1 := by exact_mod_cast (show (0 : ℤ) < (r : ℤ) - 1 by omega)
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hcd_pos hr_pos)).ne'

/-- **Arbitrarily large graph counterexamples with edgeless `s`-stable subgraph.** For all
integers `2 ≤ r`, `2 ≤ s`, and `2 ≤ l`, there exist `n > l` and a graph `G : SimpleGraph (Fin n)`
such that `((G.toHypergraph.sStableSub s).kneserHypergraph r).chromaticNumber = 0` while
`1 ≤ ⌈(G.toHypergraph.colorabilityDefect s : ℚ) / (r - 1)⌉₊`. -/
theorem exists_gt_and_kneser_eq_zero_and_one_le_ceil_cd {r s l : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hl : 2 ≤ l) :
    ∃ n : ℕ, l < n ∧ ∃ G : SimpleGraph (Fin n),
      ((G.toHypergraph.sStableSub s).kneserHypergraph r).chromaticNumber = 0 ∧
      1 ≤ ⌈(G.toHypergraph.colorabilityDefect s : ℚ) / ((r : ℚ) - 1)⌉₊ :=
  ⟨s * (l + 1) + 1, by nlinarith, nonSStableGraph (s * (l + 1) + 1) s,
    chromaticNumber_kneserHypergraph_sStableSub_nonSStableGraph (by omega),
    one_le_ceil_colorabilityDefect_nonSStableGraph_mul_succ_add_one hr hs (by omega)⟩

/-- **Threshold corollary above `max (2 * r) (max (2 * s) l)`.** For all integers `2 ≤ r`,
`2 ≤ s`, and `l : ℕ`, there exist `n > max (2 * r) (max (2 * s) l)` and a graph
`G : SimpleGraph (Fin n)` whose `s`-stable Kneser chromatic number is `0` while both normalized
classical and equitable `s`-colorability defects are at least `1`. -/
theorem exists_max_lt_and_kneser_eq_zero_and_one_le_ceil_cd {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (l : ℕ) :
    ∃ n : ℕ, max (2 * r) (max (2 * s) l) < n ∧ ∃ G : SimpleGraph (Fin n),
      ((G.toHypergraph.sStableSub s).kneserHypergraph r).chromaticNumber = 0 ∧
      1 ≤ ⌈(G.toHypergraph.colorabilityDefect s : ℚ) / ((r : ℚ) - 1)⌉₊ ∧
      1 ≤ ⌈(G.toHypergraph.equitableColorabilityDefect s : ℚ) / ((r : ℚ) - 1)⌉₊ := by
  let L := max (2 * r) (max (2 * s) l)
  have hL : 2 ≤ L := by have := le_max_left (2 * r) (max (2 * s) l); omega
  obtain ⟨n, hn, G, hchi, hcd⟩ := exists_gt_and_kneser_eq_zero_and_one_le_ceil_cd hr hs hL
  exact ⟨n, hn, G, hchi, hcd,
    hcd.trans (ceil_colorabilityDefect_le_ceil_equitable
      (SimpleGraph.hasNonemptyEdges_toHypergraph G) hr)⟩

end FreeParametersEdgeless

/-! ### 3. Arbitrarily Large Hypergraph Counterexamples with Nonempty `s`-Stable Subhypergraph -/

section ShaebaniFreeHypergraph

/-- Shaebani's free-parameter counterexample hypergraph on `Fin (l * s * (r * s - 1))`: its
hyperedges are all `s`-element subsets of the `(l * s)`-spaced grid `{x | x.val % (l * s) = 0}`
together with all edges of `nonSStableGraph (l * s * (r * s - 1)) s`. -/
@[expose] def shaebaniFreeHypergraph (r s l : ℕ) : Hypergraph (Fin (l * s * (r * s - 1))) where
  vertexSet := Set.univ
  edgeSet :=
    {B : Set (Fin (l * s * (r * s - 1))) |
        B ⊆ {x | x.val % (l * s) = 0} ∧ B.ncard = s} ∪
      E((nonSStableGraph (l * s * (r * s - 1)) s).toHypergraph)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `shaebaniFreeHypergraph`. -/
theorem shaebaniFreeHypergraph_def (r s l : ℕ) :
    shaebaniFreeHypergraph r s l =
      { vertexSet := Set.univ
        edgeSet :=
          {B : Set (Fin (l * s * (r * s - 1))) |
              B ⊆ {x | x.val % (l * s) = 0} ∧ B.ncard = s} ∪
            E((nonSStableGraph (l * s * (r * s - 1)) s).toHypergraph)
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp]
theorem shaebaniFreeHypergraph_vertexSet (r s l : ℕ) :
    V(shaebaniFreeHypergraph r s l) = Set.univ := rfl

@[simp, grind =]
theorem mem_shaebaniFreeHypergraph_edgeSet_iff {r s l : ℕ}
    {e : Set (Fin (l * s * (r * s - 1)))} :
    e ∈ E(shaebaniFreeHypergraph r s l) ↔
      (e ⊆ {x | x.val % (l * s) = 0} ∧ e.ncard = s) ∨
        e ∈ E((nonSStableGraph (l * s * (r * s - 1)) s).toHypergraph) := Iff.rfl

/-- For `1 ≤ s`, every hyperedge of `shaebaniFreeHypergraph r s l` is nonempty. -/
theorem hasNonemptyEdges_shaebaniFreeHypergraph {r s l : ℕ} (hs : 1 ≤ s) :
    (shaebaniFreeHypergraph r s l).HasNonemptyEdges := by
  intro e he
  rcases mem_shaebaniFreeHypergraph_edgeSet_iff.mp he with ⟨-, hcard⟩ | heG
  · exact (Set.ncard_pos (Set.toFinite e)).mp (by omega)
  · exact SimpleGraph.hasNonemptyEdges_toHypergraph _ e heG

/-- For `1 ≤ l`, the `s`-stable hyperedges of `shaebaniFreeHypergraph r s l` are precisely the
`s`-element subsets of the `(l * s)`-spaced grid `{x | x.val % (l * s) = 0}`. -/
theorem sStableSub_shaebaniFreeHypergraph_edgeSet {r s l : ℕ} (hl : 1 ≤ l) :
    E((shaebaniFreeHypergraph r s l).sStableSub s) =
      {B : Set (Fin (l * s * (r * s - 1))) | B ⊆ {x | x.val % (l * s) = 0} ∧ B.ncard = s} := by
  ext e
  rw [Hypergraph.mem_sStableSub_edgeSet_iff, mem_shaebaniFreeHypergraph_edgeSet_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hgrid | heG, hstab⟩
    · exact hgrid
    · exfalso
      have hm : e ∈ E((nonSStableGraph (l * s * (r * s - 1)) s).toHypergraph.sStableSub s) :=
        Hypergraph.mem_sStableSub_edgeSet_iff.mpr ⟨heG, hstab⟩
      rw [sStableSub_toHypergraph_nonSStableGraph_edgeSet] at hm
      exact hm
  · intro ⟨hsub, hcard⟩
    have hgrid_stab : ({x : Fin (l * s * (r * s - 1)) | x.val % (l * s) = 0}).IsSStable s :=
      isSStable_multiples (d := l * s) (m := r * s - 1) (Nat.le_mul_of_pos_left s hl)
    exact ⟨Or.inl ⟨hsub, hcard⟩, hgrid_stab.subset hsub⟩

/-- For `2 ≤ r`, `1 ≤ s`, and `1 ≤ l`, the general `r`-uniform Kneser hypergraph of
`(shaebaniFreeHypergraph r s l).sStableSub s` has chromatic number `1`. -/
theorem chromaticNumber_kneserHypergraph_sStableSub_shaebaniFreeHypergraph {r s l : ℕ}
    (hr : 2 ≤ r) (hs : 1 ≤ s) (hl : 1 ≤ l) :
    (((shaebaniFreeHypergraph r s l).sStableSub s).kneserHypergraph r).chromaticNumber = 1 := by
  let A : Set (Fin (l * s * (r * s - 1))) := {x | x.val % (l * s) = 0}
  have hAncard : A.ncard = r * s - 1 :=
    ncard_multiples (d := l * s) (by nlinarith) (r * s - 1)
  have hs_le : s ≤ A.ncard := by
    rw [hAncard]
    have : 2 * s ≤ r * s := Nat.mul_le_mul_right s hr
    omega
  obtain ⟨B₀, hB₀sub, hB₀card⟩ := Set.exists_subset_card_eq hs_le
  have hE_eq := sStableSub_shaebaniFreeHypergraph_edgeSet (r := r) (s := s) hl
  have hEne : E((shaebaniFreeHypergraph r s l).sStableSub s).Nonempty :=
    ⟨B₀, hE_eq ▸ ⟨hB₀sub, hB₀card⟩⟩
  have hrs_pos : 1 ≤ r * s := by nlinarith
  refine chromaticNumber_kneserHypergraph_eq_one_of_subset_ncard_lt (A := A) (k := s)
    (Set.toFinite A) hEne (fun e he ↦ ?_) (by rw [hAncard]; omega)
  rw [hE_eq] at he
  exact ⟨he.1, he.2.symm.le⟩

private def minBackDist {n : ℕ} [NeZero n] {S : Finset (Fin n)}
    (hSne : S.Nonempty) (x : Fin n) : Fin n :=
  (Finset.univ.filter fun d : Fin n ↦ x - d ∈ S).min' (by
    obtain ⟨s₀, hs₀⟩ := hSne
    exact ⟨x - s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [sub_sub_self]; exact hs₀⟩⟩)

private def prevInSet {n : ℕ} [NeZero n] {S : Finset (Fin n)}
    (hSne : S.Nonempty) (x : Fin n) : Fin n :=
  x - minBackDist hSne x

private lemma prevInSet_mem {n : ℕ} [NeZero n] {S : Finset (Fin n)}
    (hSne : S.Nonempty) (x : Fin n) : prevInSet hSne x ∈ S :=
  (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter fun d : Fin n ↦ x - d ∈ S) _)).2

private lemma same_color_on_backward_arc {r s l : ℕ} [NeZero (l * s * (r * s - 1))]
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hl : 1 ≤ l)
    {S : Finset (Fin (l * s * (r * s - 1)))} (hSne : S.Nonempty)
    (c : ((nonSStableGraph (l * s * (r * s - 1)) s).induce
      ((S : Set (Fin (l * s * (r * s - 1))))ᶜ)).Coloring (Fin s))
    {a₁ a₂ : Fin (l * s * (r * s - 1))}
    (ha₁_mod : a₁.val % (l * s) = 0) (ha₂_mod : a₂.val % (l * s) = 0)
    (ha₁ : a₁ ∉ (S : Set (Fin (l * s * (r * s - 1)))))
    (ha₂ : a₂ ∉ (S : Set (Fin (l * s * (r * s - 1)))))
    (hprev : prevInSet hSne a₁ = prevInSet hSne a₂) :
    c ⟨a₁, ha₁⟩ = c ⟨a₂, ha₂⟩ := by
  let n := l * s * (r * s - 1)
  have hrs4 : 4 ≤ r * s := by nlinarith
  have hn_pos : 0 < n := NeZero.pos n
  have hsn : s ≤ n :=
    (Nat.le_mul_of_pos_left s hl).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hδ_pos : ∀ x : Fin n, x ∉ (S : Set (Fin n)) → 1 ≤ (minBackDist hSne x).val :=
    fun x hxS ↦ Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have hmem := prevInSet_mem hSne x
      have hδ0 : minBackDist hSne x = 0 := Fin.ext h0
      dsimp only [prevInSet] at hmem
      rw [hδ0, sub_zero] at hmem
      exact hxS hmem
  have harc_notMem : ∀ (x : Fin n) (u : ℕ) (hu_lt : u < n),
      1 ≤ u → u ≤ (minBackDist hSne x).val →
        prevInSet hSne x + ⟨u, hu_lt⟩ ∉ (S : Set (Fin n)) := by
    intro x u hu_lt hu1 hule hx_in
    let k : Fin n := ⟨(minBackDist hSne x).val - u, by omega⟩
    have hk_add : (⟨u, hu_lt⟩ : Fin n) + k = minBackDist hSne x :=
      Fin.ext (by
        rw [Fin.val_add]
        dsimp [k]
        rw [Nat.add_sub_of_le hule, Nat.mod_eq_of_lt (minBackDist hSne x).isLt])
    have hsub_eq : x - k = prevInSet hSne x + ⟨u, hu_lt⟩ := by
      dsimp only [prevInSet]; rw [← hk_add]; abel
    have hle_min : (minBackDist hSne x).val ≤ k.val :=
      Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsub_eq.symm ▸ hx_in⟩)
    dsimp only [k] at hle_min; omega
  have hle_case : ∀ x₁ x₂ : Fin n,
      x₁.val % (l * s) = 0 → x₂.val % (l * s) = 0 →
      (hx₁ : x₁ ∉ (S : Set (Fin n))) → (hx₂ : x₂ ∉ (S : Set (Fin n))) →
      prevInSet hSne x₁ = prevInSet hSne x₂ →
      (minBackDist hSne x₁).val ≤ (minBackDist hSne x₂).val →
      c ⟨x₁, hx₁⟩ = c ⟨x₂, hx₂⟩ := by
    intro x₁ x₂ hx₁_mod hx₂_mod hx₁ hx₂ hp hd_le
    have hd₁_pos : 1 ≤ (minBackDist hSne x₁).val := hδ_pos x₁ hx₁
    have hd₂_lt : (minBackDist hSne x₂).val < n := (minBackDist hSne x₂).isLt
    let diff : Fin n := ⟨(minBackDist hSne x₂).val - (minBackDist hSne x₁).val, by omega⟩
    have hδ_sum : minBackDist hSne x₁ + diff = minBackDist hSne x₂ :=
      Fin.ext (by
        rw [Fin.val_add]
        dsimp [diff]
        rw [Nat.add_sub_of_le hd_le, Nat.mod_eq_of_lt hd₂_lt])
    have hx_sum : x₁ + diff = x₂ := by
      calc x₁ + diff = (prevInSet hSne x₁ + minBackDist hSne x₁) + diff := by simp [prevInSet]
        _ = prevInSet hSne x₂ + (minBackDist hSne x₁ + diff) := by rw [hp, add_assoc]
        _ = x₂ := by rw [hδ_sum]; simp [prevInSet]
    have hdiff_mod : diff.val % (l * s) = 0 :=
      mod_eq_zero_of_add_mod_eq_zero (d := l * s) (m := r * s - 1) hx₁_mod (hx_sum ▸ hx₂_mod)
    let m := diff.val / s
    have hms : m * s = diff.val :=
      Nat.div_mul_cancel ((dvd_mul_left s l).trans (Nat.dvd_of_mod_eq_zero hdiff_mod))
    have hU : ∀ j ≤ m * s, x₁ + ⟨j % n, Nat.mod_lt j hn_pos⟩ ∈ (S : Set (Fin n))ᶜ := by
      intro j hj
      have hj_lt : j < n := by have := diff.isLt; omega
      have hj_sum_lt : (minBackDist hSne x₁).val + j < n := by dsimp [diff] at hms; omega
      have hsum_j : x₁ + ⟨j % n, Nat.mod_lt j hn_pos⟩ =
          prevInSet hSne x₂ + ⟨(minBackDist hSne x₁).val + j, hj_sum_lt⟩ := by
        have hmod_j : (⟨j % n, Nat.mod_lt j hn_pos⟩ : Fin n) = ⟨j, hj_lt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hj_lt)
        rw [hmod_j]
        calc x₁ + ⟨j, hj_lt⟩
            = (prevInSet hSne x₁ + minBackDist hSne x₁) + ⟨j, hj_lt⟩ := by simp [prevInSet]
          _ = prevInSet hSne x₂ + (minBackDist hSne x₁ + ⟨j, hj_lt⟩) := by rw [hp, add_assoc]
          _ = prevInSet hSne x₂ + ⟨(minBackDist hSne x₁).val + j, hj_sum_lt⟩ := by
              congr 1; exact Fin.ext (by rw [Fin.val_add]; exact Nat.mod_eq_of_lt hj_sum_lt)
      rw [hsum_j]
      exact harc_notMem x₂ ((minBackDist hSne x₁).val + j) hj_sum_lt
        (by omega) (by dsimp [diff] at hms; omega)
    have hper := coloring_periodic_mul_of_interval_mem hsn c x₁ m hU
    refine (congrArg c (Subtype.ext rfl)).trans (hper.trans (congrArg c (Subtype.ext ?_)))
    have hms_fin : (⟨(m * s) % n, Nat.mod_lt (m * s) hn_pos⟩ : Fin n) = diff :=
      Fin.ext (by dsimp only; rw [hms, Nat.mod_eq_of_lt diff.isLt])
    exact congrArg (x₁ + ·) hms_fin |>.trans hx_sum
  rcases le_total (minBackDist hSne a₁).val (minBackDist hSne a₂).val with hle | hge
  · exact hle_case a₁ a₂ ha₁_mod ha₂_mod ha₁ ha₂ hprev hle
  · exact (hle_case a₂ a₁ ha₂_mod ha₁_mod ha₂ ha₁ hprev.symm hge).symm

/-- **Lower bound on the `s`-colorability defect of `shaebaniFreeHypergraph r s l`.** For `2 ≤ r`,
`2 ≤ s`, and `1 ≤ l`, `r ≤ (shaebaniFreeHypergraph r s l).colorabilityDefect s`. -/
theorem le_colorabilityDefect_shaebaniFreeHypergraph {r s l : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hl : 1 ≤ l) :
    r ≤ (shaebaniFreeHypergraph r s l).colorabilityDefect s := by
  let n := l * s * (r * s - 1)
  have hn_ge : 6 ≤ n := by
    have hrs4 : 4 ≤ r * s := by nlinarith
    exact Nat.mul_le_mul (show 2 ≤ l * s by nlinarith) (show 3 ≤ r * s - 1 by omega)
  have : NeZero n := ⟨by omega⟩
  by_contra hlt
  obtain ⟨S₀, -, hS₀card, hcol₀⟩ :=
    Hypergraph.exists_subset_ncard_eq_colorabilityDefect
      (hasNonemptyEdges_shaebaniFreeHypergraph (r := r) (s := s) (l := l) (by omega)) s
  have hS₀_le : S₀.ncard ≤ r - 1 := by omega
  let S_raw : Finset (Fin n) := (Set.toFinite S₀).toFinset
  have hS_raw_card : S_raw.card = S₀.ncard := (Set.ncard_eq_toFinset_card S₀ _).symm
  let S : Finset (Fin n) := if S_raw.Nonempty then S_raw else {0}
  have hSne : S.Nonempty := by by_cases hne : S_raw.Nonempty <;> simp [S, hne]
  have hScard_le : S.card ≤ r - 1 := by by_cases hne : S_raw.Nonempty <;> simp [S, hne] <;> omega
  have hS₀_sub : S₀ ⊆ (S : Set (Fin n)) := fun x hx ↦ by
    have hx' : x ∈ S_raw := (Set.Finite.mem_toFinset _).mpr hx
    have hne : S_raw.Nonempty := ⟨x, hx'⟩
    simpa [S, hne] using hx'
  have hsub_del :
      ((shaebaniFreeHypergraph r s l).deleteVertices (S : Set (Fin n))).IsSubhypergraph
        ((shaebaniFreeHypergraph r s l).deleteVertices S₀) :=
    ⟨Set.sdiff_subset_sdiff Set.Subset.rfl hS₀_sub, fun e he ↦ by
      rw [Hypergraph.mem_deleteVertices_edgeSet_iff] at he ⊢
      exact ⟨he.1, he.2.mono_right hS₀_sub⟩⟩
  obtain ⟨col, hprop⟩ := hsub_del.colorable hcol₀
  let c : ((nonSStableGraph n s).induce (S : Set (Fin n))ᶜ).Coloring (Fin s) :=
    SimpleGraph.Coloring.mk (fun x ↦ col ⟨x.1, Set.mem_univ x.1, x.2⟩) fun {x y} hadj hEq ↦ by
      have he_del : ({x.1, y.1} : Set (Fin n)) ∈
          E((shaebaniFreeHypergraph r s l).deleteVertices (S : Set (Fin n))) := by
        rw [Hypergraph.mem_deleteVertices_edgeSet_iff, mem_shaebaniFreeHypergraph_edgeSet_iff]
        refine ⟨Or.inr (SimpleGraph.mem_toHypergraph_edgeSet_iff.mpr ⟨x.1, y.1, hadj, rfl⟩),
          Set.disjoint_left.mpr fun z hz hzS ↦ ?_⟩
        rcases hz with rfl | rfl <;> [exact x.2 hzS; exact y.2 hzS]
      obtain ⟨u, hue, v, hve, hne_uv⟩ := hprop _ he_del
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hue hve
      rcases hue with hux | huy <;> rcases hve with hvx | hvy
      · exact hne_uv (congrArg col (Subtype.ext (hux.trans hvx.symm)))
      · exact hne_uv ((congrArg col (Subtype.ext hux)).trans
          (hEq.trans (congrArg col (Subtype.ext hvy.symm))))
      · exact hne_uv ((congrArg col (Subtype.ext huy)).trans
          (hEq.symm.trans (congrArg col (Subtype.ext hvx.symm))))
      · exact hne_uv (congrArg col (Subtype.ext (huy.trans hvy.symm)))
  let A : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ x.val % (l * s) = 0)
  have hAcard : A.card = r * s - 1 :=
    card_filter_mod_eq_zero (d := l * s) (by nlinarith) (r * s - 1)
  have hsdiff_gt : S.card * (s - 1) < (A \ S).card := by
    have hle_add : A.card ≤ (A \ S).card + S.card := by
      have h1 := Finset.card_sdiff_add_card_inter A S
      have h2 : (A ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hmul_s : S.card * (s - 1) + S.card = S.card * s := by
      rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
    have hSr : S.card * s ≤ (r - 1) * s := Nat.mul_le_mul_right s hScard_le
    have hrs : (r - 1) * s + s = r * s := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hex_fiber : ∃ x₀ ∈ S, s ≤ #{a ∈ A \ S | prevInSet hSne a = x₀} := by
    by_contra hno; push Not at hno
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := prevInSet hSne) (s := A \ S) (t := S) (fun x _ ↦ prevInSet_mem hSne x)
    have hle_sum : (A \ S).card ≤ S.card * (s - 1) := by
      calc (A \ S).card
          = ∑ x₀ ∈ S, #{a ∈ A \ S | prevInSet hSne a = x₀} := hsum
        _ ≤ ∑ _x₀ ∈ S, (s - 1) := Finset.sum_le_sum fun x₀ hx₀ ↦ by have := hno x₀ hx₀; omega
        _ = S.card * (s - 1) := by simp
    omega
  obtain ⟨x₀, -, hx₀_card⟩ := hex_fiber
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hx₀_card
  have hB_mem : (B : Set (Fin n)) ∈
      E((shaebaniFreeHypergraph r s l).deleteVertices (S : Set (Fin n))) := by
    rw [Hypergraph.mem_deleteVertices_edgeSet_iff, mem_shaebaniFreeHypergraph_edgeSet_iff]
    refine ⟨Or.inl ⟨fun x hx ↦ ?_, by rw [Set.ncard_coe_finset, hBcard]⟩,
      Set.disjoint_left.mpr fun x hx hxS ↦ ?_⟩
    · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hBsub hx)).1).1).2
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hBsub hx)).1).2 (Finset.mem_coe.mp hxS)
  obtain ⟨u, huB, v, hvB, hne_col⟩ := hprop (B : Set (Fin n)) hB_mem
  have hu_filt := Finset.mem_filter.mp (hBsub (Finset.mem_coe.mp huB))
  have hv_filt := Finset.mem_filter.mp (hBsub (Finset.mem_coe.mp hvB))
  have huA := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu_filt.1).1).2
  have hvA := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv_filt.1).1).2
  exact hne_col (same_color_on_backward_arc hr hs hl hSne c huA hvA u.2.2 v.2.2
    (hu_filt.2.trans hv_filt.2.symm))

/-- For `2 ≤ r`, `2 ≤ s`, and `1 ≤ l`,
`2 ≤ ⌈((shaebaniFreeHypergraph r s l).colorabilityDefect s : ℚ) / (r - 1)⌉₊`. -/
theorem two_le_ceil_colorabilityDefect_shaebaniFreeHypergraph {r s l : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hl : 1 ≤ l) :
    2 ≤ ⌈((shaebaniFreeHypergraph r s l).colorabilityDefect s : ℚ) / ((r : ℚ) - 1)⌉₊ :=
  two_le_ceil_div_sub_one_of_le hr (le_colorabilityDefect_shaebaniFreeHypergraph hr hs hl)

/-- **Arbitrarily large hypergraph counterexamples with nonempty `s`-stable subhypergraph.** For
all integers `2 ≤ r`, `2 ≤ s`, and `2 ≤ l`, there exist `n > l` and a spanning hypergraph
`F : Hypergraph (Fin n)` with nonempty hyperedges such that
`((F.sStableSub s).kneserHypergraph r).chromaticNumber = 1` while
`2 ≤ ⌈(F.colorabilityDefect s : ℚ) / (r - 1)⌉₊`. -/
theorem exists_gt_and_kneser_eq_one_and_two_le_ceil_cd {r s l : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hl : 2 ≤ l) :
    ∃ n : ℕ, l < n ∧ ∃ F : Hypergraph (Fin n),
      V(F) = Set.univ ∧ F.HasNonemptyEdges ∧
      ((F.sStableSub s).kneserHypergraph r).chromaticNumber = 1 ∧
      2 ≤ ⌈(F.colorabilityDefect s : ℚ) / ((r : ℚ) - 1)⌉₊ := by
  have hrs4 : 4 ≤ r * s := by nlinarith
  have hgt : l < l * s * (r * s - 1) := by
    calc l < l * 2 := by omega
      _ ≤ l * s := Nat.mul_le_mul_left l hs
      _ ≤ (l * s) * (r * s - 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨l * s * (r * s - 1), hgt, shaebaniFreeHypergraph r s l,
    shaebaniFreeHypergraph_vertexSet r s l,
    hasNonemptyEdges_shaebaniFreeHypergraph (by omega),
    chromaticNumber_kneserHypergraph_sStableSub_shaebaniFreeHypergraph hr (by omega) (by omega),
    two_le_ceil_colorabilityDefect_shaebaniFreeHypergraph hr hs (by omega)⟩

/-- **Equitable-defect companion for free parameters.** Under `2 ≤ r`, `2 ≤ s`, and `2 ≤ l`, there
exist `n > l` and a spanning hypergraph `F : Hypergraph (Fin n)` with nonempty hyperedges such
that `((F.sStableSub s).kneserHypergraph r).chromaticNumber = 1` while
`2 ≤ ⌈(F.equitableColorabilityDefect s : ℚ) / (r - 1)⌉₊`. -/
theorem exists_gt_and_kneser_eq_one_and_two_le_ceil_ecd {r s l : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hl : 2 ≤ l) :
    ∃ n : ℕ, l < n ∧ ∃ F : Hypergraph (Fin n),
      V(F) = Set.univ ∧ F.HasNonemptyEdges ∧
      ((F.sStableSub s).kneserHypergraph r).chromaticNumber = 1 ∧
      2 ≤ ⌈(F.equitableColorabilityDefect s : ℚ) / ((r : ℚ) - 1)⌉₊ := by
  obtain ⟨n, hn, F, hV, hne, hchi, hcd⟩ :=
    exists_gt_and_kneser_eq_one_and_two_le_ceil_cd hr hs hl
  exact ⟨n, hn, F, hV, hne, hchi,
    hcd.trans (ceil_colorabilityDefect_le_ceil_equitable hne hr)⟩

end ShaebaniFreeHypergraph

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete intended-domain witness at `(r, s, l) = (2, 3, 2)` on `Fin 10`:
`nonSStableGraph 10 3` has chromatic number `4`, edgeless `3`-stable Kneser chromatic number `0`,
and normalized `3`-colorability defect at least `1`. -/
theorem nonSStableGraph_ten_three_witness :
    (nonSStableGraph 10 3).chromaticNumber = 4 ∧
      (((nonSStableGraph 10 3).toHypergraph.sStableSub 3).kneserHypergraph 2).chromaticNumber =
        0 ∧
      1 ≤ ⌈(((nonSStableGraph 10 3).toHypergraph).colorabilityDefect 3 : ℚ) /
        ((2 : ℚ) - 1)⌉₊ := by
  have hchr := chromaticNumber_nonSStableGraph_mul_succ_add_one (s := 3) (l := 2)
    (by decide) (by decide)
  have hcd := one_le_ceil_colorabilityDefect_nonSStableGraph_mul_succ_add_one
    (r := 2) (s := 3) (l := 2) (by decide) (by decide) (by decide)
  exact ⟨hchr, chromaticNumber_kneserHypergraph_sStableSub_nonSStableGraph (by decide), hcd⟩

/-- Concrete intended-domain witness at `(r, s, l) = (2, 3, 2)` on `Fin 30`:
`shaebaniFreeHypergraph 2 3 2` is spanning with nonempty hyperedges, has `3`-stable `2`-uniform
Kneser chromatic number `1`, `3`-colorability defect at least `2`, and normalized `3`-colorability
defect at least `2`. -/
theorem shaebaniFreeHypergraph_two_three_two_witness :
    V(shaebaniFreeHypergraph 2 3 2) = Set.univ ∧
      (shaebaniFreeHypergraph 2 3 2).HasNonemptyEdges ∧
      (((shaebaniFreeHypergraph 2 3 2).sStableSub 3).kneserHypergraph 2).chromaticNumber = 1 ∧
      2 ≤ (shaebaniFreeHypergraph 2 3 2).colorabilityDefect 3 ∧
      2 ≤ ⌈((shaebaniFreeHypergraph 2 3 2).colorabilityDefect 3 : ℚ) / ((2 : ℚ) - 1)⌉₊ :=
  ⟨shaebaniFreeHypergraph_vertexSet 2 3 2,
    hasNonemptyEdges_shaebaniFreeHypergraph (by decide),
    chromaticNumber_kneserHypergraph_sStableSub_shaebaniFreeHypergraph
      (by decide) (by decide) (by decide),
    le_colorabilityDefect_shaebaniFreeHypergraph (by decide) (by decide) (by decide),
    two_le_ceil_colorabilityDefect_shaebaniFreeHypergraph (by decide) (by decide) (by decide)⟩

end ConcreteWitnesses

end Papers.arxiv_2206_00836
