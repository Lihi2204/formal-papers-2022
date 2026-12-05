module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Michael Krivelevich, Wojciech
   Samotij, "Largest subgraph from a hereditary property in a random graph", arXiv:2210.12754,
   https://arxiv.org/abs/2210.12754, DOI: https://doi.org/10.1016/j.disc.2023.113480. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2210_12754.Defs

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Concrete Hereditary Graph Families, Non-Monotonicity, and Chromatic Thresholds

This module formalizes concrete hereditary graph property characterizations, explicit
non-monotonicity witnesses contrasting hereditary properties with monotone ones, and exact
evaluations of the minimum missing chromatic number $k(\mathcal{P})$ (`minMissingChromatic`) from
Alon, Krivelevich, and Samotij, *"Largest subgraph from a hereditary property in a random graph"*
(`arXiv:2210.12754`, `exher8.tex` lines 128–140 and 348–368):

1. **Monotone vs. hereditary graph properties and principal chromatic thresholds**:
   `IsMonotoneGraphFamily` (closure under arbitrary subgraphs $H \sqsubseteq G$, equivalent to
   hereditary closure plus spanning-subgraph edge deletion), general non-monotonicity of
   $\mathcal{F}_L$ whenever $L \ne K_n$, the identity $k(\mathcal{F}_L) = \chi(L)$ for every
   nonempty finite graph $L$ (`minMissingChromatic_inducedFreeFamily`), and the bipartite
   threshold characterization $k(\mathcal{P}) = 2$ (`minMissingChromatic_eq_two_iff`).
2. **Clique-free / induced-$K_r$-free families** ($\mathcal{F}_{K_r}$ for $r \ge 2$):
   equivalence with `SimpleGraph.CliqueFree r`, monotonicity, non-trivial hereditary structure
   `isNontrivialHereditary_inducedFreeFamily_top`, and exact chromatic threshold
   `minMissingChromatic_inducedFreeFamily_top` ($k(\mathcal{F}_{K_r}) = r$).
3. **Odd-hole-free and fixed-order induced edge-count avoidance families**:
   non-trivial hereditary structure, explicit non-monotonicity witnesses, and
   $k(\mathcal{F}_{C_{2m+1}}) = 3$ for odd holes $C_{2m+1}$ ($m \ge 2$), instantiated at $C_5$
   (`isNontrivialHereditary_inducedFreeFamily_cycleGraph_five`,
   `not_monotone_inducedFreeFamily_cycleGraph_five`,
   `minMissingChromatic_inducedFreeFamily_cycleGraph_five`) and $C_{57}$, together with the
   non-monotone hereditary family avoiding $q$-vertex induced subgraphs with $s$ edges (including
   $q = 10$, $s = 34$).
4. **Even-cycle-free families and clique-cover contrast** ($\mathcal{F}_{C_{2m}}$ for $m \ge 2$):
   `isNontrivialHereditary_inducedFreeFamily_even_cycleGraph`,
   `not_monotone_inducedFreeFamily_even_cycleGraph`,
   `minMissingChromatic_inducedFreeFamily_even_cycleGraph` ($k(\mathcal{F}_{C_{2m}}) = 2$), and
   the clique-cover obstruction showing that $V(C_{2m})$ cannot be covered by $m - 1$ cliques so
   every graph with an $(m - 1)$-clique vertex cover is induced-$C_{2m}$-free.

## Main declarations

- `Papers.arxiv_2210_12754.IsMonotoneGraphFamily`,
  `Papers.arxiv_2210_12754.minMissingChromatic_inducedFreeFamily`,
  `Papers.arxiv_2210_12754.minMissingChromatic_eq_two_iff`.
- `Papers.arxiv_2210_12754.isNontrivialHereditary_inducedFreeFamily_top`,
  `Papers.arxiv_2210_12754.minMissingChromatic_inducedFreeFamily_top`.
- `Papers.arxiv_2210_12754.isNontrivialHereditary_inducedFreeFamily_cycleGraph_five`,
  `Papers.arxiv_2210_12754.not_monotone_inducedFreeFamily_cycleGraph_five`,
  `Papers.arxiv_2210_12754.minMissingChromatic_inducedFreeFamily_cycleGraph_five`.
- `Papers.arxiv_2210_12754.inducedEdgeAvoidanceFamily`,
  `Papers.arxiv_2210_12754.isNontrivialHereditary_inducedEdgeAvoidanceFamily_ten_34`,
  `Papers.arxiv_2210_12754.not_isMonotoneGraphFamily_inducedEdgeAvoidanceFamily_ten_34`.
- `Papers.arxiv_2210_12754.isNontrivialHereditary_inducedFreeFamily_even_cycleGraph`,
  `Papers.arxiv_2210_12754.not_monotone_inducedFreeFamily_even_cycleGraph`,
  `Papers.arxiv_2210_12754.minMissingChromatic_inducedFreeFamily_even_cycleGraph`,
  `Papers.arxiv_2210_12754.mem_inducedFreeFamily_even_cycleGraph_of_compl_colorable`.

## Source correspondence

Corresponds to `exher8.tex` (`arXiv:2210.12754`):
- `exher8.tex` lines 128–139: monotone vs. hereditary graph properties, induced-$K_r$-free
  families, odd-hole-free families ($C_5$, $C_{57}$), and $10$-vertex $34$-edge induced avoidance.
- `exher8.tex` lines 348–368: bipartite threshold $k(\mathcal{P}) = 2$, even-cycle-free families
  $\mathcal{F}_{C_{2m}}$, and $(m - 1)$-clique vertex covers avoiding induced copies of $C_{2m}$.
-/

public section

namespace Papers.arxiv_2210_12754

open SimpleGraph
open scoped SimpleGraph

/-! ### 1. Monotone vs. Hereditary Families and Principal Chromatic Thresholds -/

/-- A family `P` of finite simple graphs on `Fin n` is **monotone** if it is closed under
arbitrary subgraph containment (`H ⊑ G`), i.e. under both vertex and edge deletion. -/
def IsMonotoneGraphFamily (P : Set (Σ n : ℕ, SimpleGraph (Fin n))) : Prop :=
  ∀ ⦃m n : ℕ⦄ {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)},
    H ⊑ G → ⟨n, G⟩ ∈ P → ⟨m, H⟩ ∈ P

/-- Definitional unfolding of `IsMonotoneGraphFamily`. -/
theorem isMonotoneGraphFamily_def (P : Set (Σ n : ℕ, SimpleGraph (Fin n))) :
    IsMonotoneGraphFamily P =
      ∀ ⦃m n : ℕ⦄ {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)},
        H ⊑ G → ⟨n, G⟩ ∈ P → ⟨m, H⟩ ∈ P := by rfl

@[simp, grind =]
theorem isMonotoneGraphFamily_iff {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} :
    IsMonotoneGraphFamily P ↔
      ∀ ⦃m n : ℕ⦄ {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)},
        H ⊑ G → ⟨n, G⟩ ∈ P → ⟨m, H⟩ ∈ P := by rfl

/-- Every monotone graph family is hereditary. -/
theorem IsMonotoneGraphFamily.isHereditaryGraphFamily
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsMonotoneGraphFamily P) :
    IsHereditaryGraphFamily P :=
  isHereditaryGraphFamily_iff.mpr fun _ _ _ _ hHG hG ↦ hP hHG.isContained hG

/-- Every monotone graph family is downward-closed under spanning subgraph inclusion `G' ≤ G`. -/
theorem IsMonotoneGraphFamily.mem_of_le {P : Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (hP : IsMonotoneGraphFamily P) {n : ℕ} {G' G : SimpleGraph (Fin n)} (hle : G' ≤ G)
    (hG : ⟨n, G⟩ ∈ P) :
    ⟨n, G'⟩ ∈ P :=
  hP (IsContained.of_le hle) hG

/-- A graph family is monotone if and only if it is hereditary and closed under edge deletion. -/
theorem isMonotoneGraphFamily_iff_hereditary_and_anti
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} :
    IsMonotoneGraphFamily P ↔
      IsHereditaryGraphFamily P ∧
        ∀ ⦃n : ℕ⦄ {G' G : SimpleGraph (Fin n)}, G' ≤ G → ⟨n, G⟩ ∈ P → ⟨n, G'⟩ ∈ P := by
  refine ⟨fun hP ↦ ⟨hP.isHereditaryGraphFamily, fun _ _ _ hle hG ↦ hP.mem_of_le hle hG⟩, ?_⟩
  rintro ⟨hher, hanti⟩ m n H G hHG hG
  obtain ⟨f, hle⟩ := isContained_iff_exists_le_comap.mp hHG
  exact hanti hle
    (isHereditaryGraphFamily_iff.mp hher (isIndContained_iff_exists_comap_eq.mpr ⟨f, rfl⟩) hG)

/-- For any non-complete graph `L` on `Fin n`, the complete graph `⟨n, ⊤⟩` belongs to
`inducedFreeFamily L` whereas its spanning subgraph `L ≤ ⊤` does not. -/
theorem not_monotone_witness_inducedFreeFamily_of_ne_top {n : ℕ} {L : SimpleGraph (Fin n)}
    (hL : L ≠ ⊤) :
    ⟨n, ⊤⟩ ∈ inducedFreeFamily L ∧ L ≤ ⊤ ∧ ⟨n, L⟩ ∉ inducedFreeFamily L := by
  refine ⟨?_, le_top, ?_⟩
  · rw [mem_inducedFreeFamily_iff]
    exact fun h ↦ hL (eq_top_of_isIndContained_top h)
  · rw [mem_inducedFreeFamily_iff, not_not]

/-- For every non-complete graph `L` on `Fin n`, `inducedFreeFamily L` is not monotone. -/
theorem not_isMonotoneGraphFamily_inducedFreeFamily_of_ne_top {n : ℕ} {L : SimpleGraph (Fin n)}
    (hL : L ≠ ⊤) :
    ¬ IsMonotoneGraphFamily (inducedFreeFamily L) := by
  intro hmono
  obtain ⟨htop, hle, hnot⟩ := not_monotone_witness_inducedFreeFamily_of_ne_top hL
  exact hnot (hmono.mem_of_le hle htop)

/-- Induced subgraph containment pulls back vertex colorability. -/
theorem colorable_of_isIndContained {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    {c : ℕ} (hHG : H ⊴ G) (hG : G.Colorable c) :
    H.Colorable c :=
  let ⟨f⟩ := hHG; hG.of_hom f.toHom

/-- Induced subgraph containment is monotone with respect to chromatic number. -/
theorem chromaticNumber_le_of_isIndContained {U V : Type*} {H : SimpleGraph U}
    {G : SimpleGraph V} (hHG : H ⊴ G) :
    H.chromaticNumber ≤ G.chromaticNumber :=
  let ⟨f⟩ := hHG; chromaticNumber_mono_of_hom f.toHom

private lemma chromaticNumber_ne_top_of_finite' {W : Type*} [Finite W] (G : SimpleGraph W) :
    G.chromaticNumber ≠ ⊤ := by
  cases nonempty_fintype W
  exact chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card W, G.colorable_of_fintype⟩

/-- For every finite graph `L` with at least one edge, the minimum missing chromatic number of
the principal induced-`L`-free family `inducedFreeFamily L` equals `L.chromaticNumber.toNat`. -/
theorem minMissingChromatic_inducedFreeFamily {W : Type*} [Finite W] {L : SimpleGraph W}
    (hL : L.edgeSet.Nonempty) :
    minMissingChromatic (inducedFreeFamily L) = L.chromaticNumber.toNat := by
  have hnt := isNontrivialHereditary_inducedFreeFamily hL
  have hnotL : ¬ MemGraphFamily L (inducedFreeFamily L) := by
    rw [memGraphFamily_inducedFreeFamily_iff, not_not]
  apply le_antisymm (minMissingChromatic_le_of_not_memGraphFamily hnt hnotL)
  obtain ⟨m, G, hGnot, _, hGchrom⟩ := exists_notMem_chromaticNumber_eq_minMissingChromatic hnt
  rw [mem_inducedFreeFamily_iff, not_not] at hGnot
  rw [← hGchrom]
  exact ENat.toNat_le_toNat (chromaticNumber_le_of_isIndContained hGnot)
    (chromaticNumber_ne_top_of_finite' G)

/-- A non-trivial hereditary graph family `P` satisfies `minMissingChromatic P = 2` if and only
if `P` excludes at least one finite bipartite (`2`-colorable) graph. -/
theorem minMissingChromatic_eq_two_iff {P : Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (hP : IsNontrivialHereditary P) :
    minMissingChromatic P = 2 ↔
      ∃ (m : ℕ) (L : SimpleGraph (Fin m)), ⟨m, L⟩ ∉ P ∧ L.IsBipartite := by
  refine ⟨fun hk ↦ ?_, fun ⟨m, L, hnot, hbip⟩ ↦ ?_⟩
  · obtain ⟨m, L, hnot, _, hchrom⟩ := exists_notMem_chromaticNumber_eq_minMissingChromatic hP
    refine ⟨m, L, hnot, ?_⟩
    have hcol : L.Colorable L.chromaticNumber.toNat := L.colorable_chromaticNumber_of_fintype
    rwa [hchrom, hk] at hcol
  · apply le_antisymm _ (two_le_minMissingChromatic hP)
    have hnotMem : ¬ MemGraphFamily L P :=
      mt hP.isHereditaryGraphFamily.memGraphFamily_fin_iff.mp hnot
    have hle := minMissingChromatic_le_of_not_memGraphFamily hP hnotMem
    have h2 : L.chromaticNumber.toNat ≤ 2 := by
      have hc : L.chromaticNumber ≤ (2 : ℕ) := hbip.chromaticNumber_le
      rw [← ENat.natCast_toNat (chromaticNumber_ne_top_of_finite' L)] at hc
      exact_mod_cast hc
    exact hle.trans h2

/-! ### 2. Clique-Free / Induced-$K_r$-Free Families $\mathcal{F}_{K_r}$ -/

/-- Membership in `inducedFreeFamily (⊤ : SimpleGraph (Fin r))` is equivalent to `r`-clique
freeness (`SimpleGraph.CliqueFree r`). -/
theorem mem_inducedFreeFamily_top_iff_cliqueFree {n r : ℕ} {G : SimpleGraph (Fin n)} :
    ⟨n, G⟩ ∈ inducedFreeFamily (⊤ : SimpleGraph (Fin r)) ↔ G.CliqueFree r := by
  rw [mem_inducedFreeFamily_iff, top_isIndContained_iff_top_isContained,
    cliqueFree_iff_free_top_fin, completeGraph_eq_top]

/-- For every `r : ℕ`, the induced-$K_r$-free family `inducedFreeFamily (⊤ : SimpleGraph (Fin r))`
is monotone. -/
theorem isMonotoneGraphFamily_inducedFreeFamily_top (r : ℕ) :
    IsMonotoneGraphFamily (inducedFreeFamily (⊤ : SimpleGraph (Fin r))) := by
  intro m n H G hHG hG
  rw [mem_inducedFreeFamily_iff, top_isIndContained_iff_top_isContained] at hG ⊢
  exact fun htop ↦ hG (htop.trans hHG)

private lemma edgeSet_top_fin_nonempty {r : ℕ} (hr : 2 ≤ r) :
    (⊤ : SimpleGraph (Fin r)).edgeSet.Nonempty :=
  ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩

/-- For `2 ≤ r`, the induced-$K_r$-free family `inducedFreeFamily (⊤ : SimpleGraph (Fin r))` is a
non-trivial hereditary graph family. -/
theorem isNontrivialHereditary_inducedFreeFamily_top {r : ℕ} (hr : 2 ≤ r) :
    IsNontrivialHereditary (inducedFreeFamily (⊤ : SimpleGraph (Fin r))) :=
  isNontrivialHereditary_inducedFreeFamily (edgeSet_top_fin_nonempty hr)

/-- For `2 ≤ r`, the minimum missing chromatic number of the induced-$K_r$-free family
`inducedFreeFamily (⊤ : SimpleGraph (Fin r))` equals `r`. -/
theorem minMissingChromatic_inducedFreeFamily_top {r : ℕ} (hr : 2 ≤ r) :
    minMissingChromatic (inducedFreeFamily (⊤ : SimpleGraph (Fin r))) = r := by
  rw [minMissingChromatic_inducedFreeFamily (edgeSet_top_fin_nonempty hr),
    chromaticNumber_top, Fintype.card_fin, ENat.toNat_natCast]

/-! ### 3. Odd-Hole-Free Families and Fixed-Order Induced Edge-Count Avoidance -/

private lemma edgeSet_cycleGraph_nonempty {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.cycleGraph n).edgeSet.Nonempty := by
  refine ⟨s(⟨0, by omega⟩, ⟨1, hn⟩), cycleGraph_adj'.mpr (Or.inr ?_)⟩
  simp [Fin.sub_val_of_le]

private lemma cycleGraph_ne_top_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    SimpleGraph.cycleGraph n ≠ ⊤ :=
  cycleGraph_eq_top_iff.not.mpr (by omega)

/-- For `2 ≤ m`, the odd-hole-free family `inducedFreeFamily (SimpleGraph.cycleGraph (2 * m + 1))`
is a non-trivial hereditary graph family. -/
theorem isNontrivialHereditary_inducedFreeFamily_odd_cycleGraph {m : ℕ} (hm : 2 ≤ m) :
    IsNontrivialHereditary (inducedFreeFamily (SimpleGraph.cycleGraph (2 * m + 1))) :=
  isNontrivialHereditary_inducedFreeFamily (edgeSet_cycleGraph_nonempty (by omega))

/-- For `2 ≤ m`, `⟨2 * m + 1, ⊤⟩` is induced-$C_{2m+1}$-free whereas its spanning subgraph
`SimpleGraph.cycleGraph (2 * m + 1) ≤ ⊤` is not, witnessing non-monotonicity. -/
theorem not_monotone_inducedFreeFamily_odd_cycleGraph {m : ℕ} (hm : 2 ≤ m) :
    ⟨2 * m + 1, ⊤⟩ ∈ inducedFreeFamily (SimpleGraph.cycleGraph (2 * m + 1)) ∧
      SimpleGraph.cycleGraph (2 * m + 1) ≤ ⊤ ∧
      ⟨2 * m + 1, SimpleGraph.cycleGraph (2 * m + 1)⟩ ∉
        inducedFreeFamily (SimpleGraph.cycleGraph (2 * m + 1)) :=
  not_monotone_witness_inducedFreeFamily_of_ne_top (cycleGraph_ne_top_of_four_le (by omega))

/-- For `2 ≤ m`, `inducedFreeFamily (SimpleGraph.cycleGraph (2 * m + 1))` is not monotone. -/
theorem not_isMonotoneGraphFamily_inducedFreeFamily_odd_cycleGraph {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsMonotoneGraphFamily (inducedFreeFamily (SimpleGraph.cycleGraph (2 * m + 1))) :=
  not_isMonotoneGraphFamily_inducedFreeFamily_of_ne_top (cycleGraph_ne_top_of_four_le (by omega))

/-- For `2 ≤ m`, the minimum missing chromatic number of the odd-hole-free family
`inducedFreeFamily (SimpleGraph.cycleGraph (2 * m + 1))` equals `3`. -/
theorem minMissingChromatic_inducedFreeFamily_odd_cycleGraph {m : ℕ} (hm : 2 ≤ m) :
    minMissingChromatic (inducedFreeFamily (SimpleGraph.cycleGraph (2 * m + 1))) = 3 := by
  rw [minMissingChromatic_inducedFreeFamily (edgeSet_cycleGraph_nonempty (by omega)),
    chromaticNumber_cycleGraph_of_odd (2 * m + 1) (by omega) ⟨m, rfl⟩]; rfl

/-- The induced-$C_5$-free family `inducedFreeFamily (SimpleGraph.cycleGraph 5)` is a non-trivial
hereditary graph family. -/
theorem isNontrivialHereditary_inducedFreeFamily_cycleGraph_five :
    IsNontrivialHereditary (inducedFreeFamily (SimpleGraph.cycleGraph 5)) :=
  isNontrivialHereditary_inducedFreeFamily_odd_cycleGraph (m := 2) (by decide)

/-- Explicit non-monotonicity witness for `inducedFreeFamily (SimpleGraph.cycleGraph 5)`:
`K_5` is induced-$C_5$-free whereas its spanning subgraph `C_5 ≤ K_5` is excluded. -/
theorem not_monotone_inducedFreeFamily_cycleGraph_five :
    ⟨5, ⊤⟩ ∈ inducedFreeFamily (SimpleGraph.cycleGraph 5) ∧
      SimpleGraph.cycleGraph 5 ≤ ⊤ ∧
      ⟨5, SimpleGraph.cycleGraph 5⟩ ∉ inducedFreeFamily (SimpleGraph.cycleGraph 5) :=
  not_monotone_inducedFreeFamily_odd_cycleGraph (m := 2) (by decide)

/-- The induced-$C_5$-free family `inducedFreeFamily (SimpleGraph.cycleGraph 5)` is not
monotone. -/
theorem not_isMonotoneGraphFamily_inducedFreeFamily_cycleGraph_five :
    ¬ IsMonotoneGraphFamily (inducedFreeFamily (SimpleGraph.cycleGraph 5)) :=
  not_isMonotoneGraphFamily_inducedFreeFamily_odd_cycleGraph (m := 2) (by decide)

/-- The minimum missing chromatic number of `inducedFreeFamily (SimpleGraph.cycleGraph 5)` is
`3`. -/
theorem minMissingChromatic_inducedFreeFamily_cycleGraph_five :
    minMissingChromatic (inducedFreeFamily (SimpleGraph.cycleGraph 5)) = 3 :=
  minMissingChromatic_inducedFreeFamily_odd_cycleGraph (m := 2) (by decide)

/-- The family of graphs with no induced hole of length `57` is a non-monotone, non-trivial
hereditary graph family with minimum missing chromatic number `3`. -/
theorem inducedFreeFamily_cycleGraph_57_properties :
    IsNontrivialHereditary (inducedFreeFamily (SimpleGraph.cycleGraph 57)) ∧
      ¬ IsMonotoneGraphFamily (inducedFreeFamily (SimpleGraph.cycleGraph 57)) ∧
      minMissingChromatic (inducedFreeFamily (SimpleGraph.cycleGraph 57)) = 3 :=
  ⟨isNontrivialHereditary_inducedFreeFamily_odd_cycleGraph (m := 28) (by decide),
    not_isMonotoneGraphFamily_inducedFreeFamily_odd_cycleGraph (m := 28) (by decide),
    minMissingChromatic_inducedFreeFamily_odd_cycleGraph (m := 28) (by decide)⟩

/-- The family of finite graphs containing no induced `q`-vertex subgraph with `s` edges. -/
def inducedEdgeAvoidanceFamily (q s : ℕ) : Set (Σ n : ℕ, SimpleGraph (Fin n)) :=
  {p | ∀ H : SimpleGraph (Fin q), H ⊴ p.2 → H.edgeSet.ncard ≠ s}

/-- Definitional unfolding of `inducedEdgeAvoidanceFamily`. -/
theorem inducedEdgeAvoidanceFamily_def (q s : ℕ) :
    inducedEdgeAvoidanceFamily q s =
      {p | ∀ H : SimpleGraph (Fin q), H ⊴ p.2 → H.edgeSet.ncard ≠ s} := by rfl

@[simp, grind =]
theorem mem_inducedEdgeAvoidanceFamily_iff {q s : ℕ} {p : Σ n : ℕ, SimpleGraph (Fin n)} :
    p ∈ inducedEdgeAvoidanceFamily q s ↔
      ∀ H : SimpleGraph (Fin q), H ⊴ p.2 → H.edgeSet.ncard ≠ s := by rfl

/-- For all `q, s : ℕ`, `inducedEdgeAvoidanceFamily q s` is hereditary. -/
theorem isHereditaryGraphFamily_inducedEdgeAvoidanceFamily (q s : ℕ) :
    IsHereditaryGraphFamily (inducedEdgeAvoidanceFamily q s) :=
  isHereditaryGraphFamily_iff.mpr fun _ _ _ _ hHG hG K hKH ↦ hG K (hKH.trans hHG)

private lemma exists_graph_edgeSet_ncard_eq {q s : ℕ} (hs : s ≤ q.choose 2) :
    ∃ L : SimpleGraph (Fin q), L.edgeSet.ncard = s := by
  have hcard : (⊤ : SimpleGraph (Fin q)).edgeFinset.card = q.choose 2 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  obtain ⟨E, hEsub, rfl⟩ := Finset.exists_subset_card_eq (hcard ▸ hs)
  refine ⟨fromEdgeSet (E : Set (Sym2 (Fin q))), ?_⟩
  have hsub : (E : Set (Sym2 (Fin q))) ⊆ (⊤ : SimpleGraph (Fin q)).edgeSet := by
    simpa [coe_edgeFinset] using Finset.coe_subset.mpr hEsub
  rw [edgeSet_fromEdgeSet_of_subset hsub, Set.ncard_coe_finset]

/-- Whenever `1 ≤ s ≤ q.choose 2`, `inducedEdgeAvoidanceFamily q s` is a non-trivial hereditary
graph family. -/
theorem isNontrivialHereditary_inducedEdgeAvoidanceFamily {q s : ℕ} (hs₁ : 1 ≤ s)
    (hs₂ : s ≤ q.choose 2) :
    IsNontrivialHereditary (inducedEdgeAvoidanceFamily q s) := by
  rw [isNontrivialHereditary_iff]
  refine ⟨isHereditaryGraphFamily_iff.mp (isHereditaryGraphFamily_inducedEdgeAvoidanceFamily q s),
    fun n H ⟨f⟩ ↦ ?_, ?_⟩
  · have hbot : H.edgeSet = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦
      Set.notMem_empty _ (edgeSet_bot (V := Fin n) ▸ f.toHom.map_mem_edgeSet he)
    rw [hbot, Set.ncard_empty]; omega
  · obtain ⟨L, hL⟩ := exists_graph_edgeSet_ncard_eq hs₂
    exact ⟨q, L, fun hmem ↦ hmem L IsIndContained.rfl hL⟩

/-- Whenever `s < q.choose 2`, `inducedEdgeAvoidanceFamily q s` is not monotone. -/
theorem not_isMonotoneGraphFamily_inducedEdgeAvoidanceFamily {q s : ℕ} (hs : s < q.choose 2) :
    ¬ IsMonotoneGraphFamily (inducedEdgeAvoidanceFamily q s) := by
  intro hmono
  obtain ⟨L, hL⟩ := exists_graph_edgeSet_ncard_eq hs.le
  have htop : ⟨q, ⊤⟩ ∈ inducedEdgeAvoidanceFamily q s := by
    intro H hH
    rw [eq_top_of_isIndContained_top hH, ← coe_edgeFinset, Set.ncard_coe_finset,
      card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    exact hs.ne'
  exact hmono.mem_of_le (le_top (a := L)) htop L IsIndContained.rfl hL

/-- The family of graphs with no `10` vertices spanning `34` edges is non-trivial hereditary. -/
theorem isNontrivialHereditary_inducedEdgeAvoidanceFamily_ten_34 :
    IsNontrivialHereditary (inducedEdgeAvoidanceFamily 10 34) :=
  isNontrivialHereditary_inducedEdgeAvoidanceFamily (by decide) (by decide)

/-- The family of graphs with no `10` vertices spanning `34` edges is not monotone. -/
theorem not_isMonotoneGraphFamily_inducedEdgeAvoidanceFamily_ten_34 :
    ¬ IsMonotoneGraphFamily (inducedEdgeAvoidanceFamily 10 34) :=
  not_isMonotoneGraphFamily_inducedEdgeAvoidanceFamily (by decide)

/-! ### 4. Even-Cycle-Free Families $\mathcal{F}_{C_{2m}}$ and Clique-Cover Contrast -/

/-- For `2 ≤ m`, the even-cycle-free family `inducedFreeFamily (SimpleGraph.cycleGraph (2 * m))`
is a non-trivial hereditary graph family. -/
theorem isNontrivialHereditary_inducedFreeFamily_even_cycleGraph {m : ℕ} (hm : 2 ≤ m) :
    IsNontrivialHereditary (inducedFreeFamily (SimpleGraph.cycleGraph (2 * m))) :=
  isNontrivialHereditary_inducedFreeFamily (edgeSet_cycleGraph_nonempty (by omega))

/-- For `2 ≤ m`, `⟨2 * m, ⊤⟩` is induced-$C_{2m}$-free whereas its spanning subgraph
`SimpleGraph.cycleGraph (2 * m) ≤ ⊤` is excluded, witnessing non-monotonicity. -/
theorem not_monotone_inducedFreeFamily_even_cycleGraph {m : ℕ} (hm : 2 ≤ m) :
    ⟨2 * m, ⊤⟩ ∈ inducedFreeFamily (SimpleGraph.cycleGraph (2 * m)) ∧
      SimpleGraph.cycleGraph (2 * m) ≤ ⊤ ∧
      ⟨2 * m, SimpleGraph.cycleGraph (2 * m)⟩ ∉
        inducedFreeFamily (SimpleGraph.cycleGraph (2 * m)) :=
  not_monotone_witness_inducedFreeFamily_of_ne_top (cycleGraph_ne_top_of_four_le (by omega))

/-- For `2 ≤ m`, `inducedFreeFamily (SimpleGraph.cycleGraph (2 * m))` is not monotone. -/
theorem not_isMonotoneGraphFamily_inducedFreeFamily_even_cycleGraph {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsMonotoneGraphFamily (inducedFreeFamily (SimpleGraph.cycleGraph (2 * m))) :=
  not_isMonotoneGraphFamily_inducedFreeFamily_of_ne_top (cycleGraph_ne_top_of_four_le (by omega))

/-- For `2 ≤ m`, the minimum missing chromatic number of the even-cycle-free family
`inducedFreeFamily (SimpleGraph.cycleGraph (2 * m))` equals `2`. -/
theorem minMissingChromatic_inducedFreeFamily_even_cycleGraph {m : ℕ} (hm : 2 ≤ m) :
    minMissingChromatic (inducedFreeFamily (SimpleGraph.cycleGraph (2 * m))) = 2 := by
  rw [minMissingChromatic_inducedFreeFamily (edgeSet_cycleGraph_nonempty (by omega)),
    chromaticNumber_cycleGraph_of_even (2 * m) (by omega) ⟨m, by omega⟩]; rfl

private lemma card_le_mul_of_colorable_and_compl_colorable {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a b : ℕ} (hA : G.Colorable a) (hB : Gᶜ.Colorable b) :
    Fintype.card V ≤ a * b := by
  obtain ⟨cA⟩ := hA
  obtain ⟨cB⟩ := hB
  have hinj : Function.Injective (fun v : V ↦ (cA v, cB v)) := by
    intro u v huv
    by_contra hne
    by_cases hadj : G.Adj u v
    · exact cA.valid hadj (congrArg Prod.fst huv)
    · have hc : Gᶜ.Adj u v := by simp [hne, hadj]
      exact cB.valid hc (congrArg Prod.snd huv)
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective _ hinj

/-- For `1 ≤ m`, the vertices of the even cycle `SimpleGraph.cycleGraph (2 * m)` cannot be
covered by `m - 1` cliques (equivalently, `(cycleGraph (2 * m))ᶜ` is not `(m - 1)`-colorable). -/
theorem not_compl_colorable_even_cycleGraph {m : ℕ} (hm : 1 ≤ m) :
    ¬ (SimpleGraph.cycleGraph (2 * m))ᶜ.Colorable (m - 1) := by
  intro hcompl
  have hcol : (SimpleGraph.cycleGraph (2 * m)).Colorable 2 :=
    IsBipartite.cycleGraph_of_even ⟨m, by omega⟩
  have hcard := card_le_mul_of_colorable_and_compl_colorable hcol hcompl
  rw [Fintype.card_fin] at hcard
  omega

/-- For `1 ≤ m`, any finite graph `G` on `Fin n` whose complement is `(m - 1)`-colorable
(i.e. whose vertices can be covered by `m - 1` cliques) contains no induced copy of `C_{2m}`. -/
theorem mem_inducedFreeFamily_even_cycleGraph_of_compl_colorable {m n : ℕ} (hm : 1 ≤ m)
    {G : SimpleGraph (Fin n)} (hcover : Gᶜ.Colorable (m - 1)) :
    ⟨n, G⟩ ∈ inducedFreeFamily (SimpleGraph.cycleGraph (2 * m)) := by
  rw [mem_inducedFreeFamily_iff]
  intro hCG
  exact not_compl_colorable_even_cycleGraph hm
    (colorable_of_isIndContained (compl_isIndContained_compl.mpr hCG) hcover)

end Papers.arxiv_2210_12754
