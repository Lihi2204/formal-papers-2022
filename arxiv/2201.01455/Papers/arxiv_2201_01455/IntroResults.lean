module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, "Odd Colorings of
   Sparse Graphs", arXiv:2201.01455, https://arxiv.org/abs/2201.01455. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01455.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarGirth

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Introductory Odd-Coloring Results for Sparse Graphs

Formalization of the introductory structural and extremal results from
`draft.tex` (Section 1 and the Section 2 value
$\chi_o(\mathcal{G}_2) = 3$) on canonical `SimpleGraph` carriers under standard Lean axioms:

1. **Odd chromatic numbers `1` and `2` (and empty-graph `0`)**: exact characterizations of
   `G.oddChromaticNumber = 1`, `G.oddChromaticNumber ≤ 2`, and `G.oddChromaticNumber = 2`,
   together with the single-vertex counterexample $K_1$ showing that `G ≠ ⊥` cannot be omitted
   from the `= 2` characterization.
2. **Cycle graphs `\label{cycle-prop}`**: exact computation of
   `(SimpleGraph.cycleGraph n).oddChromaticNumber` for every `3 ≤ n` (`3` if `3 ∣ n`, `5` if
   `n = 5`, and `4` otherwise).
3. **Trees, forests, and $\mathrm{mad}(G) < 2$ (`\label{tree-prop}` and
   $\chi_o(\mathcal{G}_2) = 3$)**: `G.oddChromaticNumber ≤ 3` for every finite tree, forest, and
   finite graph with `G.maxAverageDegree < 2`, sharpness via `SimpleGraph.cycleGraph 4`, and
   `HasMaxOddChromaticNumberOfMadLt 2 3`.
4. **Planar girth maximum average degree bound `\label{girth-prop}`**:
   `G.maxAverageDegree < 2 * g / (g - 2)` for finite topologically planar and straight-line planar
   graphs with extended girth or `ℕ`-valued girth at least `g ≥ 3`.

## Main declarations

- `Papers.«arxiv-2201.01455».oddChromaticNumber_eq_one_iff`,
  `Papers.«arxiv-2201.01455».oddChromaticNumber_le_two_iff`,
  `Papers.«arxiv-2201.01455».oddChromaticNumber_eq_two_iff`,
  `Papers.«arxiv-2201.01455».bot_fin_one_oddChromaticNumber_ne_two`
- `Papers.«arxiv-2201.01455».oddChromaticNumber_cycleGraph_of_dvd`,
  `Papers.«arxiv-2201.01455».oddChromaticNumber_cycleGraph_five`,
  `Papers.«arxiv-2201.01455».oddChromaticNumber_cycleGraph_of_not_dvd_of_ne_five`
- `Papers.«arxiv-2201.01455».IsTree.oddChromaticNumber_le_three`,
  `Papers.«arxiv-2201.01455».IsAcyclic.oddChromaticNumber_le_three`,
  `Papers.«arxiv-2201.01455».oddChromaticNumber_le_three_of_maxAverageDegree_lt_two`,
  `Papers.«arxiv-2201.01455».tree_prop_sharpness_cycleGraph_four`,
  `Papers.«arxiv-2201.01455».hasMaxOddChromaticNumberOfMadLt_two_three`
- `Papers.«arxiv-2201.01455».planar_mad_lt_of_le_egirth`,
  `Papers.«arxiv-2201.01455».planar_mad_lt_of_le_girth`,
  `Papers.«arxiv-2201.01455».planar_mad_lt_of_isStraightLinePlanar_of_le_egirth`,
  `Papers.«arxiv-2201.01455».planar_mad_lt_of_isStraightLinePlanar_of_le_girth`

## Source correspondence

Formalizes `draft.tex` (`arXiv:2201.01455v1`) Section 1
(lines 158-236: first proposition, `\label{cycle-prop}`, `\label{tree-prop}`, and
`\label{girth-prop}`) and Section 2 line 242 ($\chi_o(\mathcal{G}_2) = 3$).

## Formalization notes

See `README.md#formalization-notes` regarding the missing `G ≠ ⊥` side condition
in the characterization of `G.oddChromaticNumber = 2` (witnessed by
`bot_fin_one_oddChromaticNumber_ne_two`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2201_01455

/-! ### 1. Graphs with Odd Chromatic Number `1` or `2` -/

section SmallOddChromaticNumber

private lemma oddColorable_zero_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.OddColorable 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ ?_, fun _ ↦ SimpleGraph.oddColorable_of_isEmpty G 0⟩
  let _ : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨c, _⟩ := SimpleGraph.oddColorable_iff.mp h
  exact Function.isEmpty c

private lemma oddChromaticNumber_eq_zero_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.oddChromaticNumber = 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ oddColorable_zero_iff.mp (SimpleGraph.oddChromaticNumber_le_iff.mp h.le),
    fun h ↦ Nat.eq_zero_of_le_zero (SimpleGraph.oddChromaticNumber_le_iff.mpr
      (oddColorable_zero_iff.mpr h))⟩

private lemma oddColorable_one_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.OddColorable 1 ↔ G = ⊥ := by
  refine ⟨fun h ↦ SimpleGraph.eq_bot_iff_forall_not_adj.mpr fun u v huv ↦ ?_, ?_⟩
  · let _ : Fintype V := Fintype.ofFinite V
    classical
    obtain ⟨c, hc⟩ := SimpleGraph.oddColorable_iff.mp h
    exact hc.isProperColoring huv (Subsingleton.elim (c u) (c v))
  · rintro rfl
    let _ : Fintype V := Fintype.ofFinite V
    classical
    exact SimpleGraph.oddColorable_iff.mpr
      ⟨fun _ ↦ 0, SimpleGraph.isProperColoring_bot _, fun v hv ↦ by simp at hv⟩

/-- A finite simple graph `G` has `G.oddChromaticNumber = 1` if and only if its vertex type is
nonempty and `G = ⊥`. -/
theorem oddChromaticNumber_eq_one_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.oddChromaticNumber = 1 ↔ Nonempty V ∧ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun ⟨hne, hbot⟩ ↦ ?_⟩
  · have h1 : G.OddColorable 1 := SimpleGraph.oddChromaticNumber_le_iff.mp h.le
    have hne : ¬ IsEmpty V := fun hE ↦ by
      have h0 := (oddChromaticNumber_eq_zero_iff (G := G)).mpr hE
      omega
    exact ⟨not_isEmpty_iff.mp hne, oddColorable_one_iff.mp h1⟩
  · have hle : G.oddChromaticNumber ≤ 1 :=
      SimpleGraph.oddChromaticNumber_le_iff.mpr (oddColorable_one_iff.mpr hbot)
    have hne0 : G.oddChromaticNumber ≠ 0 := fun h0 ↦
      not_isEmpty_iff.mpr hne (oddChromaticNumber_eq_zero_iff.mp h0)
    omega

/-- A finite simple graph `G` has `G.oddChromaticNumber ≤ 2` if and only if `G` is bipartite and
every vertex has degree `0` or odd degree. -/
theorem oddChromaticNumber_le_two_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.oddChromaticNumber ≤ 2 ↔
      G.IsBipartite ∧ ∀ v : V, G.degree v = 0 ∨ Odd (G.degree v) := by
  refine ⟨fun h ↦ ?_, fun ⟨⟨C⟩, hdeg⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := SimpleGraph.oddColorable_iff.mp (SimpleGraph.oddChromaticNumber_le_iff.mp h)
    refine ⟨⟨hc.isProperColoring.toColoring⟩, fun v ↦ ?_⟩
    rcases Nat.eq_zero_or_pos (G.degree v) with h0 | hpos
    · exact Or.inl h0
    · refine Or.inr ?_
      obtain ⟨α, hα⟩ := hc.admitsOddColorAt v hpos
      rw [SimpleGraph.hasOddColorAt_iff] at hα
      have hne_cv : α ≠ c v := by
        intro heq
        subst heq
        have hemp : G.colorClassNeighbors c v (c v) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
            rw [SimpleGraph.mem_colorClassNeighbors_iff] at hu
            exact hc.isProperColoring hu.1 hu.2.symm
        rw [hemp, Finset.card_empty] at hα
        exact (Nat.not_odd_iff_even.mpr Even.zero) hα
      have hsub : G.colorClassNeighbors c v α = G.neighborFinset v := by
        ext u
        simp only [SimpleGraph.mem_colorClassNeighbors_iff, G.mem_neighborFinset,
          and_iff_left_iff_imp]
        intro hadj
        have h1 : (c u).val < 2 := (c u).isLt
        have h2 : (c v).val < 2 := (c v).isLt
        have h3 : α.val < 2 := α.isLt
        have hne1 : (c u).val ≠ (c v).val := Fin.val_ne_of_ne (hc.isProperColoring hadj).symm
        have hne2 : α.val ≠ (c v).val := Fin.val_ne_of_ne hne_cv
        exact Fin.ext (by omega)
      rwa [hsub, G.card_neighborFinset_eq_degree] at hα
  · refine SimpleGraph.oddChromaticNumber_le_iff.mpr
      (SimpleGraph.oddColorable_iff.mpr ⟨C, fun _ _ huv ↦ C.valid huv, fun v hv ↦ ?_⟩)
    rcases hdeg v with h0 | hodd
    · omega
    · exact G.admitsOddColorAt_of_odd_degree C hodd hv

/-- A finite simple graph `G` has `G.oddChromaticNumber = 2` if and only if `G` is bipartite,
non-edgeless (`G ≠ ⊥`), and every vertex has degree `0` or odd degree. -/
theorem oddChromaticNumber_eq_two_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    G.oddChromaticNumber = 2 ↔
      G.IsBipartite ∧ G ≠ ⊥ ∧ ∀ v : V, G.degree v = 0 ∨ Odd (G.degree v) := by
  refine ⟨fun h ↦ ?_, fun ⟨hbip, hne, hdeg⟩ ↦ ?_⟩
  · obtain ⟨hbip, hdeg⟩ := oddChromaticNumber_le_two_iff.mp h.le
    refine ⟨hbip, fun hbot ↦ ?_, hdeg⟩
    subst hbot
    cases isEmpty_or_nonempty V
    · have h0 := (oddChromaticNumber_eq_zero_iff (G := (⊥ : SimpleGraph V))).mpr ‹_›
      omega
    · have h1 := oddChromaticNumber_eq_one_iff.mpr ⟨‹_›, rfl⟩
      omega
  · have hle := oddChromaticNumber_le_two_iff.mpr ⟨hbip, hdeg⟩
    have hge : 2 ≤ G.oddChromaticNumber := by
      by_contra hlt
      have h1 : G.OddColorable 1 := SimpleGraph.oddChromaticNumber_le_iff.mp (by omega)
      exact hne (SimpleGraph.colorable_one_iff.mp h1.colorable)
    omega

/-- Counterexample showing that `G ≠ ⊥` cannot be dropped from `oddChromaticNumber_eq_two_iff`:
the single-vertex graph $K_1$ is bipartite and every vertex has degree `0`, yet its odd chromatic
number is `1 ≠ 2`. -/
theorem bot_fin_one_oddChromaticNumber_ne_two :
    (⊥ : SimpleGraph (Fin 1)).IsBipartite ∧
      (∀ v : Fin 1,
        (⊥ : SimpleGraph (Fin 1)).degree v = 0 ∨ Odd ((⊥ : SimpleGraph (Fin 1)).degree v)) ∧
      (⊥ : SimpleGraph (Fin 1)).oddChromaticNumber ≠ 2 := by
  refine ⟨SimpleGraph.IsBipartite.bot (Fin 1), fun _ ↦ Or.inl (by simp), ?_⟩
  rw [oddChromaticNumber_eq_one_iff.mpr ⟨⟨0⟩, rfl⟩]
  decide

end SmallOddChromaticNumber

/-! ### 2. Odd Chromatic Number of Cycle Graphs $C_n$ ($n \ge 3$) -/

section CycleGraphs

private lemma fin_val_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  rw [Fin.val_add, Fin.val_one_of_two_le hn]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hi : i.val + 1 = n := by omega
    rw [hi, Nat.mod_self]

private lemma fin_val_sub_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i - 1).val = if i.val = 0 then n - 1 else i.val - 1 := by
  rw [Fin.val_sub, Fin.val_one_of_two_le hn]
  split_ifs with h
  · rw [h, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  · rw [show n - 1 + i.val = n + (i.val - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]

private lemma fin_sub_one_ne_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i - 1 ≠ i + 1 := by
  intro h
  have hv := congrArg Fin.val h
  rw [fin_val_sub_one (by omega), fin_val_add_one (by omega)] at hv
  split_ifs at hv <;> omega

private lemma isOddColoring_cycleGraph_iff {n k : ℕ} [NeZero n] (hn : 3 ≤ n)
    {c : Fin n → Fin k} :
    (SimpleGraph.cycleGraph n).IsOddColoring c ↔
      ∀ i : Fin n, c i ≠ c (i + 1) ∧ c (i - 1) ≠ c (i + 1) := by
  have hdeg : ∀ i : Fin n, (SimpleGraph.cycleGraph n).degree i = 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    exact fun i ↦ SimpleGraph.cycleGraph_degree_three_le
  have hadj_next : ∀ i : Fin n, (SimpleGraph.cycleGraph n).Adj i (i + 1) :=
    fun i ↦ TauCeti.cycleGraph_adj_add_one hn i
  have hadj_prev : ∀ i : Fin n, (SimpleGraph.cycleGraph n).Adj i (i - 1) := by
    intro i
    have h := (TauCeti.cycleGraph_adj_add_one hn (i - 1)).symm
    rwa [sub_add_cancel] at h
  refine ⟨fun hc i ↦ ?_, fun h ↦ ⟨fun {u v} huv ↦ ?_, fun i ↦ ?_⟩⟩
  · refine ⟨hc.isProperColoring (hadj_next i), ?_⟩
    exact (SimpleGraph.admitsOddColorAt_of_degree_two_iff_ne (hdeg i)
      (hadj_prev i) (hadj_next i) (fin_sub_one_ne_add_one hn i)).mp
      (hc.admitsOddColorAt i)
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
    · exact (h u).1
    · exact (h v).1.symm
  · exact (SimpleGraph.admitsOddColorAt_of_degree_two_iff_ne (hdeg i)
      (hadj_prev i) (hadj_next i) (fin_sub_one_ne_add_one hn i)).mpr (h i).2

private lemma three_le_oddChromaticNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    3 ≤ (SimpleGraph.cycleGraph n).oddChromaticNumber := by
  have : NeZero n := ⟨by omega⟩
  refine SimpleGraph.le_oddChromaticNumber_iff.mpr fun l hl hcol ↦ ?_
  obtain ⟨c, hc⟩ := SimpleGraph.oddColorable_iff.mp hcol
  have hcond := (isOddColoring_cycleGraph_iff hn).mp hc
  have h01 : c 0 ≠ c 1 := by simpa using (hcond 0).1
  have hm11 : c (-1) ≠ c 1 := by simpa using (hcond 0).2
  have hm10 : c (-1) ≠ c 0 := by simpa using (hcond (-1)).1
  have hcard : ({c 0, c 1, c (-1)} : Finset (Fin l)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hm11.symm]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h01, hm10.symm⟩
  have hle : ({c 0, c 1, c (-1)} : Finset (Fin l)).card ≤ Fintype.card (Fin l) :=
    Finset.card_le_univ _
  rw [hcard, Fintype.card_fin] at hle
  omega

/-- If `3 ≤ n` and `3 ∣ n`, then the cycle graph $C_n$ has odd chromatic number `3`. -/
theorem oddChromaticNumber_cycleGraph_of_dvd {n : ℕ} (hn : 3 ≤ n) (hdvd : 3 ∣ n) :
    (SimpleGraph.cycleGraph n).oddChromaticNumber = 3 := by
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ (three_le_oddChromaticNumber_cycleGraph hn)
  refine SimpleGraph.oddChromaticNumber_le_iff.mpr (SimpleGraph.oddColorable_iff.mpr ?_)
  let c : Fin n → Fin 3 := fun i ↦ ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
  refine ⟨c, (isOddColoring_cycleGraph_iff hn).mpr fun i ↦ ?_⟩
  have hmod_add : ∀ j : Fin n, (j + 1).val % 3 = (j.val + 1) % 3 := fun j ↦ by
    rw [Fin.val_add, Fin.val_one_of_two_le (by omega), Nat.mod_mod_of_dvd _ hdvd]
  have hmod_sub : (i - 1).val % 3 = (i.val + 2) % 3 := by
    have hi : ((i - 1) + 1).val % 3 = ((i - 1).val + 1) % 3 := hmod_add (i - 1)
    rw [sub_add_cancel] at hi
    omega
  have hne1 : c i ≠ c (i + 1) := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only [c] at hv
    rw [hmod_add] at hv
    omega
  have hne2 : c (i - 1) ≠ c (i + 1) := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only [c] at hv
    rw [hmod_add, hmod_sub] at hv
    omega
  exact ⟨hne1, hne2⟩

private lemma not_oddColorable_cycleGraph_three {n : ℕ} (hn : 3 ≤ n) (hdvd : ¬ 3 ∣ n) :
    ¬ (SimpleGraph.cycleGraph n).OddColorable 3 := by
  have : NeZero n := ⟨by omega⟩
  have hn4 : 4 ≤ n := by omega
  intro hcol
  obtain ⟨c, hc⟩ := SimpleGraph.oddColorable_iff.mp hcol
  have hcond := (isOddColoring_cycleGraph_iff hn).mp hc
  have h11 : (1 : Fin n) + 1 = 2 := Fin.ext (by
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < n)])
  have h21 : (2 : Fin n) + 1 = 3 := Fin.ext (by
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < n),
      Nat.mod_eq_of_lt (by omega : 3 < n)])
  have hper : ∀ i : Fin n, c (i + 3) = c i := by
    intro i
    have h01 : c i ≠ c (i + 1) := (hcond i).1
    have h02 : c i ≠ c (i + 2) := by
      have h := (hcond (i + 1)).2
      rwa [add_sub_cancel_right, add_assoc, h11] at h
    have h12 : c (i + 1) ≠ c (i + 2) := by
      have h := (hcond (i + 1)).1
      rwa [add_assoc, h11] at h
    have h13 : c (i + 1) ≠ c (i + 3) := by
      have h := (hcond (i + 2)).2
      have h2sub1 : i + 2 - 1 = i + 1 := by
        calc i + 2 - 1 = i + (1 + 1) - 1 := by rw [h11]
          _ = (i + 1) + 1 - 1 := by rw [add_assoc]
          _ = i + 1 := add_sub_cancel_right _ _
      rwa [h2sub1, add_assoc, h21] at h
    have h23 : c (i + 2) ≠ c (i + 3) := by
      have h := (hcond (i + 2)).1
      rwa [add_assoc, h21] at h
    have ha := Fin.val_ne_of_ne h01
    have hb := Fin.val_ne_of_ne h02
    have hd := Fin.val_ne_of_ne h12
    have he := Fin.val_ne_of_ne h13
    have hf := Fin.val_ne_of_ne h23
    have hlt0 := (c i).isLt
    have hlt1 := (c (i + 1)).isLt
    have hlt2 := (c (i + 2)).isLt
    have hlt3 := (c (i + 3)).isLt
    exact Fin.ext (by omega)
  let v : ℕ → Fin n := fun t ↦ ⟨t % n, Nat.mod_lt _ (by omega)⟩
  have hv_step : ∀ t : ℕ, v (t + 3) = v t + 3 := fun t ↦ Fin.ext (by
    simp [v, Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 < n), Nat.mod_add_mod])
  have hnat : ∀ t : ℕ, c (v t) = c (v (t % 3)) := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases ht : t < 3
      · rw [Nat.mod_eq_of_lt ht]
      · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 3 := ⟨t - 3, by omega⟩
        rw [hv_step, hper, ih t' (by omega), Nat.add_mod_right]
  have hv1 : v 1 = 1 := Fin.ext (by
    simp [v, Nat.mod_eq_of_lt (by omega : 1 < n)])
  have hv2 : v 2 = 2 := Fin.ext (by
    simp [v, Nat.mod_eq_of_lt (by omega : 2 < n)])
  have hvn : v n = 0 := Fin.ext (by simp [v])
  have hzero : c 0 = c (v (n % 3)) := by
    simpa [hvn] using hnat n
  have h01 : c 0 ≠ c 1 := by simpa using (hcond 0).1
  have h02 : c 0 ≠ c 2 := by
    have h := (hcond 1).2
    simpa [h11] using h
  have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h1 | h2
  · rw [h1, hv1] at hzero
    exact h01 hzero
  · rw [h2, hv2] at hzero
    exact h02 hzero

private lemma four_le_oddChromaticNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) (hdvd : ¬ 3 ∣ n) :
    4 ≤ (SimpleGraph.cycleGraph n).oddChromaticNumber := by
  refine SimpleGraph.le_oddChromaticNumber_iff.mpr fun l hl hcol ↦ ?_
  exact not_oddColorable_cycleGraph_three hn hdvd (hcol.mono (by omega))

/-- The $5$-cycle $C_5$ has odd chromatic number `5`. -/
theorem oddChromaticNumber_cycleGraph_five :
    (SimpleGraph.cycleGraph 5).oddChromaticNumber = 5 := by
  refine le_antisymm ?_ ?_
  · simpa using SimpleGraph.oddChromaticNumber_le_card (SimpleGraph.cycleGraph 5)
  · refine SimpleGraph.le_oddChromaticNumber_iff.mpr fun l hl hcol ↦ ?_
    obtain ⟨c, hc⟩ := SimpleGraph.oddColorable_iff.mp hcol
    have hcond := (isOddColoring_cycleGraph_iff (by decide : 3 ≤ 5)).mp hc
    have hinj : Function.Injective c := by
      intro u v huv
      by_contra hne
      have hd0 : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      rw [← add_sub_cancel u v] at huv
      revert hd0 huv
      generalize v - u = d
      intro huv hd0
      fin_cases d
      · exact hd0 rfl
      · exact (hcond u).1 huv
      · have h := (hcond (u + 1)).2
        rw [add_sub_cancel_right, add_assoc, show (1 : Fin 5) + 1 = 2 from rfl] at h
        exact h huv
      · have h := (hcond (u + 4)).2
        have h41 : u + 4 - 1 = u + 3 := Fin.ext (by
          simp only [Fin.val_sub, Fin.val_add]; omega)
        have h42 : u + 4 + 1 = u := by
          rw [add_assoc, show (4 : Fin 5) + 1 = 0 from rfl, add_zero]
        rw [h41, h42] at h
        exact h.symm huv
      · have h := (hcond (u + 4)).1
        have h42 : u + 4 + 1 = u := by
          rw [add_assoc, show (4 : Fin 5) + 1 = 0 from rfl, add_zero]
        rw [h42] at h
        exact h.symm huv
    have hle := Fintype.card_le_of_injective c hinj
    simp only [Fintype.card_fin] at hle
    omega

/-- If `3 ≤ n`, `¬ 3 ∣ n`, and `n ≠ 5`, then the cycle graph $C_n$ has odd chromatic number
`4`. -/
theorem oddChromaticNumber_cycleGraph_of_not_dvd_of_ne_five {n : ℕ} (hn : 3 ≤ n)
    (hdvd : ¬ 3 ∣ n) (hne : n ≠ 5) :
    (SimpleGraph.cycleGraph n).oddChromaticNumber = 4 := by
  have : NeZero n := ⟨by omega⟩
  refine le_antisymm ?_ (four_le_oddChromaticNumber_cycleGraph hn hdvd)
  refine SimpleGraph.oddChromaticNumber_le_iff.mpr (SimpleGraph.oddColorable_iff.mpr ?_)
  have hmod : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h1 | h2
  · have hn4 : 4 ≤ n := by omega
    let c : Fin n → Fin 4 := fun i ↦
      if hi : i.val < 4 then ⟨i.val, hi⟩
      else ⟨(i.val - 4) % 3, (Nat.mod_lt _ (by decide)).trans (by decide)⟩
    refine ⟨c, (isOddColoring_cycleGraph_iff hn).mpr fun i ↦ ?_⟩
    have hcval : ∀ j : Fin n, (c j).val = if j.val < 4 then j.val else (j.val - 4) % 3 := by
      intro j
      dsimp only [c]
      split_ifs <;> rfl
    have hne1 : (c i).val ≠ (c (i + 1)).val := by
      rw [hcval, hcval, fin_val_add_one (by omega)]
      split_ifs <;> omega
    have hne2 : (c (i - 1)).val ≠ (c (i + 1)).val := by
      rw [hcval, hcval, fin_val_sub_one (by omega), fin_val_add_one (by omega)]
      split_ifs <;> omega
    exact ⟨fun h ↦ hne1 (congrArg Fin.val h), fun h ↦ hne2 (congrArg Fin.val h)⟩
  · have hn8 : 8 ≤ n := by omega
    let c : Fin n → Fin 4 := fun i ↦
      if i.val < 8 then ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
      else ⟨(i.val - 8) % 3, (Nat.mod_lt _ (by decide)).trans (by decide)⟩
    refine ⟨c, (isOddColoring_cycleGraph_iff hn).mpr fun i ↦ ?_⟩
    have hcval : ∀ j : Fin n, (c j).val = if j.val < 8 then j.val % 4 else (j.val - 8) % 3 := by
      intro j
      dsimp only [c]
      split_ifs <;> rfl
    have hne1 : (c i).val ≠ (c (i + 1)).val := by
      rw [hcval, hcval, fin_val_add_one (by omega)]
      split_ifs <;> omega
    have hne2 : (c (i - 1)).val ≠ (c (i + 1)).val := by
      rw [hcval, hcval, fin_val_sub_one (by omega), fin_val_add_one (by omega)]
      split_ifs <;> omega
    exact ⟨fun h ↦ hne1 (congrArg Fin.val h), fun h ↦ hne2 (congrArg Fin.val h)⟩

end CycleGraphs

/-! ### 3. Trees, Forests, and Graphs with $\mathrm{mad}(G) < 2$ -/

section TreesAndMadTwo

private lemma isTree_oddChromaticNumber_le_three_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V},
      Fintype.card V = n → G.IsTree → G.oddChromaticNumber ≤ 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hT
    by_cases hn : n ≤ 1
    · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (hcard ▸ hn)
      have hbot : G = ⊥ :=
        SimpleGraph.eq_bot_iff_forall_not_adj.mpr fun u v huv ↦ huv.ne (Subsingleton.elim u v)
      have h1 : G.OddColorable 1 := oddColorable_one_iff.mpr hbot
      exact (SimpleGraph.oddChromaticNumber_le h1).trans (by decide)
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      classical
      obtain ⟨v, hv⟩ := SimpleGraph.IsTree.exists_vert_degree_one_of_nontrivial hT
      have hconn' : (G.induce ({v}ᶜ : Set V)).Connected :=
        SimpleGraph.Connected.induce_compl_singleton_of_degree_eq_one hT.connected hv
      have hacyc' : (G.induce ({v}ᶜ : Set V)).IsAcyclic :=
        SimpleGraph.IsAcyclic.induce hT.isAcyclic ({v}ᶜ : Set V)
      have hlt : Fintype.card ↥(({v} : Set V)ᶜ) < n := hcard ▸ card_compl_singleton_lt v
      have hsub_num : (G.induce ({v}ᶜ : Set V)).oddChromaticNumber ≤ 3 :=
        ih (Fintype.card ↥(({v} : Set V)ᶜ)) hlt rfl ⟨hconn', hacyc'⟩
      have hsub : (G.induce ({v}ᶜ : Set V)).OddColorable 3 :=
        SimpleGraph.oddChromaticNumber_le_iff.mp hsub_num
      exact SimpleGraph.oddChromaticNumber_le
        (oddColorable_of_induce_compl_singleton_deg_one (le_refl 3) hv hsub)

/-- Every finite tree has odd chromatic number at most `3`. -/
theorem IsTree.oddChromaticNumber_le_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (hT : G.IsTree) : G.oddChromaticNumber ≤ 3 := by
  let _ : Fintype V := Fintype.ofFinite V
  exact isTree_oddChromaticNumber_le_three_aux (Fintype.card V) rfl hT

/-- Every finite acyclic graph (forest) has odd chromatic number at most `3`. -/
theorem IsAcyclic.oddChromaticNumber_le_three {V : Type*} [Finite V] {G : SimpleGraph V}
    (hA : G.IsAcyclic) : G.oddChromaticNumber ≤ 3 := by
  classical
  refine SimpleGraph.oddChromaticNumber_le
    ((SimpleGraph.oddColorable_iff_forall_connectedComponent G 3).mpr fun c ↦ ?_)
  have hTc : c.toSimpleGraph.IsTree := SimpleGraph.IsAcyclic.isTree_connectedComponent hA c
  have hcolc : c.toSimpleGraph.OddColorable 3 :=
    SimpleGraph.oddChromaticNumber_le_iff.mp (IsTree.oddChromaticNumber_le_three hTc)
  let e : G.induce {v : V | G.connectedComponentMk v = c} ≃g c.toSimpleGraph :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact (e.oddColorable_iff 3).mpr hcolc

/-- Every finite simple graph `G` with `G.maxAverageDegree < 2` has odd chromatic number at most
`3`. -/
theorem oddChromaticNumber_le_three_of_maxAverageDegree_lt_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hmad : G.maxAverageDegree < 2) :
    G.oddChromaticNumber ≤ 3 := by
  have hA : G.IsAcyclic := by
    by_contra hnot
    rw [SimpleGraph.isAcyclic_iff_free_cycleGraph] at hnot
    push Not at hnot
    obtain ⟨m, hm, hcont⟩ := hnot
    have hmad_m := SimpleGraph.maxAverageDegree_cycleGraph hm
    have hle := maxAverageDegree_le_of_isContained hcont
    linarith
  exact IsAcyclic.oddChromaticNumber_le_three hA

/-- Sharpness witness for `oddChromaticNumber_le_three_of_maxAverageDegree_lt_two`: the `4`-cycle
`SimpleGraph.cycleGraph 4` satisfies `maxAverageDegree = 2` and `3 < oddChromaticNumber`. -/
theorem tree_prop_sharpness_cycleGraph_four :
    (SimpleGraph.cycleGraph 4).maxAverageDegree = 2 ∧
      3 < (SimpleGraph.cycleGraph 4).oddChromaticNumber := by
  refine ⟨SimpleGraph.maxAverageDegree_cycleGraph (by decide), ?_⟩
  rw [oddChromaticNumber_cycleGraph_of_not_dvd_of_ne_five (by decide) (by decide) (by decide)]
  decide

private lemma oddChromaticNumber_pathGraph_three :
    (SimpleGraph.pathGraph 3).oddChromaticNumber = 3 := by
  refine le_antisymm ?_ ?_
  · simpa using SimpleGraph.oddChromaticNumber_le_card (SimpleGraph.pathGraph 3)
  refine SimpleGraph.le_oddChromaticNumber_iff.mpr fun l hl hcol ↦ ?_
  obtain ⟨c, hc⟩ := SimpleGraph.oddColorable_iff.mp hcol
  have h10 : (SimpleGraph.pathGraph 3).Adj 1 0 := by decide
  have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by decide
  have hdeg1 : (SimpleGraph.pathGraph 3).degree 1 = 2 := by decide
  have h01 : c 0 ≠ c 1 := (hc.isProperColoring h10).symm
  have h21 : c 2 ≠ c 1 := (hc.isProperColoring h12).symm
  have h02 : c 0 ≠ c 2 :=
    (SimpleGraph.admitsOddColorAt_of_degree_two_iff_ne hdeg1 h10 h12 (by decide)).mp
      (hc.admitsOddColorAt 1)
  have hcard : ({c 0, c 1, c 2} : Finset (Fin l)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h21.symm]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h01, h02⟩
  have hle : ({c 0, c 1, c 2} : Finset (Fin l)).card ≤ Fintype.card (Fin l) :=
    Finset.card_le_univ _
  rw [hcard, Fintype.card_fin] at hle
  omega

/-- Extremal odd chromatic number below average degree `2`: $\chi_o(\mathcal{G}_2) = 3$. -/
theorem hasMaxOddChromaticNumberOfMadLt_two_three :
    HasMaxOddChromaticNumberOfMadLt 2 3 := by
  rw [hasMaxOddChromaticNumberOfMadLt_iff]
  refine ⟨?_, ?_⟩
  · have hmad : (SimpleGraph.pathGraph 3).maxAverageDegree < 2 := by
      have h := (SimpleGraph.isAcyclic_pathGraph 3).isSubgraphDegenerate_one.maxAverageDegree_lt
        (by decide)
      norm_num at h
      exact h
    rw [← oddChromaticNumber_pathGraph_three]
    exact oddChromaticNumber_mem_oddChromaticNumberSetOfMadLt hmad
  · intro k hk
    rw [oddChromaticNumberSetOfMadLt_def] at hk
    obtain ⟨n, G, hmad, rfl⟩ := hk
    exact oddChromaticNumber_le_three_of_maxAverageDegree_lt_two hmad

end TreesAndMadTwo

/-! ### 4. Planar Girth Maximum Average Degree Bounds -/

section PlanarGirthBounds

/-- Every finite topologically planar simple graph `G` with extended girth at least `g ≥ 3`
satisfies `G.maxAverageDegree < 2 * g / (g - 2)`. -/
theorem planar_mad_lt_of_le_egirth {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) {g : ℕ} (hg : 3 ≤ g) (hgirth : (g : ℕ∞) ≤ G.egirth) :
    G.maxAverageDegree < (2 * (g : ℝ)) / ((g : ℝ) - 2) :=
  SimpleGraph.IsTopologicallyPlanar.maxAverageDegree_lt_of_le_egirth hG hg hgirth

/-- Every finite topologically planar simple graph `G` with `ℕ`-valued girth at least `g ≥ 3`
satisfies `G.maxAverageDegree < 2 * g / (g - 2)` (note `3 ≤ g` and `g ≤ G.girth` force
`G.girth ≠ 0` and `(g : ℕ∞) ≤ G.egirth`). -/
theorem planar_mad_lt_of_le_girth {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) {g : ℕ} (hg : 3 ≤ g) (hgirth : g ≤ G.girth) :
    G.maxAverageDegree < (2 * (g : ℝ)) / ((g : ℝ) - 2) :=
  planar_mad_lt_of_le_egirth hG hg
    ((Nat.cast_le.mpr hgirth).trans SimpleGraph.natCast_girth_le_egirth)

/-- Straight-line planar variant: every finite straight-line planar simple graph `G` with extended
girth at least `g ≥ 3` satisfies `G.maxAverageDegree < 2 * g / (g - 2)`. -/
theorem planar_mad_lt_of_isStraightLinePlanar_of_le_egirth {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsStraightLinePlanar) {g : ℕ} (hg : 3 ≤ g)
    (hgirth : (g : ℕ∞) ≤ G.egirth) :
    G.maxAverageDegree < (2 * (g : ℝ)) / ((g : ℝ) - 2) :=
  SimpleGraph.IsStraightLinePlanar.maxAverageDegree_lt_of_le_egirth hG hg hgirth

/-- Straight-line planar `ℕ`-girth variant: every finite straight-line planar simple graph `G`
with girth at least `g ≥ 3` satisfies `G.maxAverageDegree < 2 * g / (g - 2)`. -/
theorem planar_mad_lt_of_isStraightLinePlanar_of_le_girth {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsStraightLinePlanar) {g : ℕ} (hg : 3 ≤ g)
    (hgirth : g ≤ G.girth) :
    G.maxAverageDegree < (2 * (g : ℝ)) / ((g : ℝ) - 2) :=
  planar_mad_lt_of_le_girth hG.isTopologicallyPlanar hg hgirth

end PlanarGirthBounds

end Papers.arxiv_2201_01455
