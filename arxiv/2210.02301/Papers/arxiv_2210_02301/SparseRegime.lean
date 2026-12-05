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

public import PaperLib.Combinatorics.Partition.LogAsymptotic
public import Papers.arxiv_2210_02301.DFSPathPacking
public import Papers.arxiv_2210_02301.Defs
public import Papers.arxiv_2210_02301.UpperBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Sparse Regime Lower Bound, Theorem 1.2, and Corollary 1.3

This module formalizes the linear-forest packing construction from integer partitions, the
asymptotic lower bound for `maxNonIsoColors` ($\tau(G)$) in the sparse regime $p \ge C / n$,
Theorem 1.2 (`thm:main_sparse`), and Corollary 1.3 (`cor:kn`) for complete graphs $K_n$:

1. **Partition lower bound for `k = ⌈(Real.log n) ^ 2⌉₊`**: via
   `Nat.Partition.tendsto_log_card_partition_div_sqrt`, eventually
   `n ^ 2 ≤ Fintype.card (Nat.ceil (Real.log n ^ 2)).Partition`.
2. **Linear forests along paths (`linearForestOnPath`)**: each integer partition `q : k.Partition`
   embeds into a contiguous block of at most `2 * k` vertices along a path of length `L`, using
   exactly `k` edges, with the multiset of non-trivial connected-component sizes minus one equal to
   `q.parts`; hence distinct partitions yield pairwise non-isomorphic graphs.
3. **Deterministic packing along edge-disjoint paths (`le_maxNonIsoColors_of_edgeDisjoint_paths`)**:
   given `m` edge-disjoint paths of length `L` and sufficient leftover edges, packs
   `m * ((L + 1) / (2 * k))` pairwise non-isomorphic linear forests and applies
   `le_maxNonIsoColors_of_packing_lt_leftover_edges`.
4. **Theorem 1.2 (`thm_main_sparse`)**: there exists an absolute constant `C > 0` such that if
   `C / n ≤ p n` eventually, then there exist `c > 0` and `K > 0` such that a.a.s. under
   `SimpleGraph.binomialRandom (Fin n) (p n)`,
   `c * (p n * n ^ 2 / (Real.log n) ^ 2) ≤ maxNonIsoColors G` and
   `maxNonIsoColors G ≤ K * (p n * n ^ 2 * log (log n) / log n)`.
5. **Corollary 1.3 (`cor_completeGraph`)**: specializing Theorem 1.2 to `p ≡ 1` via
   `SimpleGraph.binomialRandom_one` yields
   `c * (n ^ 2 / (Real.log n) ^ 2) ≤ maxNonIsoColors (⊤ : SimpleGraph (Fin n))` and
   `maxNonIsoColors (⊤ : SimpleGraph (Fin n)) ≤ K * (n ^ 2 * log (log n) / log n)`
   eventually as `n → ∞`.

## Main declarations

- `Papers.arxiv_2210_02301.eventually_sq_le_card_partition_ceil_log_sq`:
  eventually `n ^ 2 ≤ Fintype.card (Nat.ceil (Real.log n ^ 2)).Partition`.
- `Papers.arxiv_2210_02301.nontrivialComponentPredSizes`,
  `Papers.arxiv_2210_02301.nontrivialComponentPredSizes_eq_of_iso`: graph-isomorphism invariant
  recording `(C.supp.ncard - 1)` for non-isolated connected components.
- `Papers.arxiv_2210_02301.linearForestOnPath`,
  `Papers.arxiv_2210_02301.linearForestOnPath_le_pathSubgraph`,
  `Papers.arxiv_2210_02301.disjoint_linearForestOnPath_of_add_le`,
  `Papers.arxiv_2210_02301.ncard_edgeSet_linearForestOnPath`,
  `Papers.arxiv_2210_02301.nontrivialComponentPredSizes_linearForestOnPath`,
  `Papers.arxiv_2210_02301.isEmpty_iso_linearForestOnPath`: embedded linear forests from integer
  partitions and their pairwise non-isomorphism.
- `Papers.arxiv_2210_02301.le_maxNonIsoColors_of_edgeDisjoint_paths`: deterministic packing
  lower bound from edge-disjoint paths and leftover edges.
- `Papers.arxiv_2210_02301.tendsto_sparse_lower_bound_binomialRandom`,
  `Papers.arxiv_2210_02301.thm_main_sparse`,
  `Papers.arxiv_2210_02301.cor_completeGraph`: sparse-regime lower bound, Theorem 1.2, and
  Corollary 1.3.

## Source correspondence

- `main.tex` (`arXiv:2210.02301`), Section 1, Theorem 1.2
  (`thm:main_sparse`, lines 280–285), Corollary 1.3 (`cor:kn`, lines 288–292), and Section 3.2
  (lines 642–650, 687–691).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02301

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped Function ProbabilityTheory

/-! ### Partition Count Lower Bound for `k = ⌈(Real.log n) ^ 2⌉₊` -/

section PartitionCount

/-- Eventually as `n → ∞`, the number of integer partitions of `⌈(Real.log n) ^ 2⌉₊` is at least
`n ^ 2`. -/
theorem eventually_sq_le_card_partition_ceil_log_sq :
    ∀ᶠ n : ℕ in Filter.atTop,
      n ^ 2 ≤ Fintype.card (Nat.ceil (Real.log (n : ℝ) ^ 2)).Partition := by
  have htend_log : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htend_sq : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ 2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop] at htend_log ⊢
    intro b
    obtain ⟨N, hN⟩ := htend_log (max 1 b)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : (1 : ℝ) ≤ Real.log (n : ℝ) := (le_max_left 1 b).trans (hN n hn)
    have hb : b ≤ Real.log (n : ℝ) := (le_max_right 1 b).trans (hN n hn)
    nlinarith
  have htend_ceil :
      Filter.Tendsto (fun n : ℕ ↦ Nat.ceil (Real.log (n : ℝ) ^ 2)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop] at htend_sq ⊢
    intro b
    obtain ⟨N, hN⟩ := htend_sq (b : ℝ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hreal : (b : ℝ) ≤ (Nat.ceil (Real.log (n : ℝ) ^ 2) : ℝ) :=
      (hN n hn).trans (Nat.le_ceil _)
    exact_mod_cast hreal
  have htwo_lt : (2 : ℝ) < Real.pi * Real.sqrt (2 / 3) := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq : (2 : ℝ) ^ 2 < (Real.pi * Real.sqrt (2 / 3)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      nlinarith
    nlinarith [mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg (2 / 3 : ℝ))]
  have hpart_ev : ∀ᶠ k : ℕ in Filter.atTop,
      Real.exp (2 * Real.sqrt (k : ℝ)) ≤ (Fintype.card k.Partition : ℝ) := by
    have hgt := Nat.Partition.tendsto_log_card_partition_div_sqrt.eventually (Ioi_mem_nhds htwo_lt)
    have hk1 : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ k := Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩
    filter_upwards [hgt, hk1] with k hk hk1
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk1)
    have hlog : 2 * Real.sqrt (k : ℝ) ≤ Real.log (Fintype.card k.Partition : ℝ) := by
      have := (lt_div_iff₀ hsqrt_pos).mp hk
      linarith
    have hcard_pos : (0 : ℝ) < (Fintype.card k.Partition : ℝ) := by
      have hne : Nonempty k.Partition := ⟨Nat.Partition.indiscrete (by omega)⟩
      exact_mod_cast Fintype.card_pos
    calc
      Real.exp (2 * Real.sqrt (k : ℝ)) ≤ Real.exp (Real.log (Fintype.card k.Partition : ℝ)) :=
        Real.exp_le_exp.mpr hlog
      _ = (Fintype.card k.Partition : ℝ) := Real.exp_log hcard_pos
  have hpart := htend_ceil.eventually hpart_ev
  have hN1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n :=
    Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩
  filter_upwards [hpart, hN1] with n hcard hn1
  set k : ℕ := Nat.ceil (Real.log (n : ℝ) ^ 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hlog_le_sqrt : Real.log (n : ℝ) ≤ Real.sqrt (k : ℝ) :=
    Real.le_sqrt_of_sq_le (Nat.le_ceil _)
  have hsq_le : ((n ^ 2 : ℕ) : ℝ) ≤ (Fintype.card k.Partition : ℝ) := by
    calc
      ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by push_cast; rfl
      _ = Real.exp (2 * Real.log (n : ℝ)) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log hn_pos, Real.rpow_two]
      _ ≤ Real.exp (2 * Real.sqrt (k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ (Fintype.card k.Partition : ℝ) := hcard
  exact_mod_cast hsq_le

end PartitionCount

/-! ### Linear Forests from Integer Partitions and Connected-Component Invariant -/

section LinearForest

/-- Multiset of `(C.supp.ncard - 1)` over all non-trivial connected components `C` of a finite
simple graph `H` (those with at least two vertices, i.e., `0 < C.supp.ncard - 1`). -/
noncomputable def nontrivialComponentPredSizes {V : Type*} [Finite V] (H : SimpleGraph V) :
    Multiset ℕ := by
  classical
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  exact (Finset.univ.val.map fun C : H.ConnectedComponent ↦ C.supp.ncard - 1).filter (0 < ·)

/-- Graph isomorphisms preserve `nontrivialComponentPredSizes`. -/
theorem nontrivialComponentPredSizes_eq_of_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (φ : H₁ ≃g H₂) :
    nontrivialComponentPredSizes H₁ = nontrivialComponentPredSizes H₂ := by
  classical
  dsimp only [nontrivialComponentPredSizes]
  let e : H₁.ConnectedComponent ≃ H₂.ConnectedComponent := φ.connectedComponentEquiv
  have hcard : ∀ C : H₁.ConnectedComponent, C.supp.ncard = (e C).supp.ncard := by
    intro C
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (C.isoEquivSupp φ)
  have hmap_univ :
      (@Finset.univ H₁.ConnectedComponent (Fintype.ofFinite _)).val.map e =
        (@Finset.univ H₂.ConnectedComponent (Fintype.ofFinite _)).val := by
    have hfin :
        (@Finset.univ H₁.ConnectedComponent (Fintype.ofFinite _)).map e.toEmbedding =
          @Finset.univ H₂.ConnectedComponent (Fintype.ofFinite _) := by
      ext C'
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Equiv.coe_toEmbedding, iff_true]
      exact ⟨e.symm C', e.apply_symm_apply C'⟩
    exact congrArg Finset.val hfin
  congr 1
  calc
    (@Finset.univ H₁.ConnectedComponent (Fintype.ofFinite _)).val.map (fun C ↦ C.supp.ncard - 1)
        = (@Finset.univ H₁.ConnectedComponent (Fintype.ofFinite _)).val.map
            (fun C ↦ (e C).supp.ncard - 1) := by
          congr 1; funext C; rw [hcard C]
    _ = ((@Finset.univ H₁.ConnectedComponent (Fintype.ofFinite _)).val.map e).map
          (fun C' ↦ C'.supp.ncard - 1) := by
          rw [Multiset.map_map]; rfl
    _ = (@Finset.univ H₂.ConnectedComponent (Fintype.ofFinite _)).val.map
          (fun C' ↦ C'.supp.ncard - 1) := by
          rw [hmap_univ]

private def blockOffset (l : List ℕ) (j : ℕ) : ℕ :=
  ((l.take j).map (· + 1)).sum

private lemma blockOffset_zero (l : List ℕ) : blockOffset l 0 = 0 := by
  simp [blockOffset]

private lemma blockOffset_succ {l : List ℕ} {j : ℕ} (hj : j < l.length) :
    blockOffset l (j + 1) = blockOffset l j + l[j] + 1 := by
  simp only [blockOffset, List.take_succ_eq_append_getElem hj, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]
  omega

private lemma blockOffset_length (l : List ℕ) : blockOffset l l.length = l.sum + l.length := by
  simp only [blockOffset, List.take_length]
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private lemma blockOffset_add_succ_le {l : List ℕ} {j₁ j₂ : ℕ} (h12 : j₁ < j₂)
    (hj₂ : j₂ ≤ l.length) :
    blockOffset l j₁ + l[j₁]'(lt_of_lt_of_le h12 hj₂) + 1 ≤ blockOffset l j₂ := by
  induction j₂ with
  | zero => omega
  | succ m ih =>
    rw [blockOffset_succ (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h12 with hlt | rfl
    · have := ih hlt (by omega)
      omega
    · omega

private lemma blockOffset_le_length {l : List ℕ} {j : ℕ} (hj : j < l.length) :
    blockOffset l j + l[j] + 1 ≤ l.sum + l.length := by
  rw [← blockOffset_length]
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hj) with hEq | hlt
  · rw [← hEq, blockOffset_succ hj]
  · exact (blockOffset_add_succ_le hj le_rfl)

private lemma list_length_le_sum_of_pos {l : List ℕ} (hpos : ∀ x ∈ l, 0 < x) :
    l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 < x := hpos x (List.mem_cons_self ..)
    have hxs : xs.length ≤ xs.sum := ih fun y hy ↦ hpos y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons, List.sum_cons]
    omega

private def linearForestOnFin (offset L : ℕ) (l : List ℕ) : SimpleGraph (Fin (L + 1)) where
  Adj a b :=
    ∃ j : Fin l.length,
      (offset + blockOffset l j.val ≤ a.val ∧
        a.val < offset + blockOffset l j.val + l[j.val] ∧ b.val = a.val + 1) ∨
      (offset + blockOffset l j.val ≤ b.val ∧
        b.val < offset + blockOffset l j.val + l[j.val] ∧ a.val = b.val + 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨j, h | h⟩
    · exact ⟨j, Or.inr h⟩
    · exact ⟨j, Or.inl h⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ <;> omega⟩

/-- The linear forest corresponding to an integer partition `q : k.Partition`, embedded starting
at vertex index `offset` along an injective path `f : Fin (L + 1) ↪ V`. -/
noncomputable def linearForestOnPath {V : Type*} {L : ℕ} (f : Fin (L + 1) ↪ V) (offset : ℕ)
    {k : ℕ} (q : k.Partition) : SimpleGraph V :=
  (linearForestOnFin offset L q.parts.out).map f

private lemma linearForestOnPath_eq_map {V : Type*} {L : ℕ} (f : Fin (L + 1) ↪ V) (offset : ℕ)
    {k : ℕ} (q : k.Partition) :
    linearForestOnPath f offset q = (linearForestOnFin offset L q.parts.out).map f := by
  rw [linearForestOnPath]

private lemma linearForestOnFin_le_pathGraph (offset L : ℕ) (l : List ℕ) :
    linearForestOnFin offset L l ≤ SimpleGraph.pathGraph (L + 1) := by
  intro a b hab
  rw [SimpleGraph.pathGraph_adj]
  rcases hab with ⟨_, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- Every linear forest embedded along `f` is a subgraph of `pathSubgraph f`. -/
theorem linearForestOnPath_le_pathSubgraph {V : Type*} {L : ℕ} (f : Fin (L + 1) ↪ V) (offset : ℕ)
    {k : ℕ} (q : k.Partition) :
    linearForestOnPath f offset q ≤ pathSubgraph f := by
  intro u v huv
  rw [linearForestOnPath_eq_map, SimpleGraph.map_adj] at huv
  rw [pathSubgraph_def, SimpleGraph.map_adj]
  rcases huv with ⟨a, b, hab, rfl, rfl⟩
  exact ⟨a, b, linearForestOnFin_le_pathGraph offset L q.parts.out hab, rfl, rfl⟩

private lemma out_parts_sum_add_length_le {k : ℕ} (q : k.Partition) :
    q.parts.out.sum + q.parts.out.length ≤ 2 * k := by
  have hout : (q.parts.out : Multiset ℕ) = q.parts := Quotient.out_eq q.parts
  have hsum : q.parts.out.sum = k := by
    have : (q.parts.out : Multiset ℕ).sum = q.parts.sum := by rw [hout]
    simpa only [Multiset.sum_coe, q.parts_sum] using this
  have hpos : ∀ x ∈ q.parts.out, 0 < x := fun x hx ↦
    q.parts_pos (by rwa [← hout, Multiset.mem_coe])
  have hlen : q.parts.out.length ≤ q.parts.out.sum := list_length_le_sum_of_pos hpos
  omega

/-- Two linear forests embedded along the same path `f` at non-overlapping windows
(`o₁ + 2 * k ≤ o₂`) are edge-disjoint. -/
theorem disjoint_linearForestOnPath_of_add_le {V : Type*} {L k : ℕ} (f : Fin (L + 1) ↪ V)
    {o₁ o₂ : ℕ} (ho : o₁ + 2 * k ≤ o₂) (q₁ q₂ : k.Partition) :
    Disjoint (linearForestOnPath f o₁ q₁) (linearForestOnPath f o₂ q₂) := by
  rw [SimpleGraph.disjoint_left]
  intro u v h1 h2
  rw [linearForestOnPath_eq_map, SimpleGraph.map_adj] at h1 h2
  rcases h1 with ⟨a₁, b₁, hab₁, hu₁, _⟩
  rcases h2 with ⟨a₂, b₂, hab₂, hu₂, _⟩
  have ha_eq : a₁ = a₂ := f.injective (hu₁.trans hu₂.symm)
  subst ha_eq
  have hspan₁ := out_parts_sum_add_length_le q₁
  rcases hab₁ with ⟨j₁, ⟨_, ha1_lt, _⟩ | ⟨_, hb1_lt, ha1_eq⟩⟩
  · have hbj₁ := blockOffset_le_length j₁.isLt
    rcases hab₂ with ⟨j₂, ⟨ha2_ge, _, _⟩ | ⟨hb2_ge, _, ha2_eq⟩⟩ <;> omega
  · have hbj₁ := blockOffset_le_length j₁.isLt
    rcases hab₂ with ⟨j₂, ⟨ha2_ge, _, _⟩ | ⟨hb2_ge, _, ha2_eq⟩⟩ <;> omega

private lemma block_idx_unique {l : List ℕ} {offset x : ℕ} {j₁ j₂ : Fin l.length}
    (h1 : offset + blockOffset l j₁.val ≤ x ∧ x ≤ offset + blockOffset l j₁.val + l[j₁.val])
    (h2 : offset + blockOffset l j₂.val ≤ x ∧ x ≤ offset + blockOffset l j₂.val + l[j₂.val]) :
    j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := blockOffset_add_succ_le hlt j₂.isLt.le
    omega
  · have := blockOffset_add_succ_le hgt j₁.isLt.le
    omega

/-- When `offset + 2 * k ≤ L + 1`, the linear forest `linearForestOnPath f offset q` has exactly
`k` edges. -/
theorem ncard_edgeSet_linearForestOnPath {V : Type*} {L k : ℕ} (f : Fin (L + 1) ↪ V)
    {offset : ℕ} (q : k.Partition) (hfit : offset + 2 * k ≤ L + 1) :
    (linearForestOnPath f offset q).edgeSet.ncard = k := by
  set l : List ℕ := q.parts.out
  have hout : (l : Multiset ℕ) = q.parts := Quotient.out_eq q.parts
  have hsum : l.sum = k := by
    have : (l : Multiset ℕ).sum = q.parts.sum := by rw [hout]
    simpa only [Multiset.sum_coe, q.parts_sum] using this
  have hspan_q : l.sum + l.length ≤ 2 * k := out_parts_sum_add_length_le q
  have hspan : offset + l.sum + l.length ≤ L + 1 := by omega
  rw [linearForestOnPath_eq_map, SimpleGraph.edgeSet_map,
    Set.ncard_image_of_injective _ f.sym2Map.injective]
  let idx : (Σ j : Fin l.length, Fin l[j.val]) → Sym2 (Fin (L + 1)) := fun ⟨j, t⟩ ↦
    have hj := blockOffset_le_length j.isLt
    s(⟨offset + blockOffset l j.val + t.val, by omega⟩,
      ⟨offset + blockOffset l j.val + t.val + 1, by omega⟩)
  have hrange : (linearForestOnFin offset L l).edgeSet = Set.range idx := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_range, Sigma.exists, idx]
      constructor
      · rintro ⟨j, ⟨ha_ge, ha_lt, hb_eq⟩ | ⟨hb_ge, hb_lt, ha_eq⟩⟩
        · refine ⟨j, ⟨a.val - (offset + blockOffset l j.val), by omega⟩, ?_⟩
          congr 1 <;> exact Fin.ext (by dsimp only; omega)
        · refine ⟨j, ⟨b.val - (offset + blockOffset l j.val), by omega⟩, ?_⟩
          rw [Sym2.eq_swap]
          congr 1 <;> exact Fin.ext (by dsimp only; omega)
      · rintro ⟨j, t, hEq⟩
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hva := congrArg Fin.val ha
          have hvb := congrArg Fin.val hb
          dsimp only at hva hvb
          exact ⟨j, Or.inl ⟨by omega, by omega, by omega⟩⟩
        · have hva := congrArg Fin.val ha
          have hvb := congrArg Fin.val hb
          dsimp only at hva hvb
          exact ⟨j, Or.inr ⟨by omega, by omega, by omega⟩⟩
  have hinj : Function.Injective idx := by
    rintro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ hEq
    dsimp only [idx] at hEq
    rw [Sym2.eq_iff] at hEq
    have hval : offset + blockOffset l j₁.val + t₁.val =
        offset + blockOffset l j₂.val + t₂.val := by
      rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact congrArg Fin.val h1
      · have hv1 := congrArg Fin.val h1
        have hv2 := congrArg Fin.val h2
        dsimp only at hv1 hv2
        omega
    have hj_eq : j₁ = j₂ := block_idx_unique
      (offset := offset) (x := offset + blockOffset l j₁.val + t₁.val)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    subst hj_eq
    congr 1
    exact Fin.ext (by omega)
  rw [hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_getElem, hsum]

/-- When `offset + 2 * k ≤ L + 1`, the multiset of `(C.supp.ncard - 1)` over non-trivial connected
components of `linearForestOnPath f offset q` recovers `q.parts`. -/
theorem nontrivialComponentPredSizes_linearForestOnPath {V : Type*} [Finite V] {L k : ℕ}
    (f : Fin (L + 1) ↪ V) {offset : ℕ} (q : k.Partition) (hfit : offset + 2 * k ≤ L + 1) :
    nontrivialComponentPredSizes (linearForestOnPath f offset q) = q.parts := by
  classical
  set H : SimpleGraph V := linearForestOnPath f offset q
  set l : List ℕ := q.parts.out
  have hout : (l : Multiset ℕ) = q.parts := Quotient.out_eq q.parts
  have hpos : ∀ x ∈ l, 0 < x := fun x hx ↦ q.parts_pos (by rwa [← hout, Multiset.mem_coe])
  have hspan_q : l.sum + l.length ≤ 2 * k := out_parts_sum_add_length_le q
  have hspan : offset + l.sum + l.length ≤ L + 1 := by omega
  have hH_eq : H = (linearForestOnFin offset L l).map f := linearForestOnPath_eq_map f offset q
  let S : Fin l.length → Set V := fun j ↦
    f '' {a : Fin (L + 1) |
      offset + blockOffset l j.val ≤ a.val ∧ a.val ≤ offset + blockOffset l j.val + l[j.val]}
  let startVert : Fin l.length → V := fun j ↦
    have hj := blockOffset_le_length j.isLt
    f ⟨offset + blockOffset l j.val, by omega⟩
  let comp : Fin l.length → H.ConnectedComponent := fun j ↦ H.connectedComponentMk (startVert j)
  have hreach_within : ∀ (j : Fin l.length) (t : ℕ) (ht : t ≤ l[j.val]),
      have hj := blockOffset_le_length j.isLt
      H.Reachable (startVert j) (f ⟨offset + blockOffset l j.val + t, by omega⟩) := by
    intro j t
    induction t with
    | zero =>
      intro _
      exact SimpleGraph.Reachable.refl _
    | succ t ih =>
      intro ht
      have hj := blockOffset_le_length j.isLt
      have hprev := ih (by omega)
      have hadj : H.Adj (f ⟨offset + blockOffset l j.val + t, by omega⟩)
          (f ⟨offset + blockOffset l j.val + (t + 1), by omega⟩) := by
        rw [hH_eq, SimpleGraph.map_adj_apply]
        exact ⟨j, Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩⟩
      exact hprev.trans hadj.reachable
  have hclosed : ∀ (j : Fin l.length) {u v : V}, u ∈ S j → H.Adj u v → v ∈ S j := by
    intro j u v hu huv
    rcases hu with ⟨a, ⟨ha_ge, ha_le⟩, rfl⟩
    rw [hH_eq, SimpleGraph.map_adj] at huv
    rcases huv with ⟨a', b, hab, ha_eq, rfl⟩
    have ha' : a' = a := f.injective ha_eq
    subst ha'
    rcases hab with ⟨j', ⟨hge', hlt', hb_eq⟩ | ⟨hge', hlt', ha_eq'⟩⟩
    · have hjj : j = j' :=
        block_idx_unique (offset := offset) (x := a'.val) ⟨ha_ge, ha_le⟩ ⟨hge', by omega⟩
      subst hjj
      exact ⟨b, ⟨by omega, by omega⟩, rfl⟩
    · have hjj : j = j' :=
        block_idx_unique (offset := offset) (x := a'.val) ⟨ha_ge, ha_le⟩ ⟨by omega, by omega⟩
      subst hjj
      exact ⟨b, ⟨by omega, by omega⟩, rfl⟩
  have hsupp : ∀ j : Fin l.length, (comp j).supp = S j := by
    intro j
    ext v
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    constructor
    · intro hreach
      have hstart : startVert j ∈ S j := by
        have hj := blockOffset_le_length j.isLt
        exact ⟨⟨offset + blockOffset l j.val, by omega⟩, ⟨le_rfl, Nat.le_add_right _ _⟩, rfl⟩
      have hreach' : Relation.ReflTransGen H.Adj (startVert j) v :=
        (SimpleGraph.reachable_iff_reflTransGen _ _).mp hreach.symm
      clear hreach
      induction hreach' with
      | refl => exact hstart
      | tail _ hadj ih => exact hclosed j ih hadj
    · rintro ⟨a, ⟨ha_ge, ha_le⟩, rfl⟩
      have hj := blockOffset_le_length j.isLt
      have hval : a = ⟨offset + blockOffset l j.val + (a.val - (offset + blockOffset l j.val)),
          by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hval]
      exact (hreach_within j (a.val - (offset + blockOffset l j.val)) (by omega)).symm
  have hcard_supp : ∀ j : Fin l.length, (comp j).supp.ncard = l[j.val] + 1 := by
    intro j
    rw [hsupp j, Set.ncard_image_of_injective _ f.injective]
    have hj := blockOffset_le_length j.isLt
    let g : Fin (l[j.val] + 1) → Fin (L + 1) := fun t ↦
      ⟨offset + blockOffset l j.val + t.val, by omega⟩
    have hset : {a : Fin (L + 1) |
        offset + blockOffset l j.val ≤ a.val ∧
        a.val ≤ offset + blockOffset l j.val + l[j.val]} = Set.range g := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_range, g]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨a.val - (offset + blockOffset l j.val), by omega⟩,
          Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨t, rfl⟩
        exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    have hginj : Function.Injective g := fun t₁ t₂ hEq ↦ by
      have hv := congrArg Fin.val hEq
      exact Fin.ext (by dsimp only [g] at hv; omega)
    rw [hset, Set.ncard_range_of_injective hginj, Nat.card_fin]
  have hcomp_inj : Function.Injective comp := by
    intro j₁ j₂ hEq
    have hmem : startVert j₁ ∈ (comp j₂).supp := by
      rw [← hEq, SimpleGraph.ConnectedComponent.mem_supp_iff]
    rw [hsupp j₂] at hmem
    rcases hmem with ⟨a, ⟨hge, hle⟩, ha_eq⟩
    have hv := congrArg Fin.val (f.injective ha_eq)
    dsimp only [startVert] at hv
    exact block_idx_unique (x := a.val) ⟨by omega, by omega⟩ ⟨hge, hle⟩
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hfilter_eq :
      (@Finset.univ H.ConnectedComponent (Fintype.ofFinite _)).filter
        (fun C ↦ 0 < C.supp.ncard - 1) =
        Finset.univ.image comp := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hpos_C
      obtain ⟨v, hv⟩ := C.exists_rep
      have hC_eq : H.connectedComponentMk v = C := hv
      rw [← hC_eq] at hpos_C ⊢
      have hhex : ∃ w, H.Adj v w := by
        by_contra hno
        push Not at hno
        have hsing : (H.connectedComponentMk v).supp = {v} := by
          ext u
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
            Set.mem_singleton_iff, SimpleGraph.reachable_iff_reflTransGen]
          constructor
          · intro hr
            rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨w, _, hwu⟩
            · rfl
            · exact (hno w hwu.symm).elim
          · rintro rfl; exact Relation.ReflTransGen.refl
        rw [hsing, Set.ncard_singleton] at hpos_C
        omega
      rcases hhex with ⟨w, hvw⟩
      rw [hH_eq, SimpleGraph.map_adj] at hvw
      rcases hvw with ⟨a, b, hab, rfl, rfl⟩
      rcases hab with ⟨j, ⟨hge, hlt, _⟩ | ⟨hge, hlt, ha_eq⟩⟩
      · have hv_mem : f a ∈ (comp j).supp := by
          rw [hsupp j]; exact ⟨a, ⟨hge, by omega⟩, rfl⟩
        exact ⟨j, ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hv_mem).symm⟩
      · have hv_mem : f a ∈ (comp j).supp := by
          rw [hsupp j]; exact ⟨a, ⟨by omega, by omega⟩, rfl⟩
        exact ⟨j, ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hv_mem).symm⟩
    · rintro ⟨j, rfl⟩
      rw [hcard_supp j]
      have hlj : 0 < l[j.val] := hpos l[j.val] (List.getElem_mem j.isLt)
      omega
  dsimp only [nontrivialComponentPredSizes]
  have h1 :
      ((@Finset.univ H.ConnectedComponent (Fintype.ofFinite _)).val.map
        fun C ↦ C.supp.ncard - 1).filter (0 < ·) =
      ((@Finset.univ H.ConnectedComponent (Fintype.ofFinite _)).filter
        fun C ↦ 0 < C.supp.ncard - 1).val.map (fun C ↦ C.supp.ncard - 1) := by
    rw [Multiset.filter_map]
    rfl
  rw [h1, hfilter_eq, Finset.image_val_of_injOn (hcomp_inj.injOn), Multiset.map_map]
  have h2 :
      (Finset.univ : Finset (Fin l.length)).val.map
        ((fun C : H.ConnectedComponent ↦ C.supp.ncard - 1) ∘ comp) =
      (Finset.univ : Finset (Fin l.length)).val.map (fun j : Fin l.length ↦ l[j.val]) := by
    congr 1; funext j
    simp only [Function.comp_apply, hcard_supp j, Nat.add_sub_cancel]
  rw [h2]
  calc
    (Finset.univ : Finset (Fin l.length)).val.map (fun j : Fin l.length ↦ l[j.val])
        = ((List.finRange l.length).map (fun j : Fin l.length ↦ l[j.val]) : Multiset ℕ) := rfl
    _ = (l : Multiset ℕ) := by rw [List.map_getElem_finRange]
    _ = q.parts := hout

/-- Distinct integer partitions of `k` yield non-isomorphic embedded linear forests. -/
theorem isEmpty_iso_linearForestOnPath {V : Type*} [Finite V] {L₁ L₂ k : ℕ}
    {f₁ : Fin (L₁ + 1) ↪ V} {f₂ : Fin (L₂ + 1) ↪ V} {o₁ o₂ : ℕ} {q₁ q₂ : k.Partition}
    (hfit₁ : o₁ + 2 * k ≤ L₁ + 1) (hfit₂ : o₂ + 2 * k ≤ L₂ + 1) (hne : q₁ ≠ q₂) :
    IsEmpty (linearForestOnPath f₁ o₁ q₁ ≃g linearForestOnPath f₂ o₂ q₂) := by
  refine ⟨fun φ ↦ hne ?_⟩
  have heq := nontrivialComponentPredSizes_eq_of_iso φ
  rw [nontrivialComponentPredSizes_linearForestOnPath f₁ q₁ hfit₁,
    nontrivialComponentPredSizes_linearForestOnPath f₂ q₂ hfit₂] at heq
  exact Nat.Partition.ext heq

end LinearForest

/-! ### Deterministic Linear-Forest Packing Along Edge-Disjoint Paths -/

section DeterministicPacking

/-- **Deterministic linear-forest packing lower bound**: if `G : SimpleGraph (Fin n)` contains
`m` edge-disjoint paths each of length `L`, `1 ≤ k`,
`m * ((L + 1) / (2 * k)) ≤ Fintype.card k.Partition`, and `m * L + k < G.edgeSet.ncard`, then
`m * ((L + 1) / (2 * k)) ≤ maxNonIsoColors G`. -/
theorem le_maxNonIsoColors_of_edgeDisjoint_paths {n m L k : ℕ} {G : SimpleGraph (Fin n)}
    (hk : 1 ≤ k) (f : Fin m → (Fin (L + 1) ↪ Fin n))
    (hf_le : ∀ j, pathSubgraph (f j) ≤ G)
    (hf_disj : Pairwise (Disjoint on fun j ↦ pathSubgraph (f j)))
    (hpart : m * ((L + 1) / (2 * k)) ≤ Fintype.card k.Partition)
    (hleft : m * L + k < G.edgeSet.ncard) :
    m * ((L + 1) / (2 * k)) ≤ maxNonIsoColors G := by
  set b : ℕ := (L + 1) / (2 * k)
  set s : ℕ := m * b
  let slot : Fin s ≃ Fin m × Fin b := finProdFinEquiv.symm
  let partOf : Fin s ↪ k.Partition :=
    (Fin.castLEEmb hpart).trans (Fintype.equivFin k.Partition).symm.toEmbedding
  let H : Fin s → SimpleGraph (Fin n) := fun t ↦
    linearForestOnPath (f (slot t).1) ((slot t).2.val * (2 * k)) (partOf t)
  have hfit : ∀ t : Fin s, (slot t).2.val * (2 * k) + 2 * k ≤ L + 1 := by
    intro t
    have hr : (slot t).2.val + 1 ≤ b := (slot t).2.isLt
    calc
      (slot t).2.val * (2 * k) + 2 * k = ((slot t).2.val + 1) * (2 * k) := by ring
      _ ≤ b * (2 * k) := Nat.mul_le_mul_right (2 * k) hr
      _ ≤ L + 1 := Nat.div_mul_le_self (L + 1) (2 * k)
  have hH_le_path : ∀ t : Fin s, H t ≤ pathSubgraph (f (slot t).1) := fun t ↦
    linearForestOnPath_le_pathSubgraph _ _ _
  have hH_le : ∀ t : Fin s, H t ≤ G := fun t ↦ (hH_le_path t).trans (hf_le (slot t).1)
  have hH_card : ∀ t : Fin s, (H t).edgeSet.ncard = k := fun t ↦
    ncard_edgeSet_linearForestOnPath _ _ (hfit t)
  have hH_ne : ∀ t : Fin s, H t ≠ ⊥ := fun t hbot ↦ by
    have hc := hH_card t
    rw [hbot, SimpleGraph.edgeSet_bot, Set.ncard_empty] at hc
    omega
  have hH_disj : Pairwise (Disjoint on H) := by
    intro t₁ t₂ ht
    have hslot : slot t₁ ≠ slot t₂ := fun hEq ↦ ht (slot.injective hEq)
    by_cases hp : (slot t₁).1 = (slot t₂).1
    · have hr_ne : (slot t₁).2 ≠ (slot t₂).2 := fun hEq ↦ hslot (Prod.ext hp hEq)
      change Disjoint (H t₁) (H t₂)
      dsimp only [H]
      rw [hp]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr_ne) with hlt | hgt
      · exact disjoint_linearForestOnPath_of_add_le (f (slot t₂).1)
          (by
            have h1 : (slot t₁).2.val + 1 ≤ (slot t₂).2.val := hlt
            calc
              (slot t₁).2.val * (2 * k) + 2 * k = ((slot t₁).2.val + 1) * (2 * k) := by ring
              _ ≤ (slot t₂).2.val * (2 * k) := Nat.mul_le_mul_right (2 * k) h1)
          (partOf t₁) (partOf t₂)
      · exact (disjoint_linearForestOnPath_of_add_le (f (slot t₂).1)
          (by
            have h1 : (slot t₂).2.val + 1 ≤ (slot t₁).2.val := hgt
            calc
              (slot t₂).2.val * (2 * k) + 2 * k = ((slot t₂).2.val + 1) * (2 * k) := by ring
              _ ≤ (slot t₁).2.val * (2 * k) := Nat.mul_le_mul_right (2 * k) h1)
          (partOf t₂) (partOf t₁)).symm
    · exact (hf_disj hp).mono (hH_le_path t₁) (hH_le_path t₂)
  have hH_noniso : Pairwise fun t₁ t₂ : Fin s ↦ IsEmpty (H t₁ ≃g H t₂) := fun t₁ t₂ ht ↦
    isEmpty_iso_linearForestOnPath (hfit t₁) (hfit t₂) (fun hEq ↦ ht (partOf.injective hEq))
  have hrem_gt : ∀ t : Fin s, (H t).edgeSet.ncard < (G \ ⨆ t', H t').edgeSet.ncard := by
    intro t
    rw [hH_card t]
    have hsup_le : (⨆ t', H t') ≤ ⨆ j : Fin m, pathSubgraph (f j) :=
      iSup_le fun t' ↦ (hH_le_path t').trans (le_iSup (fun j ↦ pathSubgraph (f j)) (slot t').1)
    have hsup_card : (⨆ t', H t').edgeSet.ncard ≤ m * L := by
      calc
        (⨆ t', H t').edgeSet.ncard
            ≤ (⨆ j : Fin m, pathSubgraph (f j)).edgeSet.ncard :=
              Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hsup_le) (Set.toFinite _)
        _ = (⋃ j : Fin m, (pathSubgraph (f j)).edgeSet).ncard := by
              rw [SimpleGraph.edgeSet_iSup]
        _ ≤ ∑ j : Fin m, (pathSubgraph (f j)).edgeSet.ncard := by
              classical
              rw [Set.ncard_eq_toFinset_card' _, Set.toFinset_iUnion]
              calc
                (Finset.univ.biUnion fun j : Fin m ↦ (pathSubgraph (f j)).edgeSet.toFinset).card
                    ≤ ∑ j : Fin m, (pathSubgraph (f j)).edgeSet.toFinset.card :=
                      Finset.card_biUnion_le
                _ = ∑ j : Fin m, (pathSubgraph (f j)).edgeSet.ncard := by
                      simp_rw [← Set.ncard_eq_toFinset_card']
        _ = ∑ _j : Fin m, L := by simp_rw [ncard_edgeSet_pathSubgraph]
        _ = m * L := by simp
    have hG_sub : G.edgeSet ⊆ (G \ ⨆ t', H t').edgeSet ∪ (⨆ t', H t').edgeSet := by
      intro e he
      by_cases hmem : e ∈ (⨆ t', H t').edgeSet
      · exact Or.inr hmem
      · left
        induction e using Sym2.inductionOn with
        | _ u v =>
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.sdiff_adj]
          exact ⟨he, hmem⟩
    have hG_card : G.edgeSet.ncard ≤ (G \ ⨆ t', H t').edgeSet.ncard + (⨆ t', H t').edgeSet.ncard :=
      (Set.ncard_le_ncard hG_sub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    omega
  exact le_maxNonIsoColors_of_packing_lt_leftover_edges H hH_le hH_ne hH_disj hH_noniso
    (Or.inr hrem_gt)

end DeterministicPacking

/-! ### Asymptotic Lower Bound, Theorem 1.2 (`thm:main_sparse`), and Corollary 1.3 (`cor:kn`) -/

section MainSparse

private lemma tendsto_measureReal_inter_one {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    {μ : ∀ n, Measure (α n)} [∀ n, IsProbabilityMeasure (μ n)]
    {A B : ∀ n, Set (α n)} (hAm : ∀ n, MeasurableSet (A n)) (hBm : ∀ n, MeasurableSet (B n))
    (hA : Filter.Tendsto (fun n ↦ (μ n).real (A n)) Filter.atTop (nhds 1))
    (hB : Filter.Tendsto (fun n ↦ (μ n).real (B n)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n ↦ (μ n).real (A n ∩ B n)) Filter.atTop (nhds 1) := by
  have hlower : ∀ n, (μ n).real (A n) + (μ n).real (B n) - 1 ≤ (μ n).real (A n ∩ B n) := by
    intro n
    have hAB : (μ n).real (A n ∩ B n) = 1 - (μ n).real (A n ∩ B n)ᶜ := by
      rw [MeasureTheory.probReal_compl_eq_one_sub ((hAm n).inter (hBm n))]; ring
    have hAc : (μ n).real (A n)ᶜ = 1 - (μ n).real (A n) :=
      MeasureTheory.probReal_compl_eq_one_sub (hAm n)
    have hBc : (μ n).real (B n)ᶜ = 1 - (μ n).real (B n) :=
      MeasureTheory.probReal_compl_eq_one_sub (hBm n)
    have hunion : (μ n).real (A n ∩ B n)ᶜ ≤ (μ n).real (A n)ᶜ + (μ n).real (B n)ᶜ := by
      rw [Set.compl_inter]
      exact MeasureTheory.measureReal_union_le _ _
    linarith
  have hupper : ∀ n, (μ n).real (A n ∩ B n) ≤ 1 := fun _ ↦ MeasureTheory.measureReal_le_one
  have hsum : Filter.Tendsto (fun n ↦ (μ n).real (A n) + (μ n).real (B n) - 1)
      Filter.atTop (nhds 1) := by
    have hsum' := (hA.add hB).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa only [show (1 : ℝ) + 1 - 1 = 1 by norm_num] using hsum'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum tendsto_const_nhds
    (Filter.Eventually.of_forall hlower) (Filter.Eventually.of_forall hupper)

private lemma tendsto_edgeSet_ncard_lower_binomialRandom {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, (1000 : ℝ) / (n : ℝ) ≤ (p n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            (1 / 8 : ℝ) * (n : ℝ) ^ 2 * (p n : ℝ) < (G.edgeSet.ncard : ℝ)})
      Filter.atTop (nhds 1) := by
  have hN2 : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n := Filter.eventually_atTop.mpr ⟨2, fun _ h ↦ h⟩
  have hlower_ev :
      ∀ᶠ n : ℕ in Filter.atTop,
        1 - Real.exp (-(30 : ℝ) * (n : ℝ)) ≤
          (SimpleGraph.binomialRandom (Fin n) (p n)).real
            {G : SimpleGraph (Fin n) |
              (1 / 8 : ℝ) * (n : ℝ) ^ 2 * (p n : ℝ) < (G.edgeSet.ncard : ℝ)} := by
    filter_upwards [hp, hN2] with n hpn hn2
    set E : Set (SimpleGraph (Fin n)) :=
      {G : SimpleGraph (Fin n) | (1 / 8 : ℝ) * (n : ℝ) ^ 2 * (p n : ℝ) < (G.edgeSet.ncard : ℝ)}
    have _ : Countable (SimpleGraph (Fin n)) := by classical exact Finite.to_countable
    have hE_meas : MeasurableSet E := (Set.to_countable E).measurableSet
    have hcompl :
        (SimpleGraph.binomialRandom (Fin n) (p n)).real E =
          1 - (SimpleGraph.binomialRandom (Fin n) (p n)).real Eᶜ := by
      rw [MeasureTheory.probReal_compl_eq_one_sub hE_meas]; ring
    set N : ℕ := n.choose 2
    set μ : ℝ := (N : ℝ) * (p n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
      have hN_eq : (N : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        dsimp [N]
        rw [Nat.choose_two_right,
          Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
          Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
        norm_num
      rw [hN_eq]
      have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
      nlinarith
    have hμ_ge : (1 / 4 : ℝ) * (n : ℝ) ^ 2 * (p n : ℝ) ≤ μ := by
      have hp0 : 0 ≤ (p n : ℝ) := unitInterval.nonneg (p n)
      dsimp [μ]; nlinarith
    have hμ_ge_n : (250 : ℝ) * (n : ℝ) ≤ μ := by
      calc
        (250 : ℝ) * (n : ℝ) = ((1 / 4 : ℝ) * (n : ℝ) ^ 2) * ((1000 : ℝ) / (n : ℝ)) := by
          field_simp [hn_pos.ne']; ring
        _ ≤ ((1 / 4 : ℝ) * (n : ℝ) ^ 2) * (p n : ℝ) := by gcongr
        _ ≤ μ := by linarith
    have hsub : Eᶜ ⊆ {G : SimpleGraph (Fin n) | (G.edgeSet.ncard : ℝ) ≤ (1 - (1 / 2 : ℝ)) * μ} := by
      intro G hG
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, E] at hG
      change (G.edgeSet.ncard : ℝ) ≤ (1 - (1 / 2 : ℝ)) * μ
      linarith
    have hlaw :
        ProbabilityTheory.HasLaw (fun G : SimpleGraph (Fin n) ↦ G.edgeSet.ncard)
          (ProbabilityTheory.binomial N (p n)) (SimpleGraph.binomialRandom (Fin n) (p n)) := by
      simpa [N, Fintype.card_fin] using hasLaw_ncard_edgeSet_binomialRandom (V := Fin n) (p n)
    have hchern := (chernoff_binomial_bounds hlaw).1 (1 / 2) (by norm_num) (by norm_num)
    have htail :
        (SimpleGraph.binomialRandom (Fin n) (p n)).real Eᶜ ≤
          Real.exp (-μ * (1 / 2 : ℝ) ^ 2 / 2) :=
      (MeasureTheory.measureReal_mono hsub).trans hchern.2
    have hexp_le : Real.exp (-μ * (1 / 2 : ℝ) ^ 2 / 2) ≤ Real.exp (-(30 : ℝ) * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [hcompl]
    linarith [htail.trans hexp_le]
  have hupper_ev :
      ∀ᶠ n : ℕ in Filter.atTop,
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            (1 / 8 : ℝ) * (n : ℝ) ^ 2 * (p n : ℝ) < (G.edgeSet.ncard : ℝ)} ≤ 1 :=
    Filter.Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_le_one
  have htend_exp :
      Filter.Tendsto (fun n : ℕ ↦ 1 - Real.exp (-(30 : ℝ) * (n : ℝ))) Filter.atTop (nhds 1) := by
    have hneg : Filter.Tendsto (fun n : ℕ ↦ -(30 : ℝ) * (n : ℝ)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hneg)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_exp tendsto_const_nhds
    hlower_ev hupper_ev

private lemma log_sq_le_div_eventually :
    ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) ^ 2 ≤ (n : ℝ) / 512 := by
  rw [Filter.eventually_atTop]
  refine ⟨8192 ^ 2, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set y : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hn_pos _
  have hy4 : y ^ (4 : ℕ) = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hlog_n : Real.log (n : ℝ) ≤ 4 * y := by
    have hlog_y : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hy_pos]
    rw [← hy4, Real.log_pow]; norm_num; linarith
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
    have : (1 : ℕ) ≤ n := le_trans (by norm_num) hn
    exact_mod_cast this)
  have hy2_ge : (8192 : ℝ) ≤ y ^ 2 := by
    have hpow2 : (8192 : ℝ) ^ 2 ≤ (y ^ 2) ^ 2 := by
      rw [show (y ^ 2) ^ 2 = y ^ 4 by ring, hy4]
      exact_mod_cast hn
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow2
  calc
    Real.log (n : ℝ) ^ 2 ≤ (4 * y) ^ 2 := by gcongr
    _ = 16 * y ^ 2 := by ring
    _ ≤ (y ^ 2 * y ^ 2) / 512 := by nlinarith
    _ = (n : ℝ) / 512 := by rw [show y ^ 2 * y ^ 2 = y ^ 4 by ring, hy4]

/-- **Sparse-regime asymptotic lower bound**: whenever `1000 / n ≤ p n` eventually, asymptotically
almost surely `maxNonIsoColors G ≥ (1 / 256) * (p n * n ^ 2 / (Real.log n) ^ 2)` under
`SimpleGraph.binomialRandom (Fin n) (p n)`. -/
theorem tendsto_sparse_lower_bound_binomialRandom {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, (1000 : ℝ) / (n : ℝ) ≤ (p n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            (1 / 256 : ℝ) * ((p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ) ^ 2) ≤
              (maxNonIsoColors G : ℝ)})
      Filter.atTop (nhds 1) := by
  let A : ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n) |
      ∃ f : Fin ⌊(n : ℝ) * (p n : ℝ)⌋₊ → (Fin (n / 16 + 1) ↪ Fin n),
        (∀ j, pathSubgraph (f j) ≤ G) ∧ Pairwise (Disjoint on fun j ↦ pathSubgraph (f j))}
  let B : ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n) | (1 / 8 : ℝ) * (n : ℝ) ^ 2 * (p n : ℝ) < (G.edgeSet.ncard : ℝ)}
  have hAm : ∀ n, MeasurableSet (A n) := fun n ↦ by
    have _ : Countable (SimpleGraph (Fin n)) := by classical exact Finite.to_countable
    exact (Set.to_countable (A n)).measurableSet
  have hBm : ∀ n, MeasurableSet (B n) := fun n ↦ by
    have _ : Countable (SimpleGraph (Fin n)) := by classical exact Finite.to_countable
    exact (Set.to_countable (B n)).measurableSet
  have hAB : Filter.Tendsto
      (fun n ↦ (SimpleGraph.binomialRandom (Fin n) (p n)).real (A n ∩ B n))
      Filter.atTop (nhds 1) :=
    tendsto_measureReal_inter_one hAm hBm
      (tendsto_edgeDisjoint_paths_binomialRandom hp)
      (tendsto_edgeSet_ncard_lower_binomialRandom hp)
  have hN32 : ∀ᶠ n : ℕ in Filter.atTop, 32 ≤ n := Filter.eventually_atTop.mpr ⟨32, fun _ h ↦ h⟩
  have hlower_ev :
      ∀ᶠ n : ℕ in Filter.atTop,
        (SimpleGraph.binomialRandom (Fin n) (p n)).real (A n ∩ B n) ≤
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            (1 / 256 : ℝ) * ((p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ) ^ 2) ≤
              (maxNonIsoColors G : ℝ)} := by
    filter_upwards [hp, hN32, eventually_sq_le_card_partition_ceil_log_sq,
      log_sq_le_div_eventually] with n hpn hn32 hpart hlog_div
    refine MeasureTheory.measureReal_mono fun G ⟨hGA, hGB⟩ ↦ ?_
    set k : ℕ := Nat.ceil (Real.log (n : ℝ) ^ 2)
    set m : ℕ := ⌊(n : ℝ) * (p n : ℝ)⌋₊
    set L : ℕ := n / 16
    set b : ℕ := (L + 1) / (2 * k)
    rcases hGA with ⟨f, hf_le, hf_disj⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hp_le1 : (p n : ℝ) ≤ 1 := unitInterval.le_one (p n)
    have hp_nonneg : 0 ≤ (p n : ℝ) := unitInterval.nonneg (p n)
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have hexp1 : Real.exp 1 ≤ (n : ℝ) := by
        have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have hn32_r : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn32
        linarith
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp1
    have hlog2_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
    have hk_ge1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
      intro hk0
      have hle : Real.log (n : ℝ) ^ 2 ≤ (k : ℝ) := Nat.le_ceil _
      rw [hk0, Nat.cast_zero] at hle
      linarith)
    have hk_le : (k : ℝ) ≤ 2 * Real.log (n : ℝ) ^ 2 := by
      have hlt : (k : ℝ) < Real.log (n : ℝ) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    have hm_le_n : m ≤ n := by
      have hm_r : (m : ℝ) ≤ (n : ℝ) := (Nat.floor_le (by positivity)).trans (by nlinarith)
      exact_mod_cast hm_r
    have hb_le_n : b ≤ n := (Nat.div_le_self _ _).trans (by omega)
    have hmb_le_part : m * b ≤ Fintype.card k.Partition :=
      (Nat.mul_le_mul hm_le_n hb_le_n).trans (by simpa only [sq] using hpart)
    have hnp_ge : (1000 : ℝ) ≤ (n : ℝ) * (p n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hpn hn_pos.le
      rwa [mul_div_cancel₀ _ hn_pos.ne'] at this
    have hleft : m * L + k < G.edgeSet.ncard := by
      have hm_le : (m : ℝ) ≤ (n : ℝ) * (p n : ℝ) := Nat.floor_le (by positivity)
      have hL_le : (L : ℝ) ≤ (n : ℝ) / 16 := by
        have h1 : 16 * L ≤ n := Nat.mul_div_le n 16
        have h2 : (16 : ℝ) * (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
        linarith
      have hml_le : (m : ℝ) * (L : ℝ) ≤ (1 / 16 : ℝ) * (n : ℝ) ^ 2 * (p n : ℝ) := by
        calc
          (m : ℝ) * (L : ℝ) ≤ ((n : ℝ) * (p n : ℝ)) * ((n : ℝ) / 16) :=
            mul_le_mul hm_le hL_le (Nat.cast_nonneg _) (by positivity)
          _ = (1 / 16 : ℝ) * (n : ℝ) ^ 2 * (p n : ℝ) := by ring
      have hk_small : (k : ℝ) < (1 / 16 : ℝ) * (n : ℝ) ^ 2 * (p n : ℝ) := by
        have h1 : (k : ℝ) ≤ (n : ℝ) / 256 := by linarith
        have h2 : (n : ℝ) ^ 2 * (p n : ℝ) = (n : ℝ) * ((n : ℝ) * (p n : ℝ)) := by ring
        nlinarith
      have hsum_lt : ((m * L + k : ℕ) : ℝ) < (G.edgeSet.ncard : ℝ) := by
        push_cast
        have hGB' : (1 / 8 : ℝ) * (n : ℝ) ^ 2 * (p n : ℝ) < (G.edgeSet.ncard : ℝ) := hGB
        linarith
      exact_mod_cast hsum_lt
    have hpack : m * b ≤ maxNonIsoColors G :=
      le_maxNonIsoColors_of_edgeDisjoint_paths hk_ge1 f hf_le hf_disj hmb_le_part hleft
    have hm_ge : (1 / 2 : ℝ) * (n : ℝ) * (p n : ℝ) ≤ (m : ℝ) := by
      have hlt : (n : ℝ) * (p n : ℝ) - 1 < (m : ℝ) := by
        linarith [Nat.lt_floor_add_one ((n : ℝ) * (p n : ℝ))]
      linarith
    have hL1_ge : (n : ℝ) / 16 ≤ ((L + 1 : ℕ) : ℝ) := by
      have hnat : n < 16 * (L + 1) := by omega
      have hreal : (n : ℝ) < (16 : ℝ) * ((L + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have h2k_pos : (0 : ℝ) < (2 * k : ℕ) := by positivity
    have hratio_ge : (n : ℝ) / (64 * Real.log (n : ℝ) ^ 2) ≤
        ((L + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) h2k_pos]
      have h2k_le : ((2 * k : ℕ) : ℝ) ≤ 4 * Real.log (n : ℝ) ^ 2 := by
        push_cast; linarith
      calc
        (n : ℝ) * ((2 * k : ℕ) : ℝ) ≤ (n : ℝ) * (4 * Real.log (n : ℝ) ^ 2) := by gcongr
        _ = ((n : ℝ) / 16) * (64 * Real.log (n : ℝ) ^ 2) := by ring
        _ ≤ ((L + 1 : ℕ) : ℝ) * (64 * Real.log (n : ℝ) ^ 2) := by gcongr
    have hratio_ge2 : (2 : ℝ) ≤ (n : ℝ) / (64 * Real.log (n : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hb_ge : (n : ℝ) / (128 * Real.log (n : ℝ) ^ 2) ≤ (b : ℝ) := by
      have hdiv_lt : ((L + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) < (b : ℝ) + 1 := by
        have hnat : L + 1 < (b + 1) * (2 * k) := by
          have hrem := Nat.lt_div_mul_add (a := L + 1) (b := 2 * k) (by omega)
          have hmul : (b + 1) * (2 * k) = b * (2 * k) + 2 * k := by ring
          rw [hmul]
          exact hrem
        have hreal : ((L + 1 : ℕ) : ℝ) < ((b : ℝ) + 1) * ((2 * k : ℕ) : ℝ) := by
          exact_mod_cast hnat
        exact (div_lt_iff₀ h2k_pos).mpr hreal
      have hhalf : (n : ℝ) / (128 * Real.log (n : ℝ) ^ 2) =
          (1 / 2 : ℝ) * ((n : ℝ) / (64 * Real.log (n : ℝ) ^ 2)) := by ring
      linarith
    have hmb_ge :
        (1 / 256 : ℝ) * ((p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ) ^ 2) ≤ ((m * b : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      calc
        (1 / 256 : ℝ) * ((p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ) ^ 2)
            = ((1 / 2 : ℝ) * (n : ℝ) * (p n : ℝ)) * ((n : ℝ) / (128 * Real.log (n : ℝ) ^ 2)) := by
              ring
        _ ≤ (m : ℝ) * (b : ℝ) := mul_le_mul hm_ge hb_ge (by positivity) (by positivity)
    exact hmb_ge.trans (by exact_mod_cast hpack)
  have hupper_ev :
      ∀ᶠ n : ℕ in Filter.atTop,
        (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            (1 / 256 : ℝ) * ((p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ) ^ 2) ≤
              (maxNonIsoColors G : ℝ)} ≤ 1 :=
    Filter.Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_le_one
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hAB tendsto_const_nhds hlower_ev hupper_ev

/-- **Theorem 1.2 (`thm:main_sparse`)**: there exists an absolute constant `C > 0` such that if
`p : ℕ → unitInterval` satisfies `C / n ≤ p n` eventually, then there exist `c > 0` and `K > 0`
such that asymptotically almost surely under `SimpleGraph.binomialRandom (Fin n) (p n)`,
`c * (p n * n ^ 2 / (Real.log n) ^ 2) ≤ maxNonIsoColors G` and
`maxNonIsoColors G ≤ K * (p n * n ^ 2 * Real.log (Real.log n) / Real.log n)`. -/
theorem thm_main_sparse :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ → unitInterval,
      (∀ᶠ n : ℕ in Filter.atTop, C / (n : ℝ) ≤ (p n : ℝ)) →
      ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧
        Filter.Tendsto
          (fun n : ℕ ↦
            (SimpleGraph.binomialRandom (Fin n) (p n)).real
              {G : SimpleGraph (Fin n) |
                c * ((p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ) ^ 2) ≤ (maxNonIsoColors G : ℝ) ∧
                (maxNonIsoColors G : ℝ) ≤
                  K * ((p n : ℝ) * (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ)) /
                    Real.log (n : ℝ))})
          Filter.atTop (nhds 1) := by
  refine ⟨1000, by norm_num, fun p hp ↦ ?_⟩
  obtain ⟨K, hK_pos, hupper⟩ := tendsto_upper_bound_asymptotic_binomialRandom (by norm_num) hp
  refine ⟨1 / 256, by norm_num, K, hK_pos, ?_⟩
  let A : ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n) |
      (1 / 256 : ℝ) * ((p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ) ^ 2) ≤ (maxNonIsoColors G : ℝ)}
  let B : ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n) |
      (maxNonIsoColors G : ℝ) ≤
        K * ((p n : ℝ) * (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))}
  have hAm : ∀ n, MeasurableSet (A n) := fun n ↦ by
    have _ : Countable (SimpleGraph (Fin n)) := by classical exact Finite.to_countable
    exact (Set.to_countable (A n)).measurableSet
  have hBm : ∀ n, MeasurableSet (B n) := fun n ↦ by
    have _ : Countable (SimpleGraph (Fin n)) := by classical exact Finite.to_countable
    exact (Set.to_countable (B n)).measurableSet
  exact tendsto_measureReal_inter_one hAm hBm
    (tendsto_sparse_lower_bound_binomialRandom hp) hupper

/-- **Corollary 1.3 (`cor:kn`)**: for the complete graph `⊤ : SimpleGraph (Fin n)`, there exist
constants `c > 0` and `K > 0` such that eventually as `n → ∞`,
`c * (n ^ 2 / (Real.log n) ^ 2) ≤ maxNonIsoColors (⊤ : SimpleGraph (Fin n))` and
`maxNonIsoColors (⊤ : SimpleGraph (Fin n)) ≤ K * (n ^ 2 * Real.log (Real.log n) / Real.log n)`. -/
theorem cor_completeGraph :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        c * ((n : ℝ) ^ 2 / Real.log (n : ℝ) ^ 2) ≤
          (maxNonIsoColors (⊤ : SimpleGraph (Fin n)) : ℝ) ∧
        (maxNonIsoColors (⊤ : SimpleGraph (Fin n)) : ℝ) ≤
          K * ((n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
  obtain ⟨C, hC_pos, hmain⟩ := thm_main_sparse
  let p : ℕ → unitInterval := fun _ ↦ 1
  have hp : ∀ᶠ n : ℕ in Filter.atTop, C / (n : ℝ) ≤ (p n : ℝ) := by
    rw [Filter.eventually_atTop]
    refine ⟨max 1 (Nat.ceil C), fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hC_le : C ≤ (n : ℝ) :=
      (Nat.le_ceil C).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
    change C / (n : ℝ) ≤ (1 : ℝ)
    exact (div_le_one hn_pos).mpr hC_le
  obtain ⟨c, hc_pos, K, hK_pos, htend⟩ := hmain p hp
  refine ⟨c, hc_pos, K, hK_pos, ?_⟩
  have hpos : ∀ᶠ n : ℕ in Filter.atTop,
      (0 : ℝ) < (SimpleGraph.binomialRandom (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) |
          c * ((p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ) ^ 2) ≤ (maxNonIsoColors G : ℝ) ∧
          (maxNonIsoColors G : ℝ) ≤
            K * ((p n : ℝ) * (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))} :=
    (tendsto_order.mp htend).1 0 zero_lt_one
  filter_upwards [hpos] with n hn
  set E : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) |
      c * ((p n : ℝ) * (n : ℝ) ^ 2 / Real.log (n : ℝ) ^ 2) ≤ (maxNonIsoColors G : ℝ) ∧
      (maxNonIsoColors G : ℝ) ≤
        K * ((p n : ℝ) * (n : ℝ) ^ 2 * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))}
  have hmem : (⊤ : SimpleGraph (Fin n)) ∈ E := by
    by_contra hnot
    have _ : Countable (SimpleGraph (Fin n)) := by classical exact Finite.to_countable
    have hE_meas : MeasurableSet E := (Set.to_countable E).measurableSet
    have hzero : (SimpleGraph.binomialRandom (Fin n) (p n)).real E = 0 := by
      change (SimpleGraph.binomialRandom (Fin n) 1).real E = 0
      rw [SimpleGraph.binomialRandom_one, MeasureTheory.measureReal_def,
        Measure.dirac_apply' (⊤ : SimpleGraph (Fin n)) hE_meas,
        Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
    linarith
  simpa only [E, p, Set.mem_ofPred_eq, Set.Icc.coe_one, one_mul] using hmem

end MainSparse

end Papers.arxiv_2210_02301
