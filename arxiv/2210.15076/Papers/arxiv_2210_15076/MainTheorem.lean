module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Péter Frankl, "Turán graphs with
   bounded matching number", arXiv:2210.15076, https://arxiv.org/abs/2210.15076, DOI:
   https://doi.org/10.1016/j.jctb.2023.12.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15076.BoundaryRegimes
public import Papers.arxiv_2210_15076.ZykovReduction

/-!
# Discrete Convexity of the Barrier Bound and the Alon–Frankl Turán–Matching Theorem

This module formalizes the second half of Section 2 (lines 244–310: Cases 1–4 discrete convexity
analysis), the unconditional Section 2 barrier/component characterizations (`\label{l20}` and
`\label{l21}`), and the main extremal result of Noga Alon and Péter Frankl,
*Turán graphs with bounded matching number* (`arXiv:2210.15076`):

1. **Leading-component cardinality and superset Turán-barrier bound**: when an odd component
   decomposition `(B, A)` of `G - B` satisfies `#B + ∑ i, (#(A i) - 1) / 2 = s` and `#(A i) = 1`
   for all `1 ≤ i.1` on `2 * s + 1 ≤ Fintype.card V` vertices, the leading component `A ⟨0, hm⟩`
   has size `2 * s - 2 * #B + 1`, every vertex outside `B ∪ A ⟨0, hm⟩` has all its neighbors in
   `B`, and every superset `S ⊇ B ∪ A ⟨0, hm⟩` yields
   `#G.edgeFinset ≤ #(turanGraph #S k).edgeFinset + #B * (Fintype.card V - #S)`.
2. **Discrete convexity of the Case 4 barrier bound**: for
   `alonFranklBarrierBound n k s b = #(turanGraph (2 * s - b + 1) k).edgeFinset +
   b * (n - (2 * s - b + 1))`, the integer first difference `f(b + 1) - f(b)` equals
   `n - 2 * s + 2 * b - ((2 * s - b) - (2 * s - b) / k)` and is strictly increasing in `b`,
   forcing `alonFranklBarrierBound n k s b` on `[0, b_max]` to attain its maximum strictly at `0`
   or `b_max`.
3. **Cases 1–4 synthesis, matching saturation, and unconditional `\label{l20}`/`\label{l21}`**:
   combining Cases 2–3 (`2 * s - #B + 1 ≤ s + s / (k - 1)`) with Cases 1 & 4
   (`s + s / (k - 1) < 2 * s - #B + 1`) proves
   `G.edgeSet.ncard ≤ max #(turanGraph (2 * s + 1) k).edgeFinset (alonFranklEdgeCount n k s)` for
   all `2 ≤ k` and `2 * s + 1 ≤ n`, establishes `G.maxMatchingSize = s` for every edge-maximizer,
   and proves unconditionally for every sum-of-squares-maximal `IsTutteBergeOddDecomposition` of an
   edge-maximizer that `#(A i) = 1` for all `1 ≤ i.1` and `G.neighborSet u = G.neighborSet v` for
   all non-adjacent `u, v ∈ B`.
4. **Main extremal theorems and `[Nontrivial]` witnesses**: `IsGreatest` characterizations across
   arbitrary `[Fintype V]` (`2 ≤ k` and `1 ≤ k` for `2 * s + 1 ≤ Fintype.card V`) and across all
   `1 ≤ k` and arbitrary `n, s : ℕ` on `Fin n`, together with `[Nontrivial]` witnesses on `Fin 6`
   and `Fin 4`.

## Main declarations

- **Leading-component cardinality and superset Turán-barrier bound**:
  - `IsOddComponentDecomposition.pos_of_two_mul_add_one_le_card`,
    `IsOddComponentDecomposition.card_zero_eq_of_forall_one`,
    `IsOddComponentDecomposition.card_union_zero_eq_of_forall_one`,
    `IsOddComponentDecomposition.mem_barrier_of_notMem_union_of_adj`,
    `IsOddComponentDecomposition.isIndepSet_compl_union_zero`,
    `IsOddComponentDecomposition.card_edgeFinset_le_turan_add_mul`.
- **Case 4 discrete-convex barrier function $f(b)$**:
  - `alonFranklBarrierBound`, `alonFranklBarrierBound_def`,
    `alonFranklBarrierBound_zero`, `alonFranklBarrierBound_add_one_sub`,
    `alonFranklBarrierBound_add_one_sub_eq`, `alonFranklBarrierBound_sub_lt_sub`,
    `alonFranklBarrierBound_le_max`, `alonFranklBarrierBound_self_eq_of_le`,
    `alonFranklBarrierBound_le_max_turan_alonFrankl`.
- **Cases 1–4 upper bound, matching saturation, and unconditional `\label{l20}`/`\label{l21}`**:
  - `IsOddComponentDecomposition.card_edgeFinset_le_max_of_forall_one`,
    `ncard_edgeSet_le_max_turan_alonFrankl`, `card_edgeFinset_le_max_turan_alonFrankl`,
    `maxMatchingSize_eq_of_ncard_edgeSet_maximal`, `card_component_eq_one_of_max_sum_sq`,
    `exists_max_sum_sq_isTutteBergeOddDecomposition_of_two_le`,
    `neighborSet_eq_of_not_adj_of_max_sum_sq`.
- **Main extremal theorems and witnesses**:
  - `isGreatest_ncard_edgeSet_cliqueNum_le_and_maxMatchingSize_le`,
    `isGreatest_ncard_edgeSet_of_one_le`, `isGreatest_ncard_edgeSet_fin`,
    `alonFranklBarrierBound_witness_dip_fin6`, `isGreatest_ncard_edgeSet_witness_fin6_split`,
    `isGreatest_ncard_edgeSet_witness_fin6_turan`,
    `not_isGreatest_ncard_edgeSet_max_turan_alonFrankl_fin4`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`\label{t11}`, lines 100–107):
  `isGreatest_ncard_edgeSet_cliqueNum_le_and_maxMatchingSize_le`,
  `isGreatest_ncard_edgeSet_of_one_le`, `isGreatest_ncard_edgeSet_fin`.
- Section 2, unconditional `\label{l20}` and `\label{l21}` on `IsTutteBergeOddDecomposition`
  (lines 144–243): `neighborSet_eq_of_not_adj_of_max_sum_sq`,
  `card_component_eq_one_of_max_sum_sq`,
  `exists_max_sum_sq_isTutteBergeOddDecomposition_of_two_le`.
- Section 2, leading component $a_1 = 2s - 2b + 1$ and Cases 1–4 (lines 244–310):
  `IsOddComponentDecomposition.card_zero_eq_of_forall_one`,
  `IsOddComponentDecomposition.card_edgeFinset_le_turan_add_mul`,
  `alonFranklBarrierBound`, `alonFranklBarrierBound_add_one_sub`,
  `alonFranklBarrierBound_sub_lt_sub`, `alonFranklBarrierBound_le_max`,
  `alonFranklBarrierBound_le_max_turan_alonFrankl`,
  `IsOddComponentDecomposition.card_edgeFinset_le_max_of_forall_one` (extending the Case 4 interval
  by one step to $b_{\max} = s + 1 - \lfloor s / (k - 1) \rfloor \le s$ when
  $\lfloor s / (k - 1) \rfloor \ge 1$, and to $b_{\max} = s$ when $\lfloor s / (k - 1) \rfloor = 0$,
  so that $2s - b_{\max} + 1 = s + \lfloor s / (k - 1) \rfloor$).

## Formalization Notes

See `README.md#formalization-notes`:
1. In `\label{t11}` (lines 100–107), $k = 0$ leaves the admissible family empty when
   $n \ge 2s + 1 \ge 1$ (`alonFrankl_errata_empty_at_k_zero`), and at $k = 1, s \ge 1$ no
   $k - 1 = 0$ split classes sum to $s$ (`alonFrankl_errata_no_split_classes_at_k_one`). Theorem
   `isGreatest_ncard_edgeSet_cliqueNum_le_and_maxMatchingSize_le` states the $k \ge 2$ theorem
   directly, while `isGreatest_ncard_edgeSet_of_one_le` and `isGreatest_ncard_edgeSet_fin` cover
   all $k \ge 1$.
-/

public section

namespace Papers.arxiv_2210_15076

open SimpleGraph Finset

/-! ### 1. Leading-Component Cardinality and Superset Turán-Barrier Bound -/

section LeadingComponentAndBarrierBound

variable {V : Type*}

/-- In an odd component decomposition `(B, A)` of `G - B` (`A : Fin m → Finset V`) satisfying
`#B + ∑ i, (#(A i) - 1) / 2 ≤ s` and `2 * s + 1 ≤ Fintype.card V`, the barrier has at most `s`
vertices and there is at least one odd component (`0 < m`). -/
theorem IsOddComponentDecomposition.pos_of_two_mul_add_one_le_card [Fintype V]
    {G : SimpleGraph V} {B : Finset V} {m s : ℕ} {A : Fin m → Finset V}
    (h : IsOddComponentDecomposition G B A) (hs : #B + ∑ i, (#(A i) - 1) / 2 ≤ s)
    (hV : 2 * s + 1 ≤ Fintype.card V) :
    #B ≤ s ∧ 0 < m := by
  have hb : #B ≤ s := by omega
  refine ⟨hb, ?_⟩
  by_contra! hm0
  have hm_eq : m = 0 := Nat.le_zero.mp hm0
  subst hm_eq
  have hcard := h.card_add_sum_card
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hcard
  omega

/-- If `IsOddComponentDecomposition G B A` satisfies `#B + ∑ i, (#(A i) - 1) / 2 = s` and
`#(A i) = 1` for every `i : Fin m` with `1 ≤ i.1`, then the leading odd component `A ⟨0, hm⟩` has
cardinality `2 * s - 2 * #B + 1`. -/
theorem IsOddComponentDecomposition.card_zero_eq_of_forall_one
    {G : SimpleGraph V} {B : Finset V} {m s : ℕ} {A : Fin m → Finset V}
    (h : IsOddComponentDecomposition G B A) (hm : 0 < m)
    (hs : #B + ∑ i, (#(A i) - 1) / 2 = s) (hones : ∀ i : Fin m, 1 ≤ i.1 → #(A i) = 1) :
    #(A ⟨0, hm⟩) = 2 * s - 2 * #B + 1 := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hsum : ∑ i, (#(A i) - 1) / 2 = (#(A i₀) - 1) / 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have htail : ∑ i ∈ Finset.univ.erase i₀, (#(A i) - 1) / 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hi1 : 1 ≤ i.1 := by
        have hval : i.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        omega
      rw [hones i hi1]
      omega
    omega
  rw [hsum] at hs
  obtain ⟨q, hq⟩ := (isOddComponentDecomposition_iff.mp h).2.2.2.2.2 i₀
  change #(A i₀) = 2 * s - 2 * #B + 1
  omega

/-- Under the hypotheses of `IsOddComponentDecomposition.card_zero_eq_of_forall_one`, the union
`B ∪ A ⟨0, hm⟩` has cardinality `2 * s - #B + 1`. -/
theorem IsOddComponentDecomposition.card_union_zero_eq_of_forall_one [DecidableEq V]
    {G : SimpleGraph V} {B : Finset V} {m s : ℕ} {A : Fin m → Finset V}
    (h : IsOddComponentDecomposition G B A) (hm : 0 < m)
    (hs : #B + ∑ i, (#(A i) - 1) / 2 = s) (hones : ∀ i : Fin m, 1 ≤ i.1 → #(A i) = 1) :
    #(B ∪ A ⟨0, hm⟩) = 2 * s - #B + 1 := by
  have hdisj : Disjoint B (A ⟨0, hm⟩) := (isOddComponentDecomposition_iff.mp h).1 ⟨0, hm⟩
  have hb : #B ≤ s := by omega
  rw [Finset.card_union_of_disjoint hdisj, h.card_zero_eq_of_forall_one hm hs hones]
  omega

/-- When every non-leading odd component `A i` (`1 ≤ i.1`) is a singleton, any vertex
`v ∉ B ∪ A ⟨0, hm⟩` has all of its `G`-neighbors inside `B`. -/
theorem IsOddComponentDecomposition.mem_barrier_of_notMem_union_of_adj [DecidableEq V]
    {G : SimpleGraph V} {B : Finset V} {m : ℕ} {A : Fin m → Finset V}
    (h : IsOddComponentDecomposition G B A) (hm : 0 < m)
    (hones : ∀ i : Fin m, 1 ≤ i.1 → #(A i) = 1)
    {v w : V} (hv : v ∉ B ∪ A ⟨0, hm⟩) (hadj : G.Adj v w) :
    w ∈ B := by
  obtain ⟨_, _, hcov, _, hno, _⟩ := isOddComponentDecomposition_iff.mp h
  have hvB : v ∉ B := fun hv_in ↦ hv (Finset.mem_union_left _ hv_in)
  have hvA₀ : v ∉ A ⟨0, hm⟩ := fun hv_in ↦ hv (Finset.mem_union_right _ hv_in)
  obtain ⟨i, hvi⟩ := (hcov v).resolve_left hvB
  have hi1 : 1 ≤ i.1 := by
    have hne : i.1 ≠ 0 := fun h0 ↦ hvA₀ ((Fin.ext h0 : i = ⟨0, hm⟩) ▸ hvi)
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hones i hi1)
  by_contra hwB
  obtain ⟨j, hwj⟩ := (hcov w).resolve_left hwB
  by_cases hij : i = j
  · subst hij
    rw [ha, Finset.mem_singleton] at hvi hwj
    exact G.ne_of_adj hadj (hvi.trans hwj.symm)
  · exact hno hij hvi hwj hadj

/-- When every non-leading odd component `A i` (`1 ≤ i.1`) is a singleton, the complement
`((B ∪ A ⟨0, hm⟩ : Finset V) : Set V)ᶜ` is an independent set in `G` and has no edges to
`A ⟨0, hm⟩`. -/
theorem IsOddComponentDecomposition.isIndepSet_compl_union_zero [DecidableEq V]
    {G : SimpleGraph V} {B : Finset V} {m : ℕ} {A : Fin m → Finset V}
    (h : IsOddComponentDecomposition G B A) (hm : 0 < m)
    (hones : ∀ i : Fin m, 1 ≤ i.1 → #(A i) = 1) :
    G.IsIndepSet ((B ∪ A ⟨0, hm⟩ : Finset V) : Set V)ᶜ ∧
      ∀ ⦃u : V⦄, u ∈ A ⟨0, hm⟩ → ∀ ⦃v : V⦄, v ∉ B ∪ A ⟨0, hm⟩ → ¬ G.Adj u v := by
  refine ⟨fun u hu v hv _ hadj ↦ hv (Finset.mem_union_left _
    (h.mem_barrier_of_notMem_union_of_adj hm hones hu hadj)), fun u hu v hv hadj ↦ ?_⟩
  have hdisj : Disjoint B (A ⟨0, hm⟩) := (isOddComponentDecomposition_iff.mp h).1 ⟨0, hm⟩
  exact Finset.disjoint_left.mp hdisj
    (h.mem_barrier_of_notMem_union_of_adj hm hones hv hadj.symm) hu

/-- **Superset Turán-Barrier Edge Bound**: if `IsOddComponentDecomposition G B A` has `#(A i) = 1`
for all `1 ≤ i.1`, `G.cliqueNum ≤ k`, and `S : Finset V` contains `B ∪ A ⟨0, hm⟩`, then
`#G.edgeFinset ≤ #(turanGraph #S k).edgeFinset + #B * (Fintype.card V - #S)`. -/
theorem IsOddComponentDecomposition.card_edgeFinset_le_turan_add_mul [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {B S : Finset V} {m k : ℕ}
    {A : Fin m → Finset V} (h : IsOddComponentDecomposition G B A) (hm : 0 < m)
    (hones : ∀ i : Fin m, 1 ≤ i.1 → #(A i) = 1) (hω : G.cliqueNum ≤ k)
    (hS : B ∪ A ⟨0, hm⟩ ⊆ S) :
    #G.edgeFinset ≤ #(turanGraph #S k).edgeFinset + #B * (Fintype.card V - #S) := by
  let R : Finset V := Finset.univ \ S
  let emb : Sym2 (S : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hcov : G.edgeFinset ⊆
      (G.induce (S : Set V)).edgeFinset.map emb ∪ (B ×ˢ R).image (fun p ↦ s(p.1, p.2)) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
    · refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨s(⟨u, huS⟩, ⟨v, hvS⟩), ?_, rfl⟩)
      exact (G.induce (S : Set V)).mem_edgeFinset.mpr huv
    · have hvNot : v ∉ B ∪ A ⟨0, hm⟩ := fun hv_in ↦ hvS (hS hv_in)
      have huB : u ∈ B := h.mem_barrier_of_notMem_union_of_adj hm hones hvNot huv.symm
      have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨huB, hvR⟩, rfl⟩)
    · have huNot : u ∉ B ∪ A ⟨0, hm⟩ := fun hu_in ↦ huS (hS hu_in)
      have hvB : v ∈ B := h.mem_barrier_of_notMem_union_of_adj hm hones huNot huv
      have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huS⟩
      rw [Sym2.eq_swap]
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(v, u), Finset.mem_product.mpr ⟨hvB, huR⟩, rfl⟩)
    · have huNot : u ∉ B ∪ A ⟨0, hm⟩ := fun hu_in ↦ huS (hS hu_in)
      have hvB : v ∈ B := h.mem_barrier_of_notMem_union_of_adj hm hones huNot huv
      exact (hvS (hS (Finset.mem_union_left _ hvB))).elim
  have hωS : (G.induce (S : Set V)).cliqueNum ≤ k := by
    rw [cliqueNum_le_iff_cliqueFree_succ]
    have hcf : G.CliqueFree (k + 1) := cliqueNum_le_iff_cliqueFree_succ.mp hω
    intro K hK
    let embV : (S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    refine hcf (K.map embV) ⟨fun x hx y hy hxy ↦ ?_, by rw [Finset.card_map, hK.card_eq]⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact hK.isClique ha hb fun hab ↦ hxy (congrArg embV hab)
  have hcardS : Fintype.card (S : Set V) = #S := Fintype.card_coe S
  have hind_le : #(G.induce (S : Set V)).edgeFinset ≤ #(turanGraph #S k).edgeFinset :=
    hcardS ▸ card_edgeFinset_le_turanGraph_of_cliqueNum_le hωS
  have hR_card : #R = Fintype.card V - #S := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ]
  have hcross_le : #((B ×ˢ R).image fun p ↦ s(p.1, p.2)) ≤ #B * (Fintype.card V - #S) := by
    calc
      #((B ×ˢ R).image fun p ↦ s(p.1, p.2)) ≤ #(B ×ˢ R) := Finset.card_image_le
      _ = #B * #R := Finset.card_product B R
      _ = #B * (Fintype.card V - #S) := by rw [hR_card]
  calc
    #G.edgeFinset
        ≤ #((G.induce (S : Set V)).edgeFinset.map emb ∪
            (B ×ˢ R).image fun p ↦ s(p.1, p.2)) := Finset.card_le_card hcov
    _ ≤ #((G.induce (S : Set V)).edgeFinset.map emb) +
          #((B ×ˢ R).image fun p ↦ s(p.1, p.2)) := Finset.card_union_le _ _
    _ = #(G.induce (S : Set V)).edgeFinset +
          #((B ×ˢ R).image fun p ↦ s(p.1, p.2)) := by rw [Finset.card_map]
    _ ≤ #(turanGraph #S k).edgeFinset + #B * (Fintype.card V - #S) :=
          Nat.add_le_add hind_le hcross_le

end LeadingComponentAndBarrierBound

/-! ### 2. Case 4 Discrete-Convex Barrier Function $f(b)$ -/

section BarrierConvexity

/-- The Case 4 Turán-barrier edge bound
$f(b) = t(2s - b + 1, k) + b(n - (2s - b + 1))$ bounding the edge count of an $n$-vertex graph
with `cliqueNum ≤ k` whose barrier of size `b` and leading odd component span `2 * s - b + 1`
vertices. -/
@[expose]
def alonFranklBarrierBound (n k s b : ℕ) : ℕ :=
  #(turanGraph (2 * s - b + 1) k).edgeFinset + b * (n - (2 * s - b + 1))

/-- Definitional unfolding of `alonFranklBarrierBound`. -/
theorem alonFranklBarrierBound_def (n k s b : ℕ) :
    alonFranklBarrierBound n k s b =
      #(turanGraph (2 * s - b + 1) k).edgeFinset + b * (n - (2 * s - b + 1)) :=
  rfl

@[simp, grind =]
theorem alonFranklBarrierBound_zero (n k s : ℕ) :
    alonFranklBarrierBound n k s 0 = #(turanGraph (2 * s + 1) k).edgeFinset := by
  simp [alonFranklBarrierBound_def]

/-- Exact integer first-difference identity for `alonFranklBarrierBound`: when `b + 1 ≤ 2 * s` and
`2 * s + 1 ≤ n`, `f(b + 1) - f(b) = n - 2 * s + 2 * b - (t(2 * s - b + 1, k) - t(2 * s - b, k))`.
-/
theorem alonFranklBarrierBound_add_one_sub {n k s b : ℕ} (hb : b + 1 ≤ 2 * s)
    (hn : 2 * s + 1 ≤ n) :
    (alonFranklBarrierBound n k s (b + 1) : ℤ) - alonFranklBarrierBound n k s b =
      (n : ℤ) - 2 * s + 2 * b -
        ((#(turanGraph (2 * s - b + 1) k).edgeFinset : ℤ) -
          #(turanGraph (2 * s - b) k).edgeFinset) := by
  rw [alonFranklBarrierBound_def, alonFranklBarrierBound_def,
    show 2 * s - (b + 1) + 1 = 2 * s - b by omega]
  have hn₁ : 2 * s - b ≤ n := by omega
  have hn₂ : 2 * s - b + 1 ≤ n := by omega
  have hsb : b ≤ 2 * s := by omega
  push_cast [hn₁, hn₂, hsb]
  ring

/-- Simplified integer first-difference identity for `alonFranklBarrierBound`: for `1 ≤ k`,
`b + 1 ≤ 2 * s`, and `2 * s + 1 ≤ n`, the Turán step difference equals
`(2 * s - b) - (2 * s - b) / k`. -/
theorem alonFranklBarrierBound_add_one_sub_eq {n k s b : ℕ} (hk : 1 ≤ k) (hb : b + 1 ≤ 2 * s)
    (hn : 2 * s + 1 ≤ n) :
    (alonFranklBarrierBound n k s (b + 1) : ℤ) - alonFranklBarrierBound n k s b =
      (n : ℤ) - 2 * s + 2 * b - (((2 * s - b) - (2 * s - b) / k : ℕ) : ℤ) := by
  rw [alonFranklBarrierBound_add_one_sub hb hn,
    card_edgeFinset_turanGraph_succ_eq_add hk (2 * s - b)]
  push_cast
  ring

/-- **Strict Discrete Convexity of `alonFranklBarrierBound`**: for `1 ≤ k`, `b + 1 ≤ s`, and
`2 * s + 1 ≤ n`, the integer first differences `f(b + 1) - f(b)` strictly increase with `b`. -/
theorem alonFranklBarrierBound_sub_lt_sub {n k s b : ℕ} (hk : 1 ≤ k) (hb : b + 1 ≤ s)
    (hn : 2 * s + 1 ≤ n) :
    (alonFranklBarrierBound n k s (b + 1) : ℤ) - alonFranklBarrierBound n k s b <
      (alonFranklBarrierBound n k s (b + 2) : ℤ) - alonFranklBarrierBound n k s (b + 1) := by
  rw [alonFranklBarrierBound_add_one_sub_eq hk (by omega) hn,
    alonFranklBarrierBound_add_one_sub_eq hk (by omega) hn]
  set m := 2 * s - (b + 1)
  have hm_succ : 2 * s - b = m + 1 := by omega
  rw [hm_succ]
  have hdiv_le : (m + 1) / k ≤ m / k + 1 := by
    rw [← Nat.add_div_right m hk]
    exact Nat.div_le_div_right (by omega)
  have hm_div : m / k ≤ m := Nat.div_le_self m k
  have hm1_div : (m + 1) / k ≤ m + 1 := Nat.div_le_self (m + 1) k
  omega

private lemma lt_max_endpoints_of_convex_int {g : ℕ → ℤ} {M : ℕ}
    (hconv : ∀ j, j + 2 ≤ M → g (j + 1) - g j < g (j + 2) - g (j + 1))
    {b : ℕ} (hb0 : 0 < b) (hbM : b < M) :
    g b < max (g 0) (g M) := by
  have hlt_zero_of_neg : ∀ r, r + 1 ≤ M → g (r + 1) - g r < 0 → g (r + 1) < g 0 := by
    intro r
    induction r with
    | zero => intro _ hneg; omega
    | succ r ihr =>
      intro hrM hneg
      have hprev : g (r + 1) - g r < g (r + 1 + 1) - g (r + 1) := hconv r hrM
      have hlt0 := ihr (by omega) (by omega)
      omega
  have hlt_step_of_pos : ∀ d t, t + 1 + d ≤ M → 0 < g (t + 1) - g t → g t < g (t + 1 + d) := by
    intro d
    induction d with
    | zero => intro t _ hpos; rw [Nat.add_zero]; omega
    | succ d ihd =>
      intro t htM hpos
      have hnext : g (t + 1) - g t < g (t + 1 + 1) - g (t + 1) := hconv t (by omega)
      have hih := ihd (t + 1) (by omega) (by omega)
      rw [show t + 1 + (d + 1) = t + 1 + 1 + d by omega]
      omega
  obtain ⟨r, rfl⟩ : ∃ r, b = r + 1 := ⟨b - 1, by omega⟩
  by_cases hneg : g (r + 1) - g r < 0
  · exact (hlt_zero_of_neg r (by omega) hneg).trans_le (le_max_left _ _)
  · have hpos_next : 0 < g (r + 2) - g (r + 1) := by
      have hc := hconv r (by omega)
      omega
    have hltM := hlt_step_of_pos (M - (r + 2)) (r + 1) (by omega) hpos_next
    rw [show r + 1 + 1 + (M - (r + 2)) = M by omega] at hltM
    exact hltM.trans_le (le_max_right _ _)

private lemma le_max_endpoints_of_convex_int {g : ℕ → ℤ} {M : ℕ}
    (hconv : ∀ j, j + 2 ≤ M → g (j + 1) - g j < g (j + 2) - g (j + 1))
    (b : ℕ) (hb : b ≤ M) :
    g b ≤ max (g 0) (g M) := by
  rcases eq_or_lt_of_le (Nat.zero_le b) with rfl | hb0
  · exact le_max_left _ _
  · rcases eq_or_lt_of_le hb with rfl | hbM
    · exact le_max_right _ _
    · exact (lt_max_endpoints_of_convex_int hconv hb0 hbM).le

/-- **Endpoint Maximum Principle for `alonFranklBarrierBound`**: for `1 ≤ k`, `2 * s + 1 ≤ n`, and
`b ≤ b_max` with `b_max ≤ s`, `alonFranklBarrierBound n k s b` is bounded by the maximum of its
endpoint values at `0` and `b_max`. -/
theorem alonFranklBarrierBound_le_max {n k s b b_max : ℕ} (hk : 1 ≤ k) (hn : 2 * s + 1 ≤ n)
    (hb : b ≤ b_max) (hmax : b_max ≤ s) :
    alonFranklBarrierBound n k s b ≤
      max (alonFranklBarrierBound n k s 0) (alonFranklBarrierBound n k s b_max) := by
  have hint := le_max_endpoints_of_convex_int (g := fun j ↦ (alonFranklBarrierBound n k s j : ℤ))
    (M := b_max) (fun j hj ↦ alonFranklBarrierBound_sub_lt_sub hk (by omega) hn) b hb
  exact_mod_cast hint

private lemma alonFranklBarrierBound_lt_max_of_lt {n k s b b_max : ℕ} (hk : 1 ≤ k)
    (hn : 2 * s + 1 ≤ n) (hb0 : 0 < b) (hb : b < b_max) (hmax : b_max ≤ s) :
    alonFranklBarrierBound n k s b <
      max (alonFranklBarrierBound n k s 0) (alonFranklBarrierBound n k s b_max) := by
  have hint := lt_max_endpoints_of_convex_int (g := fun j ↦ (alonFranklBarrierBound n k s j : ℤ))
    (M := b_max) (fun j hj ↦ alonFranklBarrierBound_sub_lt_sub hk (by omega) hn) hb0 hb
  exact_mod_cast hint

/-- When `2 ≤ k`, `s ≤ k - 1`, and `s + 1 ≤ n`, evaluating `alonFranklBarrierBound n k s` at
`b = s` gives `alonFranklEdgeCount n k s` with equality. -/
theorem alonFranklBarrierBound_self_eq_of_le {n k s : ℕ} (hk : 2 ≤ k) (hsk : s ≤ k - 1)
    (hsn : s + 1 ≤ n) :
    alonFranklBarrierBound n k s s = alonFranklEdgeCount n k s := by
  have ht_eq : turanGraph s k = turanGraph s (k - 1) := by
    ext u v
    simp only [turanGraph_adj]
    rw [Nat.mod_eq_of_lt (show u.1 < k by omega), Nat.mod_eq_of_lt (show v.1 < k by omega),
      Nat.mod_eq_of_lt (show u.1 < k - 1 by omega), Nat.mod_eq_of_lt (show v.1 < k - 1 by omega)]
  have ht_card : #(turanGraph s k).edgeFinset = #(turanGraph s (k - 1)).edgeFinset := by
    congr 1; ext e; simp [ht_eq]
  have ht_succ : #(turanGraph (s + 1) k).edgeFinset =
      #(turanGraph s (k - 1)).edgeFinset + s := by
    rw [card_edgeFinset_turanGraph_succ_eq_add (by omega) s, ht_card,
      Nat.div_eq_zero_iff.mpr (Or.inr (show s < k by omega)), Nat.sub_zero]
  rw [alonFranklBarrierBound_def, show 2 * s - s + 1 = s + 1 by omega, ht_succ,
    alonFranklEdgeCount_eq_turan_add hk (by omega)]
  have hmul : s + s * (n - (s + 1)) = s * (n - s) := by
    have hsplit : n - s = 1 + (n - (s + 1)) := by omega
    rw [hsplit, Nat.mul_add, Nat.mul_one]
  omega

/-- **Case 4 Endpoint Bound**: when `2 ≤ k`, `2 * s + 1 ≤ n`, `b ≤ s`, and
`s + s / (k - 1) < 2 * s - b + 1`, `alonFranklBarrierBound n k s b` is at most
`max #(turanGraph (2 * s + 1) k).edgeFinset (alonFranklEdgeCount n k s)`. -/
theorem alonFranklBarrierBound_le_max_turan_alonFrankl {n k s b : ℕ} (hk : 2 ≤ k)
    (hn : 2 * s + 1 ≤ n) (hb : b ≤ s) (hgt : s + s / (k - 1) < 2 * s - b + 1) :
    alonFranklBarrierBound n k s b ≤
      max #(turanGraph (2 * s + 1) k).edgeFinset (alonFranklEdgeCount n k s) := by
  by_cases hq0 : s / (k - 1) = 0
  · have hsk : s < k - 1 := (Nat.div_eq_zero_iff.mp hq0).resolve_left (by omega)
    have hle := alonFranklBarrierBound_le_max (k := k) (by omega) hn hb le_rfl
    rwa [alonFranklBarrierBound_zero,
      alonFranklBarrierBound_self_eq_of_le hk hsk.le (by omega)] at hle
  · have hq1 : 1 ≤ s / (k - 1) := Nat.pos_of_ne_zero hq0
    have hq_le : s / (k - 1) ≤ s := Nat.div_le_self s (k - 1)
    let b_max : ℕ := s + 1 - s / (k - 1)
    have hb_le : b ≤ b_max := by omega
    have hbmax_le : b_max ≤ s := by omega
    have hle := alonFranklBarrierBound_le_max (k := k) (by omega) hn hb_le hbmax_le
    rw [alonFranklBarrierBound_zero] at hle
    have hend : alonFranklBarrierBound n k s b_max ≤ alonFranklEdgeCount n k s := by
      rw [alonFranklBarrierBound_def,
        show 2 * s - b_max + 1 = s + s / (k - 1) by omega,
        alonFranklEdgeCount_eq_turan_add_sub hk (by omega),
        show n - s - s / (k - 1) = n - (s + s / (k - 1)) by omega]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hbmax_le) _
    exact hle.trans (max_le_max le_rfl hend)

private lemma alonFranklBarrierBound_lt_max_turan_alonFrankl {n k s b : ℕ} (hk : 2 ≤ k)
    (hn : 2 * s + 1 ≤ n) (hb0 : 0 < b) (hbs : b < s) (hgt : s + s / (k - 1) < 2 * s - b + 1) :
    alonFranklBarrierBound n k s b <
      max #(turanGraph (2 * s + 1) k).edgeFinset (alonFranklEdgeCount n k s) := by
  by_cases hq0 : s / (k - 1) = 0
  · have hsk : s < k - 1 := (Nat.div_eq_zero_iff.mp hq0).resolve_left (by omega)
    have hlt := alonFranklBarrierBound_lt_max_of_lt (k := k) (by omega) hn hb0 hbs le_rfl
    rwa [alonFranklBarrierBound_zero,
      alonFranklBarrierBound_self_eq_of_le hk hsk.le (by omega)] at hlt
  · have hq1 : 1 ≤ s / (k - 1) := Nat.pos_of_ne_zero hq0
    have hq_le : s / (k - 1) ≤ s := Nat.div_le_self s (k - 1)
    let b_max : ℕ := s + 1 - s / (k - 1)
    have hb_lt : b < b_max := by omega
    have hbmax_le : b_max ≤ s := by omega
    have hlt := alonFranklBarrierBound_lt_max_of_lt (k := k) (by omega) hn hb0 hb_lt hbmax_le
    rw [alonFranklBarrierBound_zero] at hlt
    have hend : alonFranklBarrierBound n k s b_max ≤ alonFranklEdgeCount n k s := by
      rw [alonFranklBarrierBound_def,
        show 2 * s - b_max + 1 = s + s / (k - 1) by omega,
        alonFranklEdgeCount_eq_turan_add_sub hk (by omega),
        show n - s - s / (k - 1) = n - (s + s / (k - 1)) by omega]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hbmax_le) _
    exact hlt.trans_le (max_le_max le_rfl hend)

end BarrierConvexity

/-! ### 3. Cases 1–4 Upper Bound, Matching Saturation, and Unconditional Section 2 Lemmas -/

section CasesOneToFourAndSaturation

variable {V : Type*}

/-- **Cases 1–4 Edge Bound for Reduced Odd Decompositions**: if `2 ≤ k`, `G.cliqueNum ≤ k`,
`IsOddComponentDecomposition G B A` satisfies `#B + ∑ i, (#(A i) - 1) / 2 = s` and `#(A i) = 1` for
all `1 ≤ i.1`, and `2 * s + 1 ≤ Fintype.card V`, then
`#G.edgeFinset ≤ max #(turanGraph (2 * s + 1) k).edgeFinset
(alonFranklEdgeCount (Fintype.card V) k s)`. -/
theorem IsOddComponentDecomposition.card_edgeFinset_le_max_of_forall_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V} {m k s : ℕ} {A : Fin m → Finset V}
    (hk : 2 ≤ k) (hω : G.cliqueNum ≤ k) (h : IsOddComponentDecomposition G B A)
    (hs : #B + ∑ i, (#(A i) - 1) / 2 = s) (hones : ∀ i : Fin m, 1 ≤ i.1 → #(A i) = 1)
    (hV : 2 * s + 1 ≤ Fintype.card V) :
    #G.edgeFinset ≤
      max #(turanGraph (2 * s + 1) k).edgeFinset (alonFranklEdgeCount (Fintype.card V) k s) := by
  classical
  set n : ℕ := Fintype.card V
  obtain ⟨hb, hm⟩ := h.pos_of_two_mul_add_one_le_card hs.le hV
  let U : Finset V := B ∪ A ⟨0, hm⟩
  have hU_card : #U = 2 * s - #B + 1 := h.card_union_zero_eq_of_forall_one hm hs hones
  have hq_le : s / (k - 1) ≤ s := Nat.div_le_self s (k - 1)
  by_cases hcase : 2 * s - #B + 1 ≤ s + s / (k - 1)
  · have hrem : s + s / (k - 1) - #U ≤ #(Finset.univ \ U) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ U), Finset.card_univ]
      change s + s / (k - 1) - #U ≤ n - #U
      omega
    obtain ⟨Z, hZU, hZ_card⟩ := Finset.exists_subset_card_eq hrem
    let S : Finset V := U ∪ Z
    have hdisjUZ : Disjoint U Z :=
      Finset.disjoint_right.mpr fun z hz ↦ (Finset.mem_sdiff.mp (hZU hz)).2
    have hS_card : #S = s + s / (k - 1) := by
      rw [Finset.card_union_of_disjoint hdisjUZ, hZ_card, hU_card]
      omega
    have hbound := h.card_edgeFinset_le_turan_add_mul (S := S) hm hones hω Finset.subset_union_left
    change #G.edgeFinset ≤ #(turanGraph #S k).edgeFinset + #B * (n - #S) at hbound
    rw [hS_card] at hbound
    have hg : #(turanGraph (s + s / (k - 1)) k).edgeFinset + #B * (n - (s + s / (k - 1))) ≤
        alonFranklEdgeCount n k s := by
      rw [alonFranklEdgeCount_eq_turan_add_sub hk (by omega),
        show n - s - s / (k - 1) = n - (s + s / (k - 1)) by omega]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _
    exact (hbound.trans hg).trans (le_max_right _ _)
  · have hgt : s + s / (k - 1) < 2 * s - #B + 1 := Nat.lt_of_not_ge hcase
    have hbound := h.card_edgeFinset_le_turan_add_mul hm hones hω (Subset.refl U)
    change #G.edgeFinset ≤ #(turanGraph #U k).edgeFinset + #B * (n - #U) at hbound
    rw [hU_card, ← alonFranklBarrierBound_def] at hbound
    exact hbound.trans (alonFranklBarrierBound_le_max_turan_alonFrankl hk hV hb hgt)

private lemma max_turan_alonFrankl_mono {n k s₁ s₂ : ℕ} (hk : 2 ≤ k) (hs : s₁ ≤ s₂)
    (hn : 2 * s₂ + 1 ≤ n) :
    max #(turanGraph (2 * s₁ + 1) k).edgeFinset (alonFranklEdgeCount n k s₁) ≤
      max #(turanGraph (2 * s₂ + 1) k).edgeFinset (alonFranklEdgeCount n k s₂) := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · exact le_rfl
  · exact max_le_max (card_edgeFinset_turanGraph_odd_lt hk hlt).le
      (alonFranklEdgeCount_lt_of_lt hk hlt hn).le

/-- **Universal Alon–Frankl Upper Bound (`ncard` form)**: for `2 ≤ k` and
`2 * s + 1 ≤ Fintype.card V`, every graph `G` on `V` with `G.cliqueNum ≤ k` and
`G.maxMatchingSize ≤ s` has at most
`max #(turanGraph (2 * s + 1) k).edgeFinset (alonFranklEdgeCount (Fintype.card V) k s)` edges. -/
theorem ncard_edgeSet_le_max_turan_alonFrankl [Fintype V] {G : SimpleGraph V} {k s : ℕ}
    (hk : 2 ≤ k) (hV : 2 * s + 1 ≤ Fintype.card V) (hω : G.cliqueNum ≤ k)
    (hν : G.maxMatchingSize ≤ s) :
    G.edgeSet.ncard ≤
      max #(turanGraph (2 * s + 1) k).edgeFinset (alonFranklEdgeCount (Fintype.card V) k s) := by
  classical
  obtain ⟨Gₘ, B, m, A, hGₘ_ω, _, hmax_edge, hdecomp, _, hs_le, hones⟩ :=
    exists_max_sum_sq_odd_decomp (V := V) (by omega : 1 ≤ k) s
  set s' : ℕ := #B + ∑ i, (#(A i) - 1) / 2
  have hGₘ_bound : Gₘ.edgeSet.ncard ≤
      max #(turanGraph (2 * s' + 1) k).edgeFinset
        (alonFranklEdgeCount (Fintype.card V) k s') := by
    rw [ncard_edgeSet_eq_card_edgeFinset Gₘ]
    exact hdecomp.card_edgeFinset_le_max_of_forall_one hk hGₘ_ω rfl hones (by omega)
  exact (hmax_edge G hω hν).trans (hGₘ_bound.trans (max_turan_alonFrankl_mono hk hs_le hV))

/-- **Universal Alon–Frankl Upper Bound (`edgeFinset` form)**: decidable-adjacency version of
`ncard_edgeSet_le_max_turan_alonFrankl`. -/
theorem card_edgeFinset_le_max_turan_alonFrankl [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k s : ℕ} (hk : 2 ≤ k) (hV : 2 * s + 1 ≤ Fintype.card V)
    (hω : G.cliqueNum ≤ k) (hν : G.maxMatchingSize ≤ s) :
    #G.edgeFinset ≤
      max #(turanGraph (2 * s + 1) k).edgeFinset (alonFranklEdgeCount (Fintype.card V) k s) := by
  rw [← ncard_edgeSet_eq_card_edgeFinset G]
  exact ncard_edgeSet_le_max_turan_alonFrankl hk hV hω hν

private lemma exists_admissible_ncard_edgeSet_eq_max [Fintype V] {k s : ℕ} (hk : 1 ≤ k)
    (hV : 2 * s + 1 ≤ Fintype.card V) :
    ∃ G₀ : SimpleGraph V,
      (G₀.cliqueNum ≤ k ∧ G₀.maxMatchingSize ≤ s) ∧
        G₀.edgeSet.ncard = max #(turanGraph (2 * s + 1) k).edgeFinset
          (alonFranklEdgeCount (Fintype.card V) k s) := by
  classical
  set n : ℕ := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  rcases max_choice #(turanGraph (2 * s + 1) k).edgeFinset (alonFranklEdgeCount n k s) with
    hmax | hmax
  · let G₁ : SimpleGraph V := (turanPlusIsolatesGraph n k s).map e.symm.toEmbedding
    let φ₁ : turanPlusIsolatesGraph n k s ≃g G₁ := Iso.map e.symm (turanPlusIsolatesGraph n k s)
    refine ⟨G₁, ⟨?_, ?_⟩, ?_⟩
    · rw [cliqueNum_le_iff_cliqueFree_succ]
      exact (cliqueFree_turanPlusIsolatesGraph n s hk).comap φ₁.symm.isContained
    · rw [← maxMatchingSize_congr φ₁]
      exact maxMatchingSize_turanPlusIsolatesGraph_le n k s
    · rw [hmax, ncard_edgeSet_eq_card_edgeFinset G₁, ← φ₁.card_edgeFinset_eq,
        card_edgeFinset_turanPlusIsolatesGraph k hV]
  · let G₂ : SimpleGraph V := (alonFranklGraph n k s).map e.symm.toEmbedding
    let φ₂ : alonFranklGraph n k s ≃g G₂ := Iso.map e.symm (alonFranklGraph n k s)
    refine ⟨G₂, ⟨?_, ?_⟩, ?_⟩
    · rw [cliqueNum_le_iff_cliqueFree_succ]
      exact (cliqueFree_alonFranklGraph n s hk).comap φ₂.symm.isContained
    · rw [← maxMatchingSize_congr φ₂]
      exact maxMatchingSize_alonFranklGraph_le n k s
    · rw [hmax, ncard_edgeSet_eq_card_edgeFinset G₂, ← φ₂.card_edgeFinset_eq,
        ← alonFranklEdgeCount_def]

/-- **Exact Matching Saturation for Edge-Maximizers**: for `2 ≤ k` and `2 * s + 1 ≤ Fintype.card V`,
every edge-maximal graph `G` in `{H : SimpleGraph V | H.cliqueNum ≤ k ∧ H.maxMatchingSize ≤ s}`
satisfies `G.maxMatchingSize = s`. -/
theorem maxMatchingSize_eq_of_ncard_edgeSet_maximal [Fintype V] {G : SimpleGraph V} {k s : ℕ}
    (hk : 2 ≤ k) (hV : 2 * s + 1 ≤ Fintype.card V) (hω : G.cliqueNum ≤ k)
    (hν : G.maxMatchingSize ≤ s)
    (hmax : ∀ H : SimpleGraph V, H.cliqueNum ≤ k → H.maxMatchingSize ≤ s →
      H.edgeSet.ncard ≤ G.edgeSet.ncard) :
    G.maxMatchingSize = s := by
  by_contra hne
  have hlt : G.maxMatchingSize < s := lt_of_le_of_ne hν hne
  obtain ⟨G₀, ⟨hG₀_ω, hG₀_ν⟩, hG₀_edges⟩ :=
    exists_admissible_ncard_edgeSet_eq_max (V := V) (s := s) (by omega : 1 ≤ k) hV
  have hub := ncard_edgeSet_le_max_turan_alonFrankl hk (s := G.maxMatchingSize) (by omega) hω le_rfl
  have hstrict :
      max #(turanGraph (2 * G.maxMatchingSize + 1) k).edgeFinset
          (alonFranklEdgeCount (Fintype.card V) k G.maxMatchingSize) <
        max #(turanGraph (2 * s + 1) k).edgeFinset
          (alonFranklEdgeCount (Fintype.card V) k s) := by
    have ht := card_edgeFinset_turanGraph_odd_lt hk hlt
    have hg := alonFranklEdgeCount_lt_of_lt hk hlt hV
    exact max_lt (ht.trans_le (le_max_left _ _)) (hg.trans_le (le_max_right _ _))
  have hge : max #(turanGraph (2 * s + 1) k).edgeFinset
      (alonFranklEdgeCount (Fintype.card V) k s) ≤ G.edgeSet.ncard :=
    hG₀_edges ▸ hmax G₀ hG₀_ω hG₀_ν
  omega

/-- **Unconditional Singleton Reduction for Tutte–Berge Odd Decompositions**: when
`2 ≤ k` and `2 * s + 1 ≤ Fintype.card V`, maximizing `∑ i, #(A i) ^ 2` over all edge-maximal graphs
in `{H : SimpleGraph V | H.cliqueNum ≤ k ∧ H.maxMatchingSize ≤ s}` and all Tutte–Berge odd
decompositions forces `#(A i) = 1` for every `i : Fin m` with `1 ≤ i.1`. -/
theorem card_component_eq_one_of_max_sum_sq [Fintype V] {G : SimpleGraph V}
    {k s m : ℕ} {B : Finset V} {A : Fin m → Finset V} (hk : 2 ≤ k)
    (hV : 2 * s + 1 ≤ Fintype.card V) (hω : G.cliqueNum ≤ k) (hν : G.maxMatchingSize ≤ s)
    (hmax_edge : ∀ H : SimpleGraph V, H.cliqueNum ≤ k → H.maxMatchingSize ≤ s →
      H.edgeSet.ncard ≤ G.edgeSet.ncard)
    (hTB : G.IsTutteBergeOddDecomposition B A)
    (hmax_sq : ∀ (H : SimpleGraph V) (B' : Finset V) (m' : ℕ) (A' : Fin m' → Finset V),
      H.cliqueNum ≤ k → H.maxMatchingSize ≤ s → H.edgeSet.ncard = G.edgeSet.ncard →
      H.IsTutteBergeOddDecomposition B' A' → ∑ j, #(A' j) ^ 2 ≤ ∑ i, #(A i) ^ 2) :
    ∀ i : Fin m, 1 ≤ i.1 → #(A i) = 1 := by
  have hs_eq : #B + ∑ i, (#(A i) - 1) / 2 = s :=
    hTB.maxMatchingSize_eq.trans (maxMatchingSize_eq_of_ncard_edgeSet_maximal hk hV hω hν hmax_edge)
  intro i hi; have hm : 2 ≤ m := by omega
  obtain ⟨q, hq⟩ := hTB.odd_card i; by_contra hne
  have ha₁ : 3 ≤ #(A ⟨1, hm⟩) := (show 3 ≤ #(A i) by omega).trans
    (hTB.antitone_card (show (⟨1, hm⟩ : Fin m) ≤ i from hi))
  obtain ⟨G', A', hG'_ω, hG'_ν, hG'_edges, hdecomp', hanti', hsum_eq, hlt⟩ :=
    exists_larger_sum_sq_of_three_le_second (by omega) hm hω hmax_edge
      (isOddComponentDecomposition_of_isTutteBergeOddDecomposition hTB)
      hTB.antitone_card hs_eq.le ha₁
  have hG'_sat : G'.maxMatchingSize = s :=
    maxMatchingSize_eq_of_ncard_edgeSet_maximal hk hV hG'_ω hG'_ν
      (fun H hHω hHν ↦ (hmax_edge H hHω hHν).trans_eq hG'_edges.symm)
  have hTB' : G'.IsTutteBergeOddDecomposition B A' :=
    isTutteBergeOddDecomposition_iff_isOddComponentDecomposition.mpr
      ⟨hdecomp', hanti', hsum_eq.trans (hs_eq.trans hG'_sat.symm)⟩
  have hle := hmax_sq G' B m A' hG'_ω hG'_ν hG'_edges hTB'; omega

/-- **Unconditional Reduced Tutte–Berge Decomposition for `2 ≤ k`**: when `2 ≤ k` and
`2 * s + 1 ≤ Fintype.card V`, there exist an edge-maximal graph `G` in
`{H : SimpleGraph V | H.cliqueNum ≤ k ∧ H.maxMatchingSize ≤ s}` with `G.maxMatchingSize = s` and a
`G.IsTutteBergeOddDecomposition B A` satisfying `#(A i) = 1` for all `1 ≤ i.1`. -/
theorem exists_max_sum_sq_isTutteBergeOddDecomposition_of_two_le [Fintype V] {k s : ℕ}
    (hk : 2 ≤ k) (hV : 2 * s + 1 ≤ Fintype.card V) :
    ∃ (G : SimpleGraph V) (B : Finset V) (m : ℕ) (A : Fin m → Finset V),
      G.cliqueNum ≤ k ∧ G.maxMatchingSize = s ∧
      (∀ H : SimpleGraph V, H.cliqueNum ≤ k → H.maxMatchingSize ≤ s →
        H.edgeSet.ncard ≤ G.edgeSet.ncard) ∧
      G.IsTutteBergeOddDecomposition B A ∧ (∀ i : Fin m, 1 ≤ i.1 → #(A i) = 1) := by
  obtain ⟨G, B, m, A, hG_ω, hG_ν, hmax_edge, hdecomp, hanti, hs, hones⟩ :=
    exists_max_sum_sq_odd_decomp (V := V) (by omega : 1 ≤ k) s
  have hG_eq : G.maxMatchingSize = s :=
    maxMatchingSize_eq_of_ncard_edgeSet_maximal hk hV hG_ω hG_ν hmax_edge
  exact ⟨G, B, m, A, hG_ω, hG_eq, hmax_edge,
    isTutteBergeOddDecomposition_iff_isOddComponentDecomposition.mpr
      ⟨hdecomp, hanti, le_antisymm (hs.trans_eq hG_eq.symm) hdecomp.maxMatchingSize_le⟩, hones⟩

private lemma card_barrier_eq_zero_or_eq_of_forall_one [Fintype V] {G : SimpleGraph V}
    {k s m : ℕ} {B : Finset V} {A : Fin m → Finset V} (hk : 2 ≤ k)
    (hV : 2 * s + 1 ≤ Fintype.card V) (hω : G.cliqueNum ≤ k)
    (hmax_edge : ∀ H : SimpleGraph V, H.cliqueNum ≤ k → H.maxMatchingSize ≤ s →
      H.edgeSet.ncard ≤ G.edgeSet.ncard)
    (hdecomp : IsOddComponentDecomposition G B A) (hs : #B + ∑ i, (#(A i) - 1) / 2 = s)
    (hones : ∀ i : Fin m, 1 ≤ i.1 → #(A i) = 1) :
    #B = 0 ∨ #B = s := by
  classical
  set n : ℕ := Fintype.card V
  obtain ⟨G₀, ⟨hG₀_ω, hG₀_ν⟩, hG₀_edges⟩ :=
    exists_admissible_ncard_edgeSet_eq_max (V := V) (s := s) (by omega : 1 ≤ k) hV
  have hge_max : max #(turanGraph (2 * s + 1) k).edgeFinset (alonFranklEdgeCount n k s) ≤
      #G.edgeFinset := by
    rw [← ncard_edgeSet_eq_card_edgeFinset G]; exact hG₀_edges ▸ hmax_edge G₀ hG₀_ω hG₀_ν
  obtain ⟨hb, hm⟩ := hdecomp.pos_of_two_mul_add_one_le_card hs.le hV
  by_contra! hne
  have hb0 : 0 < #B := Nat.pos_of_ne_zero hne.1
  have hbs : #B < s := lt_of_le_of_ne hb hne.2
  let U : Finset V := B ∪ A ⟨0, hm⟩
  have hU_card : #U = 2 * s - #B + 1 := hdecomp.card_union_zero_eq_of_forall_one hm hs hones
  have hq_le : s / (k - 1) ≤ s := Nat.div_le_self s (k - 1)
  by_cases hcase : 2 * s - #B + 1 ≤ s + s / (k - 1)
  · have hrem : s + s / (k - 1) - #U ≤ #(Finset.univ \ U) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ U), Finset.card_univ]
      change s + s / (k - 1) - #U ≤ n - #U; omega
    obtain ⟨Z, hZU, hZ_card⟩ := Finset.exists_subset_card_eq hrem
    let S : Finset V := U ∪ Z
    have hdisjUZ : Disjoint U Z :=
      Finset.disjoint_right.mpr fun z hz ↦ (Finset.mem_sdiff.mp (hZU hz)).2
    have hS_card : #S = s + s / (k - 1) := by
      rw [Finset.card_union_of_disjoint hdisjUZ, hZ_card, hU_card]; omega
    have hbound :=
      hdecomp.card_edgeFinset_le_turan_add_mul (S := S) hm hones hω Finset.subset_union_left
    change #G.edgeFinset ≤ #(turanGraph #S k).edgeFinset + #B * (n - #S) at hbound
    rw [hS_card] at hbound
    have hlt_g : #(turanGraph (s + s / (k - 1)) k).edgeFinset + #B * (n - (s + s / (k - 1))) <
        alonFranklEdgeCount n k s := by
      rw [alonFranklEdgeCount_eq_turan_add_sub hk (by omega),
        show n - s - s / (k - 1) = n - (s + s / (k - 1)) by omega]
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hbs (by omega)) _
    have hlt_max : #G.edgeFinset <
        max #(turanGraph (2 * s + 1) k).edgeFinset (alonFranklEdgeCount n k s) :=
      (hbound.trans_lt hlt_g).trans_le (le_max_right _ _)
    omega
  · have hgt : s + s / (k - 1) < 2 * s - #B + 1 := Nat.lt_of_not_ge hcase
    have hbound := hdecomp.card_edgeFinset_le_turan_add_mul hm hones hω (Subset.refl U)
    change #G.edgeFinset ≤ #(turanGraph #U k).edgeFinset + #B * (n - #U) at hbound
    rw [hU_card, ← alonFranklBarrierBound_def] at hbound
    have hlt_max :=
      hbound.trans_lt (alonFranklBarrierBound_lt_max_turan_alonFrankl hk hV hb0 hbs hgt)
    omega

/-- **Unconditional Barrier Neighborhood Equality**: under the standing Section 2
assumptions (`2 ≤ k`, `2 * s + 1 ≤ Fintype.card V`, `G` edge-maximal with `cliqueNum ≤ k` and
`maxMatchingSize ≤ s`, and `G.IsTutteBergeOddDecomposition B A` maximizing `∑ i, #(A i) ^ 2`),
every two non-adjacent vertices `u, v ∈ B` have the exact same neighborhood `G.neighborSet u =
G.neighborSet v` in `G` itself. -/
theorem neighborSet_eq_of_not_adj_of_max_sum_sq [Fintype V] {G : SimpleGraph V}
    {k s m : ℕ} {B : Finset V} {A : Fin m → Finset V} (hk : 2 ≤ k)
    (hV : 2 * s + 1 ≤ Fintype.card V) (hω : G.cliqueNum ≤ k) (hν : G.maxMatchingSize ≤ s)
    (hmax_edge : ∀ H : SimpleGraph V, H.cliqueNum ≤ k → H.maxMatchingSize ≤ s →
      H.edgeSet.ncard ≤ G.edgeSet.ncard)
    (hTB : G.IsTutteBergeOddDecomposition B A)
    (hmax_sq : ∀ (H : SimpleGraph V) (B' : Finset V) (m' : ℕ) (A' : Fin m' → Finset V),
      H.cliqueNum ≤ k → H.maxMatchingSize ≤ s → H.edgeSet.ncard = G.edgeSet.ncard →
      H.IsTutteBergeOddDecomposition B' A' → ∑ j, #(A' j) ^ 2 ≤ ∑ i, #(A i) ^ 2)
    {u v : V} (hu : u ∈ B) (hv : v ∈ B) (huv : ¬ G.Adj u v) :
    G.neighborSet u = G.neighborSet v := by
  classical
  have hones := card_component_eq_one_of_max_sum_sq hk hV hω hν hmax_edge hTB hmax_sq
  have hdecomp := isOddComponentDecomposition_of_isTutteBergeOddDecomposition hTB
  have hs : #B + ∑ i, (#(A i) - 1) / 2 = s :=
    hTB.maxMatchingSize_eq.trans (maxMatchingSize_eq_of_ncard_edgeSet_maximal hk hV hω hν hmax_edge)
  rcases card_barrier_eq_zero_or_eq_of_forall_one hk hV hω hmax_edge hdecomp hs hones with hb0 | hbs
  · exact (Finset.notMem_empty u (Finset.card_eq_zero.mp hb0 ▸ hu)).elim
  · obtain ⟨_, hm⟩ := hdecomp.pos_of_two_mul_add_one_le_card hs.le hV
    have ha₀ : #(A ⟨0, hm⟩) = 1 := by
      rw [hdecomp.card_zero_eq_of_forall_one hm hs hones, hbs]; omega
    have hall_ones : ∀ i : Fin m, #(A i) = 1 := fun i ↦
      if hi : i.1 = 0 then (Fin.ext hi : i = ⟨0, hm⟩) ▸ ha₀ else hones i (by omega)
    have hout_memB : ∀ {z w : V}, z ∉ B → G.Adj z w → w ∈ B := fun {z w} hzB hzw ↦ by
      obtain ⟨_, _, hcov, _, hno, _⟩ := isOddComponentDecomposition_iff.mp hdecomp
      obtain ⟨i, hzi⟩ := (hcov z).resolve_left hzB
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hall_ones i)
      by_contra hwB
      obtain ⟨j, hwj⟩ := (hcov w).resolve_left hwB
      by_cases hij : i = j
      · subst hij; rw [hc, Finset.mem_singleton] at hzi hwj
        exact G.ne_of_adj hzw (hzi.trans hwj.symm)
      · exact hno hij hzi hwj hzw
    have hstep : ∀ {a b : V}, a ∈ B → b ∈ B → ¬ G.Adj a b → ∀ z, G.Adj a z → G.Adj b z :=
        fun {a b} ha hb hab z haz ↦ by
      by_cases hzB : z ∈ B
      · by_contra hbz
        exact not_adj_trans_of_edge_maximal hω hmax_edge hdecomp hs.le ha hb hzB hab hbz haz
      · by_contra hbz
        have hab_ne : a ≠ b := fun h ↦ hbz (h ▸ haz)
        have hbz_ne : b ≠ z := fun h ↦ hzB (h ▸ hb)
        let Gp : SimpleGraph V :=
          { Adj := fun x y ↦ G.Adj x y ∨ (x = b ∧ y = z) ∨ (x = z ∧ y = b)
            symm := ⟨fun _ _ h ↦ by
              rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              exacts [Or.inl h.symm, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩)]⟩
            loopless := ⟨fun x h ↦ by
              rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              exacts [G.loopless.irrefl x h, hbz_ne rfl, hbz_ne rfl]⟩ }
        have hGp_compl : ∀ ⦃x : V⦄, x ∉ B → ∀ ⦃y : V⦄, y ∉ B → (Gp.Adj x y ↔ G.Adj x y) :=
          fun x hx y hy ↦ ⟨fun h ↦ by
            rcases h with h | ⟨rfl, _⟩ | ⟨_, rfl⟩
            exacts [h, (hx hb).elim, (hy hb).elim], fun h ↦ Or.inl h⟩
        have hGp_ν : Gp.maxMatchingSize ≤ s :=
          (hdecomp.congr_of_adj_compl hGp_compl).maxMatchingSize_le.trans hs.le
        have hGp_ω : Gp.cliqueNum ≤ k := by
          obtain ⟨K, hK⟩ := Gp.exists_isNClique_cliqueNum
          rw [← hK.card_eq]
          let f : V → V := fun x ↦ if b ∈ K ∧ z ∈ K ∧ x = b then a else x
          have haNotK : b ∈ K → z ∈ K → a ∉ K := fun hbK _ haK ↦ by
            have hadj := hK.isClique haK hbK hab_ne
            rcases hadj with h | ⟨rfl, _⟩ | ⟨rfl, hza⟩
            exacts [hab h, hab_ne rfl, hzB ha]
          have hinj : Set.InjOn f K := fun x hx y hy hfxy ↦ by
            dsimp only [f] at hfxy
            split_ifs at hfxy with h1 h2 h3
            · exact h1.2.2.trans h2.2.2.symm
            · exact (haNotK h1.1 h1.2.1 (hfxy ▸ hy)).elim
            · exact (haNotK h3.1 h3.2.1 (hfxy.symm ▸ hx)).elim
            · exact hfxy
          have hK_img : G.IsClique (K.image f) := fun x' hx' y' hy' hne' ↦ by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
            have hxy : x ≠ y := fun h ↦ hne' (congrArg f h)
            have hrel := hK.isClique hx hy hxy
            dsimp only [f]
            by_cases hbzK : b ∈ K ∧ z ∈ K
            · have hf_step : ∀ {w : V}, w ∈ K → b ≠ w → G.Adj a w := fun {w} hw hbw ↦ by
                rcases eq_or_ne w z with rfl | hwz
                · exact haz
                · have hzw : G.Adj z w := by
                    rcases hK.isClique hbzK.2 hw hwz.symm with h | ⟨rfl, _⟩ | ⟨_, rfl⟩
                    exacts [h, (hzB hb).elim, (hbw rfl).elim]
                  have hwB : w ∈ B := hout_memB hzB hzw
                  have hbw_adj : G.Adj b w := by
                    rcases hK.isClique hbzK.1 hw hbw with h | ⟨_, rfl⟩ | ⟨rfl, _⟩
                    exacts [h, (hwz rfl).elim, (hzB hb).elim]
                  by_contra hnaw
                  exact not_adj_trans_of_edge_maximal hω hmax_edge hdecomp hs.le
                    hb ha hwB (fun h ↦ hab h.symm) hnaw hbw_adj
              rcases eq_or_ne x b with rfl | hxb
              · simp only [hbzK.1, hbzK.2, and_self, ↓reduceIte, hxy.symm, and_false]
                exact hf_step hy hxy
              · rcases eq_or_ne y b with rfl | hyb
                · simp only [hbzK.1, hbzK.2, hxb, and_false, and_self, ↓reduceIte]
                  exact (hf_step hx hxy.symm).symm
                · simp only [hxb, hyb, and_false, ↓reduceIte]
                  rcases hrel with h | ⟨rfl, _⟩ | ⟨_, rfl⟩
                  exacts [h, (hxb rfl).elim, (hyb rfl).elim]
            · simp only [show ¬ (b ∈ K ∧ z ∈ K ∧ x = b) from fun h ↦ hbzK ⟨h.1, h.2.1⟩,
                show ¬ (b ∈ K ∧ z ∈ K ∧ y = b) from fun h ↦ hbzK ⟨h.1, h.2.1⟩, ↓reduceIte]
              rcases hrel with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              exacts [h, (hbzK ⟨hx, hy⟩).elim, (hbzK ⟨hy, hx⟩).elim]
          rw [← Finset.card_image_of_injOn hinj]
          exact hK_img.card_le_cliqueNum.trans hω
        have hlt_edges : #G.edgeFinset < #Gp.edgeFinset := by
          refine Finset.card_lt_card ⟨fun e he ↦ ?_, fun hsub ↦ ?_⟩
          · induction e using Sym2.ind with | _ x y =>
            exact Gp.mem_edgeFinset.mpr (Or.inl (G.mem_edgeFinset.mp he))
          · have hmem : s(b, z) ∈ Gp.edgeFinset :=
              Gp.mem_edgeFinset.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            exact hbz (G.mem_edgeFinset.mp (hsub hmem))
        have hle_edges := hmax_edge Gp hGp_ω hGp_ν
        rw [ncard_edgeSet_eq_card_edgeFinset Gp, ncard_edgeSet_eq_card_edgeFinset G] at hle_edges
        omega
    ext z; simp only [mem_neighborSet]
    exact ⟨hstep hu hv huv z, hstep hv hu (fun h ↦ huv h.symm) z⟩

end CasesOneToFourAndSaturation

/-! ### 4. The Alon–Frankl Turán–Matching Theorem -/

section MainTheorems

variable {V : Type*}

/-- **Alon–Frankl Turán–Matching Theorem (`2 ≤ k`)**: for any finite vertex type `V`, `2 ≤ k`, and
`2 * s + 1 ≤ Fintype.card V`, the maximum number of edges among simple graphs on `V` with clique
number at most `k` and matching number at most `s` is
`max #(turanGraph (2 * s + 1) k).edgeFinset (alonFranklEdgeCount (Fintype.card V) k s)`. -/
theorem isGreatest_ncard_edgeSet_cliqueNum_le_and_maxMatchingSize_le [Fintype V] {k s : ℕ}
    (hk : 2 ≤ k) (hV : 2 * s + 1 ≤ Fintype.card V) :
    IsGreatest
      (Set.image (fun G : SimpleGraph V ↦ G.edgeSet.ncard)
        {G | G.cliqueNum ≤ k ∧ G.maxMatchingSize ≤ s})
      (max #(turanGraph (2 * s + 1) k).edgeFinset (alonFranklEdgeCount (Fintype.card V) k s)) := by
  refine ⟨exists_admissible_ncard_edgeSet_eq_max (by omega) hV, ?_⟩
  rintro _ ⟨G, ⟨hω, hν⟩, rfl⟩
  exact ncard_edgeSet_le_max_turan_alonFrankl hk hV hω hν

/-- **Alon–Frankl Turán–Matching Theorem (`1 ≤ k`)**: for any finite vertex type `V`, `1 ≤ k`, and
`2 * s + 1 ≤ Fintype.card V`, the maximum number of edges among simple graphs on `V` with clique
number at most `k` and matching number at most `s` is
`max #(turanGraph (2 * s + 1) k).edgeFinset (alonFranklEdgeCount (Fintype.card V) k s)`. -/
theorem isGreatest_ncard_edgeSet_of_one_le [Fintype V] {k s : ℕ} (hk : 1 ≤ k)
    (hV : 2 * s + 1 ≤ Fintype.card V) :
    IsGreatest
      (Set.image (fun G : SimpleGraph V ↦ G.edgeSet.ncard)
        {G | G.cliqueNum ≤ k ∧ G.maxMatchingSize ≤ s})
      (max #(turanGraph (2 * s + 1) k).edgeFinset (alonFranklEdgeCount (Fintype.card V) k s)) := by
  by_cases hk2 : 2 ≤ k
  · exact isGreatest_ncard_edgeSet_cliqueNum_le_and_maxMatchingSize_le hk2 hV
  · have hk1 : k = 1 := by omega
    subst hk1
    rw [show #(turanGraph (2 * s + 1) 1).edgeFinset = 0 by simp,
      alonFranklEdgeCount_of_lt_two (by omega), max_self]
    exact isGreatest_ncard_edgeSet_cliqueNum_le_one s

/-- **Complete `Fin n` Alon–Frankl Turán–Matching Theorem (`1 ≤ k`, arbitrary `n, s`)**: for all
`1 ≤ k` and arbitrary `n, s : ℕ`, the maximum number of edges among simple graphs on `Fin n` with
clique number at most `k` and matching number at most `s` is `#(turanGraph n k).edgeFinset` when
`n ≤ 2 * s + 1`, and `max #(turanGraph (2 * s + 1) k).edgeFinset (alonFranklEdgeCount n k s)`
otherwise. -/
theorem isGreatest_ncard_edgeSet_fin (n : ℕ) {k : ℕ} (s : ℕ) (hk : 1 ≤ k) :
    IsGreatest
      (Set.image (fun G : SimpleGraph (Fin n) ↦ G.edgeSet.ncard)
        {G | G.cliqueNum ≤ k ∧ G.maxMatchingSize ≤ s})
      (if n ≤ 2 * s + 1 then #(turanGraph n k).edgeFinset
       else max #(turanGraph (2 * s + 1) k).edgeFinset (alonFranklEdgeCount n k s)) := by
  split_ifs with hn
  · have hle := isGreatest_ncard_edgeSet_of_card_le (V := Fin n) (s := s) hk
      (by rw [Fintype.card_fin]; exact hn)
    have hcard : #(turanGraph (Fintype.card (Fin n)) k).edgeFinset =
        #(turanGraph n k).edgeFinset := by
      rw [Fintype.card_fin]
    rwa [hcard] at hle
  · simpa [Fintype.card_fin] using
      isGreatest_ncard_edgeSet_of_one_le (V := Fin n) hk (by rw [Fintype.card_fin]; omega)

end MainTheorems

/-! ### 5. Concrete `[Nontrivial]` Witnesses and Sharpness -/

section Witnesses

/-- **Non-Monotonicity and Discrete-Convexity Witness (`(n, k, s) = (6, 3, 2)`)**: the Case 4
barrier bound takes values `f 0 = 8`, `f 1 = 7`, and `f 2 = 9`, exhibiting a strict interior dip
`f 1 < f 0` and `f 1 < f 2` (so `alonFranklBarrierBound 6 3 2` is not monotone) while its first
differences `-1 < 2` strictly increase. -/
theorem alonFranklBarrierBound_witness_dip_fin6 :
    alonFranklBarrierBound 6 3 2 0 = 8 ∧
      alonFranklBarrierBound 6 3 2 1 = 7 ∧
      alonFranklBarrierBound 6 3 2 2 = 9 ∧
      alonFranklBarrierBound 6 3 2 1 < alonFranklBarrierBound 6 3 2 0 ∧
      alonFranklBarrierBound 6 3 2 1 < alonFranklBarrierBound 6 3 2 2 ∧
      ¬ Monotone (alonFranklBarrierBound 6 3 2) := by
  have h0 : alonFranklBarrierBound 6 3 2 0 = 8 := by decide
  have h1 : alonFranklBarrierBound 6 3 2 1 = 7 := by decide
  have h2 : alonFranklBarrierBound 6 3 2 2 = 9 := by decide
  refine ⟨h0, h1, h2, by omega, by omega, fun hmono ↦ ?_⟩
  have hle := hmono (show 0 ≤ 1 by omega)
  omega

/-- **Split-Turán-Dominant `IsGreatest` Witness (`Fin 6`, `k = 3`, `s = 2`)**: the maximum number of
edges among simple graphs on `Fin 6` with `cliqueNum ≤ 3` and `maxMatchingSize ≤ 2` is `9`, attained
by `alonFranklGraph 6 3 2` (`9 > 8 = #(turanGraph 5 3).edgeFinset`). -/
theorem isGreatest_ncard_edgeSet_witness_fin6_split :
    IsGreatest
      (Set.image (fun G : SimpleGraph (Fin 6) ↦ G.edgeSet.ncard)
        {G | G.cliqueNum ≤ 3 ∧ G.maxMatchingSize ≤ 2})
      9 := by
  have hmain := isGreatest_ncard_edgeSet_cliqueNum_le_and_maxMatchingSize_le (V := Fin 6)
    (k := 3) (s := 2) (by omega) (by simp)
  have hval : max #(turanGraph (2 * 2 + 1) 3).edgeFinset
      (alonFranklEdgeCount (Fintype.card (Fin 6)) 3 2) = 9 := by
    rw [Fintype.card_fin]
    decide
  rwa [hval] at hmain

/-- **Turán-Plus-Isolates-Dominant `IsGreatest` Witness (`Fin 6`, `k = 5`, `s = 2`)**: the maximum
number of edges among simple graphs on `Fin 6` with `cliqueNum ≤ 5` and `maxMatchingSize ≤ 2` is
`10`, attained by `turanPlusIsolatesGraph 6 5 2` (`10 > 9 = alonFranklEdgeCount 6 5 2`). -/
theorem isGreatest_ncard_edgeSet_witness_fin6_turan :
    IsGreatest
      (Set.image (fun G : SimpleGraph (Fin 6) ↦ G.edgeSet.ncard)
        {G | G.cliqueNum ≤ 5 ∧ G.maxMatchingSize ≤ 2})
      10 := by
  have hmain := isGreatest_ncard_edgeSet_cliqueNum_le_and_maxMatchingSize_le (V := Fin 6)
    (k := 5) (s := 2) (by omega) (by simp)
  have hval : max #(turanGraph (2 * 2 + 1) 5).edgeFinset
      (alonFranklEdgeCount (Fintype.card (Fin 6)) 5 2) = 10 := by
    rw [Fintype.card_fin]
    decide
  rwa [hval] at hmain

/-- **Hypothesis-Sharpness Witness on `Fin 4` (`k = 3`, `s = 2`, `4 < 2 * 2 + 1`)**: when
`2 * s + 1 ≤ Fintype.card V` is omitted, the maximum edge count on `Fin 4` is
`#(turanGraph 4 3).edgeFinset = 5`, refuting `IsGreatest ... (max #(turanGraph 5 3).edgeFinset
(alonFranklEdgeCount 4 3 2))` (`= 8`). -/
theorem not_isGreatest_ncard_edgeSet_max_turan_alonFrankl_fin4 :
    IsGreatest
      (Set.image (fun G : SimpleGraph (Fin 4) ↦ G.edgeSet.ncard)
        {G | G.cliqueNum ≤ 3 ∧ G.maxMatchingSize ≤ 2})
      5 ∧
      ¬ IsGreatest
        (Set.image (fun G : SimpleGraph (Fin 4) ↦ G.edgeSet.ncard)
          {G | G.cliqueNum ≤ 3 ∧ G.maxMatchingSize ≤ 2})
        (max #(turanGraph (2 * 2 + 1) 3).edgeFinset (alonFranklEdgeCount 4 3 2)) := by
  have hfin := isGreatest_ncard_edgeSet_fin 4 2 (k := 3) (by omega)
  have h5 : (if 4 ≤ 2 * 2 + 1 then #(turanGraph 4 3).edgeFinset
      else max #(turanGraph (2 * 2 + 1) 3).edgeFinset (alonFranklEdgeCount 4 3 2)) = 5 := by
    decide
  rw [h5] at hfin
  refine ⟨hfin, fun h8 ↦ ?_⟩
  have heq : 5 = max #(turanGraph (2 * 2 + 1) 3).edgeFinset (alonFranklEdgeCount 4 3 2) :=
    hfin.unique h8
  have hval : max #(turanGraph (2 * 2 + 1) 3).edgeFinset (alonFranklEdgeCount 4 3 2) = 8 := by
    decide
  omega

end Witnesses

end Papers.arxiv_2210_15076
