module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani,
"Concerning Two Conjectures of Frick and Jafari", arXiv:2206.00836 (v1),
https://arxiv.org/abs/2206.00836v1. Original paper copyright (c) 2022 Saeed Shaebani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.StableKneser

/-!
# The Non-`s`-Stable Graph `ℱ_n^s` and Core Graph-Theoretic Reduction

This module formalizes the non-`s`-stable graph `ℱ_n^s`, the reduction of edgeless `s`-stable
subhypergraphs to `ℱ_n^s`, and the exact independence and chromatic numbers of `ℱ_n^s` from
Saeed Shaebani, *"Concerning Two Conjectures of Frick and Jafari"* (`arXiv:2206.00836v1`),
under standard Lean axioms:

1. **The non-`s`-stable graph `ℱ_n^s` and cyclic sliding-clique periodicity**:
   the graph `nonSStableGraph`, its arithmetic and hyperedge characterizations, cyclic rotation
   automorphisms, consecutive `s`-cliques, and induced `Fin s`-coloring periodicity along cyclic
   intervals.
2. **Reduction of edgeless `s`-stable subhypergraphs to `ℱ_n^s`**:
   vanishing of the `s`-stable Kneser chromatic number of `ℱ_n^s`, colorability-defect domination
   by `ℱ_n^s`, and the resulting equivalence criteria for spanning and arbitrary hypergraphs.
3. **Independence number and chromatic number of `ℱ_n^s`**:
   equivalence of independent sets with `s`-stable sets, exact independence number, and exact
   chromatic number via balanced block colorings.

## Main declarations

- `Papers.arxiv_2206_00836.nonSStableGraph`,
  `Papers.arxiv_2206_00836.nonSStableGraph_adj_iff_abs`,
  `Papers.arxiv_2206_00836.nonSStableGraph_toHypergraph_edgeSet`,
  `Papers.arxiv_2206_00836.nonSStableGraphRotIso`,
  `Papers.arxiv_2206_00836.isNClique_consecutive_nonSStableGraph`,
  `Papers.arxiv_2206_00836.coloring_periodic_step_of_consecutive_mem`,
  `Papers.arxiv_2206_00836.coloring_periodic_mul_of_interval_mem`.
- `Papers.arxiv_2206_00836.sStableSub_toHypergraph_nonSStableGraph_edgeSet`,
  `Papers.arxiv_2206_00836.chromaticNumber_kneserHypergraph_sStableSub_nonSStableGraph`,
  `Papers.arxiv_2206_00836.colorabilityDefect_le_nonSStableGraph_of_sStableSub_edgeSet_eq_empty`,
  `Papers.arxiv_2206_00836.exists_kneser_eq_zero_and_ceil_colorabilityDefect_ge_iff`,
  `Papers.arxiv_2206_00836.exists_any_kneser_eq_zero_and_ceil_colorabilityDefect_ge_iff`.
- `Papers.arxiv_2206_00836.isIndepSet_nonSStableGraph_iff_isSStable`,
  `Papers.arxiv_2206_00836.indepNum_nonSStableGraph`,
  `Papers.arxiv_2206_00836.chromaticNumber_nonSStableGraph`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.00836v1`):
- Definition 2 (`main.tex:395–400`): `Papers.arxiv_2206_00836.nonSStableGraph`,
  `Papers.arxiv_2206_00836.nonSStableGraph_toHypergraph_edgeSet`.
- Lemma 1 (`\label{restriction}`, `main.tex:402–443`) and Remark 1 (`main.tex:445–448`):
  `Papers.arxiv_2206_00836.chromaticNumber_kneserHypergraph_sStableSub_nonSStableGraph`,
  `Papers.arxiv_2206_00836.colorabilityDefect_le_nonSStableGraph_of_sStableSub_edgeSet_eq_empty`,
  `Papers.arxiv_2206_00836.exists_kneser_eq_zero_and_ceil_colorabilityDefect_ge_iff`,
  `Papers.arxiv_2206_00836.exists_any_kneser_eq_zero_and_ceil_colorabilityDefect_ge_iff`.
- Theorem 8 (`\label{ChromaticNumber}`, `main.tex:452–500`):
  `Papers.arxiv_2206_00836.indepNum_nonSStableGraph`,
  `Papers.arxiv_2206_00836.chromaticNumber_nonSStableGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_00836

open Hypergraph SimpleGraph
open scoped Finset Function Hypergraph

/-! ### 1. The Non-`s`-Stable Graph `ℱ_n^s`, Cyclic Rotation, and Sliding-Clique Periodicity -/

section NonSStableGraph

/-- The *non-`s`-stable graph* `ℱ_n^s` on `Fin n`: two distinct vertices `x, y : Fin n` are
adjacent if and only if `{x, y}` is not `s`-stable in `Fin n`. -/
@[expose] def nonSStableGraph (n s : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ¬ ({x, y} : Set (Fin n)).IsSStable s
  symm.symm _ _ h := ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `nonSStableGraph` adjacency. -/
theorem nonSStableGraph_def (n s : ℕ) :
    (nonSStableGraph n s).Adj = fun x y ↦ x ≠ y ∧ ¬ ({x, y} : Set (Fin n)).IsSStable s := rfl

@[simp, grind =]
theorem nonSStableGraph_adj {n s : ℕ} {x y : Fin n} :
    (nonSStableGraph n s).Adj x y ↔ x ≠ y ∧ ¬ ({x, y} : Set (Fin n)).IsSStable s := Iff.rfl

private lemma isSStable_pair_iff {n s : ℕ} {x y : Fin n} (hxy : x ≠ y) :
    ({x, y} : Set (Fin n)).IsSStable s ↔
      (s : ℤ) ≤ |(x.val : ℤ) - (y.val : ℤ)| ∧ |(x.val : ℤ) - (y.val : ℤ)| ≤ (n : ℤ) - (s : ℤ) := by
  rw [Set.isSStable_iff]
  constructor
  · intro h
    exact h x (Set.mem_insert x {y}) y (Set.mem_insert_of_mem x (Set.mem_singleton y)) hxy
  · intro h a ha b hb hab
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact h
    · rw [abs_sub_comm]; exact h
    · exact absurd rfl hab

/-- Arithmetic adjacency characterization of `nonSStableGraph`: `x` and `y` are adjacent in
`nonSStableGraph n s` iff `x ≠ y` and either `|x - y| < s` or `n - s < |x - y|`. -/
theorem nonSStableGraph_adj_iff_abs {n s : ℕ} {x y : Fin n} :
    (nonSStableGraph n s).Adj x y ↔
      x ≠ y ∧ (|(x.val : ℤ) - (y.val : ℤ)| < (s : ℤ) ∨
        (n : ℤ) - (s : ℤ) < |(x.val : ℤ) - (y.val : ℤ)|) := by
  rw [nonSStableGraph_adj]
  refine and_congr_right fun hxy ↦ ?_
  rw [isSStable_pair_iff hxy, not_and_or, not_le, not_le]

/-- Decidability of adjacency in `nonSStableGraph`. -/
scoped instance instDecidableRelNonSStableGraphAdj (n s : ℕ) :
    DecidableRel (nonSStableGraph n s).Adj :=
  fun _ _ ↦ decidable_of_iff' _ nonSStableGraph_adj_iff_abs

/-- Hyperedge set of `(nonSStableGraph n s).toHypergraph`: all `2`-element subsets of `Fin n`
excluding those that are `s`-stable. -/
theorem nonSStableGraph_toHypergraph_edgeSet (n s : ℕ) :
    E((nonSStableGraph n s).toHypergraph) =
      {e : Set (Fin n) | e.ncard = 2} \ {e : Set (Fin n) | e.ncard = 2 ∧ e.IsSStable s} := by
  ext e
  simp only [mem_toHypergraph_edgeSet_iff, nonSStableGraph_adj, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, y, ⟨hxy, hns⟩, rfl⟩
    exact ⟨Set.ncard_pair hxy, fun h ↦ hns h.2⟩
  · rintro ⟨hcard, hnot⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard (Set.toFinite e)).mp (by omega)
    have hpair : ({x, y} : Set (Fin n)) = e :=
      Set.eq_of_subset_of_ncard_le
        (fun z hz ↦ hz.elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ hy))
        (by rw [hcard, Set.ncard_pair hxy]) (Set.toFinite e)
    exact ⟨x, y, ⟨hxy, fun hs ↦ hnot ⟨hcard, hpair ▸ hs⟩⟩, hpair.symm⟩

/-- Cyclic rotation `x ↦ x + c` modulo `n` as a graph automorphism of `nonSStableGraph n s`. -/
@[expose] def nonSStableGraphRotIso (n s : ℕ) [NeZero n] (c : Fin n) :
    nonSStableGraph n s ≃g nonSStableGraph n s where
  toEquiv := finRotEquiv n c
  map_rel_iff' {x y} := by
    simp only [nonSStableGraph_adj, (finRotEquiv n c).injective.ne_iff]
    have himg : finRotEquiv n c '' ({x, y} : Set (Fin n)) =
        {finRotEquiv n c x, finRotEquiv n c y} := by simp
    rw [← himg, Set.isSStable_image_finRotEquiv]

/-- Definitional unfolding of `nonSStableGraphRotIso` as an underlying equivalence. -/
theorem nonSStableGraphRotIso_def (n s : ℕ) [NeZero n] (c : Fin n) :
    (nonSStableGraphRotIso n s c).toEquiv = finRotEquiv n c := rfl

@[simp, grind =]
theorem nonSStableGraphRotIso_apply (n s : ℕ) [NeZero n] (c x : Fin n) :
    nonSStableGraphRotIso n s c x = x + c := rfl

@[simp, grind =]
theorem nonSStableGraphRotIso_symm_apply (n s : ℕ) [NeZero n] (c y : Fin n) :
    (nonSStableGraphRotIso n s c).symm y = y - c := rfl

/-- When `[NeZero n]` and `s ≤ n`, any `s` cyclically consecutive vertices starting at `u : Fin n`
form an `s`-clique in `nonSStableGraph n s`. -/
theorem isNClique_consecutive_nonSStableGraph {n s : ℕ} [NeZero n] (hsn : s ≤ n) (u : Fin n) :
    (nonSStableGraph n s).IsNClique s
      (Finset.univ.image fun t : Fin s ↦ u + ⟨t.val, lt_of_lt_of_le t.isLt hsn⟩) := by
  have hf_eq : ∀ t : Fin s,
      u + ⟨t.val, lt_of_lt_of_le t.isLt hsn⟩ =
        nonSStableGraphRotIso n s u ⟨t.val, lt_of_lt_of_le t.isLt hsn⟩ :=
    fun _ ↦ by simp [add_comm]
  have hf_inj : Function.Injective (fun t : Fin s ↦ u + ⟨t.val, lt_of_lt_of_le t.isLt hsn⟩) :=
    fun t₁ t₂ hEq ↦ by
      dsimp only at hEq
      rw [hf_eq t₁, hf_eq t₂] at hEq
      exact Fin.ext (Fin.mk.inj ((nonSStableGraphRotIso n s u).injective hEq))
  refine ⟨?_, by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]⟩
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_image] at hx hy
  obtain ⟨t₁, -, rfl⟩ := hx
  obtain ⟨t₂, -, rfl⟩ := hy
  have ht_ne : t₁ ≠ t₂ := fun h ↦ hxy (by subst h; rfl)
  rw [hf_eq t₁, hf_eq t₂, (nonSStableGraphRotIso n s u).map_adj_iff, nonSStableGraph_adj_iff_abs]
  refine ⟨fun h ↦ ht_ne (Fin.ext (Fin.mk.inj h)), Or.inl ?_⟩
  have := t₁.isLt; have := t₂.isLt
  dsimp only
  rw [abs_lt]; omega

private lemma fin_mod_add_mod (n : ℕ) [NeZero n] (a b : ℕ) :
    (⟨a % n, Nat.mod_lt a (NeZero.pos n)⟩ : Fin n) + ⟨b % n, Nat.mod_lt b (NeZero.pos n)⟩ =
      ⟨(a + b) % n, Nat.mod_lt (a + b) (NeZero.pos n)⟩ := by
  ext
  simp [Fin.val_add, Nat.add_mod]

/-- **Single-step sliding `s`-clique periodicity.** If `[NeZero n]`, `s ≤ n`, `c` is a proper
`Fin s`-coloring of `(nonSStableGraph n s).induce U`, and the `s + 1` cyclically consecutive
vertices `u + j` (`0 ≤ j ≤ s`) all belong to `U`, then `c u = c (u + s)`. -/
theorem coloring_periodic_step_of_consecutive_mem {n s : ℕ} [NeZero n] (hsn : s ≤ n)
    {U : Set (Fin n)} (c : ((nonSStableGraph n s).induce U).Coloring (Fin s)) (u : Fin n)
    (hU : ∀ j ≤ s, u + ⟨j % n, Nat.mod_lt j (NeZero.pos n)⟩ ∈ U) :
    c ⟨u, (add_zero u) ▸ hU 0 (Nat.zero_le s)⟩ =
      c ⟨u + ⟨s % n, Nat.mod_lt s (NeZero.pos n)⟩, hU s le_rfl⟩ := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · exact (c ⟨u, (add_zero u) ▸ hU 0 le_rfl⟩).elim0
  · rcases eq_or_lt_of_le hsn with rfl | hlt
    · refine congrArg c (Subtype.ext ?_)
      dsimp only
      have h0 : (⟨s % s, Nat.mod_lt s (NeZero.pos s)⟩ : Fin s) = 0 := by ext; simp
      rw [h0, add_zero]
    · let z : ∀ j ≤ s, ↥U := fun j hj ↦ ⟨u + ⟨j % n, Nat.mod_lt j (NeZero.pos n)⟩, hU j hj⟩
      have hz_val : ∀ (j : ℕ) (hj : j ≤ s), (z j hj).1 = u + ⟨j, lt_of_le_of_lt hj hlt⟩ := by
        intro j hj
        dsimp only [z]
        congr 1
        exact Fin.ext (Nat.mod_eq_of_lt (lt_of_le_of_lt hj hlt))
      have hclq₀ := (isNClique_consecutive_nonSStableGraph hsn u).isClique
      have hadj₀ : ∀ (a b : Fin s), a ≠ b →
          ((nonSStableGraph n s).induce U).Adj (z a.val a.isLt.le) (z b.val b.isLt.le) := by
        intro a b hab
        change (nonSStableGraph n s).Adj (z a.val a.isLt.le).1 (z b.val b.isLt.le).1
        rw [hz_val a.val a.isLt.le, hz_val b.val b.isLt.le]
        refine hclq₀ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ b))) ?_
        intro hEq
        have hcan := add_left_cancel hEq
        exact hab (Fin.ext (Fin.mk.inj hcan))
      let g : Fin s → Fin s := fun t ↦ c (z t.val t.isLt.le)
      have hg_inj : Function.Injective g := fun a b hab ↦
        Classical.byContradiction fun hne ↦ c.valid (hadj₀ a b hne) hab
      obtain ⟨t, ht⟩ := Finite.surjective_of_injective hg_inj (c (z s le_rfl))
      rcases Nat.eq_zero_or_pos t.val with ht0 | ht_pos
      · have hz0 : z t.val t.isLt.le = ⟨u, (add_zero u) ▸ hU 0 (Nat.zero_le s)⟩ := by
          refine Subtype.ext ?_
          rw [hz_val t.val t.isLt.le]
          dsimp only
          have ht0_fin : (⟨t.val, lt_of_le_of_lt t.isLt.le hlt⟩ : Fin n) = 0 := Fin.ext ht0
          rw [ht0_fin, add_zero]
        exact hz0 ▸ ht
      · exfalso
        let u₁ : Fin n := u + ⟨1, lt_of_le_of_lt hs_pos hlt⟩
        have hclq₁ := (isNClique_consecutive_nonSStableGraph hsn u₁).isClique
        let a₁ : Fin s := ⟨t.val - 1, by omega⟩
        let b₁ : Fin s := ⟨s - 1, by omega⟩
        have hz_t : (z t.val t.isLt.le).1 = u₁ + ⟨a₁.val, lt_of_lt_of_le a₁.isLt hsn⟩ := by
          ext
          simp only [z, u₁, a₁, Fin.val_add, Nat.add_mod_mod, Nat.mod_add_mod]
          congr 1; omega
        have hz_s : (z s le_rfl).1 = u₁ + ⟨b₁.val, lt_of_lt_of_le b₁.isLt hsn⟩ := by
          ext
          simp only [z, u₁, b₁, Fin.val_add, Nat.add_mod_mod, Nat.mod_add_mod]
          congr 1; omega
        have hadj_ts : ((nonSStableGraph n s).induce U).Adj (z t.val t.isLt.le) (z s le_rfl) := by
          change (nonSStableGraph n s).Adj (z t.val t.isLt.le).1 (z s le_rfl).1
          rw [hz_t, hz_s]
          refine hclq₁ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ a₁)))
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ b₁))) ?_
          intro hEq
          have hcan := Fin.mk.inj (add_left_cancel hEq)
          dsimp [a₁, b₁] at hcan
          have := t.isLt; omega
        exact c.valid hadj_ts ht

/-- **Iterated sliding `s`-clique periodicity.** If `[NeZero n]`, `s ≤ n`, `c` is a proper
`Fin s`-coloring of `(nonSStableGraph n s).induce U`, and all cyclically consecutive vertices
`u + j` for `0 ≤ j ≤ m * s` belong to `U`, then `c u = c (u + m * s)`. -/
theorem coloring_periodic_mul_of_interval_mem {n s : ℕ} [NeZero n] (hsn : s ≤ n)
    {U : Set (Fin n)} (c : ((nonSStableGraph n s).induce U).Coloring (Fin s)) (u : Fin n) (m : ℕ)
    (hU : ∀ j ≤ m * s, u + ⟨j % n, Nat.mod_lt j (NeZero.pos n)⟩ ∈ U) :
    c ⟨u, (add_zero u) ▸ hU 0 (Nat.zero_le _)⟩ =
      c ⟨u + ⟨(m * s) % n, Nat.mod_lt (m * s) (NeZero.pos n)⟩, hU (m * s) le_rfl⟩ := by
  induction m with
  | zero =>
    refine congrArg c (Subtype.ext ?_)
    dsimp only
    have h0 : (⟨(0 * s) % n, Nat.mod_lt (0 * s) (NeZero.pos n)⟩ : Fin n) = 0 := by ext; simp
    rw [h0, add_zero]
  | succ m ih =>
    have hUm : ∀ j ≤ m * s, u + ⟨j % n, Nat.mod_lt j (NeZero.pos n)⟩ ∈ U :=
      fun j hj ↦ hU j (hj.trans (Nat.mul_le_mul_right s (Nat.le_succ m)))
    let u' : Fin n := u + ⟨(m * s) % n, Nat.mod_lt (m * s) (NeZero.pos n)⟩
    have hu'_shift : ∀ k : ℕ, u' + ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩ =
        u + ⟨(m * s + k) % n, Nat.mod_lt (m * s + k) (NeZero.pos n)⟩ := fun k ↦ by
      simp only [u', add_assoc, fin_mod_add_mod]
    have hU_step : ∀ k ≤ s, u' + ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩ ∈ U := fun k hk ↦ by
      rw [hu'_shift k]
      exact hU (m * s + k) (by rw [Nat.succ_mul]; omega)
    have hstep := coloring_periodic_step_of_consecutive_mem hsn c u' hU_step
    refine (ih hUm).trans (hstep.trans (congrArg c (Subtype.ext ?_)))
    dsimp only
    rw [hu'_shift s]
    simp [Nat.succ_mul]

end NonSStableGraph

/-! ### 2. Reduction of Edgeless `s`-Stable Subhypergraphs to `ℱ_n^s` -/

section Reduction

/-- The `s`-stable spanning subhypergraph of `(nonSStableGraph n s).toHypergraph` has no
hyperedges. -/
@[simp]
theorem sStableSub_toHypergraph_nonSStableGraph_edgeSet (n s : ℕ) :
    E((nonSStableGraph n s).toHypergraph.sStableSub s) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
  rw [Hypergraph.mem_sStableSub_edgeSet_iff, mem_toHypergraph_edgeSet_iff] at he
  obtain ⟨⟨x, y, hadj, rfl⟩, hs⟩ := he
  exact hadj.2 hs

/-- For `1 ≤ r`, the general `r`-uniform Kneser hypergraph of
`((nonSStableGraph n s).toHypergraph).sStableSub s` has chromatic number `0`. -/
theorem chromaticNumber_kneserHypergraph_sStableSub_nonSStableGraph {n s r : ℕ} (hr : 1 ≤ r) :
    (((nonSStableGraph n s).toHypergraph.sStableSub s).kneserHypergraph r).chromaticNumber = 0 :=
  (Hypergraph.chromaticNumber_kneserHypergraph_eq_zero_iff hr).mpr
    (sStableSub_toHypergraph_nonSStableGraph_edgeSet n s)

/-- If `H : Hypergraph (Fin n)` has no `s`-stable hyperedges (`E(H.sStableSub s) = ∅`), then for
every `r : ℕ`,
`H.colorabilityDefect r ≤ (nonSStableGraph n s).toHypergraph.colorabilityDefect r`. -/
theorem colorabilityDefect_le_nonSStableGraph_of_sStableSub_edgeSet_eq_empty {n s : ℕ}
    {H : Hypergraph (Fin n)} (hE : E(H.sStableSub s) = ∅) (r : ℕ) :
    H.colorabilityDefect r ≤
      (nonSStableGraph n s).toHypergraph.colorabilityDefect r := by
  have hneH : H.HasNonemptyEdges := by
    rw [hasNonemptyEdges_iff_empty_notMem]
    intro hemp
    have : (∅ : Set (Fin n)) ∈ E(H.sStableSub s) :=
      mem_sStableSub_edgeSet_iff.mpr ⟨hemp, Set.isSStable_empty s⟩
    rw [hE] at this; exact this
  let F := (nonSStableGraph n s).toHypergraph
  obtain ⟨S, _, hScard, hcF⟩ :=
    exists_subset_ncard_eq_colorabilityDefect (SimpleGraph.hasNonemptyEdges_toHypergraph _) r
  let S' : Set (Fin n) := S ∩ V(H)
  have hS'card : S'.ncard ≤ S.ncard := Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite S)
  suffices hcH : (H.deleteVertices S').Colorable r by
    exact (colorabilityDefect_le_ncard_of_colorable Set.inter_subset_right hcH).trans
      (hS'card.trans_eq hScard)
  rcases Nat.eq_zero_or_pos r with rfl | _
  · have hVemp : V(F.deleteVertices S) = ∅ :=
      ((SimpleGraph.hasNonemptyEdges_toHypergraph _).of_isSubhypergraph
        (isSubhypergraph_deleteVertices F S)).colorable_zero_iff.mp hcF
    have hSuniv : S = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      by_contra hxS
      have hxV : x ∈ V(F.deleteVertices S) := ⟨Set.mem_univ x, hxS⟩
      rw [hVemp] at hxV; exact hxV
    have hS'eq : S' = V(H) := by simp [S', hSuniv]
    rw [hS'eq, deleteVertices_self_eq_bot hneH]
    exact bot_colorable 0
  · obtain ⟨c, hc⟩ := hcF
    let embed : V(H.deleteVertices S') → V(F.deleteVertices S) := fun v ↦
      ⟨v.1, Set.mem_univ v.1, fun hvS ↦ v.2.2 ⟨hvS, v.2.1⟩⟩
    refine ⟨fun v ↦ c (embed v), fun e he ↦ ?_⟩
    obtain ⟨heH, hdisj⟩ := mem_deleteVertices_edgeSet_iff.mp he
    have hnot_s : ¬ e.IsSStable s := fun hs ↦ by
      have hm : e ∈ E(H.sStableSub s) := mem_sStableSub_edgeSet_iff.mpr ⟨heH, hs⟩
      rw [hE] at hm; exact hm
    rw [Set.isSStable_iff] at hnot_s; push Not at hnot_s
    obtain ⟨x, hxe, y, hye, hxy, hfail⟩ := hnot_s
    have hadj : (nonSStableGraph n s).Adj x y := by
      rw [nonSStableGraph_adj_iff_abs]
      refine ⟨hxy, ?_⟩
      by_cases hlo : (s : ℤ) ≤ |(x.val : ℤ) - (y.val : ℤ)|
      · exact Or.inr (hfail hlo)
      · exact Or.inl (lt_of_not_ge hlo)
    have hpair_mem : ({x, y} : Set (Fin n)) ∈ E(F.deleteVertices S) := by
      rw [mem_deleteVertices_edgeSet_iff, SimpleGraph.mem_toHypergraph_edgeSet_iff]
      refine ⟨⟨x, y, hadj, rfl⟩, Set.disjoint_left.mpr fun z hz hzS ↦ ?_⟩
      have hze : z ∈ e := hz.elim (fun h ↦ h ▸ hxe) (fun h ↦ h ▸ hye)
      exact Set.disjoint_left.mp hdisj hze ⟨hzS, H.mem_vertexSet_of_mem_edgeSet heH hze⟩
    obtain ⟨u, hu_pair, v, hv_pair, hne_col⟩ := hc {x, y} hpair_mem
    have hue : u.1 ∈ e := hu_pair.elim (fun h ↦ h ▸ hxe) (fun h ↦ h ▸ hye)
    have hve : v.1 ∈ e := hv_pair.elim (fun h ↦ h ▸ hxe) (fun h ↦ h ▸ hye)
    let uH : V(H.deleteVertices S') :=
      ⟨u.1, H.mem_vertexSet_of_mem_edgeSet heH hue, fun hS' ↦ u.2.2 hS'.1⟩
    let vH : V(H.deleteVertices S') :=
      ⟨v.1, H.mem_vertexSet_of_mem_edgeSet heH hve, fun hS' ↦ v.2.2 hS'.1⟩
    exact ⟨uH, hue, vH, hve, hne_col⟩

/-- **Reduction to `ℱ_n^s` for spanning hypergraphs with nonempty hyperedges.** For `2 ≤ r`, there
exists a spanning hypergraph `H` on `Fin n` with nonempty hyperedges satisfying
`χ(KG^r(H_{s-stable})) = 0` and `k ≤ ⌈cd^r(H) / (r - 1)⌉₊` if and only if the graph `ℱ_n^s`
satisfies the same two conditions. -/
theorem exists_kneser_eq_zero_and_ceil_colorabilityDefect_ge_iff {r s k n : ℕ} (hr : 2 ≤ r) :
    (∃ H : Hypergraph (Fin n), V(H) = Set.univ ∧ H.HasNonemptyEdges ∧
        ((H.sStableSub s).kneserHypergraph r).chromaticNumber = 0 ∧
        k ≤ ⌈(H.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊) ↔
      (((nonSStableGraph n s).toHypergraph.sStableSub s).kneserHypergraph
          r).chromaticNumber = 0 ∧
        k ≤ ⌈((nonSStableGraph n s).toHypergraph.colorabilityDefect r : ℚ) /
          ((r : ℚ) - 1)⌉₊ := by
  constructor
  · rintro ⟨H, -, -, hchi0, hceil⟩
    have hE : E(H.sStableSub s) = ∅ :=
      (chromaticNumber_kneserHypergraph_eq_zero_iff (by omega)).mp hchi0
    have hcd := colorabilityDefect_le_nonSStableGraph_of_sStableSub_edgeSet_eq_empty hE r
    have hr_nn : (0 : ℚ) ≤ (r : ℚ) - 1 := by exact_mod_cast (show (0 : ℤ) ≤ (r : ℤ) - 1 by omega)
    refine ⟨chromaticNumber_kneserHypergraph_sStableSub_nonSStableGraph (by omega),
      hceil.trans (Nat.ceil_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcd) hr_nn))⟩
  · rintro ⟨hchi0, hceil⟩
    exact ⟨(nonSStableGraph n s).toHypergraph,
      SimpleGraph.toHypergraph_vertexSet _, SimpleGraph.hasNonemptyEdges_toHypergraph _,
      hchi0, hceil⟩

/-- **Unrestricted reduction to `ℱ_n^s` over all hypergraphs on `Fin n`.** For `2 ≤ r`, quantifying
over arbitrary `H : Hypergraph (Fin n)` without assuming `V(H) = Set.univ` or
`H.HasNonemptyEdges` yields the exact same equivalence with `ℱ_n^s`. -/
theorem exists_any_kneser_eq_zero_and_ceil_colorabilityDefect_ge_iff {r s k n : ℕ} (hr : 2 ≤ r) :
    (∃ H : Hypergraph (Fin n),
        ((H.sStableSub s).kneserHypergraph r).chromaticNumber = 0 ∧
        k ≤ ⌈(H.colorabilityDefect r : ℚ) / ((r : ℚ) - 1)⌉₊) ↔
      (((nonSStableGraph n s).toHypergraph.sStableSub s).kneserHypergraph
          r).chromaticNumber = 0 ∧
        k ≤ ⌈((nonSStableGraph n s).toHypergraph.colorabilityDefect r : ℚ) /
          ((r : ℚ) - 1)⌉₊ := by
  constructor
  · rintro ⟨H, hchi0, hceil⟩
    have hE : E(H.sStableSub s) = ∅ :=
      (chromaticNumber_kneserHypergraph_eq_zero_iff (by omega)).mp hchi0
    have hcd := colorabilityDefect_le_nonSStableGraph_of_sStableSub_edgeSet_eq_empty hE r
    have hr_nn : (0 : ℚ) ≤ (r : ℚ) - 1 := by exact_mod_cast (show (0 : ℤ) ≤ (r : ℤ) - 1 by omega)
    refine ⟨chromaticNumber_kneserHypergraph_sStableSub_nonSStableGraph (by omega),
      hceil.trans (Nat.ceil_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcd) hr_nn))⟩
  · rintro ⟨hchi0, hceil⟩
    exact ⟨(nonSStableGraph n s).toHypergraph, hchi0, hceil⟩

end Reduction

/-! ### 3. Independence Number and Chromatic Number of `ℱ_n^s` -/

section ChromaticNumberNonSStableGraph

/-- A subset `I : Set (Fin n)` is independent in `nonSStableGraph n s` if and only if `I` is
`s`-stable in `Fin n`. -/
theorem isIndepSet_nonSStableGraph_iff_isSStable {n s : ℕ} {I : Set (Fin n)} :
    (nonSStableGraph n s).IsIndepSet I ↔ I.IsSStable s := by
  constructor
  · intro hI x hx y hy hxy
    have hnot_adj : ¬ (nonSStableGraph n s).Adj x y := hI hx hy hxy
    rw [nonSStableGraph_adj, not_and, not_not] at hnot_adj
    exact (isSStable_pair_iff hxy).mp (hnot_adj hxy)
  · intro hI x hx y hy _ hadj
    exact hadj.2 (hI.subset (fun z hz ↦ hz.elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ hy)))

/-- **Independence number of `nonSStableGraph n s`.** When `2 ≤ a`, `2 ≤ s`, `n = a * s + b`, and
`b ≤ s - 1`, `(nonSStableGraph n s).indepNum = a`. -/
theorem indepNum_nonSStableGraph {n a s b : ℕ} (ha : 2 ≤ a) (hs : 2 ≤ s)
    (hn : n = a * s + b) (hb : b ≤ s - 1) :
    (nonSStableGraph n s).indepNum = a := by
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := (nonSStableGraph n s).exists_isNIndepSet_indepNum
    have hIs : I.IsSStable s :=
      Finset.coe_isSStable.mp (isIndepSet_nonSStableGraph_iff_isSStable.mp hI.isIndepSet)
    rw [← hI.card_eq]
    by_cases hcard2 : 2 ≤ I.card
    · have hmul := Finset.mul_le_of_isSStable hIs hcard2
      have hlt : n < (a + 1) * s := by rw [Nat.add_one_mul]; omega
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right (hmul.trans_lt hlt))
    · omega
  · have hf_lt : ∀ k : Fin a, (k.val + 1) * s - 1 < n := fun k ↦ by
      have hk : k.val + 1 ≤ a := k.isLt
      have hle : (k.val + 1) * s ≤ a * s := Nat.mul_le_mul_right s hk
      have hpos : 1 ≤ (k.val + 1) * s := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    let f : Fin a → Fin n := fun k ↦ ⟨(k.val + 1) * s - 1, hf_lt k⟩
    have hf_inj : Function.Injective f := fun k₁ k₂ hEq ↦ by
      have hval : (k₁.val + 1) * s - 1 = (k₂.val + 1) * s - 1 := Fin.mk.inj hEq
      have hp₁ : 1 ≤ (k₁.val + 1) * s := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hp₂ : 1 ≤ (k₂.val + 1) * s := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hmul : (k₁.val + 1) * s = (k₂.val + 1) * s := by omega
      have hk_eq : k₁.val + 1 = k₂.val + 1 := Nat.mul_right_cancel (by omega) hmul
      exact Fin.ext (by omega)
    let I₀ : Finset (Fin n) := Finset.univ.image f
    have hI₀_card : I₀.card = a := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    have hI₀_indep : (nonSStableGraph n s).IsIndepSet (I₀ : Set (Fin n)) := by
      rw [isIndepSet_nonSStableGraph_iff_isSStable, Set.isSStable_iff]
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨k₁, -, rfl⟩ := hx
      obtain ⟨k₂, -, rfl⟩ := hy
      have hk_ne : k₁.val ≠ k₂.val := fun h ↦ hxy (congrArg f (Fin.ext h))
      have hp₁ : 1 ≤ (k₁.val + 1) * s := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hp₂ : 1 ≤ (k₂.val + 1) * s := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hdiff : ((f k₁).val : ℤ) - ((f k₂).val : ℤ) =
          ((k₁.val : ℤ) - (k₂.val : ℤ)) * (s : ℤ) := by
        dsimp only [f]
        rw [Nat.cast_sub hp₁, Nat.cast_sub hp₂]
        push_cast; ring
      rw [hdiff, abs_mul, Nat.abs_cast]
      have h1 : (1 : ℤ) ≤ |(k₁.val : ℤ) - (k₂.val : ℤ)| := by rw [le_abs]; omega
      have h2 : |(k₁.val : ℤ) - (k₂.val : ℤ)| ≤ (a : ℤ) - 1 := by
        have := k₁.isLt; have := k₂.isLt; rw [abs_le]; omega
      refine ⟨by nlinarith, ?_⟩
      have hn_ge : (a : ℤ) * (s : ℤ) ≤ (n : ℤ) := by exact_mod_cast (show a * s ≤ n by omega)
      nlinarith
    exact hI₀_card ▸ hI₀_indep.card_le_indepNum

private lemma ceil_div_eq_div_or_succ {n a : ℕ} (ha : 1 ≤ a) :
    ⌈(n : ℚ) / (a : ℚ)⌉₊ = if n % a = 0 then n / a else n / a + 1 := by
  have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (show 0 < a by omega)
  have hdiv_mod := Nat.div_add_mod n a
  have hmod_lt := Nat.mod_lt n (by omega : 0 < a)
  split_ifs with h0
  · have hn_eq : n = a * (n / a) := by omega
    have hq : (n : ℚ) / (a : ℚ) = ((n / a : ℕ) : ℚ) := by
      rw [div_eq_iff ha_pos.ne', ← Nat.cast_mul, mul_comm, ← hn_eq]
    rw [hq, Nat.ceil_natCast]
  · refine le_antisymm ?_ ?_
    · rw [Nat.ceil_le, div_le_iff₀ ha_pos]
      have hle : n ≤ (n / a + 1) * a := by nlinarith
      exact_mod_cast hle
    · by_contra hlt
      have hle : ⌈(n : ℚ) / (a : ℚ)⌉₊ ≤ n / a := by omega
      rw [Nat.ceil_le, div_le_iff₀ ha_pos] at hle
      have hnat : n ≤ n / a * a := by exact_mod_cast hle
      have : a * (n / a) = n / a * a := mul_comm _ _
      omega

private lemma block_decomp {n a : ℕ} (ha : 1 ≤ a) (hq : 1 ≤ n / a) (x : Fin n) :
    let q := n / a
    let r₀ := n % a
    let bk := if x.val < r₀ * (q + 1) then x.val / (q + 1) else r₀ + (x.val - r₀ * (q + 1)) / q
    let off := if x.val < r₀ * (q + 1) then x.val % (q + 1) else (x.val - r₀ * (q + 1)) % q
    bk < a ∧ off < (if r₀ = 0 then q else q + 1) ∧ x.val = bk * q + min bk r₀ + off := by
  intro q r₀ bk off
  have hdiv_mod : a * q + r₀ = n := Nat.div_add_mod n a
  have hr₀_lt : r₀ < a := Nat.mod_lt n (by omega)
  dsimp only [bk, off]
  split_ifs with hpre h0 h0
  · exfalso; rw [h0, zero_mul] at hpre; exact Nat.not_lt_zero _ hpre
  · have hbk_lt_r₀ : x.val / (q + 1) < r₀ :=
      Nat.div_lt_of_lt_mul (by linarith : x.val < (q + 1) * r₀)
    refine ⟨hbk_lt_r₀.trans hr₀_lt, Nat.mod_lt _ (by omega), ?_⟩
    rw [min_eq_left hbk_lt_r₀.le]
    have hdm := Nat.div_add_mod x.val (q + 1)
    nlinarith
  · have hsub_add : x.val - r₀ * (q + 1) + r₀ * (q + 1) = x.val :=
      Nat.sub_add_cancel (Nat.le_of_not_lt hpre)
    have hz_lt : x.val - r₀ * (q + 1) < q * (a - r₀) := by
      have hx_lt := x.isLt
      rw [h0] at hdiv_mod ⊢
      simpa [mul_comm] using hx_lt.trans_eq hdiv_mod.symm
    have hdiv_lt : (x.val - r₀ * (q + 1)) / q < a - r₀ := Nat.div_lt_of_lt_mul hz_lt
    refine ⟨by omega, Nat.mod_lt _ (by omega), ?_⟩
    rw [min_eq_right (Nat.le_add_right r₀ _)]
    have hdm := Nat.div_add_mod (x.val - r₀ * (q + 1)) q
    nlinarith
  · have hsub_add : x.val - r₀ * (q + 1) + r₀ * (q + 1) = x.val :=
      Nat.sub_add_cancel (Nat.le_of_not_lt hpre)
    have hz_lt : x.val - r₀ * (q + 1) < q * (a - r₀) := by
      have hx_lt := x.isLt
      have hsplit : r₀ * (q + 1) + q * (a - r₀) = n := by
        have hsub : (a - r₀) * q + r₀ * q = a * q := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hr₀_lt.le]
        nlinarith
      omega
    have hdiv_lt : (x.val - r₀ * (q + 1)) / q < a - r₀ := Nat.div_lt_of_lt_mul hz_lt
    refine ⟨by omega, (Nat.mod_lt _ (by omega)).trans (Nat.lt_succ_self q), ?_⟩
    rw [min_eq_right (Nat.le_add_right r₀ _)]
    have hdm := Nat.div_add_mod (x.val - r₀ * (q + 1)) q
    nlinarith

/-- **Chromatic number of `nonSStableGraph n s`.** When `2 ≤ a`, `2 ≤ s`, `n = a * s + b`, and
`b ≤ s - 1`, `(nonSStableGraph n s).chromaticNumber = ⌈(n : ℚ) / (a : ℚ)⌉₊`. -/
theorem chromaticNumber_nonSStableGraph {n a s b : ℕ} (ha : 2 ≤ a) (hs : 2 ≤ s)
    (hn : n = a * s + b) (hb : b ≤ s - 1) :
    (nonSStableGraph n s).chromaticNumber = (⌈(n : ℚ) / (a : ℚ)⌉₊ : ℕ∞) := by
  have hindep := indepNum_nonSStableGraph ha hs hn hb
  refine le_antisymm ?_ ?_
  · suffices hcol : (nonSStableGraph n s).Colorable ⌈(n : ℚ) / (a : ℚ)⌉₊ from
      hcol.chromaticNumber_le
    let q := n / a
    let r₀ := n % a
    have hsq : s ≤ q := by
      have hle : a * s ≤ n := by omega
      calc s = (a * s) / a := (Nat.mul_div_cancel_left s (by omega)).symm
        _ ≤ n / a := Nat.div_le_div_right hle
    have hq1 : 1 ≤ q := by omega
    have hdiv_mod : a * q + r₀ = n := Nat.div_add_mod n a
    have hm_eq : ⌈(n : ℚ) / (a : ℚ)⌉₊ = if r₀ = 0 then q else q + 1 :=
      ceil_div_eq_div_or_succ (by omega)
    let off : Fin n → ℕ := fun x ↦
      if x.val < r₀ * (q + 1) then x.val % (q + 1) else (x.val - r₀ * (q + 1)) % q
    let bk : Fin n → ℕ := fun x ↦
      if x.val < r₀ * (q + 1) then x.val / (q + 1) else r₀ + (x.val - r₀ * (q + 1)) / q
    have hbd : ∀ x : Fin n, bk x < a ∧ off x < ⌈(n : ℚ) / (a : ℚ)⌉₊ ∧
        x.val = bk x * q + min (bk x) r₀ + off x := fun x ↦ by
      rw [hm_eq]; exact block_decomp (by omega) hq1 x
    refine ⟨SimpleGraph.Coloring.mk (fun x ↦ ⟨off x, (hbd x).2.1⟩) fun {x y} hadj hEq ↦ ?_⟩
    have hoff_eq : off x = off y := Fin.mk.inj hEq
    obtain ⟨hxy, hdist⟩ := nonSStableGraph_adj_iff_abs.mp hadj
    obtain ⟨hbk_x, -, hx_eq⟩ := hbd x
    obtain ⟨hbk_y, -, hy_eq⟩ := hbd y
    have hbk_ne : bk x ≠ bk y := fun h ↦ hxy (Fin.ext (by rw [hx_eq, hy_eq, h, hoff_eq]))
    have hgap : ∀ u v : Fin n, bk u < bk v → off u = off v →
        s ≤ v.val - u.val ∧ v.val - u.val ≤ n - s ∧ u.val ≤ v.val := by
      intro u v hlt_bk hoff_uv
      obtain ⟨hbku, -, hu_eq⟩ := hbd u
      obtain ⟨hbkv, -, hv_eq⟩ := hbd v
      have hmin_le : min (bk u) r₀ ≤ min (bk v) r₀ := min_le_min_right r₀ hlt_bk.le
      have hmin_r₀ : min (bk v) r₀ ≤ r₀ := min_le_right _ _
      have hmul_ge : q ≤ (bk v - bk u) * q := by
        simpa using Nat.mul_le_mul_right q (show 1 ≤ bk v - bk u by omega)
      have hmul_le : (bk v - bk u) * q ≤ (a - 1) * q :=
        Nat.mul_le_mul_right q (by omega)
      have hsub_mul : (bk v - bk u) * q + bk u * q = bk v * q := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hlt_bk.le]
      have ha_mul : (a - 1) * q + q = a * q := by
        calc (a - 1) * q + q = (a - 1 + 1) * q := by ring
          _ = a * q := by rw [Nat.sub_add_cancel (by omega)]
      refine ⟨by omega, by omega, by omega⟩
    rcases lt_or_gt_of_ne hbk_ne with hlt | hgt
    · obtain ⟨hlo, hhi, huv⟩ := hgap x y hlt hoff_eq
      rcases hdist with h1 | h2
      · rw [abs_lt] at h1; omega
      · rw [lt_abs] at h2; omega
    · obtain ⟨hlo, hhi, hvu⟩ := hgap y x hgt hoff_eq.symm
      rcases hdist with h1 | h2
      · rw [abs_lt] at h1; omega
      · rw [lt_abs] at h2; omega
  · rw [SimpleGraph.chromaticNumber_eq_biInf]
    simp only [le_iInf_iff, Set.mem_ofPred_eq, Nat.cast_le]
    intro m ⟨col⟩
    have hfib_le : ∀ i : Fin m, #{x : Fin n | col x = i} ≤ a := fun i ↦ by
      have hind : (nonSStableGraph n s).IsIndepSet ({x : Fin n | col x = i} : Finset (Fin n)) := by
        intro x hx y hy _ hadj
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy
        exact col.valid hadj (hx.2.trans hy.2.symm)
      exact hind.card_le_indepNum.trans_eq hindep
    have htot : n ≤ m * a := by
      have hsum := Finset.card_eq_sum_card_fiberwise (f := col) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      calc n = ∑ i : Fin m, #{x : Fin n | col x = i} := hsum
        _ ≤ ∑ _i : Fin m, a := Finset.sum_le_sum fun i _ ↦ hfib_le i
        _ = m * a := by simp
    have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (show 0 < a by omega)
    rw [Nat.ceil_le, div_le_iff₀ ha_pos]
    exact_mod_cast htot

end ChromaticNumberNonSStableGraph

end Papers.arxiv_2206_00836
