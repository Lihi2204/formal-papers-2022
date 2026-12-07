module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvin Y. Sukmadji, Umberto Martínez-Peñas,
   Frank R. Kschischang, "Zipper Codes", arXiv:2203.10120 (v2),
   https://arxiv.org/abs/2203.10120, DOI: https://doi.org/10.1109/JLT.2022.3193635. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10120.GraphStall

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zipper Codes: Edge-Peeling and Stall Pattern Size Bounds

This module formalizes Subsections 5.3–5.4 of Sukmadji, Martínez-Peñas, and Kschischang
(`arXiv:2203.10120v2`), covering iterative edge-peeling on error graphs and minimum stall pattern
size bounds:

1. **Edge-peeling operator and $(t + 1)$-core equivalence**: `inducedDegree`, `peelStep`,
   `peelIter`, `peeledCore` (termination `peelStep_peeledCore`, maximality
   `subset_peeledCore_of_minDegree`, confluence `peeledCore_confluence`, `(t + 1)`-core
   equivalence `peeledCore_nonempty_iff_hasNonemptyCore`, and correspondence with peeling
   low-error rows `isStallPattern_inducedErrorPattern_peeledCore`), together with the concrete
   double-error-correcting 7-error example `example2_fig12_witness`.
2. **Minimum stall pattern size bounds**: the quadratic lower bound `thm1_min_stall_size`
   (Theorem 1), the `(t + 2)`-clique characterization `prop1_min_stall_iff_clique`
   (Proposition 1), the 6-error minimal stall pattern witness `fig13_min_stall_witness` for
   `w = 1, m = 3, t = 2`, and the bounded parallel-edge generalization
   `thm2_bounded_parallel_edges_stall_size` (Theorem 2).

## Main declarations

- `Papers.arxiv_2203_10120.inducedDegree`, `Papers.arxiv_2203_10120.peelStep`,
  `Papers.arxiv_2203_10120.peelIter`, `Papers.arxiv_2203_10120.peeledCore`,
  `Papers.arxiv_2203_10120.peeledCore_confluence`,
  `Papers.arxiv_2203_10120.peeledCore_nonempty_iff_hasNonemptyCore`,
  `Papers.arxiv_2203_10120.inducedErrorPattern`,
  `Papers.arxiv_2203_10120.isStallPattern_inducedErrorPattern_peeledCore`,
  `Papers.arxiv_2203_10120.exists_subset_isStallPattern_iff_peeledCore_nonempty`.
- `Papers.arxiv_2203_10120.example2Zipper`, `Papers.arxiv_2203_10120.fig12ErrorPattern`,
  `Papers.arxiv_2203_10120.example2_fig12_witness`.
- `Papers.arxiv_2203_10120.thm1_min_stall_size`,
  `Papers.arxiv_2203_10120.thm1_min_stall_size_real`,
  `Papers.arxiv_2203_10120.prop1_min_stall_iff_clique`,
  `Papers.arxiv_2203_10120.fig13MinStallPattern`,
  `Papers.arxiv_2203_10120.fig13_min_stall_witness`,
  `Papers.arxiv_2203_10120.thm2_bounded_parallel_edges_stall_size`,
  `Papers.arxiv_2203_10120.thm2_bounded_parallel_edges_stall_size_real`.

## Source correspondence

- `main.tex` (, lines 890–1046):
  - Section 5.3 & Example 2 (lines 930–943, Fig. 12 ): `peelStep`,
    `peelIter`, `peeledCore`, `peeledCore_confluence`, `peeledCore_nonempty_iff_hasNonemptyCore`,
    `isStallPattern_inducedErrorPattern_peeledCore`, `example2_fig12_witness`.
  - Section 5.4, Theorem 1, Proposition 1 (,
    Fig. 13 ), and Theorem 2 (lines 1032–1040):
    `thm1_min_stall_size`, `prop1_min_stall_iff_clique`, `fig13_min_stall_witness`,
    `thm2_bounded_parallel_edges_stall_size`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2203_10120

open Finset Function ZipperCode
open scoped Graph

private lemma sigma_rowFin_ext {Z : ZipperCode} {p q : Σ i : ℕ, Fin (Z.rowLen i)}
    (h1 : p.1 = q.1) (h2 : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨i, j⟩; rcases q with ⟨i', j'⟩; dsimp only at h1 h2; subst h1
  exact congrArg (Sigma.mk i) (Fin.ext h2)

private lemma realPos_ext {Z : ZipperCode} {e₁ e₂ : Z.RealPos}
    (h1 : e₁.1.1 = e₂.1.1) (h2 : e₁.1.2.1 = e₂.1.2.1) : e₁ = e₂ :=
  Subtype.ext (sigma_rowFin_ext h1 h2)

private lemma card_filter_eq_card_filter_of_iff {α : Type*} (s : Finset α)
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] (h : ∀ x ∈ s, p x ↔ q x) :
    #(s.filter p) = #(s.filter q) :=
  Finset.card_bij (fun x _ ↦ x)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
       (h x (Finset.mem_filter.mp hx).1).mp (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ hxy ↦ hxy)
    (fun x hx ↦ ⟨x, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
       (h x (Finset.mem_filter.mp hx).1).mpr (Finset.mem_filter.mp hx).2⟩, rfl⟩)

/-! ### Edge-Peeling Operator and Core Equivalence -/

/-- Number of neighbors of `v` in `G` that lie inside `U`. -/
def inducedDegree {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (v : V) : ℕ := #(U.filter fun w ↦ G.Adj v w)

theorem inducedDegree_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (v : V) : inducedDegree G U v = #(U.filter fun w ↦ G.Adj v w) := rfl

theorem inducedDegree_mono {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {U₁ U₂ : Finset V} (hsub : U₁ ⊆ U₂) (v : V) : inducedDegree G U₁ v ≤ inducedDegree G U₂ v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hsub)

/-- One synchronous edge-peeling step on `U` at threshold `t`: retains vertices whose induced
degree inside `U` is at least `t + 1` (removing vertices of induced degree `≤ t`). -/
def peelStep {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (U : Finset V) : Finset V := U.filter fun v ↦ t + 1 ≤ inducedDegree G U v

theorem peelStep_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (U : Finset V) : peelStep G t U = U.filter fun v ↦ t + 1 ≤ inducedDegree G U v := rfl

@[simp] theorem mem_peelStep {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (U : Finset V) (v : V) :
    v ∈ peelStep G t U ↔ v ∈ U ∧ t + 1 ≤ inducedDegree G U v := by simp [peelStep]

theorem peelStep_subset {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (U : Finset V) : peelStep G t U ⊆ U := Finset.filter_subset _ U

theorem peelStep_mono {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) {U₁ U₂ : Finset V} (hsub : U₁ ⊆ U₂) : peelStep G t U₁ ⊆ peelStep G t U₂ := by
  intro v hv; rw [mem_peelStep] at hv ⊢
  exact ⟨hsub hv.1, hv.2.trans (inducedDegree_mono G hsub v)⟩

/-- Iterated edge-peeling `peelIter G t k U` applying `peelStep G t` `k` times to `U`. -/
def peelIter {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) : ℕ → Finset V → Finset V
  | 0, U => U
  | k + 1, U => peelIter G t k (peelStep G t U)

@[simp] theorem peelIter_zero {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (U : Finset V) : peelIter G t 0 U = U := rfl

theorem peelIter_succ_right {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (t k : ℕ) (U : Finset V) : peelIter G t (k + 1) U = peelStep G t (peelIter G t k U) := by
  induction k generalizing U with | zero => rfl | succ k ih => exact ih (peelStep G t U)

theorem peelIter_subset {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (t k : ℕ) (U : Finset V) : peelIter G t k U ⊆ U := by
  induction k generalizing U with
  | zero => exact Finset.Subset.rfl
  | succ k ih => exact (ih (peelStep G t U)).trans (peelStep_subset G t U)

theorem peelIter_mono {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (t k : ℕ) {U₁ U₂ : Finset V} (hsub : U₁ ⊆ U₂) : peelIter G t k U₁ ⊆ peelIter G t k U₂ := by
  induction k generalizing U₁ U₂ with
  | zero => exact hsub
  | succ k ih => exact ih (peelStep_mono G t hsub)

/-- The stabilized `(t + 1)`-core `peeledCore G t U` obtained after `U.card` peeling rounds. -/
def peeledCore {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (U : Finset V) : Finset V := peelIter G t U.card U

theorem peeledCore_subset {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (U : Finset V) : peeledCore G t U ⊆ U := peelIter_subset G t U.card U

private lemma peelIter_card_or_fixed {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (t k : ℕ) (U : Finset V) :
    (peelIter G t k U).card + k ≤ U.card ∨ peelStep G t (peelIter G t k U) = peelIter G t k U := by
  induction k with
  | zero => exact Or.inl (by simp)
  | succ k ih =>
    rcases ih with hcard | hfix
    · by_cases hstep : peelStep G t (peelIter G t k U) = peelIter G t k U
      · right; rw [peelIter_succ_right, hstep, hstep]
      · left; have hlt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨peelStep_subset G t _, hstep⟩)
        rw [peelIter_succ_right]; omega
    · right; rw [peelIter_succ_right, hfix, hfix]

/-- Iterated peeling terminates in at most `U.card` steps: `peeledCore G t U` is a fixed point
of `peelStep G t`. -/
@[simp] theorem peelStep_peeledCore {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (U : Finset V) : peelStep G t (peeledCore G t U) = peeledCore G t U := by
  rcases peelIter_card_or_fixed G t U.card U with hcard | hfix
  · have hzero : (peeledCore G t U).card = 0 := by
      change (peelIter G t U.card U).card = 0; omega
    rw [Finset.card_eq_zero.mp hzero]; simp [peelStep]
  · exact hfix

theorem peelIter_eq_peeledCore_of_le {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) {k : ℕ} (U : Finset V) (hk : U.card ≤ k) :
    peelIter G t k U = peeledCore G t U := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, peelIter_succ_right, ih (Nat.le_add_right U.card d), peelStep_peeledCore]

/-- Every vertex in `peeledCore G t U` has induced degree at least `t + 1`. -/
theorem forall_inducedDegree_peeledCore {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (U : Finset V) :
    ∀ v ∈ peeledCore G t U, t + 1 ≤ inducedDegree G (peeledCore G t U) v := fun v hv ↦ by
  rw [← peelStep_peeledCore G t U, mem_peelStep] at hv; exact hv.2

/-- Maximality of `peeledCore G t U`: every subset `W ⊆ U` in which every vertex has at least
`t + 1` neighbors in `W` is contained in `peeledCore G t U`. -/
theorem subset_peeledCore_of_minDegree {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) {W U : Finset V} (hsub : W ⊆ U)
    (hdeg : ∀ v ∈ W, t + 1 ≤ inducedDegree G W v) : W ⊆ peeledCore G t U := by
  have hfix : peelStep G t W = W := by
    ext v; rw [mem_peelStep]; exact ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, hdeg v hv⟩⟩
  have hiter : ∀ k, peelIter G t k W = W := fun k ↦ by
    induction k with | zero => rfl | succ k ih => rw [peelIter_succ_right, ih, hfix]
  calc W = peelIter G t U.card W := (hiter U.card).symm
    _ ⊆ peelIter G t U.card U := peelIter_mono G t U.card hsub
    _ = peeledCore G t U := rfl

/-- Confluence of sequential or batch edge-peeling: any subset `W ⊆ U` obtained by repeatedly
removing vertices of current induced degree `≤ t` until all remaining vertices have induced degree
`≥ t + 1` equals `peeledCore G t U`. -/
theorem peeledCore_confluence {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (U : Finset V) {m : ℕ} (seq : ℕ → Finset V) (h0 : seq 0 = U)
    (hstep : ∀ k < m, seq (k + 1) ⊆ seq k ∧
      ∀ v ∈ seq k, v ∉ seq (k + 1) → inducedDegree G (seq k) v ≤ t)
    (hmin : ∀ v ∈ seq m, t + 1 ≤ inducedDegree G (seq m) v) : seq m = peeledCore G t U := by
  have hsub_U : ∀ k ≤ m, seq k ⊆ U := fun k hk ↦ by
    induction k with
    | zero => rw [h0]
    | succ k ih => exact (hstep k hk).1.trans (ih (Nat.le_of_succ_le hk))
  have hcore_sub : ∀ k ≤ m, peeledCore G t U ⊆ seq k := fun k hk ↦ by
    induction k with
    | zero => rw [h0]; exact peeledCore_subset G t U
    | succ k ih =>
      intro v hv; by_contra hv_not
      have hle := (hstep k hk).2 v (ih (Nat.le_of_succ_le hk) hv) hv_not
      have hge1 := forall_inducedDegree_peeledCore G t U v hv
      have hge2 := inducedDegree_mono G (ih (Nat.le_of_succ_le hk)) v
      omega
  exact Finset.Subset.antisymm
    (subset_peeledCore_of_minDegree G t (hsub_U m le_rfl) hmin) (hcore_sub m le_rfl)

/-- `peeledCore G t U` is nonempty if and only if the induced subgraph `G.induce U` has a
nonempty `(t + 1)`-core. -/
theorem peeledCore_nonempty_iff_hasNonemptyCore {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (U : Finset V) :
    (peeledCore G t U).Nonempty ↔ (G.induce (U : Set V)).HasNonemptyCore (t + 1) := by
  rw [SimpleGraph.hasNonemptyCore_iff_exists_set_ncard]
  constructor
  · rintro ⟨v₀, hv₀⟩
    let C : Set (U : Set V) := {v : (U : Set V) | v.1 ∈ peeledCore G t U}
    refine ⟨C, ⟨⟨v₀, Finset.mem_coe.mpr (peeledCore_subset G t U hv₀)⟩, hv₀⟩, fun v hv ↦ ?_⟩
    have himg : Subtype.val '' {w ∈ C | (G.induce (U : Set V)).Adj v w} =
        ((peeledCore G t U).filter fun w ↦ G.Adj v.1 w : Finset V) := by
      ext w
      simp only [Set.mem_image, Set.mem_ofPred_eq, SimpleGraph.induce_adj, Subtype.exists,
        Finset.mem_coe, Finset.mem_filter, C]
      constructor
      · rintro ⟨_, _, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨w, Finset.mem_coe.mp (peeledCore_subset G t U h1), ⟨h1, h2⟩, rfl⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset]
    exact forall_inducedDegree_peeledCore G t U v.1 hv
  · rintro ⟨C, ⟨v₀, hv₀⟩, hdeg⟩; classical
    let W : Finset V := C.toFinset.image Subtype.val
    have hWU : W ⊆ U := fun w hw ↦ by
      obtain ⟨w', _, rfl⟩ := Finset.mem_image.mp hw; exact Finset.mem_coe.mp w'.2
    have hWdeg : ∀ v ∈ W, t + 1 ≤ inducedDegree G W v := fun v hv ↦ by
      obtain ⟨v', hv'C, rfl⟩ := Finset.mem_image.mp hv
      have h1 := hdeg v' (Set.mem_toFinset.mp hv'C)
      have himg : Subtype.val '' {w ∈ C | (G.induce (U : Set V)).Adj v' w} =
          (W.filter fun w ↦ G.Adj v'.1 w : Finset V) := by
        ext w
        simp only [Set.mem_image, Set.mem_sep_iff, SimpleGraph.induce_adj, Subtype.exists,
          Finset.mem_coe, Finset.mem_image, Finset.mem_filter, W]
        constructor
        · rintro ⟨w', hU, ⟨hC, hadj⟩, rfl⟩; exact ⟨⟨w', hU, Set.mem_toFinset.mpr hC, rfl⟩, hadj⟩
        · rintro ⟨⟨w', hU, hC, rfl⟩, hadj⟩; exact ⟨w', hU, ⟨Set.mem_toFinset.mp hC, hadj⟩, rfl⟩
      rwa [← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
        Set.ncard_coe_finset] at h1
    exact ⟨v₀.1, subset_peeledCore_of_minDegree G t hWU hWdeg
      (Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr hv₀))⟩

/-- Restriction of an error pattern `S` to edges whose both endpoints lie in row set `U`. -/
noncomputable def inducedErrorPattern (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (S : Finset Z.RealPos) (U : Finset ℕ) : Finset Z.RealPos :=
  S.filter fun s ↦ s.1.1 ∈ U ∧ (realPreimage hbij s.1.1 s.1.2 s.2).1 ∈ U

@[simp] theorem mem_inducedErrorPattern (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (S : Finset Z.RealPos) (U : Finset ℕ) (s : Z.RealPos) :
    s ∈ inducedErrorPattern Z hbij S U ↔
      s ∈ S ∧ s.1.1 ∈ U ∧ (realPreimage hbij s.1.1 s.1.2 s.2).1 ∈ U := by
  simp [inducedErrorPattern]

theorem inducedErrorPattern_subset (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (S : Finset Z.RealPos) (U : Finset ℕ) :
    inducedErrorPattern Z hbij S U ⊆ S := Finset.filter_subset _ S

theorem inducedErrorPattern_affectedRows (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (S : Finset Z.RealPos) : inducedErrorPattern Z hbij S (affectedRows Z hbij S) = S := by
  ext s; rw [mem_inducedErrorPattern]
  exact ⟨fun h ↦ h.1, fun hs ↦ ⟨hs, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs),
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)⟩⟩

/-- For `i ∈ U`, the row error count of `inducedErrorPattern Z hbij S U` equals the induced degree
of `i` inside `U` in `errorSimpleGraph Z hbij S`. -/
theorem rowErrorCount_inducedErrorPattern (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (hsc : Z.IsScattering)
    (S : Finset Z.RealPos) (U : Finset ℕ) {i : ℕ} (hi : i ∈ U) :
    rowErrorCount Z hbij (inducedErrorPattern Z hbij S U) i =
      inducedDegree (errorSimpleGraph Z hbij S) U i := by
  rw [← errorSimpleGraph_degree_eq_rowErrorCount Z hbij hsc,
    ← SimpleGraph.card_neighborFinset_eq_degree, inducedDegree_def]
  refine Finset.card_bij (fun w _ ↦ w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ h) (fun w hw ↦ ?_)
  · simp only [SimpleGraph.mem_neighborFinset, errorSimpleGraph_adj, mem_inducedErrorPattern] at hw
    obtain ⟨hne, e, ⟨heS, he1, he2⟩, hlink⟩ := hw
    refine Finset.mem_filter.mpr ⟨?_, hne, e, heS, hlink⟩
    rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  · obtain ⟨hwU, hne, e, heS, hlink⟩ := Finset.mem_filter.mp hw
    refine ⟨w, ?_, rfl⟩
    simp only [SimpleGraph.mem_neighborFinset, errorSimpleGraph_adj, mem_inducedErrorPattern]
    refine ⟨hne, e, ⟨heS, ?_, ?_⟩, hlink⟩
    · rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    · rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption

/-- One edge-peeling step on `U` in `errorSimpleGraph Z hbij S` retains exactly those rows in `U`
with at least `t + 1` remaining errors in `inducedErrorPattern Z hbij S U`. -/
theorem peelStep_errorSimpleGraph_eq (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (hsc : Z.IsScattering)
    (S : Finset Z.RealPos) (t : ℕ) (U : Finset ℕ) :
    peelStep (errorSimpleGraph Z hbij S) t U =
      U.filter fun i ↦ t + 1 ≤ rowErrorCount Z hbij (inducedErrorPattern Z hbij S U) i := by
  ext i; rw [mem_peelStep, Finset.mem_filter]
  exact and_congr_right fun hi ↦ by rw [rowErrorCount_inducedErrorPattern Z hbij hsc S U hi]

/-- The error pattern induced on the stabilized `(t + 1)`-core `peeledCore` is a `t`-stall
pattern whenever it is nonempty, and it contains every `t`-stall subpattern `S' ⊆ S`. -/
theorem isStallPattern_inducedErrorPattern_peeledCore (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (hsc : Z.IsScattering)
    (t : ℕ) (S : Finset Z.RealPos) :
    let Ucore := peeledCore (errorSimpleGraph Z hbij S) t (affectedRows Z hbij S)
    let Score := inducedErrorPattern Z hbij S Ucore
    (Score.Nonempty → IsStallPattern Z hbij t Score) ∧
      (∀ S' ⊆ S, IsStallPattern Z hbij t S' → S' ⊆ Score) := by
  dsimp only
  let Ucore := peeledCore (errorSimpleGraph Z hbij S) t (affectedRows Z hbij S)
  let Score := inducedErrorPattern Z hbij S Ucore
  have haff_sub : affectedRows Z hbij Score ⊆ Ucore := fun i hi ↦ by
    rw [mem_affectedRows] at hi
    rcases hi with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact ((mem_inducedErrorPattern Z hbij S Ucore s).mp hs).2.1
    · exact ((mem_inducedErrorPattern Z hbij S Ucore s).mp hs).2.2
  refine ⟨fun hne ↦ ⟨hne, fun i hi ↦ ?_⟩, fun S' hS'S hstall ↦ ?_⟩
  · have hiU : i ∈ Ucore := haff_sub hi
    rw [rowErrorCount_inducedErrorPattern Z hbij hsc S Ucore hiU]
    exact forall_inducedDegree_peeledCore (errorSimpleGraph Z hbij S) t
      (affectedRows Z hbij S) i hiU
  · have hWsub : affectedRows Z hbij S' ⊆ affectedRows Z hbij S := fun i hi ↦ by
      rw [mem_affectedRows] at hi ⊢
      rcases hi with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact Or.inl ⟨s, hS'S hs, rfl⟩
      · exact Or.inr ⟨s, hS'S hs, rfl⟩
    have hWdeg : ∀ i ∈ affectedRows Z hbij S',
        t + 1 ≤ inducedDegree (errorSimpleGraph Z hbij S) (affectedRows Z hbij S') i := by
      intro i hi; have hi1 := hstall.2 i hi
      rw [← inducedErrorPattern_affectedRows Z hbij S',
        rowErrorCount_inducedErrorPattern Z hbij hsc S' (affectedRows Z hbij S') hi] at hi1
      refine hi1.trans (Finset.card_le_card fun w hw ↦ ?_)
      rw [Finset.mem_filter] at hw ⊢
      obtain ⟨e, heS', hlink⟩ := hw.2.2; exact ⟨hw.1, hw.2.1, e, hS'S heS', hlink⟩
    have hcore_sub := subset_peeledCore_of_minDegree (errorSimpleGraph Z hbij S) t hWsub hWdeg
    intro s hs; rw [mem_inducedErrorPattern]
    exact ⟨hS'S hs, hcore_sub (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)),
      hcore_sub (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))⟩

theorem exists_subset_isStallPattern_iff_peeledCore_nonempty (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (hsc : Z.IsScattering)
    (t : ℕ) (S : Finset Z.RealPos) :
    (∃ S' ⊆ S, IsStallPattern Z hbij t S') ↔
      (peeledCore (errorSimpleGraph Z hbij S) t (affectedRows Z hbij S)).Nonempty := by
  have hmain := isStallPattern_inducedErrorPattern_peeledCore Z hbij hsc t S
  let Ucore := peeledCore (errorSimpleGraph Z hbij S) t (affectedRows Z hbij S)
  let Score := inducedErrorPattern Z hbij S Ucore
  constructor
  · rintro ⟨S', hS'S, hstall⟩; obtain ⟨s, hs⟩ := hstall.1
    exact ⟨s.1.1, ((mem_inducedErrorPattern Z hbij S Ucore s).mp (hmain.2 S' hS'S hstall hs)).2.1⟩
  · rintro ⟨v, hv⟩
    have hdeg : t + 1 ≤ inducedDegree (errorSimpleGraph Z hbij S) Ucore v :=
      forall_inducedDegree_peeledCore (errorSimpleGraph Z hbij S) t (affectedRows Z hbij S) v hv
    have hpos : 0 < inducedDegree (errorSimpleGraph Z hbij S) Ucore v := by omega
    rw [inducedDegree_def] at hpos
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    obtain ⟨hwU, _, e, heS, hlink⟩ := Finset.mem_filter.mp hw
    have heScore : e ∈ Score := by
      rw [mem_inducedErrorPattern]
      rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨heS, by assumption, by assumption⟩
    exact ⟨Score, inducedErrorPattern_subset Z hbij S Ucore, hmain.1 ⟨e, heScore⟩⟩

/-! ### Example 2 and Figure 12 Witness -/

/-- Finite permutation on virtual positions `(i, j)` realizing the `example2Zipper` interleaver. -/
def ex2Map (i j : ℕ) : ℕ × ℕ :=
  match i, j with
  | 3, 1 => (2, 0) | 2, 0 => (3, 1) | 6, 7 => (5, 3) | 5, 3 => (6, 4) | 6, 4 => (5, 1)
  | 5, 1 => (6, 2) | 6, 2 => (6, 7) | 6, 3 => (10, 5) | 10, 5 => (6, 1) | 6, 1 => (6, 3)
  | 8, 6 => (9, 7) | 9, 7 => (8, 6) | 8, 0 => (11, 4) | 11, 4 => (8, 1) | 8, 1 => (8, 0)
  | 8, 2 => (9, 5) | 9, 5 => (8, 4) | 8, 4 => (8, 2) | i, j => (i, j)

/-- Inverse of `ex2Map` on virtual positions `(i, j)`. -/
def ex2MapInv (i j : ℕ) : ℕ × ℕ :=
  match i, j with
  | 2, 0 => (3, 1) | 3, 1 => (2, 0) | 5, 3 => (6, 7) | 6, 4 => (5, 3) | 5, 1 => (6, 4)
  | 6, 2 => (5, 1) | 6, 7 => (6, 2) | 10, 5 => (6, 3) | 6, 1 => (10, 5) | 6, 3 => (6, 1)
  | 9, 7 => (8, 6) | 8, 6 => (9, 7) | 11, 4 => (8, 0) | 8, 1 => (11, 4) | 8, 0 => (8, 1)
  | 9, 5 => (8, 2) | 8, 4 => (9, 5) | 8, 2 => (8, 4) | i, j => (i, j)

private lemma ex2Map_eq_self_of_ge12 {i j : ℕ} (hi : 12 ≤ i) :
    ex2Map i j = (i, j) ∧ ex2MapInv i j = (i, j) := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    first | omega | exact ⟨rfl, rfl⟩

lemma ex2Map_inv_props (i : ℕ) (j : Fin 8) :
    (ex2Map i j.1).2 < 8 ∧ ex2MapInv (ex2Map i j.1).1 (ex2Map i j.1).2 = (i, j.1) ∧
      (ex2MapInv i j.1).2 < 8 ∧ ex2Map (ex2MapInv i j.1).1 (ex2MapInv i j.1).2 = (i, j.1) ∧
      ((ex2Map i j.1).1 : ℤ) - (ex2Map i j.1).2 - 1 < i := by
  by_cases hi : i < 12
  · exact (by decide : ∀ (a : Fin 12) (b : Fin 8), (ex2Map a.1 b.1).2 < 8 ∧
      ex2MapInv (ex2Map a.1 b.1).1 (ex2Map a.1 b.1).2 = (a.1, b.1) ∧
      (ex2MapInv a.1 b.1).2 < 8 ∧
      ex2Map (ex2MapInv a.1 b.1).1 (ex2MapInv a.1 b.1).2 = (a.1, b.1) ∧
      ((ex2Map a.1 b.1).1 : ℤ) - (ex2Map a.1 b.1).2 - 1 < a.1) ⟨i, hi⟩ j
  · obtain ⟨h1, h2⟩ := ex2Map_eq_self_of_ge12 (j := j.1) (Nat.le_of_not_lt hi)
    exact ⟨by rw [h1]; exact j.2, by rw [h1, h2], by rw [h2]; exact j.2,
      by rw [h2, h1], by rw [h1]; omega⟩

private lemma ex2Map_row_inj (i : ℕ) (j₁ j₂ : Fin 8)
    (h : ((ex2Map i j₁.1).1 : ℤ) - (ex2Map i j₁.1).2 - 1 =
      ((ex2Map i j₂.1).1 : ℤ) - (ex2Map i j₂.1).2 - 1) : j₁ = j₂ := by
  by_cases hi : i < 12
  · exact (by decide : ∀ (a : Fin 12) (b₁ b₂ : Fin 8),
      ((ex2Map a.1 b₁.1).1 : ℤ) - (ex2Map a.1 b₁.1).2 - 1 =
        ((ex2Map a.1 b₂.1).1 : ℤ) - (ex2Map a.1 b₂.1).2 - 1 → b₁ = b₂) ⟨i, hi⟩ j₁ j₂ h
  · rw [(ex2Map_eq_self_of_ge12 (Nat.le_of_not_lt hi)).1,
      (ex2Map_eq_self_of_ge12 (Nat.le_of_not_lt hi)).1] at h
    exact Fin.ext (by omega)

/-- Equivalence `Equiv.Perm (ℕ × Fin 8)` induced by `ex2Map` and `ex2MapInv`. -/
def ex2PermNat : Equiv.Perm (ℕ × Fin 8) where
  toFun p := ((ex2Map p.1 p.2.1).1, ⟨(ex2Map p.1 p.2.1).2, (ex2Map_inv_props p.1 p.2).1⟩)
  invFun p :=
    ((ex2MapInv p.1 p.2.1).1,
      ⟨(ex2MapInv p.1 p.2.1).2, (ex2Map_inv_props p.1 p.2).2.2.1⟩)
  left_inv p := by ext <;> simp [(ex2Map_inv_props p.1 p.2).2.1]
  right_inv p := by ext <;> simp [(ex2Map_inv_props p.1 p.2).2.2.2.1]

/-- Interleaver map `ℕ → ℕ → ℤ × ℕ` induced by `ex2Map`. -/
def ex2Interleaver (i j : ℕ) : ℤ × ℕ :=
  if j < 8 then let p := ex2Map i j; ((p.1 : ℤ) - p.2 - 1, 8 + p.2) else (-1, 0)

theorem ex2Interleaver_maps_to_real (i : ℕ) (j : Fin 16) (hj : j.1 < 8) :
    (ex2Interleaver i j.1).1 < 0 ∨
      ∃ (r : ℕ) (c : Fin 16), ex2Interleaver i j.1 = ((r : ℤ), c.1) ∧ ¬ (c.1 < 8) := by
  simp only [ex2Interleaver, hj, ↓reduceIte]
  have hlt8 : (ex2Map i j.1).2 < 8 := (ex2Map_inv_props i ⟨j.1, hj⟩).1
  by_cases hneg : ((ex2Map i j.1).1 : ℤ) - (ex2Map i j.1).2 - 1 < 0
  · exact Or.inl hneg
  · exact Or.inr ⟨(ex2Map i j.1).1 - (ex2Map i j.1).2 - 1, ⟨8 + (ex2Map i j.1).2, by omega⟩,
      Prod.ext (by dsimp only; omega) rfl, by dsimp only; omega⟩

/-- Bijective scattering zipper code of block length `16` with `8` virtual positions per row
induced by `ex2Interleaver`. -/
def example2Zipper : ZipperCode where
  rowLen _ := 16; code _ := ⊤; infoSet _ := Set.univ
  isInfoSet _ := TauCeti.isInformationSet_top
  virtualPos _ := {j : Fin 16 | j.1 < 8}; virtual_subset_info _ _ _ := Set.mem_univ _
  interleaver := ex2Interleaver
  interleaver_maps_to_real i j hj := ex2Interleaver_maps_to_real i j hj

theorem example2Zipper_bijective : example2Zipper.IsBijectiveInterleaver := by
  rw [isBijectiveInterleaver_def]; dsimp only [example2Zipper]
  intro r c hc; change ¬ (c.1 < 8) at hc; have hc16 : c.1 < 16 := c.2
  let c' : Fin 8 := ⟨c.1 - 8, by omega⟩; let q : ℕ × Fin 8 := (r + c'.1 + 1, c')
  let pre := ex2PermNat.symm q; have hpre_eq : ex2PermNat pre = q := ex2PermNat.apply_symm_apply q
  refine ⟨⟨pre.1, ⟨pre.2.1, by omega⟩⟩, ⟨pre.2.2, ?_⟩, ?_⟩
  · have hp1 : (ex2Map pre.1 pre.2.1).1 = q.1 := by
      change (ex2PermNat pre).1 = q.1; exact congrArg Prod.fst hpre_eq
    have hp2 : (ex2Map pre.1 pre.2.1).2 = q.2.1 := by
      change (ex2PermNat pre).2.1 = q.2.1; exact congrArg Fin.val (congrArg Prod.snd hpre_eq)
    simp only [ex2Interleaver, pre.2.2, ↓reduceIte, hp1, hp2]
    exact Prod.ext (by dsimp only [q, c']; omega) (by dsimp only [q, c']; omega)
  · rintro ⟨i', j'⟩ ⟨hj'_virt, hj'_eq⟩; change j'.1 < 8 at hj'_virt
    simp only [ex2Interleaver, hj'_virt, ↓reduceIte] at hj'_eq
    have hp1 := (Prod.ext_iff.mp hj'_eq).1; have hp2 := (Prod.ext_iff.mp hj'_eq).2
    have hperm_eq : ex2PermNat (i', ⟨j'.1, hj'_virt⟩) = q := by
      change ((ex2Map i' j'.1).1,
        (⟨(ex2Map i' j'.1).2, (ex2Map_inv_props i' ⟨j'.1, hj'_virt⟩).1⟩ : Fin 8)) = q
      exact Prod.ext (by dsimp only [q, c']; omega) (Fin.ext (by dsimp only [q, c']; omega))
    have hinj := ex2PermNat.injective (hperm_eq.trans hpre_eq.symm)
    have hi'_eq : i' = pre.1 := congrArg Prod.fst hinj
    have hj'_val : j'.1 = pre.2.1 := congrArg Fin.val (congrArg Prod.snd hinj)
    subst hi'_eq; exact Sigma.ext rfl (heq_of_eq (Fin.ext hj'_val))

theorem example2Zipper_scattering : example2Zipper.IsScattering := by
  rw [isScattering_iff_sameRow_inj]; refine ⟨?_, ?_⟩
  · rw [isStrictlyCausal_def]; intro i j hj; change j.1 < 8 at hj
    simp only [example2Zipper, ex2Interleaver, hj, ↓reduceIte]
    exact (ex2Map_inv_props i ⟨j.1, hj⟩).2.2.2.2
  · intro i j₁ j₂ hj₁ hj₂ _ heq; change j₁.1 < 8 at hj₁; change j₂.1 < 8 at hj₂
    simp only [example2Zipper, ex2Interleaver, hj₁, hj₂, ↓reduceIte] at heq
    exact Fin.ext (congrArg (@Fin.val 8) (ex2Map_row_inj i ⟨j₁.1, hj₁⟩ ⟨j₂.1, hj₂⟩ heq))

/-- Constructor for real positions `(r, c)` (`8 ≤ c < 16`) in `example2Zipper`. -/
def ex2RealPos (r c : ℕ) (hc8 : 8 ≤ c) (hc16 : c < 16) : example2Zipper.RealPos :=
  ⟨⟨r, ⟨c, hc16⟩⟩, not_lt.mpr hc8⟩

@[simp] theorem ex2RealPos_inj {r₁ c₁ r₂ c₂ : ℕ} {h1a h1b h2a h2b} :
    ex2RealPos r₁ c₁ h1a h1b = ex2RealPos r₂ c₂ h2a h2b ↔ r₁ = r₂ ∧ c₁ = c₂ :=
  ⟨fun h ↦ ⟨congrArg (fun x : example2Zipper.RealPos ↦ x.1.1) h,
    congrArg (fun x : example2Zipper.RealPos ↦ x.1.2.1) h⟩,
   by rintro ⟨rfl, rfl⟩; rfl⟩

/-- Error edge `a` (`(1, 8)`, linking rows `1` and `3`) in `example2Zipper`. -/
def fig12EdgeA : example2Zipper.RealPos := ex2RealPos 1 8 (by decide) (by decide)
/-- Error edge `b` (`(1, 11)`, linking rows `1` and `6`) in `example2Zipper`. -/
def fig12EdgeB : example2Zipper.RealPos := ex2RealPos 1 11 (by decide) (by decide)
/-- Error edge `c` (`(1, 15)`, linking rows `1` and `8`) in `example2Zipper`. -/
def fig12EdgeC : example2Zipper.RealPos := ex2RealPos 1 15 (by decide) (by decide)
/-- Error edge `d` (`(3, 9)`, linking rows `3` and `6`) in `example2Zipper`. -/
def fig12EdgeD : example2Zipper.RealPos := ex2RealPos 3 9 (by decide) (by decide)
/-- Error edge `e` (`(3, 13)`, linking rows `3` and `8`) in `example2Zipper`. -/
def fig12EdgeE : example2Zipper.RealPos := ex2RealPos 3 13 (by decide) (by decide)
/-- Error edge `f` (`(4, 13)`, linking rows `4` and `6`) in `example2Zipper`. -/
def fig12EdgeF : example2Zipper.RealPos := ex2RealPos 4 13 (by decide) (by decide)
/-- Error edge `g` (`(6, 12)`, linking rows `6` and `8`) in `example2Zipper`. -/
def fig12EdgeG : example2Zipper.RealPos := ex2RealPos 6 12 (by decide) (by decide)

/-- The 7-error pattern `{a, b, c, d, e, f, g}` on `example2Zipper`. -/
def fig12ErrorPattern : Finset example2Zipper.RealPos :=
  {fig12EdgeA, fig12EdgeB, fig12EdgeC, fig12EdgeD, fig12EdgeE, fig12EdgeF, fig12EdgeG}

private lemma fig12_preimage_row {r c i j : ℕ} (hc8 : 8 ≤ c) (hc16 : c < 16) (hj : j < 8)
    (hinter : example2Zipper.interleaver i j = ((r : ℤ), c) := by decide) :
    (realPreimage example2Zipper_bijective r ⟨c, hc16⟩ (not_lt.mpr hc8)).1 = i :=
  congrArg Sigma.fst (realPreimage_eq_of_interleaver_eq example2Zipper_bijective
    (j := (⟨j, by dsimp only [example2Zipper]; omega⟩ : Fin (example2Zipper.rowLen i)))
    hj hinter)

private lemma fig12_preimages :
    (realPreimage example2Zipper_bijective fig12EdgeA.1.1 fig12EdgeA.1.2 fig12EdgeA.2).1 = 3 ∧
    (realPreimage example2Zipper_bijective fig12EdgeB.1.1 fig12EdgeB.1.2 fig12EdgeB.2).1 = 6 ∧
    (realPreimage example2Zipper_bijective fig12EdgeC.1.1 fig12EdgeC.1.2 fig12EdgeC.2).1 = 8 ∧
    (realPreimage example2Zipper_bijective fig12EdgeD.1.1 fig12EdgeD.1.2 fig12EdgeD.2).1 = 6 ∧
    (realPreimage example2Zipper_bijective fig12EdgeE.1.1 fig12EdgeE.1.2 fig12EdgeE.2).1 = 8 ∧
    (realPreimage example2Zipper_bijective fig12EdgeF.1.1 fig12EdgeF.1.2 fig12EdgeF.2).1 = 6 ∧
    (realPreimage example2Zipper_bijective fig12EdgeG.1.1 fig12EdgeG.1.2 fig12EdgeG.2).1 = 8 :=
  ⟨fig12_preimage_row (i := 3) (j := 1) (by decide) (by decide) (by decide),
   fig12_preimage_row (i := 6) (j := 7) (by decide) (by decide) (by decide),
   fig12_preimage_row (i := 8) (j := 6) (by decide) (by decide) (by decide),
   fig12_preimage_row (i := 6) (j := 4) (by decide) (by decide) (by decide),
   fig12_preimage_row (i := 8) (j := 2) (by decide) (by decide) (by decide),
   fig12_preimage_row (i := 6) (j := 3) (by decide) (by decide) (by decide),
   fig12_preimage_row (i := 8) (j := 0) (by decide) (by decide) (by decide)⟩

private lemma fig12_errorSimpleGraph_adj_iff (u v : ℕ) :
    (errorSimpleGraph example2Zipper example2Zipper_bijective fig12ErrorPattern).Adj u v ↔
      u ≠ v ∧ s(u, v) ∈
        ({s(1, 3), s(1, 6), s(1, 8), s(3, 6), s(3, 8), s(4, 6), s(6, 8)} : Finset (Sym2 ℕ)) := by
  obtain ⟨ha, hb, hc, hd, he, hf, hg⟩ := fig12_preimages
  rw [errorSimpleGraph_adj]; refine and_congr_right fun _ ↦ ?_
  simp only [fig12ErrorPattern, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
    exists_eq_left, ha, hb, hc, hd, he, hf, hg]
  simp only [fig12EdgeA, fig12EdgeB, fig12EdgeC, fig12EdgeD, fig12EdgeE, fig12EdgeF, fig12EdgeG,
    ex2RealPos, Sym2.eq_iff]

private lemma fig12_inducedDegree_eq (U : Finset ℕ) (v : ℕ) :
    inducedDegree (errorSimpleGraph example2Zipper example2Zipper_bijective fig12ErrorPattern) U v =
      #(U.filter fun w ↦ v ≠ w ∧ s(v, w) ∈
        ({s(1, 3), s(1, 6), s(1, 8), s(3, 6), s(3, 8), s(4, 6), s(6, 8)} : Finset (Sym2 ℕ))) :=
  card_filter_eq_card_filter_of_iff U _ _ fun w _ ↦ fig12_errorSimpleGraph_adj_iff v w

/-- For a double-error-correcting (`t = 2`) constituent code on `example2Zipper`, the 7-error
pattern `fig12ErrorPattern` touches rows `{1, 3, 4, 6, 8}` with row error counts `3, 3, 1, 4, 3`
respectively; row `4` has only `1 ≤ 2` error and is peeled in one step, stabilizing at the
`4`-clique `{1, 3, 6, 8}` (the `3`-core of the error graph), and removing the edge incident to
row `4` leaves a 6-error `2`-stall pattern. -/
theorem example2_fig12_witness :
    let hbij := example2Zipper_bijective
    let S := fig12ErrorPattern; let G_S := errorSimpleGraph example2Zipper hbij S
    let V_S := affectedRows example2Zipper hbij S
    S.card = 7 ∧ V_S = {1, 3, 4, 6, 8} ∧
      rowErrorCount example2Zipper hbij S 1 = 3 ∧ rowErrorCount example2Zipper hbij S 3 = 3 ∧
      rowErrorCount example2Zipper hbij S 4 = 1 ∧ rowErrorCount example2Zipper hbij S 6 = 4 ∧
      rowErrorCount example2Zipper hbij S 8 = 3 ∧ ¬ IsStallPattern example2Zipper hbij 2 S ∧
      peelStep G_S 2 V_S = {1, 3, 6, 8} ∧ peeledCore G_S 2 V_S = {1, 3, 6, 8} ∧
      G_S.IsNClique 4 {1, 3, 6, 8} ∧ (zipperSimpleGraph example2Zipper).IsNClique 4 {1, 3, 6, 8} ∧
      IsStallPattern example2Zipper hbij 2 (S.erase fig12EdgeF) := by
  dsimp only
  set hbij := example2Zipper_bijective; set hsc := example2Zipper_scattering
  set S := fig12ErrorPattern; set G_S := errorSimpleGraph example2Zipper hbij S
  set V_S := affectedRows example2Zipper hbij S
  obtain ⟨ha, hb, hc, hd, he, hf, hg⟩ := fig12_preimages
  have hcard : S.card = 7 := by
    simp [S, fig12ErrorPattern, fig12EdgeA, fig12EdgeB, fig12EdgeC,
      fig12EdgeD, fig12EdgeE, fig12EdgeF, fig12EdgeG]
  have hVS : V_S = {1, 3, 4, 6, 8} := by
    simp only [V_S, affectedRows_def, S, fig12ErrorPattern, Finset.image_insert,
      Finset.image_singleton, ha, hb, hc, hd, he, hf, hg]; decide
  have hdeg_eq : ∀ v ∈ V_S, rowErrorCount example2Zipper hbij S v =
      #(V_S.filter fun w ↦ v ≠ w ∧ s(v, w) ∈
        ({s(1, 3), s(1, 6), s(1, 8), s(3, 6), s(3, 8), s(4, 6), s(6, 8)} :
          Finset (Sym2 ℕ))) := fun v hv ↦ by
    have h1 := rowErrorCount_inducedErrorPattern example2Zipper hbij hsc S V_S hv
    rwa [inducedErrorPattern_affectedRows, fig12_inducedDegree_eq] at h1
  have hr1 : rowErrorCount example2Zipper hbij S 1 = 3 := by
    rw [hdeg_eq 1 (by rw [hVS]; decide), hVS]; decide
  have hr3 : rowErrorCount example2Zipper hbij S 3 = 3 := by
    rw [hdeg_eq 3 (by rw [hVS]; decide), hVS]; decide
  have hr4 : rowErrorCount example2Zipper hbij S 4 = 1 := by
    rw [hdeg_eq 4 (by rw [hVS]; decide), hVS]; decide
  have hr6 : rowErrorCount example2Zipper hbij S 6 = 4 := by
    rw [hdeg_eq 6 (by rw [hVS]; decide), hVS]; decide
  have hr8 : rowErrorCount example2Zipper hbij S 8 = 3 := by
    rw [hdeg_eq 8 (by rw [hVS]; decide), hVS]; decide
  have hnot_stall : ¬ IsStallPattern example2Zipper hbij 2 S := by
    rintro ⟨_, hstall⟩; have h4 : 4 ∈ V_S := by rw [hVS]; decide
    have h4' := hstall 4 h4; omega
  have hpeel_eq : ∀ U : Finset ℕ, peelStep G_S 2 U =
      U.filter fun v ↦ 2 + 1 ≤ #(U.filter fun w ↦ v ≠ w ∧ s(v, w) ∈
        ({s(1, 3), s(1, 6), s(1, 8), s(3, 6), s(3, 8), s(4, 6), s(6, 8)} :
          Finset (Sym2 ℕ))) := fun U ↦ by
    ext v; rw [mem_peelStep, Finset.mem_filter, fig12_inducedDegree_eq]
  have hpeel1 : peelStep G_S 2 V_S = {1, 3, 6, 8} := by rw [hpeel_eq, hVS]; decide
  have hpeel2 : peelStep G_S 2 {1, 3, 6, 8} = {1, 3, 6, 8} := by rw [hpeel_eq]; decide
  have hcore : peeledCore G_S 2 V_S = {1, 3, 6, 8} := by
    rw [peeledCore, show V_S.card = 5 by rw [hVS]; decide]
    simp only [peelIter_succ_right, peelIter_zero, hpeel1, hpeel2]
  have hclique_GS : G_S.IsNClique 4 {1, 3, 6, 8} := by
    refine ⟨fun u hu v hv huv ↦ ?_, by decide⟩
    rw [fig12_errorSimpleGraph_adj_iff]; refine ⟨huv, ?_⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl huv | decide
  have hclique_Z : (zipperSimpleGraph example2Zipper).IsNClique 4 {1, 3, 6, 8} :=
    ⟨hclique_GS.1.mono (errorSimpleGraph_le_zipperSimpleGraph example2Zipper hbij hsc S),
      hclique_GS.2⟩
  have hstall_core : IsStallPattern example2Zipper hbij 2 (S.erase fig12EdgeF) := by
    have hcore_eq : inducedErrorPattern example2Zipper hbij S {1, 3, 6, 8} =
        S.erase fig12EdgeF := by
      ext e; rw [mem_inducedErrorPattern, Finset.mem_erase]
      by_cases he' : e ∈ S
      · simp only [he', true_and, and_true]
        simp only [S, fig12ErrorPattern, Finset.mem_insert, Finset.mem_singleton] at he'
        rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [ha, hb, hc, hd, he, hf, hg] <;>
          dsimp only [fig12EdgeA, fig12EdgeB, fig12EdgeC, fig12EdgeD,
            fig12EdgeE, fig12EdgeF, fig12EdgeG, ex2RealPos] <;>
          decide
      · simp [he']
    have hmain := (isStallPattern_inducedErrorPattern_peeledCore example2Zipper hbij hsc 2 S).1
    rw [hcore, hcore_eq] at hmain
    exact hmain ⟨fig12EdgeA, by simp [S, fig12ErrorPattern, fig12EdgeA, fig12EdgeF]⟩
  exact ⟨hcard, hVS, hr1, hr3, hr4, hr6, hr8, hnot_stall, hpeel1, hcore,
    hclique_GS, hclique_Z, hstall_core⟩

/-! ### Minimum Stall Pattern Size Bounds (Theorems 1–2, Proposition 1, Figure 13) -/

private lemma sum_stall_le_two_mul_card (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    {t : ℕ} {S : Finset Z.RealPos}
    (hdeg : ∀ i ∈ affectedRows Z hbij S, t + 1 ≤ rowErrorCount Z hbij S i) :
    (t + 1) * (affectedRows Z hbij S).card ≤ 2 * S.card := by
  calc (t + 1) * (affectedRows Z hbij S).card
      = ∑ _ ∈ affectedRows Z hbij S, (t + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ affectedRows Z hbij S, rowErrorCount Z hbij S i := Finset.sum_le_sum hdeg
    _ = 2 * S.card := sum_rowErrorCount_affectedRows Z hbij S

private lemma card_affectedRows_ge_of_mem (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (hsc : Z.IsScattering) {t : ℕ} {S : Finset Z.RealPos} {v : ℕ}
    (hv : v ∈ affectedRows Z hbij S) (hdeg : t + 1 ≤ rowErrorCount Z hbij S v) :
    t + 2 ≤ (affectedRows Z hbij S).card := by
  let G_S := errorSimpleGraph Z hbij S
  have hsub : insert v (G_S.neighborFinset v) ⊆ affectedRows Z hbij S := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hwN
    · exact hv
    · exact (errorSimpleGraph_adj_mem_affectedRows
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hwN)).2
  have hv_deg : t + 1 ≤ G_S.degree v := by
    rwa [errorSimpleGraph_degree_eq_rowErrorCount Z hbij hsc S v]
  calc t + 2 = (t + 1) + 1 := by omega
    _ ≤ #(G_S.neighborFinset v) + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    _ = #(insert v (G_S.neighborFinset v)) :=
      (Finset.card_insert_of_notMem (G_S.notMem_neighborFinset_self v)).symm
    _ ≤ (affectedRows Z hbij S).card := Finset.card_le_card hsub

/-- For a zipper code with a bijective and scattering interleaver map and error-correction radius
`t`, every `t`-stall pattern `S` satisfies `(t + 1) * (t + 2) ≤ 2 * S.card`. -/
theorem thm1_min_stall_size (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (hsc : Z.IsScattering) {t : ℕ} {S : Finset Z.RealPos}
    (hstall : IsStallPattern Z hbij t S) : (t + 1) * (t + 2) ≤ 2 * S.card := by
  obtain ⟨⟨e₀, he₀⟩, hdeg⟩ := hstall
  have hv₀ : e₀.1.1 ∈ affectedRows Z hbij S :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ he₀)
  exact (Nat.mul_le_mul_left (t + 1)
    (card_affectedRows_ge_of_mem Z hbij hsc hv₀ (hdeg e₀.1.1 hv₀))).trans
    (sum_stall_le_two_mul_card Z hbij hdeg)

/-- Real-valued minimum stall-size bound for bijective scattering zipper codes:
`((t + 1 : ℝ) * (t + 2)) / 2 ≤ S.card`. -/
theorem thm1_min_stall_size_real (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (hsc : Z.IsScattering) {t : ℕ} {S : Finset Z.RealPos}
    (hstall : IsStallPattern Z hbij t S) : ((t + 1 : ℝ) * (t + 2)) / 2 ≤ S.card := by
  have hnat : ((t + 1 : ℝ) * (t + 2)) ≤ 2 * (S.card : ℝ) := by
    exact_mod_cast thm1_min_stall_size Z hbij hsc hstall
  linarith

private lemma two_mul_card_filter_lt (K : Finset ℕ) :
    2 * #((K ×ˢ K).filter fun p : ℕ × ℕ ↦ p.1 < p.2) = K.card * K.card - K.card := by
  let P := (K ×ˢ K).filter fun p : ℕ × ℕ ↦ p.1 < p.2
  have hswap : P.image Prod.swap = (K ×ˢ K).filter fun p : ℕ × ℕ ↦ p.2 < p.1 := by
    ext ⟨x, y⟩; simp only [P, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl, rfl⟩; exact ⟨⟨hb, ha⟩, hab⟩
    · rintro ⟨⟨hx, hy⟩, hyx⟩; exact ⟨y, x, ⟨⟨hy, hx⟩, hyx⟩, rfl, rfl⟩
  have hdisj : Disjoint P (P.image Prod.swap) := by
    rw [Finset.disjoint_left, hswap]; rintro ⟨x, y⟩ h1 h2
    simp only [P, Finset.mem_filter] at h1 h2; omega
  have hunion : P ∪ P.image Prod.swap = K.offDiag := by
    rw [hswap]; ext ⟨x, y⟩
    simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
    · simp only [hx, hy, true_and]; omega
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
  have hoff := K.offDiag_card
  rw [← hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective P Prod.swap_injective, ← two_mul] at hoff
  exact hoff

/-- For a bijective and scattering zipper code, there exists a `t`-stall pattern of minimum size
`|S| = (t + 1)(t + 2)/2` if and only if `zipperSimpleGraph Z` contains a `(t + 2)`-clique. -/
theorem prop1_min_stall_iff_clique (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (hsc : Z.IsScattering) (t : ℕ) :
    (∃ S : Finset Z.RealPos, IsStallPattern Z hbij t S ∧ 2 * S.card = (t + 1) * (t + 2)) ↔
      (∃ K : Finset ℕ, (zipperSimpleGraph Z).IsNClique (t + 2) K) := by
  classical
  constructor
  · rintro ⟨S, hstall, hcard⟩
    let K := affectedRows Z hbij S; let G_S := errorSimpleGraph Z hbij S
    obtain ⟨⟨e₀, he₀⟩, hdeg⟩ := hstall
    have hv₀ : e₀.1.1 ∈ K := Finset.mem_union_left _ (Finset.mem_image_of_mem _ he₀)
    have hK_card : K.card = t + 2 := le_antisymm
      (Nat.le_of_mul_le_mul_left ((sum_stall_le_two_mul_card Z hbij hdeg).trans hcard.le)
        (Nat.succ_pos t))
      (card_affectedRows_ge_of_mem Z hbij hsc hv₀ (hdeg e₀.1.1 hv₀))
    refine ⟨K, fun u hu v hv huv ↦ ?_, hK_card⟩
    have hN_sub : G_S.neighborFinset u ⊆ K.erase u := fun w hw ↦ by
      have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      exact Finset.mem_erase.mpr ⟨hadj.ne.symm, (errorSimpleGraph_adj_mem_affectedRows hadj).2⟩
    have hN_card : (K.erase u).card ≤ #(G_S.neighborFinset u) := by
      rw [Finset.card_erase_of_mem hu, hK_card, SimpleGraph.card_neighborFinset_eq_degree,
        errorSimpleGraph_degree_eq_rowErrorCount Z hbij hsc S u]
      have h1 := hdeg u hu; omega
    have hN_eq : G_S.neighborFinset u = K.erase u := Finset.eq_of_subset_of_card_le hN_sub hN_card
    exact errorSimpleGraph_le_zipperSimpleGraph Z hbij hsc S
      ((SimpleGraph.mem_neighborFinset _ _ _).mp (hN_eq ▸ Finset.mem_erase.mpr ⟨huv.symm, hv⟩))
  · rintro ⟨K, hclique, hcard⟩
    let P := (K ×ˢ K).filter fun p : ℕ × ℕ ↦ p.1 < p.2
    have hadj_P : ∀ p ∈ P, ∃ e : Z.RealPos, (zipperMultigraph Z hbij).IsLink e p.1 p.2 := by
      intro p hp; obtain ⟨hpK, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpK
      exact (zipperSimpleGraph_adj_iff_multigraph Z hbij hsc p.1 p.2).mp (hclique hp1 hp2 hlt.ne)
    let S : Finset Z.RealPos := P.attach.image fun p ↦ (hadj_P p.1 p.2).choose
    have hS_inj : Function.Injective (fun p : P ↦ (hadj_P p.1 p.2).choose) := by
      rintro ⟨⟨u₁, v₁⟩, hp₁⟩ ⟨⟨u₂, v₂⟩, hp₂⟩ heq
      have hlink₁ := (hadj_P (u₁, v₁) hp₁).choose_spec
      have hlink₂ := (hadj_P (u₂, v₂) hp₂).choose_spec
      dsimp only at heq; rw [heq] at hlink₁
      rcases hlink₁.eq_and_eq_or_eq_and_eq hlink₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2)
          (lt_irrefl _)
    have htwo_mul : 2 * S.card = (t + 1) * (t + 2) := by
      rw [Finset.card_image_of_injective _ hS_inj, Finset.card_attach,
        card_filter_eq_card_filter_of_iff (K ×ˢ K) _ _ (fun _ _ ↦ Iff.rfl),
        two_mul_card_filter_lt, hcard]
      zify [show t + 2 ≤ (t + 2) * (t + 2) by nlinarith]; ring
    have hS_ne : S.Nonempty := by
      rw [← Finset.card_pos]
      have hpos : 0 < (t + 1) * (t + 2) := Nat.mul_pos (Nat.succ_pos t) (Nat.succ_pos (t + 1))
      omega
    have haff_sub : affectedRows Z hbij S ⊆ K := fun i hi ↦ by
      rw [mem_affectedRows] at hi
      rcases hi with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ <;>
      · obtain ⟨⟨⟨u, v⟩, hp⟩, _, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        have hlink := (hadj_P (u, v) hp).choose_spec; rw [zipperMultigraph_isLink] at hlink
        rcases hlink with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first | exact h1 ▸ hu | exact h2 ▸ hv
    refine ⟨S, ⟨hS_ne, fun u hu ↦ ?_⟩, htwo_mul⟩
    have huK : u ∈ K := haff_sub hu
    rw [← errorSimpleGraph_degree_eq_rowErrorCount Z hbij hsc S u,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    have hK_erase_sub : K.erase u ⊆ (errorSimpleGraph Z hbij S).neighborFinset u := by
      intro v hv; obtain ⟨hvu, hvK⟩ := Finset.mem_erase.mp hv
      rw [SimpleGraph.mem_neighborFinset, errorSimpleGraph_adj]; refine ⟨hvu.symm, ?_⟩
      rcases lt_or_gt_of_ne hvu.symm with huv | hvu_lt
      · have hp : (u, v) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huK, hvK⟩, huv⟩
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach P ⟨(u, v), hp⟩),
          (zipperMultigraph_isLink Z hbij _ u v).mp (hadj_P (u, v) hp).choose_spec⟩
      · have hp : (v, u) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvK, huK⟩, hvu_lt⟩
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach P ⟨(v, u), hp⟩),
          (zipperMultigraph_isLink Z hbij _ u v).mp (hadj_P (v, u) hp).choose_spec.symm⟩
    have hle := Finset.card_le_card hK_erase_sub
    rw [Finset.card_erase_of_mem huK, hcard] at hle; omega

/-- Constructor for real positions `(r, c)` (`3 ≤ c < 6`) in `tiledDiagZipper 3`. -/
def fig13RealPos (r c : ℕ) (hc3 : 3 ≤ c) (hc6 : c < 6) : (tiledDiagZipper 3).RealPos :=
  ⟨⟨r, ⟨c, hc6⟩⟩, not_lt.mpr hc3⟩

@[simp] theorem fig13RealPos_inj {r₁ c₁ r₂ c₂ : ℕ} {h1a h1b h2a h2b} :
    fig13RealPos r₁ c₁ h1a h1b = fig13RealPos r₂ c₂ h2a h2b ↔ r₁ = r₂ ∧ c₁ = c₂ :=
  ⟨fun h ↦ ⟨congrArg (fun x : (tiledDiagZipper 3).RealPos ↦ x.1.1) h,
    congrArg (fun x : (tiledDiagZipper 3).RealPos ↦ x.1.2.1) h⟩,
   by rintro ⟨rfl, rfl⟩; rfl⟩

/-- Concrete 6-error minimal stall pattern `{a, b, c, d, e, f}` for the `w = 1`, `m = 3` tiled
diagonal zipper code `tiledDiagZipper 3` with `t = 2`. -/
def fig13MinStallPattern : Finset (tiledDiagZipper 3).RealPos :=
  { fig13RealPos 0 3 (by decide) (by decide), fig13RealPos 0 4 (by decide) (by decide),
    fig13RealPos 0 5 (by decide) (by decide), fig13RealPos 1 3 (by decide) (by decide),
    fig13RealPos 1 4 (by decide) (by decide), fig13RealPos 2 3 (by decide) (by decide) }

private lemma fig13_preimage_row {r c i j : ℕ} (hc3 : 3 ≤ c) (hc6 : c < 6) (hj : j < 3)
    (hinter : (tiledDiagZipper 3).interleaver i j = ((r : ℤ), c) := by decide) :
    (realPreimage (tiledDiagZipper_bijective 3) r ⟨c, hc6⟩ (not_lt.mpr hc3)).1 = i :=
  congrArg Sigma.fst (realPreimage_eq_of_interleaver_eq (tiledDiagZipper_bijective 3)
    (j := (⟨j, by simp only [tiledDiagZipper_rowLen]; omega⟩ :
      Fin ((tiledDiagZipper 3).rowLen i)))
    hj hinter)

private lemma fig13_preimages :
    (realPreimage (tiledDiagZipper_bijective 3) 0 ⟨3, by decide⟩
      (by change ¬ (3 < 3); decide)).1 = 1 ∧
    (realPreimage (tiledDiagZipper_bijective 3) 0 ⟨4, by decide⟩
      (by change ¬ (4 < 3); decide)).1 = 2 ∧
    (realPreimage (tiledDiagZipper_bijective 3) 0 ⟨5, by decide⟩
      (by change ¬ (5 < 3); decide)).1 = 3 ∧
    (realPreimage (tiledDiagZipper_bijective 3) 1 ⟨3, by decide⟩
      (by change ¬ (3 < 3); decide)).1 = 2 ∧
    (realPreimage (tiledDiagZipper_bijective 3) 1 ⟨4, by decide⟩
      (by change ¬ (4 < 3); decide)).1 = 3 ∧
    (realPreimage (tiledDiagZipper_bijective 3) 2 ⟨3, by decide⟩
      (by change ¬ (3 < 3); decide)).1 = 3 :=
  ⟨fig13_preimage_row (i := 1) (j := 0) (by decide) (by decide) (by decide),
   fig13_preimage_row (i := 2) (j := 1) (by decide) (by decide) (by decide),
   fig13_preimage_row (i := 3) (j := 2) (by decide) (by decide) (by decide),
   fig13_preimage_row (i := 2) (j := 0) (by decide) (by decide) (by decide),
   fig13_preimage_row (i := 3) (j := 1) (by decide) (by decide) (by decide),
   fig13_preimage_row (i := 3) (j := 0) (by decide) (by decide) (by decide)⟩

/-- For `w = 1, m = 3, t = 2`, `fig13MinStallPattern` is a `2`-stall pattern of size
`6 = (2 + 1)(2 + 2)/2` whose affected rows `{0, 1, 2, 3}` form a `4`-clique in
`zipperSimpleGraph (tiledDiagZipper 3)`. -/
theorem fig13_min_stall_witness :
    let hbij := tiledDiagZipper_bijective 3; let S := fig13MinStallPattern
    S.card = 6 ∧ 2 * S.card = (2 + 1) * (2 + 2) ∧
      affectedRows (tiledDiagZipper 3) hbij S = {0, 1, 2, 3} ∧
      IsStallPattern (tiledDiagZipper 3) hbij 2 S ∧
      (zipperSimpleGraph (tiledDiagZipper 3)).IsNClique 4 {0, 1, 2, 3} := by
  dsimp only
  set hbij := tiledDiagZipper_bijective 3; set hsc := tiledDiagZipper_scattering 3
  set S := fig13MinStallPattern
  obtain ⟨h03, h04, h05, h13, h14, h23⟩ := fig13_preimages
  have hcard : S.card = 6 := by simp [S, fig13MinStallPattern]
  have hmul : 2 * S.card = (2 + 1) * (2 + 2) := by omega
  have haff : affectedRows (tiledDiagZipper 3) hbij S = {0, 1, 2, 3} := by
    simp only [affectedRows_def, S, fig13MinStallPattern, fig13RealPos, Finset.image_insert,
      Finset.image_singleton, h03, h04, h05, h13, h14, h23]; decide
  have hclique : (zipperSimpleGraph (tiledDiagZipper 3)).IsNClique 4 {0, 1, 2, 3} := by
    refine ⟨fun u hu v hv huv ↦ ?_, by decide⟩
    rw [example1_diag_graph_adj 3 u v]; refine ⟨huv, ?_⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl huv | decide
  have hadj_iff : ∀ u v : ℕ,
      (errorSimpleGraph (tiledDiagZipper 3) hbij S).Adj u v ↔
        u ≠ v ∧ s(u, v) ∈
          ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} : Finset (Sym2 ℕ)) := by
    intro u v; rw [errorSimpleGraph_adj]; refine and_congr_right fun _ ↦ ?_
    simp only [S, fig13MinStallPattern, fig13RealPos, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, h03, h04, h05, h13, h14, h23, Sym2.eq_iff]
  have hstall : IsStallPattern (tiledDiagZipper 3) hbij 2 S := by
    refine ⟨⟨fig13RealPos 0 3 (by decide) (by decide), by simp [S, fig13MinStallPattern]⟩,
      fun i hi ↦ ?_⟩
    have h1 := rowErrorCount_inducedErrorPattern (tiledDiagZipper 3) hbij hsc S
      (affectedRows (tiledDiagZipper 3) hbij S) hi
    rw [inducedErrorPattern_affectedRows, inducedDegree_def] at h1
    have h2 : rowErrorCount (tiledDiagZipper 3) hbij S i =
        #(({0, 1, 2, 3} : Finset ℕ).filter fun w ↦ i ≠ w ∧ s(i, w) ∈
          ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} : Finset (Sym2 ℕ))) := by
      rw [h1, haff]; exact card_filter_eq_card_filter_of_iff _ _ _ fun w _ ↦ hadj_iff i w
    rw [h2]; rw [haff] at hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  exact ⟨hcard, hmul, haff, hstall, hclique⟩

private lemma stall_min_affectedRows_of_bounded_parallel
    (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver) (hsc : Z.IsStrictlyCausal)
    {b t : ℕ}
    (hpar : ∀ u v : ℕ, u ≠ v →
      {e : Z.RealPos | (zipperMultigraph Z hbij).IsLink e u v}.ncard ≤ b)
    {S : Finset Z.RealPos} (hstall : IsStallPattern Z hbij t S) :
    ∃ N_card : ℕ, t + 1 ≤ N_card * b ∧ 1 + N_card ≤ (affectedRows Z hbij S).card := by
  classical
  obtain ⟨⟨e₀, he₀⟩, hdeg⟩ := hstall
  let v := e₀.1.1; let V_S := affectedRows Z hbij S; let G_M := errorMultigraph Z hbij S
  have hloop := zipperMultigraph_loopless Z hbij hsc
  have hloop_M : G_M.Loopless := hloop.anti (errorMultigraph_le_zipperMultigraph Z hbij S)
  have hv_mem : v ∈ V_S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ he₀)
  let N_v : Finset ℕ := V_S.filter fun w ↦ G_M.Adj v w
  have hv_notMem : v ∉ N_v := fun h ↦
    @Graph.not_adj_self _ _ G_M hloop_M v (Finset.mem_filter.mp h).2
  have hV_ge : 1 + N_v.card ≤ V_S.card := by
    have hsub : insert v N_v ⊆ V_S := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hwN
      · exact hv_mem
      · exact (Finset.mem_filter.mp hwN).1
    calc 1 + N_v.card = N_v.card + 1 := add_comm 1 N_v.card
      _ = (insert v N_v).card := (Finset.card_insert_of_notMem hv_notMem).symm
      _ ≤ V_S.card := Finset.card_le_card hsub
  let I_v : Finset Z.RealPos := S.filter fun e ↦ G_M.Inc e v
  have hI_card : I_v.card = G_M.degree v := by
    have hdeg_m := G_M.degree_eq_ncard_add_ncard (finite_errorMultigraph_incidenceSet Z hbij S v)
    rw [@Graph.loopSet_eq_empty _ _ G_M hloop_M v, Set.ncard_empty, add_zero] at hdeg_m
    have hI_eq : (I_v : Set Z.RealPos) = G_M.incidenceSet v := by
      ext e; simp only [I_v, Finset.mem_coe, Finset.mem_filter, Graph.mem_incidenceSet, G_M]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G_M.incidenceSet_subset_edgeSet v) h, h⟩⟩
    rw [← Set.ncard_coe_finset, hI_eq, hdeg_m]
  have hI_sub : I_v ⊆ N_v.biUnion fun w ↦ S.filter fun e ↦ G_M.IsLink e v w := by
    intro e he; obtain ⟨heS, w, hw⟩ := Finset.mem_filter.mp he
    exact Finset.mem_biUnion.mpr
      ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hw.right_mem, ⟨e, hw⟩⟩,
       Finset.mem_filter.mpr ⟨heS, hw⟩⟩
  have hfiber_le : ∀ w ∈ N_v, #(S.filter fun e ↦ G_M.IsLink e v w) ≤ b := by
    intro w hw; obtain ⟨e_witness, he_witness⟩ := (Finset.mem_filter.mp hw).2
    have hne : v ≠ w := zipperMultigraph_ne_of_isLink hsc
      ((errorMultigraph_le_zipperMultigraph Z hbij S).isLink_mono he_witness)
    have hsub : ((S.filter fun e ↦ G_M.IsLink e v w : Finset Z.RealPos) : Set Z.RealPos) ⊆
        {e : Z.RealPos | (zipperMultigraph Z hbij).IsLink e v w} := fun e he ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at he
      exact (errorMultigraph_le_zipperMultigraph Z hbij S).isLink_mono he.2
    have hfin : ({e : Z.RealPos | (zipperMultigraph Z hbij).IsLink e v w} :
        Set Z.RealPos).Finite :=
      (finite_zipperMultigraph_incidenceSet Z hbij v).subset
        (fun _ (he : (zipperMultigraph Z hbij).IsLink _ v w) ↦ he.inc_left)
    calc #(S.filter fun e ↦ G_M.IsLink e v w)
        = ((S.filter fun e ↦ G_M.IsLink e v w : Finset Z.RealPos) : Set Z.RealPos).ncard :=
          (Set.ncard_coe_finset _).symm
      _ ≤ {e : Z.RealPos | (zipperMultigraph Z hbij).IsLink e v w}.ncard :=
          Set.ncard_le_ncard hsub hfin
      _ ≤ b := hpar v w hne
  have hdeg_le : t + 1 ≤ N_v.card * b := by
    calc t + 1 ≤ rowErrorCount Z hbij S v := hdeg v hv_mem
      _ = G_M.degree v := (errorMultigraph_degree_eq_rowErrorCount Z hbij S v).symm
      _ = I_v.card := hI_card.symm
      _ ≤ #(N_v.biUnion fun w ↦ S.filter fun e ↦ G_M.IsLink e v w) := Finset.card_le_card hI_sub
      _ ≤ ∑ w ∈ N_v, #(S.filter fun e ↦ G_M.IsLink e v w) := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ N_v, b := Finset.sum_le_sum hfiber_le
      _ = N_v.card * b := by rw [Finset.sum_const, smul_eq_mul]
  exact ⟨N_v.card, hdeg_le, hV_ge⟩

private lemma stall_ceil_mul_le {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [FloorRing α] (Z : ZipperCode) (hbij : Z.IsBijectiveInterleaver)
    (hsc : Z.IsStrictlyCausal) {b t : ℕ} (hb : 0 < b)
    (hpar : ∀ u v : ℕ, u ≠ v →
      {e : Z.RealPos | (zipperMultigraph Z hbij).IsLink e u v}.ncard ≤ b)
    {S : Finset Z.RealPos} (hstall : IsStallPattern Z hbij t S) :
    (1 + Nat.ceil ((t + 1 : α) / b)) * (t + 1) ≤ 2 * S.card := by
  obtain ⟨N_card, hdeg_le, hV_ge⟩ :=
    stall_min_affectedRows_of_bounded_parallel Z hbij hsc hpar hstall
  have hb_pos : (0 : α) < b := Nat.cast_pos.mpr hb
  have hceil_le : Nat.ceil ((t + 1 : α) / b) ≤ N_card :=
    Nat.ceil_le.mpr ((div_le_iff₀ hb_pos).mpr (by exact_mod_cast hdeg_le))
  have hV_ceil : 1 + Nat.ceil ((t + 1 : α) / b) ≤ (affectedRows Z hbij S).card :=
    (Nat.add_le_add_left hceil_le 1).trans hV_ge
  exact (Nat.mul_le_mul_right (t + 1) hV_ceil).trans
    (by rw [mul_comm]; exact sum_stall_le_two_mul_card Z hbij hstall.2)

/-- For a zipper code with a bijective and strictly causal interleaver allowing at most `b ≥ 1`
parallel edges between any two distinct vertices in `zipperMultigraph Z hbij`, every `t`-stall
pattern `S` satisfies `(1 + ⌈(t + 1) / b⌉) * (t + 1) ≤ 2 * S.card`. -/
theorem thm2_bounded_parallel_edges_stall_size (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (hsc : Z.IsStrictlyCausal)
    {b t : ℕ} (hb : 0 < b)
    (hpar : ∀ u v : ℕ, u ≠ v →
      {e : Z.RealPos | (zipperMultigraph Z hbij).IsLink e u v}.ncard ≤ b)
    {S : Finset Z.RealPos} (hstall : IsStallPattern Z hbij t S) :
    (1 + Nat.ceil ((t + 1 : ℚ) / b)) * (t + 1) ≤ 2 * S.card :=
  stall_ceil_mul_le (α := ℚ) Z hbij hsc hb hpar hstall

/-- Real-valued minimum stall-size bound for bounded-multiplicity zipper multigraphs:
`((1 + ⌈(t + 1) / b⌉) * (t + 1)) / 2 ≤ S.card`. -/
theorem thm2_bounded_parallel_edges_stall_size_real (Z : ZipperCode)
    (hbij : Z.IsBijectiveInterleaver) (hsc : Z.IsStrictlyCausal)
    {b t : ℕ} (hb : 0 < b)
    (hpar : ∀ u v : ℕ, u ≠ v →
      {e : Z.RealPos | (zipperMultigraph Z hbij).IsLink e u v}.ncard ≤ b)
    {S : Finset Z.RealPos} (hstall : IsStallPattern Z hbij t S) :
    ((1 + Nat.ceil ((t + 1 : ℝ) / b)) * (t + 1 : ℝ)) / 2 ≤ S.card := by
  have hreal : ((1 + Nat.ceil ((t + 1 : ℝ) / b) : ℕ) : ℝ) * (t + 1 : ℝ) ≤ 2 * (S.card : ℝ) := by
    exact_mod_cast stall_ceil_mul_le (α := ℝ) Z hbij hsc hb hpar hstall
  push_cast at hreal; linarith

end Papers.arxiv_2203_10120
