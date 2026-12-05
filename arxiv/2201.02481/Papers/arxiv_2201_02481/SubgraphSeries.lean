module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zahraa Mohsen and Hussein Mourtada,
"Neighborly partitions and the numerators of Rogers-Ramanujan identities",
arXiv:2201.02481v1 (2022-01-07), https://arxiv.org/abs/2201.02481.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.RingTheory.MvPowerSeries.PiTopology

/-!
# Multivariable Subgraph Enumerating Series

This module defines the multivariable subgraph enumerating series
$S_G(\mathbf{v}, z) \in R[z]\llbracket \mathbf{v} \rrbracket$ of a simple graph `G`
(Section 2.1, Definition 7 of `arXiv:2201.02481v1`), together with its specialization
$S_G(\mathbf{v}, z) \in R\llbracket \mathbf{v} \rrbracket$ at $z \in R$, coefficient
extraction lemmas, constant coefficient, and unconditional `HasSum` expansions in
`MvPowerSeries.WithPiTopology` over all finite subgraphs of `G` without isolated vertices.

## Main declarations

* `Papers.arxiv_2201_02481.subgraphSeries`: the multivariable subgraph enumerating series
  $S_G(\mathbf{v}, z) \in R[z]\llbracket \mathbf{v} \rrbracket$.
* `Papers.arxiv_2201_02481.subgraphEvalSeries`: specialization $S_G(\mathbf{v}, z)$ at $z \in R$.
* `Papers.arxiv_2201_02481.coeff_subgraphSeries`,
  `Papers.arxiv_2201_02481.coeff_subgraphEvalSeries`,
  `Papers.arxiv_2201_02481.coeff_subgraphEvalSeries_neg_one`: coefficient extraction lemmas.
* `Papers.arxiv_2201_02481.hasSum_subgraphSeries`,
  `Papers.arxiv_2201_02481.hasSum_subgraphEvalSeries`: unconditional `HasSum` expansions over
  finite subgraphs of `G` without isolated vertices.

## Source correspondence

* Section 2.1, Definition 7 (`arXiv:2201.02481v1`, `main.tex` lines 259–266):
  `Papers.arxiv_2201_02481.subgraphSeries`, `Papers.arxiv_2201_02481.subgraphEvalSeries`,
  `Papers.arxiv_2201_02481.hasSum_subgraphSeries`,
  `Papers.arxiv_2201_02481.hasSum_subgraphEvalSeries`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_02481

open SimpleGraph
open scoped MvPowerSeries.WithPiTopology

section SubgraphSeries

variable {V : Type*}

/-- Scoped decidability of squarefreeness `∀ v, d v ≤ 1` for a finitely supported multi-index
`d`. -/
scoped instance instDecidableForallFinsuppLeOne (d : V →₀ ℕ) : Decidable (∀ v, d v ≤ 1) :=
  decidable_of_iff (∀ v ∈ d.support, d v ≤ 1)
    ⟨fun h v ↦ by
      rcases Nat.eq_zero_or_pos (d v) with h0 | hpos
      · omega
      · exact h v (Finsupp.mem_support_iff.mpr hpos.ne'), fun h v _ ↦ h v⟩

/-- The multivariable subgraph enumerating series
$S_G(\mathbf{v}, z) \in R[z]\llbracket \mathbf{v} \rrbracket$ of a simple graph `G` (with
$z = \mathrm{Polynomial.X}$), summing `Polynomial.X ^ H.edgeSet.ncard` over spanning subgraphs
`H ≤ G.induce (d.support : Set V)` without isolated vertices at squarefree `d`, and `0` else. -/
noncomputable def subgraphSeries (R : Type*) [CommRing R] (G : SimpleGraph V) :
    MvPowerSeries V (Polynomial R) := fun d ↦
  if ∀ v, d v ≤ 1 then
    ∑ᶠ H : {H : SimpleGraph (d.support : Set V) //
        H ≤ G.induce (d.support : Set V) ∧ ∀ v, ∃ w, H.Adj v w},
      (Polynomial.X : Polynomial R) ^ H.1.edgeSet.ncard
  else 0

theorem subgraphSeries_def (R : Type*) [CommRing R] (G : SimpleGraph V) :
    subgraphSeries R G = fun d ↦
      if ∀ v, d v ≤ 1 then
        ∑ᶠ H : {H : SimpleGraph (d.support : Set V) //
            H ≤ G.induce (d.support : Set V) ∧ ∀ v, ∃ w, H.Adj v w},
          (Polynomial.X : Polynomial R) ^ H.1.edgeSet.ncard
      else 0 := by rfl

/-- Specialization $S_G(\mathbf{v}, z) \in R\llbracket \mathbf{v} \rrbracket$ at $z \in R$. -/
noncomputable def subgraphEvalSeries (R : Type*) [CommRing R] (G : SimpleGraph V) (z : R) :
    MvPowerSeries V R := MvPowerSeries.map (Polynomial.evalRingHom z) (subgraphSeries R G)

theorem subgraphEvalSeries_def (R : Type*) [CommRing R] (G : SimpleGraph V) (z : R) :
    subgraphEvalSeries R G z =
      MvPowerSeries.map (Polynomial.evalRingHom z) (subgraphSeries R G) := by rfl

@[simp, grind =]
theorem coeff_subgraphSeries (R : Type*) [CommRing R] (G : SimpleGraph V) (d : V →₀ ℕ) :
    MvPowerSeries.coeff d (subgraphSeries R G) =
      if ∀ v, d v ≤ 1 then
        ∑ᶠ H : {H : SimpleGraph (d.support : Set V) //
            H ≤ G.induce (d.support : Set V) ∧ ∀ v, ∃ w, H.Adj v w},
          (Polynomial.X : Polynomial R) ^ H.1.edgeSet.ncard
      else 0 := by rfl

/-- Explicit `Finset` coefficient formula for `subgraphSeries` using `edgeFinset.card`. -/
theorem coeff_subgraphSeries_eq_sum (R : Type*) [CommRing R] (G : SimpleGraph V) (d : V →₀ ℕ)
    [Fintype {H : SimpleGraph (d.support : Set V) //
      H ≤ G.induce (d.support : Set V) ∧ ∀ v, ∃ w, H.Adj v w}]
    [∀ H : SimpleGraph (d.support : Set V), Fintype H.edgeSet] :
    MvPowerSeries.coeff d (subgraphSeries R G) =
      if ∀ v, d v ≤ 1 then
        ∑ H : {H : SimpleGraph (d.support : Set V) //
            H ≤ G.induce (d.support : Set V) ∧ ∀ v, ∃ w, H.Adj v w},
          (Polynomial.X : Polynomial R) ^ H.1.edgeFinset.card
      else 0 := by
  rw [coeff_subgraphSeries]; split_ifs
  · rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun H _ ↦ by
      rw [← SimpleGraph.coe_edgeFinset H.1, Set.ncard_coe_finset]
  · rfl

@[simp, grind =]
theorem coeff_subgraphEvalSeries (R : Type*) [CommRing R] (G : SimpleGraph V) (z : R)
    (d : V →₀ ℕ) :
    MvPowerSeries.coeff d (subgraphEvalSeries R G z) =
      if ∀ v, d v ≤ 1 then
        ∑ᶠ H : {H : SimpleGraph (d.support : Set V) //
            H ≤ G.induce (d.support : Set V) ∧ ∀ v, ∃ w, H.Adj v w},
          z ^ H.1.edgeSet.ncard
      else 0 := by
  classical
  rw [subgraphEvalSeries, MvPowerSeries.coeff_map, coeff_subgraphSeries]; split_ifs
  · rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  · simp

/-- Explicit coefficient formula for `subgraphEvalSeries R G (-1)`. -/
theorem coeff_subgraphEvalSeries_neg_one (R : Type*) [CommRing R] (G : SimpleGraph V)
    (d : V →₀ ℕ) :
    MvPowerSeries.coeff d (subgraphEvalSeries R G (-1)) =
      if ∀ v, d v ≤ 1 then
        ∑ᶠ H : {H : SimpleGraph (d.support : Set V) //
            H ≤ G.induce (d.support : Set V) ∧ ∀ v, ∃ w, H.Adj v w},
          (-1 : R) ^ H.1.edgeSet.ncard
      else 0 := coeff_subgraphEvalSeries R G (-1) d

/-- Coefficient of `subgraphEvalSeries R G (-1)` at a squarefree multi-index `d`. -/
theorem coeff_subgraphEvalSeries_neg_one_of_le_one (R : Type*) [CommRing R] (G : SimpleGraph V)
    {d : V →₀ ℕ} (hd : ∀ v, d v ≤ 1) :
    MvPowerSeries.coeff d (subgraphEvalSeries R G (-1)) =
      ∑ᶠ H : {H : SimpleGraph (d.support : Set V) //
          H ≤ G.induce (d.support : Set V) ∧ ∀ v, ∃ w, H.Adj v w},
        (-1 : R) ^ H.1.edgeSet.ncard := by rw [coeff_subgraphEvalSeries, ite_eq_left hd]

/-- Coefficient of `subgraphEvalSeries R G (-1)` vanishes at non-squarefree multi-indices `d`. -/
theorem coeff_subgraphEvalSeries_neg_one_of_not_le_one (R : Type*) [CommRing R] (G : SimpleGraph V)
    {d : V →₀ ℕ} (hd : ¬ ∀ v, d v ≤ 1) :
    MvPowerSeries.coeff d (subgraphEvalSeries R G (-1)) = 0 := by
  rw [coeff_subgraphEvalSeries, ite_eq_right hd]

@[simp, grind =]
theorem constantCoeff_subgraphSeries (R : Type*) [CommRing R] (G : SimpleGraph V) :
    MvPowerSeries.constantCoeff (subgraphSeries R G) = 1 := by
  classical
  have hd0 : ∀ v : V, (0 : V →₀ ℕ) v ≤ 1 := fun _ ↦ Nat.zero_le 1
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_subgraphSeries, ite_eq_left hd0,
    finsum_eq_sum_of_fintype]
  let H₀ : {H : SimpleGraph ((0 : V →₀ ℕ).support : Set V) //
      H ≤ G.induce ((0 : V →₀ ℕ).support : Set V) ∧ ∀ v, ∃ w, H.Adj v w} :=
    ⟨⊥, bot_le, fun v ↦ False.elim (by simpa using v.2)⟩
  have huniq : (Finset.univ : Finset {H : SimpleGraph ((0 : V →₀ ℕ).support : Set V) //
      H ≤ G.induce ((0 : V →₀ ℕ).support : Set V) ∧ ∀ v, ∃ w, H.Adj v w}) = {H₀} := by
    ext H; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext v; exact False.elim (by simpa using v.2)
  have hempty : H₀.1.edgeSet = ∅ := by
    ext e; induction e using Sym2.ind with | _ v _ => exact False.elim (by simpa using v.2)
  rw [huniq, Finset.sum_singleton, hempty, Set.ncard_empty, pow_zero]

@[simp, grind =]
theorem constantCoeff_subgraphEvalSeries (R : Type*) [CommRing R] (G : SimpleGraph V) (z : R) :
    MvPowerSeries.constantCoeff (subgraphEvalSeries R G z) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, subgraphEvalSeries,
    MvPowerSeries.coeff_map, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_subgraphSeries, map_one]

/-- Pointwise evaluation of `∑ v ∈ s, Finsupp.single v 1` at `u` for a `DecidableEq` type. -/
theorem finsetSum_single_one_apply {α : Type*} [DecidableEq α] (s : Finset α) (u : α) :
    (∑ v ∈ s, Finsupp.single v (1 : ℕ)) u = if u ∈ s then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih]
    by_cases hau : u = a
    · subst hau; rw [Finsupp.single_eq_same, ite_eq_right ha, add_zero,
        ite_eq_left (Finset.mem_insert_self u s)]
    · rw [Finsupp.single_eq_of_ne hau, zero_add]
      have hmem : (u ∈ insert a s) ↔ (u ∈ s) := by simp [hau]
      by_cases hus : u ∈ s
      · rw [ite_eq_left hus, ite_eq_left (hmem.mpr hus)]
      · rw [ite_eq_right hus, ite_eq_right (mt hmem.mp hus)]

private lemma prod_X_mul_C_eq_monomial {S : Type*} [CommSemiring S] (s : Finset V) (c : S) :
    (∏ v ∈ s, (MvPowerSeries.X v : MvPowerSeries V S)) * MvPowerSeries.C c =
      MvPowerSeries.monomial (∑ v ∈ s, Finsupp.single v 1) c := by
  classical
  have hprod : (∏ v ∈ s, (MvPowerSeries.X v : MvPowerSeries V S)) =
      MvPowerSeries.monomial (∑ v ∈ s, Finsupp.single v 1) 1 := by
    induction s using Finset.induction_on with
    | empty => simp [MvPowerSeries.monomial_zero_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPowerSeries.X_def,
        MvPowerSeries.monomial_mul_monomial, one_mul]
  rw [hprod, ← MvPowerSeries.monomial_zero_eq_C_apply, MvPowerSeries.monomial_mul_monomial,
    add_zero, one_mul]

private lemma eq_sum_single_one_iff_eq_support {d : V →₀ ℕ} (hd : ∀ v, d v ≤ 1) (s : Finset V) :
    d = (∑ v ∈ s, Finsupp.single v 1) ↔ s = d.support := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h; ext u; rw [Finsupp.mem_support_iff, finsetSum_single_one_apply]
    split_ifs with hu <;> simp [hu]
  · subst h; ext u; rw [finsetSum_single_one_apply]
    by_cases hu : u ∈ d.support
    · have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
      have hle := hd u; rw [ite_eq_left hu]; omega
    · rw [ite_eq_right hu, Finsupp.notMem_support_iff.mp hu]

private def subgraphOfSpanningSupport (G : SimpleGraph V) (d : V →₀ ℕ)
    (K : {K : SimpleGraph (d.support : Set V) //
      K ≤ G.induce (d.support : Set V) ∧ ∀ v, ∃ w, K.Adj v w}) :
    {H : G.Subgraph // H.verts.Finite ∧ ∀ v ∈ H.verts, ∃ w, H.Adj v w} :=
  ⟨{ verts := (d.support : Set V)
     Adj := fun u w ↦ ∃ (hu : u ∈ (d.support : Set V)) (hw : w ∈ (d.support : Set V)),
       K.1.Adj ⟨u, hu⟩ ⟨w, hw⟩
     adj_sub := fun ⟨_, _, hK⟩ ↦ K.2.1 hK
     edge_vert := fun ⟨hu, _, _⟩ ↦ hu
     symm.symm := fun _ _ ⟨hu, hw, hK⟩ ↦ ⟨hw, hu, K.1.adj_symm hK⟩ },
   d.support.finite_toSet, fun v hv ↦ by obtain ⟨w, hw⟩ := K.2.2 ⟨v, hv⟩; exact ⟨w.1, hv, w.2, hw⟩⟩

private lemma subgraphOfSpanningSupport_injective (G : SimpleGraph V) (d : V →₀ ℕ) :
    Function.Injective (subgraphOfSpanningSupport G d) := by
  intro K₁ K₂ h; have hadj := congrArg (fun H ↦ H.1.Adj) h; apply Subtype.ext; ext u w
  have huw : (subgraphOfSpanningSupport G d K₁).1.Adj u.1 w.1 ↔
      (subgraphOfSpanningSupport G d K₂).1.Adj u.1 w.1 := by rw [hadj]
  exact ⟨fun h1 ↦ by obtain ⟨_, _, h2⟩ := huw.mp ⟨u.2, w.2, h1⟩; exact h2,
    fun h2 ↦ by obtain ⟨_, _, h1⟩ := huw.mpr ⟨u.2, w.2, h2⟩; exact h1⟩

private lemma subgraphOfSpanningSupport_edgeSet_ncard (G : SimpleGraph V) (d : V →₀ ℕ)
    (K : {K : SimpleGraph (d.support : Set V) //
      K ≤ G.induce (d.support : Set V) ∧ ∀ v, ∃ w, K.Adj v w}) :
    (subgraphOfSpanningSupport G d K).1.edgeSet.ncard = K.1.edgeSet.ncard := by
  have himg : (subgraphOfSpanningSupport G d K).1.edgeSet =
      Sym2.map Subtype.val '' K.1.edgeSet := by
    ext e; induction e using Sym2.ind with | _ u w =>
    simp only [Subgraph.mem_edgeSet, subgraphOfSpanningSupport, Set.mem_image]
    refine ⟨fun ⟨hu, hw, hK⟩ ↦ ⟨s(⟨u, hu⟩, ⟨w, hw⟩), hK, rfl⟩, ?_⟩
    rintro ⟨e', he', heq⟩; induction e' using Sym2.ind with | _ a b =>
    simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨a.2, b.2, he'⟩
    · exact ⟨b.2, a.2, K.1.adj_symm he'⟩
  rw [himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

private noncomputable def subgraphSeriesAuxTarget {S : Type*} [CommRing S] (G : SimpleGraph V)
    (w : S) : MvPowerSeries V S := fun d ↦
  if ∀ v, d v ≤ 1 then
    ∑ᶠ K : {K : SimpleGraph (d.support : Set V) //
        K ≤ G.induce (d.support : Set V) ∧ ∀ v, ∃ w', K.Adj v w'}, w ^ K.1.edgeSet.ncard
  else 0

private lemma hasSum_subgraphSeriesAux {S : Type*} [CommRing S] [TopologicalSpace S]
    (G : SimpleGraph V) (w : S) :
    HasSum
      (fun H : {H : G.Subgraph // H.verts.Finite ∧ ∀ v ∈ H.verts, ∃ w', H.Adj v w'} ↦
        (∏ v ∈ H.2.1.toFinset, (MvPowerSeries.X v : MvPowerSeries V S)) *
          MvPowerSeries.C (w ^ H.1.edgeSet.ncard))
      (subgraphSeriesAuxTarget G w) := by
  classical
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  change HasSum _ (if ∀ v, d v ≤ 1 then _ else 0)
  by_cases hd : ∀ v, d v ≤ 1
  · rw [ite_eq_left hd, finsum_eq_sum_of_fintype]
    have hmem_range : ∀ x : {H : G.Subgraph // H.verts.Finite ∧ ∀ v ∈ H.verts, ∃ w', H.Adj v w'},
        x ∉ Set.range (subgraphOfSpanningSupport G d) →
          MvPowerSeries.coeff d ((∏ v ∈ x.2.1.toFinset, (MvPowerSeries.X v : MvPowerSeries V S)) *
            MvPowerSeries.C (w ^ x.1.edgeSet.ncard)) = 0 := by
      intro x hx; rw [prod_X_mul_C_eq_monomial, MvPowerSeries.coeff_monomial]
      refine ite_eq_right fun hdeq ↦ ?_
      have hsupp := (eq_sum_single_one_iff_eq_support hd _).mp hdeq
      have hverts : x.1.verts = (d.support : Set V) := by
        rw [← Set.Finite.coe_toFinset x.2.1, hsupp]
      let K : SimpleGraph (d.support : Set V) :=
        { Adj := fun a b ↦ x.1.Adj a.1 b.1
          symm.symm := fun _ _ h ↦ x.1.adj_symm h
          loopless.irrefl := fun a h ↦ G.loopless.irrefl a.1 (x.1.adj_sub h) }
      have hKG : K ≤ G.induce (d.support : Set V) := fun _ _ h ↦ x.1.adj_sub h
      have hKiso : ∀ v : (d.support : Set V), ∃ w', K.Adj v w' := fun v ↦ by
        obtain ⟨u, hu⟩ := x.2.2 v.1 (hverts.symm ▸ v.2)
        exact ⟨⟨u, hverts ▸ x.1.edge_vert hu.symm⟩, hu⟩
      refine hx ⟨⟨K, hKG, hKiso⟩, Subtype.ext ?_⟩
      ext u v
      · simp [subgraphOfSpanningSupport, hverts]
      · simp only [subgraphOfSpanningSupport, K]
        exact ⟨fun ⟨_, _, h⟩ ↦ h,
          fun h ↦ ⟨hverts ▸ x.1.edge_vert h, hverts ▸ x.1.edge_vert h.symm, h⟩⟩
    rw [← (subgraphOfSpanningSupport_injective G d).hasSum_iff hmem_range]
    have hcomp : ((fun x ↦ MvPowerSeries.coeff d
        ((∏ v ∈ x.2.1.toFinset, (MvPowerSeries.X v : MvPowerSeries V S)) *
          MvPowerSeries.C (w ^ x.1.edgeSet.ncard))) ∘ subgraphOfSpanningSupport G d) =
        fun K ↦ w ^ K.1.edgeSet.ncard := by
      ext K; dsimp only [Function.comp_apply]
      have hto : (subgraphOfSpanningSupport G d K).2.1.toFinset = d.support := by
        ext v; simp [subgraphOfSpanningSupport]
      rw [prod_X_mul_C_eq_monomial, MvPowerSeries.coeff_monomial,
        ite_eq_left ((eq_sum_single_one_iff_eq_support hd _).mpr hto),
        subgraphOfSpanningSupport_edgeSet_ncard]
    rw [hcomp]; exact hasSum_fintype _
  · rw [ite_eq_right hd]
    have hzero : (fun H : {H : G.Subgraph // H.verts.Finite ∧ ∀ v ∈ H.verts, ∃ w', H.Adj v w'} ↦
        MvPowerSeries.coeff d ((∏ v ∈ H.2.1.toFinset, (MvPowerSeries.X v : MvPowerSeries V S)) *
          MvPowerSeries.C (w ^ H.1.edgeSet.ncard))) = 0 := by
      ext H; rw [Pi.zero_apply, prod_X_mul_C_eq_monomial, MvPowerSeries.coeff_monomial]
      refine ite_eq_right ?_; rintro rfl; refine hd fun v ↦ ?_
      rw [finsetSum_single_one_apply]; split_ifs <;> omega
    rw [hzero]; exact hasSum_zero

/-- Unconditional `HasSum` expansion of `subgraphSeries R G` over all finite subgraphs of `G`
without isolated vertices in `MvPowerSeries.WithPiTopology`. -/
theorem hasSum_subgraphSeries (R : Type*) [CommRing R] [TopologicalSpace (Polynomial R)]
    (G : SimpleGraph V) :
    HasSum
      (fun H : {H : G.Subgraph // H.verts.Finite ∧ ∀ v ∈ H.verts, ∃ w, H.Adj v w} ↦
        (∏ v ∈ H.2.1.toFinset, (MvPowerSeries.X v : MvPowerSeries V (Polynomial R))) *
          MvPowerSeries.C ((Polynomial.X : Polynomial R) ^ H.1.edgeSet.ncard))
      (subgraphSeries R G) := hasSum_subgraphSeriesAux G Polynomial.X

/-- Unconditional `HasSum` expansion of `subgraphEvalSeries R G z` over all finite subgraphs of `G`
without isolated vertices in `MvPowerSeries.WithPiTopology`. -/
theorem hasSum_subgraphEvalSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    (G : SimpleGraph V) (z : R) :
    HasSum
      (fun H : {H : G.Subgraph // H.verts.Finite ∧ ∀ v ∈ H.verts, ∃ w, H.Adj v w} ↦
        (∏ v ∈ H.2.1.toFinset, (MvPowerSeries.X v : MvPowerSeries V R)) *
          MvPowerSeries.C (z ^ H.1.edgeSet.ncard))
      (subgraphEvalSeries R G z) := by
  have hfg : subgraphSeriesAuxTarget G z = subgraphEvalSeries R G z := by
    ext d; exact (coeff_subgraphEvalSeries R G z d).symm
  exact hfg ▸ hasSum_subgraphSeriesAux G z

end SubgraphSeries

end Papers.arxiv_2201_02481

end
