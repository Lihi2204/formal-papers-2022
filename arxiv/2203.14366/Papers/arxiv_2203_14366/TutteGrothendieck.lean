module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himadri Shekhar Chakraborty, Tsuyoshi
   Miezaki, Chong Zheng, "Weighted Tutte-Grothendieck polynomials of graphs", arXiv:2203.14366,
   https://arxiv.org/abs/2203.14366, DOI: https://doi.org/10.1007/s00373-023-02702-3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14366.Defs
import Mathlib.Data.Finset.Powerset

/-!
# Harmonic Tutte-Grothendieck Polynomials and the Generalized Recipe Theorem

Subset-sum expansions and arbitrary-edge deletion-contraction recurrences for weighted
Tutte-Grothendieck polynomials, dual recursive polynomials and harmonic sign duality, the
generalized harmonic recipe theorem, the weighted chromatic specialization, and single-bridge
counterexamples to the printed bridge factor under standard Lean axioms (`arXiv:2203.14366`).

## Main declarations
- `univTGPoly_eq_finsum_rk`, `univTGPoly_eq_finsum`, `weightedTGPolyWith_eq_finsum_rk`,
  `weightedTGPoly_eq_finsum_rk`, `weightedTGPoly_eq_finsum`: subset-sum expansions.
- `univTGPoly_of_isLoopAt`, `univTGPoly_of_isBridge`,
  `univTGPoly_of_not_isLoopAt_of_not_isBridge`, `weightedTGPolyWith_of_isLoopAt`,
  `weightedTGPolyWith_of_isBridge`, `weightedTGPolyWith_of_not_isLoopAt_of_not_isBridge`,
  `weightedTGPoly_of_isLoopAt`, `weightedTGPoly_of_isBridge`,
  `weightedTGPoly_of_not_isLoopAt_of_not_isBridge`: arbitrary-edge recurrences.
- `univHarmDualPoly`, `weightedHarmDualPolyWith`, `weightedHarmDualPoly`,
  `weightedTGPoly_eq_neg_one_pow_mul_weightedHarmDualPoly`: dual polynomial and harmonic duality.
- `weightedHarmDualPoly_eq_weightedTuttePoly_eval`,
  `weightedHarmDualPoly_eq_weightedTuttePoly_eval_zpow`, `weightedTGPoly_eq_harmonic_recipe`,
  `weightedTGPoly_eq_harmonic_recipe_cyclomaticNumber`: generalized harmonic recipe theorem.
- `mul_weightedTGPoly_eq_eval_weightedChromaticPoly`,
  `weightedTGPoly_eq_eval_weightedChromaticPoly_div`,
  `eval_weightedChromaticPoly_eq_weightedTuttePoly_of_mem_harmonicSpace`: chromatic specialization.
- `singleBridgeGraph`, `singleBridgeLabel`, `literalBridgeClauseTG`,
  `literalBridgeClauseTG_ne_harmonicRecipe`,
  `literalBridgeClauseTG_ne_weightedChromaticPoly_div`: single-bridge counterexamples.

## Source correspondence (`main.tex`)
- `\label{Def:TGpoly}`: `univTGPoly_eq_finsum_rk`, `univTGPoly_eq_finsum`,
  `weightedTGPolyWith_eq_finsum_rk`, `weightedTGPoly_eq_finsum_rk`, `weightedTGPoly_eq_finsum`,
  `univTGPoly_of_isLoopAt`, `univTGPoly_of_isBridge`,
  `univTGPoly_of_not_isLoopAt_of_not_isBridge`, `weightedTGPolyWith_of_isLoopAt`,
  `weightedTGPolyWith_of_isBridge`, `weightedTGPolyWith_of_not_isLoopAt_of_not_isBridge`,
  `weightedTGPoly_of_isLoopAt`, `weightedTGPoly_of_isBridge`,
  `weightedTGPoly_of_not_isLoopAt_of_not_isBridge`.
- `\label{Rem:HarmTG}`: `univHarmDualPoly`, `weightedHarmDualPolyWith`, `weightedHarmDualPoly`,
  `univHarmDualPoly_of_isLoopAt`, `univHarmDualPoly_of_isBridge`,
  `univHarmDualPoly_of_not_isLoopAt_of_not_isBridge`, `weightedHarmDualPoly_of_isLoopAt`,
  `weightedHarmDualPoly_of_isBridge`, `weightedHarmDualPoly_of_not_isLoopAt_of_not_isBridge`,
  `weightedTGPoly_eq_neg_one_pow_mul_weightedHarmDualPoly`.
- `\label{Thm:HarmRecipe}`, `\label{Equ:Recipe}`, `\label{Equ:PGf}`:
  `weightedHarmDualPoly_eq_weightedTuttePoly_eval`,
  `weightedHarmDualPoly_eq_weightedTuttePoly_eval_zpow`, `weightedTGPoly_eq_harmonic_recipe`,
  `weightedTGPoly_eq_harmonic_recipe_cyclomaticNumber`.
- `\label{Ex:WCP}`: `mul_weightedTGPoly_eq_eval_weightedChromaticPoly`,
  `weightedTGPoly_eq_eval_weightedChromaticPoly_div`,
  `eval_weightedChromaticPoly_eq_weightedTuttePoly_of_mem_harmonicSpace`.

## Formalization notes
- In `\label{Def:TGpoly}` item (c) and `\label{Rem:HarmTG}` item (c), `arXiv:2203.14366` prints an
  extraneous factor $Y' = (Y - \alpha) / \alpha$ on both bridge terms; on `singleBridgeGraph`,
  `literalBridgeClauseTG_ne_harmonicRecipe` and `literalBridgeClauseTG_ne_weightedChromaticPoly_div`
  show this contradicts `\label{Equ:Recipe}` and `\label{Ex:WCP}`. Omitting $Y'$ repairs both.
-/

public section

namespace Papers.arxiv_2203_14366

open Finset Johnson
open scoped Graph Matroid Set.Notation
universe u

/-! ### Internal subset-coefficient and powerset-splitting helpers -/

section InternalHelpers

private noncomputable def tgSubsetCoeff {α : Type u} {β : Type*} (G : Graph α β)
    (X Y a b : ℝ) (A : Set β) : ℝ :=
  a ^ ((E(G) \ A).ncard - G.cycleMatroid.corank A) * b ^ G.cycleMatroid.rk A *
    (X - b) ^ G.cycleMatroid.corank A * (Y - a) ^ G.cycleMatroid.nullity A

private theorem finsum_subtype_powerset_empty {β M : Type*} [AddCommMonoid M] {E : Set β}
    (hE : E = ∅) (f : Set β → M) : (∑ᶠ A : {A : Set β // A ⊆ E}, f A.1) = f ∅ := by
  let _ : Unique {A : Set β // A ⊆ E} :=
    ⟨⟨∅, Set.empty_subset E⟩, fun ⟨_, hA⟩ ↦ Subtype.ext (Set.subset_empty_iff.mp (hE ▸ hA))⟩
  let _ : Fintype {A : Set β // A ⊆ E} := Fintype.ofSubsingleton ⟨∅, Set.empty_subset E⟩
  rw [finsum_eq_sum_of_fintype, Finset.univ_unique, Finset.sum_singleton]; rfl

private theorem finsum_subtype_powerset_sdiff_elem {β M : Type*} [AddCommMonoid M] {E : Set β}
    (hE : E.Finite) {e : β} (he : e ∈ E) (f : Set β → M) :
    (∑ᶠ A : {A : Set β // A ⊆ E}, f A.1) = (∑ᶠ A : {A : Set β // A ⊆ E \ {e}}, f A.1) +
      ∑ᶠ A : {A : Set β // A ⊆ E \ {e}}, f (insert e A.1) := by
  rw [finsum_subtype_eq_finsum_cond (f := f), finsum_subtype_eq_finsum_cond (f := f),
    finsum_subtype_eq_finsum_cond (f := fun A ↦ f (insert e A))]
  exact finsum_mem_powerset_sdiff_elem hE he

private theorem mul_finsum_subtype {γ R : Type*} [Finite γ] [Semiring R] (c : R) (f : γ → R) :
    c * (∑ᶠ x : γ, f x) = ∑ᶠ x : γ, c * f x := by
  let _ : Fintype γ := Fintype.ofFinite γ
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]

private theorem cycleMatroid_corank_le_ncard_sdiff {α : Type u} {β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] {A : Set β} (hA : A ⊆ E(G)) :
    G.cycleMatroid.corank A ≤ (E(G) \ A).ncard := by
  have hground : G.cycleMatroid.rk E(G) = G.cycleMatroid.rank := by
    rw [← G.cycleMatroid_ground, Matroid.rk_ground]
  have hsub := G.cycleMatroid.rk_submod A (E(G) \ A)
  rw [Set.inter_sdiff_self, Matroid.rk_empty, zero_add, Set.union_sdiff_cancel hA, hground] at hsub
  have := Matroid.rk_le_ncard (M := G.cycleMatroid) (Set.toFinite (E(G) \ A))
  have := G.cycleMatroid.rk_add_corank A; omega

private theorem cycleMatroid_rank_add_cyclomaticNumber {α : Type u} {β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] : G.cycleMatroid.rank + G.cyclomaticNumber = E(G).ncard := by
  have := G.cycleMatroid_rank_add_componentCount; have := G.ncard_vertexSet_add_cyclomaticNumber
  omega

private theorem cycleMatroid_rk_add_nullity {α : Type u} {β : Type*} (G : Graph α β)
    [Finite E(G)] {A : Set β} (hA : A ⊆ E(G)) :
    G.cycleMatroid.rk A + G.cycleMatroid.nullity A = A.ncard := by
  have h := G.cycleMatroid.rk_add_nullity (X := A)
    ((Set.toFinite E(G)).subset (Set.inter_subset_left.trans hA))
  rwa [G.cycleMatroid_ground, Set.inter_eq_self_of_subset_left hA] at h

private theorem ncard_sdiff_sub_corank_add_nullity {α : Type u} {β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] {A : Set β} (hA : A ⊆ E(G)) :
    ((E(G) \ A).ncard - G.cycleMatroid.corank A) + G.cycleMatroid.nullity A =
      E(G).ncard - G.cycleMatroid.rank := by
  have : A.ncard + (E(G) \ A).ncard = E(G).ncard := by
    rw [← Set.ncard_union_eq Set.disjoint_sdiff_right ((Set.toFinite E(G)).subset hA)
      (Set.toFinite _), Set.union_sdiff_cancel hA]
  have := G.cycleMatroid.rk_add_corank A; have := cycleMatroid_rk_add_nullity G hA
  have := cycleMatroid_corank_le_ncard_sdiff G hA; omega

private theorem tgSubsetCoeff_eq_div {α : Type u} {β : Type*} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (X Y : ℝ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {A : Set β} (hA : A ⊆ E(G)) :
    tgSubsetCoeff G X Y a b A = a ^ (E(G).ncard - G.cycleMatroid.rank) * b ^ G.cycleMatroid.rank *
      (X / b - 1) ^ G.cycleMatroid.corank A * (Y / a - 1) ^ G.cycleMatroid.nullity A := by
  have hX : X - b = b * (X / b - 1) := by field_simp
  have hY : Y - a = a * (Y / a - 1) := by field_simp
  simp only [tgSubsetCoeff, hX, hY, mul_pow]
  rw [show a ^ ((E(G) \ A).ncard - G.cycleMatroid.corank A) * b ^ G.cycleMatroid.rk A *
        (b ^ G.cycleMatroid.corank A * (X / b - 1) ^ G.cycleMatroid.corank A) *
        (a ^ G.cycleMatroid.nullity A * (Y / a - 1) ^ G.cycleMatroid.nullity A) =
      (a ^ ((E(G) \ A).ncard - G.cycleMatroid.corank A) * a ^ G.cycleMatroid.nullity A) *
        (b ^ G.cycleMatroid.rk A * b ^ G.cycleMatroid.corank A) *
        (X / b - 1) ^ G.cycleMatroid.corank A * (Y / a - 1) ^ G.cycleMatroid.nullity A by ring,
    ← pow_add, ← pow_add, ncard_sdiff_sub_corank_add_nullity G hA, G.cycleMatroid.rk_add_corank A]

private theorem sdiff_eq_insert_sdiff_singleton {β : Type*} {E A : Set β} {e : β}
    (he : e ∈ E) (hA : A ⊆ E \ {e}) : E \ A = insert e ((E \ {e}) \ A) := by
  classical
  have heA : e ∉ A := fun h ↦ (hA h).2 rfl
  ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hxE, hxA⟩ ↦ if hxe : x = e then Or.inl hxe else Or.inr ⟨⟨hxE, hxe⟩, hxA⟩,
    by rintro (rfl | ⟨⟨hxE, _⟩, hxA⟩) <;> exact ⟨by assumption, by assumption⟩⟩

private theorem sdiff_insert_eq {β : Type*} (E A : Set β) (e : β) :
    E \ insert e A = (E \ {e}) \ A := by ext; simp [not_or]; tauto

private theorem ncard_sdiff_of_subset_sdiff_singleton {β : Type*} {E A : Set β} (hE : E.Finite)
    {e : β} (he : e ∈ E) (hA : A ⊆ E \ {e}) : (E \ A).ncard = ((E \ {e}) \ A).ncard + 1 := by
  rw [sdiff_eq_insert_sdiff_singleton he hA,
    Set.ncard_insert_of_notMem (fun h : e ∈ (E \ {e}) \ A ↦ h.1.2 rfl) hE.sdiff.sdiff]

private theorem deleteEdges_rk_eq {α : Type u} {β : Type*} {G : Graph α β} {e : β} {A : Set β}
    (hA : A ⊆ E(G) \ {e}) : (G.deleteEdges {e}).cycleMatroid.rk A = G.cycleMatroid.rk A := by
  rw [G.cycleMatroid_deleteEdges, Matroid.delete_rk_eq,
    Set.sdiff_singleton_eq_self (fun h ↦ (hA h).2 rfl)]

private theorem deleteEdges_nullity_eq {α : Type u} {β : Type*} {G : Graph α β} {e : β}
    {A : Set β} (hA : A ⊆ E(G) \ {e}) :
    (G.deleteEdges {e}).cycleMatroid.nullity A = G.cycleMatroid.nullity A := by
  rw [Matroid.nullity_def, Matroid.nullity_def, deleteEdges_rk_eq hA, G.cycleMatroid_deleteEdges,
    Matroid.delete_ground, G.cycleMatroid_ground, Set.inter_eq_self_of_subset_left hA,
    Set.inter_eq_self_of_subset_left (hA.trans Set.sdiff_subset)]

private theorem tgSubsetCoeff_of_not_isColoop {α : Type u} {β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {e : β} (he : e ∈ E(G)) (hc : ¬ G.cycleMatroid.IsColoop e)
    {A : Set β} (hA : A ⊆ E(G) \ {e}) (X Y a b : ℝ) :
    tgSubsetCoeff G X Y a b A = a * tgSubsetCoeff (G.deleteEdges {e}) X Y a b A := by
  have hrk := deleteEdges_rk_eq hA; have hnul := deleteEdges_nullity_eq hA
  have hcor : (G.deleteEdges {e}).cycleMatroid.corank A = G.cycleMatroid.corank A := by
    rw [Matroid.corank_def, Matroid.corank_def, hrk, G.cycleMatroid_deleteEdges,
      Matroid.deleteElem_rank_eq_of_not_isColoop hc]
  have hle := cycleMatroid_corank_le_ncard_sdiff (G.deleteEdges {e})
    (G.edgeSet_deleteEdges {e} ▸ hA)
  have hcard : (E(G) \ A).ncard - G.cycleMatroid.corank A =
      ((E(G.deleteEdges {e}) \ A).ncard - (G.deleteEdges {e}).cycleMatroid.corank A) + 1 := by
    rw [G.edgeSet_deleteEdges] at hle ⊢
    have := ncard_sdiff_of_subset_sdiff_singleton (Set.toFinite E(G)) he hA; omega
  rw [tgSubsetCoeff, tgSubsetCoeff, hcard, hrk, hcor, hnul, pow_succ]; ring

private theorem tgSubsetCoeff_insert_of_isLoop {α : Type u} {β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {e : β} (hl : G.cycleMatroid.IsLoop e)
    {A : Set β} (hA : A ⊆ E(G) \ {e}) (X Y a b : ℝ) :
    tgSubsetCoeff G X Y a b (insert e A) =
      (Y - a) * tgSubsetCoeff (G.deleteEdges {e}) X Y a b A := by
  have heE : e ∈ E(G) := G.cycleMatroid_ground ▸ hl.mem_ground
  have hrk_ins : G.cycleMatroid.rk (insert e A) = G.cycleMatroid.rk A :=
    (G.cycleMatroid.mem_closure_iff_rk_insert_eq
      (G.cycleMatroid.isRkFinite_set A) hl.mem_ground).mp (hl.mem_closure A)
  have hrk_del := deleteEdges_rk_eq hA; have hA_sub : A ⊆ E(G) := hA.trans Set.sdiff_subset
  have hcor : G.cycleMatroid.corank (insert e A) = (G.deleteEdges {e}).cycleMatroid.corank A := by
    rw [Matroid.corank_def, Matroid.corank_def, hrk_ins, hrk_del, G.cycleMatroid_deleteEdges,
      Matroid.deleteElem_rank_eq_of_not_isColoop hl.not_isColoop]
  have hnul : G.cycleMatroid.nullity (insert e A) =
      (G.deleteEdges {e}).cycleMatroid.nullity A + 1 := by
    have h1 := deleteEdges_nullity_eq hA ▸ cycleMatroid_rk_add_nullity G hA_sub
    have h2 := cycleMatroid_rk_add_nullity G (Set.insert_subset heE hA_sub)
    rw [Set.ncard_insert_of_notMem (fun h ↦ (hA h).2 rfl) ((Set.toFinite E(G)).subset hA_sub),
      hrk_ins] at h2; omega
  rw [tgSubsetCoeff, tgSubsetCoeff, G.edgeSet_deleteEdges, ← sdiff_insert_eq, hrk_ins, hrk_del,
    hcor, hnul, pow_succ]; ring

private theorem tgSubsetCoeff_of_isColoop {α : Type u} {β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {e : β} (hc : G.cycleMatroid.IsColoop e)
    {A : Set β} (hA : A ⊆ E(G) \ {e}) (X Y a b : ℝ) :
    tgSubsetCoeff G X Y a b A = (X - b) * tgSubsetCoeff (G.deleteEdges {e}) X Y a b A := by
  have heE : e ∈ E(G) := G.cycleMatroid_ground ▸ hc.mem_ground
  have hrk := deleteEdges_rk_eq hA; have hnul := deleteEdges_nullity_eq hA
  have hrk_le := (G.deleteEdges {e}).cycleMatroid.rk_le_rank A
  have hrank : (G.deleteEdges {e}).cycleMatroid.rank + 1 = G.cycleMatroid.rank :=
    G.cycleMatroid_deleteEdges {e} ▸ hc.deleteElem_rank_add_one_eq
  have hcor : G.cycleMatroid.corank A = (G.deleteEdges {e}).cycleMatroid.corank A + 1 := by
    rw [Matroid.corank_def, Matroid.corank_def, ← hrk]; omega
  have hcard : (E(G) \ A).ncard - G.cycleMatroid.corank A =
      (E(G.deleteEdges {e}) \ A).ncard - (G.deleteEdges {e}).cycleMatroid.corank A := by
    rw [G.edgeSet_deleteEdges, hcor,
      ncard_sdiff_of_subset_sdiff_singleton (Set.toFinite E(G)) heE hA]; omega
  rw [tgSubsetCoeff, tgSubsetCoeff, hcard, hrk, hcor, hnul, pow_succ]; ring

private theorem tgSubsetCoeff_insert_of_isNonloop {α : Type u} {β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {e : β} (hnl : G.cycleMatroid.IsNonloop e)
    {A : Set β} (hA : A ⊆ E(G) \ {e}) (X Y a b : ℝ) :
    tgSubsetCoeff G X Y a b (insert e A) = b * tgSubsetCoeff (G.contractEdges {e}) X Y a b A := by
  have heE : e ∈ E(G) := G.cycleMatroid_ground ▸ hnl.mem_ground
  have hrk_ins : G.cycleMatroid.rk (insert e A) = (G.contractEdges {e}).cycleMatroid.rk A + 1 := by
    have h := G.cycleMatroid.contract_rk_add_rk_eq {e} A
    rw [Set.union_singleton, hnl.indep.rk_eq_ncard, Set.ncard_singleton,
      ← G.cycleMatroid_contractEdges] at h; exact h.symm
  have hrk_le := (G.contractEdges {e}).cycleMatroid.rk_le_rank A
  have hrank : (G.contractEdges {e}).cycleMatroid.rank + 1 = G.cycleMatroid.rank :=
    G.cycleMatroid_contractEdges {e} ▸ hnl.contractElem_rank_add_one_eq
  have hcor : G.cycleMatroid.corank (insert e A) = (G.contractEdges {e}).cycleMatroid.corank A := by
    rw [Matroid.corank_def, Matroid.corank_def, hrk_ins]; omega
  have hA_sub : A ⊆ E(G) := hA.trans Set.sdiff_subset
  have hnul : G.cycleMatroid.nullity (insert e A) =
      (G.contractEdges {e}).cycleMatroid.nullity A := by
    have h1 := cycleMatroid_rk_add_nullity G (Set.insert_subset heE hA_sub)
    have h2 := cycleMatroid_rk_add_nullity (G.contractEdges {e}) (G.edgeSet_contractEdges {e} ▸ hA)
    rw [Set.ncard_insert_of_notMem (fun h ↦ (hA h).2 rfl) ((Set.toFinite E(G)).subset hA_sub),
      hrk_ins] at h1; omega
  rw [tgSubsetCoeff, tgSubsetCoeff, G.edgeSet_contractEdges, ← sdiff_insert_eq, hrk_ins, hcor,
    hnul, pow_succ]; ring

private theorem tgSubsetCoeff_insert_of_isColoop {α : Type u} {β : Type*} {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {e : β} (hc : G.cycleMatroid.IsColoop e)
    {A : Set β} (hA : A ⊆ E(G) \ {e}) (X Y a b : ℝ) :
    tgSubsetCoeff G X Y a b (insert e A) = b * tgSubsetCoeff (G.deleteEdges {e}) X Y a b A := by
  have hmat : (G.contractEdges {e}).cycleMatroid = (G.deleteEdges {e}).cycleMatroid := by
    rw [G.cycleMatroid_contractEdges, G.cycleMatroid_deleteEdges,
      Matroid.contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.mpr hc)]
  rw [tgSubsetCoeff_insert_of_isNonloop hc.isNonloop hA]
  simp only [tgSubsetCoeff, G.edgeSet_contractEdges, G.edgeSet_deleteEdges, hmat]

private noncomputable def tgFinsumWith {α : Type u} {β Ω : Type*} [DecidableEq Ω]
    (G : Graph α β) (φ : Set β → Finset Ω) (X Y a b : ℝ) : SubsetUnionAlgebra Ω :=
  ∑ᶠ A : {A : Set β // A ⊆ E(G)},
    algebraMap ℝ (SubsetUnionAlgebra Ω) (tgSubsetCoeff G X Y a b A.1) *
      SubsetUnionAlgebra.elem (φ A.1)

private noncomputable abbrev tgSum {α : Type u} {β Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Graph α β) (s : ↥E(G) → Ω) (X Y a b : ℝ) : SubsetUnionAlgebra Ω :=
  tgFinsumWith G (fun A ↦ labelImage s (E(G) \ A)) X Y a b

private noncomputable abbrev dualSum {α : Type u} {β Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Graph α β) (s : ↥E(G) → Ω) (X Y a b : ℝ) : SubsetUnionAlgebra Ω :=
  tgFinsumWith G (labelImage s) X Y a b

private theorem tgFinsumWith_of_empty {α : Type u} {β Ω : Type*} [DecidableEq Ω]
    {G : Graph α β} (hE : E(G) = ∅) {φ : Set β → Finset Ω} (hφ : φ ∅ = ∅) (X Y a b : ℝ) :
    tgFinsumWith G φ X Y a b = 1 := by
  have hrank : G.cycleMatroid.rank = 0 := by
    rw [← Matroid.rk_ground, G.cycleMatroid_ground, hE, Matroid.rk_empty]
  have hc0 : tgSubsetCoeff G X Y a b ∅ = 1 := by
    simp [tgSubsetCoeff, hE, Matroid.corank_empty, hrank]
  rw [tgFinsumWith, finsum_subtype_powerset_empty hE
    (fun A ↦ algebraMap ℝ (SubsetUnionAlgebra Ω) (tgSubsetCoeff G X Y a b A) *
      SubsetUnionAlgebra.elem (φ A)), hc0, map_one, hφ, SubsetUnionAlgebra.elem_empty, mul_one]

private theorem evalWeight_tgFinsumWith {α : Type u} {β Ω : Type*} [DecidableEq Ω]
    (w : Finset Ω → ℝ) (G : Graph α β) [Finite E(G)] (φ : Set β → Finset Ω) (X Y a b : ℝ) :
    SubsetUnionAlgebra.evalWeight w (tgFinsumWith G φ X Y a b) =
      ∑ᶠ A : {A : Set β // A ⊆ E(G)}, tgSubsetCoeff G X Y a b A.1 * w (φ A.1) := by
  have : Finite {A : Set β // A ⊆ E(G)} := (Set.toFinite E(G)).powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ E(G)} := Fintype.ofFinite _
  rw [tgFinsumWith, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  exact sum_congr rfl fun A _ ↦ by
    rw [SubsetUnionAlgebra.evalWeight_algebraMap_mul, SubsetUnionAlgebra.evalWeight_elem]

private theorem tgFinsumWith_split {α α₁ α₂ : Type u} {β Ω : Type*} [DecidableEq Ω]
    {G : Graph α β} [Finite E(G)] {G₁ : Graph α₁ β} {G₂ : Graph α₂ β}
    {e : β} (he : e ∈ E(G)) (hE₁ : E(G₁) = E(G) \ {e}) (hE₂ : E(G₂) = E(G) \ {e})
    {φ φ₁ φ₂ : Set β → Finset Ω} {c₁ c₂ : ℝ} {z₁ z₂ : SubsetUnionAlgebra Ω} {X Y a b : ℝ}
    (hc₁ : ∀ ⦃A⦄, A ⊆ E(G) \ {e} → tgSubsetCoeff G X Y a b A = c₁ * tgSubsetCoeff G₁ X Y a b A)
    (hc₂ : ∀ ⦃A⦄, A ⊆ E(G) \ {e} →
      tgSubsetCoeff G X Y a b (insert e A) = c₂ * tgSubsetCoeff G₂ X Y a b A)
    (hφ₁ : ∀ ⦃A⦄, A ⊆ E(G) \ {e} →
      SubsetUnionAlgebra.elem (φ A) = z₁ * SubsetUnionAlgebra.elem (φ₁ A))
    (hφ₂ : ∀ ⦃A⦄, A ⊆ E(G) \ {e} →
      SubsetUnionAlgebra.elem (φ (insert e A)) = z₂ * SubsetUnionAlgebra.elem (φ₂ A)) :
    tgFinsumWith G φ X Y a b =
      algebraMap ℝ (SubsetUnionAlgebra Ω) c₁ * z₁ * tgFinsumWith G₁ φ₁ X Y a b +
        algebraMap ℝ (SubsetUnionAlgebra Ω) c₂ * z₂ * tgFinsumWith G₂ φ₂ X Y a b := by
  have : Finite {A : Set β // A ⊆ E(G) \ {e}} := (Set.toFinite E(G)).sdiff.powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ E(G) \ {e}} := Fintype.ofFinite _
  have : Finite {A : Set β // A ⊆ E(G₁)} := (hE₁ ▸ (Set.toFinite E(G)).sdiff).powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ E(G₁)} := Fintype.ofFinite _
  have : Finite {A : Set β // A ⊆ E(G₂)} := (hE₂ ▸ (Set.toFinite E(G)).sdiff).powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ E(G₂)} := Fintype.ofFinite _
  rw [tgFinsumWith, finsum_subtype_powerset_sdiff_elem (Set.toFinite E(G)) he
    (fun A ↦ algebraMap ℝ (SubsetUnionAlgebra Ω) (tgSubsetCoeff G X Y a b A) *
      SubsetUnionAlgebra.elem (φ A))]
  simp only [tgFinsumWith, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine congrArg₂ (· + ·)
    (Fintype.sum_equiv (Equiv.subtypeEquivRight fun A ↦ by rw [hE₁]) _ _ fun A ↦ by
      simp only [Equiv.subtypeEquivRight_apply_coe]; rw [hc₁ A.2, map_mul, hφ₁ A.2]; ring)
    (Fintype.sum_equiv (Equiv.subtypeEquivRight fun A ↦ by rw [hE₂]) _ _ fun A ↦ by
      simp only [Equiv.subtypeEquivRight_apply_coe]; rw [hc₂ A.2, map_mul, hφ₂ A.2]; ring)

private theorem elem_sdiff_del {α : Type u} {β Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {G : Graph α β} (s : ↥E(G) → Ω) {e : β} (he : e ∈ E(G)) {A : Set β} (hA : A ⊆ E(G) \ {e}) :
    SubsetUnionAlgebra.elem (labelImage s (E(G) \ A)) = SubsetUnionAlgebra.elem (labelImage s {e}) *
      SubsetUnionAlgebra.elem (labelImage (deleteEdgesLabel s {e}) (E(G.deleteEdges {e}) \ A)) := by
  rw [sdiff_eq_insert_sdiff_singleton he hA, ← Set.singleton_union, labelImage_union,
    SubsetUnionAlgebra.elem_mul,
    labelImage_deleteEdgesLabel s (G.edgeSet_deleteEdges {e} ▸ Set.sdiff_subset),
    G.edgeSet_deleteEdges]

private theorem elem_sdiff_ins_del {α : Type u} {β Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {G : Graph α β} (s : ↥E(G) → Ω) (e : β) (A : Set β) :
    SubsetUnionAlgebra.elem (labelImage s (E(G) \ insert e A)) = 1 *
      SubsetUnionAlgebra.elem (labelImage (deleteEdgesLabel s {e}) (E(G.deleteEdges {e}) \ A)) := by
  rw [one_mul, sdiff_insert_eq,
    labelImage_deleteEdgesLabel s (G.edgeSet_deleteEdges {e} ▸ Set.sdiff_subset),
    G.edgeSet_deleteEdges]

private theorem elem_sdiff_ins_con {α : Type u} {β Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {G : Graph α β} (s : ↥E(G) → Ω) (e : β) (A : Set β) :
    SubsetUnionAlgebra.elem (labelImage s (E(G) \ insert e A)) = 1 * SubsetUnionAlgebra.elem
      (labelImage (contractEdgesLabel s {e}) (E(G.contractEdges {e}) \ A)) := by
  rw [one_mul, sdiff_insert_eq,
    labelImage_contractEdgesLabel s (G.edgeSet_contractEdges {e} ▸ Set.sdiff_subset),
    G.edgeSet_contractEdges]

private theorem tgSum_of_isLoop {α : Type u} {β Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {G : Graph α β} [Finite V(G)] [Finite E(G)] {e : β} (hl : G.cycleMatroid.IsLoop e)
    (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    tgSum G s X Y a b =
      algebraMap ℝ (SubsetUnionAlgebra Ω) a * SubsetUnionAlgebra.elem (labelImage s {e}) *
          tgSum (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        algebraMap ℝ (SubsetUnionAlgebra Ω) (Y - a) *
          tgSum (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b := by
  have he : e ∈ E(G) := G.cycleMatroid_ground ▸ hl.mem_ground
  simpa only [mul_one] using tgFinsumWith_split he (G.edgeSet_deleteEdges {e})
    (G.edgeSet_deleteEdges {e}) (fun _ hA ↦ tgSubsetCoeff_of_not_isColoop he hl.not_isColoop hA ..)
    (fun _ hA ↦ tgSubsetCoeff_insert_of_isLoop hl hA ..)
    (fun _ hA ↦ elem_sdiff_del s he hA) (fun A _ ↦ elem_sdiff_ins_del s e A)

private theorem tgSum_of_isColoop {α : Type u} {β Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {G : Graph α β} [Finite V(G)] [Finite E(G)] {e : β} (hc : G.cycleMatroid.IsColoop e)
    (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    tgSum G s X Y a b =
      algebraMap ℝ (SubsetUnionAlgebra Ω) (X - b) * SubsetUnionAlgebra.elem (labelImage s {e}) *
          tgSum (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        algebraMap ℝ (SubsetUnionAlgebra Ω) b *
          tgSum (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b := by
  have he : e ∈ E(G) := G.cycleMatroid_ground ▸ hc.mem_ground
  simpa only [mul_one] using tgFinsumWith_split he (G.edgeSet_deleteEdges {e})
    (G.edgeSet_deleteEdges {e}) (fun _ hA ↦ tgSubsetCoeff_of_isColoop hc hA ..)
    (fun _ hA ↦ tgSubsetCoeff_insert_of_isColoop hc hA ..)
    (fun _ hA ↦ elem_sdiff_del s he hA) (fun A _ ↦ elem_sdiff_ins_del s e A)

private theorem tgSum_of_ordinary {α : Type u} {β Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {G : Graph α β} [Finite V(G)] [Finite E(G)] {e : β} (he : e ∈ E(G))
    (hl : ¬ G.cycleMatroid.IsLoop e) (hc : ¬ G.cycleMatroid.IsColoop e)
    (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    tgSum G s X Y a b =
      algebraMap ℝ (SubsetUnionAlgebra Ω) a * SubsetUnionAlgebra.elem (labelImage s {e}) *
          tgSum (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        algebraMap ℝ (SubsetUnionAlgebra Ω) b *
          tgSum (G.contractEdges {e}) (contractEdgesLabel s {e}) X Y a b := by
  have hnl := Matroid.isNonloop_of_not_isLoop (G.cycleMatroid_ground.symm ▸ he) hl
  simpa only [mul_one] using tgFinsumWith_split he (G.edgeSet_deleteEdges {e})
    (G.edgeSet_contractEdges {e}) (fun _ hA ↦ tgSubsetCoeff_of_not_isColoop he hc hA ..)
    (fun _ hA ↦ tgSubsetCoeff_insert_of_isNonloop hnl hA ..)
    (fun _ hA ↦ elem_sdiff_del s he hA) (fun A _ ↦ elem_sdiff_ins_con s e A)

private theorem ncard_sdiff_singleton_le {β : Type*} {E : Set β} (hfin : E.Finite) {n : ℕ}
    (hn : E.ncard ≤ n + 1) {e : β} (he : e ∈ E) : (E \ {e}).ncard ≤ n := by
  have := Set.ncard_sdiff_singleton_add_one he hfin; omega

private theorem univTGPoly_eq_tgSum_aux {β Ω : Type*} [Fintype Ω] [DecidableEq Ω] (X Y a b : ℝ) :
    ∀ (n : ℕ) {α : Type u} (G : Graph α β) [Finite V(G)] [Finite E(G)],
      E(G).ncard ≤ n → ∀ (s : ↥E(G) → Ω), univTGPoly G s X Y a b = tgSum G s X Y a b
  | 0, _, G, _, _, hn, s => by
    have hE : E(G) = ∅ := (Set.ncard_eq_zero (Set.toFinite E(G))).mp (Nat.eq_zero_of_le_zero hn)
    rw [univTGPoly_of_edgeSet_eq_empty hE]
    exact (tgFinsumWith_of_empty hE (by ext ω; simp [Set.ext_iff.mp hE]) X Y a b).symm
  | n + 1, _, G, _, _, hn, s => by
    by_cases hE : E(G) = ∅
    · rw [univTGPoly_of_edgeSet_eq_empty hE]
      exact (tgFinsumWith_of_empty hE (by ext ω; simp [Set.ext_iff.mp hE]) X Y a b).symm
    · have hne : E(G).Nonempty := Set.nonempty_iff_ne_empty.mpr hE
      have hle := ncard_sdiff_singleton_le (Set.toFinite E(G)) hn hne.some_mem
      have hdel : E(G.deleteEdges {hne.some}).ncard ≤ n := G.edgeSet_deleteEdges _ ▸ hle
      have hcon : E(G.contractEdges {hne.some}).ncard ≤ n := G.edgeSet_contractEdges _ ▸ hle
      by_cases hl : ∃ x ∈ V(G), G.IsLoopAt hne.some x
      · rw [univTGPoly_of_isLoopAt_some hne hl,
          univTGPoly_eq_tgSum_aux X Y a b n (G.deleteEdges {hne.some}) hdel,
          tgSum_of_isLoop (G.cycleMatroid_isLoop_iff.mpr hl)]
      · by_cases hb : G.IsBridge hne.some
        · rw [univTGPoly_of_isBridge_some hne hb,
            univTGPoly_eq_tgSum_aux X Y a b n (G.deleteEdges {hne.some}) hdel,
            tgSum_of_isColoop (G.cycleMatroid_isColoop_iff.mpr hb)]
        · rw [univTGPoly_of_not_isLoopAt_of_not_isBridge_some hne hl hb,
            univTGPoly_eq_tgSum_aux X Y a b n (G.deleteEdges {hne.some}) hdel,
            univTGPoly_eq_tgSum_aux X Y a b n (G.contractEdges {hne.some}) hcon,
            tgSum_of_ordinary hne.some_mem (mt G.cycleMatroid_isLoop_iff.mp hl)
              (mt G.cycleMatroid_isColoop_iff.mp hb)]

end InternalHelpers

/-! ### Closed-form subset expansions and arbitrary-edge recurrences for `univTGPoly` -/

section TutteGrothendieckClosedFormAndRecurrence
variable {α : Type u} {β Ω : Type*} [Fintype Ω]

/-- Polynomial subset-sum expansion of `univTGPoly` over all edge subsets `A ⊆ E(G)`. -/
theorem univTGPoly_eq_finsum_rk [DecidableEq Ω] (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    univTGPoly G s X Y a b = ∑ᶠ A : {A : Set β // A ⊆ E(G)},
      algebraMap ℝ (SubsetUnionAlgebra Ω)
        (a ^ ((E(G) \ (A : Set β)).ncard - G.cycleMatroid.corank (A : Set β)) *
          b ^ G.cycleMatroid.rk (A : Set β) * (X - b) ^ G.cycleMatroid.corank (A : Set β) *
          (Y - a) ^ G.cycleMatroid.nullity (A : Set β)) *
        SubsetUnionAlgebra.elem (labelImage s (E(G) \ (A : Set β))) :=
  univTGPoly_eq_tgSum_aux X Y a b E(G).ncard G le_rfl s

/-- Corank-nullity subset-sum expansion of `univTGPoly` when `a ≠ 0` and `b ≠ 0`. -/
theorem univTGPoly_eq_finsum [DecidableEq Ω] (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (s : ↥E(G) → Ω) {X Y a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    univTGPoly G s X Y a b = ∑ᶠ A : {A : Set β // A ⊆ E(G)},
      algebraMap ℝ (SubsetUnionAlgebra Ω)
        (a ^ (E(G).ncard - G.cycleMatroid.rank) * b ^ G.cycleMatroid.rank *
          (X / b - 1) ^ G.cycleMatroid.corank (A : Set β) *
          (Y / a - 1) ^ G.cycleMatroid.nullity (A : Set β)) *
        SubsetUnionAlgebra.elem (labelImage s (E(G) \ (A : Set β))) := by
  rw [univTGPoly_eq_finsum_rk]
  exact finsum_congr fun A ↦ by rw [← tgSubsetCoeff_eq_div G X Y ha hb A.2]; rfl

/-- Polynomial subset-sum expansion of `weightedTGPolyWith` along `w : Finset Ω → ℝ`. -/
theorem weightedTGPolyWith_eq_finsum_rk (w : Finset Ω → ℝ) (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedTGPolyWith w G s X Y a b = ∑ᶠ A : {A : Set β // A ⊆ E(G)},
      a ^ ((E(G) \ (A : Set β)).ncard - G.cycleMatroid.corank (A : Set β)) *
        b ^ G.cycleMatroid.rk (A : Set β) * (X - b) ^ G.cycleMatroid.corank (A : Set β) *
        (Y - a) ^ G.cycleMatroid.nullity (A : Set β) * w (labelImage s (E(G) \ (A : Set β))) := by
  classical
  rw [weightedTGPolyWith_def, univTGPoly_eq_tgSum_aux X Y a b E(G).ncard G le_rfl s,
    evalWeight_tgFinsumWith]; rfl

/-- Polynomial subset-sum expansion of `weightedTGPoly` valid for arbitrary `X, Y, a, b : ℝ`. -/
theorem weightedTGPoly_eq_finsum_rk {d : ℕ} (f : Space Ω d) (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedTGPoly f G s X Y a b = ∑ᶠ A : {A : Set β // A ⊆ E(G)},
      a ^ ((E(G) \ (A : Set β)).ncard - G.cycleMatroid.corank (A : Set β)) *
        b ^ G.cycleMatroid.rk (A : Set β) * (X - b) ^ G.cycleMatroid.corank (A : Set β) *
        (Y - a) ^ G.cycleMatroid.nullity (A : Set β) *
        upwardExt f (labelImage s (E(G) \ (A : Set β))) := by
  rw [weightedTGPoly_def, weightedTGPolyWith_eq_finsum_rk]

/-- Corank-nullity subset-sum expansion of `weightedTGPoly` when `a ≠ 0` and `b ≠ 0`. -/
theorem weightedTGPoly_eq_finsum {d : ℕ} (f : Space Ω d) (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (s : ↥E(G) → Ω) {X Y a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    weightedTGPoly f G s X Y a b = ∑ᶠ A : {A : Set β // A ⊆ E(G)},
      a ^ (E(G).ncard - G.cycleMatroid.rank) * b ^ G.cycleMatroid.rank *
        (X / b - 1) ^ G.cycleMatroid.corank (A : Set β) *
        (Y / a - 1) ^ G.cycleMatroid.nullity (A : Set β) *
        upwardExt f (labelImage s (E(G) \ (A : Set β))) := by
  rw [weightedTGPoly_eq_finsum_rk]
  exact finsum_congr fun A ↦ by
    have h := tgSubsetCoeff_eq_div G X Y ha hb A.2; simp only [tgSubsetCoeff] at h; rw [h]

/-- Arbitrary-edge loop recurrence for `univTGPoly`. -/
theorem univTGPoly_of_isLoopAt [DecidableEq Ω] {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {e : β} {x : α} (hl : G.IsLoopAt e x) (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    univTGPoly G s X Y a b =
      algebraMap ℝ (SubsetUnionAlgebra Ω) a * SubsetUnionAlgebra.elem (labelImage s {e}) *
          univTGPoly (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        algebraMap ℝ (SubsetUnionAlgebra Ω) (Y - a) *
          univTGPoly (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b := by
  rw [univTGPoly_eq_tgSum_aux X Y a b E(G).ncard G le_rfl s,
    univTGPoly_eq_tgSum_aux X Y a b _ (G.deleteEdges {e}) le_rfl,
    tgSum_of_isLoop (G.cycleMatroid_isLoop_iff_exists_isLoopAt.mpr ⟨x, hl⟩)]

/-- Arbitrary-edge bridge recurrence for `univTGPoly`. -/
theorem univTGPoly_of_isBridge [DecidableEq Ω] {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {e : β} (hb : G.IsBridge e) (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    univTGPoly G s X Y a b =
      algebraMap ℝ (SubsetUnionAlgebra Ω) (X - b) * SubsetUnionAlgebra.elem (labelImage s {e}) *
          univTGPoly (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        algebraMap ℝ (SubsetUnionAlgebra Ω) b *
          univTGPoly (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b := by
  rw [univTGPoly_eq_tgSum_aux X Y a b E(G).ncard G le_rfl s,
    univTGPoly_eq_tgSum_aux X Y a b _ (G.deleteEdges {e}) le_rfl,
    tgSum_of_isColoop (G.cycleMatroid_isColoop_iff.mpr hb)]

/-- Arbitrary-edge deletion-contraction recurrence for `univTGPoly` at an ordinary edge. -/
theorem univTGPoly_of_not_isLoopAt_of_not_isBridge [DecidableEq Ω] {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {e : β} (he : e ∈ E(G)) (hl : ¬ ∃ x ∈ V(G), G.IsLoopAt e x)
    (hb : ¬ G.IsBridge e) (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    univTGPoly G s X Y a b =
      algebraMap ℝ (SubsetUnionAlgebra Ω) a * SubsetUnionAlgebra.elem (labelImage s {e}) *
          univTGPoly (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        algebraMap ℝ (SubsetUnionAlgebra Ω) b *
          univTGPoly (G.contractEdges {e}) (contractEdgesLabel s {e}) X Y a b := by
  rw [univTGPoly_eq_tgSum_aux X Y a b E(G).ncard G le_rfl s,
    univTGPoly_eq_tgSum_aux X Y a b _ (G.deleteEdges {e}) le_rfl,
    univTGPoly_eq_tgSum_aux X Y a b _ (G.contractEdges {e}) le_rfl,
    tgSum_of_ordinary he (mt G.cycleMatroid_isLoop_iff.mp hl)
      (mt G.cycleMatroid_isColoop_iff.mp hb)]

/-- Arbitrary-edge loop recurrence for `weightedTGPolyWith`. -/
theorem weightedTGPolyWith_of_isLoopAt [DecidableEq Ω] (w : Finset Ω → ℝ) {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {e : β} {x : α} (hl : G.IsLoopAt e x) (s : ↥E(G) → Ω)
    (X Y a b : ℝ) :
    weightedTGPolyWith w G s X Y a b =
      a * weightedTGPolyWith (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) w)
          (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        (Y - a) * weightedTGPolyWith w (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b := by
  rw [weightedTGPolyWith_def, univTGPoly_of_isLoopAt hl, map_add,
    SubsetUnionAlgebra.evalWeight_algebraMap_mul_elem_mul,
    SubsetUnionAlgebra.evalWeight_algebraMap_mul, ← weightedTGPolyWith_def,
    ← weightedTGPolyWith_def]

/-- Arbitrary-edge bridge recurrence for `weightedTGPolyWith`. -/
theorem weightedTGPolyWith_of_isBridge [DecidableEq Ω] (w : Finset Ω → ℝ) {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {e : β} (hb : G.IsBridge e) (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedTGPolyWith w G s X Y a b =
      (X - b) * weightedTGPolyWith (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) w)
          (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        b * weightedTGPolyWith w (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b := by
  rw [weightedTGPolyWith_def, univTGPoly_of_isBridge hb, map_add,
    SubsetUnionAlgebra.evalWeight_algebraMap_mul_elem_mul,
    SubsetUnionAlgebra.evalWeight_algebraMap_mul, ← weightedTGPolyWith_def,
    ← weightedTGPolyWith_def]

/-- Arbitrary-edge ordinary deletion-contraction recurrence for `weightedTGPolyWith`. -/
theorem weightedTGPolyWith_of_not_isLoopAt_of_not_isBridge [DecidableEq Ω] (w : Finset Ω → ℝ)
    {G : Graph α β} [Finite V(G)] [Finite E(G)] {e : β} (he : e ∈ E(G))
    (hl : ¬ ∃ x ∈ V(G), G.IsLoopAt e x) (hb : ¬ G.IsBridge e) (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedTGPolyWith w G s X Y a b =
      a * weightedTGPolyWith (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) w)
          (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        b * weightedTGPolyWith w (G.contractEdges {e}) (contractEdgesLabel s {e}) X Y a b := by
  rw [weightedTGPolyWith_def, univTGPoly_of_not_isLoopAt_of_not_isBridge he hl hb, map_add,
    SubsetUnionAlgebra.evalWeight_algebraMap_mul_elem_mul,
    SubsetUnionAlgebra.evalWeight_algebraMap_mul, ← weightedTGPolyWith_def,
    ← weightedTGPolyWith_def]

/-- Arbitrary-edge loop recurrence for `weightedTGPoly`. -/
theorem weightedTGPoly_of_isLoopAt [DecidableEq Ω] {d : ℕ} (f : Space Ω d) {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {e : β} {x : α} (hl : G.IsLoopAt e x) (s : ↥E(G) → Ω)
    (X Y a b : ℝ) :
    weightedTGPoly f G s X Y a b =
      a * weightedTGPolyWith (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) (upwardExt f))
          (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        (Y - a) * weightedTGPoly f (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b := by
  rw [weightedTGPoly_def, weightedTGPolyWith_of_isLoopAt (upwardExt f) hl, ← weightedTGPoly_def]

/-- Arbitrary-edge repaired bridge recurrence for `weightedTGPoly`. -/
theorem weightedTGPoly_of_isBridge [DecidableEq Ω] {d : ℕ} (f : Space Ω d) {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {e : β} (hb : G.IsBridge e) (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedTGPoly f G s X Y a b =
      (X - b) * weightedTGPolyWith (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) (upwardExt f))
          (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        b * weightedTGPoly f (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b := by
  rw [weightedTGPoly_def, weightedTGPolyWith_of_isBridge (upwardExt f) hb, ← weightedTGPoly_def]

/-- Arbitrary-edge ordinary deletion-contraction recurrence for `weightedTGPoly`. -/
theorem weightedTGPoly_of_not_isLoopAt_of_not_isBridge [DecidableEq Ω] {d : ℕ}
    (f : Space Ω d) {G : Graph α β} [Finite V(G)] [Finite E(G)] {e : β} (he : e ∈ E(G))
    (hl : ¬ ∃ x ∈ V(G), G.IsLoopAt e x) (hb : ¬ G.IsBridge e) (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedTGPoly f G s X Y a b =
      a * weightedTGPolyWith (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) (upwardExt f))
          (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        b * weightedTGPoly f (G.contractEdges {e}) (contractEdgesLabel s {e}) X Y a b := by
  rw [weightedTGPoly_def, weightedTGPolyWith_of_not_isLoopAt_of_not_isBridge (upwardExt f) he hl hb,
    ← weightedTGPoly_def]

end TutteGrothendieckClosedFormAndRecurrence

/-! ### Dual recursive polynomial $P_f(G(s); X, Y, a, b)$ and harmonic duality -/

section HarmonicDualPolynomial

private noncomputable def univHarmDualPolyAux {β Ω : Type*} [Fintype Ω] (X Y a b : ℝ) :
    ∀ (n : ℕ) {α : Type u} (G : Graph α β) [Finite V(G)] [Finite E(G)],
      E(G).ncard ≤ n → (↥E(G) → Ω) → SubsetUnionAlgebra Ω
  | 0, _, _, _, _, _, _ => 1
  | n + 1, _, G, _, _, hn, s => by
    classical
    exact if hE : E(G) = ∅ then 1 else
      let e : β := (Set.nonempty_iff_ne_empty.mpr hE).some
      let he : e ∈ E(G) := (Set.nonempty_iff_ne_empty.mpr hE).some_mem
      let hle := ncard_sdiff_singleton_le (Set.toFinite E(G)) hn he
      let hdel : E(G.deleteEdges {e}).ncard ≤ n := G.edgeSet_deleteEdges {e} ▸ hle
      let hcon : E(G.contractEdges {e}).ncard ≤ n := G.edgeSet_contractEdges {e} ▸ hle
      if ∃ x ∈ V(G), G.IsLoopAt e x then
        algebraMap ℝ (SubsetUnionAlgebra Ω) a *
            univHarmDualPolyAux X Y a b n (G.deleteEdges {e}) hdel (deleteEdgesLabel s {e}) +
          algebraMap ℝ (SubsetUnionAlgebra Ω) (Y - a) * SubsetUnionAlgebra.elem (labelImage s {e}) *
            univHarmDualPolyAux X Y a b n (G.deleteEdges {e}) hdel (deleteEdgesLabel s {e})
      else if G.IsBridge e then
        algebraMap ℝ (SubsetUnionAlgebra Ω) (X - b) *
            univHarmDualPolyAux X Y a b n (G.deleteEdges {e}) hdel (deleteEdgesLabel s {e}) +
          algebraMap ℝ (SubsetUnionAlgebra Ω) b * SubsetUnionAlgebra.elem (labelImage s {e}) *
            univHarmDualPolyAux X Y a b n (G.deleteEdges {e}) hdel (deleteEdgesLabel s {e})
      else
        algebraMap ℝ (SubsetUnionAlgebra Ω) a *
            univHarmDualPolyAux X Y a b n (G.deleteEdges {e}) hdel (deleteEdgesLabel s {e}) +
          algebraMap ℝ (SubsetUnionAlgebra Ω) b * SubsetUnionAlgebra.elem (labelImage s {e}) *
            univHarmDualPolyAux X Y a b n (G.contractEdges {e}) hcon (contractEdgesLabel s {e})

private theorem univHarmDualPolyAux_of_empty {β Ω : Type*} [Fintype Ω] (X Y a b : ℝ) :
    ∀ (n : ℕ) {α : Type u} (G : Graph α β) [Finite V(G)] [Finite E(G)]
      (hn : E(G).ncard ≤ n) (s : ↥E(G) → Ω), E(G) = ∅ → univHarmDualPolyAux X Y a b n G hn s = 1
  | 0, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, _, hE => by simp [univHarmDualPolyAux, hE]

private theorem dualSum_of_isLoop {α : Type u} {β Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {G : Graph α β} [Finite V(G)] [Finite E(G)] {e : β} (hl : G.cycleMatroid.IsLoop e)
    (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    dualSum G s X Y a b =
      algebraMap ℝ (SubsetUnionAlgebra Ω) a *
          dualSum (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        algebraMap ℝ (SubsetUnionAlgebra Ω) (Y - a) * SubsetUnionAlgebra.elem (labelImage s {e}) *
          dualSum (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b := by
  have he : e ∈ E(G) := G.cycleMatroid_ground ▸ hl.mem_ground
  simpa only [mul_one] using tgFinsumWith_split (φ := labelImage s)
    (φ₁ := labelImage (deleteEdgesLabel s {e})) (φ₂ := labelImage (deleteEdgesLabel s {e}))
    (z₁ := 1) (z₂ := SubsetUnionAlgebra.elem (labelImage s {e})) he (G.edgeSet_deleteEdges {e})
    (G.edgeSet_deleteEdges {e}) (fun _ hA ↦ tgSubsetCoeff_of_not_isColoop he hl.not_isColoop hA ..)
    (fun _ hA ↦ tgSubsetCoeff_insert_of_isLoop hl hA ..)
    (fun _ hA ↦ by rw [one_mul, labelImage_deleteEdgesLabel s hA])
    (fun _ hA ↦ by rw [← Set.singleton_union, labelImage_union, SubsetUnionAlgebra.elem_mul,
      labelImage_deleteEdgesLabel s hA])

private theorem dualSum_of_isColoop {α : Type u} {β Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {G : Graph α β} [Finite V(G)] [Finite E(G)] {e : β} (hc : G.cycleMatroid.IsColoop e)
    (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    dualSum G s X Y a b =
      algebraMap ℝ (SubsetUnionAlgebra Ω) (X - b) *
          dualSum (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        algebraMap ℝ (SubsetUnionAlgebra Ω) b * SubsetUnionAlgebra.elem (labelImage s {e}) *
          dualSum (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b := by
  have he : e ∈ E(G) := G.cycleMatroid_ground ▸ hc.mem_ground
  simpa only [mul_one] using tgFinsumWith_split (φ := labelImage s)
    (φ₁ := labelImage (deleteEdgesLabel s {e})) (φ₂ := labelImage (deleteEdgesLabel s {e}))
    (z₁ := 1) (z₂ := SubsetUnionAlgebra.elem (labelImage s {e})) he (G.edgeSet_deleteEdges {e})
    (G.edgeSet_deleteEdges {e}) (fun _ hA ↦ tgSubsetCoeff_of_isColoop hc hA ..)
    (fun _ hA ↦ tgSubsetCoeff_insert_of_isColoop hc hA ..)
    (fun _ hA ↦ by rw [one_mul, labelImage_deleteEdgesLabel s hA])
    (fun _ hA ↦ by rw [← Set.singleton_union, labelImage_union, SubsetUnionAlgebra.elem_mul,
      labelImage_deleteEdgesLabel s hA])

private theorem dualSum_of_ordinary {α : Type u} {β Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {G : Graph α β} [Finite V(G)] [Finite E(G)] {e : β} (he : e ∈ E(G))
    (hl : ¬ G.cycleMatroid.IsLoop e) (hc : ¬ G.cycleMatroid.IsColoop e)
    (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    dualSum G s X Y a b =
      algebraMap ℝ (SubsetUnionAlgebra Ω) a *
          dualSum (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        algebraMap ℝ (SubsetUnionAlgebra Ω) b * SubsetUnionAlgebra.elem (labelImage s {e}) *
          dualSum (G.contractEdges {e}) (contractEdgesLabel s {e}) X Y a b := by
  have hnl := Matroid.isNonloop_of_not_isLoop (G.cycleMatroid_ground.symm ▸ he) hl
  simpa only [mul_one] using tgFinsumWith_split (φ := labelImage s)
    (φ₁ := labelImage (deleteEdgesLabel s {e})) (φ₂ := labelImage (contractEdgesLabel s {e}))
    (z₁ := 1) (z₂ := SubsetUnionAlgebra.elem (labelImage s {e})) he (G.edgeSet_deleteEdges {e})
    (G.edgeSet_contractEdges {e}) (fun _ hA ↦ tgSubsetCoeff_of_not_isColoop he hc hA ..)
    (fun _ hA ↦ tgSubsetCoeff_insert_of_isNonloop hnl hA ..)
    (fun _ hA ↦ by rw [one_mul, labelImage_deleteEdgesLabel s hA])
    (fun _ hA ↦ by rw [← Set.singleton_union, labelImage_union, SubsetUnionAlgebra.elem_mul,
      labelImage_contractEdgesLabel s hA])

private theorem univHarmDualPolyAux_eq_dualSum {β Ω : Type*} [Fintype Ω] [inst : DecidableEq Ω]
    (X Y a b : ℝ) : ∀ (n : ℕ) {α : Type u} (G : Graph α β) [Finite V(G)] [Finite E(G)]
      (hn : E(G).ncard ≤ n) (s : ↥E(G) → Ω),
      univHarmDualPolyAux X Y a b n G hn s = dualSum G s X Y a b
  | 0, _, G, _, _, hn, s =>
    (tgFinsumWith_of_empty ((Set.ncard_eq_zero (Set.toFinite E(G))).mp (Nat.eq_zero_of_le_zero hn))
      (labelImage_empty s) X Y a b).symm
  | n + 1, _, G, _, _, hn, s => by
    by_cases hE : E(G) = ∅
    · rw [univHarmDualPolyAux_of_empty X Y a b (n + 1) G hn s hE]
      exact (tgFinsumWith_of_empty hE (labelImage_empty s) X Y a b).symm
    · obtain rfl : Classical.decEq Ω = inst := Subsingleton.elim _ _
      classical
      have he := (Set.nonempty_iff_ne_empty.mpr hE).some_mem
      have hle := ncard_sdiff_singleton_le (Set.toFinite E(G)) hn he
      have ih_del := univHarmDualPolyAux_eq_dualSum X Y a b n
        (G.deleteEdges {(Set.nonempty_iff_ne_empty.mpr hE).some})
        (G.edgeSet_deleteEdges _ ▸ hle)
        (deleteEdgesLabel s {(Set.nonempty_iff_ne_empty.mpr hE).some})
      have ih_con := univHarmDualPolyAux_eq_dualSum X Y a b n
        (G.contractEdges {(Set.nonempty_iff_ne_empty.mpr hE).some})
        (G.edgeSet_contractEdges _ ▸ hle)
        (contractEdgesLabel s {(Set.nonempty_iff_ne_empty.mpr hE).some})
      by_cases hl : ∃ x ∈ V(G), G.IsLoopAt (Set.nonempty_iff_ne_empty.mpr hE).some x
      · simp only [univHarmDualPolyAux, hE, ↓reduceDIte, hl, ↓reduceIte, ih_del]
        exact (dualSum_of_isLoop (G.cycleMatroid_isLoop_iff.mpr hl) s X Y a b).symm
      · by_cases hb : G.IsBridge (Set.nonempty_iff_ne_empty.mpr hE).some
        · simp only [univHarmDualPolyAux, hE, ↓reduceDIte, hl, hb, ↓reduceIte, ih_del]
          exact (dualSum_of_isColoop (G.cycleMatroid_isColoop_iff.mpr hb) s X Y a b).symm
        · simp only [univHarmDualPolyAux, hE, ↓reduceDIte, hl, hb, ↓reduceIte, ih_del, ih_con]
          exact (dualSum_of_ordinary he (mt G.cycleMatroid_isLoop_iff.mp hl)
            (mt G.cycleMatroid_isColoop_iff.mp hb) s X Y a b).symm

variable {α : Type u} {β Ω : Type*} [Fintype Ω]

/-- Recursive formal subset-union dual Tutte-Grothendieck polynomial of `G` with edge labeling
`s` and parameters `X, Y, a, b : ℝ` (with bridge coefficients `X - b` and `b`). -/
noncomputable def univHarmDualPoly (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) → Ω)
    (X Y a b : ℝ) : SubsetUnionAlgebra Ω :=
  univHarmDualPolyAux X Y a b E(G).ncard G le_rfl s

private theorem univHarmDualPoly_eq_dualSum [DecidableEq Ω] (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    univHarmDualPoly G s X Y a b = dualSum G s X Y a b :=
  univHarmDualPolyAux_eq_dualSum X Y a b E(G).ncard G le_rfl s

/-- On an edgeless graph (`E(G) = ∅`), `univHarmDualPoly` evaluates to `1`. -/
@[simp] theorem univHarmDualPoly_of_edgeSet_eq_empty {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (hE : E(G) = ∅) (s : ↥E(G) → Ω) (X Y a b : ℝ) : univHarmDualPoly G s X Y a b = 1 :=
  univHarmDualPolyAux_of_empty X Y a b E(G).ncard G le_rfl s hE

/-- Polynomial subset-sum expansion of `univHarmDualPoly` over all edge subsets `A ⊆ E(G)`. -/
theorem univHarmDualPoly_eq_finsum_rk [DecidableEq Ω] (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    univHarmDualPoly G s X Y a b = ∑ᶠ A : {A : Set β // A ⊆ E(G)},
      algebraMap ℝ (SubsetUnionAlgebra Ω)
        (a ^ ((E(G) \ (A : Set β)).ncard - G.cycleMatroid.corank (A : Set β)) *
          b ^ G.cycleMatroid.rk (A : Set β) * (X - b) ^ G.cycleMatroid.corank (A : Set β) *
          (Y - a) ^ G.cycleMatroid.nullity (A : Set β)) *
        SubsetUnionAlgebra.elem (labelImage s (A : Set β)) :=
  univHarmDualPoly_eq_dualSum G s X Y a b

/-- Arbitrary-edge loop recurrence for `univHarmDualPoly`. -/
theorem univHarmDualPoly_of_isLoopAt [DecidableEq Ω] {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {e : β} {x : α} (hl : G.IsLoopAt e x) (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    univHarmDualPoly G s X Y a b =
      algebraMap ℝ (SubsetUnionAlgebra Ω) a *
          univHarmDualPoly (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        algebraMap ℝ (SubsetUnionAlgebra Ω) (Y - a) * SubsetUnionAlgebra.elem (labelImage s {e}) *
          univHarmDualPoly (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b := by
  rw [univHarmDualPoly_eq_dualSum, univHarmDualPoly_eq_dualSum,
    dualSum_of_isLoop (G.cycleMatroid_isLoop_iff_exists_isLoopAt.mpr ⟨x, hl⟩)]

/-- Arbitrary-edge bridge recurrence for `univHarmDualPoly`. -/
theorem univHarmDualPoly_of_isBridge [DecidableEq Ω] {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {e : β} (hb : G.IsBridge e) (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    univHarmDualPoly G s X Y a b =
      algebraMap ℝ (SubsetUnionAlgebra Ω) (X - b) *
          univHarmDualPoly (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        algebraMap ℝ (SubsetUnionAlgebra Ω) b * SubsetUnionAlgebra.elem (labelImage s {e}) *
          univHarmDualPoly (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b := by
  rw [univHarmDualPoly_eq_dualSum, univHarmDualPoly_eq_dualSum,
    dualSum_of_isColoop (G.cycleMatroid_isColoop_iff.mpr hb)]

/-- Arbitrary-edge ordinary deletion-contraction recurrence for `univHarmDualPoly`. -/
theorem univHarmDualPoly_of_not_isLoopAt_of_not_isBridge [DecidableEq Ω] {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {e : β} (he : e ∈ E(G)) (hl : ¬ ∃ x ∈ V(G), G.IsLoopAt e x)
    (hb : ¬ G.IsBridge e) (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    univHarmDualPoly G s X Y a b =
      algebraMap ℝ (SubsetUnionAlgebra Ω) a *
          univHarmDualPoly (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        algebraMap ℝ (SubsetUnionAlgebra Ω) b * SubsetUnionAlgebra.elem (labelImage s {e}) *
          univHarmDualPoly (G.contractEdges {e}) (contractEdgesLabel s {e}) X Y a b := by
  rw [univHarmDualPoly_eq_dualSum, univHarmDualPoly_eq_dualSum, univHarmDualPoly_eq_dualSum,
    dualSum_of_ordinary he (mt G.cycleMatroid_isLoop_iff.mp hl)
      (mt G.cycleMatroid_isColoop_iff.mp hb)]

/-- Dual Tutte-Grothendieck polynomial specialized along `w : Finset Ω → ℝ`. -/
noncomputable def weightedHarmDualPolyWith (w : Finset Ω → ℝ) (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (s : ↥E(G) → Ω) (X Y a b : ℝ) : ℝ :=
  SubsetUnionAlgebra.evalWeight w (univHarmDualPoly G s X Y a b)
/-- Definitional expansion of `weightedHarmDualPolyWith`. -/
theorem weightedHarmDualPolyWith_def (w : Finset Ω → ℝ) (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedHarmDualPolyWith w G s X Y a b =
      SubsetUnionAlgebra.evalWeight w (univHarmDualPoly G s X Y a b) := by rfl
/-- On an edgeless graph (`E(G) = ∅`), `weightedHarmDualPolyWith` evaluates to `w ∅`. -/
@[simp] theorem weightedHarmDualPolyWith_of_edgeSet_eq_empty (w : Finset Ω → ℝ) {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hE : E(G) = ∅) (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedHarmDualPolyWith w G s X Y a b = w ∅ := by
  rw [weightedHarmDualPolyWith_def, univHarmDualPoly_of_edgeSet_eq_empty hE,
    SubsetUnionAlgebra.evalWeight_one]

/-- Subset-sum expansion of `weightedHarmDualPolyWith` along `w : Finset Ω → ℝ`. -/
theorem weightedHarmDualPolyWith_eq_finsum_rk (w : Finset Ω → ℝ) (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedHarmDualPolyWith w G s X Y a b = ∑ᶠ A : {A : Set β // A ⊆ E(G)},
      a ^ ((E(G) \ (A : Set β)).ncard - G.cycleMatroid.corank (A : Set β)) *
        b ^ G.cycleMatroid.rk (A : Set β) * (X - b) ^ G.cycleMatroid.corank (A : Set β) *
        (Y - a) ^ G.cycleMatroid.nullity (A : Set β) * w (labelImage s (A : Set β)) := by
  classical
  rw [weightedHarmDualPolyWith_def, univHarmDualPoly_eq_dualSum, evalWeight_tgFinsumWith]; rfl

/-- Dual weighted Tutte-Grothendieck polynomial $P_f(G(s); X, Y, a, b)$ associated with
`f : Space Ω d` and edge labeling `s`. -/
noncomputable def weightedHarmDualPoly {d : ℕ} (f : Space Ω d) (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (s : ↥E(G) → Ω) (X Y a b : ℝ) : ℝ :=
  weightedHarmDualPolyWith (upwardExt f) G s X Y a b
/-- Definitional expansion of `weightedHarmDualPoly`. -/
theorem weightedHarmDualPoly_def {d : ℕ} (f : Space Ω d) (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedHarmDualPoly f G s X Y a b = weightedHarmDualPolyWith (upwardExt f) G s X Y a b := by
  rfl
/-- On an edgeless graph (`E(G) = ∅`), `weightedHarmDualPoly` evaluates to `upwardExt f ∅`. -/
@[simp] theorem weightedHarmDualPoly_of_edgeSet_eq_empty {d : ℕ} (f : Space Ω d) {G : Graph α β}
    [Finite V(G)] [Finite E(G)] (hE : E(G) = ∅) (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedHarmDualPoly f G s X Y a b = upwardExt f ∅ :=
  weightedHarmDualPolyWith_of_edgeSet_eq_empty (upwardExt f) hE s X Y a b

/-- Polynomial subset-sum expansion of `weightedHarmDualPoly` for arbitrary `X, Y, a, b : ℝ`. -/
theorem weightedHarmDualPoly_eq_finsum_rk {d : ℕ} (f : Space Ω d) (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedHarmDualPoly f G s X Y a b = ∑ᶠ A : {A : Set β // A ⊆ E(G)},
      a ^ ((E(G) \ (A : Set β)).ncard - G.cycleMatroid.corank (A : Set β)) *
        b ^ G.cycleMatroid.rk (A : Set β) * (X - b) ^ G.cycleMatroid.corank (A : Set β) *
        (Y - a) ^ G.cycleMatroid.nullity (A : Set β) * upwardExt f (labelImage s (A : Set β)) :=
  weightedHarmDualPolyWith_eq_finsum_rk (upwardExt f) G s X Y a b

/-- Arbitrary-edge loop recurrence for `weightedHarmDualPoly`. -/
theorem weightedHarmDualPoly_of_isLoopAt [DecidableEq Ω] {d : ℕ} (f : Space Ω d) {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {e : β} {x : α} (hl : G.IsLoopAt e x) (s : ↥E(G) → Ω)
    (X Y a b : ℝ) :
    weightedHarmDualPoly f G s X Y a b =
      a * weightedHarmDualPoly f (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        (Y - a) * weightedHarmDualPolyWith
          (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) (upwardExt f))
          (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b := by
  rw [weightedHarmDualPoly_def, weightedHarmDualPolyWith_def, univHarmDualPoly_of_isLoopAt hl,
    map_add, SubsetUnionAlgebra.evalWeight_algebraMap_mul,
    SubsetUnionAlgebra.evalWeight_algebraMap_mul_elem_mul]; rfl

/-- Arbitrary-edge repaired bridge recurrence for `weightedHarmDualPoly`. -/
theorem weightedHarmDualPoly_of_isBridge [DecidableEq Ω] {d : ℕ} (f : Space Ω d) {G : Graph α β}
    [Finite V(G)] [Finite E(G)] {e : β} (hb : G.IsBridge e) (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedHarmDualPoly f G s X Y a b =
      (X - b) * weightedHarmDualPoly f (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        b * weightedHarmDualPolyWith
          (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) (upwardExt f))
          (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b := by
  rw [weightedHarmDualPoly_def, weightedHarmDualPolyWith_def, univHarmDualPoly_of_isBridge hb,
    map_add, SubsetUnionAlgebra.evalWeight_algebraMap_mul,
    SubsetUnionAlgebra.evalWeight_algebraMap_mul_elem_mul]; rfl

/-- Arbitrary-edge ordinary deletion-contraction recurrence for `weightedHarmDualPoly`. -/
theorem weightedHarmDualPoly_of_not_isLoopAt_of_not_isBridge [DecidableEq Ω] {d : ℕ}
    (f : Space Ω d) {G : Graph α β} [Finite V(G)] [Finite E(G)] {e : β} (he : e ∈ E(G))
    (hl : ¬ ∃ x ∈ V(G), G.IsLoopAt e x) (hb : ¬ G.IsBridge e) (s : ↥E(G) → Ω) (X Y a b : ℝ) :
    weightedHarmDualPoly f G s X Y a b =
      a * weightedHarmDualPoly f (G.deleteEdges {e}) (deleteEdgesLabel s {e}) X Y a b +
        b * weightedHarmDualPolyWith
          (SubsetUnionAlgebra.shiftWeight (labelImage s {e}) (upwardExt f))
          (G.contractEdges {e}) (contractEdgesLabel s {e}) X Y a b := by
  rw [weightedHarmDualPoly_def, weightedHarmDualPolyWith_def,
    univHarmDualPoly_of_not_isLoopAt_of_not_isBridge he hl hb, map_add,
    SubsetUnionAlgebra.evalWeight_algebraMap_mul,
    SubsetUnionAlgebra.evalWeight_algebraMap_mul_elem_mul]; rfl

/-- Harmonic sign duality between `weightedTGPoly` and `weightedHarmDualPoly`. -/
theorem weightedTGPoly_eq_neg_one_pow_mul_weightedHarmDualPoly [DecidableEq Ω] {d : ℕ}
    {f : Space Ω d} (hf : f ∈ harmonicSpace Ω d) (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (s : ↥E(G) ≃ Ω) (X Y a b : ℝ) :
    weightedTGPoly f G (⇑s) X Y a b = (-1 : ℝ) ^ d * weightedHarmDualPoly f G (⇑s) X Y a b := by
  have : Finite {A : Set β // A ⊆ E(G)} := (Set.toFinite E(G)).powerset.to_subtype
  rw [weightedTGPoly_eq_finsum_rk, weightedHarmDualPoly_eq_finsum_rk, mul_finsum_subtype]
  refine finsum_congr fun A ↦ ?_
  rw [labelImage_sdiff_of_equiv s A.1, upwardExt_compl_of_mem_harmonicSpace hf]; ring

end HarmonicDualPolynomial

/-! ### Generalized harmonic recipe theorem and chromatic polynomial specialization -/

section RecipeAndChromatic
variable {α : Type u} {β Ω : Type*} [Fintype Ω]

/-- Evaluation of `weightedHarmDualPoly` via `weightedTuttePoly` on `G.cycleMatroid` for any
homogeneous function `f : Space Ω d` when `a ≠ 0` and `b ≠ 0`. -/
theorem weightedHarmDualPoly_eq_weightedTuttePoly_eval {d : ℕ} (f : Space Ω d) (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (s : ↥E(G) → Ω) {X Y a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    weightedHarmDualPoly f G s X Y a b =
      a ^ (E(G).ncard + G.componentCount - V(G).ncard) * b ^ (V(G).ncard - G.componentCount) *
        MvPolynomial.eval ![X / b, Y / a]
          (weightedTuttePoly f G.cycleMatroid (cycleMatroidLabel s)) := by
  have : Finite {A : Set β // A ⊆ E(G)} := (Set.toFinite E(G)).powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ E(G)} := Fintype.ofFinite _
  have : Finite {A : Set β // A ⊆ G.cycleMatroid.E} :=
    G.cycleMatroid.ground_finite.powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ G.cycleMatroid.E} := Fintype.ofFinite _
  have hexp_a : E(G).ncard - G.cycleMatroid.rank =
      E(G).ncard + G.componentCount - V(G).ncard := by
    have := cycleMatroid_rank_add_cyclomaticNumber G; have := G.cyclomaticNumber_def; omega
  rw [weightedHarmDualPoly_eq_finsum_rk, weightedTuttePoly_eq_finsum, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, map_sum, Finset.mul_sum]
  let eqv : {A : Set β // A ⊆ E(G)} ≃ {A : Set β // A ⊆ G.cycleMatroid.E} :=
    Equiv.subtypeEquivRight fun A ↦ by rw [G.cycleMatroid_ground]
  refine Fintype.sum_equiv eqv _ _ fun A ↦ ?_
  change tgSubsetCoeff G X Y a b A.1 * upwardExt f (labelImage s A.1) = _
  rw [tgSubsetCoeff_eq_div G X Y ha hb A.2, hexp_a, G.cycleMatroid_rank_eq]
  simp only [eqv, Equiv.subtypeEquivRight_apply_coe, labelImage_cycleMatroidLabel, map_mul,
    map_pow, map_sub, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- Integer-exponent (`zpow`) form of `weightedHarmDualPoly_eq_weightedTuttePoly_eval`. -/
theorem weightedHarmDualPoly_eq_weightedTuttePoly_eval_zpow {d : ℕ} (f : Space Ω d)
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) → Ω) {X Y a b : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    weightedHarmDualPoly f G s X Y a b =
      a ^ ((E(G).ncard : ℤ) - (V(G).ncard : ℤ) + (G.componentCount : ℤ)) *
        b ^ (V(G).ncard - G.componentCount) *
        MvPolynomial.eval ![X / b, Y / a]
          (weightedTuttePoly f G.cycleMatroid (cycleMatroidLabel s)) := by
  have := G.ncard_vertexSet_le_ncard_edgeSet_add_componentCount
  have hz : ((E(G).ncard : ℤ) - (V(G).ncard : ℤ) + (G.componentCount : ℤ)) =
      ((E(G).ncard + G.componentCount - V(G).ncard : ℕ) : ℤ) := by omega
  rw [hz, zpow_natCast, weightedHarmDualPoly_eq_weightedTuttePoly_eval f G s ha hb]

/-- Generalized harmonic recipe formula (`zpow` form) for `f ∈ harmonicSpace Ω d` and bijective
edge labeling `s : ↥E(G) ≃ Ω` when `a ≠ 0` and `b ≠ 0`. -/
theorem weightedTGPoly_eq_harmonic_recipe [DecidableEq Ω] {d : ℕ} {f : Space Ω d}
    (hf : f ∈ harmonicSpace Ω d) (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) ≃ Ω)
    {X Y a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    weightedTGPoly f G (⇑s) X Y a b =
      (-1 : ℝ) ^ d * a ^ ((E(G).ncard : ℤ) - (V(G).ncard : ℤ) + (G.componentCount : ℤ)) *
        b ^ (V(G).ncard - G.componentCount) *
        MvPolynomial.eval ![X / b, Y / a]
          (weightedTuttePoly f G.cycleMatroid (⇑(cycleMatroidLabelEquiv s))) := by
  rw [weightedTGPoly_eq_neg_one_pow_mul_weightedHarmDualPoly hf G s,
    weightedHarmDualPoly_eq_weightedTuttePoly_eval_zpow f G (⇑s) ha hb,
    coe_cycleMatroidLabelEquiv]; ring

/-- Cyclomatic-number (`ℕ`-power) form of `weightedTGPoly_eq_harmonic_recipe`. -/
theorem weightedTGPoly_eq_harmonic_recipe_cyclomaticNumber [DecidableEq Ω] {d : ℕ}
    {f : Space Ω d} (hf : f ∈ harmonicSpace Ω d) (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (s : ↥E(G) ≃ Ω) {X Y a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    weightedTGPoly f G (⇑s) X Y a b =
      (-1 : ℝ) ^ d * a ^ G.cyclomaticNumber * b ^ (V(G).ncard - G.componentCount) *
        MvPolynomial.eval ![X / b, Y / a]
          (weightedTuttePoly f G.cycleMatroid (⇑(cycleMatroidLabelEquiv s))) := by
  rw [weightedTGPoly_eq_neg_one_pow_mul_weightedHarmDualPoly hf G s,
    weightedHarmDualPoly_eq_weightedTuttePoly_eval f G (⇑s) ha hb,
    ← G.cyclomaticNumber_def, coe_cycleMatroidLabelEquiv]; ring

/-- Weighted chromatic polynomial specialization of `weightedTGPoly` at `(lam - 1, 0, 1, -1)`. -/
theorem mul_weightedTGPoly_eq_eval_weightedChromaticPoly {d : ℕ} (f : Space Ω d)
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) → Ω) (lam : ℝ) :
    lam ^ G.componentCount * weightedTGPoly f G s (lam - 1) 0 1 (-1) =
      (weightedChromaticPoly f G s).eval lam := by
  have : Finite {A : Set β // A ⊆ E(G)} := (Set.toFinite E(G)).powerset.to_subtype
  let _ : Fintype {A : Set β // A ⊆ E(G)} := Fintype.ofFinite _
  rw [weightedTGPoly_eq_finsum_rk, weightedChromaticPoly_eq_finsum, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Finset.mul_sum, ← Polynomial.coe_evalRingHom, map_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  simp only [one_pow, one_mul, sub_neg_eq_add, sub_add_cancel, zero_sub, Polynomial.coe_evalRingHom,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [show lam ^ G.componentCount *
        ((-1 : ℝ) ^ G.cycleMatroid.rk (A : Set β) * lam ^ G.cycleMatroid.corank (A : Set β) *
          (-1 : ℝ) ^ G.cycleMatroid.nullity (A : Set β) *
          upwardExt f (labelImage s (E(G) \ (A : Set β)))) =
      upwardExt f (labelImage s (E(G) \ (A : Set β))) *
        ((-1 : ℝ) ^ G.cycleMatroid.rk (A : Set β) * (-1 : ℝ) ^ G.cycleMatroid.nullity (A : Set β)) *
        (lam ^ G.componentCount * lam ^ G.cycleMatroid.corank (A : Set β)) by ring,
    ← pow_add, ← pow_add, cycleMatroid_rk_add_nullity G A.2,
    G.componentCount_restrict_eq_add_cycleMatroid_corank A.2]

/-- Quotient form of the weighted chromatic specialization when `lam ≠ 0`. -/
theorem weightedTGPoly_eq_eval_weightedChromaticPoly_div {d : ℕ} (f : Space Ω d)
    (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) → Ω) {lam : ℝ} (hlam : lam ≠ 0) :
    weightedTGPoly f G s (lam - 1) 0 1 (-1) =
      (weightedChromaticPoly f G s).eval lam / lam ^ G.componentCount := by
  rw [eq_div_iff (pow_ne_zero G.componentCount hlam), mul_comm,
    mul_weightedTGPoly_eq_eval_weightedChromaticPoly]

/-- Combining `mul_weightedTGPoly_eq_eval_weightedChromaticPoly` with
`weightedTGPoly_eq_harmonic_recipe` at `(lam - 1, 0, 1, -1)` recovers the harmonic
chromatic-Tutte evaluation relation for all `lam : ℝ`. -/
theorem eval_weightedChromaticPoly_eq_weightedTuttePoly_of_mem_harmonicSpace [DecidableEq Ω]
    {d : ℕ} {f : Space Ω d} (hf : f ∈ harmonicSpace Ω d) (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (s : ↥E(G) ≃ Ω) (lam : ℝ) :
    (weightedChromaticPoly f G (⇑s)).eval lam =
      (-1 : ℝ) ^ (G.cycleMatroid.rank + d) * lam ^ G.componentCount *
        MvPolynomial.eval ![1 - lam, 0]
          (weightedTuttePoly f G.cycleMatroid (⇑(cycleMatroidLabelEquiv s))) := by
  have hpt : ![(lam - 1) / (-1 : ℝ), (0 : ℝ) / 1] = ![1 - lam, 0] := by
    ext i; fin_cases i <;> [ (simp; ring); simp ]
  rw [← mul_weightedTGPoly_eq_eval_weightedChromaticPoly,
    weightedTGPoly_eq_harmonic_recipe hf G s one_ne_zero (by norm_num), one_zpow, mul_one,
    ← G.cycleMatroid_rank_eq, hpt, pow_add]; ring

end RecipeAndChromatic

/-! ### Single-bridge counterexample to the literal $Y'$ bridge factor -/

section BridgeFactorCounterexample

/-- Single-bridge graph on `{false, true}` (`Bool`) with unique edge `()` (`Unit`). -/
def singleBridgeGraph : Graph Bool Unit := Graph.banana false true {()}
/-- Definitional expansion of `singleBridgeGraph`. -/
theorem singleBridgeGraph_def : singleBridgeGraph = Graph.banana false true {()} := by rfl
/-- Vertex set of `singleBridgeGraph`. -/
@[simp] theorem vertexSet_singleBridgeGraph : V(singleBridgeGraph) = {false, true} := by
  simp [singleBridgeGraph_def]
/-- Edge set of `singleBridgeGraph`. -/
@[simp] theorem edgeSet_singleBridgeGraph : E(singleBridgeGraph) = {()} := by
  simp [singleBridgeGraph_def]
/-- The unique edge `()` of `singleBridgeGraph` is a bridge. -/
theorem isBridge_singleBridgeGraph : singleBridgeGraph.IsBridge () :=
  Graph.isBridge_banana_singleton Bool.false_ne_true ()

/-- Canonical bijective edge labeling `↥E(singleBridgeGraph) ≃ Unit`. -/
def singleBridgeLabel : ↥E(singleBridgeGraph) ≃ Unit where
  toFun e := e.1
  invFun u := ⟨u, by cases u; simp⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- Evaluation of `singleBridgeLabel` on `e : ↥E(singleBridgeGraph)`. -/
@[simp] theorem singleBridgeLabel_apply (e : ↥E(singleBridgeGraph)) :
    singleBridgeLabel e = e.1 := by rfl

/-- Literal printed right-hand side of the bridge clause multiplying both deletion terms by
`(Y - a) / a`. -/
noncomputable def literalBridgeClauseTG {α : Type u} {β Ω : Type*} [Fintype Ω] {d : ℕ}
    (f : Space Ω d) (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : ↥E(G) → Ω) (e : ↥E(G))
    (X Y a b : ℝ) : ℝ := by
  classical
  exact (X - b) * ((Y - a) / a) *
      weightedTGPolyWith (SubsetUnionAlgebra.shiftWeight {s e} (upwardExt f))
        (G.deleteEdges {e.1}) (deleteEdgesLabel s {e.1}) X Y a b +
    b * ((Y - a) / a) * weightedTGPoly f (G.deleteEdges {e.1}) (deleteEdgesLabel s {e.1}) X Y a b

/-- On any single-edge graph `E(G) = {e.1}`, `literalBridgeClauseTG` reduces via the edgeless
base case to `(X - b) * ((Y - a) / a) * upwardExt f {s e} + b * ((Y - a) / a) * upwardExt f ∅`. -/
theorem literalBridgeClauseTG_of_edgeSet_eq_singleton {α : Type u} {β Ω : Type*} [Fintype Ω]
    {d : ℕ} (f : Space Ω d) {G : Graph α β} [Finite V(G)] [Finite E(G)] (s : ↥E(G) → Ω)
    (e : ↥E(G)) (hE : E(G) = {e.1}) (X Y a b : ℝ) :
    literalBridgeClauseTG f G s e X Y a b =
      (X - b) * ((Y - a) / a) * upwardExt f {s e} + b * ((Y - a) / a) * upwardExt f ∅ := by
  have hempty : E(G.deleteEdges {e.1}) = ∅ := by ext x; simp [Set.ext_iff.mp hE x]
  classical
  change (X - b) * ((Y - a) / a) * _ + b * ((Y - a) / a) * _ = _
  rw [weightedTGPolyWith_of_edgeSet_eq_empty _ hempty,
    weightedTGPoly_of_edgeSet_eq_empty f hempty, SubsetUnionAlgebra.shiftWeight_apply,
    Finset.union_empty]

private theorem weightedTuttePoly_constOne_singleBridgeGraph :
    weightedTuttePoly (constOne Unit) singleBridgeGraph.cycleMatroid
      (⇑(cycleMatroidLabelEquiv singleBridgeLabel)) = MvPolynomial.X 0 := by
  have hc := singleBridgeGraph.cycleMatroid_isColoop_iff.mpr isBridge_singleBridgeGraph
  have hempty : singleBridgeGraph.cycleMatroid ＼ {()} = Matroid.emptyOn Unit :=
    Matroid.ground_eq_empty_iff.mp (by simp)
  rw [weightedTuttePoly_constOne, hc.tuttePoly_eq_deleteElem, hempty, Matroid.emptyOn_tuttePoly,
    mul_one, MvPolynomial.map_X]

/-- On `singleBridgeGraph` with `constOne Unit ∈ harmonicSpace Unit 0`, bijective labeling
`singleBridgeLabel`, and `(X, Y, a, b) = (1, 3, 1, 1)` (`a ≠ 0`, `b ≠ 0`), the literal
$Y'$-multiplied bridge clause evaluates to `2`, whereas the harmonic recipe expression evaluates
to `1`. -/
theorem literalBridgeClauseTG_ne_harmonicRecipe :
    constOne Unit ∈ harmonicSpace Unit 0 ∧
      literalBridgeClauseTG (constOne Unit) singleBridgeGraph (⇑singleBridgeLabel)
        ⟨(), by simp⟩ 1 3 1 1 = 2 ∧
      (-1 : ℝ) ^ (0 : ℕ) * (1 : ℝ) ^ ((E(singleBridgeGraph).ncard : ℤ) -
            (V(singleBridgeGraph).ncard : ℤ) + (singleBridgeGraph.componentCount : ℤ)) *
          (1 : ℝ) ^ (V(singleBridgeGraph).ncard - singleBridgeGraph.componentCount) *
          MvPolynomial.eval ![(1 : ℝ) / 1, (3 : ℝ) / 1]
            (weightedTuttePoly (constOne Unit) singleBridgeGraph.cycleMatroid
              (⇑(cycleMatroidLabelEquiv singleBridgeLabel))) = 1 ∧
      literalBridgeClauseTG (constOne Unit) singleBridgeGraph (⇑singleBridgeLabel)
          ⟨(), by simp⟩ 1 3 1 1 ≠
        (-1 : ℝ) ^ (0 : ℕ) * (1 : ℝ) ^ ((E(singleBridgeGraph).ncard : ℤ) -
            (V(singleBridgeGraph).ncard : ℤ) + (singleBridgeGraph.componentCount : ℤ)) *
          (1 : ℝ) ^ (V(singleBridgeGraph).ncard - singleBridgeGraph.componentCount) *
          MvPolynomial.eval ![(1 : ℝ) / 1, (3 : ℝ) / 1]
            (weightedTuttePoly (constOne Unit) singleBridgeGraph.cycleMatroid
              (⇑(cycleMatroidLabelEquiv singleBridgeLabel))) := by
  have hlit : literalBridgeClauseTG (constOne Unit) singleBridgeGraph (⇑singleBridgeLabel)
      ⟨(), by simp⟩ 1 3 1 1 = 2 := by
    rw [literalBridgeClauseTG_of_edgeSet_eq_singleton _ _ _ edgeSet_singleBridgeGraph]; norm_num
  refine ⟨constOne_mem_harmonicSpace, hlit, ?_, ?_⟩
  · rw [weightedTuttePoly_constOne_singleBridgeGraph]; simp
  · rw [hlit, weightedTuttePoly_constOne_singleBridgeGraph]; simp

/-- At `(X, Y, a, b) = (2 - 1, 0, 1, -1)` (`lam = 2`), the literal $Y'$-multiplied bridge clause
on `singleBridgeGraph` evaluates to `-1`, whereas
`(weightedChromaticPoly (constOne Unit) singleBridgeGraph (⇑singleBridgeLabel)).eval 2 /
2 ^ singleBridgeGraph.componentCount` evaluates to `1`. -/
theorem literalBridgeClauseTG_ne_weightedChromaticPoly_div :
    literalBridgeClauseTG (constOne Unit) singleBridgeGraph (⇑singleBridgeLabel)
        ⟨(), by simp⟩ (2 - 1) 0 1 (-1) = -1 ∧
      (weightedChromaticPoly (constOne Unit) singleBridgeGraph (⇑singleBridgeLabel)).eval 2 /
          (2 : ℝ) ^ singleBridgeGraph.componentCount = 1 ∧
      literalBridgeClauseTG (constOne Unit) singleBridgeGraph (⇑singleBridgeLabel)
          ⟨(), by simp⟩ (2 - 1) 0 1 (-1) ≠
        (weightedChromaticPoly (constOne Unit) singleBridgeGraph (⇑singleBridgeLabel)).eval 2 /
          (2 : ℝ) ^ singleBridgeGraph.componentCount := by
  have hlit : literalBridgeClauseTG (constOne Unit) singleBridgeGraph (⇑singleBridgeLabel)
      ⟨(), by simp⟩ (2 - 1) 0 1 (-1) = -1 := by
    rw [literalBridgeClauseTG_of_edgeSet_eq_singleton _ _ _ edgeSet_singleBridgeGraph]; norm_num
  have hchr : (weightedChromaticPoly (constOne Unit) singleBridgeGraph
        (⇑singleBridgeLabel)).eval 2 / (2 : ℝ) ^ singleBridgeGraph.componentCount = 1 := by
    rw [← weightedTGPoly_eq_eval_weightedChromaticPoly_div _ _ _ (by norm_num : (2 : ℝ) ≠ 0),
      weightedTGPoly_eq_harmonic_recipe constOne_mem_harmonicSpace singleBridgeGraph
        singleBridgeLabel one_ne_zero (by norm_num),
      weightedTuttePoly_constOne_singleBridgeGraph, vertexSet_singleBridgeGraph,
      Set.ncard_pair Bool.false_ne_true, singleBridgeGraph_def,
      Graph.componentCount_banana (Set.singleton_nonempty ())]; norm_num
  exact ⟨hlit, hchr, by rw [hlit, hchr]; norm_num⟩

end BridgeFactorCounterexample

end Papers.arxiv_2203_14366
