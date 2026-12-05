module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, Fu-Tao Hu,
   "Spectra of Weighted Uniform Hypertrees", arXiv:2203.15339, https://arxiv.org/abs/2203.15339,
   DOI: https://doi.org/10.37236/10942. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Wiener
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Papers.arxiv_2203_15339.MatchingPoly

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.LinearCombination

/-!
# Multivariate Matching Expressions and Deletion Recurrences

Hyperedge ratio factors, the multivariate matching polynomial and rational matching evaluation
`tildeMuEval`, cleared-denominator multivariate matching polynomials, the bridge to the univariate
weighted matching polynomial `weightedMatchingPoly` and zero-weight hyperedge invariance, hyperedge
and vertex deletion recurrences, and disjoint-subhypergraph product factorization
(`arXiv:2203.15339`, Section 4, proved under standard Lean axioms).

## Main declarations
- **Edge-ratio factor and multivariate matching expressions**: `edgeRatioFactor`,
  `edgeRatioFactor_eq_prod_vertFinsetOf`, `finprod_div_sub_vertex_eq_edgeRatioFactor`,
  `edgeRatioFactor_ne_zero`, `matchingMvPoly`, `tildeMuEval`, `tildeMuEval_of_edgeSet_eq_empty`,
  `tildeMuEval_of_edgeSet_eq_singleton`, `tildeMuEval_congr`, `eval_matchingMvPoly_edgeRatioFactor`,
  `tildeMuClearedMvPoly`, `eval_tildeMuClearedMvPoly`, `eval_tildeMuClearedMvPoly_eq_zero_iff`.
- **Univariate matching-polynomial bridges**: `eval_weightedMatchingPoly_eq_mul_tildeMuEval`,
  `isRoot_weightedMatchingPoly_iff_tildeMuEval_eq_zero`, `weightedMatchingPoly_congr_support`.
- **Deletion recurrences and disjoint factorizations**: `tildeMuEval_eq_deleteEdge_sub`,
  `tildeMuEval_eq_induce_sdiff_singleton_sub_sum`, `tildeMuEval_eq_prod_attach_of_disjoint`,
  `tildeMuEval_eq_prod_of_disjoint`.

## Source correspondence
`main.tex`: Section 4 (lines 556–564 ,
lines 618–644 –, and lines 666–679).

## Formalization Notes
None.
-/

public section
open scoped Finset Polynomial

namespace Papers.arxiv_2203_15339

open Hypergraph

section EdgeRatioAndMultivariate
variable {V R : Type*}

/-- The hyperedge ratio factor `∏_{v ∈ e} w(e) / (μ - w(v))` of `e : Set V` at `μ : R`. -/
noncomputable def edgeRatioFactor [Field R] (w : Weighting V R) (μ : R) (e : Set V) : R :=
  ∏ᶠ v ∈ e, (w.edge e / (μ - w.vertex v))

lemma edgeRatioFactor_def [Field R] (w : Weighting V R) (μ : R) (e : Set V) :
    edgeRatioFactor w μ e = ∏ᶠ v ∈ e, (w.edge e / (μ - w.vertex v)) := by rfl

/-- Evaluation of `edgeRatioFactor` as a finite product when `e` is finite. -/
theorem edgeRatioFactor_eq_prod_toFinset [Field R] (w : Weighting V R) (μ : R) {e : Set V}
    (he : e.Finite) :
    edgeRatioFactor w μ e = ∏ v ∈ he.toFinset, (w.edge e / (μ - w.vertex v)) := by
  rw [edgeRatioFactor_def, finprod_mem_eq_finite_toFinset_prod _ he]

/-- Evaluation of `edgeRatioFactor` over `vertFinsetOf H e` when `[Finite V(H)]` and `e ⊆ V(H)`. -/
theorem edgeRatioFactor_eq_prod_vertFinsetOf [Field R] {H : Hypergraph V} [Finite V(H)]
    (w : Weighting V R) (μ : R) {e : Set V} (he : e ⊆ V(H)) :
    edgeRatioFactor w μ e = ∏ v ∈ vertFinsetOf H e, (w.edge e / (μ - w.vertex v.1)) := by
  have hef : e.Finite := (Set.toFinite V(H)).subset he
  rw [edgeRatioFactor_eq_prod_toFinset w μ hef]
  exact Finset.prod_bij (fun v hv ↦ ⟨v, he (hef.mem_toFinset.mp hv)⟩)
    (fun _ hv ↦ mem_vertFinsetOf.mpr (hef.mem_toFinset.mp hv)) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
    (fun v hv ↦ ⟨v.1, hef.mem_toFinset.mpr (mem_vertFinsetOf.mp hv), rfl⟩) (fun _ _ ↦ rfl)

/-- Bridge identifying the subtype-indexed incident vertex product for `e : E(H)` with
`edgeRatioFactor w μ e.1`. -/
theorem finprod_div_sub_vertex_eq_edgeRatioFactor [Field R] (H : Hypergraph V) (w : Weighting V R)
    (μ : R) (e : E(H)) :
    (∏ᶠ v ∈ {v : V(H) | v.1 ∈ e.1}, (w.edge e.1 / (μ - w.vertex v.1))) =
      edgeRatioFactor w μ e.1 := by
  rw [edgeRatioFactor_def, ← finprod_subtype_eq_finprod_cond (· ∈ {v : V(H) | v.1 ∈ e.1}),
    ← finprod_subtype_eq_finprod_cond (· ∈ e.1)]
  let eqv : {v : V(H) // v ∈ {v : V(H) | v.1 ∈ e.1}} ≃ {v : V // v ∈ e.1} :=
    ⟨fun v ↦ ⟨v.1.1, v.2⟩, fun v ↦ ⟨⟨v.1, H.mem_vertexSet_of_mem_edgeSet e.2 v.2⟩, v.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact finprod_comp_equiv eqv (f := fun v : {v : V // v ∈ e.1} ↦ w.edge e.1 / (μ - w.vertex v.1))

/-- `edgeRatioFactor w μ e ≠ 0` when `e` is finite, `w.edge e ≠ 0`, and `μ ≠ w.vertex v` on `e`. -/
theorem edgeRatioFactor_ne_zero [Field R] {w : Weighting V R} {μ : R} {e : Set V} (he : e.Finite)
    (hw : w.edge e ≠ 0) (hμ : ∀ v ∈ e, μ ≠ w.vertex v) : edgeRatioFactor w μ e ≠ 0 := by
  rw [edgeRatioFactor_eq_prod_toFinset w μ he]
  exact Finset.prod_ne_zero_iff.mpr fun v hv ↦
    div_ne_zero hw (sub_ne_zero.mpr (hμ v (he.mem_toFinset.mp hv)))

/-- Multivariate matching polynomial `∑_{M ∈ ℳ(H)} (-1)^{|M|} ∏_{e ∈ M} X_e` over `R`. -/
noncomputable def matchingMvPoly (H : Hypergraph V) (R : Type*) [CommRing R] :
    MvPolynomial E(H) R :=
  ∑ᶠ M ∈ {M : Set (Set V) | H.IsMatching M},
    (-1 : MvPolynomial E(H) R) ^ M.ncard * ∏ᶠ e ∈ {e : E(H) | e.1 ∈ M}, MvPolynomial.X e

lemma matchingMvPoly_def (H : Hypergraph V) (R : Type*) [CommRing R] :
    matchingMvPoly H R = ∑ᶠ M ∈ {M : Set (Set V) | H.IsMatching M},
      (-1 : MvPolynomial E(H) R) ^ M.ncard *
        ∏ᶠ e ∈ {e : E(H) | e.1 ∈ M}, MvPolynomial.X e := by rfl

/-- Rational multivariate matching expression `μ̃(H, w, {λ_e})` evaluated at `lam : E(H) → R`. -/
noncomputable def tildeMuEval [Field R] (H : Hypergraph V) (w : Weighting V R)
    (lam : E(H) → R) : R :=
  ∑ᶠ M ∈ {M : Set (Set V) | H.IsMatching M},
    (-1 : R) ^ M.ncard * ∏ᶠ e ∈ {e : E(H) | e.1 ∈ M}, edgeRatioFactor w (lam e) e.1

lemma tildeMuEval_def [Field R] (H : Hypergraph V) (w : Weighting V R) (lam : E(H) → R) :
    tildeMuEval H w lam = ∑ᶠ M ∈ {M : Set (Set V) | H.IsMatching M},
      (-1 : R) ^ M.ncard * ∏ᶠ e ∈ {e : E(H) | e.1 ∈ M}, edgeRatioFactor w (lam e) e.1 := by rfl

/-- When `E(H) = ∅`, `tildeMuEval H w lam = 1`. -/
@[simp] theorem tildeMuEval_of_edgeSet_eq_empty [Field R] {H : Hypergraph V} (hE : E(H) = ∅)
    (w : Weighting V R) (lam : E(H) → R) : tildeMuEval H w lam = 1 := by
  have hM : {M : Set (Set V) | H.IsMatching M} = {∅} := by
    ext M; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ Set.eq_empty_of_subset ((isMatching_iff.mp h).1.trans_eq hE) rfl,
      fun h ↦ h ▸ H.isMatching_empty⟩
  have hemp : {e : E(H) | e.1 ∈ (∅ : Set (Set V))} = ∅ := by ext e; simp
  rw [tildeMuEval_def, hM, finsum_mem_singleton, hemp, finprod_mem_empty, Set.ncard_empty]; simp

/-- Closed-form evaluation of `tildeMuEval` on a single-hyperedge hypergraph `E(H) = {e₀}`. -/
theorem tildeMuEval_of_edgeSet_eq_singleton [Field R] {H : Hypergraph V} {e₀ : Set V}
    (hE : E(H) = {e₀}) (w : Weighting V R) (lam : E(H) → R) :
    tildeMuEval H w lam = 1 - edgeRatioFactor w (lam ⟨e₀, hE ▸ Set.mem_singleton e₀⟩) e₀ := by
  have hpair : {M : Set (Set V) | H.IsMatching M} = {∅, {e₀}} := by
    ext M; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hM ↦ Set.subset_singleton_iff_eq.mp (hE ▸ (isMatching_iff.mp hM).1), ?_⟩
    rintro (rfl | rfl)
    · exact H.isMatching_empty
    · exact isMatching_iff.mpr ⟨hE ▸ Set.Subset.rfl, Set.pairwise_singleton _ _⟩
  have hne : (∅ : Set (Set V)) ≠ {e₀} := (Set.singleton_nonempty e₀).ne_empty.symm
  have hemp : {e : E(H) | e.1 ∈ (∅ : Set (Set V))} = ∅ := by ext e; simp
  have hsing : {e : E(H) | e.1 ∈ ({e₀} : Set (Set V))} = {⟨e₀, hE ▸ Set.mem_singleton e₀⟩} := by
    ext e; simp [Subtype.ext_iff]
  rw [tildeMuEval_def, hpair, finsum_mem_insert _ (by simp [hne]) (Set.finite_singleton _),
    finsum_mem_singleton, hemp, hsing, finprod_mem_empty, finprod_mem_singleton, Set.ncard_empty,
    Set.ncard_singleton]; ring

/-- `tildeMuEval` depends only on `E(H)`, the weights on hyperedges in `E(H)` and their incident
vertices, and `lam`. -/
theorem tildeMuEval_congr [Field R] {H₁ H₂ : Hypergraph V} (hE : E(H₁) = E(H₂))
    {w₁ w₂ : Weighting V R} (hv : ∀ e ∈ E(H₁), ∀ v ∈ e, w₁.vertex v = w₂.vertex v)
    (he : ∀ e ∈ E(H₁), w₁.edge e = w₂.edge e) {lam₁ : E(H₁) → R} {lam₂ : E(H₂) → R}
    (hlam : ∀ e : E(H₁), lam₁ e = lam₂ ⟨e.1, hE ▸ e.2⟩) :
    tildeMuEval H₁ w₁ lam₁ = tildeMuEval H₂ w₂ lam₂ := by
  have hMset : {M : Set (Set V) | H₁.IsMatching M} = {M : Set (Set V) | H₂.IsMatching M} := by
    ext M; simp only [Set.mem_ofPred_eq, isMatching_iff, hE]
  rw [tildeMuEval_def, tildeMuEval_def]; refine finsum_mem_congr hMset fun M _ ↦ congrArg _ ?_
  rw [← finprod_subtype_eq_finprod_cond (· ∈ {e : E(H₁) | e.1 ∈ M}),
    ← finprod_subtype_eq_finprod_cond (· ∈ {e : E(H₂) | e.1 ∈ M})]
  let eqv : {x : E(H₁) // x ∈ {e : E(H₁) | e.1 ∈ M}} ≃
      {x : E(H₂) // x ∈ {e : E(H₂) | e.1 ∈ M}} :=
    ⟨fun e ↦ ⟨⟨e.1.1, hE ▸ e.1.2⟩, e.2⟩, fun e ↦ ⟨⟨e.1.1, hE.symm ▸ e.1.2⟩, e.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← finprod_comp_equiv eqv (f := fun j ↦ edgeRatioFactor w₂ (lam₂ j.1) j.1.1)]
  refine finprod_congr fun e ↦ ?_
  rw [edgeRatioFactor_def, edgeRatioFactor_def, hlam e.1]
  exact finprod_mem_congr rfl fun v hve ↦ by rw [he e.1.1 e.1.2, hv e.1.1 e.1.2 v hve]; rfl

/-- Evaluating `matchingMvPoly H R` at `e ↦ edgeRatioFactor w (lam e) e.1` yields
`tildeMuEval H w lam` when `V(H)` is finite. -/
theorem eval_matchingMvPoly_edgeRatioFactor [Field R] {H : Hypergraph V} (hV : V(H).Finite)
    (w : Weighting V R) (lam : E(H) → R) :
    MvPolynomial.eval (fun e : E(H) ↦ edgeRatioFactor w (lam e) e.1) (matchingMvPoly H R) =
      tildeMuEval H w lam := by
  classical
  let _ : Fintype E(H) := (H.finite_edgeSet_of_finite_vertexSet hV).fintype
  rw [matchingMvPoly_def, tildeMuEval_def,
    finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isMatching hV),
    finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isMatching hV), map_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hEM : {e : E(H) | e.1 ∈ M}.Finite := Set.toFinite _
  rw [finprod_mem_eq_finite_toFinset_prod _ hEM, finprod_mem_eq_finite_toFinset_prod _ hEM]
  simp [map_mul, map_pow, map_prod]

/-- Cleared-denominator multivariate matching polynomial in `MvPolynomial E(H) R` obtained by
clearing `∏_{e ∈ E(H)} ∏_{v ∈ e} (X_e - w(v))` across `tildeMuEval`. -/
noncomputable def tildeMuClearedMvPoly [CommRing R] (H : Hypergraph V) (w : Weighting V R) :
    MvPolynomial E(H) R :=
  ∑ᶠ M ∈ {M : Set (Set V) | H.IsMatching M},
    (-1 : MvPolynomial E(H) R) ^ M.ncard *
      (∏ᶠ e ∈ {e : E(H) | e.1 ∈ M}, MvPolynomial.C (w.edge e.1 ^ e.1.ncard)) *
      (∏ᶠ e ∈ {e : E(H) | e.1 ∉ M},
        ∏ᶠ v ∈ e.1, (MvPolynomial.X e - MvPolynomial.C (w.vertex v)))

lemma tildeMuClearedMvPoly_def [CommRing R] (H : Hypergraph V) (w : Weighting V R) :
    tildeMuClearedMvPoly H w = ∑ᶠ M ∈ {M : Set (Set V) | H.IsMatching M},
      (-1 : MvPolynomial E(H) R) ^ M.ncard *
        (∏ᶠ e ∈ {e : E(H) | e.1 ∈ M}, MvPolynomial.C (w.edge e.1 ^ e.1.ncard)) *
        (∏ᶠ e ∈ {e : E(H) | e.1 ∉ M},
          ∏ᶠ v ∈ e.1, (MvPolynomial.X e - MvPolynomial.C (w.vertex v))) := by rfl

/-- Evaluating `tildeMuClearedMvPoly H w` at `lam` equals the denominator product times
`tildeMuEval H w lam` whenever `V(H)` is finite and `lam e ≠ w.vertex v` for `v ∈ e.1`. -/
theorem eval_tildeMuClearedMvPoly [Field R] {H : Hypergraph V} (hV : V(H).Finite)
    (w : Weighting V R) (lam : E(H) → R)
    (hlam : ∀ (e : E(H)) (v : V), v ∈ e.1 → lam e ≠ w.vertex v) :
    MvPolynomial.eval lam (tildeMuClearedMvPoly H w) =
      (∏ᶠ e : E(H), ∏ᶠ v ∈ e.1, (lam e - w.vertex v)) * tildeMuEval H w lam := by
  classical
  let _ : Fintype E(H) := (H.finite_edgeSet_of_finite_vertexSet hV).fintype
  have hef : ∀ e : E(H), e.1.Finite := fun e ↦ H.finite_of_mem_edgeSet hV e.2
  rw [tildeMuClearedMvPoly_def, tildeMuEval_def,
    finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isMatching hV),
    finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isMatching hV),
    finprod_eq_prod_of_fintype, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have h1 : {e : E(H) | e.1 ∈ M}.Finite := Set.toFinite _
  have h2 : {e : E(H) | e.1 ∉ M}.Finite := Set.toFinite _
  have hf1 : h1.toFinset = Finset.univ.filter (fun e : E(H) ↦ e.1 ∈ M) := by ext e; simp
  have hf2 : h2.toFinset = Finset.univ.filter (fun e : E(H) ↦ e.1 ∉ M) := by ext e; simp
  rw [finprod_mem_eq_finite_toFinset_prod _ h1, finprod_mem_eq_finite_toFinset_prod _ h1,
    finprod_mem_eq_finite_toFinset_prod _ h2, hf1, hf2]
  simp only [map_mul, map_pow, map_neg, map_one, map_prod, MvPolynomial.eval_C]
  have heval2 : (∏ e ∈ Finset.univ.filter (fun e : E(H) ↦ e.1 ∉ M),
      MvPolynomial.eval lam (∏ᶠ v ∈ e.1, (MvPolynomial.X e - MvPolynomial.C (w.vertex v)))) =
      ∏ e ∈ Finset.univ.filter (fun e : E(H) ↦ e.1 ∉ M), ∏ᶠ v ∈ e.1, (lam e - w.vertex v) :=
    Finset.prod_congr rfl fun e _ ↦ by
      rw [finprod_mem_eq_finite_toFinset_prod _ (hef e),
        finprod_mem_eq_finite_toFinset_prod _ (hef e), map_prod]; simp
  rw [heval2, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun e : E(H) ↦ e.1 ∈ M) _]
  have hcancel : (∏ e ∈ Finset.univ.filter (fun e : E(H) ↦ e.1 ∈ M),
        ∏ᶠ v ∈ e.1, (lam e - w.vertex v)) *
      (∏ e ∈ Finset.univ.filter (fun e : E(H) ↦ e.1 ∈ M), edgeRatioFactor w (lam e) e.1) =
      ∏ e ∈ Finset.univ.filter (fun e : E(H) ↦ e.1 ∈ M), w.edge e.1 ^ e.1.ncard := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [finprod_mem_eq_finite_toFinset_prod _ (hef e),
      edgeRatioFactor_eq_prod_toFinset w (lam e) (hef e), ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl (fun v hv ↦ mul_div_cancel₀ _
        (sub_ne_zero.mpr (hlam e v ((hef e).mem_toFinset.mp hv)))),
      Finset.prod_const, ← Set.ncard_eq_toFinset_card e.1 (hef e)]
  linear_combination ((-1 : R) ^ M.ncard *
    ∏ e ∈ Finset.univ.filter (fun e : E(H) ↦ e.1 ∉ M), ∏ᶠ v ∈ e.1, (lam e - w.vertex v)) *
    hcancel.symm

/-- When `V(H)` is finite and `lam e ≠ w.vertex v` for `v ∈ e.1`, `lam` is a root of
`tildeMuClearedMvPoly H w` if and only if `tildeMuEval H w lam = 0`. -/
theorem eval_tildeMuClearedMvPoly_eq_zero_iff [Field R] {H : Hypergraph V} (hV : V(H).Finite)
    (w : Weighting V R) (lam : E(H) → R)
    (hlam : ∀ (e : E(H)) (v : V), v ∈ e.1 → lam e ≠ w.vertex v) :
    MvPolynomial.eval lam (tildeMuClearedMvPoly H w) = 0 ↔ tildeMuEval H w lam = 0 := by
  classical
  let _ : Fintype E(H) := (H.finite_edgeSet_of_finite_vertexSet hV).fintype
  rw [eval_tildeMuClearedMvPoly hV w lam hlam, finprod_eq_prod_of_fintype]
  refine mul_eq_zero_iff_left (Finset.prod_ne_zero_iff.mpr fun e _ ↦ ?_)
  have hef : e.1.Finite := H.finite_of_mem_edgeSet hV e.2
  rw [finprod_mem_eq_finite_toFinset_prod _ hef]
  exact Finset.prod_ne_zero_iff.mpr fun v hv ↦ sub_ne_zero.mpr (hlam e v (hef.mem_toFinset.mp hv))

end EdgeRatioAndMultivariate

section RecurrencesAndUnivariateBridge
variable {V R : Type*}

private noncomputable def edgeWeightOf [Field R] (H : Hypergraph V) (w : Weighting V R)
    (lam : E(H) → R) (e : Set V) : R := by
  classical exact if he : e ∈ E(H) then edgeRatioFactor w (lam ⟨e, he⟩) e else 0

private lemma edgeWeightOf_of_mem [Field R] {H : Hypergraph V} (w : Weighting V R) (lam : E(H) → R)
    {e : Set V} (he : e ∈ E(H)) :
    edgeWeightOf H w lam e = edgeRatioFactor w (lam ⟨e, he⟩) e := by
  classical simp [edgeWeightOf, he]

private noncomputable def matchingTerm [Field R] (g : Set V → R) (M : Set (Set V)) : R :=
  (-1 : R) ^ M.ncard * ∏ᶠ e ∈ M, g e

private lemma tildeMuEval_eq_sum_matchingTerm [Field R] {H : Hypergraph V} (hV : V(H).Finite)
    (w : Weighting V R) (lam : E(H) → R) :
    tildeMuEval H w lam =
      ∑ M ∈ (finite_setOf_isMatching hV).toFinset, matchingTerm (edgeWeightOf H w lam) M := by
  classical
  let _ : Fintype E(H) := (H.finite_edgeSet_of_finite_vertexSet hV).fintype
  rw [tildeMuEval_def, finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isMatching hV)]
  refine Finset.sum_congr rfl fun M hM_mem ↦ congrArg _ ?_
  have hM : H.IsMatching M := (Set.Finite.mem_toFinset _).mp hM_mem
  have hMf : M.Finite := finite_of_isMatching hV hM
  have hEM : {e : E(H) | e.1 ∈ M}.Finite := Set.toFinite _
  rw [finprod_mem_eq_finite_toFinset_prod _ hEM, finprod_mem_eq_finite_toFinset_prod _ hMf]
  exact Finset.prod_bij (fun e _ ↦ e.1) (fun _ he ↦ hMf.mem_toFinset.mpr (hEM.mem_toFinset.mp he))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦ ⟨⟨e, (isMatching_iff.mp hM).1 (hMf.mem_toFinset.mp he)⟩,
      hEM.mem_toFinset.mpr (hMf.mem_toFinset.mp he), rfl⟩)
    (fun e _ ↦ (edgeWeightOf_of_mem w lam e.2).symm)

/-- Univariate specialization relating `(weightedMatchingPoly H k w).eval x` to
`tildeMuEval H w (fun _ ↦ x)` when `V(H)` is finite, `H` is `k`-uniform, and `x ≠ w.vertex v`. -/
theorem eval_weightedMatchingPoly_eq_mul_tildeMuEval [Field R] {H : Hypergraph V}
    (hV : V(H).Finite) {k : ℕ} (hu : H.IsUniform k) (w : Weighting V R) (x : R)
    (hx : ∀ v ∈ V(H), x ≠ w.vertex v) :
    (weightedMatchingPoly H k w).eval x =
      (∏ v ∈ hV.toFinset, (x - w.vertex v)) * tildeMuEval H w (fun _ ↦ x) := by
  classical
  rw [eval_weightedMatchingPoly hV k w x,
    finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isMatching hV),
    tildeMuEval_eq_sum_matchingTerm hV, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM_mem ↦ ?_
  have hM : H.IsMatching M := (Set.Finite.mem_toFinset _).mp hM_mem
  have hMf : M.Finite := finite_of_isMatching hV hM
  have hMsub : M ⊆ E(H) := (isMatching_iff.mp hM).1
  have hUf : (⋃₀ M).Finite := hV.subset (sUnion_subset_vertexSet_of_isMatching hM)
  have hpart : hV.toFinset = hUf.toFinset ∪ (hV.sdiff (t := ⋃₀ M)).toFinset := by
    ext v; simp only [Set.Finite.mem_toFinset, Finset.mem_union, Set.mem_sdiff]
    exact ⟨fun hv ↦ if hm : v ∈ ⋃₀ M then Or.inl hm else Or.inr ⟨hv, hm⟩,
      fun h ↦ h.elim (fun hm ↦ sUnion_subset_vertexSet_of_isMatching hM hm) And.left⟩
  have hvprod : (∏ v ∈ hV.toFinset, (x - w.vertex v)) =
      (∏ v ∈ hUf.toFinset, (x - w.vertex v)) * (∏ᶠ v ∈ V(H) \ ⋃₀ M, (x - w.vertex v)) := by
    rw [hpart, Finset.prod_union (Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
      (hV.sdiff.mem_toFinset.mp hv₂).2 (hUf.mem_toFinset.mp hv₁)),
      finprod_mem_eq_finite_toFinset_prod _ hV.sdiff]
  have hbiU : hUf.toFinset = hMf.toFinset.attach.biUnion
      (fun e ↦ (hu.finite_of_mem (hMsub (hMf.mem_toFinset.mp e.2))).toFinset) := by
    ext v; simp [Set.mem_sUnion]
  have hpdisj : (hMf.toFinset.attach : Set {e // e ∈ hMf.toFinset}).PairwiseDisjoint
      (fun e ↦ (hu.finite_of_mem (hMsub (hMf.mem_toFinset.mp e.2))).toFinset) :=
    fun e₁ _ e₂ _ hne ↦ Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ Set.disjoint_left.mp
      ((isMatching_iff.mp hM).2 (hMf.mem_toFinset.mp e₁.2) (hMf.mem_toFinset.mp e₂.2)
        (Subtype.coe_ne_coe.mpr hne))
      ((Set.Finite.mem_toFinset _).mp hv₁) ((Set.Finite.mem_toFinset _).mp hv₂)
  have hedge : (∏ v ∈ hUf.toFinset, (x - w.vertex v)) *
      (∏ᶠ e ∈ M, edgeWeightOf H w (fun _ ↦ x) e) = ∏ᶠ e ∈ M, w.edge e ^ k := by
    rw [hbiU, Finset.prod_biUnion hpdisj, finprod_mem_eq_finite_toFinset_prod _ hMf,
      ← Finset.prod_attach hMf.toFinset, ← Finset.prod_mul_distrib,
      finprod_mem_eq_finite_toFinset_prod _ hMf, ← Finset.prod_attach hMf.toFinset]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    have heE : e.1 ∈ E(H) := hMsub (hMf.mem_toFinset.mp e.2)
    have hef : e.1.Finite := hu.finite_of_mem heE
    rw [edgeWeightOf_of_mem w _ heE, edgeRatioFactor_eq_prod_toFinset w x hef,
      ← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun v hv ↦ mul_div_cancel₀ _
        (sub_ne_zero.mpr (hx v (H.mem_vertexSet_of_mem_edgeSet heE (hef.mem_toFinset.mp hv))))),
      Finset.prod_const, ← Set.ncard_eq_toFinset_card e.1 hef, hu.ncard_eq heE]
  dsimp only [matchingTerm]; rw [hvprod]
  linear_combination ((-1 : R) ^ M.ncard * ∏ᶠ v ∈ V(H) \ ⋃₀ M, (x - w.vertex v)) * hedge.symm

/-- For vertex-finite `k`-uniform `H` and `x ≠ w.vertex v` on `V(H)`, `x` is a root of
`weightedMatchingPoly H k w` if and only if `tildeMuEval H w (fun _ ↦ x) = 0`. -/
theorem isRoot_weightedMatchingPoly_iff_tildeMuEval_eq_zero [Field R] {H : Hypergraph V}
    (hV : V(H).Finite) {k : ℕ} (hu : H.IsUniform k) (w : Weighting V R) (x : R)
    (hx : ∀ v ∈ V(H), x ≠ w.vertex v) :
    (weightedMatchingPoly H k w).IsRoot x ↔ tildeMuEval H w (fun _ ↦ x) = 0 := by
  rw [Polynomial.IsRoot.def, eval_weightedMatchingPoly_eq_mul_tildeMuEval hV hu w x hx]
  exact mul_eq_zero_iff_left (Finset.prod_ne_zero_iff.mpr fun v hv ↦
    sub_ne_zero.mpr (hx v (hV.mem_toFinset.mp hv)))

/-- Deleting zero-weight hyperedges leaves `weightedMatchingPoly` unchanged when `1 ≤ k`. -/
theorem weightedMatchingPoly_congr_support [CommRing R] {H H' : Hypergraph V} (hV : V(H).Finite)
    {k : ℕ} (hk : 1 ≤ k) {w : Weighting V R} (hV' : V(H') = V(H))
    (hE' : E(H') = {e ∈ E(H) | w.edge e ≠ 0}) :
    weightedMatchingPoly H' k w = weightedMatchingPoly H k w := by
  classical
  have hV₁ : V(H').Finite := hV' ▸ hV
  rw [weightedMatchingPoly_def, weightedMatchingPoly_def,
    finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isMatching hV₁),
    finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isMatching hV), hV']
  refine Finset.sum_subset (fun M hM ↦ ?_) fun M hM_in hM_not ↦ ?_
  · rcases isMatching_iff.mp ((Set.Finite.mem_toFinset _).mp hM) with ⟨hsub, hp⟩
    exact (Set.Finite.mem_toFinset _).mpr (isMatching_iff.mpr
      ⟨hsub.trans (hE' ▸ fun _ h ↦ h.1), hp⟩)
  · have hM : H.IsMatching M := (Set.Finite.mem_toFinset _).mp hM_in
    have hMf : M.Finite := finite_of_isMatching hV hM
    have hex0 : ∃ e ∈ M, w.edge e = 0 := by
      by_contra hall; push Not at hall
      exact hM_not ((Set.Finite.mem_toFinset _).mpr (isMatching_iff.mpr
        ⟨fun e he ↦ hE' ▸ ⟨(isMatching_iff.mp hM).1 he, hall e he⟩, (isMatching_iff.mp hM).2⟩))
    obtain ⟨e₀, he₀, hw₀⟩ := hex0
    rw [finprod_mem_eq_finite_toFinset_prod _ hMf,
      Finset.prod_eq_zero (hMf.mem_toFinset.mpr he₀) (by rw [hw₀, zero_pow (by omega), map_zero]),
      mul_zero, zero_mul]

section FieldRecurrences
variable [Field R]

private lemma matchingTerm_congr_sub {H' H : Hypergraph V} {w : Weighting V R} {lam : E(H) → R}
    (hsub : E(H') ⊆ E(H)) {M : Set (Set V)} (hM : M ⊆ E(H')) :
    matchingTerm (edgeWeightOf H' w (fun f ↦ lam ⟨f.1, hsub f.2⟩)) M =
      matchingTerm (edgeWeightOf H w lam) M := by
  dsimp only [matchingTerm]; congr 1
  exact finprod_mem_congr rfl fun f hf ↦ by
    rw [edgeWeightOf_of_mem _ _ (hM hf), edgeWeightOf_of_mem _ _ (hsub (hM hf))]

private lemma matchingTerm_insert (g : Set V → R) {M : Set (Set V)} (hMf : M.Finite) {e : Set V}
    (heM : e ∉ M) : matchingTerm g (insert e M) = -(g e * matchingTerm g M) := by
  dsimp only [matchingTerm]
  rw [Set.ncard_insert_of_notMem heM hMf, finprod_mem_insert _ heM hMf, pow_succ]; ring

private lemma matchingTerm_biUnion {ι : Type*} (g : Set V → R) (s : Finset ι)
    (M : ι → Set (Set V)) (hf : ∀ i ∈ s, (M i).Finite) (hd : (s : Set ι).PairwiseDisjoint M) :
    matchingTerm g (⋃ i ∈ s, M i) = ∏ i ∈ s, matchingTerm g (M i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [matchingTerm]
  | insert a s ha ih =>
    rcases Set.pairwiseDisjoint_insert.mp (Finset.coe_insert a s ▸ hd) with ⟨hds, had⟩
    have hU_eq : (⋃ i ∈ insert a s, M i) = M a ∪ ⋃ i ∈ s, M i := by ext x; simp
    have hU_fin : (⋃ i ∈ s, M i).Finite :=
      s.finite_toSet.biUnion fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hU_disj : Disjoint (M a) (⋃ i ∈ s, M i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦ had i hi fun h ↦ ha (h ▸ hi)
    rw [hU_eq]; dsimp only [matchingTerm]
    rw [Set.ncard_union_eq hU_disj (hf a (Finset.mem_insert_self a s)) hU_fin,
      finprod_mem_union hU_disj (hf a (Finset.mem_insert_self a s)) hU_fin, pow_add,
      show ((-1 : R) ^ (M a).ncard * (-1 : R) ^ (⋃ i ∈ s, M i).ncard) *
          ((∏ᶠ e ∈ M a, g e) * ∏ᶠ e ∈ ⋃ i ∈ s, M i, g e) =
        matchingTerm g (M a) * matchingTerm g (⋃ i ∈ s, M i) by dsimp only [matchingTerm]; ring,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) hds, Finset.prod_insert ha]; rfl

private lemma sum_matchingTerm_filter_mem_gen {H : Hypergraph V} (hV : V(H).Finite)
    (w : Weighting V R) (lam : E(H) → R) {e : Set V} [DecidablePred (e ∈ · : Set (Set V) → Prop)]
    (he : e ∈ E(H)) :
    (∑ M ∈ (finite_setOf_isMatching hV).toFinset with e ∈ M,
        matchingTerm (edgeWeightOf H w lam) M) =
      -(edgeRatioFactor w (lam ⟨e, he⟩) e *
        tildeMuEval ((H.deleteEdge e).induce (V(H) \ e)) w
          (fun f ↦ lam ⟨f.1, (mem_induce_edgeSet_iff.mp f.2).1.1⟩)) := by
  classical
  let H' := (H.deleteEdge e).induce (V(H) \ e)
  have hVi : V(H').Finite :=
    hV.subset ((isSubhypergraph_iff.mp ((H.deleteEdge e).isSubhypergraph_induce _)).1)
  have hnot : ∀ {M'}, H'.IsMatching M' → e ∉ M' := fun hM' heM' ↦
    (mem_induce_edgeSet_iff.mp ((isMatching_iff.mp hM').1 heM')).1.2 rfl
  rw [tildeMuEval_eq_sum_matchingTerm hVi, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine (Finset.sum_bij (fun M' _ ↦ insert e M') ?_ ?_ ?_ ?_).symm
  · intro M' hM'_mem
    rcases isMatching_iff.mp ((Set.Finite.mem_toFinset _).mp hM'_mem) with ⟨hsub, hp⟩
    have hm : H.IsMatching (insert e M') := isMatching_iff.mpr
      ⟨Set.insert_subset he (hsub.trans fun _ hf ↦ (mem_induce_edgeSet_iff.mp hf).1.1),
        Set.pairwise_insert.mpr ⟨hp, fun f hf _ ↦ by
          have hfe : Disjoint e f := Set.disjoint_left.mpr fun _ hxe hxf ↦
            ((mem_induce_edgeSet_iff.mp (hsub hf)).2 hxf).2 hxe
          exact ⟨hfe, hfe.symm⟩⟩⟩
    exact Finset.mem_filter.mpr ⟨(finite_setOf_isMatching hV).mem_toFinset.mpr hm,
      Set.mem_insert e M'⟩
  · intro M₁ h₁ M₂ h₂ heq
    simpa [Set.insert_sdiff_self_of_notMem (hnot ((Set.Finite.mem_toFinset _).mp h₁)),
      Set.insert_sdiff_self_of_notMem (hnot ((Set.Finite.mem_toFinset _).mp h₂))] using
      congrArg (· \ {e}) heq
  · intro M hM_flt
    rcases Finset.mem_filter.mp hM_flt with ⟨hM_mem, heM⟩
    rcases isMatching_iff.mp ((Set.Finite.mem_toFinset _).mp hM_mem) with ⟨hsub, hp⟩
    have hm' : H'.IsMatching (M \ {e}) := isMatching_iff.mpr
      ⟨fun f hf ↦ mem_induce_edgeSet_iff.mpr ⟨⟨hsub hf.1, hf.2⟩, fun x hx ↦
        ⟨H.mem_vertexSet_of_mem_edgeSet (hsub hf.1) hx,
          Set.disjoint_left.mp (hp hf.1 heM hf.2) hx⟩⟩, hp.mono Set.sdiff_subset⟩
    exact ⟨M \ {e}, (finite_setOf_isMatching hVi).mem_toFinset.mpr hm',
      by ext f; by_cases h : f = e <;> simp [h, heM]⟩
  · intro M' hM'_mem
    have hM' : H'.IsMatching M' := (Set.Finite.mem_toFinset _).mp hM'_mem
    rw [matchingTerm_insert _ (finite_of_isMatching hVi hM') (hnot hM'),
      edgeWeightOf_of_mem w lam he,
      matchingTerm_congr_sub (H' := H') (fun _ hf ↦ (mem_induce_edgeSet_iff.mp hf).1.1)
        (isMatching_iff.mp hM').1]

private lemma tildeMuEval_deleteEdge_induce_sdiff_eq {H : Hypergraph V} (w : Weighting V R)
    (lam : E(H) → R) {e : Set V} (hne : e.Nonempty) :
    tildeMuEval ((H.deleteEdge e).induce (V(H) \ e)) w
        (fun f ↦ lam ⟨f.1, (mem_induce_edgeSet_iff.mp f.2).1.1⟩) =
      tildeMuEval (H.induce (V(H) \ e)) w
        (fun f ↦ lam ⟨f.1, (mem_induce_edgeSet_iff.mp f.2).1⟩) := by
  refine tildeMuEval_congr ?_ (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ ↦ rfl
  ext f; simp only [induce_edgeSet, deleteEdge_edgeSet, Set.mem_ofPred_eq, Set.mem_sdiff,
    Set.mem_singleton_iff]
  refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hf, hsub⟩ ↦ ⟨⟨hf, fun hfe ↦ ?_⟩, hsub⟩⟩
  obtain ⟨x, hx⟩ := hne; exact (hsub (hfe ▸ hx)).2 hx

private lemma tildeMuEval_eq_deleteEdge_sub_gen {H : Hypergraph V} (hV : V(H).Finite)
    (w : Weighting V R) (lam : E(H) → R) {e : Set V} (he : e ∈ E(H)) :
    tildeMuEval H w lam =
      tildeMuEval (H.deleteEdge e) w (fun f ↦ lam ⟨f.1, f.2.1⟩) -
        edgeRatioFactor w (lam ⟨e, he⟩) e *
          tildeMuEval ((H.deleteEdge e).induce (V(H) \ e)) w
            (fun f ↦ lam ⟨f.1, (mem_induce_edgeSet_iff.mp f.2).1.1⟩) := by
  classical
  have hVd : V(H.deleteEdge e).Finite := hV
  rw [tildeMuEval_eq_sum_matchingTerm hV,
    ← Finset.sum_filter_add_sum_filter_not (finite_setOf_isMatching hV).toFinset (e ∈ ·),
    sum_matchingTerm_filter_mem_gen hV w lam he, tildeMuEval_eq_sum_matchingTerm hVd]
  have hflt : ((finite_setOf_isMatching hV).toFinset.filter fun M ↦ e ∉ M) =
      (finite_setOf_isMatching hVd).toFinset := by
    ext M; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      isMatching_iff, deleteEdge_edgeSet]
    exact ⟨fun ⟨⟨hsub, hp⟩, hnot⟩ ↦ ⟨fun f hf ↦ ⟨hsub hf, fun h ↦ hnot (h ▸ hf)⟩, hp⟩,
      fun ⟨hsub, hp⟩ ↦ ⟨⟨fun f hf ↦ (hsub hf).1, hp⟩, fun heM ↦ (hsub heM).2 rfl⟩⟩
  rw [hflt, Finset.sum_congr rfl fun M hM ↦ (matchingTerm_congr_sub (H' := H.deleteEdge e)
    (fun _ hf ↦ hf.1) (isMatching_iff.mp ((Set.Finite.mem_toFinset _).mp hM)).1).symm]; ring

/-- Hyperedge-deletion recurrence for `tildeMuEval` on a vertex-finite hypergraph at a nonempty
hyperedge `e ∈ E(H)`. -/
theorem tildeMuEval_eq_deleteEdge_sub {H : Hypergraph V} (hV : V(H).Finite) (w : Weighting V R)
    (lam : E(H) → R) {e : Set V} (he : e ∈ E(H)) (hne : e.Nonempty) :
    tildeMuEval H w lam =
      tildeMuEval (H.deleteEdge e) w (fun f ↦ lam ⟨f.1, f.2.1⟩) -
        edgeRatioFactor w (lam ⟨e, he⟩) e *
          tildeMuEval (H.induce (V(H) \ e)) w
            (fun f ↦ lam ⟨f.1, (mem_induce_edgeSet_iff.mp f.2).1⟩) := by
  rw [tildeMuEval_eq_deleteEdge_sub_gen hV w lam he,
    tildeMuEval_deleteEdge_induce_sdiff_eq w lam hne]

/-- Vertex-deletion recurrence for `tildeMuEval` on a finite hypergraph `H` at `v : V`. -/
theorem tildeMuEval_eq_induce_sdiff_singleton_sub_sum {H : Hypergraph V} [Finite V(H)]
    (w : Weighting V R) (lam : E(H) → R) (v : V) :
    tildeMuEval H w lam =
      tildeMuEval (H.induce (V(H) \ {v})) w
          (fun f ↦ lam ⟨f.1, (mem_induce_edgeSet_iff.mp f.2).1⟩) -
        ∑ e ∈ (incEdgesFinset H v).attach,
          edgeRatioFactor w (lam ⟨e.1, (mem_incEdgesFinset.mp e.2).1⟩) e.1 *
            tildeMuEval (H.induce (V(H) \ e.1)) w
              (fun f ↦ lam ⟨f.1, (mem_induce_edgeSet_iff.mp f.2).1⟩) := by
  classical
  have hV : V(H).Finite := Set.toFinite V(H)
  have hVv : V(H.induce (V(H) \ {v})).Finite :=
    hV.subset (isSubhypergraph_iff.mp (H.isSubhypergraph_induce _)).1
  let s := (finite_setOf_isMatching hV).toFinset
  rw [tildeMuEval_eq_sum_matchingTerm hV, ← Finset.sum_filter_add_sum_filter_not s (v ∈ ⋃₀ ·),
    tildeMuEval_eq_sum_matchingTerm hVv]
  have hflt_not : (s.filter fun M ↦ v ∉ ⋃₀ M) = (finite_setOf_isMatching hVv).toFinset := by
    ext M; simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      isMatching_iff, induce_edgeSet, Set.mem_sUnion]
    exact ⟨fun ⟨⟨hsub, hp⟩, hnv⟩ ↦ ⟨fun f hf ↦ ⟨hsub hf, fun x hx ↦
      ⟨H.mem_vertexSet_of_mem_edgeSet (hsub hf) hx, fun hxv ↦ hnv ⟨f, hf, hxv ▸ hx⟩⟩⟩, hp⟩,
      fun ⟨hsub, hp⟩ ↦ ⟨⟨fun f hf ↦ (hsub hf).1, hp⟩, fun ⟨f, hf, hvf⟩ ↦ ((hsub hf).2 hvf).2 rfl⟩⟩
  have hbiU : (s.filter fun M ↦ v ∈ ⋃₀ M) =
      (incEdgesFinset H v).attach.biUnion (fun e ↦ s.filter (e.1 ∈ ·)) := by
    ext M; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Subtype.exists, Set.mem_sUnion, s]
    exact ⟨fun ⟨hM, e, heM, hve⟩ ↦ ⟨e, mem_incEdgesFinset.mpr
        ⟨(isMatching_iff.mp ((Set.Finite.mem_toFinset _).mp hM)).1 heM, hve⟩, hM, heM⟩,
      fun ⟨e, he, hM, heM⟩ ↦ ⟨hM, e, heM, (mem_incEdgesFinset.mp he).2⟩⟩
  have hpdisj : ((incEdgesFinset H v).attach : Set {e // e ∈ incEdgesFinset H v}).PairwiseDisjoint
      (fun e ↦ s.filter (e.1 ∈ ·)) := fun e₁ _ e₂ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    Set.disjoint_left.mp ((isMatching_iff.mp ((Set.Finite.mem_toFinset _).mp
      (Finset.mem_filter.mp h₁).1)).2 (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
      (Subtype.coe_ne_coe.mpr hne)) (mem_incEdgesFinset.mp e₁.2).2 (mem_incEdgesFinset.mp e₂.2).2
  rw [hbiU, Finset.sum_biUnion hpdisj, Finset.sum_congr rfl (fun e _ ↦ by
      rw [sum_matchingTerm_filter_mem_gen hV w lam (mem_incEdgesFinset.mp e.2).1,
        tildeMuEval_deleteEdge_induce_sdiff_eq w lam ⟨v, (mem_incEdgesFinset.mp e.2).2⟩]),
    Finset.sum_neg_distrib, hflt_not,
    Finset.sum_congr rfl fun M hM ↦ (matchingTerm_congr_sub (H' := H.induce (V(H) \ {v}))
      (fun _ hf ↦ (mem_induce_edgeSet_iff.mp hf).1)
      (isMatching_iff.mp ((Set.Finite.mem_toFinset _).mp hM)).1).symm]; ring

private lemma tildeMuEval_eq_zero_of_empty_mem {G : Hypergraph V} (hV : V(G).Finite)
    (w : Weighting V R) (lam : E(G) → R) (hemp : ∅ ∈ E(G)) : tildeMuEval G w lam = 0 := by
  rw [tildeMuEval_eq_deleteEdge_sub_gen hV w lam hemp]
  have h1 : edgeRatioFactor w (lam ⟨∅, hemp⟩) ∅ = 1 := by
    rw [edgeRatioFactor_def, finprod_mem_empty]
  have heq : tildeMuEval ((G.deleteEdge ∅).induce (V(G) \ ∅)) w
        (fun f ↦ lam ⟨f.1, (mem_induce_edgeSet_iff.mp f.2).1.1⟩) =
      tildeMuEval (G.deleteEdge ∅) w (fun f ↦ lam ⟨f.1, f.2.1⟩) :=
    tildeMuEval_congr (by
        ext f; simp only [induce_edgeSet, deleteEdge_edgeSet, Set.mem_ofPred_eq, Set.sdiff_empty,
          and_iff_left_iff_imp]
        exact fun hf ↦ G.subset_vertexSet_of_mem_edgeSet hf.1)
      (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ ↦ rfl
  rw [h1, one_mul, heq, sub_self]

/-- Product factorization of `tildeMuEval` across vertex-disjoint subhypergraphs covering `E(G)`
(`attach` form). -/
theorem tildeMuEval_eq_prod_attach_of_disjoint {ι : Type*} {G : Hypergraph V} (hV : V(G).Finite)
    (w : Weighting V R) (lam : E(G) → R) (s : Finset ι) (F : ι → Hypergraph V)
    (hsub : ∀ i ∈ s, (F i).IsSubhypergraph G)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint V(F i) V(F j))
    (hcov : E(G) = ⋃ i ∈ s, E(F i)) :
    tildeMuEval G w lam =
      ∏ i ∈ s.attach, tildeMuEval (F i.1) w
        (fun e ↦ lam ⟨e.1, (isSubhypergraph_iff.mp (hsub i.1 i.2)).2 e.2⟩) := by
  classical
  have hVF : ∀ i : s, V(F i.1).Finite := fun i ↦
    hV.subset (isSubhypergraph_iff.mp (hsub i.1 i.2)).1
  by_cases hemp : ∅ ∈ E(G)
  · rw [tildeMuEval_eq_zero_of_empty_mem hV w lam hemp]
    obtain ⟨i₀, hi₀, hempi₀⟩ := Set.mem_iUnion₂.mp (hcov ▸ hemp)
    exact (Finset.prod_eq_zero (Finset.mem_attach s ⟨i₀, hi₀⟩)
      (tildeMuEval_eq_zero_of_empty_mem (hVF ⟨i₀, hi₀⟩) w _ hempi₀)).symm
  · have hEdisj : ∀ (i j : s), i ≠ j → Disjoint E(F i.1) E(F j.1) := fun i j hij ↦
      Set.disjoint_left.mpr fun e hei hej ↦ hemp ((isSubhypergraph_iff.mp (hsub i.1 i.2)).2
        (Set.eq_empty_of_subset (Set.subset_inter ((F i.1).subset_vertexSet_of_mem_edgeSet hei)
          ((F j.1).subset_vertexSet_of_mem_edgeSet hej))
          (Disjoint.inter_eq (hdisj i.1 i.2 j.1 j.2 (Subtype.coe_ne_coe.mpr hij))) ▸ hei))
    let t : ∀ i : s, Finset (Set (Set V)) := fun i ↦ (finite_setOf_isMatching (hVF i)).toFinset
    rw [← Finset.prod_coe_sort_eq_attach]
    have hFi : ∀ i : s, tildeMuEval (F i.1) w
          (fun e ↦ lam ⟨e.1, (isSubhypergraph_iff.mp (hsub i.1 i.2)).2 e.2⟩) =
        ∑ M ∈ t i, matchingTerm (edgeWeightOf G w lam) M := fun i ↦ by
      rw [tildeMuEval_eq_sum_matchingTerm (hVF i)]
      exact Finset.sum_congr rfl fun M hM ↦ matchingTerm_congr_sub
        (isSubhypergraph_iff.mp (hsub i.1 i.2)).2
        (isMatching_iff.mp ((Set.Finite.mem_toFinset _).mp hM)).1
    simp_rw [hFi]; rw [Finset.prod_univ_sum, tildeMuEval_eq_sum_matchingTerm hV]
    refine (Finset.sum_bij (fun p _ ↦ ⋃ i : s, p i) ?_ ?_ ?_ ?_).symm
    · intro p hp
      have hpm : ∀ i : s, (F i.1).IsMatching (p i) := fun i ↦
        (Set.Finite.mem_toFinset _).mp (Fintype.mem_piFinset.mp hp i)
      refine (Set.Finite.mem_toFinset _).mpr (isMatching_iff.mpr ⟨Set.iUnion_subset fun i ↦
        (isMatching_iff.mp (hpm i)).1.trans (isSubhypergraph_iff.mp (hsub i.1 i.2)).2, ?_⟩)
      intro e₁ h₁ e₂ h₂ hne
      obtain ⟨i, hi₁⟩ := Set.mem_iUnion.mp h₁; obtain ⟨j, hj₂⟩ := Set.mem_iUnion.mp h₂
      by_cases hij : i = j
      · subst hij; exact (isMatching_iff.mp (hpm i)).2 hi₁ hj₂ hne
      · exact (hdisj i.1 i.2 j.1 j.2 (Subtype.coe_ne_coe.mpr hij)).mono
          ((F i.1).subset_vertexSet_of_mem_edgeSet ((isMatching_iff.mp (hpm i)).1 hi₁))
          ((F j.1).subset_vertexSet_of_mem_edgeSet ((isMatching_iff.mp (hpm j)).1 hj₂))
    · intro p₁ hp₁ p₂ hp₂ heq
      have hrec : ∀ {p : ∀ i : s, Set (Set V)}, p ∈ Fintype.piFinset t → ∀ i : s,
          (⋃ j : s, p j) ∩ E(F i.1) = p i := fun hp i ↦ by
        ext f; simp only [Set.mem_inter_iff, Set.mem_iUnion]
        refine ⟨fun ⟨⟨j, hfj⟩, hfi⟩ ↦ ?_, fun hfi ↦ ⟨⟨i, hfi⟩,
          (isMatching_iff.mp ((Set.Finite.mem_toFinset _).mp
            (Fintype.mem_piFinset.mp hp i))).1 hfi⟩⟩
        by_cases hij : j = i
        · exact hij ▸ hfj
        · exact (Set.disjoint_left.mp (hEdisj j i hij) ((isMatching_iff.mp
            ((Set.Finite.mem_toFinset _).mp (Fintype.mem_piFinset.mp hp j))).1 hfj) hfi).elim
      ext i e; have h12 := congrArg (· ∩ E(F i.1)) heq
      rw [hrec hp₁ i, hrec hp₂ i] at h12; exact h12 ▸ Iff.rfl
    · intro M hM_mem
      rcases isMatching_iff.mp ((Set.Finite.mem_toFinset _).mp hM_mem) with ⟨hMsub, hMp⟩
      refine ⟨fun i ↦ M ∩ E(F i.1), Fintype.mem_piFinset.mpr fun i ↦
        (Set.Finite.mem_toFinset _).mpr (isMatching_iff.mpr
          ⟨Set.inter_subset_right, hMp.mono Set.inter_subset_left⟩), ?_⟩
      ext e; simp only [Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun ⟨_, heM, _⟩ ↦ heM, fun heM ↦
        let ⟨i, hi, hei⟩ := Set.mem_iUnion₂.mp (hcov ▸ hMsub heM); ⟨⟨i, hi⟩, heM, hei⟩⟩
    · intro p hp
      have hpm : ∀ i : s, (F i.1).IsMatching (p i) := fun i ↦
        (Set.Finite.mem_toFinset _).mp (Fintype.mem_piFinset.mp hp i)
      have hU : (⋃ i : s, p i) = ⋃ i ∈ (Finset.univ : Finset s), p i := by simp
      rw [hU, matchingTerm_biUnion _ Finset.univ p
        (fun i _ ↦ finite_of_isMatching (hVF i) (hpm i))
        (fun i _ j _ hij ↦ (hEdisj i j hij).mono
          (isMatching_iff.mp (hpm i)).1 (isMatching_iff.mp (hpm j)).1)]

/-- Product factorization of `tildeMuEval` across vertex-disjoint subhypergraphs covering `E(G)`. -/
theorem tildeMuEval_eq_prod_of_disjoint {ι : Type*} {G : Hypergraph V} (hV : V(G).Finite)
    (w : Weighting V R) (lam : E(G) → R) (s : Finset ι) (F : ι → Hypergraph V)
    (hsub : ∀ i, (F i).IsSubhypergraph G)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint V(F i) V(F j))
    (hcov : E(G) = ⋃ i ∈ s, E(F i)) :
    tildeMuEval G w lam =
      ∏ i ∈ s, tildeMuEval (F i) w
        (fun e ↦ lam ⟨e.1, (isSubhypergraph_iff.mp (hsub i)).2 e.2⟩) := by
  rw [tildeMuEval_eq_prod_attach_of_disjoint hV w lam s F (fun i _ ↦ hsub i) hdisj hcov,
    Finset.prod_attach s (fun i ↦ tildeMuEval (F i) w
      (fun e ↦ lam ⟨e.1, (isSubhypergraph_iff.mp (hsub i)).2 e.2⟩))]

end FieldRecurrences
end RecurrencesAndUnivariateBridge

end Papers.arxiv_2203_15339
