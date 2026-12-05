module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani, "Regarding Equitable
   Colorability Defect of Hypergraphs", arXiv:2212.01358 (v1), https://arxiv.org/abs/2212.01358.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.GeneralizedKneser

import PaperLib.Combinatorics.Hypergraph.EquitableDefect
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Full-Shift Counterexample to the Full-`s` Equitable Colorability Defect Bound

This module formalizes Section 2 of Saeed Shaebani's *Regarding Equitable Colorability Defect of
Hypergraphs* (`arXiv:2212.01358v1`, `Regard.tex`, lines 289–390),
refuting the plausibility question of Azarpendar and Jafari (`arXiv:2009.05969`) on whether
`⌊s / 2⌋` can be replaced by `s` in `χ(KG^r(H, s)) ≥ ⌈ecd^r(H, ⌊s / 2⌋) / (r - 1)⌉₊`.

Given disjoint finite vertex sets `B` and `S` with `B.ncard = 2 * n + k`, `S.ncard = s`, and
`1 ≤ n`, the *full-shift hypergraph* `fullShiftHypergraph B S n` has vertex set `B ∪ S` and
hyperedges `{e ∪ S | e ⊆ B, e.Finite, e.ncard = n}`:

1. Its generalized Kneser hypergraph `KG^2(F, s)` is isomorphic to `KG^2(K_{2n+k}^n, 0)`, so
   `χ(KG^2(F, s)) = k + 2` by the Alon–Frankl–Lovász theorem.
2. An explicit equitable partition of `(B ∪ S) \ Y₀` into two `(n - 1)`-sets in `B` gives
   `ecd^2(F, s) ≤ k + 2 + s`, while any equitable partition avoiding `s`-almost-monochromatic
   edges requires removing at least `k + 2 + s` vertices.
3. Instantiating on `ℕ` yields for every `l ≥ 2` and `s ≥ 1` a finite hypergraph `F` with
   `χ(KG^2(F, s)) = l < l + s = ecd^2(F, s)`, disproving the full-`s` inequality.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_01358.fullShiftHypergraph`,
  `Papers.arxiv_2212_01358.fullShiftHypergraph_isUniform`,
  `Papers.arxiv_2212_01358.fullShiftHypergraph_hasEdgeEncardGt`,
  `Papers.arxiv_2212_01358.fullShiftHypergraph_order`: Section 2 hypergraph construction.
- `Papers.arxiv_2212_01358.chromaticNumber_genKneser_fullShiftHypergraph`,
  `Papers.arxiv_2212_01358.chromaticNum_genKneser_fullShiftHypergraph`: chromatic evaluation.
- `Papers.arxiv_2212_01358.genEquitableColorabilityDefect_fullShiftHypergraph_le`,
  `Papers.arxiv_2212_01358.le_genEquitableColorabilityDefect_fullShiftHypergraph`,
  `Papers.arxiv_2212_01358.genEquitableColorabilityDefect_fullShiftHypergraph`: exact `ecd^2`.
- `Papers.arxiv_2212_01358.fullShiftExample`,
  `Papers.arxiv_2212_01358.theorem_two_full_shift_parametric`,
  `Papers.arxiv_2212_01358.theorem_two_full_shift`,
  `Papers.arxiv_2212_01358.theorem_two_strict_inequality`,
  `Papers.arxiv_2212_01358.disprove_azarpendar_jafari_with_full_s`,
  `Papers.arxiv_2212_01358.fullShiftExample_two_three_two_witness`: Theorem 2 and refutation.

## Source correspondence

- `Regard.tex` lines 289–296: `ceil_genEquitableColorabilityDefect_two`,
  `theorem_two_strict_inequality`, `disprove_azarpendar_jafari_with_full_s`.
- `Regard.tex` lines 298–390 (Theorem 2 and proof): `fullShiftHypergraph`,
  `chromaticNumber_genKneser_fullShiftHypergraph`,
  `genEquitableColorabilityDefect_fullShiftHypergraph`, `theorem_two_full_shift_parametric`,
  `theorem_two_full_shift`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_01358

open scoped Finset Function Hypergraph
open Hypergraph

private lemma exists_subset_ncard_eq {V : Type*} {A : Set V} (hA : A.Finite) {m : ℕ}
    (hm : m ≤ A.ncard) : ∃ T ⊆ A, T.Finite ∧ T.ncard = m := by
  have hm' : m ≤ hA.toFinset.card := by
    rwa [← Set.ncard_eq_toFinset_card A hA]
  obtain ⟨T, hTA, hTcard⟩ := Finset.exists_subset_card_eq hm'
  refine ⟨(T : Set V), fun x hx ↦ hA.mem_toFinset.mp (hTA hx), T.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset, hTcard]

/-! ### 1. The Full-Shift Hypergraph Construction -/

section FullShiftDefinition

variable {V : Type*}

/-- The *full-shift hypergraph* obtained by adjoining a shared finite core `S` to every
`n`-element subset of a disjoint base set `B`. Its vertex set is `B ∪ S` and its hyperedges are
`e ∪ S` for finite `e ⊆ B` of cardinality `n`. -/
def fullShiftHypergraph (B S : Set V) (n : ℕ) : Hypergraph V where
  vertexSet := B ∪ S
  edgeSet := {e' : Set V | ∃ e ⊆ B, e.Finite ∧ e.ncard = n ∧ e' = e ∪ S}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, heB, -, -, rfl⟩
    exact Set.union_subset_union_left S heB

/-- Definitional characterization of `fullShiftHypergraph`. -/
lemma fullShiftHypergraph_def (B S : Set V) (n : ℕ) :
    fullShiftHypergraph B S n =
      ⟨B ∪ S, {e' : Set V | ∃ e ⊆ B, e.Finite ∧ e.ncard = n ∧ e' = e ∪ S},
        by rintro _ ⟨e, heB, -, -, rfl⟩; exact Set.union_subset_union_left S heB⟩ := by
  rfl

/-- The vertex set of `fullShiftHypergraph B S n` is `B ∪ S`. -/
@[simp]
theorem fullShiftHypergraph_vertexSet (B S : Set V) (n : ℕ) :
    V(fullShiftHypergraph B S n) = B ∪ S := by
  rfl

/-- The hyperedge set of `fullShiftHypergraph B S n`. -/
theorem fullShiftHypergraph_edgeSet (B S : Set V) (n : ℕ) :
    E(fullShiftHypergraph B S n) =
      {e' : Set V | ∃ e ⊆ B, e.Finite ∧ e.ncard = n ∧ e' = e ∪ S} := by
  rfl

/-- Membership characterization for hyperedges of `fullShiftHypergraph B S n`. -/
@[simp, grind =]
theorem mem_fullShiftHypergraph_edgeSet_iff {B S : Set V} {n : ℕ} {e' : Set V} :
    e' ∈ E(fullShiftHypergraph B S n) ↔
      ∃ e ⊆ B, e.Finite ∧ e.ncard = n ∧ e' = e ∪ S := by
  rfl

/-- When `B` and `S` are disjoint and `S` is finite of cardinality `s`,
`fullShiftHypergraph B S n` is `(n + s)`-uniform. -/
theorem fullShiftHypergraph_isUniform {B S : Set V} {n s : ℕ} (hS : S.Finite)
    (hdisj : Disjoint B S) (hScard : S.ncard = s) :
    (fullShiftHypergraph B S n).IsUniform (n + s) := by
  intro e' he'
  obtain ⟨e, heB, hefin, hecard, rfl⟩ := mem_fullShiftHypergraph_edgeSet_iff.mp he'
  refine ⟨hefin.union hS, ?_⟩
  rw [Set.ncard_union_eq (hdisj.mono_left heB) hefin hS, hecard, hScard]

/-- For `1 ≤ n` and finite `S` of cardinality `s` disjoint from `B`, every hyperedge of
`fullShiftHypergraph B S n` has extended cardinality strictly greater than `s`. -/
theorem fullShiftHypergraph_hasEdgeEncardGt {B S : Set V} {n s : ℕ} (hS : S.Finite)
    (hdisj : Disjoint B S) (hScard : S.ncard = s) (hn : 1 ≤ n) :
    (fullShiftHypergraph B S n).HasEdgeEncardGt s := by
  have hu := fullShiftHypergraph_isUniform (n := n) hS hdisj hScard
  rw [hasEdgeEncardGt_iff_forall_lt_ncard fun _ he ↦ hu.finite_of_mem he]
  intro e' he'
  rw [hu.ncard_eq he']
  omega

/-- The order of `fullShiftHypergraph B S n` for disjoint finite sets `B` and `S` of
cardinalities `2 * n + k` and `s` is `2 * n + k + s`. -/
theorem fullShiftHypergraph_order {B S : Set V} {n k s : ℕ} (hB : B.Finite) (hS : S.Finite)
    (hdisj : Disjoint B S) (hBcard : B.ncard = 2 * n + k) (hScard : S.ncard = s) :
    (fullShiftHypergraph B S n).order = 2 * n + k + s := by
  rw [order_def, fullShiftHypergraph_vertexSet, Set.ncard_union_eq hdisj hB hS, hBcard, hScard]

end FullShiftDefinition

/-! ### 2. Generalized Kneser Chromatic Number of the Full-Shift Hypergraph -/

section FullShiftChromatic

variable {V : Type*}

private lemma fullShift_inter_encard_le_iff {B S : Set V} {s : ℕ} (hS : S.Finite)
    (hdisj : Disjoint B S) (hScard : S.ncard = s) {e₁ e₂ : Set V} (he₁B : e₁ ⊆ B)
    (he₁fin : e₁.Finite) :
    ((e₁ ∪ S) ∩ (e₂ ∪ S)).encard ≤ (s : ℕ∞) ↔ Disjoint e₁ e₂ := by
  have hinter : (e₁ ∪ S) ∩ (e₂ ∪ S) = (e₁ ∩ e₂) ∪ S := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union]
    tauto
  have hfin : ((e₁ ∩ e₂) ∪ S).Finite := (he₁fin.inter_of_left e₂).union hS
  have hdisj_i : Disjoint (e₁ ∩ e₂) S :=
    hdisj.mono_left (Set.inter_subset_left.trans he₁B)
  rw [hinter, ← hfin.cast_ncard_eq, Nat.cast_le,
    Set.ncard_union_eq hdisj_i (he₁fin.inter_of_left e₂) hS, hScard]
  constructor
  · intro hle
    have h0 : (e₁ ∩ e₂).ncard = 0 := by omega
    rw [Set.ncard_eq_zero (he₁fin.inter_of_left e₂), ← Set.disjoint_iff_inter_eq_empty] at h0
    exact h0
  · intro hd
    rw [hd.inter_eq, Set.ncard_empty, zero_add]

private noncomputable def baseEquivFin {B : Set V} {m : ℕ} (hB : B.Finite)
    (hBcard : B.ncard = m) : ↥B ≃ Fin m := by
  let _ : Fintype ↥B := hB.fintype
  have hcardB : Fintype.card ↥B = m := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hBcard]
  exact Fintype.equivFinOfCardEq hcardB

private def toFinBase {B : Set V} {m : ℕ} (eB : ↥B ≃ Fin m) (e' : Set V) : Set (Fin m) :=
  eB '' (Subtype.val ⁻¹' e')

private def fromFinBase {B : Set V} {m : ℕ} (eB : ↥B ≃ Fin m) (S : Set V)
    (f : Set (Fin m)) : Set V :=
  (Subtype.val '' (eB.symm '' f)) ∪ S

private lemma toFinBase_mem_completeUniform {B S : Set V} {n m : ℕ} (eB : ↥B ≃ Fin m)
    (hdisj : Disjoint B S) {e' : Set V} (he' : e' ∈ E(fullShiftHypergraph B S n)) :
    toFinBase eB e' ∈ E(completeUniform (Fin m) n) := by
  obtain ⟨e, heB, hefin, hecard, rfl⟩ := mem_fullShiftHypergraph_edgeSet_iff.mp he'
  have hpre : (Subtype.val : ↥B → V) ⁻¹' (e ∪ S) = (Subtype.val : ↥B → V) ⁻¹' e := by
    ext b
    simp only [Set.mem_preimage, Set.mem_union]
    exact ⟨fun h ↦ h.elim id fun hbS ↦ (Set.disjoint_left.mp hdisj b.2 hbS).elim, Or.inl⟩
  have himg : Subtype.val '' ((Subtype.val : ↥B → V) ⁻¹' e) = e := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
    exact ⟨fun ⟨_, _, hxe, rfl⟩ ↦ hxe, fun hxe ↦ ⟨x, heB hxe, hxe, rfl⟩⟩
  have hpre_fin : ((Subtype.val : ↥B → V) ⁻¹' e).Finite :=
    hefin.preimage Subtype.val_injective.injOn
  have hpre_card : ((Subtype.val : ↥B → V) ⁻¹' e).ncard = n := by
    rw [← Subtype.val_injective.injOn.ncard_image, himg, hecard]
  rw [mem_completeUniform_edgeSet_iff]
  simp only [toFinBase, hpre]
  exact ⟨hpre_fin.image eB, (eB.injective.injOn.ncard_image).trans hpre_card⟩

private lemma fromFinBase_mem_fullShift {B S : Set V} {n m : ℕ} (eB : ↥B ≃ Fin m)
    {f : Set (Fin m)} (hf : f ∈ E(completeUniform (Fin m) n)) :
    fromFinBase eB S f ∈ E(fullShiftHypergraph B S n) := by
  obtain ⟨hffin, hfcard⟩ := mem_completeUniform_edgeSet_iff.mp hf
  refine mem_fullShiftHypergraph_edgeSet_iff.mpr
    ⟨Subtype.val '' (eB.symm '' f), fun _ ⟨b, _, hb⟩ ↦ hb ▸ b.2,
      (hffin.image eB.symm).image Subtype.val, ?_, rfl⟩
  rw [Subtype.val_injective.injOn.ncard_image, eB.symm.injective.injOn.ncard_image, hfcard]

private lemma fromFinBase_toFinBase {B S : Set V} {n m : ℕ} (eB : ↥B ≃ Fin m)
    (hdisj : Disjoint B S) {e' : Set V} (he' : e' ∈ E(fullShiftHypergraph B S n)) :
    fromFinBase eB S (toFinBase eB e') = e' := by
  obtain ⟨e, heB, -, -, rfl⟩ := mem_fullShiftHypergraph_edgeSet_iff.mp he'
  have h1 : eB.symm '' (eB '' ((Subtype.val : ↥B → V) ⁻¹' (e ∪ S))) =
      (Subtype.val : ↥B → V) ⁻¹' (e ∪ S) := by
    ext b
    simp
  have h2 : Subtype.val '' ((Subtype.val : ↥B → V) ⁻¹' (e ∪ S)) = e := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_union, Subtype.exists]
    refine ⟨fun ⟨_, hxB, hx, rfl⟩ ↦ hx.elim id fun hxS ↦ ?_,
      fun hxe ↦ ⟨x, heB hxe, Or.inl hxe, rfl⟩⟩
    exact (Set.disjoint_left.mp hdisj hxB hxS).elim
  simp only [fromFinBase, toFinBase, h1, h2]

private lemma toFinBase_fromFinBase {B S : Set V} {m : ℕ} (eB : ↥B ≃ Fin m)
    (hdisj : Disjoint B S) (f : Set (Fin m)) :
    toFinBase eB (fromFinBase eB S f) = f := by
  ext a
  simp only [toFinBase, fromFinBase, Set.mem_image, Set.mem_preimage, Set.mem_union,
    Subtype.exists]
  constructor
  · rintro ⟨b, hxB, (⟨y, hyB, ⟨c, hcf, hcy⟩, hyb⟩ | hbS), hba⟩
    · have hby : (⟨b, hxB⟩ : ↥B) = ⟨y, hyB⟩ := Subtype.ext hyb.symm
      have hca : c = a := by
        rw [← hba, hby, ← hcy, eB.apply_symm_apply]
      exact hca ▸ hcf
    · exact (Set.disjoint_left.mp hdisj hxB hbS).elim
  · intro haf
    refine ⟨eB.symm a, (eB.symm a).2, Or.inl ⟨eB.symm a, (eB.symm a).2, ?_, rfl⟩, ?_⟩
    · exact ⟨a, haf, rfl⟩
    · exact eB.apply_symm_apply a

private lemma disjoint_toFinBase_of_inter_encard_le {B S : Set V} {n m s : ℕ}
    (eB : ↥B ≃ Fin m) (hS : S.Finite) (hdisj : Disjoint B S) (hScard : S.ncard = s)
    {e₁' e₂' : Set V} (he₁' : e₁' ∈ E(fullShiftHypergraph B S n))
    (he₂' : e₂' ∈ E(fullShiftHypergraph B S n)) (hle : (e₁' ∩ e₂').encard ≤ (s : ℕ∞)) :
    Disjoint (toFinBase eB e₁') (toFinBase eB e₂') := by
  obtain ⟨e₁, he₁B, he₁fin, -, rfl⟩ := mem_fullShiftHypergraph_edgeSet_iff.mp he₁'
  obtain ⟨e₂, he₂B, -, -, rfl⟩ := mem_fullShiftHypergraph_edgeSet_iff.mp he₂'
  have hde := (fullShift_inter_encard_le_iff hS hdisj hScard he₁B he₁fin).mp hle
  rw [Set.disjoint_left]
  rintro a ⟨b₁, hb₁, hba₁⟩ ⟨b₂, hb₂, hba₂⟩
  have hbe : b₁ = b₂ := eB.injective (hba₁.trans hba₂.symm)
  have hb₁_mem : (b₁ : V) ∈ e₁ :=
    hb₁.elim id fun hbS ↦ (Set.disjoint_left.mp hdisj b₁.2 hbS).elim
  have hb₂_mem : (b₁ : V) ∈ e₂ :=
    (hbe ▸ hb₂).elim id fun hbS ↦ (Set.disjoint_left.mp hdisj b₁.2 hbS).elim
  exact Set.disjoint_left.mp hde hb₁_mem hb₂_mem

private lemma inter_encard_fromFinBase_le_of_disjoint {B S : Set V} {m s : ℕ}
    (eB : ↥B ≃ Fin m) (hS : S.Finite) (hdisj : Disjoint B S) (hScard : S.ncard = s)
    {f₁ f₂ : Set (Fin m)} (hf₁fin : f₁.Finite) (hfd : Disjoint f₁ f₂) :
    (fromFinBase eB S f₁ ∩ fromFinBase eB S f₂).encard ≤ (s : ℕ∞) := by
  let e₁ := Subtype.val '' (eB.symm '' f₁)
  let e₂ := Subtype.val '' (eB.symm '' f₂)
  have he₁B : e₁ ⊆ B := fun _ ⟨b, _, hb⟩ ↦ hb ▸ b.2
  have he₁fin : e₁.Finite := (hf₁fin.image eB.symm).image Subtype.val
  have hde : Disjoint e₁ e₂ := by
    rw [Set.disjoint_left]
    rintro x ⟨b₁, ⟨a₁, ha₁, hba₁⟩, hbx₁⟩ ⟨b₂, ⟨a₂, ha₂, hba₂⟩, hbx₂⟩
    have hb_eq : b₁ = b₂ := Subtype.ext (hbx₁.trans hbx₂.symm)
    have ha_eq : a₁ = a₂ := eB.symm.injective (hba₁.trans (hb_eq ▸ hba₂.symm))
    exact Set.disjoint_left.mp hfd ha₁ (ha_eq ▸ ha₂)
  exact (fullShift_inter_encard_le_iff hS hdisj hScard he₁B he₁fin).mpr hde

/-- Chromatic number of `KG^2(fullShiftHypergraph B S n, s)`: when `B` and `S` are disjoint
finite vertex sets with `B.ncard = 2 * n + k`, `S.ncard = s`, and `1 ≤ n`,
`χ(KG^2(fullShiftHypergraph B S n, s)) = k + 2`. -/
theorem chromaticNumber_genKneser_fullShiftHypergraph {B S : Set V} {n k s : ℕ}
    (hB : B.Finite) (hS : S.Finite) (hdisj : Disjoint B S)
    (hBcard : B.ncard = 2 * n + k) (hScard : S.ncard = s) (hn : 1 ≤ n) :
    ((fullShiftHypergraph B S n).genKneserHypergraph 2 s).chromaticNumber =
      ((k + 2 : ℕ) : ℕ∞) := by
  let eB : ↥B ≃ Fin (2 * n + k) := baseEquivFin hB hBcard
  let H₁ := (fullShiftHypergraph B S n).genKneserHypergraph 2 s
  let K := completeUniform (Fin (2 * n + k)) n
  let H₂ := K.genKneserHypergraph 2 0
  let φ : V(H₁) ≃ V(H₂) :=
    { toFun := fun v ↦ ⟨toFinBase eB v.1, by
        simpa [H₂, K] using toFinBase_mem_completeUniform eB hdisj (by simpa [H₁] using v.2)⟩
      invFun := fun w ↦ ⟨fromFinBase eB S w.1, by
        simpa [H₁] using fromFinBase_mem_fullShift eB (by simpa [H₂, K] using w.2)⟩
      left_inv := fun v ↦ Subtype.ext (fromFinBase_toFinBase eB hdisj (by simpa [H₁] using v.2))
      right_inv := fun w ↦ Subtype.ext (toFinBase_fromFinBase eB hdisj w.1) }
  have hiso : H₁.chromaticNumber = H₂.chromaticNumber := by
    refine chromaticNumber_eq_of_vertexEquiv φ ?_ ?_
    · intro F₁ hF₁
      obtain ⟨hF₁sub, hF₁fin, hF₁card, hF₁pair⟩ := mem_genKneserHypergraph_edgeSet_iff.mp hF₁
      refine ⟨toFinBase eB '' F₁, ?_, ?_⟩
      · rw [mem_genKneserHypergraph_edgeSet_iff]
        have hinj : Set.InjOn (toFinBase eB) F₁ := fun x hx y hy hxy ↦ by
          have hx' := fromFinBase_toFinBase eB hdisj (hF₁sub hx)
          have hy' := fromFinBase_toFinBase eB hdisj (hF₁sub hy)
          rw [← hx', ← hy', hxy]
        refine ⟨?_, hF₁fin.image _, (hinj.ncard_image).trans hF₁card, ?_⟩
        · rintro _ ⟨e', he', rfl⟩
          exact toFinBase_mem_completeUniform eB hdisj (hF₁sub he')
        · rintro _ ⟨e₁', he₁', rfl⟩ _ ⟨e₂', he₂', rfl⟩ hne
          have hene : e₁' ≠ e₂' := fun h ↦ hne (congrArg (toFinBase eB) h)
          have hdj := disjoint_toFinBase_of_inter_encard_le eB hS hdisj hScard
            (hF₁sub he₁') (hF₁sub he₂') (hF₁pair he₁' he₂' hene)
          simp [Set.disjoint_iff_inter_eq_empty.mp hdj]
      · rintro y ⟨e', he', hy⟩
        exact ⟨⟨e', by simpa [H₁] using hF₁sub he'⟩, he', Subtype.ext hy⟩
    · intro F₂ hF₂
      obtain ⟨hF₂sub, hF₂fin, hF₂card, hF₂pair⟩ := mem_genKneserHypergraph_edgeSet_iff.mp hF₂
      refine ⟨fromFinBase eB S '' F₂, ?_, ?_⟩
      · rw [mem_genKneserHypergraph_edgeSet_iff]
        have hinj : Set.InjOn (fromFinBase eB S) F₂ := fun f₁ _ f₂ _ hfg ↦ by
          have hf₁ := toFinBase_fromFinBase eB hdisj f₁
          have hf₂ := toFinBase_fromFinBase eB hdisj f₂
          rw [← hf₁, ← hf₂, hfg]
        refine ⟨?_, hF₂fin.image _, (hinj.ncard_image).trans hF₂card, ?_⟩
        · rintro _ ⟨f, hf, rfl⟩
          exact fromFinBase_mem_fullShift eB (hF₂sub hf)
        · rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ hne
          have hfne : f₁ ≠ f₂ := fun h ↦ hne (congrArg (fromFinBase eB S) h)
          have hf₁fin : f₁.Finite := (mem_completeUniform_edgeSet_iff.mp (hF₂sub hf₁)).1
          have hdj : Disjoint f₁ f₂ := by
            have h0 := hF₂pair hf₁ hf₂ hfne
            simp only [Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero] at h0
            exact Set.disjoint_iff_inter_eq_empty.mpr h0
          exact inter_encard_fromFinBase_le_of_disjoint eB hS hdisj hScard hf₁fin hdj
      · rintro x ⟨f, hf, hx⟩
        exact ⟨⟨f, by simpa [H₂, K] using hF₂sub hf⟩, hf, Subtype.ext hx⟩
  have hn_bound : 2 * (n - 1) + 1 ≤ Fintype.card (Fin (2 * n + k)) := by
    rw [Fintype.card_fin]
    omega
  have hafl := chromaticNumber_kneserHypergraph_completeUniform
    (V := Fin (2 * n + k)) (r := 2) (k := n) (by decide) hn hn_bound
  have hcard_eq : Fintype.card (Fin (2 * n + k)) - 2 * (n - 1) = k + 2 := by
    rw [Fintype.card_fin]
    omega
  have hceil_eq :
      ⌈((Fintype.card (Fin (2 * n + k)) - 2 * (n - 1) : ℕ) : ℚ) /
          (((2 : ℕ) : ℚ) - 1)⌉₊ = k + 2 := by
    rw [hcard_eq]
    have hdiv : ((k + 2 : ℕ) : ℚ) / (((2 : ℕ) : ℚ) - 1) = ((k + 2 : ℕ) : ℚ) := by ring
    rw [hdiv, Nat.ceil_natCast]
  rw [hiso]
  change H₂.chromaticNumber = ((k + 2 : ℕ) : ℕ∞)
  rw [show H₂ = K.kneserHypergraph 2 from genKneserHypergraph_zero K 2, hafl, hceil_eq]

/-- Natural-number chromatic number of `KG^2(fullShiftHypergraph B S n, s)`. -/
theorem chromaticNum_genKneser_fullShiftHypergraph {B S : Set V} {n k s : ℕ}
    (hB : B.Finite) (hS : S.Finite) (hdisj : Disjoint B S)
    (hBcard : B.ncard = 2 * n + k) (hScard : S.ncard = s) (hn : 1 ≤ n) :
    ((fullShiftHypergraph B S n).genKneserHypergraph 2 s).chromaticNum = k + 2 := by
  have hVfin : V(fullShiftHypergraph B S n).Finite := by
    rw [fullShiftHypergraph_vertexSet]
    exact hB.union hS
  have hEfin : E(fullShiftHypergraph B S n).Finite :=
    (fullShiftHypergraph B S n).finite_edgeSet_of_finite_vertexSet hVfin
  rw [← Nat.cast_inj (R := ℕ∞), cast_chromaticNum_genKneserHypergraph (by decide) s hEfin]
  exact chromaticNumber_genKneser_fullShiftHypergraph hB hS hdisj hBcard hScard hn

end FullShiftChromatic

/-! ### 3. Exact Equitable `s`-th `2`-Colorability Defect -/

section FullShiftDefect

variable {V : Type*}

/-- Upper bound `ecd^2(fullShiftHypergraph B S n, s) ≤ k + 2 + s` via an explicit balanced
partition of `(B ∪ S) \ Y₀` into two `(n - 1)`-element subsets of `B`. -/
theorem genEquitableColorabilityDefect_fullShiftHypergraph_le {B S : Set V} {n k s : ℕ}
    (hB : B.Finite) (hS : S.Finite) (hdisj : Disjoint B S)
    (hBcard : B.ncard = 2 * n + k) (hScard : S.ncard = s) (hn : 1 ≤ n) :
    (fullShiftHypergraph B S n).genEquitableColorabilityDefect 2 s ≤ k + 2 + s := by
  have hn1_le_B : n - 1 ≤ B.ncard := by omega
  obtain ⟨Y₁, hY₁B, hY₁fin, hY₁card⟩ := exists_subset_ncard_eq hB hn1_le_B
  have hdiff1_card : (B \ Y₁).ncard = 2 * n + k - (n - 1) := by
    rw [Set.ncard_sdiff' hY₁B hB, hBcard, hY₁card]
  have hn1_le_diff1 : n - 1 ≤ (B \ Y₁).ncard := by omega
  obtain ⟨Y₂, hY₂sub, hY₂fin, hY₂card⟩ := exists_subset_ncard_eq hB.sdiff hn1_le_diff1
  have hY₂B : Y₂ ⊆ B := hY₂sub.trans Set.sdiff_subset
  have hdisj12 : Disjoint Y₁ Y₂ :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ (hY₂sub hx₂).2 hx₁
  let Y₀ : Set V := (B \ (Y₁ ∪ Y₂)) ∪ S
  have hY₀_sub : Y₀ ⊆ V(fullShiftHypergraph B S n) := by
    rw [fullShiftHypergraph_vertexSet]
    exact Set.union_subset_union_left S Set.sdiff_subset
  have hdisj_rem_S : Disjoint (B \ (Y₁ ∪ Y₂)) S :=
    hdisj.mono_left Set.sdiff_subset
  have hU_card : (Y₁ ∪ Y₂).ncard = (n - 1) + (n - 1) := by
    rw [Set.ncard_union_eq hdisj12 hY₁fin hY₂fin, hY₁card, hY₂card]
  have hY₀_card : Y₀.ncard = k + 2 + s := by
    rw [Set.ncard_union_eq hdisj_rem_S hB.sdiff hS,
      Set.ncard_sdiff' (Set.union_subset hY₁B hY₂B) hB, hBcard, hU_card, hScard]
    omega
  let Y : Fin 2 → Set V := fun i ↦ if i = 0 then Y₁ else Y₂
  have hY_disj : Pairwise (Disjoint on Y) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp [Function.onFun, Y, hdisj12]
    · simp [Function.onFun, Y, hdisj12.symm]
    · exact (hij rfl).elim
  have hY_union : (⋃ i : Fin 2, Y i) = V(fullShiftHypergraph B S n) \ Y₀ := by
    ext x
    simp only [Set.mem_iUnion, fullShiftHypergraph_vertexSet, Set.mem_sdiff, Set.mem_union,
      Fin.exists_fin_two, Y, Fin.isValue, ↓reduceIte, one_ne_zero, Y₀]
    constructor
    · rintro (hx₁ | hx₂)
      · have hxB : x ∈ B := hY₁B hx₁
        exact ⟨Or.inl hxB, fun h ↦ h.elim (fun hx ↦ hx.2 (Or.inl hx₁))
          (fun hxS ↦ Set.disjoint_left.mp hdisj hxB hxS)⟩
      · have hxB : x ∈ B := hY₂B hx₂
        exact ⟨Or.inl hxB, fun h ↦ h.elim (fun hx ↦ hx.2 (Or.inr hx₂))
          (fun hxS ↦ Set.disjoint_left.mp hdisj hxB hxS)⟩
    · rintro ⟨hxB | hxS, hnot⟩
      · by_cases hmem : x ∈ Y₁ ∨ x ∈ Y₂
        · exact hmem
        · exact (hnot (Or.inl ⟨hxB, hmem⟩)).elim
      · exact (hnot (Or.inr hxS)).elim
  have hY_encard : ∀ i : Fin 2, (Y i).encard = ((n - 1 : ℕ) : ℕ∞) := fun i ↦ by
    fin_cases i
    · simp [Y, ← hY₁fin.cast_ncard_eq, hY₁card]
    · simp [Y, ← hY₂fin.cast_ncard_eq, hY₂card]
  have hY_bal : ∀ i j : Fin 2, (Y i).encard ≤ (Y j).encard + 1 := fun i j ↦ by
    rw [hY_encard i, hY_encard j]
    exact le_self_add
  have hu := fullShiftHypergraph_isUniform (n := n) hS hdisj hScard
  have hY_no : ∀ e' ∈ E(fullShiftHypergraph B S n), ∀ i : Fin 2,
      ¬ e'.AlmostSubset s (Y i) := by
    intro e' he' i hsub
    have he'fin : e'.Finite := hu.finite_of_mem he'
    have he'card : e'.ncard = n + s := hu.ncard_eq he'
    have hYfin : (Y i).Finite := by
      fin_cases i
      · exact hY₁fin
      · exact hY₂fin
    have hYcard : (Y i).ncard = n - 1 := by
      fin_cases i
      · exact hY₁card
      · exact hY₂card
    have hdiff_le : (e' \ Y i).ncard ≤ s :=
      (Set.almostSubset_iff_ncard he'fin).mp hsub
    have hinter_le : (e' ∩ Y i).ncard ≤ n - 1 :=
      (Set.ncard_le_ncard Set.inter_subset_right hYfin).trans_eq hYcard
    have hdiff_eq : e' \ Y i = e' \ (e' ∩ Y i) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    have hdiff_ncard : (e' \ Y i).ncard = e'.ncard - (e' ∩ Y i).ncard := by
      rw [hdiff_eq, Set.ncard_sdiff' Set.inter_subset_left he'fin]
    omega
  have hwt : (fullShiftHypergraph B S n).GenEquitablyColorableAfter 2 s Y₀ :=
    genEquitablyColorableAfter_iff.mpr ⟨Y, hY_disj, hY_union, hY_bal, hY_no⟩
  exact hY₀_card ▸ genEquitableColorabilityDefect_le_ncard hY₀_sub hwt

/-- Lower bound `k + 2 + s ≤ ecd^2(fullShiftHypergraph B S n, s)`. Any equitable partition
removing fewer than `k + 2 + s` vertices leaves a color class of size at least `n`, allowing
construction of an `s`-almost-monochromatic hyperedge. -/
theorem le_genEquitableColorabilityDefect_fullShiftHypergraph {B S : Set V} {n k s : ℕ}
    (hB : B.Finite) (hS : S.Finite) (hdisj : Disjoint B S)
    (hBcard : B.ncard = 2 * n + k) (hScard : S.ncard = s) (hn : 1 ≤ n) :
    k + 2 + s ≤ (fullShiftHypergraph B S n).genEquitableColorabilityDefect 2 s := by
  have hgt := fullShiftHypergraph_hasEdgeEncardGt (n := n) hS hdisj hScard hn
  refine le_genEquitableColorabilityDefect hgt ?_
  intro X₀ hX₀sub hX₀
  by_contra! hlt
  obtain ⟨X, hXdisj, hXunion, -, hXno⟩ := genEquitablyColorableAfter_iff.mp hX₀
  have hVfin : V(fullShiftHypergraph B S n).Finite := by
    rw [fullShiftHypergraph_vertexSet]
    exact hB.union hS
  have hVcard : V(fullShiftHypergraph B S n).ncard = 2 * n + k + s :=
    fullShiftHypergraph_order hB hS hdisj hBcard hScard
  have hX_sub_V : ∀ i : Fin 2, X i ⊆ V(fullShiftHypergraph B S n) \ X₀ := fun i x hx ↦ by
    rw [← hXunion]
    exact Set.mem_iUnion.mpr ⟨i, hx⟩
  have hXfin : ∀ i : Fin 2, (X i).Finite := fun i ↦
    hVfin.sdiff.subset (hX_sub_V i)
  have hrem_union : V(fullShiftHypergraph B S n) \ X₀ = X 0 ∪ X 1 := by
    rw [← hXunion]
    ext x
    simp [Fin.exists_fin_two]
  have hdisj01 : Disjoint (X 0) (X 1) := hXdisj (by decide : (0 : Fin 2) ≠ 1)
  have hsum_X : (X 0).ncard + (X 1).ncard = V(fullShiftHypergraph B S n).ncard - X₀.ncard := by
    rw [← Set.ncard_union_eq hdisj01 (hXfin 0) (hXfin 1), ← hrem_union,
      Set.ncard_sdiff' hX₀sub hVfin]
  let i_big : Fin 2 := if (X 1).ncard ≤ (X 0).ncard then 0 else 1
  have hn_le_big : n ≤ (X i_big).ncard := by
    dsimp only [i_big]
    split_ifs <;> omega
  obtain ⟨X₁', hX₁'_sub, hX₁'fin, hX₁'card⟩ := exists_subset_ncard_eq (hXfin i_big) hn_le_big
  have hX₁'_V : X₁' ⊆ B ∪ S := by
    have hsub := hX₁'_sub.trans ((hX_sub_V i_big).trans Set.sdiff_subset)
    simpa [fullShiftHypergraph_vertexSet] using hsub
  let A : Set V := X₁' ∩ B
  let C₀ : Set V := X₁' ∩ S
  have hAfin : A.Finite := hX₁'fin.inter_of_left B
  have hC₀fin : C₀.Finite := hX₁'fin.inter_of_left S
  have hAC₀_disj : Disjoint A C₀ :=
    hdisj.mono Set.inter_subset_right Set.inter_subset_right
  have hAC₀_union : A ∪ C₀ = X₁' := by
    ext x
    simp only [A, C₀, Set.mem_union, Set.mem_inter_iff]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hx ↦ (hX₁'_V hx).elim (fun hB ↦ Or.inl ⟨hx, hB⟩) (fun hS ↦ Or.inr ⟨hx, hS⟩)⟩
  have hAC₀_card : A.ncard + C₀.ncard = n := by
    rw [← Set.ncard_union_eq hAC₀_disj hAfin hC₀fin, hAC₀_union, hX₁'card]
  have hC₀_le_s : C₀.ncard ≤ s :=
    (Set.ncard_le_ncard Set.inter_subset_right hS).trans_eq hScard
  have hB_diff_eq : B \ X₁' = B \ A := by
    ext x
    simp only [A, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hA_sub_B : A ⊆ B := Set.inter_subset_right
  have hBdiff_card : (B \ X₁').ncard = 2 * n + k - A.ncard := by
    rw [hB_diff_eq, Set.ncard_sdiff' hA_sub_B hB, hBcard]
  have hnA_le : n - A.ncard ≤ (B \ X₁').ncard := by omega
  obtain ⟨D, hD_sub, hDfin, hDcard⟩ := exists_subset_ncard_eq hB.sdiff hnA_le
  have hD_B : D ⊆ B := hD_sub.trans Set.sdiff_subset
  have hAD_disj : Disjoint A D :=
    Set.disjoint_left.mpr fun x hxA hxD ↦ (hD_sub hxD).2 hxA.1
  have hAD_card : (A ∪ D).ncard = n := by
    rw [Set.ncard_union_eq hAD_disj hAfin hDfin, hDcard]
    omega
  let e : Set V := (A ∪ D) ∪ S
  have he_mem : e ∈ E(fullShiftHypergraph B S n) :=
    mem_fullShiftHypergraph_edgeSet_iff.mpr
      ⟨A ∪ D, Set.union_subset hA_sub_B hD_B, hAfin.union hDfin, hAD_card, rfl⟩
  have hefin : e.Finite := (hAfin.union hDfin).union hS
  have he_diff_eq : e \ X₁' = D ∪ (S \ X₁') := by
    ext x
    simp only [e, Set.mem_sdiff, Set.mem_union]
    constructor
    · rintro ⟨(hxA | hxD) | hxS, hxX₁⟩
      · exact (hxX₁ hxA.1).elim
      · exact Or.inl hxD
      · exact Or.inr ⟨hxS, hxX₁⟩
    · rintro (hxD | ⟨hxS, hxX₁⟩)
      · exact ⟨Or.inl (Or.inr hxD), (hD_sub hxD).2⟩
      · exact ⟨Or.inr hxS, hxX₁⟩
  have hD_SX_disj : Disjoint D (S \ X₁') :=
    hdisj.mono hD_B Set.sdiff_subset
  have hS_diff_eq : S \ X₁' = S \ C₀ := by
    ext x
    simp only [C₀, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hSC₀_card : (S \ C₀).ncard = s - C₀.ncard := by
    rw [Set.ncard_sdiff' Set.inter_subset_right hS, hScard]
  have he_diff_X₁_card : (e \ X₁').ncard = s := by
    rw [he_diff_eq, Set.ncard_union_eq hD_SX_disj hDfin hS.sdiff, hDcard,
      hS_diff_eq, hSC₀_card]
    omega
  have he_diff_big_le : (e \ X i_big).ncard ≤ s := by
    have hsub : e \ X i_big ⊆ e \ X₁' := Set.sdiff_subset_sdiff_right hX₁'_sub
    exact (Set.ncard_le_ncard hsub hefin.sdiff).trans_eq he_diff_X₁_card
  exact hXno e he_mem i_big ((Set.almostSubset_iff_ncard hefin).mpr he_diff_big_le)

/-- Exact equitable `s`-th `2`-colorability defect of `fullShiftHypergraph B S n`:
`ecd^2(fullShiftHypergraph B S n, s) = k + 2 + s`. -/
theorem genEquitableColorabilityDefect_fullShiftHypergraph {B S : Set V} {n k s : ℕ}
    (hB : B.Finite) (hS : S.Finite) (hdisj : Disjoint B S)
    (hBcard : B.ncard = 2 * n + k) (hScard : S.ncard = s) (hn : 1 ≤ n) :
    (fullShiftHypergraph B S n).genEquitableColorabilityDefect 2 s = k + 2 + s :=
  le_antisymm
    (genEquitableColorabilityDefect_fullShiftHypergraph_le hB hS hdisj hBcard hScard hn)
    (le_genEquitableColorabilityDefect_fullShiftHypergraph hB hS hdisj hBcard hScard hn)

end FullShiftDefect

/-! ### 4. Instantiation on `ℕ` and Refutation of the Full-`s` Bound -/

section Counterexample

/-- Explicit full-shift hypergraph on `ℕ` with base `[1, 2 * n + (l - 2)]` and core
`[2 * n + (l - 2) + 1, 2 * n + (l - 2) + s]`. -/
def fullShiftExample (n l s : ℕ) : Hypergraph ℕ :=
  fullShiftHypergraph (Finset.Icc 1 (2 * n + (l - 2)) : Set ℕ)
    (Finset.Icc (2 * n + (l - 2) + 1) (2 * n + (l - 2) + s) : Set ℕ) n

/-- Definitional characterization of `fullShiftExample`. -/
lemma fullShiftExample_def (n l s : ℕ) :
    fullShiftExample n l s =
      fullShiftHypergraph (Finset.Icc 1 (2 * n + (l - 2)) : Set ℕ)
        (Finset.Icc (2 * n + (l - 2) + 1) (2 * n + (l - 2) + s) : Set ℕ) n := by
  rfl

private lemma fullShiftExample_base_card (n k : ℕ) :
    ((Finset.Icc 1 (2 * n + k) : Finset ℕ) : Set ℕ).ncard = 2 * n + k := by
  rw [Set.ncard_coe_finset, Nat.card_Icc]
  omega

private lemma fullShiftExample_core_card (m s : ℕ) :
    ((Finset.Icc (m + 1) (m + s) : Finset ℕ) : Set ℕ).ncard = s := by
  rw [Set.ncard_coe_finset, Nat.card_Icc]
  omega

private lemma fullShiftExample_disjoint (m s : ℕ) :
    Disjoint ((Finset.Icc 1 m : Finset ℕ) : Set ℕ)
      ((Finset.Icc (m + 1) (m + s) : Finset ℕ) : Set ℕ) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [Finset.mem_coe, Finset.mem_Icc] at hx₁ hx₂
  omega

/-- Parametric full-shift realization for arbitrary `1 ≤ n`, `2 ≤ l`, and `s : ℕ`:
`fullShiftExample n l s` is a finite hypergraph on `ℕ` with all hyperedges of extended cardinality
greater than `s`, `χ(KG^2(F, s)) = l`, and `ecd^2(F, s) = l + s`. -/
theorem theorem_two_full_shift_parametric {n l : ℕ} (hn : 1 ≤ n) (hl : 2 ≤ l) (s : ℕ) :
    V(fullShiftExample n l s).Finite ∧
      (fullShiftExample n l s).HasEdgeEncardGt s ∧
      ((fullShiftExample n l s).genKneserHypergraph 2 s).chromaticNumber = (l : ℕ∞) ∧
      ((fullShiftExample n l s).genKneserHypergraph 2 s).chromaticNum = l ∧
      (fullShiftExample n l s).genEquitableColorabilityDefect 2 s = l + s := by
  let k := l - 2
  have hk_add : k + 2 = l := by omega
  let B : Set ℕ := (Finset.Icc 1 (2 * n + k) : Set ℕ)
  let S : Set ℕ := (Finset.Icc (2 * n + k + 1) (2 * n + k + s) : Set ℕ)
  have hB : B.Finite := Finset.finite_toSet _
  have hS : S.Finite := Finset.finite_toSet _
  have hdisj : Disjoint B S := fullShiftExample_disjoint (2 * n + k) s
  have hBcard : B.ncard = 2 * n + k := fullShiftExample_base_card n k
  have hScard : S.ncard = s := fullShiftExample_core_card (2 * n + k) s
  have hF : fullShiftExample n l s = fullShiftHypergraph B S n := fullShiftExample_def n l s
  rw [hF]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [fullShiftHypergraph_vertexSet]
    exact hB.union hS
  · exact fullShiftHypergraph_hasEdgeEncardGt hS hdisj hScard hn
  · rw [chromaticNumber_genKneser_fullShiftHypergraph hB hS hdisj hBcard hScard hn, hk_add]
  · rw [chromaticNum_genKneser_fullShiftHypergraph hB hS hdisj hBcard hScard hn, hk_add]
  · rw [genEquitableColorabilityDefect_fullShiftHypergraph hB hS hdisj hBcard hScard hn, hk_add]

/-- Existence of a finite hypergraph `F` on `ℕ` for every `l ≥ 2` and `s : ℕ` satisfying
`χ(KG^2(F, s)) = l` and `ecd^2(F, s) = l + s`. -/
theorem theorem_two_full_shift {l : ℕ} (hl : 2 ≤ l) (s : ℕ) :
    ∃ F : Hypergraph ℕ,
      V(F).Finite ∧ F.HasEdgeEncardGt s ∧
        (F.genKneserHypergraph 2 s).chromaticNumber = (l : ℕ∞) ∧
        (F.genKneserHypergraph 2 s).chromaticNum = l ∧
        F.genEquitableColorabilityDefect 2 s = l + s :=
  ⟨fullShiftExample 1 l s, theorem_two_full_shift_parametric (by decide) hl s⟩

/-- Simplification of the ceiling ratio `⌈ecd^2(H, s) / (2 - 1)⌉₊` at `r = 2`. -/
theorem ceil_genEquitableColorabilityDefect_two {V : Type*} (H : Hypergraph V) (s : ℕ) :
    ⌈(H.genEquitableColorabilityDefect 2 s : ℚ) / ((2 : ℚ) - 1)⌉₊ =
      H.genEquitableColorabilityDefect 2 s := by
  have hdiv : (H.genEquitableColorabilityDefect 2 s : ℚ) / ((2 : ℚ) - 1) =
      (H.genEquitableColorabilityDefect 2 s : ℚ) := by ring
  rw [hdiv, Nat.ceil_natCast]

/-- For every `l ≥ 2` and positive `s ≥ 1`, there exists a finite hypergraph `F` on `ℕ` with
`χ(KG^2(F, s)) = l`, `ecd^2(F, s) = l + s`, and strict violation
`χ(KG^2(F, s)) < ⌈ecd^2(F, s) / (2 - 1)⌉₊`. -/
theorem theorem_two_strict_inequality {l s : ℕ} (hl : 2 ≤ l) (hs : 1 ≤ s) :
    ∃ F : Hypergraph ℕ,
      V(F).Finite ∧ F.HasEdgeEncardGt s ∧
        (F.genKneserHypergraph 2 s).chromaticNumber = (l : ℕ∞) ∧
        (F.genKneserHypergraph 2 s).chromaticNum = l ∧
        F.genEquitableColorabilityDefect 2 s = l + s ∧
        (F.genKneserHypergraph 2 s).chromaticNumber <
          (⌈(F.genEquitableColorabilityDefect 2 s : ℚ) / ((2 : ℚ) - 1)⌉₊ : ℕ∞) := by
  obtain ⟨F, hV, hgt, hchi, hchiNum, hecd⟩ := theorem_two_full_shift hl s
  refine ⟨F, hV, hgt, hchi, hchiNum, hecd, ?_⟩
  rw [ceil_genEquitableColorabilityDefect_two, hchi, hecd, Nat.cast_lt]
  omega

/-- Refutation of the full-`s` equitable colorability defect inequality: it is false that
`⌈ecd^r(H, s) / (r - 1)⌉₊ ≤ χ(KG^r(H, s))` holds for all finite hypergraphs `H` with `r ≥ 2`
and edge sizes strictly greater than `s`. -/
theorem disprove_azarpendar_jafari_with_full_s :
    ¬ ∀ (H : Hypergraph ℕ) {r s : ℕ}, V(H).Finite → 2 ≤ r → H.HasEdgeEncardGt s →
      (⌈(H.genEquitableColorabilityDefect r s : ℚ) / ((r : ℚ) - 1)⌉₊ : ℕ∞) ≤
        (H.genKneserHypergraph r s).chromaticNumber := by
  intro hall
  obtain ⟨F, hV, hgt, -, -, -, hlt⟩ :=
    theorem_two_strict_inequality (l := 2) (s := 1) (by decide) (by decide)
  exact (not_le_of_gt hlt) (hall F hV (by decide) hgt)

/-- Every `fullShiftExample n l s` is `(n + s)`-uniform. -/
theorem fullShiftExample_isUniform (n l s : ℕ) :
    (fullShiftExample n l s).IsUniform (n + s) := by
  let m := 2 * n + (l - 2)
  let B : Set ℕ := (Finset.Icc 1 m : Set ℕ)
  let S : Set ℕ := (Finset.Icc (m + 1) (m + s) : Set ℕ)
  have hS : S.Finite := Finset.finite_toSet _
  have hdisj : Disjoint B S := fullShiftExample_disjoint m s
  have hScard : S.ncard = s := fullShiftExample_core_card m s
  have hF : fullShiftExample n l s = fullShiftHypergraph B S n := fullShiftExample_def n l s
  rw [hF]
  exact fullShiftHypergraph_isUniform hS hdisj hScard

/-- Concrete non-degenerate intended-domain witness (`n = 2, l = 3, s = 2`): a `7`-vertex
`4`-uniform hypergraph on `ℕ` with `χ(KG^2(F, 2)) = 3` and `ecd^2(F, 2) = 5`. -/
theorem fullShiftExample_two_three_two_witness :
    V(fullShiftExample 2 3 2).Finite ∧
      (fullShiftExample 2 3 2).IsUniform 4 ∧
      (fullShiftExample 2 3 2).HasEdgeEncardGt 2 ∧
      ((fullShiftExample 2 3 2).genKneserHypergraph 2 2).chromaticNumber = 3 ∧
      (fullShiftExample 2 3 2).genEquitableColorabilityDefect 2 2 = 5 := by
  have hmain := theorem_two_full_shift_parametric (n := 2) (l := 3) (by decide) (by decide) 2
  have hu : (fullShiftExample 2 3 2).IsUniform 4 := fullShiftExample_isUniform 2 3 2
  have hchi : ((fullShiftExample 2 3 2).genKneserHypergraph 2 2).chromaticNumber = 3 :=
    hmain.2.2.1.trans (by norm_num)
  exact ⟨hmain.1, hu, hmain.2.1, hchi, hmain.2.2.2.2⟩

end Counterexample

end Papers.arxiv_2212_01358
