module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Dow, Klaas Pieter Hart, Jan van Mill,
   and Hans Vermeer, "Some realcompact spaces", arXiv:2211.16545,
   https://arxiv.org/abs/2211.16545. Original paper copyright (c) 2022-2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16545.PlankA
public import Papers.arxiv_2211_16545.PlankASubsets

import PaperLib.MeasureTheory.Constructions.BaireRealcompact

/-!
# The Quotient Plank: Union of Two Closed $C^*$-Embedded Copies of $\mathbb{N}$

This module formalizes the quotient plank obtained from $\mathbb{A} \times \{0, 1\}$ by identifying
$\langle t, 0 \rangle$ and $\langle t, 1 \rangle$ for every $t$ in the top line $T$ of the
realcompact plank $\mathbb{A}$, following the subsubsection *"The union of two closed
$C^*$-embedded copies of $\mathbb{N}$"* in Section 5 of Dow--Hart--van Mill--Vermeer, *Some
realcompact spaces* (`arXiv:2211.16545`), together with the corresponding discussion of Question
(2) and powers of $\mathbb{R}$ in Section 2.

In this quotient space `PlankADouble`, the two right-hand copies $R \times \{0\}$
(`plankADoubleRight false`) and $R \times \{1\}$ (`plankADoubleRight true`) are separated closed
$C^*$-embedded copies of $\mathbb{N}$ whose union is a closed copy of $\mathbb{N}$ that fails to be
$C^*$-embedded. Moreover, `PlankADouble` is a non-compact realcompact Tychonoff space satisfying
$|C(\mathrm{PlankADouble}, \mathbb{R})| = \mathfrak{c}$, yielding a closed copy of $\mathbb{N}$ in
$\mathbb{R}^{\mathfrak{c}}$ that is not $C^*$-embedded.

## Main declarations

- `Papers.arxiv_2211_16545.plankADoubleRel`, `Papers.arxiv_2211_16545.plankADoubleSetoid`,
  `Papers.arxiv_2211_16545.PlankADouble`, `Papers.arxiv_2211_16545.plankADoubleMk`,
  `Papers.arxiv_2211_16545.plankADoubleSheet`, `Papers.arxiv_2211_16545.plankADoubleFst`,
  `Papers.arxiv_2211_16545.plankADoubleRight`, `Papers.arxiv_2211_16545.plankADoubleTop`,
  `Papers.arxiv_2211_16545.plankADoubleSlice`: the quotient plank obtained from
  $\mathbb{A} \times \{0, 1\}$ by identifying $\langle t, 0 \rangle$ and $\langle t, 1 \rangle$
  along the top line $T$, its two right-hand copies $R \times \{0, 1\}$, its merged top line, and
  its clopen horizontal sheets.
- `Papers.arxiv_2211_16545.isClopen_plankADoubleSlice`,
  `Papers.arxiv_2211_16545.instT35SpacePlankADouble`,
  `Papers.arxiv_2211_16545.not_compactSpace_plankADouble`: clopenness of horizontal sheets,
  Tychonoff ($T_{3\frac{1}{2}}$) separation, and non-compactness of `PlankADouble`.
- `Papers.arxiv_2211_16545.isClosedCopyOfNat_plankADoubleRight`,
  `Papers.arxiv_2211_16545.disjoint_closure_plankADoubleRight`,
  `Papers.arxiv_2211_16545.isClosedCopyOfNat_plankADoubleRight_union`,
  `Papers.arxiv_2211_16545.isCStarEmbedded_plankADoubleRight`,
  `Papers.arxiv_2211_16545.not_isCStarEmbedded_plankADoubleRight_union`: the two separated closed
  $C^*$-embedded copies of $\mathbb{N}$ in `PlankADouble` whose union is a closed copy of
  $\mathbb{N}$ that is not $C^*$-embedded.
- `Papers.arxiv_2211_16545.plankADoubleTopPiece`,
  `Papers.arxiv_2211_16545.isRealcompactSpace_plankADouble`,
  `Papers.arxiv_2211_16545.exists_realcompact_two_isClosedCopyOfNat_isCStarEmbedded_not_union`:
  zero-set decomposition, realcompactness of `PlankADouble`, and negative answer to Question (2)
  within the class of realcompact spaces.
- `Papers.arxiv_2211_16545.mk_continuousMap_plankADouble_eq_continuum`,
  `Papers.arxiv_2211_16545.exists_closedCopyOfNat_not_isCStarEmbedded_in_eval_plankADouble`,
  `Papers.arxiv_2211_16545.exists_closedCopyOfNat_not_isCStarEmbedded_in_pi_real_continuum`:
  $|C(\mathrm{PlankADouble}, \mathbb{R})| = \mathfrak{c}$ and existence of a closed copy of
  $\mathbb{N}$ in $\mathbb{R}^{C(\mathrm{PlankADouble}, \mathbb{R})}$, $\mathbb{R}^{\mathfrak{c}}$,
  and `(ℝ → ℝ)` that is not $C^*$-embedded.

## Source correspondence

- `main.tex` (`\label{sec:context}`, and `\label{sec:another.plank}`, Section 5, subsubsection
  *"The union of
  two closed $C^*$-embedded copies of $\mathbb{N}$"*):
  - Quotient construction on $\mathbb{A} \times \{0, 1\}$ identifying $\langle t, 0 \rangle$ and
    $\langle t, 1 \rangle$ for $t \in T$: `plankADoubleRel`, `plankADoubleSetoid`, `PlankADouble`,
    `plankADoubleMk`, `plankADoubleRight`, `plankADoubleTop`, `plankADoubleSlice`,
    `isClopen_plankADoubleSlice`, `instT35SpacePlankADouble`, `not_compactSpace_plankADouble`.
  - $R \times \{0\}$ and $R \times \{1\}$ are separated closed $C^*$-embedded copies of
    $\mathbb{N}$ whose union is a closed copy of $\mathbb{N}$ that is not $C^*$-embedded:
    `isClosedCopyOfNat_plankADoubleRight`, `disjoint_closure_plankADoubleRight`,
    `isClosedCopyOfNat_plankADoubleRight_union`, `isCStarEmbedded_plankADoubleRight`,
    `not_isCStarEmbedded_plankADoubleRight_union`.
  - Realcompactness of the quotient plank and negative answer to Question (2) in realcompact
    spaces: `isRealcompactSpace_plankADouble`,
    `exists_realcompact_two_isClosedCopyOfNat_isCStarEmbedded_not_union`.
  - $|C(\text{quotient})| = \mathfrak{c}$ and a closed non-$C^*$-embedded copy of $\mathbb{N}$ in
    $\mathbb{R}^{\mathfrak{c}}$:
    `mk_continuousMap_plankADouble_eq_continuum`,
    `exists_closedCopyOfNat_not_isCStarEmbedded_in_eval_plankADouble`,
    `exists_closedCopyOfNat_not_isCStarEmbedded_in_pi_real_continuum`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_16545

open Filter Function Set Topology unitInterval TopologicalSpace
open scoped BoundedContinuousFunction Cardinal

/-! ### 1. The quotient plank `PlankADouble` and its Tychonoff topology -/

/-- Equivalence relation on `PlankA × Bool` identifying `(t, false)` and `(t, true)` for every
point `t ∈ plankATop` of the top line of `PlankA`. -/
@[expose] def plankADoubleRel (x y : PlankA × Bool) : Prop :=
  x = y ∨ (x.1 = y.1 ∧ x.1 ∈ plankATop)

theorem plankADoubleRel_def (x y : PlankA × Bool) :
    plankADoubleRel x y = (x = y ∨ (x.1 = y.1 ∧ x.1 ∈ plankATop)) := rfl

@[simp, grind =]
theorem plankADoubleRel_iff {x y : PlankA × Bool} :
    plankADoubleRel x y ↔ x = y ∨ (x.1 = y.1 ∧ x.1 ∈ plankATop) := Iff.rfl

/-- `plankADoubleRel` is an equivalence relation on `PlankA × Bool`. -/
theorem equivalence_plankADoubleRel : Equivalence plankADoubleRel where
  refl _ := Or.inl rfl
  symm := by
    rintro x y (h | ⟨h1, h2⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨h1.symm, h1 ▸ h2⟩
  trans := by
    rintro x y z (rfl | ⟨h1, h2⟩) (rfl | ⟨h3, h4⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h3, h4⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inr ⟨h1.trans h3, h2⟩

/-- Setoid on `PlankA × Bool` identifying `(t, false)` and `(t, true)` for every `t ∈ plankATop`. -/
@[expose] def plankADoubleSetoid : Setoid (PlankA × Bool) :=
  ⟨plankADoubleRel, equivalence_plankADoubleRel⟩

theorem plankADoubleSetoid_def :
    plankADoubleSetoid = ⟨plankADoubleRel, equivalence_plankADoubleRel⟩ := rfl

/-- The quotient plank obtained from `PlankA × Bool` by identifying `(t, false)` and `(t, true)`
for every `t ∈ plankATop`. -/
@[expose] def PlankADouble : Type := Quotient plankADoubleSetoid

/-- Quotient topology on `PlankADouble` induced from `PlankA × Bool`. -/
instance instTopologicalSpacePlankADouble : TopologicalSpace PlankADouble :=
  inferInstanceAs (TopologicalSpace (Quotient plankADoubleSetoid))

/-- Canonical quotient projection `PlankA × Bool → PlankADouble`. -/
@[expose] def plankADoubleMk (p : PlankA × Bool) : PlankADouble :=
  Quotient.mk plankADoubleSetoid p

theorem plankADoubleMk_def (p : PlankA × Bool) :
    plankADoubleMk p = Quotient.mk plankADoubleSetoid p := rfl

@[simp, grind =]
theorem plankADoubleMk_eq_iff {p q : PlankA × Bool} :
    plankADoubleMk p = plankADoubleMk q ↔ p = q ∨ (p.1 = q.1 ∧ p.1 ∈ plankATop) :=
  Quotient.eq (r := plankADoubleSetoid)

/-- `PlankADouble` is inhabited via `(default, false)`. -/
noncomputable instance instInhabitedPlankADouble : Inhabited PlankADouble :=
  ⟨plankADoubleMk (default, false)⟩

/-- Continuity of the quotient projection `plankADoubleMk`. -/
@[continuity, fun_prop]
theorem continuous_plankADoubleMk : Continuous plankADoubleMk :=
  continuous_quotient_mk'

/-- Surjectivity of `plankADoubleMk`. -/
theorem surjective_plankADoubleMk : Surjective plankADoubleMk :=
  fun z ↦ Quotient.inductionOn z fun p ↦ ⟨p, rfl⟩

/-- `plankADoubleMk : PlankA × Bool → PlankADouble` is a topological quotient map. -/
theorem isQuotientMap_plankADoubleMk : IsQuotientMap plankADoubleMk :=
  isQuotientMap_quot_mk

/-- Inclusion `PlankA → PlankADouble` of the `b`-th copy (`b : Bool`) of `PlankA`. -/
@[expose] def plankADoubleSheet (b : Bool) (p : PlankA) : PlankADouble :=
  plankADoubleMk (p, b)

theorem plankADoubleSheet_def (b : Bool) (p : PlankA) :
    plankADoubleSheet b p = plankADoubleMk (p, b) := rfl

/-- Continuity of the sheet inclusion `plankADoubleSheet b : PlankA → PlankADouble`. -/
@[continuity, fun_prop]
theorem continuous_plankADoubleSheet (b : Bool) : Continuous (plankADoubleSheet b) :=
  continuous_plankADoubleMk.comp (continuous_id.prodMk continuous_const)

/-- Canonical first-coordinate retraction `PlankADouble → PlankA` collapsing the two sheets onto
`PlankA`. -/
@[expose] def plankADoubleFst : PlankADouble → PlankA :=
  Quotient.lift (s := plankADoubleSetoid) Prod.fst
    (fun _ _ h ↦ h.elim (congrArg Prod.fst) And.left)

theorem plankADoubleFst_def :
    plankADoubleFst = Quotient.lift (s := plankADoubleSetoid) Prod.fst
      (fun _ _ h ↦ h.elim (congrArg Prod.fst) And.left) := rfl

@[simp, grind =]
theorem plankADoubleFst_mk (p : PlankA × Bool) :
    plankADoubleFst (plankADoubleMk p) = p.1 := rfl

@[simp, grind =]
theorem plankADoubleFst_sheet (b : Bool) (p : PlankA) :
    plankADoubleFst (plankADoubleSheet b p) = p := rfl

/-- Continuity of the retraction `plankADoubleFst : PlankADouble → PlankA`. -/
@[continuity, fun_prop]
theorem continuous_plankADoubleFst : Continuous plankADoubleFst :=
  isQuotientMap_plankADoubleMk.continuous_iff.mpr continuous_fst

/-- Each sheet inclusion `plankADoubleSheet b : PlankA → PlankADouble` is a closed topological
embedding. -/
theorem isClosedEmbedding_plankADoubleSheet (b : Bool) :
    IsClosedEmbedding (plankADoubleSheet b) := by
  have hcomp_id : plankADoubleFst ∘ plankADoubleSheet b = id := funext (plankADoubleFst_sheet b)
  have hemb : IsEmbedding (plankADoubleSheet b) :=
    IsEmbedding.of_comp (continuous_plankADoubleSheet b) continuous_plankADoubleFst
      (hcomp_id.symm ▸ IsEmbedding.id)
  refine ⟨hemb, ?_⟩
  rw [← isQuotientMap_plankADoubleMk.isClosed_preimage, ← isOpen_compl_iff]
  have heq : (plankADoubleMk ⁻¹' Set.range (plankADoubleSheet b))ᶜ =
      plankATopᶜ ×ˢ ({!b} : Set Bool) := by
    ext ⟨p, b'⟩
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_range, plankADoubleSheet_def,
      plankADoubleMk_eq_iff, Prod.mk.injEq, Set.mem_prod, Set.mem_singleton_iff]
    refine ⟨fun hnot ↦ ⟨?_, ?_⟩, ?_⟩
    · intro hpT
      exact hnot ⟨p, Or.inr ⟨rfl, hpT⟩⟩
    · by_cases hb : b' = !b
      · exact hb
      · exfalso
        have hbb : b = b' := by cases b <;> cases b' <;> simp_all
        exact hnot ⟨p, Or.inl ⟨rfl, hbb⟩⟩
    · rintro ⟨hp_not, rfl⟩ ⟨q, ⟨rfl, hb⟩ | ⟨rfl, hpT⟩⟩
      · cases b <;> simp at hb
      · exact hp_not hpT
  rw [heq]
  exact isClosed_plankATop.isOpen_compl.prod (isOpen_discrete _)

/-- The `b`-th right-hand copy $R \times \{b\}$ (`b : Bool`) inside `PlankADouble`. -/
@[expose] def plankADoubleRight (b : Bool) : Set PlankADouble :=
  Set.range (fun r : plankARight ↦ plankADoubleMk (r.1, b))

theorem plankADoubleRight_def (b : Bool) :
    plankADoubleRight b = Set.range (fun r : plankARight ↦ plankADoubleMk (r.1, b)) := rfl

/-- `plankADoubleRight b` equals `plankADoubleSheet b '' plankARight`. -/
theorem plankADoubleRight_eq_image_sheet (b : Bool) :
    plankADoubleRight b = plankADoubleSheet b '' plankARight := by
  ext z
  rw [plankADoubleRight_def, Set.mem_range, Set.mem_image]
  exact ⟨fun ⟨⟨r, hr⟩, h⟩ ↦ ⟨r, hr, h⟩, fun ⟨r, hr, h⟩ ↦ ⟨⟨r, hr⟩, h⟩⟩

@[simp, grind =]
theorem mem_plankADoubleRight_iff {b : Bool} {z : PlankADouble} :
    z ∈ plankADoubleRight b ↔ ∃ r ∈ plankARight, plankADoubleMk (r, b) = z := by
  rw [plankADoubleRight_eq_image_sheet, Set.mem_image]
  rfl

/-- The merged top line $T$ inside `PlankADouble`. -/
@[expose] def plankADoubleTop : Set PlankADouble :=
  Set.range (fun t : plankATop ↦ plankADoubleMk (t.1, false))

theorem plankADoubleTop_def :
    plankADoubleTop = Set.range (fun t : plankATop ↦ plankADoubleMk (t.1, false)) := rfl

@[simp, grind =]
theorem mem_plankADoubleTop_iff_fst {z : PlankADouble} :
    z ∈ plankADoubleTop ↔ plankADoubleFst z ∈ plankATop := by
  obtain ⟨⟨p, b⟩, rfl⟩ := surjective_plankADoubleMk z
  rw [plankADoubleTop_def, Set.mem_range, plankADoubleFst_mk]
  refine ⟨?_, fun hpT ↦ ⟨⟨p, hpT⟩, plankADoubleMk_eq_iff.mpr (Or.inr ⟨rfl, hpT⟩)⟩⟩
  rintro ⟨⟨t, ht⟩, heq⟩
  rw [plankADoubleMk_eq_iff] at heq
  rcases heq with h | ⟨htp, -⟩
  · exact Prod.mk.inj h |>.1 ▸ ht
  · exact htp ▸ ht

/-- Clopen horizontal sheet `(C × {η_D(s)}) × {b}` inside `PlankADouble` for `s : BinarySeq` and
`b : Bool`. -/
@[expose] def plankADoubleSlice (s : BinarySeq) (b : Bool) : Set PlankADouble :=
  plankADoubleMk '' (plankASlice s ×ˢ {b})

theorem plankADoubleSlice_def (s : BinarySeq) (b : Bool) :
    plankADoubleSlice s b = plankADoubleMk '' (plankASlice s ×ˢ {b}) := rfl

private lemma disjoint_plankASlice_plankATop (s : BinarySeq) :
    Disjoint (plankASlice s) plankATop := by
  rw [Set.disjoint_left]
  intro p hps hpT
  rw [mem_plankASlice_iff] at hps
  rw [mem_plankATop_iff] at hpT
  exact hpT ⟨s, hps.symm⟩

private lemma preimage_plankADoubleSlice (s : BinarySeq) (b : Bool) :
    plankADoubleMk ⁻¹' plankADoubleSlice s b = plankASlice s ×ˢ {b} := by
  ext ⟨p, b'⟩
  simp only [Set.mem_preimage, plankADoubleSlice_def, Set.mem_image, Set.mem_prod,
    Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ ⟨(p, b'), h, rfl⟩⟩
  rintro ⟨⟨q, b₀⟩, ⟨hq_slice, rfl⟩, heq⟩
  rw [plankADoubleMk_eq_iff] at heq
  rcases heq with h | ⟨hqp, hqT⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨hq_slice, rfl⟩
  · exact False.elim (Set.disjoint_left.mp (disjoint_plankASlice_plankATop s) hq_slice hqT)

@[simp, grind =]
theorem mem_plankADoubleSlice_mk_iff {s : BinarySeq} {b b' : Bool} {p : PlankA} :
    plankADoubleMk (p, b') ∈ plankADoubleSlice s b ↔ p ∈ plankASlice s ∧ b' = b := by
  have := Set.ext_iff.mp (preimage_plankADoubleSlice s b) (p, b')
  simpa only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff] using this

/-- Every horizontal sheet `plankADoubleSlice s b` is clopen in `PlankADouble`. -/
theorem isClopen_plankADoubleSlice (s : BinarySeq) (b : Bool) :
    IsClopen (plankADoubleSlice s b) := by
  have hprod : IsClopen (plankASlice s ×ˢ ({b} : Set Bool)) :=
    (isClopen_plankASlice s).prod (isClopen_discrete _)
  refine ⟨?_, ?_⟩
  · rw [← isQuotientMap_plankADoubleMk.isClosed_preimage, preimage_plankADoubleSlice]
    exact hprod.isClosed
  · rw [← isQuotientMap_plankADoubleMk.isOpen_preimage, preimage_plankADoubleSlice]
    exact hprod.isOpen

/-- `PlankADouble` is a $T_1$ space. -/
instance instT1SpacePlankADouble : T1Space PlankADouble where
  t1 z := by
    obtain ⟨⟨p, b⟩, rfl⟩ := surjective_plankADoubleMk z
    rw [← isQuotientMap_plankADoubleMk.isClosed_preimage]
    by_cases hp : p ∈ plankATop
    · have heq : plankADoubleMk ⁻¹' {plankADoubleMk (p, b)} = {(p, false), (p, true)} := by
        ext ⟨q, b'⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff,
          plankADoubleMk_eq_iff, Prod.mk.injEq]
        refine ⟨?_, ?_⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, -⟩) <;> cases b' <;> simp
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact Or.inr ⟨rfl, hp⟩
      rw [heq]
      exact (Set.finite_singleton (p, true) |>.insert (p, false)).isClosed
    · have heq : plankADoubleMk ⁻¹' {plankADoubleMk (p, b)} = {(p, b)} := by
        ext ⟨q, b'⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, plankADoubleMk_eq_iff]
        exact ⟨fun h ↦ h.resolve_right fun ⟨hqp, hqT⟩ ↦ hp (hqp ▸ hqT), Or.inl⟩
      rw [heq]
      exact isClosed_singleton

/-- `PlankADouble` is completely regular. -/
instance instCompletelyRegularSpacePlankADouble : CompletelyRegularSpace PlankADouble where
  completely_regular z K hK hzK := by
    obtain ⟨⟨p, b⟩, rfl⟩ := surjective_plankADoubleMk z
    by_cases hp : p ∈ plankATop
    · let F : Set PlankA := plankADoubleSheet false ⁻¹' K ∪ plankADoubleSheet true ⁻¹' K
      have hFc : IsClosed F :=
        (hK.preimage (continuous_plankADoubleSheet false)).union
          (hK.preimage (continuous_plankADoubleSheet true))
      have hpF : p ∉ F := by
        rintro (h0 | h1)
        · have heq0 : plankADoubleSheet false p = plankADoubleMk (p, b) :=
            plankADoubleMk_eq_iff.mpr (Or.inr ⟨rfl, hp⟩)
          exact hzK (heq0 ▸ h0)
        · have heq1 : plankADoubleSheet true p = plankADoubleMk (p, b) :=
            plankADoubleMk_eq_iff.mpr (Or.inr ⟨rfl, hp⟩)
          exact hzK (heq1 ▸ h1)
      obtain ⟨φ, hφc, hφp, hφF⟩ := CompletelyRegularSpace.completely_regular p F hFc hpF
      refine ⟨φ ∘ plankADoubleFst, hφc.comp continuous_plankADoubleFst, hφp, fun w hwK ↦ ?_⟩
      obtain ⟨⟨q, b'⟩, rfl⟩ := surjective_plankADoubleMk w
      change φ q = 1
      cases b'
      · exact hφF (Or.inl hwK)
      · exact hφF (Or.inr hwK)
    · rw [mem_plankATop_iff, not_not] at hp
      obtain ⟨s, hs⟩ := hp
      have hps : p ∈ plankASlice s := hs.symm
      let F : Set PlankA := plankADoubleSheet b ⁻¹' K
      have hFc : IsClosed F := hK.preimage (continuous_plankADoubleSheet b)
      have hpF : p ∉ F := hzK
      obtain ⟨φ, hφc, hφp, hφF⟩ := CompletelyRegularSpace.completely_regular p F hFc hpF
      classical
      let f : PlankADouble → unitInterval := fun w ↦
        if w ∈ plankADoubleSlice s b then φ (plankADoubleFst w) else 1
      have hfc : Continuous f := by
        refine Continuous.if (fun w hw ↦ ?_) (hφc.comp continuous_plankADoubleFst) continuous_const
        have hm : w ∈ (∅ : Set PlankADouble) := (isClopen_plankADoubleSlice s b).frontier_eq ▸ hw
        exact hm.elim
      refine ⟨f, hfc, ?_, fun w hwK ↦ ?_⟩
      · have hmem : plankADoubleMk (p, b) ∈ plankADoubleSlice s b :=
          mem_plankADoubleSlice_mk_iff.mpr ⟨hps, rfl⟩
        simp [f, hmem, hφp]
      · by_cases hw : w ∈ plankADoubleSlice s b
        · obtain ⟨⟨q, b'⟩, rfl⟩ := surjective_plankADoubleMk w
          obtain ⟨_, rfl⟩ := mem_plankADoubleSlice_mk_iff.mp hw
          have hqF : q ∈ F := hwK
          simp [f, hw, hφF hqF]
        · simp [f, hw]

/-- `PlankADouble` is a Tychonoff ($T_{3\frac{1}{2}}$) space. -/
instance instT35SpacePlankADouble : T35Space PlankADouble where

/-- The quotient plank `PlankADouble` is not compact. -/
theorem not_compactSpace_plankADouble : ¬ CompactSpace PlankADouble := by
  intro hcomp
  have hsurj : Surjective plankADoubleFst := fun p ↦ ⟨plankADoubleSheet false p, rfl⟩
  have : CompactSpace PlankA := hsurj.compactSpace continuous_plankADoubleFst
  exact not_compactSpace_plankA inferInstance

/-! ### 2. Two closed $C^*$-embedded copies of $\mathbb{N}$ with non-$C^*$-embedded union -/

/-- Each right-hand copy `plankADoubleRight b` (`b : Bool`) is a closed copy of $\mathbb{N}$ in
`PlankADouble`. -/
theorem isClosedCopyOfNat_plankADoubleRight (b : Bool) :
    IsClosedCopyOfNat (plankADoubleRight b) := by
  rw [plankADoubleRight_eq_image_sheet, isClosedCopyOfNat_iff]
  obtain ⟨hcl, ⟨e⟩⟩ := isClosedCopyOfNat_iff.mp isClosedCopyOfNat_plankARight
  have hce := isClosedEmbedding_plankADoubleSheet b
  exact ⟨hce.isClosedMap _ hcl, ⟨(hce.isEmbedding.homeomorphImage plankARight).symm.trans e⟩⟩

/-- `plankADoubleRight false` and `plankADoubleRight true` are disjoint in `PlankADouble`. -/
theorem disjoint_plankADoubleRight :
    Disjoint (plankADoubleRight false) (plankADoubleRight true) := by
  rw [Set.disjoint_left]
  intro z hz0 hz1
  obtain ⟨r₀, hr₀, rfl⟩ := mem_plankADoubleRight_iff.mp hz0
  obtain ⟨r₁, -, heq⟩ := mem_plankADoubleRight_iff.mp hz1
  rw [plankADoubleMk_eq_iff] at heq
  rcases heq with h | ⟨hr10, hr₁T⟩
  · exact Bool.false_ne_true (congrArg Prod.snd h).symm
  · change r₁ = r₀ at hr10
    change r₁ ∈ plankATop at hr₁T
    obtain ⟨s, hs⟩ := plankARight_eq_range_plankARightNode ▸ hr₀
    have hps : r₁ ∈ plankASlice s := by
      rw [hr10, ← hs, plankARightNode_def, plankANode_def, mem_plankASlice_iff]
    exact Set.disjoint_left.mp (disjoint_plankASlice_plankATop s) hps hr₁T

/-- $R \times \{0\}$ and $R \times \{1\}$ are separated in `PlankADouble` (neither intersects the
closure of the other). -/
theorem disjoint_closure_plankADoubleRight :
    Disjoint (closure (plankADoubleRight false)) (plankADoubleRight true) ∧
      Disjoint (plankADoubleRight false) (closure (plankADoubleRight true)) := by
  have hcl0 : IsClosed (plankADoubleRight false) :=
    (isClosedCopyOfNat_iff.mp (isClosedCopyOfNat_plankADoubleRight false)).1
  have hcl1 : IsClosed (plankADoubleRight true) :=
    (isClosedCopyOfNat_iff.mp (isClosedCopyOfNat_plankADoubleRight true)).1
  rw [hcl0.closure_eq, hcl1.closure_eq]
  exact ⟨disjoint_plankADoubleRight, disjoint_plankADoubleRight⟩

/-- The union `plankADoubleRight false ∪ plankADoubleRight true` is a closed copy of $\mathbb{N}$
in `PlankADouble`. -/
theorem isClosedCopyOfNat_plankADoubleRight_union :
    IsClosedCopyOfNat (plankADoubleRight false ∪ plankADoubleRight true) := by
  obtain ⟨hcl0, hdisc0, hcnt0, hinf0⟩ :=
    isClosedCopyOfNat_iff_isClosed_discrete_countable_infinite.mp
      (isClosedCopyOfNat_plankADoubleRight false)
  obtain ⟨hcl1, hdisc1, hcnt1, -⟩ :=
    isClosedCopyOfNat_iff_isClosed_discrete_countable_infinite.mp
      (isClosedCopyOfNat_plankADoubleRight true)
  have : DiscreteTopology (plankADoubleRight false) := hdisc0
  have : DiscreteTopology (plankADoubleRight true) := hdisc1
  rw [isClosedCopyOfNat_iff_isClosed_discrete_countable_infinite]
  exact ⟨hcl0.union hcl1,
    discreteTopology_union_of_isClosed_disjoint hcl0 hcl1 disjoint_plankADoubleRight,
    hcnt0.union hcnt1, hinf0.mono Set.subset_union_left⟩

/-- Each right-hand copy `plankADoubleRight b` (`b : Bool`) is $C^*$-embedded in `PlankADouble`. -/
theorem isCStarEmbedded_plankADoubleRight (b : Bool) :
    IsCStarEmbedded (plankADoubleRight b) := by
  rw [plankADoubleRight_eq_image_sheet, isCStarEmbedded_iff]
  intro f
  let e : plankARight ≃ₜ plankADoubleSheet b '' plankARight :=
    (isClosedEmbedding_plankADoubleSheet b).isEmbedding.homeomorphImage plankARight
  obtain ⟨g, hg⟩ := isCStarEmbedded_iff.mp isCStarEmbedded_plankARight
    (f.compContinuous ⟨e, e.continuous⟩)
  refine ⟨g.compContinuous ⟨plankADoubleFst, continuous_plankADoubleFst⟩, DFunLike.ext _ _ ?_⟩
  rintro ⟨_, p, hp, rfl⟩
  change g (plankADoubleFst (plankADoubleSheet b p)) = f ⟨plankADoubleSheet b p, p, hp, rfl⟩
  rw [plankADoubleFst_sheet]
  exact DFunLike.congr_fun hg ⟨p, hp⟩

/-- The union `plankADoubleRight false ∪ plankADoubleRight true` is not $C^*$-embedded in
`PlankADouble`. -/
theorem not_isCStarEmbedded_plankADoubleRight_union :
    ¬ IsCStarEmbedded (plankADoubleRight false ∪ plankADoubleRight true) := by
  classical
  rw [isCStarEmbedded_iff_unitInterval]
  intro hCs
  let U_nat := plankADoubleRight false ∪ plankADoubleRight true
  have : DiscreteTopology ↥U_nat :=
    (isClosedCopyOfNat_iff_isClosed_discrete_countable_infinite.mp
      isClosedCopyOfNat_plankADoubleRight_union).2.1
  let f : C(U_nat, unitInterval) :=
    ⟨fun a ↦ if a.1 ∈ plankADoubleRight false then 0 else 1, continuous_of_discreteTopology⟩
  obtain ⟨G01, hG01⟩ := hCs f
  let G : C(PlankADouble, ℝ) := ⟨fun z ↦ (G01 z : ℝ), continuous_subtype_val.comp G01.continuous⟩
  let g₀ : C(PlankA, ℝ) := G.comp ⟨plankADoubleSheet false, continuous_plankADoubleSheet false⟩
  let g₁ : C(PlankA, ℝ) := G.comp ⟨plankADoubleSheet true, continuous_plankADoubleSheet true⟩
  have hg₀_right : ∀ s : BinarySeq, g₀ (plankARightNode s) = 0 := fun s ↦ by
    have hmem0 : plankADoubleSheet false (plankARightNode s) ∈ plankADoubleRight false :=
      mem_plankADoubleRight_iff.mpr ⟨plankARightNode s, plankARightNode_mem_plankARight s, rfl⟩
    have ha := congrArg Subtype.val
      (hG01 ⟨plankADoubleSheet false (plankARightNode s), Or.inl hmem0⟩)
    change g₀ (plankARightNode s) =
      ((if plankADoubleSheet false (plankARightNode s) ∈ plankADoubleRight false then
        (0 : unitInterval) else 1 : unitInterval) : ℝ) at ha
    split_ifs at ha
    exact ha
  have hg₁_right : ∀ s : BinarySeq, g₁ (plankARightNode s) = 1 := fun s ↦ by
    have hmem1 : plankADoubleSheet true (plankARightNode s) ∈ plankADoubleRight true :=
      mem_plankADoubleRight_iff.mpr ⟨plankARightNode s, plankARightNode_mem_plankARight s, rfl⟩
    have hnot0 : plankADoubleSheet true (plankARightNode s) ∉ plankADoubleRight false :=
      Set.disjoint_right.mp disjoint_plankADoubleRight hmem1
    have ha := congrArg Subtype.val
      (hG01 ⟨plankADoubleSheet true (plankARightNode s), Or.inr hmem1⟩)
    change g₁ (plankARightNode s) =
      ((if plankADoubleSheet true (plankARightNode s) ∈ plankADoubleRight false then
        (0 : unitInterval) else 1 : unitInterval) : ℝ) at ha
    split_ifs at ha
    exact ha
  let bad₀ : BinarySeq → Set (ℕ → Bool) := fun s ↦
    {x : ℕ → Bool | g₀ (plankANode (OnePointLindelof.some x) s) ≠ g₀ (plankARightNode s)}
  let bad₁ : BinarySeq → Set (ℕ → Bool) := fun s ↦
    {x : ℕ → Bool | g₁ (plankANode (OnePointLindelof.some x) s) ≠ g₁ (plankARightNode s)}
  have hbad_cnt : ((⋃ s : BinarySeq, bad₀ s) ∪ (⋃ s : BinarySeq, bad₁ s)).Countable := by
    have : Countable BinarySeq := BinarySeq.countable
    refine Set.Countable.union (Set.countable_iUnion fun s ↦ ?_) (Set.countable_iUnion fun s ↦ ?_)
    · have h := countable_some_ne_infty_of_continuous_cantorLindelof
        ⟨fun y ↦ g₀ (plankANode y s), g₀.continuous.comp (continuous_plankANode_left s)⟩
      simpa [bad₀, plankARightNode_def] using h
    · have h := countable_some_ne_infty_of_continuous_cantorLindelof
        ⟨fun y ↦ g₁ (plankANode y s), g₁.continuous.comp (continuous_plankANode_left s)⟩
      simpa [bad₁, plankARightNode_def] using h
  have hex_x : ∃ x : ℕ → Bool,
      x ∉ (⋃ s : BinarySeq, bad₀ s) ∪ (⋃ s : BinarySeq, bad₁ s) := by
    by_contra! hall
    have huniv : (Set.univ : Set (ℕ → Bool)) ⊆
        (⋃ s : BinarySeq, bad₀ s) ∪ (⋃ s : BinarySeq, bad₁ s) := fun x _ ↦ hall x
    exact (not_countable_univ_iff.mpr uncountable_cantorSpace) (hbad_cnt.mono huniv)
  obtain ⟨x, hx_good⟩ := hex_x
  have hg₀_some : ∀ s : BinarySeq, g₀ (plankANode (OnePointLindelof.some x) s) = 0 := fun s ↦ by
    have hnot : x ∉ bad₀ s := fun h ↦ hx_good (Or.inl (Set.mem_iUnion.mpr ⟨s, h⟩))
    exact (not_not.mp hnot).trans (hg₀_right s)
  have hg₁_some : ∀ s : BinarySeq, g₁ (plankANode (OnePointLindelof.some x) s) = 1 := fun s ↦ by
    have hnot : x ∉ bad₁ s := fun h ↦ hx_good (Or.inr (Set.mem_iUnion.mpr ⟨s, h⟩))
    exact (not_not.mp hnot).trans (hg₁_right s)
  obtain ⟨u, hu_fib⟩ := nonempty_treeFiber x
  let px : PlankA := ⟨(OnePointLindelof.some x, u), mem_plankASet_iff.mpr (Or.inr ⟨x, rfl, hu_fib⟩)⟩
  have hpx_top : px ∈ plankATop :=
    mem_plankATop_iff_exists_treeFiber.mpr ⟨x, rfl, hu_fib⟩
  have hpx_cl : px ∈ closure (Set.range (plankANode (OnePointLindelof.some x))) := by
    rw [mem_closure_iff]
    intro O hOo hpO
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hOo
    obtain ⟨W₁, W₂, _, hW₂o, hxW₁, huW₂, hprod⟩ :=
      isOpen_prod_iff.mp hWo (OnePointLindelof.some x) u hpO
    obtain ⟨_, ⟨hsW₂, s, rfl⟩⟩ := mem_closure_iff.mp (denseRange_stoneCechUnit u) W₂ hW₂o huW₂
    refine ⟨plankANode (OnePointLindelof.some x) s, ?_, s, rfl⟩
    have hval : (plankANode (OnePointLindelof.some x) s).1 =
        (OnePointLindelof.some x, stoneCechUnit s) :=
      congrArg Subtype.val (plankANode_def (OnePointLindelof.some x) s)
    change (plankANode (OnePointLindelof.some x) s).1 ∈ W
    rw [hval]
    exact hprod (Set.mk_mem_prod hxW₁ hsW₂)
  have hg₀_px : g₀ px = 0 := by
    refine closure_minimal ?_ (isClosed_eq g₀.continuous continuous_const) hpx_cl
    rintro _ ⟨s, rfl⟩
    exact hg₀_some s
  have hg₁_px : g₁ px = 1 := by
    refine closure_minimal ?_ (isClosed_eq g₁.continuous continuous_const) hpx_cl
    rintro _ ⟨s, rfl⟩
    exact hg₁_some s
  have hg₀_eq_g₁ : g₀ px = g₁ px := by
    change G (plankADoubleMk (px, false)) = G (plankADoubleMk (px, true))
    congr 1
    exact plankADoubleMk_eq_iff.mpr (Or.inr ⟨rfl, hpx_top⟩)
  exact zero_ne_one (hg₀_px.symm.trans (hg₀_eq_g₁.trans hg₁_px))

/-! ### 3. Realcompactness of `PlankADouble` and Question (2) -/

/-- Every horizontal sheet `plankADoubleSlice s b` belongs to `zeroSets PlankADouble`. -/
theorem plankADoubleSlice_mem_zeroSets (s : BinarySeq) (b : Bool) :
    plankADoubleSlice s b ∈ zeroSets PlankADouble :=
  mem_zeroSets_of_isClopen (isClopen_plankADoubleSlice s b)

/-- The merged top line `plankADoubleTop` belongs to `zeroSets PlankADouble`. -/
theorem plankADoubleTop_mem_zeroSets : plankADoubleTop ∈ zeroSets PlankADouble := by
  obtain ⟨F, hF⟩ := mem_zeroSets_iff.mp plankATop_mem_zeroSets
  let G : C(PlankADouble, ℝ) := F.comp ⟨plankADoubleFst, continuous_plankADoubleFst⟩
  refine mem_zeroSets_iff.mpr ⟨G, ?_⟩
  ext z
  rw [ContinuousMap.mem_zeroSet_iff, mem_plankADoubleTop_iff_fst, ← hF,
    ContinuousMap.mem_zeroSet_iff]
  rfl

/-- Top-line piece `plankADoubleFst ⁻¹' plankATopPiece A` inside `PlankADouble` over a subset
`A ⊆ 2^ω`. -/
@[expose] def plankADoubleTopPiece (A : Set (ℕ → Bool)) : Set PlankADouble :=
  plankADoubleFst ⁻¹' plankATopPiece A

theorem plankADoubleTopPiece_def (A : Set (ℕ → Bool)) :
    plankADoubleTopPiece A = plankADoubleFst ⁻¹' plankATopPiece A := rfl

@[simp, grind =]
theorem mem_plankADoubleTopPiece_iff {A : Set (ℕ → Bool)} {z : PlankADouble} :
    z ∈ plankADoubleTopPiece A ↔ plankADoubleFst z ∈ plankATopPiece A := Iff.rfl

/-- Whenever `A ⊆ 2^ω` is clopen, `plankADoubleTopPiece A` belongs to `zeroSets PlankADouble`. -/
theorem plankADoubleTopPiece_mem_zeroSets_of_isClopen {A : Set (ℕ → Bool)} (hA : IsClopen A) :
    plankADoubleTopPiece A ∈ zeroSets PlankADouble := by
  obtain ⟨F, hF⟩ := mem_zeroSets_iff.mp (plankATopPiece_mem_zeroSets_of_isClopen hA)
  let G : C(PlankADouble, ℝ) := F.comp ⟨plankADoubleFst, continuous_plankADoubleFst⟩
  refine mem_zeroSets_iff.mpr ⟨G, ?_⟩
  ext z
  rw [ContinuousMap.mem_zeroSet_iff, mem_plankADoubleTopPiece_iff, ← hF,
    ContinuousMap.mem_zeroSet_iff]
  rfl

/-- The quotient plank `PlankADouble` is realcompact. -/
theorem isRealcompactSpace_plankADouble : IsRealcompactSpace PlankADouble := by
  rw [MeasureTheory.isRealcompactSpace_iff_hasNoFreeCIPSetUltrafilter_zeroSets,
    hasNoFreeCIPSetUltrafilter_iff]
  intro 𝒰 h𝒰 hcip
  rw [not_isFreeSetFilter_iff_isFixedSetFilter, isFixedSetFilter_iff]
  have hσ : IsSigmaCompleteSetFilter 𝒰 :=
    (h𝒰.hasCountableIntersectionProperty_iff_isSigmaCompleteSetFilter
      (fun _ h1 _ h2 ↦ inter_mem_zeroSets h1 h2) (fun _ hF ↦ iInter_mem_zeroSets hF)).mp hcip
  let eBoolNat : ℕ × Bool ≃ ℕ :=
    { toFun := fun ⟨m, b⟩ ↦ 2 * m + cond b 1 0
      invFun := fun k ↦ (k / 2, k % 2 == 1)
      left_inv := fun ⟨m, b⟩ ↦ by
        cases b
        · simp
        · simp; omega
      right_inv := fun k ↦ by
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk
        · simp [hk]; omega
        · simp [hk]; omega }
  let eIdx : BinarySeq × Bool ≃ ℕ :=
    (Equiv.prodCongr BinarySeq.equivNat (Equiv.refl Bool)).trans eBoolNat
  let S : ℕ → Set PlankADouble := fun k ↦
    match k with
    | 0 => plankADoubleTop
    | n + 1 => plankADoubleSlice (eIdx.symm n).1 (eIdx.symm n).2
  have hS_zero : ∀ k, S k ∈ zeroSets PlankADouble := by
    rintro (_ | n)
    · exact plankADoubleTop_mem_zeroSets
    · exact plankADoubleSlice_mem_zeroSets _ _
  have hS_cov : (⋃ k, S k) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨⟨p, b⟩, rfl⟩ := surjective_plankADoubleMk z
    by_cases hp : p ∈ plankATop
    · exact ⟨0, mem_plankADoubleTop_iff_fst.mpr hp⟩
    · rw [mem_plankATop_iff, not_not] at hp
      obtain ⟨s, hs⟩ := hp
      refine ⟨eIdx (s, b) + 1, ?_⟩
      change plankADoubleMk (p, b) ∈
        plankADoubleSlice (eIdx.symm (eIdx (s, b))).1 (eIdx.symm (eIdx (s, b))).2
      rw [Equiv.symm_apply_apply, mem_plankADoubleSlice_mk_iff, mem_plankASlice_iff]
      exact ⟨hs.symm, rfl⟩
  obtain ⟨k, hk_mem⟩ :=
    exists_mem_of_iUnion_eq_univ_zeroSetUltrafilter h𝒰 hcip hS_zero hS_cov
  rcases k with _ | n
  · -- Case `plankADoubleTop ∈ 𝒰`
    have hT_mem : plankADoubleTop ∈ 𝒰 := hk_mem
    let Znb : ℕ → Bool → Set PlankADouble := fun m b ↦
      plankADoubleTopPiece {x : ℕ → Bool | x m = b}
    have hZnb_zero : ∀ m b, Znb m b ∈ zeroSets PlankADouble := fun m b ↦
      plankADoubleTopPiece_mem_zeroSets_of_isClopen (isClopen_cantorCoord m b)
    have hT_split : ∀ m : ℕ, Znb m false ∪ Znb m true = plankADoubleTop := fun m ↦ by
      ext z
      rw [Set.mem_union, mem_plankADoubleTopPiece_iff, mem_plankADoubleTopPiece_iff,
        mem_plankADoubleTop_iff_fst, mem_plankATopPiece_iff, mem_plankATopPiece_iff,
        mem_plankATop_iff_exists_treeFiber]
      constructor
      · rintro (⟨x, _, hp1, hp2⟩ | ⟨x, _, hp1, hp2⟩) <;> exact ⟨x, hp1, hp2⟩
      · rintro ⟨x, hp1, hp2⟩
        cases hxm : x m
        · exact Or.inl ⟨x, hxm, hp1, hp2⟩
        · exact Or.inr ⟨x, hxm, hp1, hp2⟩
    classical
    let x : ℕ → Bool := fun m ↦ decide (Znb m true ∈ 𝒰)
    have hx_mem : ∀ m : ℕ, Znb m (x m) ∈ 𝒰 := fun m ↦ by
      by_cases hm : Znb m true ∈ 𝒰
      · have hxm : x m = true := decide_eq_true hm
        rwa [hxm]
      · have hxm : x m = false := decide_eq_false hm
        rw [hxm]
        have hunion : Znb m false ∪ Znb m true ∈ 𝒰 := (hT_split m).symm ▸ hT_mem
        exact (mem_or_mem_of_union_mem_zeroSetUltrafilter h𝒰
          (hZnb_zero m false) (hZnb_zero m true) hunion).resolve_right hm
    have hK_mem : (⋂ m : ℕ, Znb m (x m)) ∈ 𝒰 := hσ (fun m ↦ Znb m (x m)) hx_mem
    let ιx : ↥(treeFiber x) → PlankADouble := fun u ↦
      plankADoubleSheet false
        ⟨(OnePointLindelof.some x, u.1), mem_plankASet_iff.mpr (Or.inr ⟨x, rfl, u.2⟩)⟩
    have hιx_cont : Continuous ιx :=
      (continuous_plankADoubleSheet false).comp
        (Continuous.subtype_mk
          ((continuous_const (y := OnePointLindelof.some x)).prodMk continuous_subtype_val) _)
    have hK_eq : (⋂ m : ℕ, Znb m (x m)) = Set.range ιx := by
      ext z
      obtain ⟨⟨p, b⟩, rfl⟩ := surjective_plankADoubleMk z
      simp only [Set.mem_iInter, Znb, mem_plankADoubleTopPiece_iff, plankADoubleFst_mk,
        mem_plankATopPiece_iff, Set.mem_ofPred_eq, Set.mem_range, ιx, plankADoubleSheet_def]
      constructor
      · intro hp
        obtain ⟨y, -, hp1, hp2⟩ := hp 0
        have hyx : y = x := by
          funext m
          obtain ⟨y', hy'm, hp1', -⟩ := hp m
          have hyy' : y = y' := OnePointLindelof.some_inj.mp (hp1.symm.trans hp1')
          exact hyy' ▸ hy'm
        rw [hyx] at hp1 hp2
        refine ⟨⟨p.1.2, hp2⟩, ?_⟩
        have hp_eq : (⟨(OnePointLindelof.some x, p.1.2),
            mem_plankASet_iff.mpr (Or.inr ⟨x, rfl, hp2⟩)⟩ : PlankA) = p :=
          Subtype.ext (Prod.ext hp1.symm rfl)
        have hpT : p ∈ plankATop := mem_plankATop_iff_exists_treeFiber.mpr ⟨x, hp1, hp2⟩
        have hpT' : (⟨(OnePointLindelof.some x, p.1.2),
            mem_plankASet_iff.mpr (Or.inr ⟨x, rfl, hp2⟩)⟩ : PlankA) ∈ plankATop := by
          rw [hp_eq]; exact hpT
        exact plankADoubleMk_eq_iff.mpr (Or.inr ⟨hp_eq, hpT'⟩)
      · rintro ⟨u, hu_eq⟩ m
        have hp_eq : p = ⟨(OnePointLindelof.some x, u.1),
            mem_plankASet_iff.mpr (Or.inr ⟨x, rfl, u.2⟩)⟩ := by
          have := congrArg plankADoubleFst hu_eq.symm
          simpa using this
        rw [hp_eq]
        exact ⟨x, rfl, rfl, u.2⟩
    have : CompactSpace ↥(treeFiber x) := isCompact_iff_compactSpace.mp (isCompact_treeFiber x)
    have hK_comp : IsCompact (⋂ m : ℕ, Znb m (x m)) := by
      rw [hK_eq]
      exact isCompact_range hιx_cont
    exact nonempty_sInter_of_isCompact_mem_zeroSetUltrafilter h𝒰 hK_mem hK_comp
  · -- Case `plankADoubleSlice s b ∈ 𝒰`
    let s : BinarySeq := (eIdx.symm n).1
    let b : Bool := (eIdx.symm n).2
    have hs_mem : plankADoubleSlice s b ∈ 𝒰 := hk_mem
    let rNode : PlankADouble := plankADoubleSheet b (plankARightNode s)
    by_cases hinf_mem : rNode ∈ ⋂₀ 𝒰
    · exact ⟨rNode, hinf_mem⟩
    · rw [Set.mem_sInter] at hinf_mem
      push Not at hinf_mem
      obtain ⟨Z, hZ_mem, hinf_not⟩ := hinf_mem
      have hZs_mem : Z ∩ plankADoubleSlice s b ∈ 𝒰 :=
        h𝒰.1.inter_mem (fun _ h1 _ h2 ↦ inter_mem_zeroSets h1 h2) hZ_mem hs_mem
      have hZ_closed : IsClosed Z := isClosed_of_mem_zeroSets (h𝒰.1.1.2.1 hZ_mem)
      let fSlice : CantorLindelof → PlankADouble := fun y ↦ plankADoubleSheet b (plankANode y s)
      have hfSlice_cont : Continuous fSlice :=
        (continuous_plankADoubleSheet b).comp (continuous_plankANode_left s)
      let U : Set CantorLindelof := {y : CantorLindelof | fSlice y ∉ Z}
      have hUo : IsOpen U := hZ_closed.isOpen_compl.preimage hfSlice_cont
      have hinfU : OnePointLindelof.infty ∈ U := by
        change plankADoubleSheet b (plankANode OnePointLindelof.infty s) ∉ Z
        rw [← plankARightNode_def]
        exact hinf_not
      have hcnt_x : {x : ℕ → Bool | fSlice (OnePointLindelof.some x) ∈ Z}.Countable := by
        have hsub : {x : ℕ → Bool | fSlice (OnePointLindelof.some x) ∈ Z} ⊆
            {x : ℕ → Bool | OnePointLindelof.some x ∉ U} := fun x hx hxU ↦ hxU hx
        exact (OnePointLindelof.isOpen_iff.mp hUo hinfU).mono hsub
      have hZs_sub : Z ∩ plankADoubleSlice s b ⊆
          (fun x : ℕ → Bool ↦ fSlice (OnePointLindelof.some x)) ''
            {x : ℕ → Bool | fSlice (OnePointLindelof.some x) ∈ Z} := by
        rintro z ⟨hzZ, hzs⟩
        obtain ⟨⟨p, b'⟩, rfl⟩ := surjective_plankADoubleMk z
        obtain ⟨hps, rfl⟩ := mem_plankADoubleSlice_mk_iff.mp hzs
        rw [mem_plankASlice_iff] at hps
        cases hy : p.1.1 with
        | none =>
          have hp_eq : p = plankARightNode s := by
            apply Subtype.ext
            rw [plankARightNode_def, plankANode_def]
            exact Prod.ext hy hps
          have hr_mem : rNode ∈ Z := by
            change plankADoubleMk (plankARightNode s, b) ∈ Z
            rw [← hp_eq]
            exact hzZ
          exact False.elim (hinf_not hr_mem)
        | some x =>
          have hp_eq : p = plankANode (OnePointLindelof.some x) s := by
            apply Subtype.ext
            rw [plankANode_def]
            exact Prod.ext hy hps
          have hz_eq : plankADoubleMk (p, b) = fSlice (OnePointLindelof.some x) := by
            change plankADoubleMk (p, b) =
              plankADoubleMk (plankANode (OnePointLindelof.some x) s, b)
            rw [hp_eq]
          have hxZ : fSlice (OnePointLindelof.some x) ∈ Z := by
            rw [← hz_eq]; exact hzZ
          exact ⟨x, hxZ, hz_eq.symm⟩
      have hZs_cnt : (Z ∩ plankADoubleSlice s b).Countable :=
        (hcnt_x.image _).mono hZs_sub
      exact nonempty_sInter_of_countable_mem_cip hcip hZs_mem hZs_cnt

/-- **Negative answer to Question (2) in realcompact spaces**: there exists a non-compact
realcompact space containing two closed $C^*$-embedded copies of $\mathbb{N}$ whose union is a
closed copy of $\mathbb{N}$ that is not $C^*$-embedded. -/
theorem exists_realcompact_two_isClosedCopyOfNat_isCStarEmbedded_not_union :
    ∃ (X : Type) (tX : TopologicalSpace X) (N₁ N₂ : Set X),
      @IsRealcompactSpace X tX ∧ ¬ @CompactSpace X tX ∧
      @IsClosedCopyOfNat X tX N₁ ∧ @IsClosedCopyOfNat X tX N₂ ∧
      @IsCStarEmbedded X tX N₁ ∧ @IsCStarEmbedded X tX N₂ ∧
      @IsClosedCopyOfNat X tX (N₁ ∪ N₂) ∧ ¬ @IsCStarEmbedded X tX (N₁ ∪ N₂) :=
  ⟨PlankADouble, inferInstance, plankADoubleRight false, plankADoubleRight true,
    isRealcompactSpace_plankADouble, not_compactSpace_plankADouble,
    isClosedCopyOfNat_plankADoubleRight false, isClosedCopyOfNat_plankADoubleRight true,
    isCStarEmbedded_plankADoubleRight false, isCStarEmbedded_plankADoubleRight true,
    isClosedCopyOfNat_plankADoubleRight_union,
    not_isCStarEmbedded_plankADoubleRight_union⟩

/-! ### 4. $|C(\mathrm{PlankADouble})| = \mathfrak{c}$ and $\mathbb{R}^{\mathfrak{c}}$ -/

/-- The ring $C(\mathrm{PlankADouble}, \mathbb{R})$ of continuous real-valued functions on
`PlankADouble` has cardinality continuum $\mathfrak{c}$. -/
theorem mk_continuousMap_plankADouble_eq_continuum :
    #(C(PlankADouble, ℝ)) = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · let pull : C(PlankADouble, ℝ) → C(PlankA, ℝ) × C(PlankA, ℝ) := fun f ↦
      (f.comp ⟨plankADoubleSheet false, continuous_plankADoubleSheet false⟩,
       f.comp ⟨plankADoubleSheet true, continuous_plankADoubleSheet true⟩)
    have hpull_inj : Injective pull := by
      intro f₁ f₂ h
      have h0 : f₁.comp ⟨plankADoubleSheet false, continuous_plankADoubleSheet false⟩ =
          f₂.comp ⟨plankADoubleSheet false, continuous_plankADoubleSheet false⟩ :=
        congrArg Prod.fst h
      have h1 : f₁.comp ⟨plankADoubleSheet true, continuous_plankADoubleSheet true⟩ =
          f₂.comp ⟨plankADoubleSheet true, continuous_plankADoubleSheet true⟩ :=
        congrArg Prod.snd h
      ext z
      obtain ⟨⟨p, b⟩, rfl⟩ := surjective_plankADoubleMk z
      cases b
      · exact DFunLike.congr_fun h0 p
      · exact DFunLike.congr_fun h1 p
    calc
      #(C(PlankADouble, ℝ))
          ≤ #(C(PlankA, ℝ) × C(PlankA, ℝ)) := Cardinal.mk_le_of_injective hpull_inj
      _ = #(C(PlankA, ℝ)) * #(C(PlankA, ℝ)) := by
          rw [Cardinal.mk_prod, Cardinal.lift_id]
      _ = Cardinal.continuum * Cardinal.continuum := by
          rw [mk_continuousMap_plankA_eq_continuum]
      _ = Cardinal.continuum := Cardinal.mul_eq_self Cardinal.aleph0_le_continuum
  · rw [← Cardinal.mk_real]
    refine Cardinal.mk_le_of_injective (f := ContinuousMap.const PlankADouble) fun a b h ↦ ?_
    exact DFunLike.congr_fun h default

/-- In the canonical evaluation power $\mathbb{R}^{C(\mathrm{PlankADouble}, \mathbb{R})}$, there
exists a closed copy of $\mathbb{N}$ that is not $C^*$-embedded. -/
theorem exists_closedCopyOfNat_not_isCStarEmbedded_in_eval_plankADouble :
    ∃ N : Set (C(PlankADouble, ℝ) → ℝ), IsClosedCopyOfNat N ∧ ¬ IsCStarEmbedded N := by
  let ev : PlankADouble → (C(PlankADouble, ℝ) → ℝ) := fun z f ↦ f z
  have hev : IsClosedEmbedding ev :=
    isClosedEmbedding_eval_of_isRealcompactSpace isRealcompactSpace_plankADouble
  let U := plankADoubleRight false ∪ plankADoubleRight true
  refine ⟨ev '' U, ?_, ?_⟩
  · obtain ⟨hc, ⟨e⟩⟩ := isClosedCopyOfNat_iff.mp isClosedCopyOfNat_plankADoubleRight_union
    rw [isClosedCopyOfNat_iff]
    exact ⟨hev.isClosedMap U hc, ⟨(hev.isEmbedding.homeomorphImage U).symm.trans e⟩⟩
  · intro hCs
    exact not_isCStarEmbedded_plankADoubleRight_union
      (IsCStarEmbedded.of_image_of_isEmbedding hev.isEmbedding hCs)

/-- For every index type $\iota$ of cardinality continuum $\mathfrak{c}$, the Cartesian power
$\mathbb{R}^\iota$ contains a closed copy of $\mathbb{N}$ that is not $C^*$-embedded. -/
theorem exists_closedCopyOfNat_not_isCStarEmbedded_in_pi_real_of_mk_eq_continuum {ι : Type}
    (hι : #ι = Cardinal.continuum) :
    ∃ N : Set (ι → ℝ), IsClosedCopyOfNat N ∧ ¬ IsCStarEmbedded N := by
  obtain ⟨N₀, hcopy, hnotcs⟩ := exists_closedCopyOfNat_not_isCStarEmbedded_in_eval_plankADouble
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_continuousMap_plankADouble_eq_continuum.trans hι.symm)
  let Φ : (C(PlankADouble, ℝ) → ℝ) ≃ₜ (ι → ℝ) := Homeomorph.piCongrLeft (Y := fun _ : ι ↦ ℝ) e
  exact ⟨Φ '' N₀, Φ.isClosedCopyOfNat_image_iff.mpr hcopy, mt Φ.isCStarEmbedded_image_iff.mp hnotcs⟩

/-- The Cartesian power $\mathbb{R}^{\mathfrak{c}}$ (`ℝ → ℝ`) and the evaluation power
`C(PlankADouble, ℝ) → ℝ` each contain a closed copy of $\mathbb{N}$ that is not $C^*$-embedded. -/
theorem exists_closedCopyOfNat_not_isCStarEmbedded_in_pi_real_continuum :
    (∃ N : Set (ℝ → ℝ), IsClosedCopyOfNat N ∧ ¬ IsCStarEmbedded N) ∧
      (∃ N : Set (C(PlankADouble, ℝ) → ℝ), IsClosedCopyOfNat N ∧ ¬ IsCStarEmbedded N) :=
  ⟨exists_closedCopyOfNat_not_isCStarEmbedded_in_pi_real_of_mk_eq_continuum Cardinal.mk_real,
    exists_closedCopyOfNat_not_isCStarEmbedded_in_eval_plankADouble⟩

end Papers.arxiv_2211_16545
