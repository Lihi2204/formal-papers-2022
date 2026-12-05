module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Lyon, Jonas Karge, "Uniform and Modular
   Sequent Systems for Description Logics", arXiv:2206.09020 (v1),
   https://arxiv.org/abs/2206.09020v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09020.Calculus
public import Mathlib.Basic.Finite.Defs

import Mathlib.Data.Fintype.EquivFin

/-!
# Fresh Individual Selection and Height-Preserving Substitution for `G3ALC*`

Fresh individual and tuple selection lemmas, iterated substitution helpers on lists of
renamings, eigenvariable-renaming lemmas for all binder rules, and height-preserving
admissibility of individual substitution (`sub`) in `G3ALC*`.

## Main declarations

- `exists_freshInd`, `exists_freshPair`, `exists_freshTuple`, `exists_freshTuple_disjoint`:
  selection of fresh individuals and injective tuples outside any finite set `used : Finset Ind`.
- `substIndList`, `substConceptList`, `substIFList`, `substEFList`, `substSequentList`: iterated
  substitutions along a list of individual replacement pairs, with equation and membership API.
- `rename_gcir_premise`, `rename_exl_premise`, `rename_allr_premise`, `rename_compl_premise`,
  `rename_criar_premise`, `rename_ddrr_step`, `rename_qualNum_premise`, `rename_unqualNum_premise`:
  height-preserving eigenvariable renaming lemmas for binder rules.
- `derivableLe_sub`, `derivable_sub`: height-preserving admissibility of substitution `[b / a]`.

## Source correspondence

- `body-2.tex` (Section 3.3, `thm:admissible-rules` (iii)):
  height-preserving admissibility of `sub`.
- `appendix.tex`: height induction and eigenvariable renaming.

## Formalization Notes

None in this module; proofs operate directly on `Deriv` in `Papers/arxiv_2206_09020/Calculus.lean`.
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

/-! ### Fresh Individual Helpers -/

section FreshIndividuals

variable {Ind : Type u₃} [Infinite Ind]

/-- Existence of a fresh individual outside any finite set `used`. -/
theorem exists_freshInd (used : Finset Ind) : ∃ b : Ind, b ∉ used :=
  Infinite.exists_notMem_finset used

/-- Existence of a pair of distinct fresh individuals outside `used`. -/
theorem exists_freshPair (used : Finset Ind) :
    ∃ a b : Ind, a ≠ b ∧ a ∉ used ∧ b ∉ used := by
  classical
  obtain ⟨a, ha⟩ := exists_freshInd used
  obtain ⟨b, hb⟩ := exists_freshInd (insert a used)
  simp only [Finset.mem_insert, not_or] at hb
  exact ⟨a, b, Ne.symm hb.1, ha, hb.2⟩

/-- Existence of an injective `m`-tuple of fresh individuals outside `used`. -/
theorem exists_freshTuple (used : Finset Ind) (m : ℕ) :
    ∃ f : Fin m → Ind, Function.Injective f ∧ ∀ i, f i ∉ used := by
  classical
  induction m with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨f₀, hinj₀, hf₀⟩ := ih
    obtain ⟨c, hc⟩ := exists_freshInd (used ∪ Finset.univ.image f₀)
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hc
    refine ⟨fun i => if h : i.1 < m then f₀ ⟨i.1, h⟩ else c, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
      · simp only [hi, hj, ↓reduceDIte] at hij; exact Fin.ext (Fin.mk.inj (hinj₀ hij))
      · simp only [hi, hj, ↓reduceDIte] at hij; exact (hc.2 ⟨i.1, hi⟩ hij).elim
      · simp only [hi, hj, ↓reduceDIte] at hij; exact (hc.2 ⟨j.1, hj⟩ hij.symm).elim
      · have hi' : i.1 = m := by omega
        have hj' : j.1 = m := by omega
        exact Fin.ext (hi'.trans hj'.symm)
    · intro i
      by_cases hi : i.1 < m
      · simp only [hi, ↓reduceDIte]; exact hf₀ ⟨i.1, hi⟩
      · simp only [hi, ↓reduceDIte]; exact hc.1

/-- Existence of an injective `m`-tuple of fresh individuals outside `used` and disjoint from the
range of `f`. -/
theorem exists_freshTuple_disjoint {m : ℕ} (used : Finset Ind) (f : Fin m → Ind) :
    ∃ f' : Fin m → Ind, Function.Injective f' ∧
      (∀ i, f' i ∉ used) ∧ (∀ i j, f' i ≠ f j) := by
  classical
  obtain ⟨f', hinj', hf'⟩ := exists_freshTuple (used ∪ Finset.univ.image f) m
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
    not_exists] at hf'
  exact ⟨f', hinj', fun i => (hf' i).1, fun i j => Ne.symm ((hf' i).2 j)⟩

end FreshIndividuals

/-! ### Occurring Individuals and Substitution Helpers -/

section SubstHelpers

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq Ind]

/-- Componentwise expansion of `substSequent` on a 4-tuple sequent constructor. -/
lemma substSequent_mk (b a : Ind)
    (R Q : Multiset (ExtFormula CName RName Ind RelSym))
    (S P : Multiset (IntFormula CName RName Ind)) :
    substSequent b a ⟨R, S, P, Q⟩ =
      ⟨R.map (substEF b a), S.map (substIF b a), P.map (substIF b a), Q.map (substEF b a)⟩ := by
  ext1 <;> simp

/-- Split `x ∉ indsSequent ⟨F ::ₘ R, S, P, Q⟩` into `x ∉ indsEF F` and the tail. -/
lemma notMem_indsSequent_cons_antEF {F : ExtFormula CName RName Ind RelSym}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {x : Ind}
    (hx : x ∉ indsSequent ⟨F ::ₘ R, S, P, Q⟩) :
    x ∉ indsEF F ∧ x ∉ indsSequent ⟨R, S, P, Q⟩ := by
  rw [mem_indsSequent_iff] at hx ⊢; push Not at hx ⊢
  exact ⟨hx.1 F (Multiset.mem_cons_self F R),
    ⟨fun G hG => hx.1 G (Multiset.mem_cons_of_mem hG), hx.2.1, hx.2.2.1, hx.2.2.2⟩⟩

/-- Split `x ∉ indsSequent ⟨R, X ::ₘ S, P, Q⟩` into `x ∉ indsIF X` and the tail. -/
lemma notMem_indsSequent_cons_antIF {X : IntFormula CName RName Ind}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {x : Ind}
    (hx : x ∉ indsSequent ⟨R, X ::ₘ S, P, Q⟩) :
    x ∉ indsIF X ∧ x ∉ indsSequent ⟨R, S, P, Q⟩ := by
  rw [mem_indsSequent_iff] at hx ⊢; push Not at hx ⊢
  exact ⟨hx.2.1 X (Multiset.mem_cons_self X S),
    ⟨hx.1, fun Y hY => hx.2.1 Y (Multiset.mem_cons_of_mem hY), hx.2.2.1, hx.2.2.2⟩⟩

/-- Split `x ∉ indsSequent ⟨R, S, X ::ₘ P, Q⟩` into `x ∉ indsIF X` and the tail. -/
lemma notMem_indsSequent_cons_conIF {X : IntFormula CName RName Ind}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {x : Ind}
    (hx : x ∉ indsSequent ⟨R, S, X ::ₘ P, Q⟩) :
    x ∉ indsIF X ∧ x ∉ indsSequent ⟨R, S, P, Q⟩ := by
  rw [mem_indsSequent_iff] at hx ⊢; push Not at hx ⊢
  exact ⟨hx.2.2.1 X (Multiset.mem_cons_self X P),
    ⟨hx.1, hx.2.1, fun Y hY => hx.2.2.1 Y (Multiset.mem_cons_of_mem hY), hx.2.2.2⟩⟩

/-- Split `x ∉ indsSequent ⟨R, S, P, F ::ₘ Q⟩` into `x ∉ indsEF F` and the tail. -/
lemma notMem_indsSequent_cons_conEF {F : ExtFormula CName RName Ind RelSym}
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {x : Ind}
    (hx : x ∉ indsSequent ⟨R, S, P, F ::ₘ Q⟩) :
    x ∉ indsEF F ∧ x ∉ indsSequent ⟨R, S, P, Q⟩ := by
  rw [mem_indsSequent_iff] at hx ⊢; push Not at hx ⊢
  exact ⟨hx.2.2.2 F (Multiset.mem_cons_self F Q),
    ⟨hx.1, hx.2.1, hx.2.2.1, fun G hG => hx.2.2.2 G (Multiset.mem_cons_of_mem hG)⟩⟩

/-- Substitution `[b / a]` preserves freshness of any individual `x ≠ b` not occurring in `s`. -/
lemma notMem_indsSequent_subst {b a x : Ind} {s : Sequent CName RName Ind RelSym}
    (hxb : x ≠ b) (hxs : x ∉ indsSequent s) : x ∉ indsSequent (substSequent b a s) := by
  intro hx
  rcases mem_indsSequent_subst hx with rfl | ⟨_, hmem⟩
  · exact hxb rfl
  · exact hxs hmem

/-- Freshness is preserved under multiset addition on all four sequent components. -/
lemma notMem_indsSequent_add {R Q R' Q' : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P S' P' : Multiset (IntFormula CName RName Ind)} {x : Ind}
    (hx₁ : x ∉ indsSequent ⟨R', S', P', Q'⟩) (hx₂ : x ∉ indsSequent ⟨R, S, P, Q⟩) :
    x ∉ indsSequent ⟨R' + R, S' + S, P' + P, Q' + Q⟩ := by
  rw [mem_indsSequent_iff] at hx₁ hx₂ ⊢; simp only [Multiset.mem_add]; push Not at hx₁ hx₂ ⊢
  exact ⟨fun F h => h.elim (hx₁.1 F) (hx₂.1 F), fun X h => h.elim (hx₁.2.1 X) (hx₂.2.1 X),
    fun X h => h.elim (hx₁.2.2.1 X) (hx₂.2.2.1 X),
    fun F h => h.elim (hx₁.2.2.2 F) (hx₂.2.2.2 F)⟩

/-- Commutation of `substEF` with `DDAtom.evalSyntax`. -/
lemma substEF_evalSyntax {l m : ℕ} (b a : Ind) (roles : List (Role RName))
    (f : Fin m → Ind) (atom : DDAtom l m) :
    substEF b a (atom.evalSyntax (CName := CName) (RelSym := RelSym) roles f) =
      atom.evalSyntax roles (fun i => substInd b a (f i)) := by
  cases atom <;> simp

/-- Componentwise invariance of sequent maps when substituting a non-occurring individual. -/
lemma substEF_of_notMem_indsSequent {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {b' b : Ind}
    (hb : b ∉ indsSequent ⟨R, S, P, Q⟩) :
    R.map (substEF b' b) = R ∧ S.map (substIF b' b) = S ∧
      P.map (substIF b' b) = P ∧ Q.map (substEF b' b) = Q := by
  have h := substSequent_of_notMem (CName := CName) (RName := RName) (RelSym := RelSym)
    (b := b') hb
  have h1 := congrArg Sequent.antEF h; have h2 := congrArg Sequent.antIF h
  have h3 := congrArg Sequent.conIF h; have h4 := congrArg Sequent.conEF h
  simp only [substSequent_antEF, substSequent_antIF, substSequent_conIF,
    substSequent_conEF] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- Iterated substitution on an individual along a list of replacement pairs `(b, a)`. -/
def substIndList : List (Ind × Ind) → Ind → Ind
  | [], x => x
  | (b, a) :: ps, x => substIndList ps (substInd b a x)

@[simp] lemma substIndList_nil (x : Ind) : substIndList ([] : List (Ind × Ind)) x = x := by
  conv_lhs => unfold substIndList; rfl

@[simp] lemma substIndList_cons (b a : Ind) (ps : List (Ind × Ind)) (x : Ind) :
    substIndList ((b, a) :: ps) x = substIndList ps (substInd b a x) := by
  conv_lhs => unfold substIndList; rfl

/-- Iterated substitution on a concept along a list of replacement pairs `(b, a)`. -/
def substConceptList :
    List (Ind × Ind) → Concept CName RName Ind → Concept CName RName Ind
  | [], P => P
  | (b, a) :: ps, P => substConceptList ps (substConcept b a P)

@[simp] lemma substConceptList_nil (P : Concept CName RName Ind) :
    substConceptList ([] : List (Ind × Ind)) P = P := by
  conv_lhs => unfold substConceptList; rfl

@[simp] lemma substConceptList_cons (b a : Ind) (ps : List (Ind × Ind))
    (P : Concept CName RName Ind) :
    substConceptList ((b, a) :: ps) P = substConceptList ps (substConcept b a P) := by
  conv_lhs => unfold substConceptList; rfl

/-- Iterated substitution on an internal formula along a list of replacement pairs. -/
def substIFList : List (Ind × Ind) → IntFormula CName RName Ind → IntFormula CName RName Ind
  | [], X => X
  | (b, a) :: ps, X => substIFList ps (substIF b a X)

@[simp] lemma substIFList_nil (X : IntFormula CName RName Ind) :
    substIFList ([] : List (Ind × Ind)) X = X := by
  conv_lhs => unfold substIFList; rfl

@[simp] lemma substIFList_cons (b a : Ind) (ps : List (Ind × Ind))
    (X : IntFormula CName RName Ind) :
    substIFList ((b, a) :: ps) X = substIFList ps (substIF b a X) := by
  conv_lhs => unfold substIFList; rfl

/-- Iterated substitution on an external formula along a list of replacement pairs. -/
def substEFList :
    List (Ind × Ind) → ExtFormula CName RName Ind RelSym → ExtFormula CName RName Ind RelSym
  | [], F => F
  | (b, a) :: ps, F => substEFList ps (substEF b a F)

@[simp] lemma substEFList_nil (F : ExtFormula CName RName Ind RelSym) :
    substEFList ([] : List (Ind × Ind)) F = F := by
  conv_lhs => unfold substEFList; rfl

@[simp] lemma substEFList_cons (b a : Ind) (ps : List (Ind × Ind))
    (F : ExtFormula CName RName Ind RelSym) :
    substEFList ((b, a) :: ps) F = substEFList ps (substEF b a F) := by
  conv_lhs => unfold substEFList; rfl

/-- Iterated substitution on a sequent along a list of replacement pairs. -/
def substSequentList :
    List (Ind × Ind) → Sequent CName RName Ind RelSym → Sequent CName RName Ind RelSym
  | [], s => s
  | (b, a) :: ps, s => substSequentList ps (substSequent b a s)

@[simp] lemma substSequentList_nil (s : Sequent CName RName Ind RelSym) :
    substSequentList ([] : List (Ind × Ind)) s = s := by
  conv_lhs => unfold substSequentList; rfl

@[simp] lemma substSequentList_cons (b a : Ind) (ps : List (Ind × Ind))
    (s : Sequent CName RName Ind RelSym) :
    substSequentList ((b, a) :: ps) s = substSequentList ps (substSequent b a s) := by
  conv_lhs => unfold substSequentList; rfl

/-- Componentwise expansion of `substSequentList` on a 4-tuple sequent. -/
lemma substSequentList_mk (ps : List (Ind × Ind))
    (R Q : Multiset (ExtFormula CName RName Ind RelSym))
    (S P : Multiset (IntFormula CName RName Ind)) :
    substSequentList ps ⟨R, S, P, Q⟩ =
      ⟨R.map (substEFList ps), S.map (substIFList ps),
        P.map (substIFList ps), Q.map (substEFList ps)⟩ := by
  induction ps generalizing R S P Q with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨b, a⟩; simp only [substSequentList_cons]; rw [substSequent_mk, ih]
    ext1 <;> simp [Multiset.map_map]

/-- Iterated substitution fixes individuals not appearing as targets `p.2` in `ps`. -/
lemma substIndList_of_ne :
    ∀ (ps : List (Ind × Ind)) {x : Ind}, (∀ p ∈ ps, x ≠ p.2) → substIndList ps x = x
  | [], _, _ => by simp
  | (b, a) :: ps, x, hx => by
    simp only [substIndList_cons, substInd_of_ne (hx (b, a) List.mem_cons_self)]
    exact substIndList_of_ne ps (fun p hp => hx p (List.mem_cons_of_mem _ hp))

/-- Applying the list of pairs `(f' i, f i)` maps `f i₀` to `f' i₀` when `f` is injective and
its range is disjoint from `f'`. -/
lemma substIndList_ofFn_apply :
    ∀ {m : ℕ} (f' f : Fin m → Ind),
      Function.Injective f → (∀ i j, f' i ≠ f j) →
      ∀ i₀ : Fin m, substIndList (List.ofFn fun i => (f' i, f i)) (f i₀) = f' i₀
  | 0, _, _, _, _, i₀ => Fin.elim0 i₀
  | m + 1, f', f, hinj, hdisj, i₀ => by
    rw [List.ofFn_succ]; simp only [substIndList_cons]
    refine Fin.cases ?_ ?_ i₀
    · simp only [substInd_self]
      refine substIndList_of_ne _ fun p hp => ?_
      simp only [List.mem_ofFn] at hp; rcases hp with ⟨j, rfl⟩; exact hdisj 0 j.succ
    · intro j
      rw [substInd_of_ne (fun h => by have := hinj h; simp at this)]
      exact substIndList_ofFn_apply (fun k => f' k.succ) (fun k => f k.succ)
        (hinj.comp (Fin.succ_injective m)) (fun i k => hdisj i.succ k.succ) j

/-- Iterated substitution fixes concepts whose individuals do not appear as targets in `ps`. -/
lemma substConceptList_of_notMem :
    ∀ (ps : List (Ind × Ind)) {P : Concept CName RName Ind},
      (∀ p ∈ ps, p.2 ∉ indsConcept P) → substConceptList ps P = P
  | [], _, _ => by simp
  | (b, a) :: ps, P, hP => by
    simp only [substConceptList_cons, substConcept_of_notMem (hP (b, a) List.mem_cons_self)]
    exact substConceptList_of_notMem ps (fun p hp => hP p (List.mem_cons_of_mem _ hp))

/-- Iterated substitution fixes sequents whose individuals do not appear as targets in `ps`. -/
lemma substSequentList_of_notMem :
    ∀ (ps : List (Ind × Ind)) {s : Sequent CName RName Ind RelSym},
      (∀ p ∈ ps, p.2 ∉ indsSequent s) → substSequentList ps s = s
  | [], _, _ => by simp
  | (b, a) :: ps, s, hs => by
    simp only [substSequentList_cons, substSequent_of_notMem (hs (b, a) List.mem_cons_self)]
    exact substSequentList_of_notMem ps (fun p hp => hs p (List.mem_cons_of_mem _ hp))

/-- Action of `substEFList` on a role assertion. -/
lemma substEFList_role :
    ∀ (ps : List (Ind × Ind)) (r : Role RName) (x y : Ind),
      substEFList ps (.role r x y : ExtFormula CName RName Ind RelSym) =
        .role r (substIndList ps x) (substIndList ps y)
  | [], _, _, _ => by simp
  | (b, a) :: ps, r, x, y => by
    simp only [substEFList_cons, substEF_role, substIndList_cons]
    exact substEFList_role ps r (substInd b a x) (substInd b a y)

/-- Action of `substIFList` on an internal formula `⟨x, P⟩`. -/
lemma substIFList_mk :
    ∀ (ps : List (Ind × Ind)) (x : Ind) (P : Concept CName RName Ind),
      substIFList ps (⟨x, P⟩ : IntFormula CName RName Ind) =
        ⟨substIndList ps x, substConceptList ps P⟩
  | [], _, _ => by simp
  | (b, a) :: ps, x, P => by
    simp only [substIFList_cons, substIF_mk, substIndList_cons, substConceptList_cons]
    exact substIFList_mk ps (substInd b a x) (substConcept b a P)

/-- Commutation of `substEFList` with `DDAtom.evalSyntax`. -/
lemma substEFList_evalSyntax {l m : ℕ} :
    ∀ (ps : List (Ind × Ind)) (roles : List (Role RName)) (f : Fin m → Ind) (atom : DDAtom l m),
      substEFList ps (atom.evalSyntax (CName := CName) (RelSym := RelSym) roles f) =
        atom.evalSyntax roles (fun i => substIndList ps (f i))
  | [], _, _, _ => by simp
  | (b, a) :: ps, roles, f, atom => by
    simp only [substEFList_cons, substEF_evalSyntax, substIndList_cons]
    exact substEFList_evalSyntax ps roles (fun i => substInd b a (f i)) atom

/-- Commutation of `substEFList` with `ltEqList`. -/
lemma ltEqList_map_substEFList {m : ℕ} :
    ∀ (ps : List (Ind × Ind)) (b : Fin m → Ind),
      (ltEqList (CName := CName) (RName := RName) (RelSym := RelSym) b).map (substEFList ps) =
        ltEqList (fun i => substIndList ps (b i))
  | [], b => by
    have hid : (substEFList ([] : List (Ind × Ind)) :
        ExtFormula CName RName Ind RelSym → ExtFormula CName RName Ind RelSym) = id := by
      funext x; exact substEFList_nil x
    rw [hid, List.map_id]; simp only [substIndList_nil]
  | (c, d) :: ps, b => by
    simp only [substIndList_cons]
    have hcomp : (substEFList ((c, d) :: ps) :
        ExtFormula CName RName Ind RelSym → ExtFormula CName RName Ind RelSym) =
        substEFList ps ∘ substEF c d := by
      funext x; exact substEFList_cons c d ps x
    rw [hcomp, ← List.map_map, ltEqList_map_substEF]
    exact ltEqList_map_substEFList ps (fun i => substInd c d (b i))

/-- Iterating single height-preserving substitutions along a pair list `ps`. -/
lemma derivableLe_sub_list {cfg : CalcSpec RelSym} {m : ℕ}
    (step : ∀ {s' : Sequent CName RName Ind RelSym} (b' a' : Ind),
      DerivableLe cfg m s' → DerivableLe cfg m (substSequent b' a' s')) :
    ∀ (ps : List (Ind × Ind)) {s : Sequent CName RName Ind RelSym},
      DerivableLe cfg m s → DerivableLe cfg m (substSequentList ps s)
  | [], _, hd => by simpa using hd
  | (b', a') :: ps, _, hd => by
    simp only [substSequentList_cons]
    exact derivableLe_sub_list step ps (step b' a' hd)

/-- Context invariance for tuple replacement when `f i` is fresh in `⟨R, S, P, Q⟩`. -/
lemma substSequentList_base_parts {m : ℕ} (f' f : Fin m → Ind)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (hf : ∀ i, f i ∉ indsSequent ⟨R, S, P, Q⟩) :
    let ps := List.ofFn fun i => (f' i, f i)
    R.map (substEFList ps) = R ∧ S.map (substIFList ps) = S ∧
      P.map (substIFList ps) = P ∧ Q.map (substEFList ps) = Q := by
  intro ps
  have hfix : substSequentList ps ⟨R, S, P, Q⟩ = ⟨R, S, P, Q⟩ := by
    refine substSequentList_of_notMem ps fun p hp => ?_
    simp only [ps, List.mem_ofFn] at hp; rcases hp with ⟨i, rfl⟩; exact hf i
  have h1 := congrArg Sequent.antEF hfix; have h2 := congrArg Sequent.antIF hfix
  have h3 := congrArg Sequent.conIF hfix; have h4 := congrArg Sequent.conEF hfix
  rw [substSequentList_mk] at h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩

/-- Mapping iterated tuple substitution over `List.ofFn fun i => .role r x (f i)`. -/
lemma map_substEFList_ofFn_role {m : ℕ} (f' f : Fin m → Ind)
    (hinj : Function.Injective f) (hdisj : ∀ i j, f' i ≠ f j)
    (r : Role RName) (x : Ind) (hx : ∀ i, x ≠ f i) :
    (List.ofFn fun i : Fin m => (.role r x (f i) : ExtFormula CName RName Ind RelSym)).map
        (substEFList (List.ofFn fun i => (f' i, f i))) =
      List.ofFn fun i : Fin m => .role r x (f' i) := by
  rw [List.map_ofFn, List.ofFn_inj]; funext i
  simp only [Function.comp_def, substEFList_role]
  have hx' : substIndList (List.ofFn fun i => (f' i, f i)) x = x := by
    refine substIndList_of_ne _ fun p hp => ?_
    simp only [List.mem_ofFn] at hp; rcases hp with ⟨j, rfl⟩; exact hx j
  rw [hx', substIndList_ofFn_apply f' f hinj hdisj i]

/-- Mapping iterated tuple substitution over `List.ofFn fun i => ⟨f i, A⟩`. -/
lemma map_substIFList_ofFn_mk {m : ℕ} (f' f : Fin m → Ind)
    (hinj : Function.Injective f) (hdisj : ∀ i j, f' i ≠ f j)
    (A : Concept CName RName Ind) (hA : ∀ i, f i ∉ indsConcept A) :
    (List.ofFn fun i : Fin m => (⟨f i, A⟩ : IntFormula CName RName Ind)).map
        (substIFList (List.ofFn fun i => (f' i, f i))) =
      List.ofFn fun i : Fin m => ⟨f' i, A⟩ := by
  rw [List.map_ofFn, List.ofFn_inj]; funext i
  simp only [Function.comp_def, substIFList_mk]
  have hA' : substConceptList (List.ofFn fun i => (f' i, f i)) A = A := by
    refine substConceptList_of_notMem _ fun p hp => ?_
    simp only [List.mem_ofFn] at hp; rcases hp with ⟨j, rfl⟩; exact hA j
  rw [hA', substIndList_ofFn_apply f' f hinj hdisj i]

/-- Mapping iterated tuple substitution over `ltEqList f`. -/
lemma map_substEFList_ltEqList {m : ℕ} (f' f : Fin m → Ind)
    (hinj : Function.Injective f) (hdisj : ∀ i j, f' i ≠ f j) :
    (ltEqList (CName := CName) (RName := RName) (RelSym := RelSym) f).map
        (substEFList (List.ofFn fun i => (f' i, f i))) = ltEqList f' := by
  rw [ltEqList_map_substEFList]; congr 1; funext i
  exact substIndList_ofFn_apply f' f hinj hdisj i

/-- Mapping iterated tuple substitution over `atoms.map (DDAtom.evalSyntax roles f)`. -/
lemma map_substEFList_evalSyntax {l m : ℕ} (f' f : Fin m → Ind)
    (hinj : Function.Injective f) (hdisj : ∀ i j, f' i ≠ f j)
    (roles : List (Role RName)) (atoms : List (DDAtom l m)) :
    (atoms.map (DDAtom.evalSyntax (CName := CName) (RelSym := RelSym) roles f)).map
        (substEFList (List.ofFn fun i => (f' i, f i))) =
      atoms.map (DDAtom.evalSyntax roles f') := by
  rw [List.map_map, List.map_congr_left]
  intro atom _; simp only [Function.comp_def, substEFList_evalSyntax]
  congr 1; funext i; exact substIndList_ofFn_apply f' f hinj hdisj i

/-- Single substitution on `List.ofFn fun i => .role r x (f' i)` when `f'` avoids `a`. -/
lemma map_substEF_ofFn_role {m : ℕ} (b a : Ind) (f' : Fin m → Ind)
    (hf' : ∀ i, f' i ≠ a) (r : Role RName) (x : Ind) :
    (List.ofFn fun i : Fin m => (.role r x (f' i) : ExtFormula CName RName Ind RelSym)).map
        (substEF b a) = List.ofFn fun i : Fin m => .role r (substInd b a x) (f' i) := by
  rw [List.map_ofFn, List.ofFn_inj]; funext i; simp [substInd_of_ne (hf' i)]

/-- Single substitution on `List.ofFn fun i => ⟨f' i, A⟩` when `f'` avoids `a`. -/
lemma map_substIF_ofFn_mk {m : ℕ} (b a : Ind) (f' : Fin m → Ind)
    (hf' : ∀ i, f' i ≠ a) (A : Concept CName RName Ind) :
    (List.ofFn fun i : Fin m => (⟨f' i, A⟩ : IntFormula CName RName Ind)).map (substIF b a) =
      List.ofFn fun i : Fin m => ⟨f' i, substConcept b a A⟩ := by
  rw [List.map_ofFn, List.ofFn_inj]; funext i; simp [substInd_of_ne (hf' i)]

/-- Single substitution on `ltEqList f'` when `f'` avoids `a`. -/
lemma map_substEF_ltEqList {m : ℕ} (b a : Ind) (f' : Fin m → Ind)
    (hf' : ∀ i, f' i ≠ a) :
    (ltEqList (CName := CName) (RName := RName) (RelSym := RelSym) f').map (substEF b a) =
      ltEqList f' := by
  rw [ltEqList_map_substEF]; congr 1; funext i; exact substInd_of_ne (hf' i)

end SubstHelpers

/-! ### Height-Preserving Admissibility of Substitution (`sub`) -/

section Substitution

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq Ind] {cfg : CalcSpec RelSym}

/-- Lift a single-premise `Deriv` constructor into `DerivableLe`. -/
lemma derivableLe_step₁ {s₁ s₂ : Sequent CName RName Ind RelSym} {m h : ℕ}
    (hd : DerivableLe cfg m s₁) (f : Deriv cfg s₁ → Deriv cfg s₂)
    (hf : ∀ d : Deriv cfg s₁, (f d).height = d.height + 1) (hle : m + 1 ≤ h) :
    DerivableLe cfg h s₂ := by
  rcases (derivableLe_def _ _ _).mp hd with ⟨d, hd⟩
  exact (derivableLe_def _ _ _).mpr ⟨f d, by rw [hf d]; omega⟩

/-- Lift a two-premise `Deriv` constructor into `DerivableLe`. -/
lemma derivableLe_step₂ {s₁ s₂ s₃ : Sequent CName RName Ind RelSym} {m₁ m₂ h : ℕ}
    (hd₁ : DerivableLe cfg m₁ s₁) (hd₂ : DerivableLe cfg m₂ s₂)
    (f : Deriv cfg s₁ → Deriv cfg s₂ → Deriv cfg s₃)
    (hf : ∀ d₁ d₂, (f d₁ d₂).height = max d₁.height d₂.height + 1)
    (hle : max m₁ m₂ + 1 ≤ h) :
    DerivableLe cfg h s₃ := by
  rcases (derivableLe_def _ _ _).mp hd₁ with ⟨d₁, hd₁⟩
  rcases (derivableLe_def _ _ _).mp hd₂ with ⟨d₂, hd₂⟩
  exact (derivableLe_def _ _ _).mpr ⟨f d₁ d₂, by rw [hf d₁ d₂]; omega⟩

private lemma le_pairSup {m : ℕ} (f : (i j : Fin m) → i < j → ℕ)
    {i j : Fin m} (hij : i < j) :
    f i j hij ≤ Finset.univ.sup
      fun p : Fin m × Fin m => if h : p.1 < p.2 then f p.1 p.2 h else 0 := by
  have hle := Finset.le_sup (f := fun p : Fin m × Fin m =>
    if h : p.1 < p.2 then f p.1 p.2 h else 0) (Finset.mem_univ (i, j))
  simpa [hij] using hle

/-- Package an indexed family of height-bounded derivations under the supremum height bound. -/
lemma fam_le_sup {k : ℕ} {s : Fin k → Sequent CName RName Ind RelSym} {d_h : Fin k → ℕ}
    (hall : ∀ i, DerivableLe cfg (d_h i) (s i)) :
    ∃ d' : (i : Fin k) → Deriv cfg (s i), ∀ i, (d' i).height ≤ Finset.univ.sup d_h :=
  ⟨fun i => ((derivableLe_def _ _ _).mp (hall i)).choose,
   fun i => le_trans ((derivableLe_def _ _ _).mp (hall i)).choose_spec
     (Finset.le_sup (Finset.mem_univ i))⟩

/-- Package an ordered-pair family of height-bounded derivations under the supremum height bound. -/
lemma pair_le_sup {k : ℕ} {s : (i j : Fin k) → i < j → Sequent CName RName Ind RelSym}
    {d_h : (i j : Fin k) → i < j → ℕ}
    (hall : ∀ (i j : Fin k) (hij : i < j), DerivableLe cfg (d_h i j hij) (s i j hij)) :
    ∃ d' : (i j : Fin k) → (hij : i < j) → Deriv cfg (s i j hij),
      ∀ i j hij, (d' i j hij).height ≤ Finset.univ.sup
        (fun p : Fin k × Fin k => if h : p.1 < p.2 then d_h p.1 p.2 h else 0) :=
  ⟨fun i j hij => ((derivableLe_def _ _ _).mp (hall i j hij)).choose,
   fun i j hij => le_trans ((derivableLe_def _ _ _).mp (hall i j hij)).choose_spec
     (le_pairSup d_h hij)⟩

private lemma sub_ih {h : ℕ}
    (ih : ∀ m < h, ∀ (s : Sequent CName RName Ind RelSym) (b a : Ind),
      DerivableLe cfg m s → DerivableLe cfg m (substSequent b a s))
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    (d₀ : Deriv cfg ⟨R, S, P, Q⟩) (hlt : d₀.height < h) (b a : Ind) :
    DerivableLe cfg d₀.height ⟨R.map (substEF b a), S.map (substIF b a),
      P.map (substIF b a), Q.map (substEF b a)⟩ := by
  have h0 := ih d₀.height hlt _ b a d₀.toDerivableLe
  rwa [substSequent_mk] at h0

private lemma mRole (b a : Ind) {R : Multiset (ExtFormula CName RName Ind RelSym)}
    {r : Role RName} {x y : Ind} (h : .role r x y ∈ R) :
    .role r (substInd b a x) (substInd b a y) ∈ R.map (substEF b a) := by
  simpa using Multiset.mem_map_of_mem (substEF b a) h

private lemma mEq (b a : Ind) {R : Multiset (ExtFormula CName RName Ind RelSym)}
    {x y : Ind} (h : .eq x y ∈ R) :
    .eq (substInd b a x) (substInd b a y) ∈ R.map (substEF b a) := by
  simpa using Multiset.mem_map_of_mem (substEF b a) h

private lemma mIF (b a x : Ind) {P : Concept CName RName Ind}
    {S : Multiset (IntFormula CName RName Ind)} (h : ⟨x, P⟩ ∈ S) :
    ⟨substInd b a x, substConcept b a P⟩ ∈ S.map (substIF b a) := by
  simpa using Multiset.mem_map_of_mem (substIF b a) h

variable [Infinite Ind]

/-- Rename the fresh eigenvariable of a `gcir` premise outside `used` preserving height `≤ m`. -/
lemma rename_gcir_premise {m : ℕ}
    (step : ∀ {s' : Sequent CName RName Ind RelSym} (b' a' : Ind),
      DerivableLe cfg m s' → DerivableLe cfg m (substSequent b' a' s'))
    (used : Finset Ind) {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {c : Ind} {A B : Concept CName RName Ind}
    (hc : c ∉ indsSequent ⟨R, S, P, .gci A B ::ₘ Q⟩)
    {d : Deriv cfg ⟨R, ⟨c, A⟩ ::ₘ S, ⟨c, B⟩ ::ₘ P, Q⟩} (hd : d.height ≤ m) :
    ∃ c', c' ∉ used ∧ DerivableLe cfg m ⟨R, ⟨c', A⟩ ::ₘ S, ⟨c', B⟩ ::ₘ P, Q⟩ := by
  obtain ⟨c', hc'⟩ := exists_freshInd used
  obtain ⟨hc_ef, hc_base⟩ := notMem_indsSequent_cons_conEF hc
  simp only [indsEF_gci, Finset.mem_union, not_or] at hc_ef
  obtain ⟨hR, hS, hP, hQ⟩ := substEF_of_notMem_indsSequent (b' := c') hc_base
  have h1 := step c' c ((derivableLe_def _ _ _).mpr ⟨d, hd⟩)
  rw [substSequent_mk, Multiset.map_cons, Multiset.map_cons, substIF_mk, substIF_mk, substInd_self,
    substConcept_of_notMem hc_ef.1, substConcept_of_notMem hc_ef.2, hR, hS, hP, hQ] at h1
  exact ⟨c', hc', h1⟩

/-- Rename the fresh eigenvariable of an `exl` premise outside `used` preserving height `≤ m`. -/
lemma rename_exl_premise {m : ℕ}
    (step : ∀ {s' : Sequent CName RName Ind RelSym} (b' a' : Ind),
      DerivableLe cfg m s' → DerivableLe cfg m (substSequent b' a' s'))
    (used : Finset Ind) {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {r : Role RName} {x c : Ind}
    {A : Concept CName RName Ind} (hc : c ∉ indsSequent ⟨R, ⟨x, .ex r A⟩ ::ₘ S, P, Q⟩)
    {d : Deriv cfg ⟨.role r x c ::ₘ R, ⟨c, A⟩ ::ₘ S, P, Q⟩} (hd : d.height ≤ m) :
    ∃ c', c' ∉ used ∧ DerivableLe cfg m ⟨.role r x c' ::ₘ R, ⟨c', A⟩ ::ₘ S, P, Q⟩ := by
  obtain ⟨c', hc'⟩ := exists_freshInd used
  obtain ⟨hc_if, hc_base⟩ := notMem_indsSequent_cons_antIF hc
  simp only [indsIF_def, indsConcept_ex, Finset.mem_insert, not_or] at hc_if
  obtain ⟨hR, hS, hP, hQ⟩ := substEF_of_notMem_indsSequent (b' := c') hc_base
  have h1 := step c' c ((derivableLe_def _ _ _).mpr ⟨d, hd⟩)
  rw [substSequent_mk, Multiset.map_cons, Multiset.map_cons, substEF_role, substIF_mk,
    substInd_self, substInd_of_ne (Ne.symm hc_if.1), substConcept_of_notMem hc_if.2,
    hR, hS, hP, hQ] at h1
  exact ⟨c', hc', h1⟩

/-- Rename the fresh eigenvariable of an `allr` premise outside `used` preserving height `≤ m`. -/
lemma rename_allr_premise {m : ℕ}
    (step : ∀ {s' : Sequent CName RName Ind RelSym} (b' a' : Ind),
      DerivableLe cfg m s' → DerivableLe cfg m (substSequent b' a' s'))
    (used : Finset Ind) {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {r : Role RName} {x c : Ind}
    {A : Concept CName RName Ind} (hc : c ∉ indsSequent ⟨R, S, ⟨x, .all r A⟩ ::ₘ P, Q⟩)
    {d : Deriv cfg ⟨.role r x c ::ₘ R, S, ⟨c, A⟩ ::ₘ P, Q⟩} (hd : d.height ≤ m) :
    ∃ c', c' ∉ used ∧ DerivableLe cfg m ⟨.role r x c' ::ₘ R, S, ⟨c', A⟩ ::ₘ P, Q⟩ := by
  obtain ⟨c', hc'⟩ := exists_freshInd used
  obtain ⟨hc_if, hc_base⟩ := notMem_indsSequent_cons_conIF hc
  simp only [indsIF_def, indsConcept_all, Finset.mem_insert, not_or] at hc_if
  obtain ⟨hR, hS, hP, hQ⟩ := substEF_of_notMem_indsSequent (b' := c') hc_base
  have h1 := step c' c ((derivableLe_def _ _ _).mpr ⟨d, hd⟩)
  rw [substSequent_mk, Multiset.map_cons, Multiset.map_cons, substEF_role, substIF_mk,
    substInd_self, substInd_of_ne (Ne.symm hc_if.1), substConcept_of_notMem hc_if.2,
    hR, hS, hP, hQ] at h1
  exact ⟨c', hc', h1⟩

/-- Rename the fresh eigenvariable of a `compl` premise outside `used` preserving height `≤ m`. -/
lemma rename_compl_premise {m : ℕ}
    (step : ∀ {s' : Sequent CName RName Ind RelSym} (b' a' : Ind),
      DerivableLe cfg m s' → DerivableLe cfg m (substSequent b' a' s'))
    (used : Finset Ind) {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {r s₀ : RoleExpr RName} {x c z : Ind}
    (hc : c ∉ indsSequent ⟨.comp r s₀ x z ::ₘ R, S, P, Q⟩)
    {d : Deriv cfg ⟨mkRoleAtom r x c ::ₘ mkRoleAtom s₀ c z ::ₘ R, S, P, Q⟩} (hd : d.height ≤ m) :
    ∃ c', c' ∉ used ∧
      DerivableLe cfg m ⟨mkRoleAtom r x c' ::ₘ mkRoleAtom s₀ c' z ::ₘ R, S, P, Q⟩ := by
  obtain ⟨c', hc'⟩ := exists_freshInd used
  obtain ⟨hc_ef, hc_base⟩ := notMem_indsSequent_cons_antEF hc
  simp only [indsEF_comp, Finset.mem_insert, Finset.mem_singleton, not_or] at hc_ef
  obtain ⟨hR, hS, hP, hQ⟩ := substEF_of_notMem_indsSequent (b' := c') hc_base
  have h1 := step c' c ((derivableLe_def _ _ _).mpr ⟨d, hd⟩)
  rw [substSequent_mk, Multiset.map_cons, Multiset.map_cons, substEF_mkRoleAtom,
    substEF_mkRoleAtom, substInd_self, substInd_of_ne (Ne.symm hc_ef.1),
    substInd_of_ne (Ne.symm hc_ef.2), hR, hS, hP, hQ] at h1
  exact ⟨c', hc', h1⟩

/-- Rename the pair of distinct eigenvariables of a `criar` premise outside `used`. -/
lemma rename_criar_premise {m : ℕ}
    (step : ∀ {s' : Sequent CName RName Ind RelSym} (b' a' : Ind),
      DerivableLe cfg m s' → DerivableLe cfg m (substSequent b' a' s'))
    (used : Finset Ind) {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)} {lhs : RoleExpr RName} {rhs : Role RName}
    {x y : Ind} (hne : x ≠ y)
    (hx : x ∉ indsSequent ⟨R, S, P, .cria lhs rhs ::ₘ Q⟩)
    (hy : y ∉ indsSequent ⟨R, S, P, .cria lhs rhs ::ₘ Q⟩)
    {d : Deriv cfg ⟨mkRoleAtom lhs x y ::ₘ R, S, P, .role rhs x y ::ₘ Q⟩} (hd : d.height ≤ m) :
    ∃ x' y', x' ≠ y' ∧ x' ∉ used ∧ y' ∉ used ∧
      DerivableLe cfg m ⟨mkRoleAtom lhs x' y' ::ₘ R, S, P, .role rhs x' y' ::ₘ Q⟩ := by
  obtain ⟨x', y', hne', hx', hy'⟩ := exists_freshPair (used ∪ {x, y})
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hx' hy'
  obtain ⟨hRx, hSx, hPx, hQx⟩ :=
    substEF_of_notMem_indsSequent (b' := x') (notMem_indsSequent_cons_conEF hx).2
  obtain ⟨hRy, hSy, hPy, hQy⟩ :=
    substEF_of_notMem_indsSequent (b' := y') (notMem_indsSequent_cons_conEF hy).2
  have h1 := step x' x ((derivableLe_def _ _ _).mpr ⟨d, hd⟩)
  rw [substSequent_mk, Multiset.map_cons, Multiset.map_cons, substEF_mkRoleAtom, substEF_role,
    substInd_self, substInd_of_ne hne.symm, hRx, hSx, hPx, hQx] at h1
  have h2 := step y' y h1
  rw [substSequent_mk, Multiset.map_cons, Multiset.map_cons, substEF_mkRoleAtom, substEF_role,
    substInd_self, substInd_of_ne hx'.2.2, hRy, hSy, hPy, hQy] at h2
  exact ⟨x', y', hne', hx'.1, hy'.1, h2⟩

private lemma rename_tuple_with {m k : ℕ}
    (step : ∀ {s' : Sequent CName RName Ind RelSym} (b' a' : Ind),
      DerivableLe cfg m s' → DerivableLe cfg m (substSequent b' a' s'))
    (used : Finset Ind)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {f : Fin k → Ind} (hf_base : ∀ i, f i ∉ indsSequent ⟨R, S, P, Q⟩)
    (R_pre Q_pre : (Fin k → Ind) → Multiset (ExtFormula CName RName Ind RelSym))
    (S_pre P_pre : (Fin k → Ind) → Multiset (IntFormula CName RName Ind))
    (hR_pre : ∀ f', (∀ i j, f' i ≠ f j) →
      (R_pre f).map (substEFList (List.ofFn fun i => (f' i, f i))) = R_pre f')
    (hS_pre : ∀ f', (∀ i j, f' i ≠ f j) →
      (S_pre f).map (substIFList (List.ofFn fun i => (f' i, f i))) = S_pre f')
    (hP_pre : ∀ f', (∀ i j, f' i ≠ f j) →
      (P_pre f).map (substIFList (List.ofFn fun i => (f' i, f i))) = P_pre f')
    (hQ_pre : ∀ f', (∀ i j, f' i ≠ f j) →
      (Q_pre f).map (substEFList (List.ofFn fun i => (f' i, f i))) = Q_pre f')
    (hd : DerivableLe cfg m ⟨R_pre f + R, S_pre f + S, P_pre f + P, Q_pre f + Q⟩) :
    ∃ f' : Fin k → Ind, Function.Injective f' ∧ (∀ i, f' i ∉ used) ∧
      DerivableLe cfg m ⟨R_pre f' + R, S_pre f' + S, P_pre f' + P, Q_pre f' + Q⟩ := by
  obtain ⟨f', hinj', hf'_u, hdisj⟩ := exists_freshTuple_disjoint used f
  obtain ⟨hR, hS, hP, hQ⟩ := substSequentList_base_parts f' f hf_base
  have h1 := derivableLe_sub_list step (List.ofFn fun i => (f' i, f i)) hd
  rw [substSequentList_mk] at h1
  simp only [Multiset.map_add, hR, hS, hP, hQ,
    hR_pre f' hdisj, hS_pre f' hdisj, hP_pre f' hdisj, hQ_pre f' hdisj] at h1
  exact ⟨f', hinj', hf'_u, h1⟩

/-- Rename the injective eigenvariable tuple of a `ddrr` premise outside `used`. -/
lemma rename_ddrr_step {m : ℕ}
    (step : ∀ {s' : Sequent CName RName Ind RelSym} (b' a' : Ind),
      DerivableLe cfg m s' → DerivableLe cfg m (substSequent b' a' s'))
    (used : Finset Ind)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {roles : List (Role RName)} {sch : DDRSchema} {f : Fin sch.varCount → Ind}
    (hinj : Function.Injective f) (hf_base : ∀ i, f i ∉ indsSequent ⟨R, S, P, Q⟩)
    {d : Deriv cfg ⟨Multiset.ofList (sch.ant.map (DDAtom.evalSyntax roles f)) + R, S, P,
      Multiset.ofList (sch.con.map (DDAtom.evalSyntax roles f)) + Q⟩}
    (hd : d.height ≤ m) :
    ∃ f' : Fin sch.varCount → Ind, Function.Injective f' ∧ (∀ i, f' i ∉ used) ∧
      DerivableLe cfg m ⟨Multiset.ofList (sch.ant.map (DDAtom.evalSyntax roles f')) + R, S, P,
        Multiset.ofList (sch.con.map (DDAtom.evalSyntax roles f')) + Q⟩ := by
  have hd' : DerivableLe cfg m
      ⟨Multiset.ofList (sch.ant.map (DDAtom.evalSyntax roles f)) + R, 0 + S, 0 + P,
        Multiset.ofList (sch.con.map (DDAtom.evalSyntax roles f)) + Q⟩ := by
    simpa only [zero_add] using (derivableLe_def _ _ _).mpr ⟨d, hd⟩
  simpa only [zero_add] using rename_tuple_with step used hf_base
    (fun g => Multiset.ofList (sch.ant.map (DDAtom.evalSyntax roles g)))
    (fun g => Multiset.ofList (sch.con.map (DDAtom.evalSyntax roles g)))
    (fun _ => 0) (fun _ => 0)
    (fun f' hdisj => by rw [Multiset.map_coe, map_substEFList_evalSyntax f' f hinj hdisj])
    (fun _ _ => by simp) (fun _ _ => by simp)
    (fun f' hdisj => by rw [Multiset.map_coe, map_substEFList_evalSyntax f' f hinj hdisj])
    hd'

/-- Rename the injective eigenvariable tuple of a qualified number-restriction premise. -/
lemma rename_qualNum_premise {m k : ℕ}
    (step : ∀ {s' : Sequent CName RName Ind RelSym} (b' a' : Ind),
      DerivableLe cfg m s' → DerivableLe cfg m (substSequent b' a' s'))
    (used : Finset Ind)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {r : Role RName} {x : Ind} {A : Concept CName RName Ind} {f : Fin k → Ind}
    (hinj : Function.Injective f) (hx : ∀ i, x ≠ f i) (hA : ∀ i, f i ∉ indsConcept A)
    (hf_base : ∀ i, f i ∉ indsSequent ⟨R, S, P, Q⟩)
    {d : Deriv cfg ⟨Multiset.ofList (List.ofFn fun i : Fin k => .role r x (f i)) + R,
      Multiset.ofList (List.ofFn fun i : Fin k => ⟨f i, A⟩) + S, P,
      Multiset.ofList (ltEqList f) + Q⟩}
    (hd : d.height ≤ m) :
    ∃ f' : Fin k → Ind, Function.Injective f' ∧ (∀ i, f' i ∉ used) ∧
      DerivableLe cfg m
        ⟨Multiset.ofList (List.ofFn fun i : Fin k => .role r x (f' i)) + R,
          Multiset.ofList (List.ofFn fun i : Fin k => ⟨f' i, A⟩) + S, P,
          Multiset.ofList (ltEqList f') + Q⟩ := by
  have hd' : DerivableLe cfg m
      ⟨Multiset.ofList (List.ofFn fun i : Fin k => .role r x (f i)) + R,
        Multiset.ofList (List.ofFn fun i : Fin k => ⟨f i, A⟩) + S, 0 + P,
        Multiset.ofList (ltEqList f) + Q⟩ := by
    simpa only [zero_add] using (derivableLe_def _ _ _).mpr ⟨d, hd⟩
  simpa only [zero_add] using rename_tuple_with step used hf_base
    (fun g => Multiset.ofList (List.ofFn fun i : Fin k => ExtFormula.role r x (g i)))
    (fun g => Multiset.ofList (ltEqList g))
    (fun g => Multiset.ofList (List.ofFn fun i : Fin k => IntFormula.mk (g i) A)) (fun _ => 0)
    (fun f' hdisj => by rw [Multiset.map_coe, map_substEFList_ofFn_role f' f hinj hdisj r x hx])
    (fun f' hdisj => by rw [Multiset.map_coe, map_substIFList_ofFn_mk f' f hinj hdisj A hA])
    (fun _ _ => by simp)
    (fun f' hdisj => by rw [Multiset.map_coe, map_substEFList_ltEqList f' f hinj hdisj])
    hd'

/-- Rename the injective eigenvariable tuple of an unqualified number-restriction premise. -/
lemma rename_unqualNum_premise {m k : ℕ}
    (step : ∀ {s' : Sequent CName RName Ind RelSym} (b' a' : Ind),
      DerivableLe cfg m s' → DerivableLe cfg m (substSequent b' a' s'))
    (used : Finset Ind)
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {r : Role RName} {x : Ind} {f : Fin k → Ind}
    (hinj : Function.Injective f) (hx : ∀ i, x ≠ f i)
    (hf_base : ∀ i, f i ∉ indsSequent ⟨R, S, P, Q⟩)
    {d : Deriv cfg ⟨Multiset.ofList (List.ofFn fun i : Fin k => .role r x (f i)) + R, S, P,
      Multiset.ofList (ltEqList f) + Q⟩}
    (hd : d.height ≤ m) :
    ∃ f' : Fin k → Ind, Function.Injective f' ∧ (∀ i, f' i ∉ used) ∧
      DerivableLe cfg m
        ⟨Multiset.ofList (List.ofFn fun i : Fin k => .role r x (f' i)) + R, S, P,
          Multiset.ofList (ltEqList f') + Q⟩ := by
  have hd' : DerivableLe cfg m
      ⟨Multiset.ofList (List.ofFn fun i : Fin k => .role r x (f i)) + R, 0 + S, 0 + P,
        Multiset.ofList (ltEqList f) + Q⟩ := by
    simpa only [zero_add] using (derivableLe_def _ _ _).mpr ⟨d, hd⟩
  simpa only [zero_add] using rename_tuple_with step used hf_base
    (fun g => Multiset.ofList (List.ofFn fun i : Fin k => ExtFormula.role r x (g i)))
    (fun g => Multiset.ofList (ltEqList g)) (fun _ => 0) (fun _ => 0)
    (fun f' hdisj => by rw [Multiset.map_coe, map_substEFList_ofFn_role f' f hinj hdisj r x hx])
    (fun _ _ => by simp) (fun _ _ => by simp)
    (fun f' hdisj => by rw [Multiset.map_coe, map_substEFList_ltEqList f' f hinj hdisj])
    hd'

private lemma sub_qualNum_step {h m₀ k : ℕ} (hm₀ : m₀ < h)
    (ih : ∀ m < h, ∀ (s : Sequent CName RName Ind RelSym) (b a : Ind),
      DerivableLe cfg m s → DerivableLe cfg m (substSequent b a s))
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {r : Role RName} {x : Ind} {A : Concept CName RName Ind} {f : Fin k → Ind}
    (used : Finset Ind) (b a : Ind) (hinj : Function.Injective f) (hx : ∀ i, x ≠ f i)
    (hA : ∀ i, f i ∉ indsConcept A) (hf_base : ∀ i, f i ∉ indsSequent ⟨R, S, P, Q⟩)
    {d₀ : Deriv cfg ⟨Multiset.ofList (List.ofFn fun i : Fin k => .role r x (f i)) + R,
      Multiset.ofList (List.ofFn fun i : Fin k => ⟨f i, A⟩) + S, P,
      Multiset.ofList (ltEqList f) + Q⟩} (hd₀ : d₀.height ≤ m₀) :
    ∃ f' : Fin k → Ind, Function.Injective f' ∧
      (∀ i, f' i ≠ a ∧ f' i ≠ b ∧ f' i ∉ used) ∧
      DerivableLe cfg m₀
        ⟨Multiset.ofList (List.ofFn fun i : Fin k => .role r (substInd b a x) (f' i)) +
            R.map (substEF b a),
          Multiset.ofList (List.ofFn fun i : Fin k => ⟨f' i, substConcept b a A⟩) +
            S.map (substIF b a),
          P.map (substIF b a),
          Multiset.ofList (ltEqList f') + Q.map (substEF b a)⟩ := by
  obtain ⟨f', hinj', hf', h1⟩ := rename_qualNum_premise
    (fun {s'} b' a' hs' => ih m₀ hm₀ s' b' a' hs')
    (insert a (insert b used)) hinj hx hA hf_base hd₀
  simp only [Finset.mem_insert, not_or] at hf'
  have h2 := ih m₀ hm₀ _ b a h1
  rw [substSequent_mk] at h2
  simp only [Multiset.map_add, Multiset.map_coe,
    map_substEF_ofFn_role b a f' (fun i => (hf' i).1),
    map_substIF_ofFn_mk b a f' (fun i => (hf' i).1),
    map_substEF_ltEqList b a f' (fun i => (hf' i).1)] at h2
  exact ⟨f', hinj', hf', h2⟩

private lemma sub_unqualNum_step {h m₀ k : ℕ} (hm₀ : m₀ < h)
    (ih : ∀ m < h, ∀ (s : Sequent CName RName Ind RelSym) (b a : Ind),
      DerivableLe cfg m s → DerivableLe cfg m (substSequent b a s))
    {R Q : Multiset (ExtFormula CName RName Ind RelSym)}
    {S P : Multiset (IntFormula CName RName Ind)}
    {r : Role RName} {x : Ind} {f : Fin k → Ind}
    (used : Finset Ind) (b a : Ind) (hinj : Function.Injective f) (hx : ∀ i, x ≠ f i)
    (hf_base : ∀ i, f i ∉ indsSequent ⟨R, S, P, Q⟩)
    {d₀ : Deriv cfg ⟨Multiset.ofList (List.ofFn fun i : Fin k => .role r x (f i)) + R, S, P,
      Multiset.ofList (ltEqList f) + Q⟩} (hd₀ : d₀.height ≤ m₀) :
    ∃ f' : Fin k → Ind, Function.Injective f' ∧
      (∀ i, f' i ≠ a ∧ f' i ≠ b ∧ f' i ∉ used) ∧
      DerivableLe cfg m₀
        ⟨Multiset.ofList (List.ofFn fun i : Fin k => .role r (substInd b a x) (f' i)) +
            R.map (substEF b a),
          S.map (substIF b a), P.map (substIF b a),
          Multiset.ofList (ltEqList f') + Q.map (substEF b a)⟩ := by
  obtain ⟨f', hinj', hf', h1⟩ := rename_unqualNum_premise
    (fun {s'} b' a' hs' => ih m₀ hm₀ s' b' a' hs')
    (insert a (insert b used)) hinj hx hf_base hd₀
  simp only [Finset.mem_insert, not_or] at hf'
  have h2 := ih m₀ hm₀ _ b a h1
  rw [substSequent_mk] at h2
  simp only [Multiset.map_add, Multiset.map_coe,
    map_substEF_ofFn_role b a f' (fun i => (hf' i).1),
    map_substEF_ltEqList b a f' (fun i => (hf' i).1)] at h2
  exact ⟨f', hinj', hf', h2⟩

private lemma derivableLe_sub_aux {h : ℕ} {s : Sequent CName RName Ind RelSym} {b a : Ind}
    (hd : DerivableLe cfg h s) : DerivableLe cfg h (substSequent b a s) := by
  refine Nat.strong_induction_on
    (motive := fun k => ∀ (s : Sequent CName RName Ind RelSym) (b a : Ind),
      DerivableLe cfg k s → DerivableLe cfg k (substSequent b a s))
    h (fun h ih s b a hd => ?_) s b a hd
  rw [derivableLe_def] at hd; rcases hd with ⟨d, hd⟩
  cases d with
  | idc hL hR =>
    rw [substSequent_mk]
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.idc (by simpa using mIF b a _ hL) (by simpa using mIF b a _ hR), by simp⟩
  | idrRole hL hR =>
    rw [substSequent_mk]
    exact (derivableLe_def _ _ _).mpr ⟨Deriv.idrRole (mRole b a hL) (mRole b a hR), by simp⟩
  | idrEq heq hL hR =>
    rw [substSequent_mk]
    exact (derivableLe_def _ _ _).mpr ⟨Deriv.idrEq heq (mEq b a hL) (mEq b a hR), by simp⟩
  | botl hmem =>
    rw [substSequent_mk]
    exact (derivableLe_def _ _ _).mpr ⟨Deriv.botl (by simpa using mIF b a _ hmem), by simp⟩
  | topr hmem =>
    rw [substSequent_mk]
    exact (derivableLe_def _ _ _).mpr ⟨Deriv.topr (by simpa using mIF b a _ hmem), by simp⟩
  | nomrii hnom hmem =>
    rw [substSequent_mk]
    exact (derivableLe_def _ _ _).mpr ⟨Deriv.nomrii hnom (by simpa using mIF b a _ hmem), by simp⟩
  | eqr heq hmem =>
    rw [substSequent_mk]
    exact (derivableLe_def _ _ _).mpr ⟨Deriv.eqr heq (mEq b a hmem), by simp⟩
  | univr huniv hmem =>
    rw [substSequent_mk]
    exact (derivableLe_def _ _ _).mpr ⟨Deriv.univr huniv (mRole b a hmem), by simp⟩
  | botr d₀ =>
    rw [height_botr] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substIF_mk, substConcept_bot] at hs
    rw [substSequent_mk]; exact derivableLe_step₁ hs Deriv.botr height_botr hd
  | topl d₀ =>
    rw [height_topl] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substIF_mk, substConcept_top] at hs
    rw [substSequent_mk]; exact derivableLe_step₁ hs Deriv.topl height_topl hd
  | negl d₀ =>
    rw [height_negl] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substIF_mk] at hs
    rw [substSequent_mk, Multiset.map_cons, substIF_mk, substConcept_neg]
    exact derivableLe_step₁ hs Deriv.negl height_negl hd
  | negr d₀ =>
    rw [height_negr] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substIF_mk] at hs
    rw [substSequent_mk, Multiset.map_cons, substIF_mk, substConcept_neg]
    exact derivableLe_step₁ hs Deriv.negr height_negr hd
  | disl d₁ d₂ =>
    rw [height_disl] at hd
    have hs₁ := sub_ih ih d₁ (by omega) b a; have hs₂ := sub_ih ih d₂ (by omega) b a
    rw [Multiset.map_cons, substIF_mk] at hs₁ hs₂
    rw [substSequent_mk, Multiset.map_cons, substIF_mk, substConcept_dis]
    exact derivableLe_step₂ hs₁ hs₂ Deriv.disl height_disl hd
  | disr d₀ =>
    rw [height_disr] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, Multiset.map_cons, substIF_mk, substIF_mk] at hs
    rw [substSequent_mk, Multiset.map_cons, substIF_mk, substConcept_dis]
    exact derivableLe_step₁ hs Deriv.disr height_disr hd
  | conl d₀ =>
    rw [height_conl] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, Multiset.map_cons, substIF_mk, substIF_mk] at hs
    rw [substSequent_mk, Multiset.map_cons, substIF_mk, substConcept_con]
    exact derivableLe_step₁ hs Deriv.conl height_conl hd
  | conr d₁ d₂ =>
    rw [height_conr] at hd
    have hs₁ := sub_ih ih d₁ (by omega) b a; have hs₂ := sub_ih ih d₂ (by omega) b a
    rw [Multiset.map_cons, substIF_mk] at hs₁ hs₂
    rw [substSequent_mk, Multiset.map_cons, substIF_mk, substConcept_con]
    exact derivableLe_step₂ hs₁ hs₂ Deriv.conr height_conr hd
  | @gcil R Q S P x A B hgci d₁ d₂ =>
    rw [height_gcil] at hd
    have hs₁ := sub_ih ih d₁ (by omega) b a; have hs₂ := sub_ih ih d₂ (by omega) b a
    rw [Multiset.map_cons, substIF_mk] at hs₁ hs₂
    have hgci' : .gci (substConcept b a A) (substConcept b a B) ∈ R.map (substEF b a) := by
      simpa using Multiset.mem_map_of_mem (substEF b a) hgci
    rw [substSequent_mk]
    exact derivableLe_step₂ hs₁ hs₂ (Deriv.gcil hgci') (height_gcil hgci') hd
  | @gcir R Q S P c A B hc d₀ =>
    rw [height_gcir] at hd
    let s_concl : Sequent CName RName Ind RelSym := ⟨R, S, P, .gci A B ::ₘ Q⟩
    obtain ⟨c', hc', h₁⟩ := rename_gcir_premise
      (fun {s'} b' a' hs' => ih d₀.height (by omega) s' b' a' hs')
      (insert a (insert b (indsSequent s_concl))) hc le_rfl
    simp only [Finset.mem_insert, not_or] at hc'
    have h₂ := ih d₀.height (by omega) _ b a h₁
    rw [substSequent_mk, Multiset.map_cons, Multiset.map_cons, substIF_mk, substIF_mk,
      substInd_of_ne hc'.1] at h₂
    have hc'_sub := notMem_indsSequent_subst (a := a) hc'.2.1 hc'.2.2
    rw [substSequent_mk, Multiset.map_cons, substEF_gci] at hc'_sub ⊢
    exact derivableLe_step₁ h₂ (Deriv.gcir hc'_sub) (height_gcir hc'_sub) hd
  | @exl R Q S P r x c A hc d₀ =>
    rw [height_exl] at hd
    let s_concl : Sequent CName RName Ind RelSym := ⟨R, ⟨x, .ex r A⟩ ::ₘ S, P, Q⟩
    obtain ⟨c', hc', h₁⟩ := rename_exl_premise
      (fun {s'} b' a' hs' => ih d₀.height (by omega) s' b' a' hs')
      (insert a (insert b (indsSequent s_concl))) hc le_rfl
    simp only [Finset.mem_insert, not_or] at hc'
    have h₂ := ih d₀.height (by omega) _ b a h₁
    rw [substSequent_mk, Multiset.map_cons, Multiset.map_cons, substEF_role, substIF_mk,
      substInd_of_ne hc'.1] at h₂
    have hc'_sub := notMem_indsSequent_subst (a := a) hc'.2.1 hc'.2.2
    rw [substSequent_mk, Multiset.map_cons, substIF_mk, substConcept_ex] at hc'_sub ⊢
    exact derivableLe_step₁ h₂ (Deriv.exl hc'_sub) (height_exl hc'_sub) hd
  | exr hr hA d₀ =>
    rw [height_exr] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substIF_mk] at hs
    have hA' := mIF b a _ hA; simp only [substConcept_ex] at hA'
    rw [substSequent_mk]
    exact derivableLe_step₁ hs (Deriv.exr (mRole b a hr) hA')
      (height_exr (mRole b a hr) hA') hd
  | alll hr hA d₀ =>
    rw [height_alll] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substIF_mk] at hs
    have hA' := mIF b a _ hA; simp only [substConcept_all] at hA'
    rw [substSequent_mk]
    exact derivableLe_step₁ hs (Deriv.alll (mRole b a hr) hA')
      (height_alll (mRole b a hr) hA') hd
  | @allr R Q S P r x c A hc d₀ =>
    rw [height_allr] at hd
    let s_concl : Sequent CName RName Ind RelSym := ⟨R, S, ⟨x, .all r A⟩ ::ₘ P, Q⟩
    obtain ⟨c', hc', h₁⟩ := rename_allr_premise
      (fun {s'} b' a' hs' => ih d₀.height (by omega) s' b' a' hs')
      (insert a (insert b (indsSequent s_concl))) hc le_rfl
    simp only [Finset.mem_insert, not_or] at hc'
    have h₂ := ih d₀.height (by omega) _ b a h₁
    rw [substSequent_mk, Multiset.map_cons, Multiset.map_cons, substEF_role, substIF_mk,
      substInd_of_ne hc'.1] at h₂
    have hc'_sub := notMem_indsSequent_subst (a := a) hc'.2.1 hc'.2.2
    rw [substSequent_mk, Multiset.map_cons, substIF_mk, substConcept_all] at hc'_sub ⊢
    exact derivableLe_step₁ h₂ (Deriv.allr hc'_sub) (height_allr hc'_sub) hd
  | @ddrl R Q S P rel roles sch f hsch hlen hrra hant d₀ =>
    obtain ⟨d', hm⟩ := fam_le_sup (d_h := fun i => (d₀ i).height) fun i => by
      have hsub := sub_ih ih (d₀ i) (lt_of_lt_of_le (height_ddrl_lt hsch hlen hrra hant d₀ i) hd)
        b a
      rwa [Multiset.map_cons, substEF_evalSyntax] at hsub
    rw [height_ddrl] at hd
    have hrra' : .rra rel roles ∈ R.map (substEF b a) := by
      simpa using Multiset.mem_map_of_mem (substEF b a) hrra
    have hant' : ∀ x ∈ sch.ant, x.evalSyntax roles (fun k => substInd b a (f k)) ∈
        R.map (substEF b a) := fun x hx => by
      have hm := Multiset.mem_map_of_mem (substEF b a) (hant x hx); rwa [substEF_evalSyntax] at hm
    rw [substSequent_mk]
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.ddrl hsch hlen hrra' hant' d',
        le_trans (height_ddrl_le hsch hlen hrra' hant' d' hm) hd⟩
  | @ddrr R Q S P rel roles sch f hsch hlen hinj hf d₀ =>
    rw [height_ddrr] at hd
    let s_concl : Sequent CName RName Ind RelSym := ⟨R, S, P, .rra rel roles ::ₘ Q⟩
    obtain ⟨f', hinj', hf', h1⟩ := rename_ddrr_step
      (fun {s'} b' a' hs' => ih d₀.height (by omega) s' b' a' hs')
      (insert a (insert b (indsSequent s_concl))) hinj
      (fun i => (notMem_indsSequent_cons_conEF (hf i)).2) le_rfl
    simp only [Finset.mem_insert, not_or] at hf'
    have hmap2 : ∀ l : List (DDAtom sch.roleArity sch.varCount),
        (l.map (DDAtom.evalSyntax (CName := CName) (RelSym := RelSym) roles f')).map
            (substEF b a) =
          l.map (DDAtom.evalSyntax roles f') := fun l => by
      rw [List.map_map, List.map_congr_left]
      intro atom _; simp only [Function.comp_def, substEF_evalSyntax]
      congr 1; funext i; exact substInd_of_ne (hf' i).1
    have h₂ := ih d₀.height (by omega) _ b a h1
    rw [substSequent_mk] at h₂; simp only [Multiset.map_add, Multiset.map_coe, hmap2] at h₂
    have hf'_sub : ∀ i, f' i ∉ indsSequent (substSequent b a s_concl) :=
      fun i => notMem_indsSequent_subst (hf' i).2.1 (hf' i).2.2
    rw [substSequent_mk, Multiset.map_cons, substEF_rra] at hf'_sub ⊢
    exact derivableLe_step₁ h₂ (Deriv.ddrr hsch hlen hinj' hf'_sub)
      (height_ddrr hsch hlen hinj' hf'_sub) hd
  | @compl hcomp R Q S P r s₀ x c z hc d₀ =>
    rw [height_compl] at hd
    let s_concl : Sequent CName RName Ind RelSym := ⟨.comp r s₀ x z ::ₘ R, S, P, Q⟩
    obtain ⟨c', hc', h₁⟩ := rename_compl_premise
      (fun {s'} b' a' hs' => ih d₀.height (by omega) s' b' a' hs')
      (insert a (insert b (indsSequent s_concl))) hc le_rfl
    simp only [Finset.mem_insert, not_or] at hc'
    have h₂ := ih d₀.height (by omega) _ b a h₁
    rw [substSequent_mk, Multiset.map_cons, Multiset.map_cons, substEF_mkRoleAtom,
      substEF_mkRoleAtom, substInd_of_ne hc'.1] at h₂
    have hc'_sub := notMem_indsSequent_subst (a := a) hc'.2.1 hc'.2.2
    rw [substSequent_mk, Multiset.map_cons, substEF_comp] at hc'_sub ⊢
    exact derivableLe_step₁ h₂ (Deriv.compl hcomp hc'_sub) (height_compl hcomp hc'_sub) hd
  | @compr hcomp R Q S P r s₀ x y z hr d₁ d₂ =>
    rw [height_compr] at hd
    have hs₁ := sub_ih ih d₁ (by omega) b a; have hs₂ := sub_ih ih d₂ (by omega) b a
    rw [Multiset.map_cons, substEF_mkRoleAtom] at hs₁ hs₂
    have hr' : .comp r s₀ (substInd b a x) (substInd b a z) ∈ Q.map (substEF b a) := by
      simpa using Multiset.mem_map_of_mem (substEF b a) hr
    rw [substSequent_mk]
    exact derivableLe_step₂ hs₁ hs₂ (Deriv.compr hcomp hr') (height_compr hcomp hr') hd
  | @crial hcria R Q S P lhs rhs x y hloc d₁ d₂ =>
    rw [height_crial] at hd
    have hs₁ := sub_ih ih d₁ (by omega) b a; have hs₂ := sub_ih ih d₂ (by omega) b a
    rw [Multiset.map_cons, substEF_mkRoleAtom] at hs₁; rw [Multiset.map_cons, substEF_role] at hs₂
    have hloc' : .cria lhs rhs ∈ R.map (substEF b a) := by
      simpa using Multiset.mem_map_of_mem (substEF b a) hloc
    rw [substSequent_mk]
    exact derivableLe_step₂ hs₁ hs₂ (Deriv.crial hcria hloc') (height_crial hcria hloc') hd
  | @criar hcria R Q S P lhs rhs x y hne hx hy d₀ =>
    rw [height_criar] at hd
    let s_concl : Sequent CName RName Ind RelSym := ⟨R, S, P, .cria lhs rhs ::ₘ Q⟩
    obtain ⟨x', y', hne', hx', hy', h₁⟩ := rename_criar_premise
      (fun {s'} b' a' hs' => ih d₀.height (by omega) s' b' a' hs')
      (insert a (insert b (indsSequent s_concl))) hne hx hy le_rfl
    simp only [Finset.mem_insert, not_or] at hx' hy'
    have h₃ := ih d₀.height (by omega) _ b a h₁
    rw [substSequent_mk, Multiset.map_cons, Multiset.map_cons, substEF_mkRoleAtom, substEF_role,
      substInd_of_ne hx'.1, substInd_of_ne hy'.1] at h₃
    have hx'_sub := notMem_indsSequent_subst (a := a) hx'.2.1 hx'.2.2
    have hy'_sub := notMem_indsSequent_subst (a := a) hy'.2.1 hy'.2.2
    rw [substSequent_mk, Multiset.map_cons, substEF_cria] at hx'_sub hy'_sub ⊢
    exact derivableLe_step₁ h₃ (Deriv.criar hcria hne' hx'_sub hy'_sub)
      (height_criar hcria hne' hx'_sub hy'_sub) hd
  | noml hnom ha d₀ =>
    rw [height_noml] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substEF_eq] at hs
    have ha' := mIF b a _ ha; simp only [substConcept_nominal] at ha'
    rw [substSequent_mk]
    exact derivableLe_step₁ hs (Deriv.noml hnom ha') (height_noml hnom ha') hd
  | nomr hnom ha d₀ =>
    rw [height_nomr] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substEF_eq] at hs
    have ha' := mIF b a _ ha; simp only [substConcept_nominal] at ha'
    rw [substSequent_mk]
    exact derivableLe_step₁ hs (Deriv.nomr hnom ha') (height_nomr hnom ha') hd
  | nomlii hnom d₀ =>
    rw [height_nomlii] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substIF_mk, substConcept_nominal] at hs
    rw [substSequent_mk]
    exact derivableLe_step₁ hs (Deriv.nomlii hnom) (height_nomlii hnom) hd
  | invi hinv hr d₀ =>
    rw [height_invi] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substEF_role] at hs; rw [substSequent_mk]
    exact derivableLe_step₁ hs (Deriv.invi hinv (mRole b a hr))
      (height_invi hinv (mRole b a hr)) hd
  | invii hinv hr d₀ =>
    rw [height_invii] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substEF_role] at hs; rw [substSequent_mk]
    exact derivableLe_step₁ hs (Deriv.invii hinv (mRole b a hr))
      (height_invii hinv (mRole b a hr)) hd
  | inviii hinv hr d₀ =>
    rw [height_inviii] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substEF_role] at hs; rw [substSequent_mk]
    exact derivableLe_step₁ hs (Deriv.inviii hinv (mRole b a hr))
      (height_inviii hinv (mRole b a hr)) hd
  | inviv hinv hr d₀ =>
    rw [height_inviv] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substEF_role] at hs; rw [substSequent_mk]
    exact derivableLe_step₁ hs (Deriv.inviv hinv (mRole b a hr))
      (height_inviv hinv (mRole b a hr)) hd
  | @qAtMostL hqual R Q S P n r x A f hr hA d₁ d₂ =>
    obtain ⟨d₁', hm₁⟩ := fam_le_sup (d_h := fun i => (d₁ i).height) fun i => by
      have hsub := sub_ih ih (d₁ i)
        (lt_of_lt_of_le (height_qAtMostL_lt_left hqual hr hA d₁ d₂ i) hd) b a
      rwa [Multiset.map_cons, substIF_mk] at hsub
    obtain ⟨d₂', hm₂⟩ := pair_le_sup (d_h := fun i j hij => (d₂ i j hij).height) fun i j hij => by
      have hsub := sub_ih ih (d₂ i j hij)
        (lt_of_lt_of_le (height_qAtMostL_lt_eq hqual hr hA d₁ d₂ hij) hd) b a
      rwa [Multiset.map_cons, substEF_eq] at hsub
    rw [height_qAtMostL] at hd
    have hA' := mIF b a _ hA; simp only [substConcept_atMost] at hA'
    rw [substSequent_mk]
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.qAtMostL hqual (fun i => mRole b a (hr i)) hA' d₁' d₂',
        le_trans (height_qAtMostL_le hqual _ _ _ _ (fun i => le_trans (hm₁ i) (le_max_left _ _))
          (fun i j hij => le_trans (hm₂ i j hij) (le_max_right _ _))) hd⟩
  | @qAtMostR hqual R Q S P n r x A f hinj hf d₀ =>
    rw [height_qAtMostR] at hd
    let s_concl : Sequent CName RName Ind RelSym := ⟨R, S, ⟨x, .atMost n r A⟩ ::ₘ P, Q⟩
    have hf_if := fun i => (notMem_indsSequent_cons_conIF (hf i)).1
    obtain ⟨f', hinj', hf', h₂⟩ := sub_qualNum_step (m₀ := d₀.height) (by omega) ih
      (indsSequent s_concl) b a hinj
      (fun i h => hf_if i (by rw [indsIF_def, Finset.mem_insert]; exact .inl h.symm))
      (fun i h => hf_if i (by rw [indsIF_def, Finset.mem_insert, indsConcept_atMost]; exact .inr h))
      (fun i => (notMem_indsSequent_cons_conIF (hf i)).2) le_rfl
    have hf'_sub : ∀ i, f' i ∉ indsSequent (substSequent b a s_concl) :=
      fun i => notMem_indsSequent_subst (hf' i).2.1 (hf' i).2.2
    rw [substSequent_mk, Multiset.map_cons, substIF_mk, substConcept_atMost] at hf'_sub ⊢
    exact derivableLe_step₁ h₂ (Deriv.qAtMostR hqual hinj' hf'_sub)
      (height_qAtMostR hqual hinj' hf'_sub) hd
  | @qAtLeastL hqual R Q S P n r x A f hinj hf d₀ =>
    rw [height_qAtLeastL] at hd
    let s_concl : Sequent CName RName Ind RelSym := ⟨R, ⟨x, .atLeast n r A⟩ ::ₘ S, P, Q⟩
    have hf_if := fun i => (notMem_indsSequent_cons_antIF (hf i)).1
    obtain ⟨f', hinj', hf', h₂⟩ := sub_qualNum_step (m₀ := d₀.height) (by omega) ih
      (indsSequent s_concl) b a hinj
      (fun i h => hf_if i (by rw [indsIF_def, Finset.mem_insert]; exact .inl h.symm))
      (fun i h => hf_if i (by
        rw [indsIF_def, Finset.mem_insert, indsConcept_atLeast]; exact .inr h))
      (fun i => (notMem_indsSequent_cons_antIF (hf i)).2) le_rfl
    have hf'_sub : ∀ i, f' i ∉ indsSequent (substSequent b a s_concl) :=
      fun i => notMem_indsSequent_subst (hf' i).2.1 (hf' i).2.2
    rw [substSequent_mk, Multiset.map_cons, substIF_mk, substConcept_atLeast] at hf'_sub ⊢
    exact derivableLe_step₁ h₂ (Deriv.qAtLeastL hqual hinj' hf'_sub)
      (height_qAtLeastL hqual hinj' hf'_sub) hd
  | @qAtLeastR hqual R Q S P n r x A f hr hA d₁ d₂ =>
    obtain ⟨d₁', hm₁⟩ := fam_le_sup (d_h := fun i => (d₁ i).height) fun i => by
      have hsub := sub_ih ih (d₁ i)
        (lt_of_lt_of_le (height_qAtLeastR_lt_left hqual hr hA d₁ d₂ i) hd) b a
      rwa [Multiset.map_cons, substIF_mk] at hsub
    obtain ⟨d₂', hm₂⟩ := pair_le_sup (d_h := fun i j hij => (d₂ i j hij).height) fun i j hij => by
      have hsub := sub_ih ih (d₂ i j hij)
        (lt_of_lt_of_le (height_qAtLeastR_lt_eq hqual hr hA d₁ d₂ hij) hd) b a
      rwa [Multiset.map_cons, substEF_eq] at hsub
    rw [height_qAtLeastR] at hd
    have hA' := mIF b a _ hA; simp only [substConcept_atLeast] at hA'
    rw [substSequent_mk]
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.qAtLeastR hqual (fun i => mRole b a (hr i)) hA' d₁' d₂',
        le_trans (height_qAtLeastR_le hqual _ _ _ _ (fun i => le_trans (hm₁ i) (le_max_left _ _))
          (fun i j hij => le_trans (hm₂ i j hij) (le_max_right _ _))) hd⟩
  | @uAtMostL hunqual R Q S P n r x f hr hA d₀ =>
    obtain ⟨d', hm⟩ := pair_le_sup (d_h := fun i j hij => (d₀ i j hij).height) fun i j hij => by
      have hsub := sub_ih ih (d₀ i j hij)
        (lt_of_lt_of_le (height_uAtMostL_lt hunqual hr hA d₀ hij) hd) b a
      rwa [Multiset.map_cons, substEF_eq] at hsub
    rw [height_uAtMostL] at hd
    have hA' := mIF b a _ hA; simp only [substConcept_atMost, substConcept_top] at hA'
    rw [substSequent_mk]
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.uAtMostL hunqual (fun i => mRole b a (hr i)) hA' d',
        le_trans (height_uAtMostL_le hunqual _ _ _ hm) hd⟩
  | @uAtMostR hunqual R Q S P n r x f hinj hf d₀ =>
    rw [height_uAtMostR] at hd
    let s_concl : Sequent CName RName Ind RelSym := ⟨R, S, ⟨x, .atMost n r .top⟩ ::ₘ P, Q⟩
    have hf_if := fun i => (notMem_indsSequent_cons_conIF (hf i)).1
    obtain ⟨f', hinj', hf', h₂⟩ := sub_unqualNum_step (m₀ := d₀.height) (by omega) ih
      (indsSequent s_concl) b a hinj
      (fun i h => hf_if i (by rw [indsIF_def, Finset.mem_insert]; exact .inl h.symm))
      (fun i => (notMem_indsSequent_cons_conIF (hf i)).2) le_rfl
    have hf'_sub : ∀ i, f' i ∉ indsSequent (substSequent b a s_concl) :=
      fun i => notMem_indsSequent_subst (hf' i).2.1 (hf' i).2.2
    rw [substSequent_mk, Multiset.map_cons, substIF_mk, substConcept_atMost,
      substConcept_top] at hf'_sub ⊢
    exact derivableLe_step₁ h₂ (Deriv.uAtMostR hunqual hinj' hf'_sub)
      (height_uAtMostR hunqual hinj' hf'_sub) hd
  | @uAtLeastL hunqual R Q S P n r x f hinj hf d₀ =>
    rw [height_uAtLeastL] at hd
    let s_concl : Sequent CName RName Ind RelSym := ⟨R, ⟨x, .atLeast n r .top⟩ ::ₘ S, P, Q⟩
    have hf_if := fun i => (notMem_indsSequent_cons_antIF (hf i)).1
    obtain ⟨f', hinj', hf', h₂⟩ := sub_unqualNum_step (m₀ := d₀.height) (by omega) ih
      (indsSequent s_concl) b a hinj
      (fun i h => hf_if i (by rw [indsIF_def, Finset.mem_insert]; exact .inl h.symm))
      (fun i => (notMem_indsSequent_cons_antIF (hf i)).2) le_rfl
    have hf'_sub : ∀ i, f' i ∉ indsSequent (substSequent b a s_concl) :=
      fun i => notMem_indsSequent_subst (hf' i).2.1 (hf' i).2.2
    rw [substSequent_mk, Multiset.map_cons, substIF_mk, substConcept_atLeast,
      substConcept_top] at hf'_sub ⊢
    exact derivableLe_step₁ h₂ (Deriv.uAtLeastL hunqual hinj' hf'_sub)
      (height_uAtLeastL hunqual hinj' hf'_sub) hd
  | @uAtLeastR hunqual R Q S P n r x f hr hA d₀ =>
    obtain ⟨d', hm⟩ := pair_le_sup (d_h := fun i j hij => (d₀ i j hij).height) fun i j hij => by
      have hsub := sub_ih ih (d₀ i j hij)
        (lt_of_lt_of_le (height_uAtLeastR_lt hunqual hr hA d₀ hij) hd) b a
      rwa [Multiset.map_cons, substEF_eq] at hsub
    rw [height_uAtLeastR] at hd
    have hA' := mIF b a _ hA; simp only [substConcept_atLeast, substConcept_top] at hA'
    rw [substSequent_mk]
    exact (derivableLe_def _ _ _).mpr
      ⟨Deriv.uAtLeastR hunqual (fun i => mRole b a (hr i)) hA' d',
        le_trans (height_uAtLeastR_le hunqual _ _ _ hm) hd⟩
  | eql heq d₀ =>
    rw [height_eql] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substEF_eq] at hs; rw [substSequent_mk]
    exact derivableLe_step₁ hs (Deriv.eql heq) (height_eql heq) hd
  | eqeucl heq hab hac d₀ =>
    rw [height_eqeucl] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substEF_eq] at hs; rw [substSequent_mk]
    exact derivableLe_step₁ hs (Deriv.eqeucl heq (mEq b a hab) (mEq b a hac))
      (height_eqeucl heq (mEq b a hab) (mEq b a hac)) hd
  | eqrepli heq hab ha d₀ =>
    rw [height_eqrepli] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substIF_mk, substConcept_atom] at hs
    have ha' := mIF b a _ ha; simp only [substConcept_atom] at ha'
    rw [substSequent_mk]
    exact derivableLe_step₁ hs (Deriv.eqrepli heq (mEq b a hab) ha')
      (height_eqrepli heq (mEq b a hab) ha') hd
  | eqreplii heq hab hF hrep d₀ =>
    rw [height_eqreplii] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons] at hs; rw [substSequent_mk]
    exact derivableLe_step₁ hs
      (Deriv.eqreplii heq (mEq b a hab) (Multiset.mem_map_of_mem _ hF) (hrep.subst b a))
      (height_eqreplii heq (mEq b a hab) (Multiset.mem_map_of_mem _ hF) (hrep.subst b a)) hd
  | ineql hineq d₀ =>
    rw [height_ineql] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substEF_eq] at hs
    rw [substSequent_mk, Multiset.map_cons, substEF_ineq]
    exact derivableLe_step₁ hs (Deriv.ineql hineq) (height_ineql hineq) hd
  | ineqr hineq d₀ =>
    rw [height_ineqr] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substEF_eq] at hs
    rw [substSequent_mk, Multiset.map_cons, substEF_ineq]
    exact derivableLe_step₁ hs (Deriv.ineqr hineq) (height_ineqr hineq) hd
  | rnegl hneg d₀ =>
    rw [height_rnegl] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substEF_role] at hs
    rw [substSequent_mk, Multiset.map_cons, substEF_negRole]
    exact derivableLe_step₁ hs (Deriv.rnegl hneg) (height_rnegl hneg) hd
  | rnegr hneg d₀ =>
    rw [height_rnegr] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substEF_role] at hs
    rw [substSequent_mk, Multiset.map_cons, substEF_negRole]
    exact derivableLe_step₁ hs (Deriv.rnegr hneg) (height_rnegr hneg) hd
  | univl huniv d₀ =>
    rw [height_univl] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substEF_role] at hs; rw [substSequent_mk]
    exact derivableLe_step₁ hs (Deriv.univl huniv) (height_univl huniv) hd
  | selfl hself d₀ =>
    rw [height_selfl] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substEF_role] at hs
    rw [substSequent_mk, Multiset.map_cons, substIF_mk, substConcept_self]
    exact derivableLe_step₁ hs (Deriv.selfl hself) (height_selfl hself) hd
  | selfr hself d₀ =>
    rw [height_selfr] at hd; have hs := sub_ih ih d₀ (by omega) b a
    rw [Multiset.map_cons, substEF_role] at hs
    rw [substSequent_mk, Multiset.map_cons, substIF_mk, substConcept_self]
    exact derivableLe_step₁ hs (Deriv.selfr hself) (height_selfr hself) hd

/-- Height-preserving admissibility of the substitution rule (`sub`, `thm:admissible-rules` (iii)).
-/
theorem derivableLe_sub {h : ℕ} {s : Sequent CName RName Ind RelSym} {b a : Ind}
    (hd : DerivableLe cfg h s) : DerivableLe cfg h (substSequent b a s) :=
  derivableLe_sub_aux hd

/-- Admissibility of the substitution rule (`sub`). -/
theorem derivable_sub {s : Sequent CName RName Ind RelSym} {b a : Ind}
    (hd : Derivable cfg s) : Derivable cfg (substSequent b a s) := by
  rw [derivable_iff_exists_derivableLe] at hd ⊢
  rcases hd with ⟨h, hd⟩
  exact ⟨h, derivableLe_sub hd⟩

end Substitution

end

end Papers.arxiv_2206_09020
