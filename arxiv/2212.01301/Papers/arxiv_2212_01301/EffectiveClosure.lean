module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar H. Ibarra, Ian McQuillan,
   "Semilinearity of Families of Languages", arXiv:2212.01301, https://arxiv.org/abs/2212.01301,
   DOI: https://doi.org/10.1142/S0129054120420095. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01301.RawDFA
public import Papers.arxiv_2212_01301.Section3
public import Papers.arxiv_2212_01301.ItoDecomp

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Computability.Partrec.List
import TauCeti.Data.List.Sections
import Papers.arxiv_2212_01301.ParikhCFG
import Papers.arxiv_2212_01301.Lem0
import Papers.arxiv_2212_01301.NCMTrio

/-!
# Effective Semilinearity and Decidability of `F̂_NCM(ℱ)` (Corollary `main.tex:495`)

This module formalizes Corollary (`main.tex:495`): for any semilinear full trio `ℱ` whose
semilinearity and regular-intersection properties are effective (`EffectiveTrio ℱ`), every
language `L ∈ F̂_NCM(ℱ)` is effectively semilinear (with computable Parikh representations under
regular intersection), has decidable emptiness, infiniteness, and membership (`IsRecursive`)
problems, and satisfies the strict inclusion `F̂_NCM(ℱ) < recursiveFamily`.

## Main definitions

- `IsRecursiveLang`, `recursiveFamily`: alphabet-independent family of recursive languages.
- `EffectiveTrio`: full trio equipped with computable Parikh-set and regular-intersection
  constructions on a `Primcodable` representation.
- `IsEffWeakCodingSemilinear`, `effWeakCodingSemilinearFamily`: closure-invariant effective
  weak-coding semilinearity predicate.

## Main results

- `not_isHomClosed_recursiveFamily`: `recursiveFamily` is not closed under homomorphisms.
- `aflNcmClosure_le_effWeakCodingSemilinearFamily`: effective closure of `F̂_NCM(ℱ)`.
- `cor_effective_decidable_and_strict_recursive`: Corollary (`main.tex:495`).
- `effRegTrio`: non-vacuity witness showing `regFamily` is an `EffectiveTrio`.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability Pointwise
open Cslib Cslib.Language Cslib.Automata

/-! ### Recursive Language Family -/

/-- A language `L` over an alphabet `α` is recursive if its pullback along some enumeration
`e : α ≃ Fin d` is recursive (`IsRecursive`). -/
def IsRecursiveLang {α : Type} (L : Language α) : Prop :=
  ∃ (d : ℕ) (e : α ≃ Fin d),
    IsRecursive (L.preimage (Language.Hom.lift fun i : Fin d => [e.symm i]))

theorem isRecursiveLang_iff {α : Type} {L : Language α} :
    IsRecursiveLang L ↔
      ∃ (d : ℕ) (e : α ≃ Fin d),
        IsRecursive (L.preimage (Language.Hom.lift fun i : Fin d => [e.symm i])) := Iff.rfl

/-- The family of recursive languages over finite alphabets (`main.tex:497`). -/
def recursiveFamily : LanguageFamily :=
  ⟨fun _ _ => { L | IsRecursiveLang L }⟩

theorem mem_recursiveFamily_iff {α : Type} [Finite α] {L : Language α} :
    L ∈ recursiveFamily.mem α ↔ IsRecursiveLang L := Iff.rfl

private theorem primrec_fin_fun {α β : Type*} [Finite α]
    [Primcodable α] [Primcodable β] (f : α → β) : Primrec f := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let pairs : List (α × β) := Finset.univ.toList.map fun a => (a, f a)
  have hmem : ∀ a : α, (a, f a) ∈ pairs := fun a =>
    List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩
  have hlookup : ∀ a : α,
      (pairs.find? fun p => decide (p.1 = a)).map Prod.snd = some (f a) := by
    intro a
    cases hfind : pairs.find? fun p => decide (p.1 = a) with
    | none =>
      have hnot := List.find?_eq_none.mp hfind (a, f a) (hmem a)
      simp at hnot
    | some p =>
      rcases p with ⟨a₁, b₁⟩
      have hpmem := List.mem_of_find?_eq_some hfind
      have hpeq := List.find?_some hfind
      simp only [decide_eq_true_eq] at hpeq
      rcases List.mem_map.mp hpmem with ⟨a', _, heq⟩
      injection heq with h1 h2
      subst h1; subst h2; subst hpeq; rfl
  have hlist_find : Primrec (fun a : α => pairs.find? fun p => decide (p.1 = a)) := by
    have hstep : ∀ (l : List (α × β)),
        Primrec (fun a : α => l.find? fun p => decide (p.1 = a)) := by
      intro l
      induction l with
      | nil => exact Primrec.const none
      | cons p l ih =>
        have hEq : (fun a : α => (p :: l).find? fun q => decide (q.1 = a)) =
            fun a => if p.1 = a then some p else l.find? fun q => decide (q.1 = a) := by
          funext a
          simp only [List.find?_cons]
          by_cases h : p.1 = a <;> simp [h]
        rw [hEq]
        exact Primrec.ite (PrimrecRel.comp Primrec.eq (Primrec.const p.1) Primrec.id)
          (Primrec.const (some p)) ih
    exact hstep pairs
  by_cases hne : Nonempty α
  · let b₀ : β := f (Classical.choice hne)
    have hsnd : Primrec₂ (fun (_ : Option (α × β)) (p : α × β) => p.2) :=
      Primrec.snd.comp Primrec.snd
    have hget : Primrec (fun o : Option (α × β) =>
        Option.casesOn (motive := fun _ => β) o b₀ fun p => p.2) :=
      Primrec.option_casesOn Primrec.id (Primrec.const b₀) hsnd
    refine (hget.comp hlist_find).of_eq fun a => ?_
    have h := hlookup a
    cases hf : pairs.find? fun p => decide (p.1 = a) with
    | none => rw [hf] at h; cases h
    | some p =>
      rw [hf] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact h
  · have : IsEmpty α := not_nonempty_iff.mp hne
    exact Primrec.encode_iff.mp (by
      refine (Primrec.const 0).of_eq fun a => (IsEmpty.false a).elim)

/-- On any finite `Primcodable` alphabet, `IsRecursiveLang L` agrees with `IsRecursive L`. -/
theorem isRecursiveLang_iff_isRecursive {α : Type} [Finite α] [Primcodable α]
    {L : Language α} : IsRecursiveLang L ↔ IsRecursive L := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  constructor
  · rintro ⟨d, e, hrec⟩
    rw [isRecursive_iff] at hrec ⊢
    have hmap : Primrec (fun w : List α => w.map e) :=
      Primrec.list_map Primrec.id ((primrec_fin_fun e).comp Primrec.snd)
    have hpre : ComputablePred (fun w : List α => w.map e ∈
        L.preimage (Language.Hom.lift fun i : Fin d => [e.symm i])) := by
      rcases ComputablePred.computable_iff.mp hrec with ⟨f, hf, hEq⟩
      refine ComputablePred.computable_iff.mpr ⟨fun w => f (w.map e), hf.comp hmap.to_comp, ?_⟩
      funext w
      exact congrFun hEq (w.map e)
    have hsame : (fun w : List α => w ∈ L) = fun w =>
        w.map e ∈ L.preimage (Language.Hom.lift fun i : Fin d => [e.symm i]) := by
      funext w
      apply propext
      rw [Language.mem_preimage]
      have hflat : (Language.Hom.lift fun i : Fin d => [e.symm i]) (w.map e) = w := by
        rw [Language.Hom.lift_eq_flatMap]
        induction w with
        | nil => rfl
        | cons a w ih => simp [ih]
      rw [hflat]
    rwa [hsame]
  · intro hrec
    let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
    refine ⟨Fintype.card α, e, ?_⟩
    rw [isRecursive_iff] at hrec ⊢
    have hmap : Primrec (fun w : List (Fin (Fintype.card α)) => w.map e.symm) :=
      Primrec.list_map Primrec.id ((primrec_fin_fun e.symm).comp Primrec.snd)
    rcases ComputablePred.computable_iff.mp hrec with ⟨f, hf, hEq⟩
    refine ComputablePred.computable_iff.mpr ⟨fun w => f (w.map e.symm), hf.comp hmap.to_comp, ?_⟩
    funext w
    have hflat : (Language.Hom.lift fun i : Fin (Fintype.card α) => [e.symm i]) w =
      w.map e.symm := by
      rw [Language.Hom.lift_eq_flatMap]
      induction w with
      | nil => rfl
      | cons a w ih => simp [ih]
    change (w ∈ L.preimage (Language.Hom.lift fun i => [e.symm i])) = _
    rw [Language.mem_preimage, hflat]
    exact congrFun hEq (w.map e.symm)

/-- The family of recursive languages is not closed under homomorphisms (`main.tex:499`). -/
theorem not_isHomClosed_recursiveFamily : ¬ IsHomClosed recursiveFamily := by
  intro hhom
  obtain ⟨L, h, hL, hnot⟩ := exists_recursive_hom_not_recursive
  have hL' : L ∈ recursiveFamily.mem Bool := isRecursiveLang_iff_isRecursive.mpr hL
  have himg : L.image h ∈ recursiveFamily.mem Bool := isHomClosed_iff.mp hhom hL' h
  exact hnot (isRecursiveLang_iff_isRecursive.mp himg)

/-! ### Effective Semilinear Full Trio Interface (`main.tex:495`) -/

/-- A full trio `ℱ` whose semilinearity and regular-intersection properties are effective
(`main.tex:495`): languages over `Fin d` are represented by `Primcodable` codes `Code d` with
computable Parikh representation `parikhFn` and computable regular intersection `interDFAFn`. -/
structure EffectiveTrio (ℱ : LanguageFamily) where
  /-- `ℱ` is a full trio. -/
  isFullTrio : IsFullTrio ℱ
  /-- Representation codes for languages in `ℱ` over `Fin d`. -/
  Code : ℕ → Type
  /-- Effective encoding of codes for each alphabet dimension `d`. -/
  primcodable : ∀ d, Primcodable (Code d)
  /-- Semantics decoding a code into a language over `Fin d`. -/
  decode : ∀ {d}, Code d → Language (Fin d)
  /-- Every code denotes a language in `ℱ`. -/
  sound : ∀ {d} (c : Code d), decode c ∈ ℱ.mem (Fin d)
  /-- Every language in `ℱ` over `Fin d` has a code. -/
  complete : ∀ {d} {L : Language (Fin d)}, L ∈ ℱ.mem (Fin d) → ∃ c : Code d, decode c = L
  /-- Computable Parikh semilinear representation for codes in `ℱ`. -/
  parikhFn : ∀ d, Code d → RawSL
  /-- Computability of `parikhFn`. -/
  computable_parikhFn : ∀ d, let _ := primcodable d; Computable (parikhFn d)
  /-- Correctness of `parikhFn`. -/
  parikhFn_spec : ∀ {d} (c : Code d),
    SemilinearRep.eval (rawSLToRep d (parikhFn d c)) = parikhImage (decode c)
  /-- Computable intersection of a code in `ℱ` with a `RawDFA`. -/
  interDFAFn : ∀ d, Code d × RawDFA → Code d
  /-- Computability of `interDFAFn`. -/
  computable_interDFAFn : ∀ d, let _ := primcodable d; Computable (interDFAFn d)
  /-- Correctness of `interDFAFn`. -/
  interDFAFn_spec : ∀ {d} (c : Code d) (D : RawDFA),
    decode (interDFAFn d (c, D)) = decode c ⊓ D.lang d

private def homComp {α β γ : Type*} (h : Language.Hom β γ) (g : Language.Hom α β) :
    Language.Hom α γ where
  toFun w := h (g w)
  map_nil' := by simp
  map_append' u v := by simp

private lemma eval_rawLin_unit {d : ℕ} (a : Fin d) :
    (rawLinToRep d ((List.range d).map (fun k => if k = a.1 then 1 else 0), [])).eval =
      {parikh [a]} := by
  have hbase : (rawLinToRep d
      ((List.range d).map (fun k => if k = a.1 then 1 else 0), [])).base = parikh [a] := by
    funext k
    rw [rawLinToRep_base, rawVecToFun_apply]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range k.2,
      Option.map_some, Option.getD_some]
    by_cases hka : k.1 = a.1
    · have : k = a := Fin.ext hka
      subst this; simp [parikh_singleton_self]
    · have hne : k ≠ a := fun h => hka (congrArg Fin.val h)
      simp [hka, parikh_singleton_ne hne]
  have hlen : (rawLinToRep d
      ((List.range d).map (fun k => if k = a.1 then 1 else 0), [])).periods.length = 0 := by
    rw [rawLinToRep_periods]; rfl
  ext v
  simp only [LinearRep.mem_eval, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, rfl⟩
    rw [hbase]
    have hzero : ∑ idx : Fin (rawLinToRep d
        ((List.range d).map (fun k => if k = a.1 then 1 else 0), [])).periods.length,
        c idx • (rawLinToRep d
          ((List.range d).map (fun k => if k = a.1 then 1 else 0), [])).periods[idx] = 0 :=
      Finset.sum_eq_zero fun idx _ => absurd idx.2 (by omega)
    rw [hzero, add_zero]
  · rintro rfl
    refine ⟨0, ?_⟩
    rw [hbase]
    have hzero : ∑ idx : Fin (rawLinToRep d
        ((List.range d).map (fun k => if k = a.1 then 1 else 0), [])).periods.length,
        (0 : Fin _ → ℕ) idx • (rawLinToRep d
          ((List.range d).map (fun k => if k = a.1 then 1 else 0), [])).periods[idx] = 0 :=
      Finset.sum_eq_zero fun idx _ => absurd idx.2 (by omega)
    rw [hzero, add_zero]

/-! ### Floyd–Warshall Kleene Star Correctness -/

/-- Inductive semantic characterization of `fwIterRawSL d n m mat` at entry `(i, j)`. -/
private def fwPathSet {d : ℕ} (S : ℕ → ℕ → Set (Fin d → ℕ)) :
    ℕ → ℕ → ℕ → Set (Fin d → ℕ)
  | 0, i, j => (if i = j then {0} else ∅) ∪ S i j
  | m + 1, i, j =>
      fwPathSet S m i j ∪
        (fwPathSet S m i m +
          ((AddSubmonoid.closure (fwPathSet S m m m) : Set (Fin d → ℕ)) +
            fwPathSet S m m j))

private theorem eval_fwIterRawSL {d n : ℕ} (S : ℕ → ℕ → Set (Fin d → ℕ)) (mat : List RawSL)
    (hmat : ∀ i < n, ∀ j < n, SemilinearRep.eval (rawSLToRep d (mat.getD (i * n + j) [])) = S i j) :
    ∀ m ≤ n, ∀ i < n, ∀ j < n,
      SemilinearRep.eval (rawSLToRep d ((fwIterRawSL d n m mat).getD (i * n + j) [])) =
        fwPathSet S m i j := by
  intro m
  induction m with
  | zero =>
    intro _ i hi j hj
    rw [fwIterRawSL_zero, fwInitRawSL_getD hi hj, rawSLToRep_append, SemilinearRep.eval_append,
      hmat i hi j hj, fwPathSet]
    congr 1
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, rawSLToRep_cons, rawSLToRep_nil, SemilinearRep.eval_cons,
        SemilinearRep.eval_nil, Set.union_empty]
      have hbase : (rawLinToRep d (rawVecZero d, [])).base = 0 := by
        rw [rawLinToRep_base, rawVecToFun_zero]
      have hlen : (rawLinToRep d (rawVecZero d, [])).periods.length = 0 := by
        rw [rawLinToRep_periods]; rfl
      ext v
      simp only [LinearRep.mem_eval, Set.mem_singleton_iff]
      constructor
      · rintro ⟨c, rfl⟩
        have hzero : ∑ idx : Fin (rawLinToRep d (rawVecZero d, [])).periods.length,
            c idx • (rawLinToRep d (rawVecZero d, [])).periods[idx] = 0 :=
          Finset.sum_eq_zero fun idx _ => absurd idx.2 (by omega)
        rw [hbase, hzero, add_zero]
      · rintro rfl
        refine ⟨0, ?_⟩
        have hzero : ∑ idx : Fin (rawLinToRep d (rawVecZero d, [])).periods.length,
            (0 : Fin _ → ℕ) idx • (rawLinToRep d (rawVecZero d, [])).periods[idx] = 0 :=
          Finset.sum_eq_zero fun idx _ => absurd idx.2 (by omega)
        rw [hbase, hzero, add_zero]
    · simp [hij, rawSLToRep_nil, SemilinearRep.eval_nil]
  | succ m ih =>
    intro hm i hi j hj
    have hm_le : m ≤ n := Nat.le_of_succ_le hm
    have hm_lt : m < n := Nat.lt_of_succ_le hm
    rw [fwIterRawSL_succ, fwStepRawSL_getD hi hj, rawSLToRep_append, SemilinearRep.eval_append,
      eval_rawSLAdd, eval_rawSLAdd, eval_rawSLClosure, fwPathSet,
      ih hm_le i hi j hj, ih hm_le i hi m hm_lt, ih hm_le m hm_lt m hm_lt, ih hm_le m hm_lt j hj]

/-- Graph-path characterization of `fwPathSet` for a language `L` on a `RawDFA` `D`. -/
private theorem fwPathSet_eq_kstar {d : ℕ} (L : Language (Fin d)) (D : RawDFA)
    (hpos : 0 < D.states) :
    let S : ℕ → ℕ → Set (Fin d → ℕ) := fun i j =>
      { v | ∃ w ∈ L, D.run d i w = j ∧ parikh w = v }
    ∀ i < D.states, ∀ j < D.states,
      fwPathSet S D.states i j = { v | ∃ w ∈ L∗, D.run d i w = j ∧ parikh w = v } := by
  intro S
  have hsound : ∀ m ≤ D.states, ∀ i < D.states, ∀ j < D.states,
      fwPathSet S m i j ⊆ { v | ∃ w ∈ L∗, D.run d i w = j ∧ parikh w = v } := by
    intro m
    induction m with
    | zero =>
      intro _ i _ j _ v hv
      rcases hv with hv0 | hvS
      · by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Set.mem_singleton_iff] at hv0
          subst hv0
          exact ⟨[], Language.nil_mem_kstar L, RawDFA.run_nil d D i, parikh_nil⟩
        · simp [hij] at hv0
      · rcases hvS with ⟨w, hw, hrun, rfl⟩
        exact ⟨w, mem_kstar_of_mem hw, hrun, rfl⟩
    | succ m ih =>
      intro hm i hi j hj v hv
      have hm_le : m ≤ D.states := Nat.le_of_succ_le hm
      have hm_lt : m < D.states := Nat.lt_of_succ_le hm
      rcases hv with h1 | h2
      · exact ih hm_le i hi j hj h1
      · rcases Set.mem_add.mp h2 with ⟨v₁, hv₁, v₂₃, hv₂₃, rfl⟩
        rcases Set.mem_add.mp hv₂₃ with ⟨v₂, hv₂, v₃, hv₃, rfl⟩
        obtain ⟨w₁, hw₁, hr₁, rfl⟩ := ih hm_le i hi m hm_lt hv₁
        obtain ⟨w₃, hw₃, hr₃, rfl⟩ := ih hm_le m hm_lt j hj hv₃
        have hw₂ : ∃ w₂ ∈ L∗, D.run d m w₂ = m ∧ parikh w₂ = v₂ := by
          clear hv₂₃ h2
          rw [SetLike.mem_coe] at hv₂
          induction hv₂ using AddSubmonoid.closure_induction with
          | mem x hx => exact ih hm_le m hm_lt m hm_lt hx
          | zero => exact ⟨[], Language.nil_mem_kstar L, RawDFA.run_nil d D m, parikh_nil⟩
          | add x y _ _ ihx ihy =>
            obtain ⟨wa, hwa, hra, rfl⟩ := ihx
            obtain ⟨wb, hwb, hrb, rfl⟩ := ihy
            exact ⟨wa ++ wb, append_mem_kstar hwa hwb,
              by rw [RawDFA.run_append, hra, hrb], parikh_append wa wb⟩
        obtain ⟨w₂, hw₂_mem, hr₂, rfl⟩ := hw₂
        refine ⟨w₁ ++ (w₂ ++ w₃),
          append_mem_kstar hw₁ (append_mem_kstar hw₂_mem hw₃), ?_, ?_⟩
        · rw [RawDFA.run_append, hr₁, RawDFA.run_append, hr₂, hr₃]
        · rw [parikh_append, parikh_append]
  have hcomp_aux : ∀ m ≤ D.states, ∀ (us : List (List (Fin d))) (i : ℕ), i < D.states →
      (∀ u ∈ us, u ∈ L) →
      (∀ k : ℕ, 0 < k → k < us.length → D.run d i (us.take k).flatten < m) →
      parikh us.flatten ∈ fwPathSet S m i (D.run d i us.flatten) := by
    intro m
    induction m with
    | zero =>
      intro _ us i _ hus hinter
      cases us with
      | nil =>
        left; simp [RawDFA.run_nil]
      | cons u rest =>
        cases rest with
        | nil =>
          right
          exact ⟨u, hus u List.mem_cons_self, by simp, by simp⟩
        | cons u₂ rest₂ =>
          have hlt := hinter 1 (by omega) (by simp)
          omega
    | succ m ih =>
      intro hm us i hi hus hinter
      have hm_le : m ≤ D.states := Nat.le_of_succ_le hm
      have hm_lt : m < D.states := Nat.lt_of_succ_le hm
      have hlen_ind : ∀ N : ℕ, ∀ (vs : List (List (Fin d))) (i₀ : ℕ),
          vs.length ≤ N → i₀ < D.states →
          (∀ u ∈ vs, u ∈ L) →
          (∀ k : ℕ, 0 < k → k < vs.length → D.run d i₀ (vs.take k).flatten < m + 1) →
          parikh vs.flatten ∈ fwPathSet S (m + 1) i₀ (D.run d i₀ vs.flatten) := by
        intro N
        induction N using Nat.strong_induction_on with
        | ind N ihN =>
          intro vs i₀ hN hi₀ hvs hvi
          by_cases hhit : ∃ k : ℕ, 0 < k ∧ k < vs.length ∧ D.run d i₀ (vs.take k).flatten = m
          · classical
            let P : ℕ → Prop := fun k => 0 < k ∧ k < vs.length ∧ D.run d i₀ (vs.take k).flatten = m
            have hPex : ∃ k, P k := hhit
            let k₁ := Nat.find hPex
            have hk₁ : P k₁ := Nat.find_spec hPex
            have hk₁_min : ∀ k < k₁, ¬ P k := fun k hk => Nat.find_min hPex hk
            have hpref : parikh (vs.take k₁).flatten ∈ fwPathSet S m i₀ m := by
              have hrun₁ : D.run d i₀ (vs.take k₁).flatten = m := hk₁.2.2
              have hres := ih hm_le (vs.take k₁) i₀ hi₀
                (fun u hu => hvs u (List.mem_of_mem_take hu)) fun k hk0 hkt => by
                  have hlen_take : (vs.take k₁).length = k₁ :=
                    List.length_take_of_le (le_of_lt hk₁.2.1)
                  have hk_lt_k1 : k < k₁ := by omega
                  have htake2 : (vs.take k₁).take k = vs.take k := by
                    rw [List.take_take, Nat.min_eq_left (le_of_lt hk_lt_k1)]
                  rw [htake2]
                  have hle := hvi k hk0 (lt_trans hk_lt_k1 hk₁.2.1)
                  have hne : D.run d i₀ (vs.take k).flatten ≠ m := fun heq =>
                    hk₁_min k hk_lt_k1 ⟨hk0, lt_trans hk_lt_k1 hk₁.2.1, heq⟩
                  omega
              rwa [hrun₁] at hres
            let suf := vs.drop k₁
            have hsuf_len : suf.length < vs.length := by
              simp only [suf, List.length_drop]; omega
            have hsuf_mem : ∀ u ∈ suf, u ∈ L := fun u hu => hvs u (List.mem_of_mem_drop hu)
            have hsuf_int : ∀ k : ℕ, 0 < k → k < suf.length →
                D.run d m (suf.take k).flatten < m + 1 := by
              intro k hk0 hks
              have hlen_drop : suf.length = vs.length - k₁ := List.length_drop
              have hcat : (vs.take (k₁ + k)).flatten =
                  (vs.take k₁).flatten ++ (suf.take k).flatten := by
                rw [← List.flatten_append, ← List.take_add]
              have hrun := hvi (k₁ + k) (by omega) (by omega)
              rw [hcat, RawDFA.run_append, hk₁.2.2] at hrun
              exact hrun
            have hsuf_res := ihN suf.length (by omega) suf m le_rfl hm_lt hsuf_mem hsuf_int
            have hcat_all : vs.flatten = (vs.take k₁).flatten ++ suf.flatten := by
              rw [← List.flatten_append, List.take_append_drop]
            have hrun_all : D.run d i₀ vs.flatten = D.run d m suf.flatten := by
              rw [hcat_all, RawDFA.run_append, hk₁.2.2]
            rw [hrun_all, hcat_all, parikh_append]
            rcases hsuf_res with hs1 | hs2
            · right
              exact Set.mem_add.mpr ⟨parikh (vs.take k₁).flatten, hpref,
                0 + parikh suf.flatten,
                Set.mem_add.mpr ⟨0, AddSubmonoid.zero_mem _, parikh suf.flatten, hs1, rfl⟩,
                by simp⟩
            · rcases Set.mem_add.mp hs2 with ⟨a, ha, bc, hbc, heq_suf⟩
              rcases Set.mem_add.mp hbc with ⟨b, hb, c, hc, rfl⟩
              right
              refine Set.mem_add.mpr ⟨parikh (vs.take k₁).flatten, hpref, (a + b) + c,
                Set.mem_add.mpr ⟨a + b, ?_, c, hc, rfl⟩, by rw [← heq_suf]; abel⟩
              exact add_mem (AddSubmonoid.subset_closure ha) hb
          · left
            refine ih hm_le vs i₀ hi₀ hvs fun k hk0 hkv => ?_
            have hlt := hvi k hk0 hkv
            have hne : D.run d i₀ (vs.take k).flatten ≠ m := fun heq => hhit ⟨k, hk0, hkv, heq⟩
            omega
      exact hlen_ind us.length us i le_rfl hi hus hinter
  intro i hi j hj
  refine Set.Subset.antisymm (hsound D.states le_rfl i hi j hj) ?_
  rintro v ⟨w, hw, hrun, rfl⟩
  rcases Language.mem_kstar.mp hw with ⟨us, rfl, hus⟩
  rw [← hrun]
  exact hcomp_aux D.states le_rfl us i hi hus fun k _ _ => D.run_lt hpos hi _

/-! ### Weak-Coding Preimages of Concatenation and Kleene Star -/

private theorem preimage_concat_of_isWeakCoding {α β : Type} {g : Language.Hom α β}
    (hg : IsWeakCoding g) (L₁ L₂ : Language β) :
    (L₁ * L₂).preimage g = L₁.preimage g * L₂.preimage g := by
  ext w
  rw [Language.mem_preimage, Language.mem_mul, Language.mem_mul]
  constructor
  · rintro ⟨x, hx, y, hy, heq⟩
    have hsplit : ∀ (w : List α) (x y : List β), g w = x ++ y →
        ∃ u v : List α, g u = x ∧ g v = y ∧ u ++ v = w := by
      intro w
      induction w with
      | nil =>
        intro x y h
        simp only [Language.Hom.map_nil] at h
        have ⟨hx0, hy0⟩ := List.append_eq_nil_iff.mp h.symm
        exact ⟨[], [], by simp [hx0], by simp [hy0], rfl⟩
      | cons a w ih =>
        intro x y h
        rw [Language.Hom.map_cons] at h
        have hlen := isWeakCoding_iff.mp hg a
        cases hga : g [a] with
        | nil =>
          rw [hga, List.nil_append] at h
          obtain ⟨u, v, hu, hv, rfl⟩ := ih x y h
          exact ⟨a :: u, v, by rw [Language.Hom.map_cons, hga, List.nil_append, hu], hv, rfl⟩
        | cons b rest =>
          rw [hga] at hlen
          have hrest : rest = [] := by cases rest <;> simp_all
          subst hrest
          rw [hga, List.singleton_append] at h
          cases x with
          | nil =>
            exact ⟨[], a :: w, by simp,
              (by rw [Language.Hom.map_cons, hga, List.singleton_append]; simpa using h), rfl⟩
          | cons b' x' =>
            simp only [List.cons_append, List.cons.injEq] at h
            rcases h with ⟨rfl, htail⟩
            obtain ⟨u, v, hu, hv, rfl⟩ := ih x' y htail
            exact ⟨a :: u, v, by rw [Language.Hom.map_cons, hga, List.singleton_append, hu],
              hv, rfl⟩
    obtain ⟨u, v, hu, hv, rfl⟩ := hsplit w x y heq.symm
    exact ⟨u, by rw [Language.mem_preimage, hu]; exact hx,
      v, by rw [Language.mem_preimage, hv]; exact hy, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [Language.mem_preimage] at hu hv
    exact ⟨g u, hu, g v, hv, (Language.Hom.map_append g u v).symm⟩

/-- Language of single letters erased by `g`. -/
private def eraseLetters {α β : Type} (g : Language.Hom α β) : Language α :=
  { w | ∃ a : α, g [a] = [] ∧ w = [a] }

private theorem preimage_kstar_of_isWeakCoding {α β : Type} {g : Language.Hom α β}
    (hg : IsWeakCoding g) (L : Language β) :
    L∗.preimage g = (L.preimage g + eraseLetters g)∗ := by
  ext w
  rw [Language.mem_preimage]
  constructor
  · intro hw
    rcases Language.mem_kstar.mp hw with ⟨xs, hflat, hxs⟩
    have hsplit : ∀ (xs : List (List β)) (w : List α), g w = xs.flatten →
        (∀ x ∈ xs, x ∈ L) → w ∈ (L.preimage g + eraseLetters g)∗ := by
      intro xs
      induction xs with
      | nil =>
        intro w hgw _
        simp only [List.flatten_nil] at hgw
        induction w with
        | nil => exact Language.nil_mem_kstar _
        | cons a w ih =>
          rw [Language.Hom.map_cons] at hgw
          have ⟨hga, hgw'⟩ := List.append_eq_nil_iff.mp hgw
          have ha_mem : [a] ∈ (L.preimage g + eraseLetters g)∗ :=
            mem_kstar_of_mem (Or.inr ⟨a, hga, rfl⟩)
          simpa using append_mem_kstar ha_mem (ih hgw')
      | cons x xs ih =>
        intro w hgw hmem
        simp only [List.flatten_cons] at hgw
        let Rxs : Language β := { y | y = xs.flatten }
        have hmem_mul : w ∈ (L * Rxs).preimage g := by
          rw [Language.mem_preimage, Language.mem_mul]
          exact ⟨x, hmem x List.mem_cons_self, xs.flatten, rfl, hgw.symm⟩
        rw [preimage_concat_of_isWeakCoding hg] at hmem_mul
        rcases Language.mem_mul.mp hmem_mul with ⟨u, hu, v, hv, rfl⟩
        rw [Language.mem_preimage] at hu hv
        have hu' : u ∈ (L.preimage g + eraseLetters g)∗ := mem_kstar_of_mem (Or.inl hu)
        have hv' : v ∈ (L.preimage g + eraseLetters g)∗ :=
          ih v hv fun y hy => hmem y (List.mem_cons_of_mem _ hy)
        exact append_mem_kstar hu' hv'
    exact hsplit xs w hflat hxs
  · intro hw
    rcases Language.mem_kstar.mp hw with ⟨us, hflat, hus⟩
    subst hflat
    clear hw
    induction us with
    | nil => simp [Language.nil_mem_kstar]
    | cons u us ih =>
      rw [List.flatten_cons, Language.Hom.map_append]
      have htail := ih (fun v hv => hus v (List.mem_cons_of_mem _ hv))
      rcases hus u List.mem_cons_self with huL | ⟨a, hga, rfl⟩
      · exact append_mem_kstar (mem_kstar_of_mem huL) htail
      · rw [hga, List.nil_append]; exact htail

/-! ### Closure-Invariant Effective Weak-Coding Semilinearity -/

/-- A language `L` over alphabet `α` is effectively weak-coding semilinear if for every weak
coding `g : Fin r → α`, there is a computable map `f : RawDFA → RawSL` computing a `RawSL`
representation of `parikhImage (L.preimage g ⊓ D.lang r)`. -/
def IsEffWeakCodingSemilinear {α : Type} (L : Language α) : Prop :=
  ∀ (r : ℕ) (g : Language.Hom (Fin r) α), IsWeakCoding g →
    ∃ f : RawDFA → RawSL, Computable f ∧
      ∀ D : RawDFA, SemilinearRep.eval (rawSLToRep r (f D)) =
        parikhImage (L.preimage g ⊓ D.lang r)

theorem isEffWeakCodingSemilinear_iff {α : Type} {L : Language α} :
    IsEffWeakCodingSemilinear L ↔
      ∀ (r : ℕ) (g : Language.Hom (Fin r) α), IsWeakCoding g →
        ∃ f : RawDFA → RawSL, Computable f ∧
          ∀ D : RawDFA, SemilinearRep.eval (rawSLToRep r (f D)) =
            parikhImage (L.preimage g ⊓ D.lang r) := Iff.rfl

/-- The language family of effectively weak-coding semilinear languages. -/
def effWeakCodingSemilinearFamily : LanguageFamily :=
  ⟨fun _ _ => { L | IsEffWeakCodingSemilinear L }⟩

theorem mem_effWeakCodingSemilinearFamily_iff {α : Type} [Finite α] {L : Language α} :
    L ∈ effWeakCodingSemilinearFamily.mem α ↔ IsEffWeakCodingSemilinear L := Iff.rfl

private theorem effWeakCodingSemilinear_union {α : Type} {L₁ L₂ : Language α}
    (h₁ : IsEffWeakCodingSemilinear L₁) (h₂ : IsEffWeakCodingSemilinear L₂) :
    IsEffWeakCodingSemilinear (L₁ + L₂) := by
  intro r g hg
  obtain ⟨f₁, hf₁, hspec₁⟩ := h₁ r g hg
  obtain ⟨f₂, hf₂, hspec₂⟩ := h₂ r g hg
  refine ⟨fun D => f₁ D ++ f₂ D,
    Primrec.list_append.to_comp.comp hf₁ hf₂, fun D => ?_⟩
  rw [rawSLToRep_append, SemilinearRep.eval_append, hspec₁ D, hspec₂ D]
  have hdis : (L₁ + L₂).preimage g ⊓ D.lang r =
      (L₁.preimage g ⊓ D.lang r) + (L₂.preimage g ⊓ D.lang r) := by
    ext w
    change (g w ∈ L₁ ∨ g w ∈ L₂) ∧ w ∈ D.lang r ↔
      (g w ∈ L₁ ∧ w ∈ D.lang r) ∨ (g w ∈ L₂ ∧ w ∈ D.lang r)
    tauto
  rw [hdis, parikhImage_add]

private theorem effWeakCodingSemilinear_concat {α : Type} {L₁ L₂ : Language α}
    (h₁ : IsEffWeakCodingSemilinear L₁) (h₂ : IsEffWeakCodingSemilinear L₂) :
    IsEffWeakCodingSemilinear (L₁ * L₂) := by
  intro r g hg
  obtain ⟨f₁, hf₁, hspec₁⟩ := h₁ r g hg
  obtain ⟨f₂, hf₂, hspec₂⟩ := h₂ r g hg
  let f : RawDFA → RawSL := fun D =>
    if 0 < D.states ∧ D.start < D.states then
      (List.range D.states).flatMap fun m =>
        rawSLAdd r (f₁ (restrictRawDFA D D.start m)) (f₂ (withStartRawDFA D m))
    else []
  have hf_comp : Computable f := by
    have hcond : PrimrecPred (fun D : RawDFA => 0 < D.states ∧ D.start < D.states) :=
      (PrimrecRel.comp Primrec.nat_lt (Primrec.const 0) primrec_rawDFA_states).and
        (PrimrecRel.comp Primrec.nat_lt primrec_rawDFA_start primrec_rawDFA_states)
    have hbody : Computable (fun D : RawDFA =>
        (List.range D.states).flatMap fun m =>
          rawSLAdd r (f₁ (restrictRawDFA D D.start m)) (f₂ (withStartRawDFA D m))) := by
      refine Computable.list_flatMap (Primrec.list_range.comp primrec_rawDFA_states).to_comp ?_
      have h1 : Computable (fun p : RawDFA × ℕ => f₁ (restrictRawDFA p.1 p.1.start p.2)) :=
        hf₁.comp (primrec_restrictRawDFA.comp
          ((Primrec.fst.pair (primrec_rawDFA_start.comp Primrec.fst)).pair Primrec.snd)).to_comp
      have h2 : Computable (fun p : RawDFA × ℕ => f₂ (withStartRawDFA p.1 p.2)) :=
        hf₂.comp (primrec₂_withStartRawDFA.comp Primrec.fst Primrec.snd).to_comp
      exact (primrec₂_rawSLAdd r).to_comp.comp h1 h2
    have hdec : Computable (fun D : RawDFA => decide (0 < D.states ∧ D.start < D.states)) :=
      (Primrec.ite hcond (Primrec.const true) (Primrec.const false)).to_comp.of_eq fun D => by
        split_ifs with h
        · exact (decide_eq_true h).symm
        · exact (decide_eq_false h).symm
    exact (Computable.cond hdec hbody (Computable.const ([] : RawSL))).of_eq fun D => by
      by_cases h : 0 < D.states ∧ D.start < D.states <;> simp [f, h]
  refine ⟨f, hf_comp, fun D => ?_⟩
  rw [preimage_concat_of_isWeakCoding hg]
  by_cases hvalid : 0 < D.states ∧ D.start < D.states
  · rcases hvalid with ⟨hpos, hs⟩
    have hfD : f D = (List.range D.states).flatMap fun m =>
        rawSLAdd r (f₁ (restrictRawDFA D D.start m)) (f₂ (withStartRawDFA D m)) := by
      simp [f, hpos, hs]
    rw [hfD, rawSLToRep_flatMap, SemilinearRep.eval_flatMap]
    ext v
    simp only [Set.mem_iUnion, List.mem_range, eval_rawSLAdd, hspec₁, hspec₂, Set.mem_add,
      mem_parikhImage]
    constructor
    · rintro ⟨m, hm, _, ⟨u, ⟨hu₁, huD⟩, rfl⟩, _, ⟨w, ⟨hw₂, hwD⟩, rfl⟩, rfl⟩
      refine ⟨u ++ w, ⟨Language.mem_mul.mpr ⟨u, hu₁, w, hw₂, rfl⟩, ?_⟩, parikh_append u w⟩
      have huD' := RawDFA.mem_lang_restrict.mp huD
      have hwD' := RawDFA.mem_lang_withStart.mp hwD
      refine RawDFA.mem_lang.mpr ⟨hpos, hs, ?_⟩
      rw [RawDFA.run_append, huD'.2.2]
      exact hwD'.2.2
    · rintro ⟨_, ⟨huv, hD⟩, rfl⟩
      rcases Language.mem_mul.mp huv with ⟨u, hu₁, w, hw₂, rfl⟩
      have hD' := RawDFA.mem_lang.mp hD
      rw [RawDFA.run_append] at hD'
      let m := D.run r D.start u
      have hm : m < D.states := D.run_lt hpos hs u
      refine ⟨m, hm, parikh u,
        ⟨u, ⟨hu₁, RawDFA.mem_lang_restrict.mpr ⟨hpos, hs, rfl⟩⟩, rfl⟩,
        parikh w,
        ⟨w, ⟨hw₂, RawDFA.mem_lang_withStart.mpr ⟨hpos, hm, hD'.2.2⟩⟩, rfl⟩,
        (parikh_append u w).symm⟩
  · have hfD : f D = [] := by simp [f, hvalid]
    rw [hfD, rawSLToRep_nil, SemilinearRep.eval_nil]
    ext v
    simp only [Set.mem_empty_iff_false, mem_parikhImage, false_iff, not_exists, not_and]
    intro w hw _
    have hD := RawDFA.mem_lang.mp hw.2
    exact hvalid ⟨hD.1, hD.2.1⟩

private theorem effWeakCodingSemilinear_kstar {α : Type} {L : Language α}
    (hL : IsEffWeakCodingSemilinear L) :
    IsEffWeakCodingSemilinear (L∗) := by
  intro r g hg
  obtain ⟨fL, hfL, hspecL⟩ := hL r g hg
  let erased : List ℕ := (List.range r).filter fun a =>
    if ha : a < r then decide (g [⟨a, ha⟩] = []) else false
  let stepRaw (D : RawDFA) (i j : ℕ) : RawSL :=
    fL (restrictRawDFA D i j) ++
      erased.filterMap fun a =>
        if (D.trans.getD (i * r + a) 0) % D.states = j then
          some ((List.range r).map (fun k => if k = a then 1 else 0), [])
        else none
  let matFn (D : RawDFA) : List RawSL :=
    (List.range D.states).flatMap fun i =>
      (List.range D.states).map fun j => stepRaw D i j
  let f : RawDFA → RawSL := fun D =>
    if 0 < D.states ∧ D.start < D.states then
      let starMat := kleeneStarRawSL r D.states (matFn D)
      (D.accept.filter (· < D.states)).flatMap fun j =>
        starMat.getD (D.start * D.states + j) []
    else []
  have hstep_comp : Computable (fun p : (RawDFA × ℕ) × ℕ => stepRaw p.1.1 p.1.2 p.2) := by
    have h1 : Computable (fun p : (RawDFA × ℕ) × ℕ => fL (restrictRawDFA p.1.1 p.1.2 p.2)) :=
      hfL.comp primrec_restrictRawDFA.to_comp
    have h2_aux : Primrec (fun p : ((ℕ × List ℕ) × ℕ) × ℕ =>
        erased.filterMap fun a =>
          if (p.1.1.2.getD (p.1.2 * r + a) 0) % p.1.1.1 = p.2 then
            some ((List.range r).map (fun k => if k = a then 1 else 0), ([] : List RawVec))
          else none) := by
      refine Primrec.listFilterMap (Primrec.const erased) ?_
      have hn : Primrec (fun x : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.1) :=
        Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      have htr : Primrec (fun x : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.2) :=
        Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      have hi : Primrec (fun x : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.2) :=
        Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
      have hj : Primrec (fun x : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.1.2) :=
        Primrec.snd.comp Primrec.fst
      have ha : Primrec (fun x : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.2) := Primrec.snd
      have hcond : PrimrecPred (fun x : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ =>
          (x.1.1.1.2.getD (x.1.1.2 * r + x.2) 0) % x.1.1.1.1 = x.1.2) :=
        PrimrecRel.comp Primrec.eq
          (Primrec.nat_mod.comp
            ((Primrec.list_getD 0).comp htr
              (Primrec.nat_add.comp (Primrec.nat_mul.comp hi (Primrec.const r)) ha)) hn) hj
      have hvec : Primrec (fun a : ℕ =>
          (List.range r).map fun k => if k = a then 1 else 0) :=
        Primrec.list_map (Primrec.const (List.range r))
          (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.snd Primrec.fst)
            (Primrec.const 1) (Primrec.const 0))
      have hval : Primrec (fun x : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ =>
          some ((List.range r).map (fun k => if k = x.2 then 1 else 0), ([] : List RawVec))) :=
        Primrec.option_some.comp ((hvec.comp ha).pair (Primrec.const ([] : List RawVec)))
      exact Primrec.ite hcond hval (Primrec.const (none : Option RawLin))
    have h2 : Primrec (fun p : (RawDFA × ℕ) × ℕ =>
        erased.filterMap fun a =>
          if (p.1.1.trans.getD (p.1.2 * r + a) 0) % p.1.1.states = p.2 then
            some ((List.range r).map (fun k => if k = a then 1 else 0), ([] : List RawVec))
          else none) :=
      h2_aux.comp
        ((((primrec_rawDFA_states.comp (Primrec.fst.comp Primrec.fst)).pair
          (primrec_rawDFA_trans.comp (Primrec.fst.comp Primrec.fst))).pair
            (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)
    exact Primrec.list_append.to_comp.comp h1 h2.to_comp
  have hmat_comp : Computable matFn := by
    refine Computable.list_flatMap (Primrec.list_range.comp primrec_rawDFA_states).to_comp ?_
    refine Computable.list_map
      (Primrec.list_range.comp (primrec_rawDFA_states.comp Primrec.fst)).to_comp hstep_comp
  have hf_comp : Computable f := by
    have hcond : PrimrecPred (fun D : RawDFA => 0 < D.states ∧ D.start < D.states) :=
      (PrimrecRel.comp Primrec.nat_lt (Primrec.const 0) primrec_rawDFA_states).and
        (PrimrecRel.comp Primrec.nat_lt primrec_rawDFA_start primrec_rawDFA_states)
    have hfilt : Primrec (fun D : RawDFA => D.accept.filter (· < D.states)) := by
      have hrel : PrimrecRel (fun (j : ℕ) (D : RawDFA) => j < D.states) :=
        PrimrecRel.comp Primrec.nat_lt Primrec.fst (primrec_rawDFA_states.comp Primrec.snd)
      exact (PrimrecRel.listFilter hrel).comp primrec_rawDFA_accept Primrec.id
    have hstar : Computable (fun D : RawDFA => kleeneStarRawSL r D.states (matFn D)) :=
      (primrec₂_kleeneStarRawSL r).to_comp.comp primrec_rawDFA_states.to_comp hmat_comp
    have hbody : Computable (fun D : RawDFA =>
        (D.accept.filter (· < D.states)).flatMap fun j =>
          (kleeneStarRawSL r D.states (matFn D)).getD (D.start * D.states + j) []) := by
      refine Computable.list_flatMap hfilt.to_comp ?_
      have hidx : Primrec (fun p : RawDFA × ℕ => p.1.start * p.1.states + p.2) :=
        Primrec.nat_add.comp
          (Primrec.nat_mul.comp (primrec_rawDFA_start.comp Primrec.fst)
            (primrec_rawDFA_states.comp Primrec.fst)) Primrec.snd
      exact (Primrec.list_getD ([] : RawSL)).to_comp.comp
        (hstar.comp Computable.fst) hidx.to_comp
    have hdec : Computable (fun D : RawDFA => decide (0 < D.states ∧ D.start < D.states)) :=
      (Primrec.ite hcond (Primrec.const true) (Primrec.const false)).to_comp.of_eq fun D => by
        split_ifs with h
        · exact (decide_eq_true h).symm
        · exact (decide_eq_false h).symm
    exact (Computable.cond hdec hbody (Computable.const ([] : RawSL))).of_eq fun D => by
      by_cases h : 0 < D.states ∧ D.start < D.states <;> simp [f, h]
  refine ⟨f, hf_comp, fun D => ?_⟩
  rw [preimage_kstar_of_isWeakCoding hg]
  by_cases hvalid : 0 < D.states ∧ D.start < D.states
  · rcases hvalid with ⟨hpos, hs⟩
    let L' : Language (Fin r) := L.preimage g + eraseLetters g
    let S : ℕ → ℕ → Set (Fin r → ℕ) := fun i j =>
      { v | ∃ w ∈ L', D.run r i w = j ∧ parikh w = v }
    have hmat_spec : ∀ i < D.states, ∀ j < D.states,
        SemilinearRep.eval (rawSLToRep r ((matFn D).getD (i * D.states + j) [])) = S i j := by
      intro i hi j hj
      have hget : (matFn D).getD (i * D.states + j) [] = stepRaw D i j :=
        getD_rect_flatMap D.states D.states (fun i j => stepRaw D i j) [] hi hj
      rw [hget]
      simp only [stepRaw, rawSLToRep_append, SemilinearRep.eval_append, hspecL]
      ext v
      simp only [Set.mem_union, mem_parikhImage, SemilinearRep.mem_eval, rawSLToRep_eq_map,
        List.mem_map, List.mem_filterMap, Set.mem_ofPred_eq, S, L']
      constructor
      · rintro (⟨w, ⟨hwL, hwD⟩, rfl⟩ | ⟨_, ⟨_, ⟨a, haE, hif⟩, rfl⟩, hv⟩)
        · have hwD' := RawDFA.mem_lang_restrict.mp hwD
          exact ⟨w, Or.inl hwL, hwD'.2.2, rfl⟩
        · split_ifs at hif with hst
          · injection hif with hweq; subst hweq
            simp only [erased, List.mem_filter, List.mem_range] at haE
            rcases haE with ⟨ha_lt, hga⟩
            simp only [ha_lt, ↓reduceDIte, decide_eq_true_eq] at hga
            rw [eval_rawLin_unit ⟨a, ha_lt⟩, Set.mem_singleton_iff] at hv
            refine ⟨[⟨a, ha_lt⟩], Or.inr ⟨⟨a, ha_lt⟩, hga, rfl⟩, ?_, hv.symm⟩
            rw [RawDFA.run_singleton, RawDFA.step_def]; exact hst
      · rintro ⟨w, hwL | ⟨a, hga, rfl⟩, hrun, rfl⟩
        · left
          exact ⟨w, ⟨hwL, RawDFA.mem_lang_restrict.mpr ⟨hpos, hi, hrun⟩⟩, rfl⟩
        · right
          rw [RawDFA.run_singleton, RawDFA.step_def] at hrun
          refine ⟨rawLinToRep r ((List.range r).map (fun k => if k = a.1 then 1 else 0), []),
            ⟨_, ⟨a.1, ?_, by rw [hrun]; simp⟩, rfl⟩, ?_⟩
          · simp [erased, a.2, hga]
          · rw [eval_rawLin_unit a, Set.mem_singleton_iff]
    have hstar_spec := eval_fwIterRawSL S (matFn D) hmat_spec D.states le_rfl
    have hfw_kstar := fwPathSet_eq_kstar L' D hpos
    have hfD : f D = (D.accept.filter (· < D.states)).flatMap fun j =>
        (kleeneStarRawSL r D.states (matFn D)).getD (D.start * D.states + j) [] := by
      simp [f, hpos, hs]
    rw [hfD, rawSLToRep_flatMap, SemilinearRep.eval_flatMap]
    ext v
    simp only [Set.mem_iUnion, List.mem_filter, decide_eq_true_eq, mem_parikhImage]
    constructor
    · rintro ⟨j, ⟨hj_acc, hj_lt⟩, hv⟩
      rw [kleeneStarRawSL_eq, hstar_spec D.start hs j hj_lt, hfw_kstar D.start hs j hj_lt] at hv
      rcases hv with ⟨w, hw, hrun, rfl⟩
      exact ⟨w, ⟨hw, RawDFA.mem_lang.mpr ⟨hpos, hs, hrun ▸ hj_acc⟩⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hD⟩, rfl⟩
      have hD' := RawDFA.mem_lang.mp hD
      let j := D.run r D.start w
      have hj_lt : j < D.states := D.run_lt hpos hs w
      refine ⟨j, ⟨hD'.2.2, hj_lt⟩, ?_⟩
      rw [kleeneStarRawSL_eq, hstar_spec D.start hs j hj_lt, hfw_kstar D.start hs j hj_lt]
      exact ⟨w, hw, rfl, rfl⟩
  · have hfD : f D = [] := by simp [f, hvalid]
    rw [hfD, rawSLToRep_nil, SemilinearRep.eval_nil]
    ext v
    simp only [Set.mem_empty_iff_false, mem_parikhImage, false_iff, not_exists, not_and]
    intro w hw _
    have hD := RawDFA.mem_lang.mp hw.2
    exact hvalid ⟨hD.1, hD.2.1⟩

private theorem effWeakCodingSemilinear_interReg {α : Type} {L R : Language α}
    (hL : IsEffWeakCodingSemilinear L) (hR : R.IsRegular) :
    IsEffWeakCodingSemilinear (L ⊓ R) := by
  intro r g hg
  obtain ⟨fL, hfL, hspecL⟩ := hL r g hg
  have hRg : (R.preimage g).IsRegular := hR.preimage g
  obtain ⟨D_R, hDR⟩ := exists_rawDFA_of_isRegular hRg
  refine ⟨fun D => fL (prodRawDFA r D_R D),
    hfL.comp ((primrec₂_prodRawDFA r).comp (Primrec.const D_R) Primrec.id).to_comp, fun D => ?_⟩
  rw [hspecL, lang_prodRawDFA, hDR]
  congr 1
  ext w; simp [Language.mem_preimage, and_assoc]

private theorem effWeakCodingSemilinear_invWeakCoding {α β : Type}
    {L : Language α} {h : Language.Hom β α}
    (hL : IsEffWeakCodingSemilinear L) (hh : IsWeakCoding h) :
    IsEffWeakCodingSemilinear (L.preimage h) := by
  intro r g hg
  have hcomp : IsWeakCoding (homComp h g) := by
    rw [isWeakCoding_iff]
    intro a
    change (h (g [a])).length ≤ 1
    have hga := isWeakCoding_iff.mp hg a
    cases hu : g [a] with
    | nil => simp
    | cons b rest =>
      rw [hu] at hga
      have hnil : rest = [] := by cases rest <;> simp_all
      subst hnil
      exact isWeakCoding_iff.mp hh b
  obtain ⟨f, hf, hspec⟩ := hL r (homComp h g) hcomp
  refine ⟨f, hf, fun D => ?_⟩
  rw [hspec D]
  congr 1

private theorem effWeakCodingSemilinear_weakCoding {α β : Type} [Finite α]
    {L : Language α} {h : Language.Hom α β}
    (hL : IsEffWeakCodingSemilinear L) (hh : IsWeakCoding h) :
    IsEffWeakCodingSemilinear (L.image h) := by
  intro r g hg
  classical
  let Sync :=
    { a : α // h [a] = [] } ⊕
    { b : Fin r // g [b] = [] } ⊕
    { p : α × Fin r // ∃ c : β, h [p.1] = [c] ∧ g [p.2] = [c] }
  let : Fintype α := Fintype.ofFinite α
  let : Fintype Sync := Fintype.ofFinite Sync
  let e : Sync ≃ Fin (Fintype.card Sync) := Fintype.equivFin Sync
  let S := Fintype.card Sync
  let π₁_opt : Fin S → Option α := fun s =>
    match e.symm s with
    | Sum.inl ⟨a, _⟩ => some a
    | Sum.inr (Sum.inl _) => none
    | Sum.inr (Sum.inr ⟨p, _⟩) => some p.1
  let π₂_opt : Fin S → Option (Fin r) := fun s =>
    match e.symm s with
    | Sum.inl _ => none
    | Sum.inr (Sum.inl ⟨b, _⟩) => some b
    | Sum.inr (Sum.inr ⟨p, _⟩) => some p.2
  let π₁ : Language.Hom (Fin S) α := Language.Hom.lift fun s => (π₁_opt s).toList
  have hπ₁_wc : IsWeakCoding π₁ := by
    rw [isWeakCoding_iff]
    intro s
    simp only [π₁, Language.Hom.lift_eq_flatMap, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    cases π₁_opt s <;> simp
  have hsync : ∀ (u : List α) (v : List (Fin r)),
      h u = g v ↔ ∃ z : List (Fin S), π₁ z = u ∧ weakCodingHom π₂_opt z = v := by
    intro u v
    constructor
    · intro heq
      have haux : ∀ N : ℕ, ∀ (u : List α) (v : List (Fin r)), u.length + v.length ≤ N →
          h u = g v → ∃ z : List (Fin S), π₁ z = u ∧ weakCodingHom π₂_opt z = v := by
        intro N
        induction N with
        | zero =>
          intro u v hlen _
          have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hu; subst hv
          exact ⟨[], by simp, by simp⟩
        | succ N ih =>
          intro u v hlen huv
          cases u with
          | nil =>
            cases v with
            | nil => exact ⟨[], by simp, by simp⟩
            | cons b v' =>
              rw [Language.Hom.map_nil, Language.Hom.map_cons] at huv
              have ⟨hgb, hgv'⟩ := List.append_eq_nil_iff.mp huv.symm
              obtain ⟨z', hz1, hz2⟩ := ih [] v' (by simp at hlen ⊢; omega)
                (by simp [hgv'])
              let s := e (Sum.inr (Sum.inl ⟨b, hgb⟩))
              refine ⟨s :: z', ?_, ?_⟩
              · rw [Language.Hom.map_cons, hz1]
                simp [π₁, π₁_opt, s, Language.Hom.lift_eq_flatMap]
              · rw [Language.Hom.map_cons, weakCodingHom_singleton, hz2]
                simp [π₂_opt, s]
          | cons a u' =>
            have hha := isWeakCoding_iff.mp hh a
            cases ha_eq : h [a] with
            | nil =>
              rw [Language.Hom.map_cons, ha_eq, List.nil_append] at huv
              obtain ⟨z', hz1, hz2⟩ := ih u' v (by simp at hlen ⊢; omega) huv
              let s := e (Sum.inl ⟨a, ha_eq⟩)
              refine ⟨s :: z', ?_, ?_⟩
              · rw [Language.Hom.map_cons, hz1]
                simp [π₁, π₁_opt, s, Language.Hom.lift_eq_flatMap]
              · rw [Language.Hom.map_cons, weakCodingHom_singleton, hz2]
                simp [π₂_opt, s]
            | cons c rest_a =>
              rw [ha_eq] at hha
              have hrest_a : rest_a = [] := by cases rest_a <;> simp_all
              subst hrest_a
              cases v with
              | nil =>
                rw [Language.Hom.map_cons, ha_eq, Language.Hom.map_nil] at huv
                cases huv
              | cons b v' =>
                have hgb := isWeakCoding_iff.mp hg b
                cases hb_eq : g [b] with
                | nil =>
                  rw [Language.Hom.map_cons g, hb_eq, List.nil_append] at huv
                  obtain ⟨z', hz1, hz2⟩ := ih (a :: u') v' (by simp at hlen ⊢; omega) huv
                  let s := e (Sum.inr (Sum.inl ⟨b, hb_eq⟩))
                  refine ⟨s :: z', ?_, ?_⟩
                  · rw [Language.Hom.map_cons, hz1]
                    simp [π₁, π₁_opt, s, Language.Hom.lift_eq_flatMap]
                  · rw [Language.Hom.map_cons, weakCodingHom_singleton, hz2]
                    simp [π₂_opt, s]
                | cons c' rest_b =>
                  rw [hb_eq] at hgb
                  have hrest_b : rest_b = [] := by cases rest_b <;> simp_all
                  subst hrest_b
                  rw [Language.Hom.map_cons, ha_eq, Language.Hom.map_cons, hb_eq] at huv
                  simp only [List.singleton_append, List.cons.injEq] at huv
                  rcases huv with ⟨rfl, htail⟩
                  obtain ⟨z', hz1, hz2⟩ := ih u' v' (by simp at hlen ⊢; omega) htail
                  let s := e (Sum.inr (Sum.inr ⟨(a, b), ⟨c, ha_eq, hb_eq⟩⟩))
                  refine ⟨s :: z', ?_, ?_⟩
                  · rw [Language.Hom.map_cons, hz1]
                    simp [π₁, π₁_opt, s, Language.Hom.lift_eq_flatMap]
                  · rw [Language.Hom.map_cons, weakCodingHom_singleton, hz2]
                    simp [π₂_opt, s]
      exact haux (u.length + v.length) u v le_rfl heq
    · rintro ⟨z, rfl, rfl⟩
      induction z with
      | nil => simp
      | cons s z ih =>
        rw [Language.Hom.map_cons π₁, Language.Hom.map_append h,
          Language.Hom.map_cons (weakCodingHom π₂_opt), Language.Hom.map_append g, ih]
        congr 1
        rw [weakCodingHom_singleton]
        have h1 : π₁ [s] = (π₁_opt s).toList := by
          simp [π₁, Language.Hom.lift_eq_flatMap]
        rw [h1]
        dsimp only [π₁_opt, π₂_opt]
        rcases e.symm s with ⟨a, ha⟩ | (⟨b, hb⟩ | ⟨⟨a, b⟩, ⟨c, ha, hb⟩⟩)
        · simp [ha]
        · simp [hb]
        · simp [ha, hb]
  obtain ⟨fL, hfL, hspecL⟩ := hL S π₁ hπ₁_wc
  refine ⟨fun D => rawSLMapWeak S r π₂_opt (fL (pullbackRawDFA S r π₂_opt D)),
    (primrec_rawSLMapWeak S r π₂_opt).to_comp.comp
      (hfL.comp (primrec_pullbackRawDFA S r π₂_opt).to_comp), fun D => ?_⟩
  rw [eval_rawSLMapWeak, hspecL, lang_pullbackRawDFA, ← parikhImage_image_weakCodingHom]
  congr 1
  ext v
  change (∃ z, (z ∈ L.preimage π₁ ∧ z ∈ (D.lang r).preimage (weakCodingHom π₂_opt)) ∧
      weakCodingHom π₂_opt z = v) ↔
    (v ∈ (L.image h).preimage g ∧ v ∈ D.lang r)
  simp only [Language.mem_preimage, Language.mem_image]
  constructor
  · rintro ⟨z, ⟨hzL, hzD⟩, rfl⟩
    exact ⟨⟨π₁ z, hzL, (hsync (π₁ z) (weakCodingHom π₂_opt z)).mpr ⟨z, rfl, rfl⟩⟩, hzD⟩
  · rintro ⟨⟨u, hu, huv⟩, hvD⟩
    obtain ⟨z, hz1, hz2⟩ := (hsync u v).mp huv
    exact ⟨z, ⟨hz1.symm ▸ hu, hz2.symm ▸ hvD⟩, hz2⟩

private theorem effWeakCodingSemilinear_interNcm {α : Type} [Finite α] {L M : Language α}
    (hL : IsEffWeakCodingSemilinear L) (hM : M ∈ ncmFamily.mem α) :
    IsEffWeakCodingSemilinear (L ⊓ M) := by
  intro r g hg
  have hMg : M.preimage g ∈ ncmFamily.mem (Fin r) := isFullTrio_ncmFamily.invHom hM g
  obtain ⟨k, hk, R_M, hRM_reg, hMg_eq⟩ := lemma_lem0_ncm hMg
  let e : Fin r ⊕ Fin k ≃ Fin (r + k) := finSumFinEquiv
  let eHom : Language.Hom (Fin (r + k)) (Fin r ⊕ Fin k) := Language.Hom.lift fun i => [e.symm i]
  have hRM'_reg : (R_M.preimage eHom).IsRegular := hRM_reg.preimage eHom
  obtain ⟨D_M, hDM⟩ := exists_rawDFA_of_isRegular hRM'_reg
  let π_opt : Fin (r + k) → Option (Fin r) := fun i =>
    match e.symm i with
    | Sum.inl j => some j
    | Sum.inr _ => none
  let g' : Language.Hom (Fin (r + k)) α := homComp g (weakCodingHom π_opt)
  have hg'_wc : IsWeakCoding g' := by
    rw [isWeakCoding_iff]
    intro i
    change (g (weakCodingHom π_opt [i])).length ≤ 1
    rw [weakCodingHom_singleton]
    cases π_opt i with
    | none => simp
    | some j => exact isWeakCoding_iff.mp hg j
  obtain ⟨fL, hfL, hspecL⟩ := hL (r + k) g' hg'_wc
  let eqPairs : List (ℕ × ℕ) := (List.range k).map fun j => (r, r + j)
  have hpairs : ∀ pq ∈ eqPairs, pq.1 < r + k ∧ pq.2 < r + k := by
    intro pq hpq
    rcases List.mem_map.mp hpq with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    exact ⟨by omega, by omega⟩
  refine ⟨fun D =>
      rawSLMapWeak (r + k) r π_opt
        (rawSLFilterEqPairs (r + k) eqPairs
          (fL (prodRawDFA (r + k) D_M (pullbackRawDFA (r + k) r π_opt D)))),
    (primrec_rawSLMapWeak (r + k) r π_opt).to_comp.comp
      ((primrec_rawSLFilterEqPairs (r + k) eqPairs).to_comp.comp
        (hfL.comp
          (((primrec₂_prodRawDFA (r + k)).comp (Primrec.const D_M)
            (primrec_pullbackRawDFA (r + k) r π_opt)).to_comp))), fun D => ?_⟩
  rw [eval_rawSLMapWeak, eval_rawSLFilterEqPairs eqPairs hpairs, hspecL, lang_prodRawDFA, hDM,
    lang_pullbackRawDFA]
  have hparikh_eq :
      parikhImage
        (L.preimage g' ⊓ (R_M.preimage eHom ⊓ (D.lang r).preimage (weakCodingHom π_opt))) ∩
        { v : Fin (r + k) → ℕ | ∀ pq ∈ eqPairs, ∀ (h1 : pq.1 < r + k) (h2 : pq.2 < r + k),
          v ⟨pq.1, h1⟩ = v ⟨pq.2, h2⟩ } =
      parikhImage
        ((L.preimage g' ⊓ (R_M.preimage eHom ⊓ (D.lang r).preimage (weakCodingHom π_opt))) ⊓
        { z : List (Fin (r + k)) | ∀ pq ∈ eqPairs, ∀ (h1 : pq.1 < r + k) (h2 : pq.2 < r + k),
          parikh z ⟨pq.1, h1⟩ = parikh z ⟨pq.2, h2⟩ }) := by
    ext v
    simp only [Set.mem_inter_iff, mem_parikhImage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hbal⟩
      exact ⟨z, ⟨hz, hbal⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hbal⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, hbal⟩
  rw [hparikh_eq, ← parikhImage_image_weakCodingHom]
  congr 1
  have hpi_eq : ∀ z : List (Fin (r + k)),
      weakCodingHom π_opt z = eraseRightHom (Fin r) (Fin k) (eHom z) := by
    intro z
    induction z with
    | nil => simp
    | cons i z ih =>
      rw [Language.Hom.map_cons (weakCodingHom π_opt), weakCodingHom_singleton, ih,
        Language.Hom.map_cons eHom, Language.Hom.map_append (eraseRightHom (Fin r) (Fin k))]
      congr 1
      have he1 : eHom [i] = [e.symm i] := by simp [eHom, Language.Hom.lift_eq_flatMap]
      rw [he1]
      dsimp only [π_opt]
      cases e.symm i with
      | inl j => simp [eraseRightHom_inl]
      | inr j => simp [eraseRightHom_inr]
  have hparikh_eHom : ∀ (z : List (Fin (r + k))) (j : Fin k),
      parikh (eHom z) (Sum.inr j) = parikh z ⟨r + j.1, by omega⟩ := by
    intro z j
    induction z with
    | nil => simp
    | cons i z ih =>
      rw [Language.Hom.map_cons eHom, parikh_append, Pi.add_apply, ih, parikh_cons, Pi.add_apply]
      congr 1
      have he1 : eHom [i] = [e.symm i] := by simp [eHom, Language.Hom.lift_eq_flatMap]
      rw [he1]
      have hiff : e.symm i = Sum.inr j ↔ i = ⟨r + j.1, by omega⟩ := by
        rw [Equiv.symm_apply_eq]
        constructor
        · intro h; subst h; exact Fin.ext (by simp [e, finSumFinEquiv])
        · intro h; subst h; exact Fin.ext (by simp [e, finSumFinEquiv])
      by_cases hi : i = ⟨r + j.1, by omega⟩
      · have h1 := hiff.mpr hi
        rw [h1, hi, parikh_singleton_self, parikh_singleton_self]
      · have h1 : e.symm i ≠ Sum.inr j := fun h => hi (hiff.mp h)
        rw [parikh_singleton_ne (Ne.symm h1), parikh_singleton_ne (Ne.symm hi)]
  ext w
  change (∃ z, ((z ∈ L.preimage g' ∧ (z ∈ R_M.preimage eHom ∧
      z ∈ (D.lang r).preimage (weakCodingHom π_opt))) ∧
      ∀ pq ∈ eqPairs, ∀ (h1 : pq.1 < r + k) (h2 : pq.2 < r + k),
        parikh z ⟨pq.1, h1⟩ = parikh z ⟨pq.2, h2⟩) ∧
      weakCodingHom π_opt z = w) ↔
    w ∈ (L ⊓ M).preimage g ⊓ D.lang r
  constructor
  · rintro ⟨z, ⟨⟨hzL, ⟨hzR, hzD⟩⟩, hbal⟩, rfl⟩
    rw [Language.mem_preimage] at hzL hzR hzD
    refine ⟨?_, hzD⟩
    change g (weakCodingHom π_opt z) ∈ L ∧ g (weakCodingHom π_opt z) ∈ M
    refine ⟨hzL, ?_⟩
    change weakCodingHom π_opt z ∈ M.preimage g
    rw [hMg_eq]
    refine ⟨eHom z, ⟨hzR, fun i₁ i₂ => ?_⟩, (hpi_eq z).symm⟩
    rw [hparikh_eHom z i₁, hparikh_eHom z i₂]
    have h1 := hbal (r, r + i₁.1) (List.mem_map.mpr ⟨i₁.1, List.mem_range.mpr i₁.2, rfl⟩)
      (by omega) (by omega)
    have h2 := hbal (r, r + i₂.1) (List.mem_map.mpr ⟨i₂.1, List.mem_range.mpr i₂.2, rfl⟩)
      (by omega) (by omega)
    exact h1.symm.trans h2
  · rintro ⟨hwLM, hwD⟩
    have hwLM' : g w ∈ L ∧ g w ∈ M := hwLM
    have hwM : w ∈ M.preimage g := hwLM'.2
    rw [hMg_eq] at hwM
    rcases hwM with ⟨y, ⟨hyR, hybal⟩, hyw⟩
    let z : List (Fin (r + k)) := y.map e
    have hz_eHom : eHom z = y := by
      dsimp only [z, eHom]
      rw [Language.Hom.lift_eq_flatMap]
      clear hyR hybal hyw z
      induction y with
      | nil => rfl
      | cons a y ih => simp [ih]
    have hz_pi : weakCodingHom π_opt z = w := by rw [hpi_eq, hz_eHom, hyw]
    refine ⟨z, ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩, hz_pi⟩
    · rw [Language.mem_preimage]
      change g (weakCodingHom π_opt z) ∈ L
      rw [hz_pi]; exact hwLM'.1
    · rw [Language.mem_preimage, hz_eHom]; exact hyR
    · rw [Language.mem_preimage, hz_pi]; exact hwD
    · intro pq hpq h1 h2
      rcases List.mem_map.mp hpq with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      have h0 : parikh z ⟨r, h1⟩ = parikh (eHom z) (Sum.inr ⟨0, hk⟩) := by
        simpa using (hparikh_eHom z ⟨0, hk⟩).symm
      have hj' : parikh z ⟨r + j, h2⟩ = parikh (eHom z) (Sum.inr ⟨j, hj⟩) :=
        (hparikh_eHom z ⟨j, hj⟩).symm
      rw [h0, hj', hz_eHom]
      exact hybal ⟨0, hk⟩ ⟨j, hj⟩

/-- `effWeakCodingSemilinearFamily` is a full AFL closed under intersection with `ncmFamily`. -/
theorem isFullAFL_effWeakCodingSemilinearFamily :
    IsFullAFL effWeakCodingSemilinearFamily where
  toIsFullTrio := isFullTrio_of_weakCoding_interReg
    (fun hL hg => effWeakCodingSemilinear_weakCoding hL hg)
    (fun hL hg => effWeakCodingSemilinear_invWeakCoding hL hg)
    (fun hL hR => effWeakCodingSemilinear_interReg hL hR)
  union := fun h₁ h₂ => effWeakCodingSemilinear_union h₁ h₂
  concat := fun h₁ h₂ => effWeakCodingSemilinear_concat h₁ h₂
  kstar := fun hL => effWeakCodingSemilinear_kstar hL

theorem inter_ncm_effWeakCodingSemilinearFamily :
    interFamily effWeakCodingSemilinearFamily ncmFamily ≤ effWeakCodingSemilinearFamily := by
  intro α _ L hL
  rcases mem_interFamily_iff.mp hL with ⟨L₁, hL₁, L₂, hL₂, rfl⟩
  exact effWeakCodingSemilinear_interNcm hL₁ hL₂

/-- For any `EffectiveTrio ℱ`, `F̂_NCM(ℱ) ≤ effWeakCodingSemilinearFamily`. -/
theorem aflNcmClosure_le_effWeakCodingSemilinearFamily {ℱ : LanguageFamily}
    (E : EffectiveTrio ℱ) :
    aflNcmClosure ℱ ≤ effWeakCodingSemilinearFamily := by
  refine aflNcmClosure_le ?_ isFullAFL_effWeakCodingSemilinearFamily
    inter_ncm_effWeakCodingSemilinearFamily
  intro α _ L hL r g _
  have hpre : L.preimage g ∈ ℱ.mem (Fin r) := E.isFullTrio.invHom hL g
  obtain ⟨c, hc⟩ := E.complete hpre
  let := E.primcodable r
  refine ⟨fun D => E.parikhFn r (E.interDFAFn r (c, D)),
    (E.computable_parikhFn r).comp
      ((E.computable_interDFAFn r).comp ((Computable.const c).pair Computable.id)), fun D => ?_⟩
  rw [E.parikhFn_spec, E.interDFAFn_spec, hc]

/-! ### Main Result: Corollary (`main.tex:495`) -/

/-- **Corollary (`main.tex:495`)**: Let `ℱ` be a full trio whose semilinearity and regular
intersection properties are effective (`E : EffectiveTrio ℱ`). Then:
1. For every `L ∈ (aflNcmClosure ℱ).mem (Fin d)`, there is a computable function
   `f : RawDFA → RawSL` computing a semilinear representation of `parikhImage (L ⊓ D.lang d)`,
   yielding computable emptiness (`D ↦ rawSLIsEmpty (f D)`), computable infiniteness
   (`D ↦ rawSLIsInfinite d (f D)`), and decidable membership (`IsRecursive L`).
2. `aflNcmClosure ℱ` is strictly contained in `recursiveFamily`. -/
theorem cor_effective_decidable_and_strict_recursive {ℱ : LanguageFamily}
    (E : EffectiveTrio ℱ) :
    (∀ (d : ℕ) (L : Language (Fin d)), L ∈ (aflNcmClosure ℱ).mem (Fin d) →
      (∃ f : RawDFA → RawSL, Computable f ∧
        (∀ D : RawDFA,
          SemilinearRep.eval (rawSLToRep d (f D)) = parikhImage (L ⊓ D.lang d)) ∧
        (∀ D : RawDFA, rawSLIsEmpty (f D) = true ↔ L ⊓ D.lang d = 0) ∧
        (∀ D : RawDFA, rawSLIsInfinite d (f D) = true ↔ (L ⊓ D.lang d).Infinite)) ∧
      IsRecursive L) ∧
    aflNcmClosure ℱ < recursiveFamily := by
  have hle_eff := aflNcmClosure_le_effWeakCodingSemilinearFamily E
  have hfin : ∀ (d : ℕ) (L : Language (Fin d)), L ∈ (aflNcmClosure ℱ).mem (Fin d) →
      (∃ f : RawDFA → RawSL, Computable f ∧
        (∀ D : RawDFA,
          SemilinearRep.eval (rawSLToRep d (f D)) = parikhImage (L ⊓ D.lang d)) ∧
        (∀ D : RawDFA, rawSLIsEmpty (f D) = true ↔ L ⊓ D.lang d = 0) ∧
        (∀ D : RawDFA, rawSLIsInfinite d (f D) = true ↔ (L ⊓ D.lang d).Infinite)) ∧
      IsRecursive L := by
    intro d L hL
    have heff : IsEffWeakCodingSemilinear L := hle_eff (Fin d) hL
    let idHom : Language.Hom (Fin d) (Fin d) := Language.Hom.lift fun a => [a]
    have hid_wc : IsWeakCoding idHom := by
      rw [isWeakCoding_iff]; intro a; simp [idHom, Language.Hom.lift_eq_flatMap]
    have hpre_id : L.preimage idHom = L := by
      ext w
      rw [Language.mem_preimage]
      have hid : idHom w = w := by
        dsimp only [idHom]
        rw [Language.Hom.lift_eq_flatMap]
        induction w with
        | nil => rfl
        | cons a w ih => simp [ih]
      rw [hid]
    obtain ⟨f, hf, hspec⟩ := heff d idHom hid_wc
    simp only [hpre_id] at hspec
    have hempty : ∀ D : RawDFA, rawSLIsEmpty (f D) = true ↔ L ⊓ D.lang d = 0 := by
      intro D
      rw [rawSLIsEmpty_iff d, hspec D]
      constructor
      · intro h
        ext w
        refine ⟨fun hw => ?_, fun h0 => False.elim h0⟩
        have hp : parikh w ∈ parikhImage (L ⊓ D.lang d) := mem_parikhImage.mpr ⟨w, hw, rfl⟩
        rw [h] at hp; exact hp
      · intro h
        rw [h]; ext v; simp only [mem_parikhImage, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hw, _⟩; exact hw
    have hinf : ∀ D : RawDFA, rawSLIsInfinite d (f D) = true ↔ (L ⊓ D.lang d).Infinite := by
      intro D
      rw [rawSLIsInfinite_iff d, hspec D]
      constructor
      · intro hpi hfin
        have hpi_eq : parikhImage (L ⊓ D.lang d) =
            parikh '' (L ⊓ D.lang d : Set (List (Fin d))) :=
          Set.ext fun v => mem_parikhImage
        rw [hpi_eq] at hpi
        exact hpi (hfin.image parikh)
      · intro hLinf
        by_contra hpi_fin
        rw [Set.not_infinite] at hpi_fin
        have hlen_bdd : ∃ B : ℕ, ∀ v ∈ parikhImage (L ⊓ D.lang d), ∑ i : Fin d, v i ≤ B := by
          let img : Set ℕ :=
            (fun v : Fin d → ℕ => ∑ i : Fin d, v i) '' parikhImage (L ⊓ D.lang d)
          have hfin_img : img.Finite := hpi_fin.image _
          exact ⟨hfin_img.toFinset.sup id, fun v hv =>
            Finset.le_sup (f := id) (hfin_img.mem_toFinset.mpr ⟨v, hv, rfl⟩)⟩
        obtain ⟨B, hB⟩ := hlen_bdd
        have hsub : (L ⊓ D.lang d : Set (List (Fin d))) ⊆ { w | w.length ≤ B } := by
          intro w hw
          have hle := hB (parikh w) (mem_parikhImage.mpr ⟨w, hw, rfl⟩)
          rwa [sum_parikh_eq_length] at hle
        have hfin_len : ({ w : List (Fin d) | w.length ≤ B }).Finite := by
          have hlists : ({ w : List (Fin d) | w.length ≤ B } : Set (List (Fin d))) =
              ⋃ k ∈ Finset.range (B + 1),
                ((List.replicate k (List.finRange d)).sections.toFinset : Set (List (Fin d))) := by
            ext w
            simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
              Finset.mem_coe, List.mem_toFinset, List.mem_sections_replicate]
            constructor
            · intro hw; exact ⟨w.length, hw, rfl, fun a _ => List.mem_finRange a⟩
            · rintro ⟨k, hk, hwk, _⟩; omega
          rw [hlists]
          exact (Finset.range (B + 1)).finite_toSet.biUnion fun _ _ => Finset.finite_toSet _
        exact hLinf (hfin_len.subset hsub)
    have hrec : IsRecursive L := by
      rw [isRecursive_iff]
      let dec : List (Fin d) → Bool := fun w => !(rawSLIsEmpty (f (wordRawDFA d w)))
      have hdec_comp : Computable dec :=
        Primrec.not.to_comp.comp
          (primrec_rawSLIsEmpty.to_comp.comp (hf.comp (primrec_wordRawDFA d).to_comp))
      refine ComputablePred.computable_iff.mpr ⟨dec, hdec_comp, ?_⟩
      funext w
      apply propext
      simp only [dec, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hempty, lang_wordRawDFA]
      constructor
      · intro hw hemp
        have hmem : w ∈ (L ⊓ ({w} : Language (Fin d))) := ⟨hw, rfl⟩
        rw [hemp] at hmem; exact hmem
      · intro hne
        by_contra hnot
        apply hne
        ext u
        refine ⟨?_, fun h0 => False.elim h0⟩
        rintro ⟨huL, rfl⟩
        exact hnot huL
    exact ⟨⟨f, hf, hspec, hempty, hinf⟩, hrec⟩
  have hle_rec : aflNcmClosure ℱ ≤ recursiveFamily := by
    intro α _ L hL
    obtain ⟨d, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    let eHom : Language.Hom (Fin d) α := Language.Hom.lift fun i => [e.symm i]
    have hpre : L.preimage eHom ∈ (aflNcmClosure ℱ).mem (Fin d) :=
      (isFullAFL_aflNcmClosure ℱ).invHom hL eHom
    exact ⟨d, e, (hfin d _ hpre).2⟩
  refine ⟨hfin, lt_of_le_of_ne hle_rec fun heq => ?_⟩
  exact not_isHomClosed_recursiveFamily (heq ▸ (isFullAFL_aflNcmClosure ℱ).hom)

/-! ### Non-Vacuity Witness: `regFamily` is an `EffectiveTrio` -/

/-- Single-letter transition matrix of `D : RawDFA` on `Fin d` as an `n × n` `RawSL` matrix. -/
private def dfaStepMatrix (d : ℕ) (D : RawDFA) : List RawSL :=
  (List.range D.states).flatMap fun i =>
    (List.range D.states).map fun j =>
      (List.range d).filterMap fun a =>
        if (D.trans.getD (i * d + a) 0) % D.states = j then
          some ((List.range d).map (fun k => if k = a then 1 else 0), [])
        else none

private theorem primrec_dfaStepMatrix (d : ℕ) : Primrec (dfaStepMatrix d) := by
  have haux : Primrec (fun p : ℕ × List ℕ =>
      (List.range p.1).flatMap fun i =>
        (List.range p.1).map fun j =>
          (List.range d).filterMap fun a =>
            if (p.2.getD (i * d + a) 0) % p.1 = j then
              some ((List.range d).map (fun k => if k = a then 1 else 0), ([] : List RawVec))
            else none) := by
    refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst) ?_
    refine Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) ?_
    refine Primrec.listFilterMap (Primrec.const (List.range d)) ?_
    have hn : Primrec (fun x : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have htr : Primrec (fun x : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hi : Primrec (fun x : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hj : Primrec (fun x : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.1.2) :=
      Primrec.snd.comp Primrec.fst
    have ha : Primrec (fun x : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ => x.2) := Primrec.snd
    have hcond : PrimrecPred (fun x : (((ℕ × List ℕ) × ℕ) × ℕ) × ℕ =>
        (x.1.1.1.2.getD (x.1.1.2 * d + x.2) 0) % x.1.1.1.1 = x.1.2) :=
      PrimrecRel.comp Primrec.eq
        (Primrec.nat_mod.comp
          ((Primrec.list_getD 0).comp htr
            (Primrec.nat_add.comp (Primrec.nat_mul.comp hi (Primrec.const d)) ha)) hn) hj
    have hvec : Primrec (fun a : ℕ => (List.range d).map fun k => if k = a then 1 else 0) :=
      Primrec.list_map (Primrec.const (List.range d))
        (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.snd Primrec.fst)
          (Primrec.const 1) (Primrec.const 0))
    exact Primrec.ite hcond
      (Primrec.option_some.comp ((hvec.comp ha).pair (Primrec.const ([] : List RawVec))))
      (Primrec.const (none : Option RawLin))
  exact haux.comp (primrec_rawDFA_states.pair primrec_rawDFA_trans)

/-- Computable Parikh semilinear representation of a `RawDFA` via Floyd–Warshall Kleene star. -/
def rawDFAParikh (d : ℕ) (D : RawDFA) : RawSL :=
  if 0 < D.states ∧ D.start < D.states then
    let starMat := kleeneStarRawSL d D.states (dfaStepMatrix d D)
    (D.accept.filter (· < D.states)).flatMap fun j =>
      starMat.getD (D.start * D.states + j) []
  else []

theorem primrec_rawDFAParikh (d : ℕ) : Primrec (rawDFAParikh d) := by
  unfold rawDFAParikh
  have hcond : PrimrecPred (fun D : RawDFA => 0 < D.states ∧ D.start < D.states) :=
    (PrimrecRel.comp Primrec.nat_lt (Primrec.const 0) primrec_rawDFA_states).and
      (PrimrecRel.comp Primrec.nat_lt primrec_rawDFA_start primrec_rawDFA_states)
  have hfilt : Primrec (fun D : RawDFA => D.accept.filter (· < D.states)) := by
    have hrel : PrimrecRel (fun (j : ℕ) (D : RawDFA) => j < D.states) :=
      PrimrecRel.comp Primrec.nat_lt Primrec.fst (primrec_rawDFA_states.comp Primrec.snd)
    exact (PrimrecRel.listFilter hrel).comp primrec_rawDFA_accept Primrec.id
  have hstar : Primrec (fun D : RawDFA => kleeneStarRawSL d D.states (dfaStepMatrix d D)) :=
    (primrec₂_kleeneStarRawSL d).comp primrec_rawDFA_states (primrec_dfaStepMatrix d)
  have hbody : Primrec (fun D : RawDFA =>
      (D.accept.filter (· < D.states)).flatMap fun j =>
        (kleeneStarRawSL d D.states (dfaStepMatrix d D)).getD (D.start * D.states + j) []) := by
    refine Primrec.list_flatMap hfilt ?_
    have hidx : Primrec (fun p : RawDFA × ℕ => p.1.start * p.1.states + p.2) :=
      Primrec.nat_add.comp
        (Primrec.nat_mul.comp (primrec_rawDFA_start.comp Primrec.fst)
          (primrec_rawDFA_states.comp Primrec.fst)) Primrec.snd
    exact (Primrec.list_getD ([] : RawSL)).comp (hstar.comp Primrec.fst) hidx
  exact Primrec.ite hcond hbody (Primrec.const ([] : RawSL))

theorem eval_rawDFAParikh (d : ℕ) (D : RawDFA) :
    SemilinearRep.eval (rawSLToRep d (rawDFAParikh d D)) = parikhImage (D.lang d) := by
  by_cases hvalid : 0 < D.states ∧ D.start < D.states
  · rcases hvalid with ⟨hpos, hs⟩
    let L1 : Language (Fin d) := { w | ∃ a : Fin d, w = [a] }
    have hL1_star : L1∗ = ⊤ := by
      ext w
      refine iff_true_intro ?_
      induction w with
      | nil => exact Language.nil_mem_kstar L1
      | cons a w ih =>
        have ha : [a] ∈ L1 := ⟨a, rfl⟩
        exact append_mem_kstar (mem_kstar_of_mem ha) ih
    let S : ℕ → ℕ → Set (Fin d → ℕ) := fun i j =>
      { v | ∃ w ∈ L1, D.run d i w = j ∧ parikh w = v }
    have hmat_spec : ∀ i < D.states, ∀ j < D.states,
        SemilinearRep.eval (rawSLToRep d ((dfaStepMatrix d D).getD (i * D.states + j) [])) =
          S i j := by
      intro i hi j hj
      rw [dfaStepMatrix, getD_rect_flatMap D.states D.states _ [] hi hj]
      ext v
      simp only [SemilinearRep.mem_eval, rawSLToRep_eq_map, List.mem_map, List.mem_filterMap,
        List.mem_range, Set.mem_ofPred_eq, S, L1]
      constructor
      · rintro ⟨_, ⟨_, ⟨a, ha_lt, hif⟩, rfl⟩, hv⟩
        split_ifs at hif with hst
        · injection hif with hweq; subst hweq
          rw [eval_rawLin_unit ⟨a, ha_lt⟩, Set.mem_singleton_iff] at hv
          exact ⟨[⟨a, ha_lt⟩], ⟨⟨a, ha_lt⟩, rfl⟩,
            by rw [RawDFA.run_singleton, RawDFA.step_def]; exact hst, hv.symm⟩
      · rintro ⟨_, ⟨a, rfl⟩, hrun, rfl⟩
        rw [RawDFA.run_singleton, RawDFA.step_def] at hrun
        refine ⟨rawLinToRep d ((List.range d).map (fun k => if k = a.1 then 1 else 0), []),
          ⟨_, ⟨a.1, a.2, by rw [hrun]; simp⟩, rfl⟩, ?_⟩
        rw [eval_rawLin_unit a, Set.mem_singleton_iff]
    have hstar_spec := eval_fwIterRawSL S (dfaStepMatrix d D) hmat_spec D.states le_rfl
    have hfw_kstar := fwPathSet_eq_kstar L1 D hpos
    have hraw : rawDFAParikh d D = (D.accept.filter (· < D.states)).flatMap fun j =>
        (kleeneStarRawSL d D.states (dfaStepMatrix d D)).getD (D.start * D.states + j) [] := by
      simp [rawDFAParikh, hpos, hs]
    rw [hraw, rawSLToRep_flatMap, SemilinearRep.eval_flatMap]
    ext v
    simp only [Set.mem_iUnion, List.mem_filter, decide_eq_true_eq, mem_parikhImage]
    constructor
    · rintro ⟨j, ⟨hj_acc, hj_lt⟩, hv⟩
      rw [kleeneStarRawSL_eq, hstar_spec D.start hs j hj_lt, hfw_kstar D.start hs j hj_lt] at hv
      rcases hv with ⟨w, _, hrun, rfl⟩
      exact ⟨w, RawDFA.mem_lang.mpr ⟨hpos, hs, hrun ▸ hj_acc⟩, rfl⟩
    · rintro ⟨w, hwD, rfl⟩
      have hwD' := RawDFA.mem_lang.mp hwD
      let j := D.run d D.start w
      have hj_lt : j < D.states := D.run_lt hpos hs w
      refine ⟨j, ⟨hwD'.2.2, hj_lt⟩, ?_⟩
      rw [kleeneStarRawSL_eq, hstar_spec D.start hs j hj_lt, hfw_kstar D.start hs j hj_lt, hL1_star]
      exact ⟨w, trivial, rfl, rfl⟩
  · have hraw : rawDFAParikh d D = [] := by simp [rawDFAParikh, hvalid]
    rw [hraw, rawSLToRep_nil, SemilinearRep.eval_nil]
    ext v
    simp only [Set.mem_empty_iff_false, mem_parikhImage, false_iff, not_exists, not_and]
    intro w hw _
    have hD := RawDFA.mem_lang.mp hw
    exact hvalid ⟨hD.1, hD.2.1⟩

/-- Non-vacuity witness for `EffectiveTrio` and Corollary (`main.tex:495`): the family of regular
languages `regFamily` is an `EffectiveTrio`. -/
def effRegTrio : EffectiveTrio regFamily where
  isFullTrio :=
    ⟨isHomClosed_iff.mpr fun hL h =>
        mem_regFamily_iff.mpr (isRegular_image_hom (mem_regFamily_iff.mp hL) h),
     fun hL h => mem_regFamily_iff.mpr ((mem_regFamily_iff.mp hL).preimage h),
     fun hL hR => mem_regFamily_iff.mpr (Cslib.Language.IsRegular.inf (mem_regFamily_iff.mp hL) hR)⟩
  Code := fun _ => RawDFA
  primcodable := fun _ => inferInstance
  decode := fun {d} D => D.lang d
  sound := fun {d} D => mem_regFamily_iff.mpr (D.isRegular_lang d)
  complete := fun {_} {_} hR => exists_rawDFA_of_isRegular (mem_regFamily_iff.mp hR)
  parikhFn := rawDFAParikh
  computable_parikhFn := fun d => (primrec_rawDFAParikh d).to_comp
  parikhFn_spec := fun {d} D => eval_rawDFAParikh d D
  interDFAFn := fun d p => prodRawDFA d p.1 p.2
  computable_interDFAFn := fun d => (primrec₂_prodRawDFA d).to_comp
  interDFAFn_spec := fun {d} D₁ D₂ => lang_prodRawDFA d D₁ D₂

end Papers.arxiv_2212_01301
