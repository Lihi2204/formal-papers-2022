module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Tarau, "Abductive Reasoning in
   Intuitionistic Propositional Logic via Theorem Synthesis", arXiv:2205.05728,
   https://arxiv.org/abs/2205.05728. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05728.Mints

import Cslib.Logics.Propositional.NaturalDeduction.Lemmas
import CslibFrontier.Foundations.Data.List.EraseDups

/-!
# Example 9 and Alternative Axiomatization of Here-and-There Logic (Section 4.2)

This module formalizes Example 9 and the closing Here-and-There axiomatization result of Section 4.2
(`main.tex:1022-1039`) of Paul Tarau, *"Abductive Reasoning in Intuitionistic Propositional Logic
via Theorem Synthesis"* (`arXiv:2205.05728`):

- `example_imp_neg_iff_neg` (`main.tex:1033-1034`): `iprover ((g → ¬g) ↔ ¬g) = true`.
- `example_mints_ht_cprover` (`main.tex:1025-1026`): `weakestMintsPremise cprover` on the
  Here-and-There axiom `f ∨ (f → g) ∨ ¬g` returns `[true]`.
- `example_mints_ht_iprover` (`main.tex:1027-1028`): for distinct `f ≠ g`,
  `weakestMintsPremise iprover` on `f ∨ (f → g) ∨ ¬g` returns a duplicate-free list containing
  exactly the four premises `f`, `¬g`, `f → g`, and `g → ¬g`, together with an unconditional
  ground witness on `Fin 2`.
- `hereAndThere_iff_hereAndThereAlt` (`main.tex:1036-1038`): replacing `¬g` with `g → ¬g` yields
  an equivalent axiomatization of the logic of here-and-there over `IPL`.
-/

public section

universe u

namespace Papers.arxiv_2205_05728

open Cslib.Logic Cslib.Logic.InferenceSystem Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

private inductive World3M : Type where
  | w0
  | w1
  | w2

private abbrev chain3M {Atom : Type u} (v0 v1 v2 : Atom → Prop)
    (h01 : ∀ a, v0 a → v1 a) (h12 : ∀ a, v1 a → v2 a) : KripkeModel.{u, 0} Atom where
  World := World3M
  le w₁ w₂ := match w₁, w₂ with
    | .w0, _ => True
    | .w1, .w1 | .w1, .w2 => True
    | .w2, .w2 => True
    | _, _ => False
  le_refl w := by cases w <;> trivial
  le_trans {w₁ w₂ w₃} h₁ h₂ := by cases w₁ <;> cases w₂ <;> cases w₃ <;> simp_all
  val w a := match w with | .w0 => v0 a | .w1 => v1 a | .w2 => v2 a
  val_mono {w₁ w₂ a} hle ha := by cases w₁ <;> cases w₂ <;> simp_all

private abbrev fork3M {Atom : Type u} (v0 v1 v2 : Atom → Prop)
    (h01 : ∀ a, v0 a → v1 a) (h02 : ∀ a, v0 a → v2 a) : KripkeModel.{u, 0} Atom where
  World := World3M
  le w₁ w₂ := match w₁, w₂ with
    | .w0, _ => True
    | .w1, .w1 => True
    | .w2, .w2 => True
    | _, _ => False
  le_refl w := by cases w <;> trivial
  le_trans {w₁ w₂ w₃} h₁ h₂ := by cases w₁ <;> cases w₂ <;> cases w₃ <;> simp_all
  val w a := match w with | .w0 => v0 a | .w1 => v1 a | .w2 => v2 a
  val_mono {w₁ w₂ a} hle ha := by cases w₁ <;> cases w₂ <;> simp_all

private theorem iprover_true_kripke {Atom : Type u} [DecidableEq Atom]
    {F : ExtFormula Atom}
    (h : ∀ (M : KripkeModel.{u, u} Atom) (w : M.World), M.Forces w F.toProposition) :
    iprover F = true :=
  (iprover_eq_true_iff F).mpr ((derivableIn_ipl_iff_kripkeValid F.toProposition).mpr h)

private theorem iprover_false_bool {Atom : Type u} [DecidableEq Atom]
    {F : ExtFormula Atom} (val : Atom → Bool)
    (h : evalBool val F.toProposition = false) : iprover F = false := by
  rw [Bool.eq_false_iff]
  intro hp
  have hcpl : DerivableIn (ND₁ (CPL Atom)) F.toProposition :=
    derivableIn_weaken_ax ((iprover_eq_true_iff F).mp hp) (Set.empty_subset _)
  have ht := (isClassicalTautology_iff _).mp (bool_sound hcpl) val
  rw [h] at ht
  exact Bool.noConfusion ht

/-- Equivalence `iprover ((g → ¬g) ↔ ¬g) = true` observed in Section 4.2 (`main.tex:1033-1034`). -/
theorem example_imp_neg_iff_neg {Atom : Type u} [DecidableEq Atom] (g : Atom) :
    iprover (.iff (.imp (.atom g) (.neg (.atom g))) (.neg (.atom g))) = true := by
  refine iprover_true_kripke fun M _ ↦ ⟨?_, ?_⟩
  · intro v _ hgg u hvu hgu
    exact hgg u hvu hgu u (M.le_refl u) hgu
  · intro v _ hng u hvu _ t hut hgt
    exact hng t (M.le_trans hvu hut) hgt

/-- Example 9 (`cprover`, `main.tex:1025-1026`): `weakestMintsPremise cprover` on the
Here-and-There axiom `f ∨ (f → g) ∨ ¬g` returns `[true]`. -/
theorem example_mints_ht_cprover {Atom : Type u} [DecidableEq Atom] (f g : Atom) :
    let ht : ExtFormula Atom := .or (.atom f) (.or (.imp (.atom f) (.atom g)) (.neg (.atom g)))
    weakestMintsPremise cprover none ht = [.verum] := by
  intro ht
  have hmemCand : .verum ∈ mintsPremiseCandidates none ht := by
    rw [mem_mintsPremiseCandidates_iff]
    exact ⟨[], List.nil_sublist _, 0, Nat.zero_le _, [], by simp, [], by simp, rfl⟩
  have hnotBot : cprover (ExtFormula.imp .verum .falsum : ExtFormula Atom) = false := by
    rw [Bool.eq_false_iff]
    intro h
    have ht' := (isClassicalTautology_iff _).mp
      ((cprover_eq_true_iff_tautology _).mp h) (fun _ ↦ false)
    simp at ht'
  have hht : cprover (.imp .verum ht) = true := by
    rw [cprover_eq_true_iff_tautology, isClassicalTautology_iff]
    intro val
    simp only [ht, ExtFormula.toProposition_imp, ExtFormula.toProposition_verum,
      ExtFormula.toProposition_or, ExtFormula.toProposition_neg, ExtFormula.toProposition_atom,
      evalBool_imp, evalBool_or, evalBool_atom]
    cases val f <;> cases val g <;> rfl
  have hmemAny : .verum ∈ anyMintsPremise cprover none ht :=
    (mem_anyMintsPremise_iff cprover none ht .verum).mpr ⟨hmemCand, hnotBot, hht⟩
  exact weakestMintsPremise_of_mem_verum cprover none ht hmemAny

/-- Example 9 (`iprover`, `main.tex:1027-1028`): for distinct atoms `f ≠ g`,
`weakestMintsPremise iprover` on the Here-and-There axiom `f ∨ (f → g) ∨ ¬g` returns a
duplicate-free list consisting of exactly the four premises `f`, `¬g`, `f → g`, and `g → ¬g`. -/
theorem example_mints_ht_iprover {Atom : Type u} [DecidableEq Atom] {f g : Atom} (hfg : f ≠ g) :
    let ht : ExtFormula Atom := .or (.atom f) (.or (.imp (.atom f) (.atom g)) (.neg (.atom g)))
    let out := weakestMintsPremise iprover none ht
    out.Nodup ∧
    ∀ P : ExtFormula Atom, P ∈ out ↔
      P = .atom f ∨ P = .neg (.atom g) ∨
      P = .imp (.atom f) (.atom g) ∨ P = .imp (.atom g) (.neg (.atom g)) := by
  intro ht out
  have hatoms : ht.atoms = [f, g] := by
    have hraw : ht.atomsRaw = [f, f, g, g] := rfl
    rw [ExtFormula.atoms_eq_eraseDups, hraw, List.eraseDups_cons]
    simp [hfg.symm, List.eraseDups_cons]
  have habd : abduciblesOf ht none = [f, g] := hatoms
  let Mchain := chain3M (fun _ ↦ False) (fun x ↦ x = f) (fun x ↦ x = f ∨ x = g)
    (fun _ h ↦ False.elim h) (fun _ h ↦ Or.inl h)
  let Mfork := fork3M (fun _ ↦ False) (fun x ↦ x = f) (fun x ↦ x = g)
    (fun _ h ↦ False.elim h) (fun _ h ↦ False.elim h)
  have hnotHT_chain : ¬Mchain.Forces .w0 ht.toProposition := by
    rintro (hf0 | hfg0 | hng0)
    · exact hf0
    · exact hfg.symm (hfg0 .w1 trivial rfl)
    · exact hng0 .w2 trivial (Or.inr rfl)
  have hnotHT_fork : ¬Mfork.Forces .w0 ht.toProposition := by
    rintro (hf0 | hfg0 | hng0)
    · exact hf0
    · exact hfg.symm (hfg0 .w1 trivial rfl)
    · exact hng0 .w2 trivial rfl
  have hrefuteChain : ∀ {P : ExtFormula Atom}, iprover (.imp P ht) = true →
      Mchain.Forces .w0 P.toProposition → False := fun hp hP ↦
    hnotHT_chain (kripke_sound ((iprover_eq_true_iff _).mp hp) Mchain .w0 .w0 trivial hP)
  have hrefuteFork : ∀ {P : ExtFormula Atom}, iprover (.imp P ht) = true →
      Mfork.Forces .w0 P.toProposition → False := fun hp hP ↦
    hnotHT_fork (kripke_sound ((iprover_eq_true_iff _).mp hp) Mfork .w0 .w0 trivial hP)
  have herase1 : ∀ φ : ExtFormula Atom, ([φ] : List (ExtFormula Atom)).eraseDups = [φ] :=
    fun φ ↦ List.eraseDups_eq_self.mpr (List.nodup_singleton φ)
  have herase2 : ∀ a b : ExtFormula Atom,
      joinWithOp .and ([a, b].eraseDups) = if b = a then a else .and a b := by
    intro a b
    rw [List.eraseDups_cons]
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba, herase1]
  have hf_cand : .atom f ∈ mintsPremiseCandidates none ht := by
    rw [mem_mintsPremiseCandidates_iff, habd]
    exact ⟨[f], List.Sublist.cons_cons _ (List.nil_sublist _), 1, by simp, [f], by simp,
      [.atom f], by simp, by simp [herase1]⟩
  have hng_cand : .neg (.atom g) ∈ mintsPremiseCandidates none ht := by
    rw [mem_mintsPremiseCandidates_iff, habd]
    exact ⟨[g], List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)), 1, by simp,
      [g], by simp, [.neg (.atom g)], by simp, by simp [herase1]⟩
  have hfg_cand : .imp (.atom f) (.atom g) ∈ mintsPremiseCandidates none ht := by
    rw [mem_mintsPremiseCandidates_iff, habd]
    exact ⟨[f, g], List.Sublist.refl _, 2, by simp, [f, g], by simp,
      [.imp (.atom f) (.atom g)], by simp, by simp [herase1]⟩
  have hgng_cand : .imp (.atom g) (.neg (.atom g)) ∈ mintsPremiseCandidates none ht := by
    rw [mem_mintsPremiseCandidates_iff, habd]
    exact ⟨[g], List.Sublist.cons _ (List.Sublist.cons_cons _ (List.nil_sublist _)), 2, by simp,
      [g, g], by simp, [.imp (.atom g) (.neg (.atom g))], by simp, by simp [herase1]⟩
  have hf_any : .atom f ∈ anyMintsPremise iprover none ht := by
    rw [mem_anyMintsPremise_iff]
    exact ⟨hf_cand, iprover_false_bool (fun _ ↦ true) (by simp),
      iprover_true_kripke fun _ _ _ _ hf ↦ Or.inl hf⟩
  have hng_any : .neg (.atom g) ∈ anyMintsPremise iprover none ht := by
    rw [mem_anyMintsPremise_iff]
    exact ⟨hng_cand, iprover_false_bool (fun _ ↦ false) (by simp),
      iprover_true_kripke fun _ _ _ _ hng ↦ Or.inr (Or.inr hng)⟩
  have hfg_any : .imp (.atom f) (.atom g) ∈ anyMintsPremise iprover none ht := by
    rw [mem_anyMintsPremise_iff]
    exact ⟨hfg_cand, iprover_false_bool (fun _ ↦ true) (by simp),
      iprover_true_kripke fun _ _ _ _ hfg' ↦ Or.inr (Or.inl hfg')⟩
  have hgng_any : .imp (.atom g) (.neg (.atom g)) ∈ anyMintsPremise iprover none ht := by
    rw [mem_anyMintsPremise_iff]
    exact ⟨hgng_cand, iprover_false_bool (fun _ ↦ false) (by simp),
      iprover_true_kripke fun M _ v _ hgng ↦ Or.inr (Or.inr fun u hvu hgu ↦
        hgng u hvu hgu u (M.le_refl u) hgu)⟩
  have hatoms_cases : ∀ P ∈ mintsPremiseCandidates none ht,
      ∃ atoms : List Atom,
        (atoms = [] ∨ atoms = [f] ∨ atoms = [g] ∨ atoms = [f, f] ∨ atoms = [g, g] ∨
          atoms = [f, g]) ∧
        ∃ raw ∈ mintsConjunctsFuel atoms.length atoms,
          P = joinWithOp .and raw.eraseDups := by
    intro P hP
    rw [mem_mintsPremiseCandidates_iff, habd] at hP
    obtain ⟨chosen, hsub, len, hlen, atoms, hat, raw, hraw, rfl⟩ := hP
    have hch' : chosen = [] ∨ chosen = [f] ∨ chosen = [g] ∨ chosen = [f, g] := by
      cases hsub with
      | cons _ h1 =>
        cases h1 with
        | cons _ h2 => cases h2; exact Or.inl rfl
        | cons_cons _ h2 => cases h2; exact Or.inr (Or.inr (Or.inl rfl))
      | cons_cons _ h1 =>
        cases h1 with
        | cons _ h2 => cases h2; exact Or.inr (Or.inl rfl)
        | cons_cons _ h2 => cases h2; exact Or.inr (Or.inr (Or.inr rfl))
    have hlen' : len = 0 ∨ len = 1 ∨ len = 2 := by
      simp only [List.length_cons, List.length_nil] at hlen
      omega
    have hat' : atoms = [] ∨ atoms = [f] ∨ atoms = [g] ∨ atoms = [f, f] ∨ atoms = [g, g] ∨
        atoms = [f, g] := by
      rcases hch' with rfl | rfl | rfl | rfl <;> rcases hlen' with rfl | rfl | rfl <;>
        simp at hat <;> simp [hat]
    exact ⟨atoms, hat', raw, hraw, rfl⟩
  let isWinner (P : ExtFormula Atom) : Prop :=
    P = .atom f ∨ P = .neg (.atom g) ∨
    P = .imp (.atom f) (.atom g) ∨ P = .imp (.atom g) (.neg (.atom g))
  have hnotVerum : .verum ∉ anyMintsPremise iprover none ht := by
    intro hmem
    rw [mem_anyMintsPremise_iff] at hmem
    exact hrefuteChain hmem.2.2 (Mchain.forces_verum .w0)
  have hweakTo : ∀ (P W : ExtFormula Atom), W ∈ anyMintsPremise iprover none ht →
      iprover (.imp P W) = true → iprover (.imp W P) = false →
      isWinner P ∨ ∃ W' ∈ anyMintsPremise iprover none ht, weakerWith iprover W' P = true :=
    fun _ W hW h1 h2 ↦ Or.inr ⟨W, hW, (weakerWith_eq_true_iff _ _ _).mpr ⟨h2, h1⟩⟩
  have hclassify : ∀ P ∈ anyMintsPremise iprover none ht,
      isWinner P ∨
      (∃ W ∈ anyMintsPremise iprover none ht, weakerWith iprover W P = true) := by
    intro P hP
    rw [mem_anyMintsPremise_iff] at hP
    obtain ⟨hcand, hcons, himp⟩ := hP
    obtain ⟨atoms, hat, raw, hraw, rfl⟩ := hatoms_cases P hcand
    rcases hat with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [List.length_nil, mintsConjunctsFuel_nil, List.mem_singleton] at hraw
      subst hraw
      exact False.elim (hrefuteChain himp (Mchain.forces_verum .w0))
    · have hlist : mintsConjunctsFuel 1 [f] = [[.atom f], [.neg (.atom f)]] := rfl
      rw [show ([f] : List Atom).length = 1 from rfl, hlist] at hraw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hraw
      rcases hraw with rfl | rfl
      · rw [herase1]; exact Or.inl (Or.inl rfl)
      · rw [herase1]
        exact hweakTo (.neg (.atom f)) (.imp (.atom f) (.atom g)) hfg_any
          (iprover_true_kripke fun _ _ _ _ hnf u hvu hfu ↦ False.elim (hnf u hvu hfu))
          (iprover_false_bool (fun _ ↦ true) (by simp))
    · have hlist : mintsConjunctsFuel 1 [g] = [[.atom g], [.neg (.atom g)]] := rfl
      rw [show ([g] : List Atom).length = 1 from rfl, hlist] at hraw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hraw
      rcases hraw with rfl | rfl
      · rw [herase1]
        exact hweakTo (.atom g) (.imp (.atom f) (.atom g)) hfg_any
          (iprover_true_kripke fun M _ _ _ hgv _ hvu _ ↦ M.val_mono hvu hgv)
          (iprover_false_bool (fun _ ↦ false) (by simp))
      · rw [herase1]; exact Or.inl (Or.inr (Or.inl rfl))
    · have hlist : mintsConjunctsFuel 2 [f, f] =
          [ [.atom f, .atom f], [.atom f, .neg (.atom f)],
            [.neg (.atom f), .atom f], [.neg (.atom f), .neg (.atom f)],
            [.imp (.atom f) (.atom f)], [.imp (.atom f) (.neg (.atom f))],
            [.imp (.neg (.atom f)) (.atom f)] ] := rfl
      rw [show ([f, f] : List Atom).length = 2 from rfl, hlist] at hraw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hraw
      rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [herase2]; simp only [↓reduceIte]; exact Or.inl (Or.inl rfl)
      · rw [herase2] at hcons
        simp only [reduceCtorEq, ↓reduceIte] at hcons
        have hbot : iprover (.imp (.and (.atom f) (.neg (.atom f))) .falsum) = true :=
          iprover_true_kripke fun M _ v _ ⟨h1, h2⟩ ↦ h2 v (M.le_refl v) h1
        rw [hbot] at hcons; exact Bool.noConfusion hcons
      · rw [herase2] at hcons
        simp only [reduceCtorEq, ↓reduceIte] at hcons
        have hbot : iprover (.imp (.and (.neg (.atom f)) (.atom f)) .falsum) = true :=
          iprover_true_kripke fun M _ v _ ⟨h1, h2⟩ ↦ h1 v (M.le_refl v) h2
        rw [hbot] at hcons; exact Bool.noConfusion hcons
      · rw [herase2]; simp only [↓reduceIte]
        exact hweakTo (.neg (.atom f)) (.imp (.atom f) (.atom g)) hfg_any
          (iprover_true_kripke fun _ _ _ _ hnf u hvu hfu ↦ False.elim (hnf u hvu hfu))
          (iprover_false_bool (fun _ ↦ true) (by simp))
      · rw [herase1] at himp
        exact False.elim (hrefuteChain himp fun _ _ hf ↦ hf)
      · rw [herase1]
        exact hweakTo (.imp (.atom f) (.neg (.atom f))) (.imp (.atom f) (.atom g)) hfg_any
          (iprover_true_kripke fun M _ _ _ hff u hvu hfu ↦
            False.elim (hff u hvu hfu u (M.le_refl u) hfu))
          (iprover_false_bool (fun _ ↦ true) (by simp))
      · rw [herase1] at himp
        exact False.elim (hrefuteChain himp fun v _ hnf ↦ by
          cases v with
          | w0 => exact False.elim (hnf .w1 trivial rfl)
          | w1 => exact rfl
          | w2 => exact Or.inl rfl)
    · have hlist : mintsConjunctsFuel 2 [g, g] =
          [ [.atom g, .atom g], [.atom g, .neg (.atom g)],
            [.neg (.atom g), .atom g], [.neg (.atom g), .neg (.atom g)],
            [.imp (.atom g) (.atom g)], [.imp (.atom g) (.neg (.atom g))],
            [.imp (.neg (.atom g)) (.atom g)] ] := rfl
      rw [show ([g, g] : List Atom).length = 2 from rfl, hlist] at hraw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hraw
      rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [herase2]; simp only [↓reduceIte]
        exact hweakTo (.atom g) (.imp (.atom f) (.atom g)) hfg_any
          (iprover_true_kripke fun M _ _ _ hgv _ hvu _ ↦ M.val_mono hvu hgv)
          (iprover_false_bool (fun _ ↦ false) (by simp))
      · rw [herase2] at hcons
        simp only [reduceCtorEq, ↓reduceIte] at hcons
        have hbot : iprover (.imp (.and (.atom g) (.neg (.atom g))) .falsum) = true :=
          iprover_true_kripke fun M _ v _ ⟨h1, h2⟩ ↦ h2 v (M.le_refl v) h1
        rw [hbot] at hcons; exact Bool.noConfusion hcons
      · rw [herase2] at hcons
        simp only [reduceCtorEq, ↓reduceIte] at hcons
        have hbot : iprover (.imp (.and (.neg (.atom g)) (.atom g)) .falsum) = true :=
          iprover_true_kripke fun M _ v _ ⟨h1, h2⟩ ↦ h1 v (M.le_refl v) h2
        rw [hbot] at hcons; exact Bool.noConfusion hcons
      · rw [herase2]; simp only [↓reduceIte]; exact Or.inl (Or.inr (Or.inl rfl))
      · rw [herase1] at himp
        exact False.elim (hrefuteChain himp fun _ _ hg ↦ hg)
      · rw [herase1]; exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · rw [herase1] at himp
        exact False.elim (hrefuteChain himp fun v _ hng ↦ by
          cases v with
          | w0 => exact False.elim (hng .w2 trivial (Or.inr rfl))
          | w1 => exact False.elim (hng .w2 trivial (Or.inr rfl))
          | w2 => exact Or.inr rfl)
    · have hlist : mintsConjunctsFuel 2 [f, g] =
          [ [.atom f, .atom g], [.atom f, .neg (.atom g)],
            [.neg (.atom f), .atom g], [.neg (.atom f), .neg (.atom g)],
            [.imp (.atom f) (.atom g)], [.imp (.atom f) (.neg (.atom g))],
            [.imp (.neg (.atom f)) (.atom g)] ] := rfl
      rw [show ([f, g] : List Atom).length = 2 from rfl, hlist] at hraw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hraw
      rcases hraw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hne : (ExtFormula.atom g : ExtFormula Atom) ≠ .atom f := by simp [hfg.symm]
        rw [herase2]; simp only [hne, ↓reduceIte]
        exact hweakTo (.and (.atom f) (.atom g)) (.atom f) hf_any
          (iprover_true_kripke fun _ _ _ _ h ↦ h.1)
          (iprover_false_bool (fun x ↦ decide (x = f)) (by simp [hfg.symm]))
      · rw [herase2]; simp only [reduceCtorEq, ↓reduceIte]
        exact hweakTo (.and (.atom f) (.neg (.atom g))) (.atom f) hf_any
          (iprover_true_kripke fun _ _ _ _ h ↦ h.1)
          (iprover_false_bool (fun _ ↦ true) (by simp))
      · rw [herase2]; simp only [reduceCtorEq, ↓reduceIte]
        exact hweakTo (.and (.neg (.atom f)) (.atom g)) (.imp (.atom f) (.atom g)) hfg_any
          (iprover_true_kripke fun M _ _ _ h _ hvu _ ↦ M.val_mono hvu h.2)
          (iprover_false_bool (fun _ ↦ true) (by simp))
      · have hne : (ExtFormula.neg (.atom g) : ExtFormula Atom) ≠ .neg (.atom f) := by
          simp [hfg.symm]
        rw [herase2]; simp only [hne, ↓reduceIte]
        exact hweakTo (.and (.neg (.atom f)) (.neg (.atom g))) (.neg (.atom g)) hng_any
          (iprover_true_kripke fun _ _ _ _ h ↦ h.2)
          (iprover_false_bool (fun x ↦ decide (x = f)) (by simp [hfg.symm]))
      · rw [herase1]; exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · rw [herase1] at himp
        exact False.elim (hrefuteFork himp fun v _ hfv u hvu hgu ↦ by
          cases v with
          | w0 => exact hfv
          | w1 =>
            cases u with
            | w0 => exact hvu
            | w1 => exact hfg hgu.symm
            | w2 => exact hvu
          | w2 => exact hfg hfv)
      · rw [herase1] at himp
        exact False.elim (hrefuteChain himp fun v _ hnf ↦ by
          cases v with
          | w0 => exact False.elim (hnf .w1 trivial rfl)
          | w1 => exact False.elim (hnf .w1 trivial rfl)
          | w2 => exact Or.inr rfl)
  have hnw_bool : ∀ {W₁ W₂ : ExtFormula Atom} (val : Atom → Bool),
      evalBool val (ExtFormula.imp W₂ W₁).toProposition = false →
      weakerWith iprover W₁ W₂ = false :=
    fun val hv ↦ (weakerWith_eq_false_iff _ _ _).mpr (Or.inr (iprover_false_bool val hv))
  have hnw_imp : ∀ {W₁ W₂ : ExtFormula Atom},
      (∀ (M : KripkeModel.{u, u} Atom) (w : M.World),
        M.Forces w (ExtFormula.imp W₁ W₂).toProposition) →
      weakerWith iprover W₁ W₂ = false :=
    fun h ↦ (weakerWith_eq_false_iff _ _ _).mpr (Or.inl (iprover_true_kripke h))
  have hnoWeakerWinner : ∀ W₁ W₂ : ExtFormula Atom, isWinner W₁ → isWinner W₂ →
      weakerWith iprover W₁ W₂ = false := by
    intro W₁ W₂ h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
    · exact weakerWith_irrefl isDeductiveProver_iprover _
    · exact hnw_bool (fun _ ↦ false) (by simp)
    · exact hnw_bool (fun _ ↦ false) (by simp)
    · exact hnw_bool (fun _ ↦ false) (by simp)
    · exact hnw_bool (fun _ ↦ true) (by simp)
    · exact weakerWith_irrefl isDeductiveProver_iprover _
    · exact hnw_bool (fun _ ↦ true) (by simp)
    · exact hnw_imp fun M _ _ _ hng _ hvu _ t hut hgt ↦ hng t (M.le_trans hvu hut) hgt
    · exact hnw_bool (fun x ↦ decide (x = f)) (by simp [hfg.symm])
    · exact hnw_bool (fun x ↦ decide (x = f)) (by simp [hfg.symm])
    · exact weakerWith_irrefl isDeductiveProver_iprover _
    · exact hnw_bool (fun x ↦ decide (x = f)) (by simp [hfg.symm])
    · exact hnw_bool (fun _ ↦ true) (by simp)
    · exact hnw_imp fun M _ _ _ hgng u hvu hgu ↦ hgng u hvu hgu u (M.le_refl u) hgu
    · exact hnw_bool (fun _ ↦ true) (by simp)
    · exact weakerWith_irrefl isDeductiveProver_iprover _
  have hwinnerMin : ∀ W : ExtFormula Atom, isWinner W →
      ∀ X ∈ anyMintsPremise iprover none ht, weakerWith iprover X W = false := by
    intro W hW X hX
    rcases hclassify X hX with hXw | ⟨W', hW', hW'X⟩
    · exact hnoWeakerWinner X W hXw hW
    · cases hXW : weakerWith iprover X W
      · rfl
      · exfalso
        have hW'W := weakerWith_trans isDeductiveProver_iprover hW'X hXW
        obtain ⟨M, hM, hW'M⟩ := exists_weakestWith_implied_by isDeductiveProver_iprover hW'
        obtain ⟨hM_any, hM_min⟩ :=
          (mem_weakestWith_iff_of_not_mem_verum iprover hnotVerum M).mp hM
        have hMw : isWinner M := by
          rcases hclassify M hM_any with hm | ⟨Z, hZ, hZM⟩
          · exact hm
          · rw [hM_min Z hZ] at hZM; exact Bool.noConfusion hZM
        rw [weakerWith_eq_true_iff] at hW'W
        have hWM : iprover (.imp W M) = true :=
          protasis_trans_of_stronger isDeductiveProver_iprover hW'W.2 hW'M
        have hnotMW : iprover (.imp M W) = false := by
          cases hMW : iprover (.imp M W)
          · rfl
          · exfalso
            have := protasis_trans_of_stronger isDeductiveProver_iprover hW'M hMW
            rw [hW'W.1] at this; exact Bool.noConfusion this
        have hMW_weak : weakerWith iprover M W = true :=
          (weakerWith_eq_true_iff _ _ _).mpr ⟨hnotMW, hWM⟩
        rw [hnoWeakerWinner M W hMw hW] at hMW_weak
        exact Bool.noConfusion hMW_weak
  refine ⟨nodup_weakestMintsPremise iprover none ht, ?_⟩
  intro P
  rw [mem_weakestMintsPremise_iff_of_not_mem_verum iprover none ht hnotVerum P]
  constructor
  · rintro ⟨hP_any, hP_min⟩
    rcases hclassify P hP_any with hPw | ⟨W, hW, hWP⟩
    · exact hPw
    · rw [hP_min W hW] at hWP; exact Bool.noConfusion hWP
  · intro hPw
    have hP_any : P ∈ anyMintsPremise iprover none ht := by
      rcases hPw with rfl | rfl | rfl | rfl
      · exact hf_any
      · exact hng_any
      · exact hfg_any
      · exact hgng_any
    exact ⟨hP_any, fun other hother ↦ hwinnerMin P hPw other hother⟩

/-- Unconditional ground witness for Example 9 on `Fin 2`. -/
theorem example_mints_ht_iprover_fin2 :
    let ht : ExtFormula (Fin 2) := .or (.atom 0) (.or (.imp (.atom 0) (.atom 1)) (.neg (.atom 1)))
    let out := weakestMintsPremise iprover none ht
    out.Nodup ∧
    ∀ P : ExtFormula (Fin 2), P ∈ out ↔
      P = .atom 0 ∨ P = .neg (.atom 1) ∨
      P = .imp (.atom 0) (.atom 1) ∨ P = .imp (.atom 1) (.neg (.atom 1)) :=
  example_mints_ht_iprover (by decide)

/-- **Alternative Here-and-There Axiomatization Theorem** (`main.tex:1036-1038`): replacing `¬g`
with `g → ¬g` in the Here-and-There axiom schema `f ∨ (f → g) ∨ ¬g` yields an equivalent
axiomatization of the logic of here-and-there over intuitionistic propositional logic. -/
theorem hereAndThere_iff_hereAndThereAlt {Atom : Type u} [DecidableEq Atom]
    (Γ : Ctx Atom) (A : Proposition Atom) :
    DerivableIn (ND (HereAndThere Atom)) (Γ ⊢ A) ↔
      DerivableIn (ND (HereAndThereAlt Atom)) (Γ ⊢ A) := by
  have hmono : ∀ {T₁ T₂ : Set (Proposition Atom)},
      (∀ ψ ∈ T₁, DerivableIn (ND T₂) (∅ ⊢ ψ)) →
      DerivableIn (ND T₁) (Γ ⊢ A) → DerivableIn (ND T₂) (Γ ⊢ A) := by
    intro T₁ T₂ hax hder
    obtain ⟨Δ, hΔ, hsub⟩ := derivableIn_iff_exists.mp hder
    have hΔ' : DerivableIn (ND T₂) ((Γ ∪ Δ) ⊢ A) :=
      derivableIn_weaken_ax hΔ (Set.empty_subset T₂)
    exact derivableIn_cut_away
      (fun B hB ↦ derivableIn_weaken_ctx (hax B (hsub hB)) (Finset.empty_subset Γ)) hΔ'
  constructor
  · refine hmono fun ψ hψ ↦ ?_
    obtain ⟨f, g, rfl⟩ := (mem_hereAndThere_iff ψ).mp hψ
    have hax : DerivableIn (ND (HereAndThereAlt Atom))
        (∅ ⊢ .or f (.or (.imp f g) (.imp g (.neg g)))) :=
      ⟨Derivation.ax (mem_hereAndThereAlt f g)⟩
    refine deriv_or_elim hax
      (deriv_or_intro₁ (deriv_ass (Finset.mem_insert_self _ _))) ?_
    refine deriv_or_elim (deriv_ass (Finset.mem_insert_self _ _))
      (deriv_or_intro₂ (deriv_or_intro₁ (deriv_ass (Finset.mem_insert_self _ _)))) ?_
    apply deriv_or_intro₂
    apply deriv_or_intro₂
    apply deriv_imp_intro
    exact deriv_imp_elim
      (deriv_imp_elim (A := g) (B := .neg g)
        (deriv_ass (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        (deriv_ass (Finset.mem_insert_self _ _)))
      (deriv_ass (Finset.mem_insert_self _ _))
  · refine hmono fun ψ hψ ↦ ?_
    obtain ⟨f, g, rfl⟩ := (mem_hereAndThereAlt_iff ψ).mp hψ
    have hax : DerivableIn (ND (HereAndThere Atom)) (∅ ⊢ .or f (.or (.imp f g) (.neg g))) :=
      ⟨Derivation.ax (mem_hereAndThere f g)⟩
    refine deriv_or_elim hax
      (deriv_or_intro₁ (deriv_ass (Finset.mem_insert_self _ _))) ?_
    refine deriv_or_elim (deriv_ass (Finset.mem_insert_self _ _))
      (deriv_or_intro₂ (deriv_or_intro₁ (deriv_ass (Finset.mem_insert_self _ _)))) ?_
    apply deriv_or_intro₂
    apply deriv_or_intro₂
    apply deriv_imp_intro
    exact deriv_ass (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

end Papers.arxiv_2205_05728
