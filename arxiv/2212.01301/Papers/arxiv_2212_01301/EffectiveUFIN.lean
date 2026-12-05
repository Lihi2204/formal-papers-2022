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

public import Papers.arxiv_2212_01301.EffectiveCFG
public import Papers.arxiv_2212_01301.IndexedInterReg

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Sections
import Mathlib.Tactic.Linarith
import Papers.arxiv_2212_01301.EffectiveUFINBase
import TauCeti.Computability.Primrec.List
import TauCeti.Data.List.Sections

/-!
# Computable Effective Semilinearity of `UFIN`, `ILIN`, `CFL`, and Their `F̂_NCM` Closures

This module constructs the primitive-recursive raw Bar-Hillel DFA intersection and composes it with
`rawUfinToRawCFG` (`EffectiveUFINBase.lean`) and `rawCFGParikh` (`EffectiveCFG.lean`) to prove
effective weak-coding semilinearity for `UFIN`, `ILIN`, `CFL`, and their `F̂_NCM` closures.

## Main results

- `ufinFamily_le_effWeakCodingSemilinearFamily`: `UFIN ≤ effWeakCodingSemilinearFamily`.
- `aflNcmClosure_ufinFamily_le_effWeakCodingSemilinearFamily`:
  `F̂_NCM(UFIN) ≤ effWeakCodingSemilinearFamily`.
- `ilinFamily_le_effWeakCodingSemilinearFamily`,
  `aflNcmClosure_ilinFamily_le_effWeakCodingSemilinearFamily`.
- `cflFamily_le_effWeakCodingSemilinearFamily`,
  `aflNcmClosure_cflFamily_le_effWeakCodingSemilinearFamily`.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability Pointwise
open Cslib Cslib.Language Cslib.Automata

/-! ### Reindexing an `IndexedGrammar` across Finite Equivalences -/

private def reindexRhsSym {V V' α : Type} (eV : V ≃ V') : V ⊕ α → V' ⊕ α
  | Sum.inl A => Sum.inl (eV A)
  | Sum.inr a => Sum.inr a

private def reindexFormSym {V V' I I' α : Type} (eV : V ≃ V') (eI : I ≃ I') :
    (V × List I) ⊕ α → (V' × List I') ⊕ α
  | Sum.inl (A, σ) => Sum.inl (eV A, σ.map eI)
  | Sum.inr a => Sum.inr a

private def reindexRhs {V V' α : Type} (eV : V ≃ V') (rhs : List (V ⊕ α)) : List (V' ⊕ α) :=
  rhs.map (reindexRhsSym eV)

private def reindexForm {V V' I I' α : Type} (eV : V ≃ V') (eI : I ≃ I')
    (s : IndexedForm V I α) : IndexedForm V' I' α :=
  s.map (reindexFormSym eV eI)

private lemma reindexRhs_inv {V V' α : Type} (eV : V ≃ V') (rhs : List (V ⊕ α)) :
    reindexRhs eV.symm (reindexRhs eV rhs) = rhs := by
  simp only [reindexRhs, List.map_map]
  exact List.map_id'' (fun x => by cases x <;> simp [reindexRhsSym]) rhs

private lemma reindexForm_append {V V' I I' α : Type} (eV : V ≃ V') (eI : I ≃ I')
    (s₁ s₂ : IndexedForm V I α) :
    reindexForm eV eI (s₁ ++ s₂) = reindexForm eV eI s₁ ++ reindexForm eV eI s₂ :=
  List.map_append

private lemma reindexForm_cons_inl {V V' I I' α : Type} (eV : V ≃ V') (eI : I ≃ I')
    (A : V) (σ : List I) (s : IndexedForm V I α) :
    reindexForm eV eI (Sum.inl (A, σ) :: s) =
      Sum.inl (eV A, σ.map eI) :: reindexForm eV eI s := rfl

private lemma reindexForm_attachIdx {V V' I I' α : Type} (eV : V ≃ V') (eI : I ≃ I')
    (σ : List I) (rhs : List (V ⊕ α)) :
    reindexForm eV eI (attachIdx σ rhs) = attachIdx (σ.map eI) (reindexRhs eV rhs) := by
  induction rhs with
  | nil => rfl
  | cons x rhs ih =>
    cases x with
    | inl A => exact congrArg (Sum.inl (eV A, σ.map eI) :: ·) ih
    | inr a => exact congrArg (Sum.inr a :: ·) ih

private lemma formVars_reindexForm {V V' I I' α : Type} (eV : V ≃ V') (eI : I ≃ I')
    (s : IndexedForm V I α) : formVars (reindexForm eV eI s) = formVars s := by
  induction s with
  | nil => simp [reindexForm]
  | cons x s ih =>
    cases x with
    | inl p =>
      rcases p with ⟨A, σ⟩
      rw [reindexForm_cons_inl, formVars_cons_inl, formVars_cons_inl, ih]
    | inr a =>
      change formVars (Sum.inr a :: reindexForm eV eI s) = formVars (Sum.inr a :: s)
      rw [formVars_cons_inr, formVars_cons_inr, ih]

private noncomputable def reindexIG {V V' I I' α : Type} (G : IndexedGrammar V I α)
    (eV : V ≃ V') (eI : I ≃ I') : IndexedGrammar V' I' α :=
  let _ := Classical.decEq V'
  let _ := Classical.decEq I'
  let _ := Classical.decEq α
  { start := eV G.start
    copyRules := G.copyRules.image fun r => (eV r.1, reindexRhs eV r.2)
    pushRules := G.pushRules.image fun r => (eV r.1, eV r.2.1, eI r.2.2)
    popRules := G.popRules.image fun r => (eV r.1, eI r.2.1, reindexRhs eV r.2.2) }

private lemma reindexIG_step_fwd {V V' I I' α : Type} {G : IndexedGrammar V I α}
    (eV : V ≃ V') (eI : I ≃ I') {s₁ s₂ : IndexedForm V I α} (hs : G.Step s₁ s₂) :
    (reindexIG G eV eI).Step (reindexForm eV eI s₁) (reindexForm eV eI s₂) := by
  classical
  cases hs with
  | @copy pre post A σ rhs htr =>
    have htr' : (eV A, reindexRhs eV rhs) ∈ (reindexIG G eV eI).copyRules :=
      Finset.mem_image.mpr ⟨(A, rhs), htr, rfl⟩
    rw [reindexForm_append, reindexForm_cons_inl, reindexForm_append, reindexForm_append,
      reindexForm_attachIdx]
    exact IndexedGrammar.Step.copy htr'
  | @push pre post A B f σ htr =>
    have htr' : (eV A, eV B, eI f) ∈ (reindexIG G eV eI).pushRules :=
      Finset.mem_image.mpr ⟨(A, B, f), htr, rfl⟩
    rw [reindexForm_append, reindexForm_cons_inl, reindexForm_append, reindexForm_cons_inl]
    exact IndexedGrammar.Step.push htr'
  | @pop pre post A f σ rhs htr =>
    have htr' : (eV A, eI f, reindexRhs eV rhs) ∈ (reindexIG G eV eI).popRules :=
      Finset.mem_image.mpr ⟨(A, f, rhs), htr, rfl⟩
    rw [reindexForm_append, reindexForm_cons_inl, List.map_cons, reindexForm_append,
      reindexForm_append, reindexForm_attachIdx]
    exact IndexedGrammar.Step.pop htr'

private lemma reindexIG_step_bwd {V V' I I' α : Type} {G : IndexedGrammar V I α}
    (eV : V ≃ V') (eI : I ≃ I') {s₁' s₂' : IndexedForm V' I' α}
    (hs : (reindexIG G eV eI).Step s₁' s₂') :
    G.Step (reindexForm eV.symm eI.symm s₁') (reindexForm eV.symm eI.symm s₂') := by
  classical
  cases hs with
  | @copy pre post A' σ' rhs' htr' =>
    rcases Finset.mem_image.mp htr' with ⟨⟨A, rhs⟩, htr, hEq⟩
    injection hEq with hA hrhs; subst hA; subst hrhs
    rw [reindexForm_append, reindexForm_cons_inl, Equiv.symm_apply_apply, reindexForm_append,
      reindexForm_append, reindexForm_attachIdx, reindexRhs_inv]
    exact IndexedGrammar.Step.copy htr
  | @push pre post A' B' f' σ' htr' =>
    rcases Finset.mem_image.mp htr' with ⟨⟨A, B, f⟩, htr, hEq⟩
    injection hEq with hA hpair; injection hpair with hB hf; subst hA; subst hB; subst hf
    rw [reindexForm_append, reindexForm_cons_inl, Equiv.symm_apply_apply, reindexForm_append,
      reindexForm_cons_inl, Equiv.symm_apply_apply, List.map_cons, Equiv.symm_apply_apply]
    exact IndexedGrammar.Step.push htr
  | @pop pre post A' f' σ' rhs' htr' =>
    rcases Finset.mem_image.mp htr' with ⟨⟨A, f, rhs⟩, htr, hEq⟩
    injection hEq with hA hpair; injection hpair with hf hrhs; subst hA; subst hf; subst hrhs
    rw [reindexForm_append, reindexForm_cons_inl, Equiv.symm_apply_apply, List.map_cons,
      Equiv.symm_apply_apply, reindexForm_append, reindexForm_append, reindexForm_attachIdx,
      reindexRhs_inv]
    exact IndexedGrammar.Step.pop htr

private lemma reindexIG_derives_fwd {V V' I I' α : Type} {G : IndexedGrammar V I α}
    (eV : V ≃ V') (eI : I ≃ I') {s₁ s₂ : IndexedForm V I α} (hd : G.Derives s₁ s₂) :
    (reindexIG G eV eI).Derives (reindexForm eV eI s₁) (reindexForm eV eI s₂) := by
  refine hd.tail_induction_on
    (P := fun s => (reindexIG G eV eI).Derives (reindexForm eV eI s₁) (reindexForm eV eI s))
    (.refl _) ?_
  intro _ _ _ hs ih
  exact ih.trans (.single (reindexIG_step_fwd eV eI hs))

private lemma reindexIG_derives_bwd {V V' I I' α : Type} {G : IndexedGrammar V I α}
    (eV : V ≃ V') (eI : I ≃ I') {s₁' s₂' : IndexedForm V' I' α}
    (hd : (reindexIG G eV eI).Derives s₁' s₂') :
    G.Derives (reindexForm eV.symm eI.symm s₁') (reindexForm eV.symm eI.symm s₂') := by
  refine hd.tail_induction_on
    (P := fun s' => G.Derives (reindexForm eV.symm eI.symm s₁') (reindexForm eV.symm eI.symm s'))
    (.refl _) ?_
  intro _ _ _ hs ih
  exact ih.trans (.single (reindexIG_step_bwd eV eI hs))

private lemma reindexIG_lang {V V' I I' α : Type} (G : IndexedGrammar V I α)
    (eV : V ≃ V') (eI : I ≃ I') : (reindexIG G eV eI).lang = G.lang := by
  ext w
  rw [IndexedGrammar.mem_lang, IndexedGrammar.mem_lang]
  constructor
  · intro hw
    have h := reindexIG_derives_bwd eV eI hw
    simpa [reindexIG, reindexForm, reindexFormSym, List.map_map, Function.comp_def] using h
  · intro hw
    have h := reindexIG_derives_fwd eV eI hw
    simpa [reindexIG, reindexForm, reindexFormSym, List.map_map, Function.comp_def] using h

private lemma reindexIG_isUncontrolledIndex {V V' I I' α : Type} {G : IndexedGrammar V I α}
    (eV : V ≃ V') (eI : I ≃ I') {r : ℕ} (hu : G.IsUncontrolledIndex r) :
    (reindexIG G eV eI).IsUncontrolledIndex r := by
  rw [IndexedGrammar.isUncontrolledIndex_iff] at hu ⊢
  intro s' w h1 h2
  have hd1 : G.Derives [Sum.inl (G.start, [])] (reindexForm eV.symm eI.symm s') := by
    simpa [reindexIG, reindexForm, reindexFormSym] using reindexIG_derives_bwd eV eI h1
  have hd2 : G.Derives (reindexForm eV.symm eI.symm s') (w.map Sum.inr) := by
    simpa [reindexForm, reindexFormSym, List.map_map, Function.comp_def] using
      reindexIG_derives_bwd eV eI h2
  rw [← formVars_reindexForm eV.symm eI.symm s']
  exact hu _ w hd1 hd2

/-! ### Converting `RawDFA` to `DA.FinAcc` and Encoding Bar-Hillel Triples -/

private def dfaOfRaw (d : ℕ) (D : RawDFA) (hpos : 0 < D.states) (hsD : D.start < D.states) :
    DA.FinAcc (Fin D.states) (Fin d) where
  tr q a := ⟨D.step d q.1 a, by rw [RawDFA.step_def]; exact Nat.mod_lt _ hpos⟩
  start := ⟨D.start, hsD⟩
  accept := { q | q.1 ∈ D.accept }

private lemma dfaOfRaw_lang (d : ℕ) (D : RawDFA) (hpos : 0 < D.states) (hsD : D.start < D.states) :
    Acceptor.language (dfaOfRaw d D hpos hsD) = D.lang d := by
  have hrun : ∀ (q : Fin D.states) (w : List (Fin d)),
      ((dfaOfRaw d D hpos hsD).mtr q w).1 = D.run d q.1 w := by
    intro q w
    induction w generalizing q with
    | nil => rw [RawDFA.run_nil]; rfl
    | cons a w ih =>
      rw [RawDFA.run_cons]
      exact ih ((dfaOfRaw d D hpos hsD).tr q a)
  ext w
  rw [RawDFA.mem_lang]
  change (dfaOfRaw d D hpos hsD).mtr (dfaOfRaw d D hpos hsD).start w ∈
      (dfaOfRaw d D hpos hsD).accept ↔
    0 < D.states ∧ D.start < D.states ∧ D.run d D.start w ∈ D.accept
  change ((dfaOfRaw d D hpos hsD).mtr ⟨D.start, hsD⟩ w).1 ∈ D.accept ↔ _
  rw [hrun]
  simp [hpos, hsD]

/-- Code for a Bar-Hillel triple `(q₁, A, q₂)` in `1 .. nQ * nV * nQ`. -/
def interCode (nQ nV q₁ A q₂ : ℕ) : ℕ :=
  1 + (q₁ * nV + A) * nQ + q₂

private lemma interCode_lt {nQ nV q₁ A q₂ : ℕ} (hq₁ : q₁ < nQ) (hA : A < nV) (hq₂ : q₂ < nQ) :
    interCode nQ nV q₁ A q₂ < 1 + nQ * nV * nQ := by
  unfold interCode
  have h1 : q₁ * nV + A + 1 ≤ nQ * nV := by nlinarith
  nlinarith

private def interEquiv (nQ nV : ℕ) :
    Option (Fin nQ × Fin nV × Fin nQ) ≃ Fin (1 + nQ * nV * nQ) where
  toFun
    | none => ⟨0, by omega⟩
    | some (q₁, A, q₂) => ⟨interCode nQ nV q₁.1 A.1 q₂.1, interCode_lt q₁.2 A.2 q₂.2⟩
  invFun k :=
    if hk : k.1 = 0 then none
    else
      have hpos : 0 < nQ * nV * nQ := by have := k.2; omega
      have hnQ : 0 < nQ := by
        by_contra h0; have : nQ = 0 := by omega
        subst this; simp at hpos
      have hnV : 0 < nV := by
        by_contra h0; have : nV = 0 := by omega
        subst this; simp at hpos
      let m := k.1 - 1
      have hm : m < nQ * nV * nQ := by have := k.2; omega
      let q₂ := m % nQ
      let r1 := m / nQ
      have hr1 : r1 < nQ * nV := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      let A := r1 % nV
      let q₁ := r1 / nV
      have hq₁ : q₁ < nQ := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
      some (⟨q₁, hq₁⟩, ⟨A, Nat.mod_lt _ hnV⟩, ⟨q₂, Nat.mod_lt _ hnQ⟩)
  left_inv x := by
    cases x with
    | none => simp
    | some t =>
      rcases t with ⟨⟨q₁, hq₁⟩, ⟨A, hA⟩, ⟨q₂, hq₂⟩⟩
      have hne : interCode nQ nV q₁ A q₂ ≠ 0 := by unfold interCode; omega
      simp only [hne, ↓reduceDIte]
      have hm : interCode nQ nV q₁ A q₂ - 1 = (q₁ * nV + A) * nQ + q₂ := by
        unfold interCode; omega
      have hmod2 : ((q₁ * nV + A) * nQ + q₂) % nQ = q₂ := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq₂]
      have hdiv2 : ((q₁ * nV + A) * nQ + q₂) / nQ = q₁ * nV + A := by
        rw [mul_comm _ nQ, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq₂, add_zero]
      have hmodA : (q₁ * nV + A) % nV = A := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hA]
      have hdiv1 : (q₁ * nV + A) / nV = q₁ := by
        rw [mul_comm _ nV, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hA, add_zero]
      congr 1; ext <;> simp [hm, hmod2, hdiv2, hmodA, hdiv1]
  right_inv k := by
    rcases k with ⟨kv, hkv⟩
    by_cases hk : kv = 0
    · subst hk; simp
    · simp only [hk, ↓reduceDIte]
      apply Fin.ext
      dsimp only [interCode]
      have hpos : 0 < nQ * nV * nQ := by omega
      have hnQ : 0 < nQ := by
        by_contra h0; have : nQ = 0 := by omega
        subst this; simp at hpos
      have hnV : 0 < nV := by
        by_contra h0; have : nV = 0 := by omega
        subst this; simp at hpos
      have h1 : (kv - 1) / nQ / nV * nV + (kv - 1) / nQ % nV = (kv - 1) / nQ := by
        have := Nat.div_add_mod ((kv - 1) / nQ) nV; linarith
      have h2 : ((kv - 1) / nQ) * nQ + (kv - 1) % nQ = kv - 1 := by
        have := Nat.div_add_mod (kv - 1) nQ; linarith
      rw [h1]; omega

/-! ### Raw Thread Validation and Bar-Hillel RHS Decoration -/

private def rawValidThread (d : ℕ) (D : RawDFA) (rhs : List (Bool × ℕ)) (qs : List ℕ) : Bool :=
  !((List.range rhs.length).any fun i =>
    match rhs[i]? with
    | some (true, a) =>
      !(decide ((D.trans.getD (qs.getD i 0 * d + a) 0) % D.states = qs.getD (i + 1) 0))
    | _ => false)

private theorem primrec_rawValidThread (d : ℕ) :
    Primrec (fun p : (RawDFA × List (Bool × ℕ)) × List ℕ =>
      rawValidThread d p.1.1 p.1.2 p.2) := by
  unfold rawValidThread
  refine Primrec.not.comp (Primrec.list_any
    (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))) ?_)
  let P := ((RawDFA × List (Bool × ℕ)) × List ℕ) × ℕ
  have hget : Primrec (fun q : P => q.1.1.2[q.2]?) :=
    Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hbranch : Primrec (fun x : P × (Bool × ℕ) =>
      if x.2.1 then
        !(decide ((x.1.1.1.1.trans.getD (x.1.1.2.getD x.1.2 0 * d + x.2.2) 0) %
          x.1.1.1.1.states = x.1.1.2.getD (x.1.2 + 1) 0))
      else false) := by
    have hD : Primrec (fun x : P × (Bool × ℕ) => x.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hqs : Primrec (fun x : P × (Bool × ℕ) => x.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hi : Primrec (fun x : P × (Bool × ℕ) => x.1.2) := Primrec.snd.comp Primrec.fst
    have hqi : Primrec (fun x : P × (Bool × ℕ) => x.1.1.2.getD x.1.2 0) :=
      (Primrec.list_getD 0).comp hqs hi
    have hqi1 : Primrec (fun x : P × (Bool × ℕ) => x.1.1.2.getD (x.1.2 + 1) 0) :=
      (Primrec.list_getD 0).comp hqs (Primrec.succ.comp hi)
    have hlhs : Primrec (fun x : P × (Bool × ℕ) =>
        (x.1.1.1.1.trans.getD (x.1.1.2.getD x.1.2 0 * d + x.2.2) 0) % x.1.1.1.1.states) :=
      Primrec.nat_mod.comp
        ((Primrec.list_getD 0).comp (primrec_rawDFA_trans.comp hD)
          (Primrec.nat_add.comp (Primrec.nat_mul.comp hqi (Primrec.const d))
            (Primrec.snd.comp Primrec.snd)))
        (primrec_rawDFA_states.comp hD)
    have hnot : Primrec (fun x : P × (Bool × ℕ) =>
        !(decide ((x.1.1.1.1.trans.getD (x.1.1.2.getD x.1.2 0 * d + x.2.2) 0) %
          x.1.1.1.1.states = x.1.1.2.getD (x.1.2 + 1) 0))) :=
      Primrec.not.comp ((Primrec.ite (PrimrecRel.comp Primrec.eq hlhs hqi1)
        (Primrec.const true) (Primrec.const false)).of_eq fun x => by
        by_cases h : (x.1.1.1.1.trans.getD (x.1.1.2.getD x.1.2 0 * d + x.2.2) 0) %
            x.1.1.1.1.states = x.1.1.2.getD (x.1.2 + 1) 0
        · simp
        · simp)
    exact (Primrec.cond (Primrec.fst.comp Primrec.snd) hnot (Primrec.const false)).of_eq fun x => by
      cases x.2.1 <;> rfl
  exact (Primrec.option_casesOn hget (Primrec.const false) hbranch.to₂).to₂.of_eq fun p i => by
    cases p.1.2[i]? with
    | none => simp
    | some sym => rcases sym with ⟨false | true, a⟩ <;> simp

private def rawThreadRhs (nQ nV : ℕ) (rhs : List (Bool × ℕ)) (qs : List ℕ) : List (Bool × ℕ) :=
  (List.range rhs.length).map fun i =>
    match rhs[i]? with
    | some (false, C) => (false, interCode nQ nV (qs.getD i 0) C (qs.getD (i + 1) 0))
    | some (true, a) => (true, a)
    | none => (false, 0)

private theorem primrec_rawThreadRhs (nV : ℕ) :
    Primrec (fun p : (ℕ × List (Bool × ℕ)) × List ℕ => rawThreadRhs p.1.1 nV p.1.2 p.2) := by
  unfold rawThreadRhs
  refine Primrec.list_map
    (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))) ?_
  let P := ((ℕ × List (Bool × ℕ)) × List ℕ) × ℕ
  have hget : Primrec (fun q : P => q.1.1.2[q.2]?) :=
    Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hbranch : Primrec (fun x : P × (Bool × ℕ) =>
      if x.2.1 then (true, x.2.2)
      else (false, interCode x.1.1.1.1 nV (x.1.1.2.getD x.1.2 0) x.2.2
        (x.1.1.2.getD (x.1.2 + 1) 0))) := by
    have hnQ : Primrec (fun x : P × (Bool × ℕ) => x.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hqs : Primrec (fun x : P × (Bool × ℕ) => x.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hi : Primrec (fun x : P × (Bool × ℕ) => x.1.2) := Primrec.snd.comp Primrec.fst
    have hqi : Primrec (fun x : P × (Bool × ℕ) => x.1.1.2.getD x.1.2 0) :=
      (Primrec.list_getD 0).comp hqs hi
    have hqi1 : Primrec (fun x : P × (Bool × ℕ) => x.1.1.2.getD (x.1.2 + 1) 0) :=
      (Primrec.list_getD 0).comp hqs (Primrec.succ.comp hi)
    have hcode : Primrec (fun x : P × (Bool × ℕ) =>
        interCode x.1.1.1.1 nV (x.1.1.2.getD x.1.2 0) x.2.2 (x.1.1.2.getD (x.1.2 + 1) 0)) := by
      unfold interCode
      exact Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 1)
          (Primrec.nat_mul.comp
            (Primrec.nat_add.comp (Primrec.nat_mul.comp hqi (Primrec.const nV))
              (Primrec.snd.comp Primrec.snd))
            hnQ))
        hqi1
    exact (Primrec.cond (Primrec.fst.comp Primrec.snd)
      ((Primrec.const true).pair (Primrec.snd.comp Primrec.snd))
      ((Primrec.const false).pair hcode)).of_eq fun x => by
      cases x.2.1 <;> rfl
  exact (Primrec.option_casesOn hget (Primrec.const (false, 0)) hbranch.to₂).to₂.of_eq fun p i => by
    cases p.1.2[i]? with
    | none => simp
    | some sym => rcases sym with ⟨false | true, a⟩ <;> simp

/-! ### Primitive-Recursive Product Grammar Input (`rawMkInter`) -/

private def rawInterSecsFilter (d : ℕ) (D : RawDFA) (rhs : List (Bool × ℕ)) : List (List ℕ) :=
  (List.replicate (rhs.length + 1) (List.range D.states)).sections.filter
    (rawValidThread d D rhs)

private theorem primrec_rawInterSecsFilter (d : ℕ) :
    Primrec (fun p : RawDFA × List (Bool × ℕ) => rawInterSecsFilter d p.1 p.2) := by
  unfold rawInterSecsFilter
  have hsecs : Primrec (fun p : RawDFA × List (Bool × ℕ) =>
      (List.replicate (p.2.length + 1) (List.range p.1.states)).sections) :=
    Primrec.list_sections.comp
      (Primrec.list_replicate.comp
        (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))
        (Primrec.list_range.comp (primrec_rawDFA_states.comp Primrec.fst)))
  have hrel : PrimrecRel (fun (qs : List ℕ) (p : RawDFA × List (Bool × ℕ)) =>
      rawValidThread d p.1 p.2 qs = true) :=
    PrimrecRel.comp Primrec.eq
      ((primrec_rawValidThread d).comp (Primrec.snd.pair Primrec.fst)) (Primrec.const true)
  exact ((PrimrecRel.listFilter hrel).comp hsecs Primrec.id).of_eq fun p => by
    simp [Bool.decide_eq_true]

private theorem primrec_comp_pair_ufin {α β₁ β₂ γ : Type*}
    [Primcodable α] [Primcodable β₁] [Primcodable β₂] [Primcodable γ]
    {f : β₁ → β₂ → γ} {g₁ : α → β₁} {g₂ : α → β₂}
    (hf : Primrec (fun p : β₁ × β₂ => f p.1 p.2)) (hg₁ : Primrec g₁) (hg₂ : Primrec g₂) :
    Primrec (fun a => f (g₁ a) (g₂ a)) :=
  hf.comp (hg₁.pair hg₂)

private theorem primrec_happend_ufin {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a ++ g a) :=
  Primrec.list_append.comp hf hg

private def rawInterCInit (nV startV : ℕ) (D : RawDFA) : List (ℕ × List (Bool × ℕ)) :=
  (D.accept.filter (· < D.states)).map fun qf =>
    (0, [(false, interCode D.states nV D.start startV qf)])

private theorem primrec_rawInterCInit (nV startV : ℕ) :
    Primrec (rawInterCInit nV startV) := by
  unfold rawInterCInit
  have hfiltAcc : Primrec (fun D : RawDFA => D.accept.filter (· < D.states)) := by
    have hrel : PrimrecRel (fun (q : ℕ) (D : RawDFA) => q < D.states) :=
      PrimrecRel.comp Primrec.nat_lt Primrec.fst (primrec_rawDFA_states.comp Primrec.snd)
    exact (PrimrecRel.listFilter hrel).comp primrec_rawDFA_accept Primrec.id
  refine Primrec.list_map hfiltAcc ?_
  have hcode : Primrec (fun p : RawDFA × ℕ => interCode p.1.states nV p.1.start startV p.2) := by
    unfold interCode
    exact Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.const 1)
        (Primrec.nat_mul.comp
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp (primrec_rawDFA_start.comp Primrec.fst) (Primrec.const nV))
            (Primrec.const startV))
          (primrec_rawDFA_states.comp Primrec.fst)))
      Primrec.snd
  exact ((Primrec.const 0).pair
    (Primrec.list_cons.comp ((Primrec.const false).pair hcode)
      (Primrec.const ([] : List (Bool × ℕ))))).to₂

private def rawInterCCopy (d nV : ℕ) (gCopy : List (ℕ × List (Bool × ℕ))) (D : RawDFA) :
    List (ℕ × List (Bool × ℕ)) :=
  gCopy.flatMap fun rule =>
    (rawInterSecsFilter d D rule.2).map fun qs =>
      (interCode D.states nV (qs.getD 0 0) rule.1 (qs.getD rule.2.length 0),
        rawThreadRhs D.states nV rule.2 qs)

private theorem primrec_rawInterCCopy (d nV : ℕ) (gCopy : List (ℕ × List (Bool × ℕ))) :
    Primrec (rawInterCCopy d nV gCopy) := by
  unfold rawInterCCopy
  refine Primrec.list_flatMap (Primrec.const gCopy) ?_
  have hstep : Primrec (fun p : RawDFA × (ℕ × List (Bool × ℕ)) =>
      (rawInterSecsFilter d p.1 p.2.2).map fun qs =>
        (interCode p.1.states nV (qs.getD 0 0) p.2.1 (qs.getD p.2.2.length 0),
          rawThreadRhs p.1.states nV p.2.2 qs)) := by
    have hsf : Primrec (fun p : RawDFA × (ℕ × List (Bool × ℕ)) =>
        rawInterSecsFilter d p.1 p.2.2) :=
      primrec_comp_pair_ufin (primrec_rawInterSecsFilter d)
        Primrec.fst (Primrec.snd.comp Primrec.snd)
    refine Primrec.list_map hsf ?_
    let X := (RawDFA × (ℕ × List (Bool × ℕ))) × List ℕ
    have hnQ : Primrec (fun x : X => x.1.1.states) :=
      primrec_rawDFA_states.comp (Primrec.fst.comp Primrec.fst)
    have hq0 : Primrec (fun x : X => x.2.getD 0 0) :=
      (Primrec.list_getD 0).comp Primrec.snd (Primrec.const 0)
    have hql : Primrec (fun x : X => x.2.getD x.1.2.2.length 0) :=
      (Primrec.list_getD 0).comp Primrec.snd
        (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    have hA : Primrec (fun x : X => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hcode : Primrec (fun x : X =>
        interCode x.1.1.states nV (x.2.getD 0 0) x.1.2.1 (x.2.getD x.1.2.2.length 0)) := by
      unfold interCode
      exact Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 1)
          (Primrec.nat_mul.comp
            (Primrec.nat_add.comp (Primrec.nat_mul.comp hq0 (Primrec.const nV)) hA) hnQ))
        hql
    have hrhs : Primrec (fun x : X => rawThreadRhs x.1.1.states nV x.1.2.2 x.2) :=
      (primrec_rawThreadRhs nV).comp
        ((hnQ.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd)
    exact (hcode.pair hrhs).to₂
  exact hstep.to₂

private def rawInterPPush (nV : ℕ) (gPush : List (ℕ × ℕ × ℕ)) (D : RawDFA) :
    List (ℕ × ℕ × ℕ) :=
  gPush.flatMap fun rule =>
    (List.range D.states).flatMap fun q₁ =>
      (List.range D.states).map fun q₂ =>
        (interCode D.states nV q₁ rule.1 q₂, interCode D.states nV q₁ rule.2.1 q₂, rule.2.2)

private theorem primrec_rawInterPPush (nV : ℕ) (gPush : List (ℕ × ℕ × ℕ)) :
    Primrec (rawInterPPush nV gPush) := by
  unfold rawInterPPush
  refine Primrec.list_flatMap (Primrec.const gPush) ?_
  have hstep1 : Primrec (fun p : RawDFA × (ℕ × ℕ × ℕ) =>
      (List.range p.1.states).flatMap fun q₁ =>
        (List.range p.1.states).map fun q₂ =>
          (interCode p.1.states nV q₁ p.2.1 q₂, interCode p.1.states nV q₁ p.2.2.1 q₂,
            p.2.2.2)) := by
    refine Primrec.list_flatMap
      (Primrec.list_range.comp (primrec_rawDFA_states.comp Primrec.fst)) ?_
    have hstep2 : Primrec (fun u : (RawDFA × (ℕ × ℕ × ℕ)) × ℕ =>
        (List.range u.1.1.states).map fun q₂ =>
          (interCode u.1.1.states nV u.2 u.1.2.1 q₂,
            interCode u.1.1.states nV u.2 u.1.2.2.1 q₂, u.1.2.2.2)) := by
      refine Primrec.list_map
        (Primrec.list_range.comp
          (primrec_rawDFA_states.comp (Primrec.fst.comp Primrec.fst))) ?_
      let Y := ((RawDFA × (ℕ × ℕ × ℕ)) × ℕ) × ℕ
      have hP1 : Primrec (fun x : Y => x.1.1) := Primrec.fst.comp Primrec.fst
      have hnQ : Primrec (fun x : Y => x.1.1.1.states) :=
        primrec_rawDFA_states.comp (Primrec.fst.comp hP1)
      have hq1 : Primrec (fun x : Y => x.1.2) := Primrec.snd.comp Primrec.fst
      have hrule : Primrec (fun x : Y => x.1.1.2) := Primrec.snd.comp hP1
      have hA : Primrec (fun x : Y => x.1.1.2.1) := Primrec.fst.comp hrule
      have hB : Primrec (fun x : Y => x.1.1.2.2.1) := Primrec.fst.comp (Primrec.snd.comp hrule)
      have hf : Primrec (fun x : Y => x.1.1.2.2.2) := Primrec.snd.comp (Primrec.snd.comp hrule)
      have hc1 : Primrec (fun x : Y => interCode x.1.1.1.states nV x.1.2 x.1.1.2.1 x.2) := by
        unfold interCode
        exact Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.const 1)
            (Primrec.nat_mul.comp
              (Primrec.nat_add.comp (Primrec.nat_mul.comp hq1 (Primrec.const nV)) hA) hnQ))
          Primrec.snd
      have hc2 : Primrec (fun x : Y => interCode x.1.1.1.states nV x.1.2 x.1.1.2.2.1 x.2) := by
        unfold interCode
        exact Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.const 1)
            (Primrec.nat_mul.comp
              (Primrec.nat_add.comp (Primrec.nat_mul.comp hq1 (Primrec.const nV)) hB) hnQ))
          Primrec.snd
      exact (hc1.pair (hc2.pair hf)).to₂
    exact hstep2.to₂
  exact hstep1.to₂

private def rawInterPPop (d nV : ℕ) (gPop : List (ℕ × ℕ × List (Bool × ℕ))) (D : RawDFA) :
    List (ℕ × ℕ × List (Bool × ℕ)) :=
  gPop.flatMap fun rule =>
    (rawInterSecsFilter d D rule.2.2).map fun qs =>
      (interCode D.states nV (qs.getD 0 0) rule.1 (qs.getD rule.2.2.length 0),
        rule.2.1, rawThreadRhs D.states nV rule.2.2 qs)

private theorem primrec_rawInterPPop (d nV : ℕ) (gPop : List (ℕ × ℕ × List (Bool × ℕ))) :
    Primrec (rawInterPPop d nV gPop) := by
  unfold rawInterPPop
  refine Primrec.list_flatMap (Primrec.const gPop) ?_
  have hstep : Primrec (fun p : RawDFA × (ℕ × ℕ × List (Bool × ℕ)) =>
      (rawInterSecsFilter d p.1 p.2.2.2).map fun qs =>
        (interCode p.1.states nV (qs.getD 0 0) p.2.1 (qs.getD p.2.2.2.length 0),
          p.2.2.1, rawThreadRhs p.1.states nV p.2.2.2 qs)) := by
    have hsf : Primrec (fun p : RawDFA × (ℕ × ℕ × List (Bool × ℕ)) =>
        rawInterSecsFilter d p.1 p.2.2.2) :=
      primrec_comp_pair_ufin (primrec_rawInterSecsFilter d)
        Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    refine Primrec.list_map hsf ?_
    let X := (RawDFA × (ℕ × ℕ × List (Bool × ℕ))) × List ℕ
    have hnQ : Primrec (fun x : X => x.1.1.states) :=
      primrec_rawDFA_states.comp (Primrec.fst.comp Primrec.fst)
    have hq0 : Primrec (fun x : X => x.2.getD 0 0) :=
      (Primrec.list_getD 0).comp Primrec.snd (Primrec.const 0)
    have hql : Primrec (fun x : X => x.2.getD x.1.2.2.2.length 0) :=
      (Primrec.list_getD 0).comp Primrec.snd
        (Primrec.list_length.comp
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
    have hA : Primrec (fun x : X => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hf : Primrec (fun x : X => x.1.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have hcode : Primrec (fun x : X =>
        interCode x.1.1.states nV (x.2.getD 0 0) x.1.2.1 (x.2.getD x.1.2.2.2.length 0)) := by
      unfold interCode
      exact Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 1)
          (Primrec.nat_mul.comp
            (Primrec.nat_add.comp (Primrec.nat_mul.comp hq0 (Primrec.const nV)) hA) hnQ))
        hql
    have hrhs : Primrec (fun x : X => rawThreadRhs x.1.1.states nV x.1.2.2.2 x.2) :=
      (primrec_rawThreadRhs nV).comp
        ((hnQ.pair (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).pair
          Primrec.snd)
    exact (hcode.pair (hf.pair hrhs)).to₂
  exact hstep.to₂

private def rawMkInter (d nV startV : ℕ) (gCopy : List (ℕ × List (Bool × ℕ)))
    (gPush : List (ℕ × ℕ × ℕ)) (gPop : List (ℕ × ℕ × List (Bool × ℕ))) (D : RawDFA) :
    RawUfinInput :=
  RawUfinInput.mk (1 + D.states * nV * D.states) 0
    (rawInterCInit nV startV D ++ rawInterCCopy d nV gCopy D)
    (rawInterPPush nV gPush D)
    (rawInterPPop d nV gPop D)

private theorem primrec_rawMkInter (d nV startV : ℕ) (gCopy : List (ℕ × List (Bool × ℕ)))
    (gPush : List (ℕ × ℕ × ℕ)) (gPop : List (ℕ × ℕ × List (Bool × ℕ))) :
    Primrec (rawMkInter d nV startV gCopy gPush gPop) := by
  have hnumV' : Primrec (fun D : RawDFA => 1 + D.states * nV * D.states) :=
    Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp primrec_rawDFA_states (Primrec.const nV))
        primrec_rawDFA_states)
  exact primrec_rawUfinInput_mk hnumV' (Primrec.const 0)
    (primrec_happend_ufin (primrec_rawInterCInit nV startV) (primrec_rawInterCCopy d nV gCopy))
    (primrec_rawInterPPush nV gPush) (primrec_rawInterPPop d nV gPop)

/-! ### Main Effective Semilinearity Theorems for `UFIN`, `ILIN`, `CFL` -/

/-- Every language in `ufinFamily` belongs to `effWeakCodingSemilinearFamily`. -/
theorem ufinFamily_le_effWeakCodingSemilinearFamily :
    ufinFamily ≤ effWeakCodingSemilinearFamily := by
  classical
  intro α _ L hL
  rw [mem_effWeakCodingSemilinearFamily_iff, isEffWeakCodingSemilinear_iff]
  intro d g _
  have hpre : L.preimage g ∈ ufinFamily.mem (Fin d) := isFullTrio_ufinFamily.invHom hL g
  rcases mem_ufinFamily_iff.mp hpre with ⟨V₀, I₀, _, _, G₀, huf₀, hlang₀⟩
  rcases IndexedGrammar.isUncontrolledFiniteIndex_iff.mp huf₀ with ⟨r, hu₀⟩
  by_cases hr0 : r = 0
  · subst hr0
    have hemp : L.preimage g = 0 := by
      rw [← hlang₀]
      ext w
      refine ⟨fun hw => ?_, fun h => False.elim h⟩
      have hle := IndexedGrammar.isUncontrolledIndex_iff.mp hu₀
        [Sum.inl (G₀.start, [])] w (.refl _) (IndexedGrammar.mem_lang.mp hw)
      simp at hle
    refine ⟨fun _ => [], Computable.const [], fun D => ?_⟩
    rw [hemp, rawSLToRep_nil, SemilinearRep.eval_nil]
    ext v; simp only [Set.mem_empty_iff_false, mem_parikhImage, false_iff, not_exists, not_and]
    intro _ hw _; exact hw.1
  have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
  obtain ⟨nV, ⟨eV⟩⟩ := Finite.exists_equiv_fin V₀
  obtain ⟨nI, ⟨eI⟩⟩ := Finite.exists_equiv_fin I₀
  let G : IndexedGrammar (Fin nV) (Fin nI) (Fin d) := reindexIG G₀ eV eI
  have hG_lang : G.lang = L.preimage g := (reindexIG_lang G₀ eV eI).trans hlang₀
  have hG_u : G.IsUncontrolledIndex r := reindexIG_isUncontrolledIndex eV eI hu₀
  let gCopy : List (ℕ × List (Bool × ℕ)) :=
    G.copyRules.toList.map fun r => (r.1.1, r.2.map encIGSym)
  let gPush : List (ℕ × ℕ × ℕ) :=
    G.pushRules.toList.map fun r => (r.1.1, r.2.1.1, r.2.2.1)
  let gPop : List (ℕ × ℕ × List (Bool × ℕ)) :=
    G.popRules.toList.map fun r => (r.1.1, r.2.1.1, r.2.2.map encIGSym)
  let mkInter : RawDFA → RawUfinInput := rawMkInter d nV G.start.1 gCopy gPush gPop
  have hmkInter_prim : Primrec mkInter := primrec_rawMkInter d nV G.start.1 gCopy gPush gPop
  let f : RawDFA → RawSL := fun D =>
    if 0 < D.states ∧ D.start < D.states then
      let u := mkInter D
      rawCFGParikh d (rawUfinToRawCFG r nI u.numV u.startV u.cRules u.pRules u.qRules)
    else []
  have hf_comp : Computable f := by
    have hcond : PrimrecPred (fun D : RawDFA => 0 < D.states ∧ D.start < D.states) :=
      (PrimrecRel.comp Primrec.nat_lt (Primrec.const 0) primrec_rawDFA_states).and
        (PrimrecRel.comp Primrec.nat_lt primrec_rawDFA_start primrec_rawDFA_states)
    have hbody : Primrec (fun D : RawDFA =>
        let u := mkInter D
        rawCFGParikh d (rawUfinToRawCFG r nI u.numV u.startV u.cRules u.pRules u.qRules)) :=
      (primrec_rawCFGParikh d).comp ((primrec_rawUfinToRawCFG r nI).comp hmkInter_prim)
    exact (Primrec.ite hcond hbody (Primrec.const ([] : RawSL))).to_comp
  refine ⟨f, hf_comp, fun D => ?_⟩
  by_cases hvalid : 0 < D.states ∧ D.start < D.states
  · rcases hvalid with ⟨hpos, hsD⟩
    have hfD : f D = rawCFGParikh d (rawUfinToRawCFG r nI (mkInter D).numV (mkInter D).startV
        (mkInter D).cRules (mkInter D).pRules (mkInter D).qRules) := by
      simp [f, hpos, hsD]
    rw [hfD, eval_rawCFGParikh]
    let Dfin := dfaOfRaw d D hpos hsD
    let Ginter := interRegIG G Dfin
    let eI' := interEquiv D.states nV
    let Gfin : IndexedGrammar (Fin (1 + D.states * nV * D.states)) (Fin nI) (Fin d) :=
      reindexIG Ginter eI' (Equiv.refl (Fin nI))
    have hGfin_lang : Gfin.lang = Ginter.lang := reindexIG_lang Ginter eI' (Equiv.refl _)
    have hGfin_u : Gfin.IsUncontrolledIndex r :=
      reindexIG_isUncontrolledIndex eI' (Equiv.refl _) (interRegIG_isUncontrolledIndex hG_u Dfin)
    have hGfin_start : Gfin.start.1 = 0 := by
      change (eI' Ginter.start).1 = 0
      rw [interRegIG_start]; rfl
    have hthread_eq : ∀ (rhs : List (Fin nV ⊕ Fin d)) (qs : Fin (rhs.length + 1) → Fin D.states),
        let qsL : List ℕ := (List.finRange (rhs.length + 1)).map fun j => (qs j).1
        (rawValidThread d D (rhs.map encIGSym) qsL = true ↔ validThread Dfin rhs qs) ∧
        rawThreadRhs D.states nV (rhs.map encIGSym) qsL =
          (reindexRhs eI' (threadRhs rhs qs)).map encIGSym := by
      intro rhs qs qsL
      have hget_qs : ∀ (j : ℕ) (hj : j < rhs.length + 1), qsL.getD j 0 = (qs ⟨j, hj⟩).1 := by
        intro j hj
        simp [qsL, List.getD_eq_getElem?_getD, hj]
      constructor
      · simp only [rawValidThread, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
          List.mem_range, List.length_map, not_exists, not_and, validThread_iff]
        constructor
        · intro h i a hget
          have hi := h i.1 i.2
          rw [List.getElem?_map, List.getElem?_eq_getElem i.2, hget] at hi
          simp only [Option.map_some, encIGSym_inr, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
            decide_eq_true_eq, not_not] at hi
          rw [hget_qs i.1 (by omega), hget_qs (i.1 + 1) (by omega)] at hi
          apply Fin.ext
          change (qs i.succ).1 = D.step d (qs i.castSucc).1 a
          rw [RawDFA.step_def]
          exact hi.symm
        · intro hv i hi
          rw [List.getElem?_map, List.getElem?_eq_getElem hi]
          cases hget : rhs[i]'hi with
          | inl C => simp [encIGSym_inl]
          | inr a =>
            simp only [Option.map_some, encIGSym_inr, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
              decide_eq_true_eq, not_not]
            rw [hget_qs i (by omega), hget_qs (i + 1) (by omega)]
            have hstep : (qs ⟨i + 1, by omega⟩).1 = D.step d (qs ⟨i, by omega⟩).1 a :=
              congrArg Fin.val (hv ⟨i, hi⟩ a hget)
            rw [RawDFA.step_def] at hstep
            exact hstep.symm
      · refine List.ext_getElem (by simp [rawThreadRhs, reindexRhs, length_threadRhs])
          fun k hk₁ hk₂ => ?_
        have hkr : k < rhs.length := by simpa [rawThreadRhs] using hk₁
        simp only [rawThreadRhs, List.getElem_map, List.getElem_range, List.getElem?_map,
          List.getElem?_eq_getElem hkr, Option.map_some, reindexRhs, reindexRhsSym,
          getElem_threadRhs]
        cases hget : rhs[k]'hkr with
        | inl C =>
          simp only [encIGSym_inl, hget_qs k (by omega), hget_qs (k + 1) (by omega)]
          rfl
        | inr a => simp [encIGSym_inr]
    have hqs_lift : ∀ (m : ℕ) (qsL : List ℕ),
        qsL ∈ (List.replicate (m + 1) (List.range D.states)).sections →
        ∃ qs : Fin (m + 1) → Fin D.states,
          qsL = (List.finRange (m + 1)).map fun j => (qs j).1 := by
      intro m qsL hmem
      rw [List.mem_sections_replicate] at hmem
      refine ⟨fun j => ⟨qsL[j.1]'(by rw [hmem.1]; exact j.2),
        List.mem_range.mp (hmem.2 _ (List.getElem_mem (by rw [hmem.1]; exact j.2)))⟩, ?_⟩
      refine List.ext_getElem (by simp [hmem.1]) fun k hk₁ hk₂ => ?_
      simp
    have hqs_mem : ∀ (m : ℕ) (qs : Fin (m + 1) → Fin D.states),
        ((List.finRange (m + 1)).map fun j => (qs j).1) ∈
          (List.replicate (m + 1) (List.range D.states)).sections := by
      intro m qs
      rw [List.mem_sections_replicate]
      refine ⟨by simp, fun x hx => ?_⟩
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      exact List.mem_range.mpr (qs j).2
    have hcopy_eq : ∀ x, x ∈ (mkInter D).cRules ↔
        ∃ (A : Fin (1 + D.states * nV * D.states))
          (rhs : List (Fin (1 + D.states * nV * D.states) ⊕ Fin d)),
          (A, rhs) ∈ Gfin.copyRules ∧ x = (A.1, rhs.map encIGSym) := by
      intro x
      dsimp only [mkInter, rawMkInter, rawInterCInit, rawInterCCopy, rawInterSecsFilter, Gfin,
        reindexIG, gCopy]
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap,
        decide_eq_true_eq, Finset.mem_image, Finset.mem_toList]
      constructor
      · rintro (⟨qf, ⟨hqf_acc, hqf_lt⟩, rfl⟩ |
          ⟨_, ⟨⟨A₀, rhs₀⟩, htr, rfl⟩, qsL, ⟨hqsL_sec, hval⟩, rfl⟩)
        · refine ⟨eI' none, reindexRhs eI' [Sum.inl (some (Dfin.start, G.start, ⟨qf, hqf_lt⟩))],
            ⟨(none, [Sum.inl (some (Dfin.start, G.start, ⟨qf, hqf_lt⟩))]),
              mem_interRegIG_copyRules.mpr (Or.inl ⟨⟨qf, hqf_lt⟩, hqf_acc, rfl⟩), rfl⟩, ?_⟩
          simp [eI', interEquiv, reindexRhs, reindexRhsSym, encIGSym_inl, Dfin, dfaOfRaw]
        · obtain ⟨qs, rfl⟩ := hqs_lift rhs₀.length qsL (by simpa using hqsL_sec)
          have hth := hthread_eq rhs₀ qs
          have hval' : validThread Dfin rhs₀ qs := hth.1.mp hval
          refine ⟨eI' (some (qs 0, A₀, qs (Fin.last rhs₀.length))),
            reindexRhs eI' (threadRhs rhs₀ qs),
            ⟨(some (qs 0, A₀, qs (Fin.last rhs₀.length)), threadRhs rhs₀ qs),
              mem_interRegIG_copyRules.mpr (Or.inr ⟨A₀, rhs₀, htr, qs, hval', rfl⟩), rfl⟩, ?_⟩
          have hq0 : ((List.finRange (rhs₀.length + 1)).map fun j => (qs j).1).getD 0 0 =
              (qs 0).1 := by simp [List.getD_eq_getElem?_getD]
          have hql : ((List.finRange (rhs₀.length + 1)).map fun j => (qs j).1).getD
              (rhs₀.map encIGSym).length 0 = (qs (Fin.last rhs₀.length)).1 := by
            simp [List.getD_eq_getElem?_getD, Fin.last]
          refine Prod.ext ?_ hth.2
          rw [hq0, hql]; rfl
      · rintro ⟨A₂, rhs₂, ⟨⟨A₁, rhs₁⟩, htr₁, hEq₁⟩, rfl⟩
        injection hEq₁ with hA₂ hrhs₂; subst hA₂; subst hrhs₂
        rcases mem_interRegIG_copyRules.mp htr₁ with
          ⟨qf, hqf_acc, hEq₂⟩ | ⟨A₀, rhs₀, htr, qs, hval, hEq₂⟩
        · injection hEq₂ with hA₁ hrhs₁; subst hA₁; subst hrhs₁
          left
          refine ⟨qf.1, ⟨hqf_acc, qf.2⟩, ?_⟩
          simp [eI', interEquiv, reindexRhs, reindexRhsSym, encIGSym_inl, Dfin, dfaOfRaw]
        · injection hEq₂ with hA₁ hrhs₁; subst hA₁; subst hrhs₁
          right
          refine ⟨(A₀.1, rhs₀.map encIGSym), ⟨(A₀, rhs₀), htr, rfl⟩,
            (List.finRange (rhs₀.length + 1)).map fun j => (qs j).1,
            ⟨by simpa using hqs_mem rhs₀.length qs, (hthread_eq rhs₀ qs).1.mpr hval⟩, ?_⟩
          have hq0 : ((List.finRange (rhs₀.length + 1)).map fun j => (qs j).1).getD 0 0 =
              (qs 0).1 := by simp [List.getD_eq_getElem?_getD]
          have hql : ((List.finRange (rhs₀.length + 1)).map fun j => (qs j).1).getD
              (rhs₀.map encIGSym).length 0 = (qs (Fin.last rhs₀.length)).1 := by
            simp [List.getD_eq_getElem?_getD, Fin.last]
          refine Prod.ext ?_ (hthread_eq rhs₀ qs).2
          rw [hq0, hql]; rfl
    have hpush_eq : ∀ x, x ∈ (mkInter D).pRules ↔
        ∃ (A B : Fin (1 + D.states * nV * D.states)) (f : Fin nI),
          (A, B, f) ∈ Gfin.pushRules ∧ x = (A.1, B.1, f.1) := by
      intro x
      dsimp only [mkInter, rawMkInter, rawInterPPush, Gfin, reindexIG, gPush]
      simp only [List.mem_flatMap, List.mem_map, List.mem_range, Finset.mem_image,
        Finset.mem_toList]
      constructor
      · rintro ⟨_, ⟨⟨A₀, B₀, f₀⟩, htr, rfl⟩, q₁, hq₁, q₂, hq₂, rfl⟩
        refine ⟨eI' (some (⟨q₁, hq₁⟩, A₀, ⟨q₂, hq₂⟩)), eI' (some (⟨q₁, hq₁⟩, B₀, ⟨q₂, hq₂⟩)), f₀,
          ⟨(some (⟨q₁, hq₁⟩, A₀, ⟨q₂, hq₂⟩), some (⟨q₁, hq₁⟩, B₀, ⟨q₂, hq₂⟩), f₀),
            mem_interRegIG_pushRules.mpr ⟨A₀, B₀, f₀, htr, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨A₂, B₂, f₂, ⟨⟨A₁, B₁, f₁⟩, htr₁, hEq₁⟩, rfl⟩
        injection hEq₁ with hA₂ hpair₁; injection hpair₁ with hB₂ hf₂
        subst hA₂; subst hB₂; subst hf₂
        obtain ⟨A₀, B₀, f₀, htr, q₁, q₂, hEq₂⟩ := mem_interRegIG_pushRules.mp htr₁
        injection hEq₂ with hA₁ hpair₂; injection hpair₂ with hB₁ hf₁
        subst hA₁; subst hB₁; subst f₁
        exact ⟨(A₀.1, B₀.1, f₀.1), ⟨(A₀, B₀, f₀), htr, rfl⟩, q₁.1, q₁.2, q₂.1, q₂.2, rfl⟩
    have hpop_eq : ∀ x, x ∈ (mkInter D).qRules ↔
        ∃ (A : Fin (1 + D.states * nV * D.states)) (f : Fin nI)
          (rhs : List (Fin (1 + D.states * nV * D.states) ⊕ Fin d)),
          (A, f, rhs) ∈ Gfin.popRules ∧ x = (A.1, f.1, rhs.map encIGSym) := by
      intro x
      dsimp only [mkInter, rawMkInter, rawInterPPop, rawInterSecsFilter, Gfin, reindexIG, gPop]
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_image,
        Finset.mem_toList]
      constructor
      · rintro ⟨_, ⟨⟨A₀, f₀, rhs₀⟩, htr, rfl⟩, qsL, ⟨hqsL_sec, hval⟩, rfl⟩
        obtain ⟨qs, rfl⟩ := hqs_lift rhs₀.length qsL (by simpa using hqsL_sec)
        have hth := hthread_eq rhs₀ qs
        have hval' : validThread Dfin rhs₀ qs := hth.1.mp hval
        refine ⟨eI' (some (qs 0, A₀, qs (Fin.last rhs₀.length))), f₀,
          reindexRhs eI' (threadRhs rhs₀ qs),
          ⟨(some (qs 0, A₀, qs (Fin.last rhs₀.length)), f₀, threadRhs rhs₀ qs),
            mem_interRegIG_popRules.mpr ⟨A₀, f₀, rhs₀, htr, qs, hval', rfl⟩, rfl⟩, ?_⟩
        have hq0 : ((List.finRange (rhs₀.length + 1)).map fun j => (qs j).1).getD 0 0 =
            (qs 0).1 := by simp [List.getD_eq_getElem?_getD]
        have hql : ((List.finRange (rhs₀.length + 1)).map fun j => (qs j).1).getD
            (rhs₀.map encIGSym).length 0 = (qs (Fin.last rhs₀.length)).1 := by
          simp [List.getD_eq_getElem?_getD, Fin.last]
        refine Prod.ext ?_ (Prod.ext rfl hth.2)
        rw [hq0, hql]; rfl
      · rintro ⟨A₂, f₂, rhs₂, ⟨⟨A₁, f₁, rhs₁⟩, htr₁, hEq₁⟩, rfl⟩
        injection hEq₁ with hA₂ hpair₁; injection hpair₁ with hf₂ hrhs₂
        subst hA₂; subst hf₂; subst hrhs₂
        obtain ⟨A₀, f₀, rhs₀, htr, qs, hval, hEq₂⟩ := mem_interRegIG_popRules.mp htr₁
        injection hEq₂ with hA₁ hpair₂; injection hpair₂ with hf₁ hrhs₁
        subst hA₁; subst f₁; subst hrhs₁
        refine ⟨(A₀.1, f₀.1, rhs₀.map encIGSym), ⟨(A₀, f₀, rhs₀), htr, rfl⟩,
          (List.finRange (rhs₀.length + 1)).map fun j => (qs j).1,
          ⟨by simpa using hqs_mem rhs₀.length qs, (hthread_eq rhs₀ qs).1.mpr hval⟩, ?_⟩
        have hq0 : ((List.finRange (rhs₀.length + 1)).map fun j => (qs j).1).getD 0 0 =
            (qs 0).1 := by simp [List.getD_eq_getElem?_getD]
        have hql : ((List.finRange (rhs₀.length + 1)).map fun j => (qs j).1).getD
            (rhs₀.map encIGSym).length 0 = (qs (Fin.last rhs₀.length)).1 := by
          simp [List.getD_eq_getElem?_getD, Fin.last]
        refine Prod.ext ?_ (Prod.ext rfl (hthread_eq rhs₀ qs).2)
        rw [hq0, hql]; rfl
    have hlang_raw :
        (rawUfinToRawCFG r nI (mkInter D).numV (mkInter D).startV (mkInter D).cRules
          (mkInter D).pRules (mkInter D).qRules).lang d =
        (cfgOfUfin Gfin r hr).language := by
      simpa [mkInter, rawMkInter, hGfin_start] using
        lang_rawUfinToRawCFG hr Gfin hcopy_eq hpush_eq hpop_eq
    rw [hlang_raw, ← parikhImage_cfgOfUfin hr hGfin_u, hGfin_lang,
      interRegIG_lang G Dfin, hG_lang, dfaOfRaw_lang d D hpos hsD]
  · have hfD : f D = [] := by simp [f, hvalid]
    rw [hfD, rawSLToRep_nil, SemilinearRep.eval_nil]
    ext v
    simp only [Set.mem_empty_iff_false, mem_parikhImage, false_iff, not_exists, not_and]
    intro w hw _
    have hD := RawDFA.mem_lang.mp hw.2
    exact hvalid ⟨hD.1, hD.2.1⟩

/-- `F̂_NCM(UFIN) ≤ effWeakCodingSemilinearFamily`. -/
theorem aflNcmClosure_ufinFamily_le_effWeakCodingSemilinearFamily :
    aflNcmClosure ufinFamily ≤ effWeakCodingSemilinearFamily :=
  aflNcmClosure_le ufinFamily_le_effWeakCodingSemilinearFamily
    isFullAFL_effWeakCodingSemilinearFamily inter_ncm_effWeakCodingSemilinearFamily

/-- `ILIN ≤ effWeakCodingSemilinearFamily`. -/
theorem ilinFamily_le_effWeakCodingSemilinearFamily :
    ilinFamily ≤ effWeakCodingSemilinearFamily :=
  le_trans ilinFamily_le_ufinFamily ufinFamily_le_effWeakCodingSemilinearFamily

/-- `F̂_NCM(ILIN) ≤ effWeakCodingSemilinearFamily`. -/
theorem aflNcmClosure_ilinFamily_le_effWeakCodingSemilinearFamily :
    aflNcmClosure ilinFamily ≤ effWeakCodingSemilinearFamily :=
  aflNcmClosure_le ilinFamily_le_effWeakCodingSemilinearFamily
    isFullAFL_effWeakCodingSemilinearFamily inter_ncm_effWeakCodingSemilinearFamily

/-- `CFL ≤ effWeakCodingSemilinearFamily`. -/
theorem cflFamily_le_effWeakCodingSemilinearFamily :
    cflFamily ≤ effWeakCodingSemilinearFamily :=
  le_trans (le_trans cflFamily_le_irlinFamily irlinFamily_le_ilinFamily)
    ilinFamily_le_effWeakCodingSemilinearFamily

/-- `F̂_NCM(CFL) ≤ effWeakCodingSemilinearFamily`. -/
theorem aflNcmClosure_cflFamily_le_effWeakCodingSemilinearFamily :
    aflNcmClosure cflFamily ≤ effWeakCodingSemilinearFamily :=
  aflNcmClosure_le cflFamily_le_effWeakCodingSemilinearFamily
    isFullAFL_effWeakCodingSemilinearFamily inter_ncm_effWeakCodingSemilinearFamily

end Papers.arxiv_2212_01301
