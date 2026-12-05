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

public import Papers.arxiv_2205_05728.Glivenko

/-!
# Tarau's `iprover` and `cprover` Theorem Provers (Section 2.2–2.3)

This module implements and verifies Paul Tarau's goal-oriented intuitionistic theorem prover
`iprover` (`iprover/1`, `iprover/2`, `iprover_reduce/4`, `iprover_impl/4`, `main.tex:606-649`)
and Glivenko-derived classical prover `cprover` (`main.tex:666`), proving:

- Exact termination within `sequentMeasure G Vs` recursive steps (fuel sufficiency and
  soundness/completeness).
- Soundness and completeness of `iproverAux` (`iproverAux_eq_true_iff`) and `iprover`
  (`iprover_eq_true_iff`) with respect to `Cslib.Logic.PL.NaturalDeduction.Derivation (IPL Atom)`.
- Decidability of intuitionistic derivability (`decidableDerivableInIPL`,
  `decidableDerivableInIPL₁`).
- Soundness and completeness of `cprover` with respect to both `CPL` (`cprover_eq_true_iff`) and
  Boolean truth tables (`cprover_eq_true_iff_tautology`).
- Verified proofs of the Introduction example (`intro_truth_table_example`, `main.tex:492-504`),
  Example 1 (`example_iprover_test`, `main.tex:651-660`), and Example 2
  (`example_iprover_cprover_lem_contr`, `main.tex:669-683`).
-/

public section

universe u

namespace Papers.arxiv_2205_05728

open Cslib.Logic Cslib.Logic.InferenceSystem Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction
open Cslib.Logic.PL.NaturalDeduction.Derivation

/-! ### List Selection (`select/3`) and Tarau's `iprover` (`main.tex:606-649`) -/

/-- All `(elem, rest)` splits of a list (Prolog `select/3`, `main.tex:620`). -/
@[expose] def listSelect {α : Type u} : List α → List (α × List α)
  | [] => []
  | x :: xs => (x, xs) :: (listSelect xs).map fun p ↦ (p.1, x :: p.2)

/-- `listSelect` on the empty list is empty. -/
@[simp] theorem listSelect_nil {α : Type u} : listSelect ([] : List α) = [] := rfl

/-- `listSelect` on a cons list. -/
@[simp] theorem listSelect_cons {α : Type u} (x : α) (xs : List α) :
    listSelect (x :: xs) = (x, xs) :: (listSelect xs).map fun p ↦ (p.1, x :: p.2) := rfl

private theorem mem_listSelect_iff_aux {α : Type u} {xs : List α} {a : α} {rest : List α}
    (h : (a, rest) ∈ listSelect xs) :
    (∀ ψ, ψ ∈ a :: rest ↔ ψ ∈ xs) := by
  induction xs generalizing a rest with
  | nil => simp [listSelect] at h
  | cons x xs ih =>
    simp only [listSelect, List.mem_cons, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨⟨y, ys⟩, hy, rfl, rfl⟩
    · intro _; exact Iff.rfl
    · intro ψ
      have := ih hy ψ
      simp only [List.mem_cons] at this ⊢
      tauto

/-- Every pair `(a, rest)` returned by `listSelect xs` satisfies `a ∈ xs` and `rest ⊆ xs`. -/
theorem mem_listSelect_mem {α : Type u} {xs : List α} {a : α} {rest : List α}
    (h : (a, rest) ∈ listSelect xs) : a ∈ xs ∧ ∀ x ∈ rest, x ∈ xs := by
  have hiff := mem_listSelect_iff_aux h
  exact ⟨(hiff a).mp List.mem_cons_self, fun x hx ↦ (hiff x).mp (List.mem_cons_of_mem _ hx)⟩

private theorem ctxMeasure_of_mem_listSelect {Atom : Type u} {Vs : List (ExtFormula Atom)}
    {a : ExtFormula Atom} {rest : List (ExtFormula Atom)}
    (h : (a, rest) ∈ listSelect Vs) :
    3 ^ a.weight + ctxMeasure rest = ctxMeasure Vs := by
  induction Vs generalizing a rest with
  | nil => simp [listSelect] at h
  | cons x xs ih =>
    simp only [listSelect, List.mem_cons, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨⟨y, ys⟩, hy, rfl, rfl⟩
    · rfl
    · have ih' := ih hy
      simp only [ctxMeasure_cons]
      omega

private theorem exists_mem_listSelect_of_mem {α : Type u} {xs : List α} {a : α} (ha : a ∈ xs) :
    ∃ rest, (a, rest) ∈ listSelect xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | h'
    · exact ⟨xs, List.mem_cons_self⟩
    · obtain ⟨rest, hrest⟩ := ih h'
      exact ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hrest, rfl⟩)⟩

/-- Helper matching Tarau's `iprover_impl/4` (`main.tex:641-648`) given a recursive prover call
`recProve` for subgoals. -/
@[expose] def iproverImplStep {Atom : Type u} [DecidableEq Atom]
    (recProve : ExtFormula Atom → List (ExtFormula Atom) → Bool)
    (A B : ExtFormula Atom) (Vs : List (ExtFormula Atom)) : Option (List (ExtFormula Atom)) :=
  match A with
  | .verum => some (B :: Vs)
  | .neg C => if recProve (.imp C .falsum) Vs then some (B :: Vs) else none
  | .imp C D => if recProve (.imp C D) (.imp D B :: Vs) then some (B :: Vs) else none
  | .revImp D C => if recProve (.imp C D) (.imp D B :: Vs) then some (B :: Vs) else none
  | .and C D => some (.imp C (.imp D B) :: Vs)
  | .or C D => some (.imp C B :: .imp D B :: Vs)
  | .iff C D => some (.imp (.imp C D) (.imp (.imp D C) B) :: Vs)
  | .atom p => if .atom p ∈ Vs then some (B :: Vs) else none
  | .falsum => none

/-- Helper matching Tarau's `iprover_reduce/4` (`main.tex:629-635`) given a recursive prover
call `recProve`. -/
@[expose] def iproverReduceStep {Atom : Type u} [DecidableEq Atom]
    (recProve : ExtFormula Atom → List (ExtFormula Atom) → Bool)
    (red G : ExtFormula Atom) (Vs : List (ExtFormula Atom)) : Option (List (ExtFormula Atom)) :=
  match red with
  | .verum => none
  | .neg A => iproverImplStep recProve A .falsum Vs
  | .imp A B => iproverImplStep recProve A B Vs
  | .revImp B A => iproverImplStep recProve A B Vs
  | .and A B => some (A :: B :: Vs)
  | .iff A B => some (.imp A B :: .imp B A :: Vs)
  | .or A B => if recProve G (A :: Vs) then some (B :: Vs) else none
  | .atom _ => none
  | .falsum => none

/-- First successful left reduction over `listSelect Vs` (Prolog `select` + `!`,
`main.tex:620-622`). -/
@[expose] def findFirstReduce {Atom : Type u} [DecidableEq Atom]
    (recProve : ExtFormula Atom → List (ExtFormula Atom) → Bool)
    (G : ExtFormula Atom) : List (ExtFormula Atom × List (ExtFormula Atom)) →
    Option (List (ExtFormula Atom))
  | [] => none
  | (red, Vs2) :: rest =>
    match iproverReduceStep recProve red G Vs2 with
    | some Vs3 => some Vs3
    | none => findFirstReduce recProve G rest

/-- Step-indexed implementation of Tarau's `iprover/2` (`main.tex:611-624`), matching every
Prolog clause in order. -/
@[expose] def iproverFuel {Atom : Type u} [DecidableEq Atom] :
    ℕ → ExtFormula Atom → List (ExtFormula Atom) → Bool
  | 0, _, _ => false
  | n + 1, G, Vs =>
    if G = .verum then true
    else if G ∈ Vs then true
    else if .falsum ∈ Vs then true
    else
      match G with
      | .neg A => iproverFuel n .falsum (A :: Vs)
      | .iff A B => iproverFuel n B (A :: Vs) && iproverFuel n A (B :: Vs)
      | .imp A B => iproverFuel n B (A :: Vs)
      | .revImp B A => iproverFuel n B (A :: Vs)
      | .and A B => iproverFuel n A Vs && iproverFuel n B Vs
      | G =>
        match findFirstReduce (iproverFuel n) G (listSelect Vs) with
        | some Vs3 => iproverFuel n G Vs3
        | none =>
          match G with
          | .or A B => iproverFuel n A Vs || iproverFuel n B Vs
          | _ => false

/-- Tarau's `iprover/2` (`main.tex:611-624`), running `iproverFuel` with the proven terminating
bound `sequentMeasure G Vs`. -/
def iproverAux {Atom : Type u} [DecidableEq Atom] (G : ExtFormula Atom)
    (Vs : List (ExtFormula Atom)) : Bool :=
  iproverFuel (sequentMeasure G Vs) G Vs

/-- Tarau's intuitionistic theorem prover `iprover/1` (`main.tex:606`): a formula `T` is a
theorem iff `iproverAux T [] = true`. -/
def iprover {Atom : Type u} [DecidableEq Atom] (T : ExtFormula Atom) : Bool :=
  iproverAux T []

/-- Tarau's classical theorem prover `cprover/1` via Glivenko's theorem (`main.tex:666`):
`cprover(T) :- iprover(~ ~ T)`. -/
def cprover {Atom : Type u} [DecidableEq Atom] (T : ExtFormula Atom) : Bool :=
  iprover (.neg (.neg T))

/-- Context translation of a list of `ExtFormula`s to a `Cslib.Logic.PL.NaturalDeduction.Ctx`. -/
def extCtx {Atom : Type u} [DecidableEq Atom] (Vs : List (ExtFormula Atom)) : Ctx Atom :=
  (Vs.map ExtFormula.toProposition).toFinset

private theorem mem_extCtx_iff {Atom : Type u} [DecidableEq Atom]
    {Vs : List (ExtFormula Atom)} {A : Proposition Atom} :
    A ∈ extCtx Vs ↔ ∃ φ ∈ Vs, φ.toProposition = A := by
  simp [extCtx]

private theorem extCtx_cons {Atom : Type u} [DecidableEq Atom]
    (φ : ExtFormula Atom) (Vs : List (ExtFormula Atom)) :
    extCtx (φ :: Vs) = insert φ.toProposition (extCtx Vs) := by
  simp [extCtx]

private theorem extCtx_eq_of_mem_iff {Atom : Type u} [DecidableEq Atom]
    {Vs Ws : List (ExtFormula Atom)} (h : ∀ ψ, ψ ∈ Vs ↔ ψ ∈ Ws) :
    extCtx Vs = extCtx Ws := by
  ext A
  simp only [mem_extCtx_iff]
  exact ⟨fun ⟨φ, hφ, hA⟩ ↦ ⟨φ, (h φ).mp hφ, hA⟩, fun ⟨φ, hφ, hA⟩ ↦ ⟨φ, (h φ).mpr hφ, hA⟩⟩

private theorem findFirstReduce_some {Atom : Type u} [DecidableEq Atom]
    (recProve : ExtFormula Atom → List (ExtFormula Atom) → Bool)
    (G : ExtFormula Atom) (sp : List (ExtFormula Atom × List (ExtFormula Atom)))
    {Vs3 : List (ExtFormula Atom)} (h : findFirstReduce recProve G sp = some Vs3) :
    ∃ p ∈ sp, iproverReduceStep recProve p.1 G p.2 = some Vs3 := by
  induction sp with
  | nil => simp [findFirstReduce] at h
  | cons hd tl ih =>
    simp only [findFirstReduce] at h
    cases hst : iproverReduceStep recProve hd.1 G hd.2 with
    | some W =>
      rw [hst] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨hd, List.mem_cons_self, hst⟩
    | none =>
      rw [hst] at h
      obtain ⟨p, hp, hsp⟩ := ih h
      exact ⟨p, List.mem_cons_of_mem _ hp, hsp⟩

private theorem findFirstReduce_none {Atom : Type u} [DecidableEq Atom]
    (recProve : ExtFormula Atom → List (ExtFormula Atom) → Bool)
    (G : ExtFormula Atom) (sp : List (ExtFormula Atom × List (ExtFormula Atom)))
    (h : findFirstReduce recProve G sp = none) :
    ∀ p ∈ sp, iproverReduceStep recProve p.1 G p.2 = none := by
  induction sp with
  | nil => intro _ hp; simp at hp
  | cons hd tl ih =>
    simp only [findFirstReduce] at h
    cases hst : iproverReduceStep recProve hd.1 G hd.2 with
    | some W => rw [hst] at h; simp at h
    | none =>
      rw [hst] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hst
      · exact ih h p hp'

/-! ### Soundness, Completeness, and Fuel-Sufficiency of `iproverFuel` -/

private theorem iproverImplStep_props {Atom : Type u} [DecidableEq Atom]
    {n : ℕ} {G red A B : ExtFormula Atom} {Vs Vs2 Vs3 : List (ExtFormula Atom)}
    (hsound : ∀ (G' : ExtFormula Atom) (Vs' : List (ExtFormula Atom)), sequentMeasure G' Vs' ≤ n →
      iproverFuel n G' Vs' = true → DerivableIn (ND (IPL Atom)) (extCtx Vs' ⊢ G'.toProposition))
    (hle : sequentMeasure G Vs ≤ n + 1)
    (hmeas : 3 ^ red.weight + ctxMeasure Vs2 = ctxMeasure Vs)
    (hmem : ∀ ψ, ψ ∈ red :: Vs2 ↔ ψ ∈ Vs)
    (hredProp : red.toProposition = .imp A.toProposition B.toProposition)
    (hnegW : ∀ C, A = .neg C → C.weight + 2 < red.weight)
    (himpW : ∀ C D, (A = .imp C D ∨ A = .revImp D C) →
      C.weight + D.weight + 1 < red.weight ∧ D.weight + B.weight + 1 < red.weight)
    (handW : ∀ C D, A = .and C D → C.weight + D.weight + B.weight + 2 < red.weight)
    (horW : ∀ C D, A = .or C D →
      C.weight + B.weight + 1 < red.weight ∧ D.weight + B.weight + 1 < red.weight)
    (hiffW : ∀ C D, A = .iff C D → 2 * C.weight + 2 * D.weight + B.weight + 4 < red.weight)
    (hbW : B.weight < red.weight)
    (hres : iproverImplStep (iproverFuel n) A B Vs2 = some Vs3) :
    sequentMeasure G Vs3 ≤ n ∧
    (DerivableIn (ND (IPL Atom)) (extCtx Vs3 ⊢ G.toProposition) →
      DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ G.toProposition)) ∧
    (∀ M : RootedKripke Atom,
      (∀ φ ∈ Vs3, M.model.Forces M.root φ.toProposition) →
      ∀ φ ∈ Vs, M.model.Forces M.root φ.toProposition) := by
  have hCtxEq : extCtx Vs = insert red.toProposition (extCtx Vs2) := by
    rw [← extCtx_cons]; exact (extCtx_eq_of_mem_iff hmem).symm
  have hRedMem : red.toProposition ∈ extCtx Vs := by
    rw [hCtxEq]; exact Finset.mem_insert_self _ _
  have hVs2Sub : extCtx Vs2 ⊆ extCtx Vs := by
    rw [hCtxEq]; exact Finset.subset_insert _ _
  have hB_meas : sequentMeasure G (B :: Vs2) ≤ n := by
    simp only [sequentMeasure_eq_add, ctxMeasure_cons] at hle ⊢
    have : 3 ^ B.weight < 3 ^ red.weight := Nat.pow_lt_pow_right (by omega) hbW
    omega
  have hB_kripke : ∀ M : RootedKripke Atom,
      (∀ φ ∈ B :: Vs2, M.model.Forces M.root φ.toProposition) →
      ∀ φ ∈ Vs, M.model.Forces M.root φ.toProposition := by
    intro M hM φ hφ
    rcases List.mem_cons.mp ((hmem φ).mpr hφ) with rfl | h'
    · rw [hredProp]
      intro w' hle' _
      exact M.model.forces_mono hle' (hM B List.mem_cons_self)
    · exact hM φ (List.mem_cons_of_mem _ h')
  cases A with
  | falsum => simp [iproverImplStep] at hres
  | verum =>
    simp only [iproverImplStep, Option.some.injEq] at hres
    subst hres
    refine ⟨hB_meas, fun hG ↦ ?_, hB_kripke⟩
    have hB : DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ B.toProposition) :=
      deriv_mp_mem (hredProp ▸ hRedMem)
        (derivableIn_weaken_ctx derivableIn_top (Finset.empty_subset _))
    rw [extCtx_cons] at hG
    exact deriv_cut_single hB (derivableIn_weaken_ctx hG (Finset.insert_subset_insert _ hVs2Sub))
  | neg C =>
    simp only [iproverImplStep] at hres
    cases hc : iproverFuel n (.imp C .falsum) Vs2 with
    | false => simp [hc] at hres
    | true =>
      simp only [hc, ↓reduceIte, Option.some.injEq] at hres
      subst hres
      refine ⟨hB_meas, fun hG ↦ ?_, hB_kripke⟩
      have hmC : sequentMeasure (.imp C .falsum) Vs2 ≤ n := by
        simp only [sequentMeasure_eq_add, ExtFormula.weight_imp, ExtFormula.weight_falsum] at hle ⊢
        have hposG : 0 < 3 ^ G.weight := Nat.pow_pos (by omega)
        have hlt : 3 ^ (C.weight + 1 + 1) < 3 ^ red.weight :=
          Nat.pow_lt_pow_right (by omega) (hnegW C rfl)
        omega
      have hdC := hsound (.imp C .falsum) Vs2 hmC hc
      have hB : DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ B.toProposition) :=
        deriv_mp_mem (hredProp ▸ hRedMem) (derivableIn_weaken_ctx hdC hVs2Sub)
      rw [extCtx_cons] at hG
      exact deriv_cut_single hB (derivableIn_weaken_ctx hG (Finset.insert_subset_insert _ hVs2Sub))
  | imp C D =>
    simp only [iproverImplStep] at hres
    cases hcd : iproverFuel n (.imp C D) (.imp D B :: Vs2) with
    | false => simp [hcd] at hres
    | true =>
      simp only [hcd, ↓reduceIte, Option.some.injEq] at hres
      subst hres
      refine ⟨hB_meas, fun hG ↦ ?_, hB_kripke⟩
      have hw' := himpW C D (Or.inl rfl)
      have hmCD : sequentMeasure (.imp C D) (.imp D B :: Vs2) ≤ n := by
        simp only [sequentMeasure_eq_add, ctxMeasure_cons, ExtFormula.weight_imp] at hle ⊢
        have hposG : 0 < 3 ^ G.weight := Nat.pow_pos (by omega)
        have hlt : 3 ^ (C.weight + D.weight + 1) + 3 ^ (D.weight + B.weight + 1) <
            3 ^ red.weight := two_mul_three_pow_lt hw'.1 hw'.2
        omega
      have hdCD := hsound (.imp C D) (.imp D B :: Vs2) hmCD hcd
      rw [extCtx_cons] at hdCD
      have hDB : DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ .imp D.toProposition B.toProposition) :=
        deriv_imp_intro (deriv_mp_mem (A := .imp C.toProposition D.toProposition)
          (by
            rw [ExtFormula.toProposition_imp] at hredProp
            rw [← hredProp]
            exact Finset.mem_insert_of_mem hRedMem)
          (deriv_imp_intro (deriv_ass (by simp))))
      have hCD : DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ .imp C.toProposition D.toProposition) :=
        deriv_cut_single hDB (derivableIn_weaken_ctx hdCD (Finset.insert_subset_insert _ hVs2Sub))
      have hB : DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ B.toProposition) :=
        deriv_mp_mem (hredProp ▸ hRedMem) hCD
      rw [extCtx_cons] at hG
      exact deriv_cut_single hB (derivableIn_weaken_ctx hG (Finset.insert_subset_insert _ hVs2Sub))
  | revImp D C =>
    simp only [iproverImplStep] at hres
    cases hcd : iproverFuel n (.imp C D) (.imp D B :: Vs2) with
    | false => simp [hcd] at hres
    | true =>
      simp only [hcd, ↓reduceIte, Option.some.injEq] at hres
      subst hres
      refine ⟨hB_meas, fun hG ↦ ?_, hB_kripke⟩
      have hw' := himpW C D (Or.inr rfl)
      have hmCD : sequentMeasure (.imp C D) (.imp D B :: Vs2) ≤ n := by
        simp only [sequentMeasure_eq_add, ctxMeasure_cons, ExtFormula.weight_imp] at hle ⊢
        have hposG : 0 < 3 ^ G.weight := Nat.pow_pos (by omega)
        have hlt : 3 ^ (C.weight + D.weight + 1) + 3 ^ (D.weight + B.weight + 1) <
            3 ^ red.weight := two_mul_three_pow_lt hw'.1 hw'.2
        omega
      have hdCD := hsound (.imp C D) (.imp D B :: Vs2) hmCD hcd
      rw [extCtx_cons] at hdCD
      have hDB : DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ .imp D.toProposition B.toProposition) :=
        deriv_imp_intro (deriv_mp_mem (A := .imp C.toProposition D.toProposition)
          (by
            rw [ExtFormula.toProposition_revImp] at hredProp
            rw [← hredProp]
            exact Finset.mem_insert_of_mem hRedMem)
          (deriv_imp_intro (deriv_ass (by simp))))
      have hCD : DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ .imp C.toProposition D.toProposition) :=
        deriv_cut_single hDB (derivableIn_weaken_ctx hdCD (Finset.insert_subset_insert _ hVs2Sub))
      have hB : DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ B.toProposition) :=
        deriv_mp_mem (hredProp ▸ hRedMem) hCD
      rw [extCtx_cons] at hG
      exact deriv_cut_single hB (derivableIn_weaken_ctx hG (Finset.insert_subset_insert _ hVs2Sub))
  | and C D =>
    simp only [iproverImplStep, Option.some.injEq] at hres
    subst hres
    refine ⟨?_, fun hG ↦ ?_, fun M hM φ hφ ↦ ?_⟩
    · simp only [sequentMeasure_eq_add, ctxMeasure_cons, ExtFormula.weight_imp] at hle ⊢
      have : 3 ^ (C.weight + (D.weight + B.weight + 1) + 1) < 3 ^ red.weight :=
        Nat.pow_lt_pow_right (by omega) (by have := handW C D rfl; omega)
      omega
    · have hcur : DerivableIn (ND (IPL Atom))
          (extCtx Vs ⊢ .imp C.toProposition (.imp D.toProposition B.toProposition)) :=
        deriv_imp_intro (deriv_imp_intro (deriv_mp_mem
          (A := .and C.toProposition D.toProposition)
          (by
            rw [ExtFormula.toProposition_and] at hredProp
            rw [← hredProp]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hRedMem))
          (deriv_and_intro (deriv_ass (by simp)) (deriv_ass (by simp)))))
      rw [extCtx_cons] at hG
      exact deriv_cut_single hcur
        (derivableIn_weaken_ctx hG (Finset.insert_subset_insert _ hVs2Sub))
    · rcases List.mem_cons.mp ((hmem φ).mpr hφ) with rfl | h'
      · rw [hredProp]
        intro w' hle' ⟨hC, hD⟩
        exact hM (.imp C (.imp D B)) List.mem_cons_self w' hle' hC w' (M.model.le_refl w') hD
      · exact hM φ (List.mem_cons_of_mem _ h')
  | or C D =>
    simp only [iproverImplStep, Option.some.injEq] at hres
    subst hres
    refine ⟨?_, fun hG ↦ ?_, fun M hM φ hφ ↦ ?_⟩
    · simp only [sequentMeasure_eq_add, ctxMeasure_cons, ExtFormula.weight_imp] at hle ⊢
      have hw' := horW C D rfl
      have : 3 ^ (C.weight + B.weight + 1) + 3 ^ (D.weight + B.weight + 1) < 3 ^ red.weight :=
        two_mul_three_pow_lt hw'.1 hw'.2
      omega
    · have h₁ : DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ .imp C.toProposition B.toProposition) :=
        deriv_imp_intro (deriv_mp_mem (A := .or C.toProposition D.toProposition)
          (by
            rw [ExtFormula.toProposition_or] at hredProp
            rw [← hredProp]
            exact Finset.mem_insert_of_mem hRedMem)
          (deriv_or_intro₁ (deriv_ass (by simp))))
      have h₂ : DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ .imp D.toProposition B.toProposition) :=
        deriv_imp_intro (deriv_mp_mem (A := .or C.toProposition D.toProposition)
          (by
            rw [ExtFormula.toProposition_or] at hredProp
            rw [← hredProp]
            exact Finset.mem_insert_of_mem hRedMem)
          (deriv_or_intro₂ (deriv_ass (by simp))))
      rw [extCtx_cons, extCtx_cons] at hG
      exact deriv_cut_single h₂
        (deriv_cut_single (derivableIn_weaken_ctx h₁ (Finset.subset_insert _ _))
          (derivableIn_weaken_ctx hG
            (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ hVs2Sub))))
    · rcases List.mem_cons.mp ((hmem φ).mpr hφ) with rfl | h'
      · rw [hredProp]
        intro w' hle' hor
        rcases hor with hC | hD
        · exact hM (.imp C B) List.mem_cons_self w' hle' hC
        · exact hM (.imp D B) (List.mem_cons_of_mem _ List.mem_cons_self) w' hle' hD
      · exact hM φ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
  | iff C D =>
    simp only [iproverImplStep, Option.some.injEq] at hres
    subst hres
    refine ⟨?_, fun hG ↦ ?_, fun M hM φ hφ ↦ ?_⟩
    · simp only [sequentMeasure_eq_add, ctxMeasure_cons, ExtFormula.weight_imp] at hle ⊢
      have : 3 ^ ((C.weight + D.weight + 1) +
          ((D.weight + C.weight + 1) + B.weight + 1) + 1) < 3 ^ red.weight :=
        Nat.pow_lt_pow_right (by omega) (by have := hiffW C D rfl; omega)
      omega
    · have hcur : DerivableIn (ND (IPL Atom))
          (extCtx Vs ⊢ (ExtFormula.imp (.imp C D) (.imp (.imp D C) B)).toProposition) :=
        deriv_imp_intro (deriv_imp_intro (deriv_mp_mem (A := (ExtFormula.iff C D).toProposition)
          (by
            rw [← hredProp]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hRedMem))
          (deriv_and_intro (deriv_ass (by simp))
            (deriv_ass (by simp)))))
      rw [extCtx_cons] at hG
      exact deriv_cut_single hcur
        (derivableIn_weaken_ctx hG (Finset.insert_subset_insert _ hVs2Sub))
    · rcases List.mem_cons.mp ((hmem φ).mpr hφ) with rfl | h'
      · rw [hredProp]
        intro w' hle' ⟨hCD, hDC⟩
        exact hM (.imp (.imp C D) (.imp (.imp D C) B)) List.mem_cons_self w' hle'
          hCD w' (M.model.le_refl w') hDC
      · exact hM φ (List.mem_cons_of_mem _ h')
  | atom p =>
    simp only [iproverImplStep] at hres
    by_cases hp : .atom p ∈ Vs2
    · simp only [hp, ↓reduceIte, Option.some.injEq] at hres
      subst hres
      refine ⟨hB_meas, fun hG ↦ ?_, hB_kripke⟩
      have hpMem : .atom p ∈ extCtx Vs := hVs2Sub (mem_extCtx_iff.mpr ⟨.atom p, hp, rfl⟩)
      have hB : DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ B.toProposition) :=
        deriv_mp_mem (hredProp ▸ hRedMem) (deriv_ass hpMem)
      rw [extCtx_cons] at hG
      exact deriv_cut_single hB (derivableIn_weaken_ctx hG (Finset.insert_subset_insert _ hVs2Sub))
    · simp [hp] at hres

private theorem iproverReduceStep_props {Atom : Type u} [DecidableEq Atom]
    {n : ℕ} {G red : ExtFormula Atom} {Vs Vs2 Vs3 : List (ExtFormula Atom)}
    (hsound : ∀ (G' : ExtFormula Atom) (Vs' : List (ExtFormula Atom)), sequentMeasure G' Vs' ≤ n →
      iproverFuel n G' Vs' = true → DerivableIn (ND (IPL Atom)) (extCtx Vs' ⊢ G'.toProposition))
    (hle : sequentMeasure G Vs ≤ n + 1)
    (hmeas : 3 ^ red.weight + ctxMeasure Vs2 = ctxMeasure Vs)
    (hmem : ∀ ψ, ψ ∈ red :: Vs2 ↔ ψ ∈ Vs)
    (hstep : iproverReduceStep (iproverFuel n) red G Vs2 = some Vs3) :
    sequentMeasure G Vs3 ≤ n ∧
    (DerivableIn (ND (IPL Atom)) (extCtx Vs3 ⊢ G.toProposition) →
      DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ G.toProposition)) ∧
    (∀ M : RootedKripke Atom,
      (∀ φ ∈ Vs3, M.model.Forces M.root φ.toProposition) →
      ∀ φ ∈ Vs, M.model.Forces M.root φ.toProposition) := by
  have hCtxEq : extCtx Vs = insert red.toProposition (extCtx Vs2) := by
    rw [← extCtx_cons]; exact (extCtx_eq_of_mem_iff hmem).symm
  have hRedMem : red.toProposition ∈ extCtx Vs := by
    rw [hCtxEq]; exact Finset.mem_insert_self _ _
  have hVs2Sub : extCtx Vs2 ⊆ extCtx Vs := by
    rw [hCtxEq]; exact Finset.subset_insert _ _
  cases red with
  | verum | atom _ | falsum => simp [iproverReduceStep] at hstep
  | and A B =>
    simp only [iproverReduceStep, Option.some.injEq] at hstep
    subst hstep
    refine ⟨?_, fun hG ↦ ?_, fun M hM φ hφ ↦ ?_⟩
    · simp only [sequentMeasure_eq_add, ctxMeasure_cons, ExtFormula.weight_and] at hle hmeas ⊢
      have : 3 ^ A.weight + 3 ^ B.weight < 3 ^ (A.weight + B.weight + 2) :=
        two_mul_three_pow_lt (by omega) (by omega)
      omega
    · have hA : DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ A.toProposition) :=
        deriv_and_elim₁ (deriv_ass hRedMem)
      have hB : DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ B.toProposition) :=
        deriv_and_elim₂ (deriv_ass hRedMem)
      rw [extCtx_cons, extCtx_cons] at hG
      exact deriv_cut_single hB
        (deriv_cut_single (derivableIn_weaken_ctx hA (Finset.subset_insert _ _))
          (derivableIn_weaken_ctx hG
            (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ hVs2Sub))))
    · rcases List.mem_cons.mp ((hmem φ).mpr hφ) with rfl | h'
      · exact ⟨hM A List.mem_cons_self, hM B (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      · exact hM φ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
  | iff A B =>
    simp only [iproverReduceStep, Option.some.injEq] at hstep
    subst hstep
    refine ⟨?_, fun hG ↦ ?_, fun M hM φ hφ ↦ ?_⟩
    · simp only [sequentMeasure_eq_add, ctxMeasure_cons, ExtFormula.weight_iff,
        ExtFormula.weight_imp] at hle hmeas ⊢
      have : 3 ^ (A.weight + B.weight + 1) + 3 ^ (B.weight + A.weight + 1) <
          3 ^ (2 * A.weight + 2 * B.weight + 4) :=
        two_mul_three_pow_lt (by omega) (by omega)
      omega
    · have hAB : DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ (ExtFormula.imp A B).toProposition) :=
        deriv_and_elim₁ (deriv_ass hRedMem)
      have hBA : DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ (ExtFormula.imp B A).toProposition) :=
        deriv_and_elim₂ (deriv_ass hRedMem)
      rw [extCtx_cons, extCtx_cons] at hG
      exact deriv_cut_single hBA
        (deriv_cut_single (derivableIn_weaken_ctx hAB (Finset.subset_insert _ _))
          (derivableIn_weaken_ctx hG
            (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ hVs2Sub))))
    · rcases List.mem_cons.mp ((hmem φ).mpr hφ) with rfl | h'
      · exact ⟨hM (.imp A B) List.mem_cons_self,
          hM (.imp B A) (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      · exact hM φ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
  | or A B =>
    simp only [iproverReduceStep] at hstep
    cases hAtrue : iproverFuel n G (A :: Vs2) with
    | false => simp [hAtrue] at hstep
    | true =>
      simp only [hAtrue, ↓reduceIte, Option.some.injEq] at hstep
      subst hstep
      have hmA : sequentMeasure G (A :: Vs2) ≤ n := by
        simp only [sequentMeasure_eq_add, ctxMeasure_cons, ExtFormula.weight_or] at hle hmeas ⊢
        have : 3 ^ A.weight < 3 ^ (A.weight + B.weight + 1) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      refine ⟨?_, fun hB ↦ ?_, fun M hM φ hφ ↦ ?_⟩
      · simp only [sequentMeasure_eq_add, ctxMeasure_cons, ExtFormula.weight_or] at hle hmeas ⊢
        have : 3 ^ B.weight < 3 ^ (A.weight + B.weight + 1) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      · have hA := hsound G (A :: Vs2) hmA hAtrue
        rw [extCtx_cons] at hA hB
        exact deriv_or_elim (deriv_ass hRedMem)
          (derivableIn_weaken_ctx hA (Finset.insert_subset_insert _ hVs2Sub))
          (derivableIn_weaken_ctx hB (Finset.insert_subset_insert _ hVs2Sub))
      · rcases List.mem_cons.mp ((hmem φ).mpr hφ) with rfl | h'
        · exact Or.inr (hM B List.mem_cons_self)
        · exact hM φ (List.mem_cons_of_mem _ h')
  | neg A =>
    exact iproverImplStep_props hsound hle hmeas hmem rfl
      (fun C hC ↦ by subst hC; simp)
      (fun C D hCD ↦ by
        rcases hCD with rfl | rfl
        · simp only [ExtFormula.weight_neg, ExtFormula.weight_imp, ExtFormula.weight_falsum]
          have := C.weight_pos; omega
        · simp only [ExtFormula.weight_neg, ExtFormula.weight_revImp, ExtFormula.weight_falsum]
          have := C.weight_pos; omega)
      (fun C D hCD ↦ by subst hCD; simp)
      (fun C D hCD ↦ by
        subst hCD
        simp only [ExtFormula.weight_neg, ExtFormula.weight_or, ExtFormula.weight_falsum]
        have := C.weight_pos; have := D.weight_pos; omega)
      (fun C D hCD ↦ by
        subst hCD
        simp only [ExtFormula.weight_neg, ExtFormula.weight_iff, ExtFormula.weight_falsum]
        omega)
      (by
        simp only [ExtFormula.weight_neg, ExtFormula.weight_falsum]
        have := A.weight_pos; omega)
      hstep
  | imp A B =>
    exact iproverImplStep_props hsound hle hmeas hmem rfl
      (fun C hC ↦ by subst hC; simp; have := B.weight_pos; omega)
      (fun C D hCD ↦ by
        rcases hCD with rfl | rfl <;>
          simp <;> have := C.weight_pos <;> have := B.weight_pos <;> omega)
      (fun C D hCD ↦ by subst hCD; simp; omega)
      (fun C D hCD ↦ by
        subst hCD; simp; have := C.weight_pos; have := D.weight_pos; omega)
      (fun C D hCD ↦ by subst hCD; simp; omega)
      (by simp; have := A.weight_pos; omega)
      hstep
  | revImp B A =>
    exact iproverImplStep_props hsound hle hmeas hmem rfl
      (fun C hC ↦ by subst hC; simp; have := B.weight_pos; omega)
      (fun C D hCD ↦ by
        rcases hCD with rfl | rfl <;>
          simp <;> have := C.weight_pos <;> have := B.weight_pos <;> omega)
      (fun C D hCD ↦ by subst hCD; simp; omega)
      (fun C D hCD ↦ by
        subst hCD; simp; have := C.weight_pos; have := D.weight_pos; omega)
      (fun C D hCD ↦ by subst hCD; simp; omega)
      (by simp; have := A.weight_pos; omega)
      hstep

private theorem iproverFuel_sound_and_complete {Atom : Type u} [DecidableEq Atom] :
    ∀ (n : ℕ) (G : ExtFormula Atom) (Vs : List (ExtFormula Atom)),
      sequentMeasure G Vs ≤ n →
      (iproverFuel n G Vs = true → DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ G.toProposition)) ∧
      (iproverFuel n G Vs = false →
        ∃ M : RootedKripke Atom,
          (∀ φ ∈ Vs, M.model.Forces M.root φ.toProposition) ∧
          ¬M.model.Forces M.root G.toProposition) := by
  intro n
  induction n with
  | zero =>
    intro G Vs hle
    have : 0 < 3 ^ G.weight := Nat.pow_pos (by omega)
    simp only [sequentMeasure_eq_add] at hle
    omega
  | succ n ih =>
    intro G Vs hle
    have hsound : ∀ G' Vs', sequentMeasure G' Vs' ≤ n →
        iproverFuel n G' Vs' = true → DerivableIn (ND (IPL Atom)) (extCtx Vs' ⊢ G'.toProposition) :=
      fun G' Vs' hm ↦ (ih G' Vs' hm).1
    have hcomp : ∀ G' Vs', sequentMeasure G' Vs' ≤ n →
        iproverFuel n G' Vs' = false →
        ∃ M : RootedKripke Atom,
          (∀ φ ∈ Vs', M.model.Forces M.root φ.toProposition) ∧
          ¬M.model.Forces M.root G'.toProposition :=
      fun G' Vs' hm ↦ (ih G' Vs' hm).2
    by_cases hGver : G = .verum
    · subst hGver
      simp only [iproverFuel, ↓reduceIte]
      exact ⟨fun _ ↦ derivableIn_weaken_ctx derivableIn_top (Finset.empty_subset _),
        fun h ↦ Bool.noConfusion h⟩
    by_cases hGmem : G ∈ Vs
    · simp only [iproverFuel, hGver, hGmem, ↓reduceIte]
      exact ⟨fun _ ↦ deriv_ass (mem_extCtx_iff.mpr ⟨G, hGmem, rfl⟩),
        fun h ↦ Bool.noConfusion h⟩
    by_cases hFmem : .falsum ∈ Vs
    · simp only [iproverFuel, hGver, hGmem, hFmem, ↓reduceIte]
      exact ⟨fun _ ↦ deriv_efq _ (deriv_ass (mem_extCtx_iff.mpr ⟨.falsum, hFmem, rfl⟩)),
        fun h ↦ Bool.noConfusion h⟩
    -- Non-invertible right-hand side scan helper (`atom`, `falsum`, `or`)
    have hScanCase : (G = .falsum ∨ (∃ p, G = .atom p) ∨ (∃ A B, G = .or A B)) →
        (iproverFuel (n + 1) G Vs = true →
          DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ G.toProposition)) ∧
        (iproverFuel (n + 1) G Vs = false →
          ∃ M : RootedKripke Atom,
            (∀ φ ∈ Vs, M.model.Forces M.root φ.toProposition) ∧
            ¬M.model.Forces M.root G.toProposition) := by
      intro hGkind
      have hunfold : iproverFuel (n + 1) G Vs =
          match findFirstReduce (iproverFuel n) G (listSelect Vs) with
          | some Vs3 => iproverFuel n G Vs3
          | none =>
            match G with
            | .or A B => iproverFuel n A Vs || iproverFuel n B Vs
            | _ => false := by
        rcases hGkind with rfl | ⟨p, rfl⟩ | ⟨A, B, rfl⟩ <;>
          simp only [iproverFuel, hGver, hGmem, hFmem, ↓reduceIte]
      rw [hunfold]
      cases htr : findFirstReduce (iproverFuel n) G (listSelect Vs) with
      | some Vs3 =>
        obtain ⟨⟨red, Vs2⟩, hsp, hstep⟩ := findFirstReduce_some _ _ _ htr
        have hmeas := ctxMeasure_of_mem_listSelect hsp
        have hmem := mem_listSelect_iff_aux hsp
        obtain ⟨hm3, hder, hkripke⟩ := iproverReduceStep_props hsound hle hmeas hmem hstep
        exact ⟨fun ht ↦ hder (hsound G Vs3 hm3 ht), fun hf ↦ by
          obtain ⟨M, hM, hMG⟩ := hcomp G Vs3 hm3 hf
          exact ⟨M, hkripke M hM, hMG⟩⟩
      | none =>
        have hNoneSplit : ∀ red ∈ Vs, ∃ Vs2,
            3 ^ red.weight + ctxMeasure Vs2 = ctxMeasure Vs ∧
            (∀ ψ, ψ ∈ red :: Vs2 ↔ ψ ∈ Vs) ∧
            iproverReduceStep (iproverFuel n) red G Vs2 = none := by
          intro red hred
          obtain ⟨Vs2, hsp⟩ := exists_mem_listSelect_of_mem hred
          exact ⟨Vs2, ctxMeasure_of_mem_listSelect hsp, mem_listSelect_iff_aux hsp,
            findFirstReduce_none _ _ _ htr (red, Vs2) hsp⟩
        refine ⟨fun ht ↦ ?_, fun hf ↦ ?_⟩
        · rcases hGkind with rfl | ⟨p, rfl⟩ | ⟨A, B, rfl⟩
          · simp at ht
          · simp at ht
          · simp only [Bool.or_eq_true] at ht
            rcases ht with hA | hB
            · have hmA : sequentMeasure A Vs ≤ n := by
                simp only [sequentMeasure_eq_add, ExtFormula.weight_or] at hle ⊢
                have : 3 ^ A.weight < 3 ^ (A.weight + B.weight + 1) :=
                  Nat.pow_lt_pow_right (by omega) (by omega)
                omega
              exact deriv_or_intro₁ (hsound A Vs hmA hA)
            · have hmB : sequentMeasure B Vs ≤ n := by
                simp only [sequentMeasure_eq_add, ExtFormula.weight_or] at hle ⊢
                have : 3 ^ B.weight < 3 ^ (A.weight + B.weight + 1) :=
                  Nat.pow_lt_pow_right (by omega) (by omega)
                omega
              exact deriv_or_intro₂ (hsound B Vs hmB hB)
        · by_cases hHasOr : ∃ A B, ExtFormula.or A B ∈ Vs
          · rcases hHasOr with ⟨A, B, horMem⟩
            obtain ⟨Vs2, hmeas, hmem, hst⟩ := hNoneSplit (.or A B) horMem
            simp only [iproverReduceStep] at hst
            have hAf : iproverFuel n G (A :: Vs2) = false := by
              cases hA : iproverFuel n G (A :: Vs2)
              · rfl
              · simp [hA] at hst
            have hmA : sequentMeasure G (A :: Vs2) ≤ n := by
              simp only [sequentMeasure_eq_add, ctxMeasure_cons,
                ExtFormula.weight_or] at hle hmeas ⊢
              have : 3 ^ A.weight < 3 ^ (A.weight + B.weight + 1) :=
                Nat.pow_lt_pow_right (by omega) (by omega)
              omega
            obtain ⟨M, hM, hMG⟩ := hcomp G (A :: Vs2) hmA hAf
            refine ⟨M, fun φ hφ ↦ ?_, hMG⟩
            rcases List.mem_cons.mp ((hmem φ).mpr hφ) with rfl | h'
            · exact Or.inl (hM A List.mem_cons_self)
            · exact hM φ (List.mem_cons_of_mem _ h')
          -- Build child countermodels for every `(~C) → B` and `(C → D) → B` in `Vs`
          have hChildForRed : ∀ red ∈ Vs,
              (∀ C B, red = .imp (.neg C) B ∨ red = .revImp B (.neg C) ∨
                (B = .falsum ∧ red = .neg (.neg C)) →
                ∃ M : RootedKripke Atom,
                  (∀ φ ∈ Vs, M.model.Forces M.root φ.toProposition) ∧
                  M.model.Forces M.root C.toProposition) ∧
              (∀ C D B, red = .imp (.imp C D) B ∨ red = .imp (.revImp D C) B ∨
                red = .revImp B (.imp C D) ∨ red = .revImp B (.revImp D C) ∨
                (B = .falsum ∧ (red = .neg (.imp C D) ∨ red = .neg (.revImp D C))) →
                ∃ M : RootedKripke Atom,
                  (∀ φ ∈ Vs, M.model.Forces M.root φ.toProposition) ∧
                  M.model.Forces M.root C.toProposition ∧
                  ¬M.model.Forces M.root D.toProposition) := by
            intro red hred
            obtain ⟨Vs2, hmeas, hmem, hst⟩ := hNoneSplit red hred
            constructor
            · intro C B hcase
              have hFalseImp : iproverFuel n (.imp C .falsum) Vs2 = false := by
                rcases hcase with rfl | rfl | ⟨rfl, rfl⟩ <;>
                · simp only [iproverReduceStep, iproverImplStep] at hst
                  cases hq : iproverFuel n (.imp C .falsum) Vs2
                  · rfl
                  · simp [hq] at hst
              have hRedW : C.weight + 3 < red.weight := by
                rcases hcase with rfl | rfl | ⟨rfl, rfl⟩ <;>
                  simp <;> have := B.weight_pos <;> omega
              have hmImp : sequentMeasure (.imp C .falsum) Vs2 ≤ n := by
                simp only [sequentMeasure_eq_add, ExtFormula.weight_imp,
                  ExtFormula.weight_falsum] at hle hmeas ⊢
                have hposG : 0 < 3 ^ G.weight := Nat.pow_pos (by omega)
                have hlt : 3 ^ (C.weight + 1 + 1) < 3 ^ red.weight :=
                  Nat.pow_lt_pow_right (by omega) (by omega)
                omega
              -- Since `iproverFuel n (.imp C .falsum) Vs2 = false` and `sequentMeasure ≤ n`,
              -- `extCtx Vs2 ⊬ C → ⊥`, hence `extCtx (C :: Vs2) ⊬ ⊥`, so `g4ipSet_or_countermodel`
              -- directly yields a rooted Kripke model forcing `C` and `Vs2`!
              have hNotDer : ¬DerivableIn (ND (IPL Atom))
                  (extCtx (C :: Vs2) ⊢ Proposition.falsum) := by
                intro hder
                rw [extCtx_cons] at hder
                have hderImp : DerivableIn (ND (IPL Atom))
                    (extCtx Vs2 ⊢ (ExtFormula.imp C .falsum).toProposition) := deriv_imp_intro hder
                obtain ⟨M₀, hM₀, hM₀Imp⟩ := hcomp (.imp C .falsum) Vs2 hmImp hFalseImp
                exact hM₀Imp (kripke_sound_ctx hderImp M₀.model M₀.root fun φ hφ ↦ by
                  obtain ⟨ψ, hψ, rfl⟩ := mem_extCtx_iff.mp hφ
                  exact hM₀ ψ hψ)
              rcases g4ipSet_or_countermodel (extCtx (C :: Vs2)) .falsum with hg | ⟨M, hM, _⟩
              · exact False.elim (hNotDer (g4ipSet_sound hg))
              · have hredProp : red.toProposition =
                    Proposition.imp (Proposition.neg C.toProposition) B.toProposition := by
                  rcases hcase with rfl | rfl | ⟨rfl, rfl⟩ <;> rfl
                refine ⟨M, fun φ hφ ↦ ?_, hM C.toProposition (mem_extCtx_iff.mpr
                  ⟨C, List.mem_cons_self, rfl⟩)⟩
                rcases List.mem_cons.mp ((hmem φ).mpr hφ) with rfl | h'
                · rw [hredProp]
                  intro w' hle' hnegC
                  exact False.elim (hnegC w' (M.model.le_refl w')
                    (M.model.forces_mono hle'
                      (hM C.toProposition (mem_extCtx_iff.mpr ⟨C, List.mem_cons_self, rfl⟩))))
                · exact hM φ.toProposition (mem_extCtx_iff.mpr ⟨φ, List.mem_cons_of_mem _ h', rfl⟩)
            · intro C D B hcase
              have hFalseImp : iproverFuel n (.imp C D) (.imp D B :: Vs2) = false := by
                rcases hcase with rfl | rfl | rfl | rfl | ⟨rfl, rfl | rfl⟩ <;>
                · simp only [iproverReduceStep, iproverImplStep] at hst
                  split_ifs at hst with hq
                  exact Bool.eq_false_iff.mpr hq
              have hRedW : C.weight + D.weight + B.weight + 2 ≤ red.weight := by
                rcases hcase with rfl | rfl | rfl | rfl | ⟨rfl, rfl | rfl⟩ <;>
                  simp <;> omega
              have hmImp : sequentMeasure (.imp C D) (.imp D B :: Vs2) ≤ n := by
                simp only [sequentMeasure_eq_add, ctxMeasure_cons,
                  ExtFormula.weight_imp] at hle hmeas ⊢
                have hposG : 0 < 3 ^ G.weight := Nat.pow_pos (by omega)
                have hlt : 3 ^ (C.weight + D.weight + 1) + 3 ^ (D.weight + B.weight + 1) <
                    3 ^ red.weight :=
                  two_mul_three_pow_lt (by have := B.weight_pos; omega)
                    (by have := C.weight_pos; omega)
                omega
              have hNotDer : ¬DerivableIn (ND (IPL Atom))
                  (extCtx (C :: .imp D B :: Vs2) ⊢ D.toProposition) := by
                intro hder
                rw [extCtx_cons] at hder
                have hderImp : DerivableIn (ND (IPL Atom))
                    (extCtx (.imp D B :: Vs2) ⊢ (ExtFormula.imp C D).toProposition) :=
                  deriv_imp_intro hder
                obtain ⟨M₀, hM₀, hM₀Imp⟩ := hcomp (.imp C D) (.imp D B :: Vs2) hmImp hFalseImp
                exact hM₀Imp (kripke_sound_ctx hderImp M₀.model M₀.root fun φ hφ ↦ by
                  obtain ⟨ψ, hψ, rfl⟩ := mem_extCtx_iff.mp hφ
                  exact hM₀ ψ hψ)
              rcases g4ipSet_or_countermodel (extCtx (C :: .imp D B :: Vs2)) D.toProposition
                with hg | ⟨M, hM, hMD⟩
              · exact False.elim (hNotDer (g4ipSet_sound hg))
              · have hredProp : red.toProposition =
                    Proposition.imp (Proposition.imp C.toProposition D.toProposition)
                      B.toProposition := by
                  rcases hcase with rfl | rfl | rfl | rfl | ⟨rfl, rfl | rfl⟩ <;> rfl
                refine ⟨M, fun φ hφ ↦ ?_,
                  hM C.toProposition (mem_extCtx_iff.mpr ⟨C, List.mem_cons_self, rfl⟩), hMD⟩
                rcases List.mem_cons.mp ((hmem φ).mpr hφ) with rfl | h'
                · rw [hredProp]
                  intro w' hle' hCD
                  have hC' := M.model.forces_mono hle'
                    (hM C.toProposition (mem_extCtx_iff.mpr ⟨C, List.mem_cons_self, rfl⟩))
                  have hD' := hCD w' (M.model.le_refl w') hC'
                  exact hM (ExtFormula.imp D B).toProposition
                    (mem_extCtx_iff.mpr ⟨.imp D B, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
                    w' hle' hD'
                · exact hM φ.toProposition (mem_extCtx_iff.mpr
                    ⟨φ, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'), rfl⟩)
          have hex_children :
              ∃ cs : List (RootedKripke Atom),
                (∀ c ∈ cs, ∀ φ ∈ Vs, c.model.Forces c.root φ.toProposition) ∧
                (∀ red ∈ Vs,
                  (∀ C B, red = .imp (.neg C) B ∨ red = .revImp B (.neg C) ∨
                    (B = .falsum ∧ red = .neg (.neg C)) →
                    ∃ c ∈ cs, c.model.Forces c.root C.toProposition) ∧
                  (∀ C D B, red = .imp (.imp C D) B ∨ red = .imp (.revImp D C) B ∨
                    red = .revImp B (.imp C D) ∨ red = .revImp B (.revImp D C) ∨
                    (B = .falsum ∧ (red = .neg (.imp C D) ∨ red = .neg (.revImp D C))) →
                    ∃ c ∈ cs, c.model.Forces c.root C.toProposition ∧
                      ¬c.model.Forces c.root D.toProposition)) := by
            suffices ∀ (L : List (ExtFormula Atom)), (∀ x ∈ L, x ∈ Vs) →
                ∃ cs : List (RootedKripke Atom),
                  (∀ c ∈ cs, ∀ φ ∈ Vs, c.model.Forces c.root φ.toProposition) ∧
                  (∀ red ∈ L,
                    (∀ C B, red = .imp (.neg C) B ∨ red = .revImp B (.neg C) ∨
                      (B = .falsum ∧ red = .neg (.neg C)) →
                      ∃ c ∈ cs, c.model.Forces c.root C.toProposition) ∧
                    (∀ C D B, red = .imp (.imp C D) B ∨ red = .imp (.revImp D C) B ∨
                      red = .revImp B (.imp C D) ∨ red = .revImp B (.revImp D C) ∨
                      (B = .falsum ∧ (red = .neg (.imp C D) ∨ red = .neg (.revImp D C))) →
                      ∃ c ∈ cs, c.model.Forces c.root C.toProposition ∧
                        ¬c.model.Forces c.root D.toProposition)) by
              exact this Vs (fun _ h ↦ h)
            intro L
            induction L with
            | nil => intro _; exact ⟨[], by simp, by simp⟩
            | cons x xs ihL =>
              intro hL
              obtain ⟨cs, hcs₁, hcs₂⟩ := ihL (fun y hy ↦ hL y (List.mem_cons_of_mem _ hy))
              have hCh := hChildForRed x (hL x List.mem_cons_self)
              have hexX : ∃ Mopt : List (RootedKripke Atom),
                  (∀ c ∈ Mopt, ∀ φ ∈ Vs, c.model.Forces c.root φ.toProposition) ∧
                  (∀ C B, x = .imp (.neg C) B ∨ x = .revImp B (.neg C) ∨
                    (B = .falsum ∧ x = .neg (.neg C)) →
                    ∃ c ∈ Mopt, c.model.Forces c.root C.toProposition) ∧
                  (∀ C D B, x = .imp (.imp C D) B ∨ x = .imp (.revImp D C) B ∨
                    x = .revImp B (.imp C D) ∨ x = .revImp B (.revImp D C) ∨
                    (B = .falsum ∧ (x = .neg (.imp C D) ∨ x = .neg (.revImp D C))) →
                    ∃ c ∈ Mopt, c.model.Forces c.root C.toProposition ∧
                      ¬c.model.Forces c.root D.toProposition) := by
                by_cases h1 : ∃ C B, x = .imp (.neg C) B ∨ x = .revImp B (.neg C) ∨
                    (B = .falsum ∧ x = .neg (.neg C))
                · rcases h1 with ⟨C, B, hcb⟩
                  obtain ⟨M, hMΓ, hMC⟩ := hCh.1 C B hcb
                  refine ⟨[M], by simpa using hMΓ, fun C' B' hcb' ↦ ?_, fun C' D' B' hcdb ↦ ?_⟩
                  · have hCeq : C' = C := by
                      rcases hcb with rfl | rfl | ⟨rfl, rfl⟩ <;>
                        rcases hcb' with h | h | ⟨_, h⟩ <;>
                        first | (cases h; rfl) | cases h
                    subst hCeq
                    exact ⟨M, List.mem_cons_self, hMC⟩
                  · exfalso
                    rcases hcb with rfl | rfl | ⟨rfl, rfl⟩ <;>
                      rcases hcdb with h | h | h | h | ⟨_, h | h⟩ <;> cases h
                · by_cases h2 : ∃ C D B, x = .imp (.imp C D) B ∨ x = .imp (.revImp D C) B ∨
                      x = .revImp B (.imp C D) ∨ x = .revImp B (.revImp D C) ∨
                      (B = .falsum ∧ (x = .neg (.imp C D) ∨ x = .neg (.revImp D C)))
                  · rcases h2 with ⟨C, D, B, hcdb⟩
                    obtain ⟨M, hMΓ, hMC, hMD⟩ := hCh.2 C D B hcdb
                    refine ⟨[M], by simpa using hMΓ,
                      fun C' B' hcb' ↦ False.elim (h1 ⟨C', B', hcb'⟩),
                      fun C' D' B' hcdb' ↦ ?_⟩
                    have hCDeq : C' = C ∧ D' = D := by
                      rcases hcdb with rfl | rfl | rfl | rfl | ⟨rfl, rfl | rfl⟩ <;>
                        rcases hcdb' with h | h | h | h | ⟨_, h | h⟩ <;>
                        first | (cases h; exact ⟨rfl, rfl⟩) | cases h
                    rcases hCDeq with ⟨rfl, rfl⟩
                    exact ⟨M, List.mem_cons_self, hMC, hMD⟩
                  · exact ⟨[], by simp, fun C B hcb ↦ False.elim (h1 ⟨C, B, hcb⟩),
                      fun C D B hcdb ↦ False.elim (h2 ⟨C, D, B, hcdb⟩)⟩
              obtain ⟨Mopt, hMopt₁, hMopt₂, hMopt₃⟩ := hexX
              refine ⟨Mopt ++ cs, ?_, ?_⟩
              · intro c hc
                rcases List.mem_append.mp hc with h1 | h2
                · exact hMopt₁ c h1
                · exact hcs₁ c h2
              · intro red hred
                rcases List.mem_cons.mp hred with rfl | hred'
                · exact ⟨fun C B h ↦ by
                    obtain ⟨c, hc, hC⟩ := hMopt₂ C B h
                    exact ⟨c, List.mem_append_left _ hc, hC⟩,
                    fun C D B h ↦ by
                    obtain ⟨c, hc, hC, hD⟩ := hMopt₃ C D B h
                    exact ⟨c, List.mem_append_left _ hc, hC, hD⟩⟩
                · exact ⟨fun C B h ↦ by
                    obtain ⟨c, hc, hC⟩ := (hcs₂ red hred').1 C B h
                    exact ⟨c, List.mem_append_right _ hc, hC⟩,
                    fun C D B h ↦ by
                    obtain ⟨c, hc, hC, hD⟩ := (hcs₂ red hred').2 C D B h
                    exact ⟨c, List.mem_append_right _ hc, hC, hD⟩⟩
          obtain ⟨csImp, hcsImp_forces, hcsImp_cov⟩ := hex_children
          have hRootForcesVs : ∀ (cs : List (RootedKripke Atom))
              (hcsVs : ∀ c ∈ cs, ∀ φ ∈ Vs, c.model.Forces c.root φ.toProposition)
              (hcsCov : ∀ red ∈ Vs,
                (∀ C B, red = .imp (.neg C) B ∨ red = .revImp B (.neg C) ∨
                  (B = .falsum ∧ red = .neg (.neg C)) →
                  ∃ c ∈ cs, c.model.Forces c.root C.toProposition) ∧
                (∀ C D B, red = .imp (.imp C D) B ∨ red = .imp (.revImp D C) B ∨
                  red = .revImp B (.imp C D) ∨ red = .revImp B (.revImp D C) ∨
                  (B = .falsum ∧ (red = .neg (.imp C D) ∨ red = .neg (.revImp D C))) →
                  ∃ c ∈ cs, c.model.Forces c.root C.toProposition ∧
                    ¬c.model.Forces c.root D.toProposition)),
              let hmono : ∀ c ∈ cs, ∀ p, (ExtFormula.atom p ∈ Vs) → c.model.val c.root p :=
                fun c hc p hp ↦ hcsVs c hc (.atom p) hp
              ∀ φ ∈ Vs,
                (attachRoot (fun p ↦ ExtFormula.atom p ∈ Vs) cs hmono).model.Forces none
                  φ.toProposition := by
            intro cs hcsVs hcsCov hmono φ hφ
            obtain ⟨Vs2, _, hmem, hst⟩ := hNoneSplit φ hφ
            have hImpForce : ∀ (A B : ExtFormula Atom),
                φ.toProposition = .imp A.toProposition B.toProposition →
                (A = .verum → False) →
                (∀ C D, A = .and C D → False) →
                (∀ C D, A = .or C D → False) →
                (∀ C D, A = .iff C D → False) →
                (∀ p, A = .atom p → .atom p ∉ Vs2) →
                (∀ C, A = .neg C → ∃ c ∈ cs, c.model.Forces c.root C.toProposition) →
                (∀ C D, (A = .imp C D ∨ A = .revImp D C) →
                  ∃ c ∈ cs, c.model.Forces c.root C.toProposition ∧
                    ¬c.model.Forces c.root D.toProposition) →
                (attachRoot (fun p ↦ ExtFormula.atom p ∈ Vs) cs hmono).model.Forces none
                  φ.toProposition := by
              intro A B hφProp hVer hAnd hOr hIff hAt hNeg hImp
              rw [hφProp]
              intro w' hle' hA'
              cases w' with
              | some s =>
                have h1 := (attachRoot_forces_some_iff _ cs hmono s.1 s.2 A.toProposition).mp hA'
                have h2 := hcsVs cs[s.1] (List.getElem_mem s.1.isLt) φ hφ
                rw [hφProp] at h2
                exact (attachRoot_forces_some_iff _ cs hmono s.1 s.2 B.toProposition).mpr
                  (h2 s.2 hle' h1)
              | none =>
                cases A with
                | verum => exact False.elim (hVer rfl)
                | falsum => exact False.elim hA'
                | and C D => exact False.elim (hAnd C D rfl)
                | or C D => exact False.elim (hOr C D rfl)
                | iff C D => exact False.elim (hIff C D rfl)
                | atom p =>
                  exfalso
                  have hpMem : ExtFormula.atom p ∈ Vs := hA'
                  rcases List.mem_cons.mp ((hmem (.atom p)).mpr hpMem) with heq | h'
                  · rw [← heq] at hφProp; cases hφProp
                  · exact hAt p rfl h'
                | neg C =>
                  exfalso
                  obtain ⟨c, hc, hcC⟩ := hNeg C rfl
                  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
                  let fi : Fin cs.length := ⟨i, hi⟩
                  have hcC' := (attachRoot_forces_some_iff _ cs hmono fi (cs[fi]).root
                    C.toProposition).mpr hcC
                  have hle_c : (attachRoot (fun p ↦ ExtFormula.atom p ∈ Vs) cs hmono).model.le
                      none (some ⟨fi, (cs[fi]).root⟩) := (cs[fi]).model.le_refl (cs[fi]).root
                  exact hA' (some ⟨fi, (cs[fi]).root⟩) hle_c hcC'
                | imp C D =>
                  exfalso
                  obtain ⟨c, hc, hcC, hcD⟩ := hImp C D (Or.inl rfl)
                  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
                  let fi : Fin cs.length := ⟨i, hi⟩
                  have hcC' := (attachRoot_forces_some_iff _ cs hmono fi (cs[fi]).root
                    C.toProposition).mpr hcC
                  have hle_c : (attachRoot (fun p ↦ ExtFormula.atom p ∈ Vs) cs hmono).model.le
                      none (some ⟨fi, (cs[fi]).root⟩) := (cs[fi]).model.le_refl (cs[fi]).root
                  have hD' := hA' (some ⟨fi, (cs[fi]).root⟩) hle_c hcC'
                  exact hcD ((attachRoot_forces_some_iff _ cs hmono fi (cs[fi]).root
                    D.toProposition).mp hD')
                | revImp D C =>
                  exfalso
                  obtain ⟨c, hc, hcC, hcD⟩ := hImp C D (Or.inr rfl)
                  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
                  let fi : Fin cs.length := ⟨i, hi⟩
                  have hcC' := (attachRoot_forces_some_iff _ cs hmono fi (cs[fi]).root
                    C.toProposition).mpr hcC
                  have hle_c : (attachRoot (fun p ↦ ExtFormula.atom p ∈ Vs) cs hmono).model.le
                      none (some ⟨fi, (cs[fi]).root⟩) := (cs[fi]).model.le_refl (cs[fi]).root
                  have hD' := hA' (some ⟨fi, (cs[fi]).root⟩) hle_c hcC'
                  exact hcD ((attachRoot_forces_some_iff _ cs hmono fi (cs[fi]).root
                    D.toProposition).mp hD')
            cases φ with
            | atom p => exact hφ
            | verum => exact KripkeModel.forces_verum _ _
            | falsum => exact False.elim (hFmem hφ)
            | and _ _ => simp [iproverReduceStep] at hst
            | iff _ _ => simp [iproverReduceStep] at hst
            | or A B => exact False.elim (hHasOr ⟨A, B, hφ⟩)
            | neg A =>
              exact hImpForce A .falsum rfl
                (fun h ↦ by subst h; simp [iproverReduceStep, iproverImplStep] at hst)
                (fun C D h ↦ by subst h; simp [iproverReduceStep, iproverImplStep] at hst)
                (fun C D h ↦ by subst h; simp [iproverReduceStep, iproverImplStep] at hst)
                (fun C D h ↦ by subst h; simp [iproverReduceStep, iproverImplStep] at hst)
                (fun p h hp ↦ by subst h; simp [iproverReduceStep, iproverImplStep, hp] at hst)
                (fun C h ↦ (hcsCov _ hφ).1 C .falsum (Or.inr (Or.inr ⟨rfl, congrArg _ h⟩)))
                (fun C D h ↦ (hcsCov _ hφ).2 C D .falsum
                  (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h.elim (fun h1 ↦ Or.inl (congrArg _ h1))
                    (fun h2 ↦ Or.inr (congrArg _ h2))⟩)))))
            | imp A B =>
              exact hImpForce A B rfl
                (fun h ↦ by subst h; simp [iproverReduceStep, iproverImplStep] at hst)
                (fun C D h ↦ by subst h; simp [iproverReduceStep, iproverImplStep] at hst)
                (fun C D h ↦ by subst h; simp [iproverReduceStep, iproverImplStep] at hst)
                (fun C D h ↦ by subst h; simp [iproverReduceStep, iproverImplStep] at hst)
                (fun p h hp ↦ by subst h; simp [iproverReduceStep, iproverImplStep, hp] at hst)
                (fun C h ↦ (hcsCov _ hφ).1 C B (Or.inl (congrArg (ExtFormula.imp · B) h)))
                (fun C D h ↦ (hcsCov _ hφ).2 C D B
                  (h.elim (fun h1 ↦ Or.inl (congrArg (ExtFormula.imp · B) h1))
                    (fun h2 ↦ Or.inr (Or.inl (congrArg (ExtFormula.imp · B) h2)))))
            | revImp B A =>
              exact hImpForce A B rfl
                (fun h ↦ by subst h; simp [iproverReduceStep, iproverImplStep] at hst)
                (fun C D h ↦ by subst h; simp [iproverReduceStep, iproverImplStep] at hst)
                (fun C D h ↦ by subst h; simp [iproverReduceStep, iproverImplStep] at hst)
                (fun C D h ↦ by subst h; simp [iproverReduceStep, iproverImplStep] at hst)
                (fun p h hp ↦ by subst h; simp [iproverReduceStep, iproverImplStep, hp] at hst)
                (fun C h ↦ (hcsCov _ hφ).1 C B
                  (Or.inr (Or.inl (congrArg (ExtFormula.revImp B) h))))
                (fun C D h ↦ (hcsCov _ hφ).2 C D B
                  (h.elim (fun h1 ↦ Or.inr (Or.inr (Or.inl (congrArg (ExtFormula.revImp B) h1))))
                    (fun h2 ↦ Or.inr (Or.inr (Or.inr
                      (Or.inl (congrArg (ExtFormula.revImp B) h2)))))))
          rcases hGkind with rfl | ⟨p, rfl⟩ | ⟨A, B, rfl⟩
          · let hmono : ∀ c ∈ csImp, ∀ q, (ExtFormula.atom q ∈ Vs) → c.model.val c.root q :=
              fun c hc q hq ↦ hcsImp_forces c hc (.atom q) hq
            exact ⟨attachRoot (fun q ↦ ExtFormula.atom q ∈ Vs) csImp hmono,
              hRootForcesVs csImp hcsImp_forces hcsImp_cov, id⟩
          · let hmono : ∀ c ∈ csImp, ∀ q, (ExtFormula.atom q ∈ Vs) → c.model.val c.root q :=
              fun c hc q hq ↦ hcsImp_forces c hc (.atom q) hq
            exact ⟨attachRoot (fun q ↦ ExtFormula.atom q ∈ Vs) csImp hmono,
              hRootForcesVs csImp hcsImp_forces hcsImp_cov, hGmem⟩
          · simp only [Bool.or_eq_false_iff] at hf
            have hmA : sequentMeasure A Vs ≤ n := by
              simp only [sequentMeasure_eq_add, ExtFormula.weight_or] at hle ⊢
              have : 3 ^ A.weight < 3 ^ (A.weight + B.weight + 1) :=
                Nat.pow_lt_pow_right (by omega) (by omega)
              omega
            have hmB : sequentMeasure B Vs ≤ n := by
              simp only [sequentMeasure_eq_add, ExtFormula.weight_or] at hle ⊢
              have : 3 ^ B.weight < 3 ^ (A.weight + B.weight + 1) :=
                Nat.pow_lt_pow_right (by omega) (by omega)
              omega
            obtain ⟨M₁, hM₁Vs, hM₁A⟩ := hcomp A Vs hmA hf.1
            obtain ⟨M₂, hM₂Vs, hM₂B⟩ := hcomp B Vs hmB hf.2
            let cs := M₁ :: M₂ :: csImp
            have hcsVs : ∀ c ∈ cs, ∀ φ ∈ Vs, c.model.Forces c.root φ.toProposition := by
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hc'
              · exact hM₁Vs
              · rcases List.mem_cons.mp hc' with rfl | hc''
                · exact hM₂Vs
                · exact hcsImp_forces c hc''
            have hcsCov : ∀ red ∈ Vs,
                (∀ C B', red = .imp (.neg C) B' ∨ red = .revImp B' (.neg C) ∨
                  (B' = .falsum ∧ red = .neg (.neg C)) →
                  ∃ c ∈ cs, c.model.Forces c.root C.toProposition) ∧
                (∀ C D B', red = .imp (.imp C D) B' ∨ red = .imp (.revImp D C) B' ∨
                  red = .revImp B' (.imp C D) ∨ red = .revImp B' (.revImp D C) ∨
                  (B' = .falsum ∧ (red = .neg (.imp C D) ∨ red = .neg (.revImp D C))) →
                  ∃ c ∈ cs, c.model.Forces c.root C.toProposition ∧
                    ¬c.model.Forces c.root D.toProposition) := by
              intro red hred
              exact ⟨fun C B' h ↦ by
                obtain ⟨c, hc, hC⟩ := (hcsImp_cov red hred).1 C B' h
                exact ⟨c, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc), hC⟩,
                fun C D B' h ↦ by
                obtain ⟨c, hc, hC, hD⟩ := (hcsImp_cov red hred).2 C D B' h
                exact ⟨c, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc), hC, hD⟩⟩
            let hmono : ∀ c ∈ cs, ∀ q, (ExtFormula.atom q ∈ Vs) → c.model.val c.root q :=
              fun c hc q hq ↦ hcsVs c hc (.atom q) hq
            refine ⟨attachRoot (fun q ↦ ExtFormula.atom q ∈ Vs) cs hmono,
              hRootForcesVs cs hcsVs hcsCov, ?_⟩
            intro hor
            rcases hor with hA | hB
            · have hle0 : (attachRoot (fun q ↦ ExtFormula.atom q ∈ Vs) cs hmono).model.le
                  none (some ⟨⟨0, by simp [cs]⟩, M₁.root⟩) := M₁.model.le_refl M₁.root
              have hA₁ := (attachRoot_forces_some_iff _ cs hmono ⟨0, by simp [cs]⟩
                M₁.root A.toProposition).mp
                ((attachRoot (fun q ↦ ExtFormula.atom q ∈ Vs) cs hmono).model.forces_mono hle0 hA)
              exact hM₁A hA₁
            · have hle1 : (attachRoot (fun q ↦ ExtFormula.atom q ∈ Vs) cs hmono).model.le
                  none (some ⟨⟨1, by simp [cs]⟩, M₂.root⟩) := M₂.model.le_refl M₂.root
              have hB₂ := (attachRoot_forces_some_iff _ cs hmono ⟨1, by simp [cs]⟩
                M₂.root B.toProposition).mp
                ((attachRoot (fun q ↦ ExtFormula.atom q ∈ Vs) cs hmono).model.forces_mono hle1 hB)
              exact hM₂B hB₂
    cases G with
    | verum => exact False.elim (hGver rfl)
    | falsum => exact hScanCase (Or.inl rfl)
    | atom p => exact hScanCase (Or.inr (Or.inl ⟨p, rfl⟩))
    | or A B => exact hScanCase (Or.inr (Or.inr ⟨A, B, rfl⟩))
    | neg A =>
      simp only [iproverFuel, hGver, hGmem, hFmem, ↓reduceIte]
      have hm : sequentMeasure .falsum (A :: Vs) ≤ n := by
        simp only [sequentMeasure_eq_add, ctxMeasure_cons, ExtFormula.weight_neg,
          ExtFormula.weight_falsum] at hle ⊢
        have : 3 ^ 1 + 3 ^ A.weight < 3 ^ (A.weight + 3) :=
          two_mul_three_pow_lt (by have := A.weight_pos; omega) (by omega)
        omega
      refine ⟨fun ht ↦ ?_, fun hf ↦ ?_⟩
      · have hd := hsound .falsum (A :: Vs) hm ht
        rw [extCtx_cons] at hd
        exact deriv_imp_intro hd
      · obtain ⟨M, hM, hMb⟩ := hcomp .falsum (A :: Vs) hm hf
        refine ⟨M, fun φ hφ ↦ hM φ (List.mem_cons_of_mem _ hφ), ?_⟩
        intro hneg
        exact hMb (hneg M.root (M.model.le_refl M.root) (hM A List.mem_cons_self))
    | iff A B =>
      simp only [iproverFuel, hGver, hGmem, hFmem, ↓reduceIte]
      have hm₁ : sequentMeasure B (A :: Vs) ≤ n := by
        simp only [sequentMeasure_eq_add, ctxMeasure_cons, ExtFormula.weight_iff] at hle ⊢
        have : 3 ^ B.weight + 3 ^ A.weight < 3 ^ (2 * A.weight + 2 * B.weight + 4) :=
          two_mul_three_pow_lt (by have := A.weight_pos; omega) (by have := B.weight_pos; omega)
        omega
      have hm₂ : sequentMeasure A (B :: Vs) ≤ n := by
        simp only [sequentMeasure_eq_add, ctxMeasure_cons, ExtFormula.weight_iff] at hle ⊢
        have : 3 ^ A.weight + 3 ^ B.weight < 3 ^ (2 * A.weight + 2 * B.weight + 4) :=
          two_mul_three_pow_lt (by have := B.weight_pos; omega) (by have := A.weight_pos; omega)
        omega
      refine ⟨fun ht ↦ ?_, fun hf ↦ ?_⟩
      · simp only [Bool.and_eq_true] at ht
        have d₁ := hsound B (A :: Vs) hm₁ ht.1
        have d₂ := hsound A (B :: Vs) hm₂ ht.2
        rw [extCtx_cons] at d₁ d₂
        exact deriv_and_intro (deriv_imp_intro d₁) (deriv_imp_intro d₂)
      · simp only [Bool.and_eq_false_iff] at hf
        rcases hf with hf₁ | hf₂
        · obtain ⟨M, hM, hMB⟩ := hcomp B (A :: Vs) hm₁ hf₁
          refine ⟨M, fun φ hφ ↦ hM φ (List.mem_cons_of_mem _ hφ), ?_⟩
          intro ⟨hAB, _⟩
          exact hMB (hAB M.root (M.model.le_refl M.root) (hM A List.mem_cons_self))
        · obtain ⟨M, hM, hMA⟩ := hcomp A (B :: Vs) hm₂ hf₂
          refine ⟨M, fun φ hφ ↦ hM φ (List.mem_cons_of_mem _ hφ), ?_⟩
          intro ⟨_, hBA⟩
          exact hMA (hBA M.root (M.model.le_refl M.root) (hM B List.mem_cons_self))
    | imp A B =>
      simp only [iproverFuel, hGver, hGmem, hFmem, ↓reduceIte]
      have hm : sequentMeasure B (A :: Vs) ≤ n := by
        simp only [sequentMeasure_eq_add, ctxMeasure_cons, ExtFormula.weight_imp] at hle ⊢
        have : 3 ^ B.weight + 3 ^ A.weight < 3 ^ (A.weight + B.weight + 1) :=
          two_mul_three_pow_lt (by have := A.weight_pos; omega) (by have := B.weight_pos; omega)
        omega
      refine ⟨fun ht ↦ ?_, fun hf ↦ ?_⟩
      · have hd := hsound B (A :: Vs) hm ht
        rw [extCtx_cons] at hd
        exact deriv_imp_intro hd
      · obtain ⟨M, hM, hMB⟩ := hcomp B (A :: Vs) hm hf
        refine ⟨M, fun φ hφ ↦ hM φ (List.mem_cons_of_mem _ hφ), ?_⟩
        intro hAB
        exact hMB (hAB M.root (M.model.le_refl M.root) (hM A List.mem_cons_self))
    | revImp B A =>
      simp only [iproverFuel, hGver, hGmem, hFmem, ↓reduceIte]
      have hm : sequentMeasure B (A :: Vs) ≤ n := by
        simp only [sequentMeasure_eq_add, ctxMeasure_cons, ExtFormula.weight_revImp] at hle ⊢
        have : 3 ^ B.weight + 3 ^ A.weight < 3 ^ (B.weight + A.weight + 2) :=
          two_mul_three_pow_lt (by have := A.weight_pos; omega) (by have := B.weight_pos; omega)
        omega
      refine ⟨fun ht ↦ ?_, fun hf ↦ ?_⟩
      · have hd := hsound B (A :: Vs) hm ht
        rw [extCtx_cons] at hd
        exact deriv_imp_intro hd
      · obtain ⟨M, hM, hMB⟩ := hcomp B (A :: Vs) hm hf
        refine ⟨M, fun φ hφ ↦ hM φ (List.mem_cons_of_mem _ hφ), ?_⟩
        intro hAB
        exact hMB (hAB M.root (M.model.le_refl M.root) (hM A List.mem_cons_self))
    | and A B =>
      simp only [iproverFuel, hGver, hGmem, hFmem, ↓reduceIte]
      have hm₁ : sequentMeasure A Vs ≤ n := by
        simp only [sequentMeasure_eq_add, ExtFormula.weight_and] at hle ⊢
        have : 3 ^ A.weight < 3 ^ (A.weight + B.weight + 2) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      have hm₂ : sequentMeasure B Vs ≤ n := by
        simp only [sequentMeasure_eq_add, ExtFormula.weight_and] at hle ⊢
        have : 3 ^ B.weight < 3 ^ (A.weight + B.weight + 2) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      refine ⟨fun ht ↦ ?_, fun hf ↦ ?_⟩
      · simp only [Bool.and_eq_true] at ht
        exact deriv_and_intro (hsound A Vs hm₁ ht.1) (hsound B Vs hm₂ ht.2)
      · simp only [Bool.and_eq_false_iff] at hf
        rcases hf with hf₁ | hf₂
        · obtain ⟨M, hM, hMA⟩ := hcomp A Vs hm₁ hf₁
          exact ⟨M, hM, fun h ↦ hMA h.1⟩
        · obtain ⟨M, hM, hMB⟩ := hcomp B Vs hm₂ hf₂
          exact ⟨M, hM, fun h ↦ hMB h.2⟩

/-- Fuel-sufficiency and soundness/completeness of `iproverFuel`: for any fuel
`n ≥ sequentMeasure G Vs`, `iproverFuel n G Vs = true` iff `extCtx Vs ⊢ G.toProposition` is
derivable in `IPL`. -/
theorem iproverFuel_eq_true_iff {Atom : Type u} [DecidableEq Atom]
    (n : ℕ) (G : ExtFormula Atom) (Vs : List (ExtFormula Atom))
    (hn : sequentMeasure G Vs ≤ n) :
    iproverFuel n G Vs = true ↔ DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ G.toProposition) := by
  have h := iproverFuel_sound_and_complete n G Vs hn
  constructor
  · exact h.1
  · intro hder
    cases hb : iproverFuel n G Vs
    · obtain ⟨M, hM, hMG⟩ := h.2 hb
      exact False.elim (hMG (kripke_sound_ctx hder M.model M.root fun φ hφ ↦ by
        obtain ⟨ψ, hψ, rfl⟩ := mem_extCtx_iff.mp hφ
        exact hM ψ hψ))
    · rfl

/-- Soundness and completeness of Tarau's `iproverAux` (`main.tex:606-649`). -/
theorem iproverAux_eq_true_iff {Atom : Type u} [DecidableEq Atom]
    (G : ExtFormula Atom) (Vs : List (ExtFormula Atom)) :
    iproverAux G Vs = true ↔ DerivableIn (ND (IPL Atom)) (extCtx Vs ⊢ G.toProposition) :=
  iproverFuel_eq_true_iff (sequentMeasure G Vs) G Vs le_rfl

/-- Soundness and completeness of Tarau's `iprover` for closed extended formulas
(`main.tex:606-649`). -/
theorem iprover_eq_true_iff {Atom : Type u} [DecidableEq Atom] (F : ExtFormula Atom) :
    iprover F = true ↔ DerivableIn (ND₁ (IPL Atom)) F.toProposition := by
  rw [iprover, iproverAux_eq_true_iff, derivableIn_nd₁_iff_derivableIn_nd_empty]
  rfl

/-- Soundness and completeness of `cprover` with respect to classical natural deduction (`CPL`,
`main.tex:666`). -/
theorem cprover_eq_true_iff {Atom : Type u} [DecidableEq Atom] (F : ExtFormula Atom) :
    cprover F = true ↔ DerivableIn (ND₁ (CPL Atom)) F.toProposition := by
  rw [cprover, iprover_eq_true_iff]
  exact (glivenko F.toProposition).symm

/-- Soundness and completeness of `cprover` with respect to classical Boolean tautologies
(`main.tex:663-666`). -/
theorem cprover_eq_true_iff_tautology {Atom : Type u} [DecidableEq Atom] (F : ExtFormula Atom) :
    cprover F = true ↔ IsClassicalTautology F.toProposition :=
  (cprover_eq_true_iff F).trans (derivableIn_cpl_iff_isClassicalTautology F.toProposition)

/-- Computable decidability of intuitionistic derivability for list-presented contexts, witnessed
by `iproverAux`. -/
def decidableDerivableInIPLList {Atom : Type u} [DecidableEq Atom]
    (Vs : List (Proposition Atom)) (A : Proposition Atom) :
    Decidable (DerivableIn (ND (IPL Atom)) (Vs.toFinset ⊢ A)) :=
  decidable_of_iff
    (iproverAux (ExtFormula.ofProposition A) (Vs.map ExtFormula.ofProposition) = true) (by
      rw [iproverAux_eq_true_iff, ExtFormula.toProposition_ofProposition]
      have hctx : extCtx (Vs.map ExtFormula.ofProposition) = Vs.toFinset := by
        ext φ
        simp [extCtx]
      rw [hctx])

/-- Computable decidability of intuitionistic theoremhood (`ND₁ (IPL Atom)`), witnessed by
`iprover`. -/
def decidableDerivableInIPL₁ {Atom : Type u} [DecidableEq Atom] (A : Proposition Atom) :
    Decidable (DerivableIn (ND₁ (IPL Atom)) A) :=
  decidable_of_iff (iprover (ExtFormula.ofProposition A) = true) (by
    rw [iprover_eq_true_iff, ExtFormula.toProposition_ofProposition])

/-! ### Section 1 Worked Example & Section 2 Examples 1 and 2 -/

/-- Section 1 worked example (`main.tex:492-504`): for `F = (A ∨ B) ∧ (B ∨ C) ∧ (C ∨ A)` and
`G = A ∧ ¬B ∧ C` (row `[1, 0, 1]`), `G → F` is a theorem under both `cprover` and `iprover`. -/
theorem intro_truth_table_example {Atom : Type u} [DecidableEq Atom] (a b c : Atom) :
    let F : ExtFormula Atom :=
      .and (.or (.atom a) (.atom b)) (.and (.or (.atom b) (.atom c)) (.or (.atom c) (.atom a)))
    let G : ExtFormula Atom :=
      .and (.atom a) (.and (.neg (.atom b)) (.atom c))
    cprover (.imp G F) = true ∧ iprover (.imp G F) = true := by
  intro F G
  have hip : DerivableIn (ND₁ (IPL Atom)) (Proposition.imp G.toProposition F.toProposition) := by
    rw [derivableIn_nd₁_iff_derivableIn_nd_empty]
    apply deriv_imp_intro
    have ha : DerivableIn (ND (IPL Atom)) (insert G.toProposition ∅ ⊢ .atom a) :=
      deriv_and_elim₁ (B := (ExtFormula.and (.neg (.atom b)) (.atom c)).toProposition)
        (deriv_ass (by simp [G]))
    have hbc : DerivableIn (ND (IPL Atom))
        (insert G.toProposition ∅ ⊢ .and (Proposition.neg (.atom b)) (.atom c)) :=
      deriv_and_elim₂ (A := .atom a) (deriv_ass (by simp [G]))
    have hc : DerivableIn (ND (IPL Atom)) (insert G.toProposition ∅ ⊢ .atom c) :=
      deriv_and_elim₂ (A := Proposition.neg (.atom b)) hbc
    exact deriv_and_intro (deriv_or_intro₁ ha)
      (deriv_and_intro (deriv_or_intro₂ hc) (deriv_or_intro₁ hc))
  refine ⟨?_, (iprover_eq_true_iff _).mpr hip⟩
  rw [cprover_eq_true_iff, derivableIn_nd₁_iff_derivableIn_nd_empty]
  exact derivableIn_weaken_ax hip (Set.empty_subset _)

/-- Example 1 (`iprover_test`, `main.tex:651-660`):
`Taut = ((p & q) <-> (((p v q) <-> q) <-> p))` is provable by `iprover`, while the contradiction
`Contr = a & ~a` is refuted by `iprover`. -/
theorem example_iprover_test {Atom : Type u} [DecidableEq Atom] (p q a : Atom) :
    let Taut : ExtFormula Atom :=
      .iff (.and (.atom p) (.atom q))
        (.iff (.iff (.or (.atom p) (.atom q)) (.atom q)) (.atom p))
    let Contr : ExtFormula Atom := .and (.atom a) (.neg (.atom a))
    iprover Taut = true ∧ iprover Contr = false := by
  intro Taut Contr
  constructor
  · rw [iprover_eq_true_iff, derivableIn_nd₁_iff_derivableIn_nd_empty]
    simp only [Taut, ExtFormula.toProposition_iff, ExtFormula.toProposition_and,
      ExtFormula.toProposition_or, ExtFormula.toProposition_atom]
    apply deriv_and_intro
    · apply deriv_imp_intro
      apply deriv_and_intro
      · apply deriv_imp_intro
        exact deriv_and_elim₁ (B := .atom q) (deriv_ass (by simp))
      · apply deriv_imp_intro
        apply deriv_and_intro
        · apply deriv_imp_intro
          exact deriv_and_elim₂ (A := .atom p) (deriv_ass (by simp))
        · apply deriv_imp_intro
          exact deriv_or_intro₂ (deriv_ass (by simp))
    · apply deriv_imp_intro
      let inner := Proposition.and
        (.imp (.or (.atom p) (.atom q)) (.atom q))
        (.imp (.atom q) (.or (.atom p) (.atom q)))
      let lhs := Proposition.and (.imp inner (.atom p)) (.imp (.atom p) inner)
      have hL : DerivableIn (ND (IPL Atom)) (insert lhs ∅ ⊢ .imp inner (.atom p)) :=
        deriv_and_elim₁ (B := .imp (.atom p) inner) (deriv_ass (by simp [lhs]))
      have hR : DerivableIn (ND (IPL Atom)) (insert lhs ∅ ⊢ .imp (.atom p) inner) :=
        deriv_and_elim₂ (A := .imp inner (.atom p)) (deriv_ass (by simp [lhs]))
      have hpq : DerivableIn (ND (IPL Atom)) (insert lhs ∅ ⊢ .imp (.atom p) (.atom q)) := by
        apply deriv_imp_intro
        have hiff : DerivableIn (ND (IPL Atom)) (insert (.atom p) (insert lhs ∅) ⊢ inner) :=
          deriv_imp_elim (derivableIn_weaken_ctx hR (Finset.subset_insert _ _))
            (deriv_ass (by simp))
        exact deriv_imp_elim
          (deriv_and_elim₁ (B := .imp (.atom q) (.or (.atom p) (.atom q))) hiff)
          (deriv_or_intro₁ (B := .atom q) (deriv_ass (by simp)))
      have hpvqq : DerivableIn (ND (IPL Atom)) (insert lhs ∅ ⊢ inner) := by
        apply deriv_and_intro
        · apply deriv_imp_intro
          exact deriv_or_elim (A := .atom p) (B := .atom q) (deriv_ass (by simp))
            (deriv_imp_elim
              (derivableIn_weaken_ctx hpq
                (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)))
              (deriv_ass (by simp)))
            (deriv_ass (by simp))
        · apply deriv_imp_intro
          exact deriv_or_intro₂ (deriv_ass (by simp))
      have hp : DerivableIn (ND (IPL Atom)) (insert lhs ∅ ⊢ .atom p) := deriv_imp_elim hL hpvqq
      exact deriv_and_intro hp (deriv_imp_elim hpq hp)
  · cases h : iprover Contr
    · rfl
    · exfalso
      have hder := (iprover_eq_true_iff Contr).mp h
      have hcl := (isClassicalTautology_iff _).mp
        (bool_sound (derivableIn_weaken_ax hder (Set.empty_subset _)))
      have hv := hcl (fun _ ↦ false)
      simp at hv

/-- Example 2 (`main.tex:669-683`): `iprover` and `cprover` disagree on `p ∨ ¬p` (`iprover`
returns `false`, `cprover` returns `true`) and both return `false` on `p ∧ ¬p`. -/
theorem example_iprover_cprover_lem_contr {Atom : Type u} [DecidableEq Atom] (p : Atom) :
    iprover (.or (.atom p) (.neg (.atom p))) = false ∧
    cprover (.or (.atom p) (.neg (.atom p))) = true ∧
    iprover (.and (.atom p) (.neg (.atom p))) = false ∧
    cprover (.and (.atom p) (.neg (.atom p))) = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases h : iprover (.or (.atom p) (.neg (.atom p)))
    · rfl
    · exfalso
      have hder := (iprover_eq_true_iff _).mp h
      let M : KripkeModel.{u, 0} Atom :=
        { World := Bool
          le := fun u v ↦ u = false ∨ u = v
          le_refl := fun _ ↦ Or.inr rfl
          le_trans := fun h1 h2 ↦ h1.elim (fun h0 ↦ h0 ▸ Or.inl rfl) (fun heq ↦ heq ▸ h2)
          val := fun u _ ↦ u = true
          val_mono := fun hle hv ↦ hle.elim (fun h0 ↦ by simp [h0] at hv) (fun heq ↦ heq ▸ hv) }
      have hf := kripke_sound hder M false
      rcases hf with hp | hnp
      · exact Bool.noConfusion hp
      · exact hnp true (Or.inl rfl) rfl
  · rw [cprover_eq_true_iff_tautology, isClassicalTautology_iff]
    intro v
    simp
  · cases h : iprover (.and (.atom p) (.neg (.atom p)))
    · rfl
    · exfalso
      have hcl := (isClassicalTautology_iff _).mp
        (bool_sound (derivableIn_weaken_ax ((iprover_eq_true_iff _).mp h) (Set.empty_subset _)))
      have hv := hcl (fun _ ↦ false)
      simp at hv
  · cases h : cprover (.and (.atom p) (.neg (.atom p)))
    · rfl
    · exfalso
      have hcl := (isClassicalTautology_iff _).mp ((cprover_eq_true_iff_tautology _).mp h)
      have hv := hcl (fun _ ↦ false)
      simp at hv

end Papers.arxiv_2205_05728
