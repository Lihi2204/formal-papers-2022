module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Baumann, Moses Ganardi, Ramanathan
   S. Thinniyam, Georg Zetzsche, "Existential Definability over the Subword Ordering",
   arXiv:2210.15642, https://arxiv.org/abs/2210.15642, DOI:
   https://doi.org/10.46298/lmcs-19(4:35)2023. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15642.CounterMachines
public import Papers.arxiv_2210_15642.Generator
public import Papers.arxiv_2210_15642.L1RSimulation
public import Papers.arxiv_2210_15642.TransducerOps

import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Computability.PartrecCode
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hartmanis–Hopcroft characterization and binary RE definability (Section 3, Step V)

This module formalizes Step V of Section 3 of Baumann–Ganardi–Thinniyam–Zetzsche unconditionally
under standard Lean axioms:

* **Lemma `hartmanis-hopcroft`** (`exists_hartmanis_hopcroft`): every recursively enumerable
  language `L ⊆ Γ^*` has the form `α(T₁(G_#) ∩ T₂(G_#))` for a finite alphabet `Fin m`, a
  morphism `α : Fin m → List Γ`, and binary rational transductions `T₁, T₂`.
* **Lemma `re-transducer`** (`exists_re_transducer`): every `k`-ary recursively enumerable
  relation `R ⊆ ({a, b}^*)^k` is expressed via a `(k + 2)`-ary rational transduction
  `T ⊆ ({a, b}^*)^{k + 2}` and two witnesses in `G = {a^n b^n | n ≥ 0}^*`.
* **Lemma `binaryGPRM`** (`sigma1_re_binary`): for distinct `a, b ∈ A` with `|A| ≥ 3`, every
  `k`-ary recursively enumerable relation `R ⊆ ({a, b}^*)^k` is `Σ₁`-definable over
  `basicConsts A` (and hence over `A`).
-/

public section

namespace Papers.arxiv_2210_15642

section HartmanisHopcroftTheorem

/-- Base-`(d + 1)` left-to-right word encoding `encWordFold`. -/
private def encWordFold {Γ : Type*} (d : ℕ) (code : Γ → Fin d) : ℕ → List Γ → ℕ
  | acc, [] => acc
  | acc, a :: w => encWordFold d code ((d + 1) * acc + (code a).val + 1) w

private theorem encWordFold_append {Γ : Type*} (d : ℕ) (code : Γ → Fin d) (acc : ℕ)
    (u v : List Γ) :
    encWordFold d code acc (u ++ v) = encWordFold d code (encWordFold d code acc u) v := by
  induction u generalizing acc with
  | nil => rfl
  | cons a u ih => exact ih _

private theorem encWordFold_injective {Γ : Type*} (d : ℕ) (code : Γ ≃ Fin d) :
    Function.Injective (encWordFold d code 0) := by
  have hgen : ∀ (u v : List Γ),
      encWordFold d code 0 u = encWordFold d code 0 v → u = v := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      intro v hv
      cases v using List.reverseRecOn with
      | nil => rfl
      | append_singleton v' b =>
        rw [encWordFold_append] at hv
        simp only [encWordFold] at hv
        omega
    | append_singleton u' a ih =>
      intro v hv
      cases v using List.reverseRecOn with
      | nil =>
        rw [encWordFold_append] at hv
        simp only [encWordFold] at hv
        omega
      | append_singleton v' b =>
        rw [encWordFold_append, encWordFold_append] at hv
        simp only [encWordFold] at hv
        have ha_lt : (code a).val + 1 < d + 1 := Nat.succ_lt_succ (code a).isLt
        have hb_lt : (code b).val + 1 < d + 1 := Nat.succ_lt_succ (code b).isLt
        have hmod := congrArg (· % (d + 1)) hv
        rw [Nat.add_assoc, Nat.add_assoc, Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
          Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod
        have hab : a = b := code.injective (Fin.ext (by omega))
        subst hab
        have hdiv := congrArg (· / (d + 1)) hv
        rw [Nat.add_assoc, Nat.add_assoc, Nat.mul_add_div (Nat.succ_pos d),
          Nat.mul_add_div (Nat.succ_pos d), Nat.div_eq_of_lt ha_lt, Nat.add_zero,
          Nat.add_zero] at hdiv
        rw [ih v' hdiv]
  exact hgen

private theorem primrec_encWordFold {Γ : Type*} [Primcodable Γ] [Finite Γ]
    (d : ℕ) (code : Γ → Fin d) : Primrec (encWordFold d code 0) := by
  have hstep : Primrec₂ fun (a : Γ) (acc : ℕ) => (d + 1) * acc + (code a).val + 1 := by
    have hcode : Primrec fun a : Γ => (code a).val := Primrec.dom_finite _
    exact Primrec.nat_add.comp₂
      (Primrec.nat_add.comp₂
        (Primrec.nat_mul.comp₂ (Primrec.const (d + 1)).to₂ Primrec₂.right)
        (hcode.comp Primrec.fst).to₂)
      (Primrec.const 1).to₂
  have hrev : Primrec fun l : List Γ =>
      l.foldr (fun a acc => (d + 1) * acc + (code a).val + 1) 0 :=
    Primrec.list_foldr Primrec.id (Primrec.const 0)
      (Primrec₂.comp hstep (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine (hrev.comp Primrec.list_reverse).of_eq fun l => ?_
  have haux : ∀ (u : List Γ) (acc : ℕ),
      (u.reverse.foldr (fun a acc' => (d + 1) * acc' + (code a).val + 1) acc) =
        encWordFold d code acc u := by
    intro u
    induction u with
    | nil => intro _; rfl
    | cons a u ih =>
      intro acc
      simp only [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil,
        encWordFold]
      exact ih _
  exact haux l 0

/-- State type adding the base-`(d + 1)` input reader in front of a `CM3 Q`. -/
private inductive ReaderState (Γ Q : Type*) (d : ℕ) where
  | readLoop
  | mulLoop (a : Γ)
  | mulInc (a : Γ) (j : Fin (d + 1))
  | addRem (rem : Fin (d + 1))
  | copyBack
  | copyInc
  | sim (q : Q)

private theorem finite_readerState {Γ Q : Type*} [Finite Γ] [Finite Q] (d : ℕ) :
    Finite (ReaderState Γ Q d) := by
  have := Fintype.ofFinite Γ
  have := Fintype.ofFinite Q
  let T := Fin 7 × Option Γ × Option Q × Option (Fin (d + 1))
  have : Finite T := inferInstance
  let f : ReaderState Γ Q d → T := fun s => match s with
    | .readLoop => (0, none, none, none)
    | .mulLoop a => (1, some a, none, none)
    | .mulInc a j => (2, some a, none, some j)
    | .addRem r => (3, none, none, some r)
    | .copyBack => (4, none, none, none)
    | .copyInc => (5, none, none, none)
    | .sim q => (6, none, some q, none)
  let g : T → Option (ReaderState Γ Q d) := fun t => match t with
    | (0, none, none, none) => some .readLoop
    | (1, some a, none, none) => some (.mulLoop a)
    | (2, some a, none, some j) => some (.mulInc a j)
    | (3, none, none, some r) => some (.addRem r)
    | (4, none, none, none) => some .copyBack
    | (5, none, none, none) => some .copyInc
    | (6, none, some q, none) => some (.sim q)
    | _ => none
  have hgf : ∀ s, g (f s) = some s := by intro s; cases s <;> rfl
  exact Finite.of_injective f fun x y h => Option.some.inj (by rw [← hgf x, ← hgf y, h])

/-- **Lemma `hartmanis-hopcroft`** (Section 3, Step V; Hartmanis & Hopcroft 1970):
Every recursively enumerable language `L ⊆ Γ^*` over a finite alphabet `Γ` can be written as
`L = α(T₁(G_#) ∩ T₂(G_#))` for a finite alphabet `Fin m`, a morphism `α : Fin m → List Γ`,
and binary rational transductions `T₁, T₂`. -/
theorem exists_hartmanis_hopcroft {Γ : Type*} [Finite Γ] [Primcodable Γ]
    (L : Language Γ) (hL : REPred (fun w : List Γ => w ∈ L)) :
    ∃ (m : ℕ) (α : Fin m → List Γ) (T₁ T₂ : List (Fin 3) → List (Fin m) → Prop),
      IsRationalRel T₁ ∧ IsRationalRel T₂ ∧
      ∀ w : List Γ,
        w ∈ L ↔
          ∃ ρ : List (Fin m),
            ρ ∈ transductionApply T₁ (genLangSep 0 1 2) ∧
            ρ ∈ transductionApply T₂ (genLangSep 0 1 2) ∧
            w = (ρ.map α).flatten := by
  classical
  have := Fintype.ofFinite Γ
  let d := Fintype.card Γ
  let code : Γ ≃ Fin d := Fintype.equivFin Γ
  let p : ℕ → Prop := fun n => ∃ w : List Γ, encWordFold d code 0 w = n ∧ w ∈ L
  have hp : REPred p := by
    obtain ⟨c, hc⟩ := rePred_iff_exists_code.mp hL
    have hcomp : ComputablePred
        (Function.uncurry fun (n : ℕ) (q : List Γ × ℕ) =>
          encWordFold d code 0 q.1 = n ∧
            (Nat.Partrec.Code.evaln q.2 c (Encodable.encode q.1)).isSome) := by
      have h1 : ComputablePred fun a : ℕ × List Γ × ℕ => encWordFold d code 0 a.2.1 = a.1 :=
        (Primrec.eq.comp ((primrec_encWordFold d code).comp (Primrec.fst.comp Primrec.snd))
          Primrec.fst).decide.to_comp.computablePred
      have h2 : ComputablePred fun a : ℕ × List Γ × ℕ =>
          (Nat.Partrec.Code.evaln a.2.2 c (Encodable.encode a.2.1)).isSome := by
        have hev : Primrec fun a : ℕ × List Γ × ℕ =>
            (Nat.Partrec.Code.evaln a.2.2 c (Encodable.encode a.2.1)).isSome :=
          Primrec.option_isSome.comp
            (Nat.Partrec.Code.primrec_evaln.comp
              (Primrec.pair
                (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.const c))
                (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))))
        exact (hev.to_comp.of_eq fun _ => by simp).computablePred
      exact h1.and h2
    refine (ComputablePred.rePred_exists hcomp).of_eq fun n => ?_
    constructor
    · rintro ⟨⟨w, k⟩, hw, hsome⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
      exact ⟨w, hw, (hc w).mpr (Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩)⟩
    · rintro ⟨w, hw, hmem⟩
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((hc w).mp hmem)
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
      exact ⟨(w, k), hw, Option.isSome_iff_exists.mpr ⟨y, hk⟩⟩
  obtain ⟨nQ, M, hM⟩ := exists_cm3_of_rePred_nat hp
  let incD : Fin (d + 1) → Option (Fin (d + 1)) := fun j =>
    if h : j.val + 1 < d + 1 then some ⟨j.val + 1, h⟩ else none
  let decD : Fin (d + 1) → Option (Fin (d + 1)) := fun j =>
    if h : 0 < j.val then some ⟨j.val - 1, by omega⟩ else none
  let R : ReadCM3 Γ (ReaderState Γ (Fin nQ) d) :=
    { init := .readLoop
      prog := fun s => match s with
        | .readLoop => .read (fun a => .mulLoop a) (.sim M.init)
        | .mulLoop a => .dec 0 (.mulInc a ⟨0, Nat.succ_pos d⟩)
            (.addRem ⟨(code a).val + 1, Nat.succ_lt_succ (code a).isLt⟩)
        | .mulInc a j =>
          match incD j with
          | some j' => .inc 2 (.mulInc a j')
          | none => .inc 2 (.mulLoop a)
        | .addRem rem =>
          match decD rem with
          | some rem' => .inc 2 (.addRem rem')
          | none => .dec 2 .copyInc .readLoop
        | .copyBack => .dec 2 .copyInc .readLoop
        | .copyInc => .inc 0 .copyBack
        | .sim q =>
          match M.prog q with
          | .inc r next => .inc r (.sim next)
          | .dec r qp qz => .dec r (.sim qp) (.sim qz)
          | .halt => .halt }
  have hSimIff : ∀ (q : Fin nQ) (c : Fin 3 → ℕ) (w : List Γ),
      R.Accepts (.sim q) c w ↔ w = [] ∧ M.HaltsFrom (q, c) := by
    intro q c w
    constructor
    · intro hacc
      have hgen : ∀ {s : ReaderState Γ (Fin nQ) d} {c' : Fin 3 → ℕ} {w' : List Γ},
          R.Accepts s c' w' → ∀ q', s = .sim q' → w' = [] ∧ M.HaltsFrom (q', c') := by
        intro s c' w' h
        induction h with
        | @halt s c' hprog =>
          intro q' hs; subst hs
          cases hM' : M.prog q' with
          | halt => exact ⟨rfl, (M.haltsFrom_iff _).mpr ⟨0, q', c', CM3.exec_zero M _, hM'⟩⟩
          | inc _ _ => simp [R, hM'] at hprog
          | dec _ _ _ => simp [R, hM'] at hprog
        | @inc s s' r c' w' hprog _ ih =>
          intro q' hs; subst hs
          cases hM' : M.prog q' with
          | inc r' next =>
            simp only [R, hM', ReadCM3Instr.inc.injEq] at hprog
            rcases hprog with ⟨rfl, rfl⟩
            obtain ⟨rfl, hH⟩ := ih next rfl
            refine ⟨rfl, (M.haltsFrom_iff_of_exec (t₁ := 1) ?_).mpr hH⟩
            rw [CM3.exec_succ, M.step_inc hM', Option.bind_some, CM3.exec_zero]
          | dec _ _ _ => simp [R, hM'] at hprog
          | halt => simp [R, hM'] at hprog
        | @decPos s qp qz r c' w' hprog hne _ ih =>
          intro q' hs; subst hs
          cases hM' : M.prog q' with
          | dec r' qp' qz' =>
            simp only [R, hM', ReadCM3Instr.dec.injEq] at hprog
            rcases hprog with ⟨rfl, rfl, rfl⟩
            obtain ⟨rfl, hH⟩ := ih qp' rfl
            refine ⟨rfl, (M.haltsFrom_iff_of_exec (t₁ := 1) ?_).mpr hH⟩
            rw [CM3.exec_succ, M.step_dec_pos hM' hne, Option.bind_some, CM3.exec_zero]
          | inc _ _ => simp [R, hM'] at hprog
          | halt => simp [R, hM'] at hprog
        | @decZero s qp qz r c' w' hprog hz _ ih =>
          intro q' hs; subst hs
          cases hM' : M.prog q' with
          | dec r' qp' qz' =>
            simp only [R, hM', ReadCM3Instr.dec.injEq] at hprog
            rcases hprog with ⟨rfl, rfl, rfl⟩
            obtain ⟨rfl, hH⟩ := ih qz' rfl
            refine ⟨rfl, (M.haltsFrom_iff_of_exec (t₁ := 1) ?_).mpr hH⟩
            rw [CM3.exec_succ, M.step_dec_zero hM' hz, Option.bind_some, CM3.exec_zero]
          | inc _ _ => simp [R, hM'] at hprog
          | halt => simp [R, hM'] at hprog
        | @readLetter s _ _ _ _ _ hprog _ _ =>
          intro q' hs; subst hs
          cases hM' : M.prog q' <;> simp [R, hM'] at hprog
        | @readEnd s _ _ _ _ hprog _ _ =>
          intro q' hs; subst hs
          cases hM' : M.prog q' <;> simp [R, hM'] at hprog
      exact hgen hacc q rfl
    · rintro ⟨rfl, hH⟩
      obtain ⟨t, qf, cf, ht, hhalt⟩ := (M.haltsFrom_iff _).mp hH
      clear hH
      induction t generalizing q c with
      | zero =>
        simp only [CM3.exec_zero, Option.some.injEq, Prod.mk.injEq] at ht
        rcases ht with ⟨rfl, rfl⟩
        exact ReadCM3.Accepts.halt (by simp [R, hhalt])
      | succ t ih =>
        rw [CM3.exec_succ] at ht
        cases hM' : M.prog q with
        | halt => rw [M.step_halt hM'] at ht; simp at ht
        | inc r next =>
          rw [M.step_inc hM', Option.bind_some] at ht
          exact ReadCM3.Accepts.inc (by simp [R, hM']) (ih next _ ht)
        | dec r qp qz =>
          by_cases hz : c r = 0
          · rw [M.step_dec_zero hM' hz, Option.bind_some] at ht
            exact ReadCM3.Accepts.decZero (qp := .sim qp) (by simp [R, hM']) hz (ih qz c ht)
          · rw [M.step_dec_pos hM' hz, Option.bind_some] at ht
            exact ReadCM3.Accepts.decPos (qz := .sim qz) (by simp [R, hM']) hz (ih qp _ ht)
  have hupd0 : ∀ (x y z v : ℕ), Function.update (![x, y, z] : Fin 3 → ℕ) 0 v = ![v, y, z] := by
    intro x y z v; funext i; fin_cases i <;> rfl
  have hupd2 : ∀ (x y z v : ℕ), Function.update (![x, y, z] : Fin 3 → ℕ) 2 v = ![x, y, v] := by
    intro x y z v; funext i; fin_cases i <;> rfl
  have hpcb : R.prog .copyBack = .dec 2 .copyInc .readLoop := rfl
  have hpci : R.prog .copyInc = .inc 0 .copyBack := rfl
  have hCopyIff : ∀ (x z : ℕ) (w : List Γ),
      R.Accepts .copyBack ![x, 0, z] w ↔ R.Accepts .readLoop ![x + z, 0, 0] w := by
    intro x z w
    induction z generalizing x with
    | zero =>
      constructor
      · intro h; cases h with
        | decZero hp _ h' => rw [hpcb] at hp; cases hp; exact h'
        | decPos hp hne _ => rw [hpcb] at hp; cases hp; exact absurd rfl hne
        | halt hp => rw [hpcb] at hp; cases hp
        | inc hp _ => rw [hpcb] at hp; cases hp
        | readLetter hp _ => rw [hpcb] at hp; cases hp
        | readEnd hp _ => rw [hpcb] at hp; cases hp
      · intro h; exact ReadCM3.Accepts.decZero rfl rfl h
    | succ z ih =>
      constructor
      · intro h
        cases h with
        | decPos hp _ h1 =>
          rw [hpcb] at hp; cases hp
          rw [hupd2] at h1
          cases h1 with
          | inc hp2 h2 =>
            rw [hpci] at hp2; cases hp2
            rw [hupd0] at h2
            simpa [Nat.add_assoc, Nat.add_comm 1 z] using (ih (x + 1)).mp h2
          | halt hp2 => rw [hpci] at hp2; cases hp2
          | decPos hp2 _ _ => rw [hpci] at hp2; cases hp2
          | decZero hp2 _ _ => rw [hpci] at hp2; cases hp2
          | readLetter hp2 _ => rw [hpci] at hp2; cases hp2
          | readEnd hp2 _ => rw [hpci] at hp2; cases hp2
        | decZero hp hz _ => rw [hpcb] at hp; cases hp; simp at hz
        | halt hp => rw [hpcb] at hp; cases hp
        | inc hp _ => rw [hpcb] at hp; cases hp
        | readLetter hp _ => rw [hpcb] at hp; cases hp
        | readEnd hp _ => rw [hpcb] at hp; cases hp
      · intro h
        have h1 : R.Accepts .copyBack ![x + 1, 0, z] w :=
          (ih (x + 1)).mpr (by simpa [Nat.add_assoc, Nat.add_comm 1 z] using h)
        have h2 : R.Accepts .copyInc ![x, 0, z] w :=
          ReadCM3.Accepts.inc rfl (by simpa [hupd0] using h1)
        exact ReadCM3.Accepts.decPos rfl (by simp) (by simpa [hupd2] using h2)
  have hAddIff : ∀ (rem : Fin (d + 1)) (z : ℕ) (w : List Γ),
      R.Accepts (.addRem rem) ![0, 0, z] w ↔ R.Accepts .readLoop ![z + rem.val, 0, 0] w := by
    intro rem
    suffices ∀ (k : ℕ) (hk : k < d + 1) (z : ℕ) (w : List Γ),
        R.Accepts (.addRem ⟨k, hk⟩) ![0, 0, z] w ↔ R.Accepts .readLoop ![z + k, 0, 0] w from
      fun z w => this rem.val rem.isLt z w
    intro k
    induction k with
    | zero =>
      intro hk z w
      have hdec0 : decD ⟨0, hk⟩ = none := by
        change (if h : 0 < 0 then some (⟨0 - 1, by omega⟩ : Fin (d + 1)) else none) = none
        simp
      have hprog0 : R.prog (.addRem ⟨0, hk⟩) = .dec 2 .copyInc .readLoop := by
        dsimp only [R]; rw [hdec0]
      cases z with
      | zero =>
        constructor
        · intro h; cases h with
          | decZero hp _ h' => rw [hprog0] at hp; cases hp; exact h'
          | decPos hp hne _ => rw [hprog0] at hp; cases hp; exact absurd rfl hne
          | halt hp => rw [hprog0] at hp; cases hp
          | inc hp _ => rw [hprog0] at hp; cases hp
          | readLetter hp _ => rw [hprog0] at hp; cases hp
          | readEnd hp _ => rw [hprog0] at hp; cases hp
        · intro h; exact ReadCM3.Accepts.decZero hprog0 rfl h
      | succ z =>
        constructor
        · intro h; cases h with
          | decPos hp _ h1 =>
            rw [hprog0] at hp; cases hp
            rw [hupd2] at h1
            cases h1 with
            | inc hp2 h2 =>
              rw [hpci] at hp2; cases hp2
              rw [hupd0] at h2
              simpa [Nat.add_comm 1 z] using (hCopyIff 1 z w).mp h2
            | halt hp2 => rw [hpci] at hp2; cases hp2
            | decPos hp2 _ _ => rw [hpci] at hp2; cases hp2
            | decZero hp2 _ _ => rw [hpci] at hp2; cases hp2
            | readLetter hp2 _ => rw [hpci] at hp2; cases hp2
            | readEnd hp2 _ => rw [hpci] at hp2; cases hp2
          | decZero hp hz _ => rw [hprog0] at hp; cases hp; simp at hz
          | halt hp => rw [hprog0] at hp; cases hp
          | inc hp _ => rw [hprog0] at hp; cases hp
          | readLetter hp _ => rw [hprog0] at hp; cases hp
          | readEnd hp _ => rw [hprog0] at hp; cases hp
        · intro h
          have h1 := (hCopyIff 1 z w).mpr (by simpa [Nat.add_comm 1 z] using h)
          have h2 : R.Accepts .copyInc ![0, 0, z] w :=
            ReadCM3.Accepts.inc rfl (by simpa [hupd0] using h1)
          exact ReadCM3.Accepts.decPos hprog0 (by simp) (by simpa [hupd2] using h2)
    | succ k ih =>
      intro hk z w
      have hdeck : decD ⟨k + 1, hk⟩ = some ⟨k, by omega⟩ := by
        change (if h : 0 < k + 1 then some (⟨k + 1 - 1, by omega⟩ : Fin (d + 1)) else none) =
          some (⟨k, by omega⟩ : Fin (d + 1))
        simp
      have hprogk : R.prog (.addRem ⟨k + 1, hk⟩) = .inc 2 (.addRem ⟨k, by omega⟩) := by
        simp [R, hdeck]
      constructor
      · intro h; cases h with
        | inc hp h1 =>
          rw [hprogk] at hp; cases hp
          rw [hupd2] at h1
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using (ih (by omega) (z + 1) w).mp h1
        | halt hp => rw [hprogk] at hp; cases hp
        | decPos hp _ _ => rw [hprogk] at hp; cases hp
        | decZero hp _ _ => rw [hprogk] at hp; cases hp
        | readLetter hp _ => rw [hprogk] at hp; cases hp
        | readEnd hp _ => rw [hprogk] at hp; cases hp
      · intro h
        have h1 :=
          (ih (by omega) (z + 1) w).mpr (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h)
        exact ReadCM3.Accepts.inc hprogk (by simpa [hupd2] using h1)
  have hMulIncIff : ∀ (a : Γ) (j : Fin (d + 1)) (x z : ℕ) (w : List Γ),
      R.Accepts (.mulInc a j) ![x, 0, z] w ↔
        R.Accepts (.mulLoop a) ![x, 0, z + (d + 1 - j.val)] w := by
    intro a
    suffices ∀ (rem j : ℕ) (hj : j < d + 1), d + 1 - j = rem → ∀ (x z : ℕ) (w : List Γ),
        R.Accepts (.mulInc a ⟨j, hj⟩) ![x, 0, z] w ↔
          R.Accepts (.mulLoop a) ![x, 0, z + rem] w from
      fun j x z w => this (d + 1 - j.val) j.val j.isLt rfl x z w
    intro rem
    induction rem with
    | zero => intro j hj h; omega
    | succ rem ih =>
      intro j hj hrem x z w
      by_cases hlt : j + 1 < d + 1
      · have hinc : incD ⟨j, hj⟩ = some ⟨j + 1, hlt⟩ := by
          change (if h : j + 1 < d + 1 then some (⟨j + 1, h⟩ : Fin (d + 1)) else none) =
            some (⟨j + 1, hlt⟩ : Fin (d + 1))
          simp [hlt]
        have hprog : R.prog (.mulInc a ⟨j, hj⟩) = .inc 2 (.mulInc a ⟨j + 1, hlt⟩) := by
          simp [R, hinc]
        constructor
        · intro h; cases h with
          | inc hp h1 =>
            rw [hprog] at hp; cases hp
            rw [hupd2] at h1
            simpa [Nat.add_assoc, Nat.add_comm 1 rem] using
              (ih (j + 1) hlt (by omega) x (z + 1) w).mp h1
          | halt hp => rw [hprog] at hp; cases hp
          | decPos hp _ _ => rw [hprog] at hp; cases hp
          | decZero hp _ _ => rw [hprog] at hp; cases hp
          | readLetter hp _ => rw [hprog] at hp; cases hp
          | readEnd hp _ => rw [hprog] at hp; cases hp
        · intro h
          have h1 := (ih (j + 1) hlt (by omega) x (z + 1) w).mpr
            (by simpa [Nat.add_assoc, Nat.add_comm 1 rem] using h)
          exact ReadCM3.Accepts.inc hprog (by simpa [hupd2] using h1)
      · have hrem0 : rem = 0 := by omega
        subst hrem0
        have hinc : incD ⟨j, hj⟩ = none := by
          change (if h : j + 1 < d + 1 then some (⟨j + 1, h⟩ : Fin (d + 1)) else none) = none
          simp [hlt]
        have hprog : R.prog (.mulInc a ⟨j, hj⟩) = .inc 2 (.mulLoop a) := by simp [R, hinc]
        constructor
        · intro h; cases h with
          | inc hp h1 => rw [hprog] at hp; cases hp; simpa [hupd2] using h1
          | halt hp => rw [hprog] at hp; cases hp
          | decPos hp _ _ => rw [hprog] at hp; cases hp
          | decZero hp _ _ => rw [hprog] at hp; cases hp
          | readLetter hp _ => rw [hprog] at hp; cases hp
          | readEnd hp _ => rw [hprog] at hp; cases hp
        · intro h; exact ReadCM3.Accepts.inc hprog (by simpa [hupd2] using h)
  have hMulLoopIff : ∀ (a : Γ) (x z : ℕ) (w : List Γ),
      R.Accepts (.mulLoop a) ![x, 0, z] w ↔
        R.Accepts .readLoop ![z + (d + 1) * x + (code a).val + 1, 0, 0] w := by
    intro a x
    induction x with
    | zero =>
      intro z w
      have hadd := hAddIff ⟨(code a).val + 1, Nat.succ_lt_succ (code a).isLt⟩ z w
      have hpm : R.prog (.mulLoop a) =
          .dec 0 (.mulInc a ⟨0, Nat.succ_pos d⟩)
            (.addRem ⟨(code a).val + 1, Nat.succ_lt_succ (code a).isLt⟩) := rfl
      constructor
      · intro h; cases h with
        | decZero hp _ h1 => rw [hpm] at hp; cases hp; simpa [Nat.add_assoc] using hadd.mp h1
        | decPos hp hne _ => rw [hpm] at hp; cases hp; exact absurd rfl hne
        | halt hp => rw [hpm] at hp; cases hp
        | inc hp _ => rw [hpm] at hp; cases hp
        | readLetter hp _ => rw [hpm] at hp; cases hp
        | readEnd hp _ => rw [hpm] at hp; cases hp
      · intro h
        exact ReadCM3.Accepts.decZero rfl rfl (hadd.mpr (by simpa [Nat.add_assoc] using h))
    | succ x ih =>
      intro z w
      have hmi := hMulIncIff a ⟨0, Nat.succ_pos d⟩ x z w
      have hstep := ih (z + (d + 1)) w
      have heq : z + (d + 1) + (d + 1) * x + (code a).val + 1 =
          z + (d + 1) * (x + 1) + (code a).val + 1 := by ring
      have hpm : R.prog (.mulLoop a) =
          .dec 0 (.mulInc a ⟨0, Nat.succ_pos d⟩)
            (.addRem ⟨(code a).val + 1, Nat.succ_lt_succ (code a).isLt⟩) := rfl
      constructor
      · intro h; cases h with
        | decPos hp _ h1 =>
          rw [hpm] at hp; cases hp
          rw [hupd0] at h1
          have h2 : R.Accepts (.mulLoop a) ![x, 0, z + (d + 1)] w := by simpa using hmi.mp h1
          simpa [heq] using hstep.mp h2
        | decZero hp hz _ => rw [hpm] at hp; cases hp; simp at hz
        | halt hp => rw [hpm] at hp; cases hp
        | inc hp _ => rw [hpm] at hp; cases hp
        | readLetter hp _ => rw [hpm] at hp; cases hp
        | readEnd hp _ => rw [hpm] at hp; cases hp
      · intro h
        have h1 := hstep.mpr (by simpa [heq] using h)
        have h2 := hmi.mpr (by simpa using h1)
        exact ReadCM3.Accepts.decPos rfl (by simp) (by simpa [hupd0] using h2)
  have hReadIff : ∀ (w : List Γ) (acc : ℕ),
      R.Accepts .readLoop ![acc, 0, 0] w ↔ M.Halts (encWordFold d code acc w) := by
    intro w
    have hpr : R.prog .readLoop = .read (fun a => .mulLoop a) (.sim M.init) := rfl
    induction w with
    | nil =>
      intro acc
      constructor
      · intro h; cases h with
        | readEnd hp h1 =>
          rw [hpr] at hp; cases hp
          exact (M.halts_iff _).mpr ((hSimIff M.init _ []).mp h1).2
        | halt hp => rw [hpr] at hp; cases hp
        | inc hp _ => rw [hpr] at hp; cases hp
        | decPos hp _ _ => rw [hpr] at hp; cases hp
        | decZero hp _ _ => rw [hpr] at hp; cases hp
      · intro h
        exact ReadCM3.Accepts.readEnd rfl ((hSimIff M.init _ []).mpr ⟨rfl, (M.halts_iff _).mp h⟩)
    | cons a w ih =>
      intro acc
      constructor
      · intro h; cases h with
        | readLetter hp h1 =>
          rw [hpr] at hp; cases hp
          have h2 := (hMulLoopIff a acc 0 w).mp h1
          simpa [encWordFold] using
            (ih ((d + 1) * acc + (code a).val + 1)).mp (by simpa using h2)
        | readEnd hp h1 =>
          rw [hpr] at hp; cases hp
          have hnil := ((hSimIff M.init _ (a :: w)).mp h1).1
          simp at hnil
        | inc hp _ => rw [hpr] at hp; cases hp
        | decPos hp _ _ => rw [hpr] at hp; cases hp
        | decZero hp _ _ => rw [hpr] at hp; cases hp
      · intro h
        have h1 := (ih ((d + 1) * acc + (code a).val + 1)).mpr h
        have h2 := (hMulLoopIff a acc 0 w).mpr (by simpa using h1)
        exact ReadCM3.Accepts.readLetter rfl h2
  have : Finite (ReaderState Γ (Fin nQ) d) := finite_readerState d
  obtain ⟨m, α, T₁, T₂, hT₁, hT₂, hL1R⟩ := exists_l1r_of_readCM3 R
  refine ⟨m, α, T₁, T₂, hT₁, hT₂, fun w => ?_⟩
  rw [← hL1R w]
  change w ∈ L ↔ R.Accepts .readLoop ![0, 0, 0] w
  rw [hReadIff w 0, ← hM]
  constructor
  · intro hw; exact ⟨w, rfl, hw⟩
  · rintro ⟨w', heq, hw'⟩
    have := encWordFold_injective d code heq
    rwa [← this]

end HartmanisHopcroftTheorem

section ReTransducerAndBinaryGPRM

/-- **Lemma `re-transducer`** (Section 3, Step V):
For distinct `a, b ∈ A` and every recursively enumerable `k`-ary relation `R ⊆ ({a, b}^*)^k`,
there exists a `(k + 2)`-ary rational transduction `T ⊆ ({a, b}^*)^{k + 2}` such that
`R w ↔ ∃ u v ∈ genLang a b, T (w_1, ..., w_k, u, v)`. -/
theorem exists_re_transducer {A : Type*} [Finite A] [Primcodable A] {a b : A} (hab : a ≠ b)
    {k : ℕ} {R : (Fin k → List A) → Prop}
    (hsub : ∀ w, R w → ∀ i, w i ∈ Subalphabet ({a, b} : Set A))
    (hRE : REPred R) :
    ∃ T : (Fin (k + 2) → List A) → Prop,
      RationalTransduction T ∧
      (∀ z, T z → ∀ j, z j ∈ Subalphabet ({a, b} : Set A)) ∧
      ∀ w : Fin k → List A,
        R w ↔ ∃ u ∈ genLang a b, ∃ v ∈ genLang a b,
          T (fun j =>
            if hj : j.val < k then w ⟨j.val, hj⟩ else if j.val = k then u else v) := by
  classical
  have := Fintype.ofFinite A
  -- Encode `k`-tuples over `{a, b}` as words over `Fin k × Bool` via projection morphisms `β i`.
  let β : Fin k → (Fin k × Bool) → List A := fun i p =>
    if p.1 = i then [if p.2 then a else b] else []
  let L : Language (Fin k × Bool) := { z | R (fun i => (z.map (β i)).flatten) }
  have hL_re : REPred (fun z : List (Fin k × Bool) => z ∈ L) := by
    have hf : Computable fun z : List (Fin k × Bool) =>
        fun i : Fin k => (z.map (β i)).flatten := by
      have hβ : ∀ i : Fin k,
          Primrec fun z : List (Fin k × Bool) => (z.map (β i)).flatten := by
        intro i
        have hstep : Primrec fun p : Fin k × Bool => β i p := Primrec.dom_finite _
        exact Primrec.list_flatten.comp
          (Primrec.list_map Primrec.id (hstep.comp Primrec.snd).to₂)
      exact (Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr hβ).swap).to_comp
    exact hRE.comp hf
  obtain ⟨m, α, T₁, T₂, hT₁, hT₂, hHH⟩ := exists_hartmanis_hopcroft L hL_re
  -- Morphism `γ : Fin 3 → List A` (`0 ↦ a`, `1 ↦ b`, `2 ↦ abab`) and 4-state DFA for `(0* 1* 2)*`.
  let γ : Fin 3 → List A := ![([a]), ([b]), ([a, b, a, b])]
  let regDFA : DFA (Fin 3) (Fin 4) :=
    { start := 0
      accept := {0}
      step := fun s x =>
        match s, x with
        | 0, 0 => 1
        | 0, 1 => 2
        | 0, 2 => 0
        | 1, 0 => 1
        | 1, 1 => 2
        | 1, 2 => 0
        | 2, 1 => 2
        | 2, 2 => 0
        | _, _ => 3 }
  have hReg : regDFA.accepts.IsRegular := ⟨Fin 4, inferInstance, regDFA, rfl⟩
  let S : List A → List (Fin 3) → Prop := fun u v => v ∈ regDFA.accepts ∧ u = (v.map γ).flatten
  have hS_rat : IsRationalRel S := IsRationalRel.invMorphismInterRegular γ hReg
  let blk : List (ℕ × ℕ) → List (Fin 3) := fun ps =>
    (ps.map fun p => List.replicate p.1 0 ++ List.replicate p.2 1 ++ [2]).flatten
  have hdead3 : ∀ l : List (Fin 3), regDFA.evalFrom 3 l = 3 := by
    intro l; induction l with
    | nil => rfl
    | cons x t ih =>
      rw [DFA.evalFrom_cons]
      have : regDFA.step 3 x = 3 := by fin_cases x <;> rfl
      rw [this, ih]
  have hReg_mut : ∀ (n : ℕ) (l : List (Fin 3)), l.length ≤ n →
      (regDFA.evalFrom 0 l = 0 ↔ ∃ ps : List (ℕ × ℕ), l = blk ps) ∧
      (regDFA.evalFrom 1 l = 0 ↔
        ∃ (r s : ℕ) (ps : List (ℕ × ℕ)),
          l = List.replicate r 0 ++ List.replicate s 1 ++ [2] ++ blk ps) ∧
      (regDFA.evalFrom 2 l = 0 ↔
        ∃ (s : ℕ) (ps : List (ℕ × ℕ)), l = List.replicate s 1 ++ [2] ++ blk ps) := by
    intro n
    induction n with
    | zero =>
      intro l hl
      have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      refine ⟨⟨fun _ => ⟨[], rfl⟩, fun _ => rfl⟩, ?_, ?_⟩
      · constructor
        · intro h; simp [DFA.evalFrom_nil] at h
        · rintro ⟨r, s, ps, h⟩; have := congrArg List.length h; simp at this
      · constructor
        · intro h; simp [DFA.evalFrom_nil] at h
        · rintro ⟨s, ps, h⟩; have := congrArg List.length h; simp at this
    | succ n ih =>
      intro l hl
      cases l with
      | nil =>
        refine ⟨⟨fun _ => ⟨[], rfl⟩, fun _ => rfl⟩, ?_, ?_⟩
        · constructor
          · intro h; simp [DFA.evalFrom_nil] at h
          · rintro ⟨r, s, ps, h⟩; have := congrArg List.length h; simp at this
        · constructor
          · intro h; simp [DFA.evalFrom_nil] at h
          · rintro ⟨s, ps, h⟩; have := congrArg List.length h; simp at this
      | cons x t =>
        have ht : t.length ≤ n := by simp at hl; omega
        have ⟨ih0, ih1, ih2⟩ := ih t ht
        refine ⟨?_, ?_, ?_⟩
        · rw [DFA.evalFrom_cons]
          fin_cases x <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
          · rw [show regDFA.step 0 0 = 1 from rfl, ih1]
            constructor
            · rintro ⟨r, s, ps, rfl⟩
              exact ⟨(r + 1, s) :: ps, by simp [blk, List.replicate_succ, List.append_assoc]⟩
            · rintro ⟨ps, h⟩
              cases ps with
              | nil => simp [blk] at h
              | cons p ps' =>
                rcases p with ⟨r, s⟩
                cases r with
                | zero =>
                  cases s with
                  | zero => simp [blk] at h
                  | succ s' => simp [blk, List.replicate_succ] at h
                | succ r' =>
                  simp only [blk, List.map_cons, List.flatten_cons, List.replicate_succ,
                    List.cons_append, List.append_assoc, List.cons.injEq] at h
                  exact ⟨r', s, ps', by simpa [blk, List.append_assoc] using h.2⟩
          · rw [show regDFA.step 0 1 = 2 from rfl, ih2]
            constructor
            · rintro ⟨s, ps, rfl⟩
              exact ⟨(0, s + 1) :: ps, by simp [blk, List.replicate_succ, List.append_assoc]⟩
            · rintro ⟨ps, h⟩
              cases ps with
              | nil => simp [blk] at h
              | cons p ps' =>
                rcases p with ⟨r, s⟩
                cases r with
                | zero =>
                  cases s with
                  | zero => simp [blk] at h
                  | succ s' =>
                    simp only [blk, List.map_cons, List.flatten_cons, List.replicate_zero,
                      List.nil_append, List.replicate_succ, List.cons_append, List.append_assoc,
                      List.cons.injEq] at h
                    exact ⟨s', ps', by simpa [blk, List.append_assoc] using h.2⟩
                | succ r' => simp [blk, List.replicate_succ] at h
          · rw [show regDFA.step 0 2 = 0 from rfl, ih0]
            constructor
            · rintro ⟨ps, rfl⟩
              exact ⟨(0, 0) :: ps, by simp [blk]⟩
            · rintro ⟨ps, h⟩
              cases ps with
              | nil => simp [blk] at h
              | cons p ps' =>
                rcases p with ⟨r, s⟩
                cases r with
                | zero =>
                  cases s with
                  | zero =>
                    simp only [blk, List.map_cons, List.flatten_cons, List.replicate_zero,
                      List.nil_append, List.singleton_append, List.cons.injEq] at h
                    exact ⟨ps', h.2⟩
                  | succ s' => simp [blk, List.replicate_succ] at h
                | succ r' => simp [blk, List.replicate_succ] at h
        · rw [DFA.evalFrom_cons]
          fin_cases x <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
          · rw [show regDFA.step 1 0 = 1 from rfl, ih1]
            constructor
            · rintro ⟨r, s, ps, rfl⟩
              exact ⟨r + 1, s, ps, by simp [List.replicate_succ]⟩
            · rintro ⟨r, s, ps, h⟩
              cases r with
              | zero =>
                cases s with
                | zero => simp at h
                | succ s' => simp [List.replicate_succ] at h
              | succ r' =>
                simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
                exact ⟨r', s, ps, h.2⟩
          · rw [show regDFA.step 1 1 = 2 from rfl, ih2]
            constructor
            · rintro ⟨s, ps, rfl⟩
              exact ⟨0, s + 1, ps, by simp [List.replicate_succ]⟩
            · rintro ⟨r, s, ps, h⟩
              cases r with
              | zero =>
                cases s with
                | zero => simp at h
                | succ s' =>
                  simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
                    List.cons_append, List.cons.injEq] at h
                  exact ⟨s', ps, h.2⟩
              | succ r' => simp [List.replicate_succ] at h
          · rw [show regDFA.step 1 2 = 0 from rfl, ih0]
            constructor
            · rintro ⟨ps, rfl⟩
              exact ⟨0, 0, ps, by simp⟩
            · rintro ⟨r, s, ps, h⟩
              cases r with
              | zero =>
                cases s with
                | zero =>
                  simp only [List.replicate_zero, List.nil_append, List.singleton_append,
                    List.cons.injEq] at h
                  exact ⟨ps, h.2⟩
                | succ s' => simp [List.replicate_succ] at h
              | succ r' => simp [List.replicate_succ] at h
        · rw [DFA.evalFrom_cons]
          fin_cases x <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
          · rw [show regDFA.step 2 0 = 3 from rfl, hdead3]
            constructor
            · intro h; simp at h
            · rintro ⟨s, ps, h⟩
              cases s with
              | zero => simp at h
              | succ s' => simp [List.replicate_succ] at h
          · rw [show regDFA.step 2 1 = 2 from rfl, ih2]
            constructor
            · rintro ⟨s, ps, rfl⟩
              exact ⟨s + 1, ps, by simp [List.replicate_succ]⟩
            · rintro ⟨s, ps, h⟩
              cases s with
              | zero => simp at h
              | succ s' =>
                simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
                exact ⟨s', ps, h.2⟩
          · rw [show regDFA.step 2 2 = 0 from rfl, ih0]
            constructor
            · rintro ⟨ps, rfl⟩
              exact ⟨0, ps, by simp⟩
            · rintro ⟨s, ps, h⟩
              cases s with
              | zero =>
                simp only [List.replicate_zero, List.nil_append, List.singleton_append,
                  List.cons.injEq] at h
                exact ⟨ps, h.2⟩
              | succ s' => simp [List.replicate_succ] at h
  have hReg_iff : ∀ v : List (Fin 3), v ∈ regDFA.accepts ↔ ∃ ps : List (ℕ × ℕ), v = blk ps :=
    fun v => (hReg_mut v.length v le_rfl).1
  -- Characterize `genLangSep 0 1 2` via `regDFA` and `γ⁻¹(genLang a b)`.
  have hblk_γ : ∀ ps : List (ℕ × ℕ),
      ((blk ps).map γ).flatten ∈ genLang a b ↔ ∀ p ∈ ps, p.1 = p.2 := by
    intro ps
    induction ps with
    | nil =>
      simp only [blk, List.map_nil, List.flatten_nil, List.not_mem_nil, false_implies, forall_const,
        iff_true]
      exact (mem_genLang_iff a b []).mpr ⟨[], rfl⟩
    | cons p ps' ih =>
      rcases p with ⟨r, s⟩
      have hmap : ((blk ((r, s) :: ps')).map γ).flatten =
          List.replicate r a ++ List.replicate s b ++
            (a :: b :: a :: b :: ((blk ps').map γ).flatten) := by
        simp [blk, γ, List.append_assoc]
      rw [hmap]
      have hblock :
          List.replicate r a ++ List.replicate s b ++
              (a :: b :: a :: b :: ((blk ps').map γ).flatten) ∈ genLang a b ↔
            r = s ∧ ((blk ps').map γ).flatten ∈ genLang a b := by
        cases r with
        | zero =>
          cases s with
          | zero =>
            simp only [List.replicate_zero, List.nil_append, true_and]
            rw [mem_genLang_cons_ab_iff hab, mem_genLang_cons_ab_iff hab]
          | succ s' =>
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
              Nat.zero_ne_add_one, false_and, iff_false]
            exact not_mem_genLang_cons_b hab _
        | succ r' =>
          cases s with
          | zero =>
            have hrew : List.replicate (r' + 1) a ++ List.replicate 0 b ++
                  (a :: b :: a :: b :: ((blk ps').map γ).flatten) =
                List.replicate (r' + 2) a ++ List.replicate 1 b ++
                  (a :: b :: ((blk ps').map γ).flatten) := by
              rw [List.replicate_zero, List.append_nil, List.replicate_one,
                show r' + 2 = (r' + 1) + 1 from rfl, List.replicate_succ' (n := r' + 1)]
              simp only [List.append_assoc, List.cons_append, List.nil_append]
            rw [hrew, mem_genLang_append_ab_iff hab (by omega) (by omega) (Or.inr ⟨_, rfl⟩)]
            simp
          | succ s' =>
            rw [mem_genLang_append_ab_iff hab (by omega) (by omega) (Or.inr ⟨_, rfl⟩),
              mem_genLang_cons_ab_iff hab, mem_genLang_cons_ab_iff hab]
      rw [hblock, ih]
      simp
  have hGS_iff : ∀ v : List (Fin 3),
      v ∈ genLangSep 0 1 2 ↔ v ∈ regDFA.accepts ∧ (v.map γ).flatten ∈ genLang a b := by
    intro v
    constructor
    · intro hv
      obtain ⟨ns, rfl⟩ := (mem_genLangSep_iff 0 1 2 v).mp hv
      let ps := ns.map fun n => (n, n)
      have heq : (ns.map fun n =>
            List.replicate n (0 : Fin 3) ++ List.replicate n 1 ++ [2]).flatten =
          blk ps := by simp [blk, ps, List.map_map, Function.comp_def]
      rw [heq]
      refine ⟨(hReg_iff _).mpr ⟨ps, rfl⟩, (hblk_γ ps).mpr ?_⟩
      intro p hp
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp hp; rfl
    · rintro ⟨hreg, hgen⟩
      obtain ⟨ps, rfl⟩ := (hReg_iff v).mp hreg
      have heq_p := (hblk_γ ps).mp hgen
      refine (mem_genLangSep_iff 0 1 2 _).mpr ⟨ps.map Prod.fst, ?_⟩
      simp only [blk, List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      rw [heq_p p hp]
  -- Compose `T₁ ∘ S` and `T₂ ∘ S`, then synchronize with `f i c = ((α c).map (β i)).flatten`.
  let U₁ : List A → List (Fin m) → Prop := transductionComp T₁ S
  let U₂ : List A → List (Fin m) → Prop := transductionComp T₂ S
  have hU₁ : IsRationalRel U₁ := IsRationalRel.comp hT₁ hS_rat
  have hU₂ : IsRationalRel U₂ := IsRationalRel.comp hT₂ hS_rat
  let f : Fin k → Fin m → List A := fun i c => ((α c).map (β i)).flatten
  let T : (Fin (k + 2) → List A) → Prop := fun w =>
    ∃ ρ : List (Fin m),
      U₁ (w ⟨k, by omega⟩) ρ ∧ U₂ (w ⟨k + 1, by omega⟩) ρ ∧
      ∀ i : Fin k, w i.castSucc.castSucc = (ρ.map (f i)).flatten
  have hT_rat : RationalTransduction T := rationalTransduction_combine_pair hU₁ hU₂ f
  have hmap_f : ∀ (ρ : List (Fin m)) (i : Fin k),
      (ρ.map (f i)).flatten = (((ρ.map α).flatten).map (β i)).flatten := by
    intro ρ i
    induction ρ with
    | nil => rfl
    | cons c ρ' ih =>
      simp [f, ih]
  have hβ_sub : ∀ (i : Fin k) (p : Fin k × Bool), β i p ∈ Subalphabet ({a, b} : Set A) := by
    intro i p
    rw [mem_subalphabet_iff]
    intro x hx
    dsimp only [β] at hx
    by_cases hp : p.1 = i
    · rw [ite_eq_left_iff.mpr (fun h => absurd hp h)] at hx
      simp only [List.mem_singleton] at hx
      subst hx
      cases p.2 <;> simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hp)] at hx
      simp at hx
  have hγ_sub : ∀ c : Fin 3, γ c ∈ Subalphabet ({a, b} : Set A) := by
    intro c
    rw [mem_subalphabet_iff]
    intro x hx
    match c with
    | ⟨0, _⟩ =>
      have hx' : x = a := by simpa [γ] using hx
      exact Or.inl hx'
    | ⟨1, _⟩ =>
      have hx' : x = b := by simpa [γ] using hx
      exact Or.inr hx'
    | ⟨2, _⟩ =>
      have hx' : x = a ∨ x = b ∨ x = a ∨ x = b := by simpa [γ] using hx
      rcases hx' with rfl | rfl | rfl | rfl <;> simp
  have hflat_sub : ∀ {B : Type} (l : List B) (g : B → List A),
      (∀ y, g y ∈ Subalphabet ({a, b} : Set A)) →
      (l.map g).flatten ∈ Subalphabet ({a, b} : Set A) := by
    intro B l g hg
    induction l with
    | nil => simp [mem_subalphabet_iff]
    | cons y rest ih =>
      simp only [List.map_cons, List.flatten_cons]
      exact append_mem_subalphabet.mpr ⟨hg y, ih⟩
  have hT_sub : ∀ z, T z → ∀ j, z j ∈ Subalphabet ({a, b} : Set A) := by
    rintro z ⟨ρ, hU1, hU2, hf⟩ j
    obtain ⟨v₁, ⟨_, hu₁⟩, _⟩ := (transductionComp_iff T₁ S _ _).mp hU1
    obtain ⟨v₂, ⟨_, hu₂⟩, _⟩ := (transductionComp_iff T₂ S _ _).mp hU2
    by_cases hj : j.val < k
    · have hj_eq : j = (⟨j.val, hj⟩ : Fin k).castSucc.castSucc := Fin.ext rfl
      rw [hj_eq, hf ⟨j.val, hj⟩, hmap_f]
      exact hflat_sub _ (β ⟨j.val, hj⟩) (hβ_sub ⟨j.val, hj⟩)
    · by_cases hjk : j.val = k
      · have hj_eq : j = ⟨k, by omega⟩ := Fin.ext hjk
        rw [hj_eq, hu₁]
        exact hflat_sub v₁ γ hγ_sub
      · have hjlt : j.val < k + 2 := j.isLt
        have hj_eq : j = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hj_eq, hu₂]
        exact hflat_sub v₂ γ hγ_sub
  refine ⟨T, hT_rat, hT_sub, fun w => ?_⟩
  let pack : List A → List A → Fin (k + 2) → List A := fun u₁ u₂ j =>
    if hj : j.val < k then w ⟨j.val, hj⟩ else if j.val = k then u₁ else u₂
  have hpack_k : ∀ u₁ u₂, pack u₁ u₂ ⟨k, by omega⟩ = u₁ := fun _ _ => by simp [pack]
  have hpack_k1 : ∀ u₁ u₂, pack u₁ u₂ ⟨k + 1, by omega⟩ = u₂ := fun _ _ => by
    simp [pack, show ¬ k + 1 < k by omega]
  have hpack_cast : ∀ u₁ u₂ (i : Fin k), pack u₁ u₂ i.castSucc.castSucc = w i := fun _ _ i => by
    simp [pack, i.isLt]
  constructor
  · intro hRw
    let z : List (Fin k × Bool) :=
      ((List.finRange k).map fun j => (w j).map fun x => (j, decide (x = a))).flatten
    have hproj_z : ∀ i : Fin k, (z.map (β i)).flatten = w i := by
      intro i
      have hseg : ∀ j : Fin k,
          (((w j).map fun x => (j, decide (x = a))).map (β i)).flatten =
            if j = i then w i else [] := by
        intro j
        by_cases hji : j = i
        · subst hji
          rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
          have hwi := hsub w hRw j
          clear hRw hsub
          suffices ∀ u : List A, u ∈ Subalphabet ({a, b} : Set A) →
              ((u.map fun x => (j, decide (x = a))).map (β j)).flatten = u from this (w j) hwi
          intro u
          induction u with
          | nil => intro _; rfl
          | cons x xs ih =>
            intro hu
            have hxab : x = a ∨ x = b := mem_subalphabet_iff.mp hu x List.mem_cons_self
            have hxs : xs ∈ Subalphabet ({a, b} : Set A) := by
              rw [mem_subalphabet_iff]
              exact fun y hy => mem_subalphabet_iff.mp hu y (List.mem_cons_of_mem x hy)
            simp only [List.map_cons, List.flatten_cons, β, ↓reduceIte]
            have hxb : (if decide (x = a) = true then a else b) = x := by
              rcases hxab with rfl | rfl
              · simp
              · simp [hab.symm]
            rw [hxb, List.singleton_append, ih hxs]
        · rw [ite_eq_right_iff.mpr fun h => absurd h hji]
          induction w j with
          | nil => rfl
          | cons x xs _ => simp [β, hji]
      have hgen : ∀ l : List (Fin k), l.Nodup →
          (((l.map fun j => (w j).map fun x => (j, decide (x = a))).flatten).map (β i)).flatten =
            if i ∈ l then w i else [] := by
        intro l hnd
        induction l with
        | nil => simp
        | cons j ls ih =>
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.flatten_cons, List.map_append, List.flatten_append,
            hseg j, ih hnd.2, List.mem_cons]
          by_cases hji : j = i
          · subst hji; simp [hnd.1]
          · simp [hji, Ne.symm hji]
      simpa [z] using hgen (List.finRange k) (List.nodup_finRange k)
    have hzL : z ∈ L := by
      change R (fun i => (z.map (β i)).flatten)
      simpa [hproj_z] using hRw
    obtain ⟨ρ, hT1ρ, hT2ρ, hz_eq⟩ := (hHH z).mp hzL
    obtain ⟨v₁, hv₁, hT1v⟩ := (mem_transductionApply_iff _ _ _).mp hT1ρ
    obtain ⟨v₂, hv₂, hT2v⟩ := (mem_transductionApply_iff _ _ _).mp hT2ρ
    obtain ⟨hreg1, hgen1⟩ := (hGS_iff v₁).mp hv₁
    obtain ⟨hreg2, hgen2⟩ := (hGS_iff v₂).mp hv₂
    refine ⟨(v₁.map γ).flatten, hgen1, (v₂.map γ).flatten, hgen2, ρ, ?_, ?_, ?_⟩
    · change U₁ (pack (v₁.map γ).flatten (v₂.map γ).flatten ⟨k, by omega⟩) ρ
      rw [hpack_k]; exact (transductionComp_iff T₁ S _ _).mpr ⟨v₁, ⟨hreg1, rfl⟩, hT1v⟩
    · change U₂ (pack (v₁.map γ).flatten (v₂.map γ).flatten ⟨k + 1, by omega⟩) ρ
      rw [hpack_k1]; exact (transductionComp_iff T₂ S _ _).mpr ⟨v₂, ⟨hreg2, rfl⟩, hT2v⟩
    · intro i
      change pack (v₁.map γ).flatten (v₂.map γ).flatten i.castSucc.castSucc = _
      rw [hpack_cast, hmap_f, ← hz_eq, hproj_z i]
  · rintro ⟨u₁, hu₁, u₂, hu₂, ρ, hU1, hU2, hf⟩
    change U₁ (pack u₁ u₂ ⟨k, by omega⟩) ρ at hU1
    change U₂ (pack u₁ u₂ ⟨k + 1, by omega⟩) ρ at hU2
    rw [hpack_k] at hU1
    rw [hpack_k1] at hU2
    obtain ⟨v₁, ⟨hreg1, rfl⟩, hT1v⟩ := (transductionComp_iff T₁ S _ _).mp hU1
    obtain ⟨v₂, ⟨hreg2, rfl⟩, hT2v⟩ := (transductionComp_iff T₂ S _ _).mp hU2
    have hv₁ : v₁ ∈ genLangSep 0 1 2 := (hGS_iff v₁).mpr ⟨hreg1, hu₁⟩
    have hv₂ : v₂ ∈ genLangSep 0 1 2 := (hGS_iff v₂).mpr ⟨hreg2, hu₂⟩
    have hzL : (ρ.map α).flatten ∈ L :=
      (hHH _).mpr ⟨ρ, (mem_transductionApply_iff _ _ _).mpr ⟨v₁, hv₁, hT1v⟩,
        (mem_transductionApply_iff _ _ _).mpr ⟨v₂, hv₂, hT2v⟩, rfl⟩
    have hw_eq : (fun i : Fin k => (((ρ.map α).flatten).map (β i)).flatten) = w := by
      funext i
      have hfi : pack (v₁.map γ).flatten (v₂.map γ).flatten i.castSucc.castSucc =
          (ρ.map (f i)).flatten := hf i
      rw [← hmap_f, ← hfi, hpack_cast]
    exact hw_eq ▸ hzL

/-- **Lemma `binaryGPRM`** (Section 3, Step V):
For a finite alphabet `A` with `|A| ≥ 3` and distinct `a, b ∈ A`, every `k`-ary recursively
enumerable relation `R ⊆ ({a, b}^*)^k` is `Σ₁`-definable over `basicConsts A` (and hence
over `A`). -/
theorem sigma1_re_binary {A : Type*} [Fintype A] [Primcodable A]
    (hcard : 3 ≤ Fintype.card A) {a b : A} (hab : a ≠ b)
    {k : ℕ} {R : (Fin k → List A) → Prop}
    (hsub : ∀ w, R w → ∀ i, w i ∈ Subalphabet ({a, b} : Set A))
    (hRE : REPred R) :
    SigmaDefinableWith (basicConsts A) 1 R := by
  classical
  obtain ⟨T, hT_rat, hT_sub, hT_iff⟩ := exists_re_transducer hab hsub hRE
  have hsep_ex : ∃ sep : A, sep ∉ ({a, b} : Set A) := by
    have hlt : ({a, b} : Finset A).card < Fintype.card A := by
      rw [Finset.card_pair hab]; omega
    obtain ⟨sep, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨sep, by simpa using hnot⟩
  have hT_def : SigmaDefinableWith (basicConsts A) 1 T :=
    sigma1_rational_transduction hcard ({a, b} : Set A) hsep_ex hT_sub hT_rat
  have hG_def : SigmaDefinableWith (basicConsts A) 1 (fun v : Fin 1 →
    List A => v 0 ∈ genLang a b) :=
    sigma1_genLang hcard hab
  have hBody : SigmaDefinableWith (basicConsts A) 1 (fun z : Fin (k + 2) → List A =>
      z ⟨k, by omega⟩ ∈ genLang a b ∧ z ⟨k + 1, by omega⟩ ∈ genLang a b ∧ T z) := by
    have h1 := hG_def.comp (k := k + 2) ![⟨k, by omega⟩]
    have h2 := hG_def.comp (k := k + 2) ![⟨k + 1, by omega⟩]
    exact (h1.and (h2.and hT_def)).of_iff fun z => by simp
  refine (hBody.exists_append (m := 2)).of_iff fun w => ?_
  rw [hT_iff w]
  have happ_eq : ∀ (uv : Fin 2 → List A),
      Fin.append w uv =
        (fun j : Fin (k + 2) =>
          if hj : j.val < k then w ⟨j.val, hj⟩ else if j.val = k then uv 0 else uv 1) := by
    intro uv
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro i; simp [Fin.append_left, i.isLt]
    · intro i
      fin_cases i
      · simp [Fin.append_right]
      · simp [Fin.append_right]
  constructor
  · rintro ⟨uv, hu, hv, hTz⟩
    have hu' : uv 0 ∈ genLang a b := by
      have : Fin.append w uv ⟨k, by omega⟩ = uv 0 := by rw [happ_eq]; simp
      rwa [this] at hu
    have hv' : uv 1 ∈ genLang a b := by
      have : Fin.append w uv ⟨k + 1, by omega⟩ = uv 1 := by rw [happ_eq]; simp
      rwa [this] at hv
    exact ⟨uv 0, hu', uv 1, hv', by rwa [← happ_eq uv]⟩
  · rintro ⟨u, hu, v, hv, hT⟩
    refine ⟨![u, v], ?_, ?_, ?_⟩
    · rw [happ_eq]; simpa using hu
    · rw [happ_eq]; simpa using hv
    · rw [happ_eq]; simpa using hT

end ReTransducerAndBinaryGPRM

end Papers.arxiv_2210_15642
