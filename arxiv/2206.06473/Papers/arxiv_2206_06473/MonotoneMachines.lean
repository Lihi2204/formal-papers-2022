module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven Neth, "A Dilemma for Solomonoff
   Prediction", arXiv:2206.06473, https://arxiv.org/abs/2206.06473, DOI:
   https://doi.org/10.1017/psa.2022.72. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.ComputableAnalysis.WordMachine
public import PaperLib.Computability.KolmogorovComplexity.PrefixCode
public import PaperLib.Computability.KolmogorovComplexity.PrefixMachine


/-!
# Monotone Turing Machines and Universal Monotone Machine

This module formalizes monotone Turing machines and universal monotone Turing machines on binary
strings `List Bool` from Section 2 of Sven Neth, *"A Dilemma for Solomonoff Prediction"*
(`arXiv:2206.06473v1`):

- **Prefix order on partial outputs and monotone machines**: defines `OptPrefix` on
  `Option (List Bool)`, join operations `longestWord` and `longestOpt`, and `IsMonotoneMachine`
  for computable step-indexed evaluators monotone in both computation time and input prefixes,
  with constant and empty benchmark machines (`constMonoMachine`, `emptyMonoMachine`).
- **Stage-conflict-trimmed evaluator and universal monotone machine**: constructs the primitive
  recursive conflict-trimmed evaluator `evalMonoStep` for Kleene partial-recursive codes
  `Nat.Partrec.Code`, proves that `evalMonoStep` simulates every monotone machine
  (`exists_code_evalMonoStep_sim`), and defines the universal monotone machine `univMonoStep`
  (`isUniversalMonotoneMachine_univMonoStep`).

## Main declarations

- `Papers.arxiv_2206_06473.OptPrefix`, `Papers.arxiv_2206_06473.longestWord`,
  `Papers.arxiv_2206_06473.longestOpt`, `Papers.arxiv_2206_06473.IsMonotoneMachine`,
  `Papers.arxiv_2206_06473.constMonoMachine`, `Papers.arxiv_2206_06473.emptyMonoMachine`:
  prefix-monotone partial output order and monotone Turing machines.
- `Papers.arxiv_2206_06473.evalMonoStep`,
  `Papers.arxiv_2206_06473.isMonotoneMachine_evalMonoStep`,
  `Papers.arxiv_2206_06473.exists_code_evalMonoStep_sim`,
  `Papers.arxiv_2206_06473.univMonoStep`,
  `Papers.arxiv_2206_06473.IsUniversalMonotoneMachine`,
  `Papers.arxiv_2206_06473.isUniversalMonotoneMachine_univMonoStep`:
  effective enumeration and universal monotone Turing machine.

## Source correspondence

- `solomonoff-dilemma-final.tex` (`arXiv:2206.06473v1`):
  - Section 2 (`solomonoff-dilemma-final.tex:90-91`): monotone Universal Turing machines
    `IsMonotoneMachine`, `IsUniversalMonotoneMachine`, and `univMonoStep`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2206_06473

/-! ### 1. Prefix Order on Optional Outputs and Monotone Machines -/

section MonotoneMachines

/-- Prefix order on `Option (List Bool)` with `none` at the bottom (`none ≤ some y`) and
`some y₁ ≤ some y₂` iff `y₁ <+: y₂`. -/
@[expose] def OptPrefix (o₁ o₂ : Option (List Bool)) : Prop :=
  match o₁, o₂ with
  | none, _ => True
  | some _, none => False
  | some y₁, some y₂ => y₁ <+: y₂

/-- Definitional unfolding of `OptPrefix`. -/
theorem optPrefix_def (o₁ o₂ : Option (List Bool)) :
    OptPrefix o₁ o₂ = match o₁, o₂ with
      | none, _ => True | some _, none => False | some y₁, some y₂ => y₁ <+: y₂ := rfl

@[simp, grind .] theorem optPrefix_none_left (o : Option (List Bool)) : OptPrefix none o := trivial
@[simp, grind =] theorem optPrefix_some_none (y : List Bool) : OptPrefix (some y) none ↔ False :=
  Iff.rfl
@[simp, grind =] theorem optPrefix_some_some (y₁ y₂ : List Bool) :
    OptPrefix (some y₁) (some y₂) ↔ y₁ <+: y₂ := Iff.rfl

instance instDecidableRelOptPrefix : DecidableRel OptPrefix := fun o₁ o₂ ↦
  match o₁, o₂ with
  | none, _ => isTrue trivial
  | some _, none => isFalse id
  | some y₁, some y₂ => inferInstanceAs (Decidable (y₁ <+: y₂))

theorem optPrefix_refl (o : Option (List Bool)) : OptPrefix o o := by
  cases o with | none => trivial | some y => exact List.prefix_refl y

theorem optPrefix_trans {o₁ o₂ o₃ : Option (List Bool)}
    (h₁ : OptPrefix o₁ o₂) (h₂ : OptPrefix o₂ o₃) : OptPrefix o₁ o₃ := by
  rcases o₁ with _ | y₁
  · trivial
  · rcases o₂ with _ | y₂
    · exact False.elim h₁
    · rcases o₃ with _ | y₃
      · exact False.elim h₂
      · exact h₁.trans h₂

theorem optPrefix_antisymm {o₁ o₂ : Option (List Bool)}
    (h₁ : OptPrefix o₁ o₂) (h₂ : OptPrefix o₂ o₁) : o₁ = o₂ := by
  rcases o₁ with _ | y₁ <;> rcases o₂ with _ | y₂
  · rfl
  · exact False.elim h₂
  · exact False.elim h₁
  · exact congrArg some (h₁.eq_of_length (le_antisymm h₁.length_le h₂.length_le))

theorem optPrefix_some_iff (b : List Bool) (o : Option (List Bool)) :
    OptPrefix (some b) o ↔ ∃ y : List Bool, o = some y ∧ b <+: y := by cases o <;> simp

theorem optPrefix_or_of_le {o₁ o₂ o : Option (List Bool)}
    (h₁ : OptPrefix o₁ o) (h₂ : OptPrefix o₂ o) : OptPrefix o₁ o₂ ∨ OptPrefix o₂ o₁ := by
  rcases o₁ with _ | y₁
  · exact Or.inl trivial
  · rcases o₂ with _ | y₂
    · exact Or.inr trivial
    · rcases o with _ | y
      · exact False.elim h₁
      · exact List.prefix_or_prefix_of_prefix h₁ h₂

/-- The longer of two binary words `w₁` and `w₂` (preferring `w₂` on ties). -/
@[expose] def longestWord (w₁ w₂ : List Bool) : List Bool :=
  if w₁.length ≤ w₂.length then w₂ else w₁

/-- Definitional unfolding of `longestWord`. -/
theorem longestWord_def (w₁ w₂ : List Bool) :
    longestWord w₁ w₂ = if w₁.length ≤ w₂.length then w₂ else w₁ := rfl

theorem longestWord_of_prefix_or {w₁ w₂ : List Bool} (h : w₁ <+: w₂ ∨ w₂ <+: w₁) :
    w₁ <+: longestWord w₁ w₂ ∧ w₂ <+: longestWord w₁ w₂ ∧
      (longestWord w₁ w₂ = w₁ ∨ longestWord w₁ w₂ = w₂) := by
  dsimp only [longestWord]; split_ifs with hlen
  · rcases h with h12 | h21
    · exact ⟨h12, List.prefix_refl w₂, Or.inr rfl⟩
    · exact ⟨h21.eq_of_length (le_antisymm h21.length_le hlen) ▸ List.prefix_refl w₁,
        List.prefix_refl w₂, Or.inr rfl⟩
  · exact ⟨List.prefix_refl w₁, h.resolve_left (fun h12 ↦ hlen h12.length_le), Or.inl rfl⟩

/-- Join of two optional words under `OptPrefix`, selecting the longer word when both are
present. -/
@[expose] def longestOpt (o₁ o₂ : Option (List Bool)) : Option (List Bool) :=
  match o₁, o₂ with
  | none, o => o
  | o, none => o
  | some w₁, some w₂ => some (longestWord w₁ w₂)

/-- Definitional unfolding of `longestOpt`. -/
theorem longestOpt_def (o₁ o₂ : Option (List Bool)) :
    longestOpt o₁ o₂ = match o₁, o₂ with
      | none, o => o | o, none => o | some w₁, some w₂ => some (longestWord w₁ w₂) := rfl

@[simp, grind =] theorem longestOpt_none_left (o : Option (List Bool)) :
    longestOpt none o = o := rfl
@[simp, grind =] theorem longestOpt_none_right (o : Option (List Bool)) :
    longestOpt o none = o := by
  cases o <;> rfl
@[simp, grind =] theorem longestOpt_some_some (w₁ w₂ : List Bool) :
    longestOpt (some w₁) (some w₂) = some (longestWord w₁ w₂) := rfl

theorem longestOpt_of_optPrefix_or {o₁ o₂ : Option (List Bool)}
    (h : OptPrefix o₁ o₂ ∨ OptPrefix o₂ o₁) :
    OptPrefix o₁ (longestOpt o₁ o₂) ∧ OptPrefix o₂ (longestOpt o₁ o₂) ∧
      (longestOpt o₁ o₂ = o₁ ∨ longestOpt o₁ o₂ = o₂) := by
  rcases o₁ with _ | w₁
  · exact ⟨trivial, optPrefix_refl o₂, Or.inr rfl⟩
  · rcases o₂ with _ | w₂
    · exact ⟨optPrefix_refl (some w₁), trivial, Or.inl rfl⟩
    · obtain ⟨h1, h2, hor⟩ := longestWord_of_prefix_or h
      exact ⟨h1, h2, hor.imp (congrArg some) (congrArg some)⟩

theorem longestOpt_le_of_le {o₁ o₂ o : Option (List Bool)}
    (h₁ : OptPrefix o₁ o) (h₂ : OptPrefix o₂ o) : OptPrefix (longestOpt o₁ o₂) o := by
  rcases (longestOpt_of_optPrefix_or (optPrefix_or_of_le h₁ h₂)).2.2 with heq | heq <;>
    rw [heq] <;> assumption

/-- A **monotone Turing machine** modeled as a computable step-indexed partial-output map
`M : List Bool → ℕ → Option (List Bool)` that is monotone in computation time `t` and in input
prefixes `ρ₁ <+: ρ₂`. -/
@[expose] def IsMonotoneMachine (M : List Bool → ℕ → Option (List Bool)) : Prop :=
  Computable₂ M ∧
    (∀ (ρ : List Bool) (t : ℕ), OptPrefix (M ρ t) (M ρ (t + 1))) ∧
    (∀ (ρ₁ ρ₂ : List Bool) (t : ℕ), ρ₁ <+: ρ₂ → OptPrefix (M ρ₁ t) (M ρ₂ t))

/-- Definitional unfolding of `IsMonotoneMachine`. -/
theorem isMonotoneMachine_def (M : List Bool → ℕ → Option (List Bool)) :
    IsMonotoneMachine M = (Computable₂ M ∧
      (∀ (ρ : List Bool) (t : ℕ), OptPrefix (M ρ t) (M ρ (t + 1))) ∧
      (∀ (ρ₁ ρ₂ : List Bool) (t : ℕ), ρ₁ <+: ρ₂ → OptPrefix (M ρ₁ t) (M ρ₂ t))) := rfl

/-- Logical equivalence unfolding `IsMonotoneMachine`. -/
@[simp, grind =]
theorem isMonotoneMachine_iff {M : List Bool → ℕ → Option (List Bool)} :
    IsMonotoneMachine M ↔ Computable₂ M ∧
      (∀ (ρ : List Bool) (t : ℕ), OptPrefix (M ρ t) (M ρ (t + 1))) ∧
      (∀ (ρ₁ ρ₂ : List Bool) (t : ℕ), ρ₁ <+: ρ₂ → OptPrefix (M ρ₁ t) (M ρ₂ t)) := Iff.rfl

theorem IsMonotoneMachine.computable₂ {M : List Bool → ℕ → Option (List Bool)}
    (hM : IsMonotoneMachine M) : Computable₂ M := hM.1
theorem IsMonotoneMachine.time_mono {M : List Bool → ℕ → Option (List Bool)}
    (hM : IsMonotoneMachine M) (ρ : List Bool) (t : ℕ) : OptPrefix (M ρ t) (M ρ (t + 1)) :=
  hM.2.1 ρ t
theorem IsMonotoneMachine.time_mono_le {M : List Bool → ℕ → Option (List Bool)}
    (hM : IsMonotoneMachine M) (ρ : List Bool) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    OptPrefix (M ρ t₁) (M ρ t₂) := by
  induction t₂, ht using Nat.le_induction with
  | base => exact optPrefix_refl _
  | succ k _ ih => exact optPrefix_trans ih (hM.time_mono ρ k)
theorem IsMonotoneMachine.prefix_mono {M : List Bool → ℕ → Option (List Bool)}
    (hM : IsMonotoneMachine M) {ρ₁ ρ₂ : List Bool} (t : ℕ) (h : ρ₁ <+: ρ₂) :
    OptPrefix (M ρ₁ t) (M ρ₂ t) := hM.2.2 ρ₁ ρ₂ t h

/-- Constant-output monotone machine outputting `some x` on every program and step. -/
@[expose] def constMonoMachine (x : List Bool) : List Bool → ℕ → Option (List Bool) :=
  fun _ _ ↦ some x

@[simp]
theorem constMonoMachine_apply (x ρ : List Bool) (t : ℕ) :
    constMonoMachine x ρ t = some x := rfl

theorem isMonotoneMachine_constMonoMachine (x : List Bool) :
    IsMonotoneMachine (constMonoMachine x) :=
  ⟨(Computable.const (some x)).to₂, fun _ _ ↦ optPrefix_refl _, fun _ _ _ _ ↦ optPrefix_refl _⟩

/-- Nowhere-producing monotone machine outputting `none` on every program and step. -/
@[expose] def emptyMonoMachine : List Bool → ℕ → Option (List Bool) := fun _ _ ↦ none

@[simp]
theorem emptyMonoMachine_apply (ρ : List Bool) (t : ℕ) :
    emptyMonoMachine ρ t = none := rfl

theorem isMonotoneMachine_emptyMonoMachine : IsMonotoneMachine emptyMonoMachine :=
  ⟨(Computable.const none).to₂, fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

end MonotoneMachines

/-! ### 2. Stage-Conflict-Trimmed Evaluator and Universal Monotone Machine -/

section UniversalMonotoneMachine

open Encodable Denumerable Computable

/-- Stage time extracted from Cantor-paired stage `t`. -/
@[expose] def stageTime (t : ℕ) : ℕ := t.unpair.1
/-- Step bound extracted from Cantor-paired stage `t`. -/
@[expose] def stageSteps (t : ℕ) : ℕ := t.unpair.2.unpair.1
/-- Candidate input program extracted from Cantor-paired stage `t`. -/
@[expose] def stageInput (t : ℕ) : List Bool :=
  (decode (α := List Bool) t.unpair.2.unpair.2).getD []

private lemma stage_pair_encode (k s : ℕ) (ρ : List Bool) :
    stageTime (Nat.pair k (Nat.pair s (encode ρ))) = k ∧
      stageSteps (Nat.pair k (Nat.pair s (encode ρ))) = s ∧
      stageInput (Nat.pair k (Nat.pair s (encode ρ))) = ρ := by
  simp [stageTime, stageSteps, stageInput]

private lemma stageTime_le (t : ℕ) : stageTime t ≤ t := Nat.unpair_left_le t
private lemma primrec_stageTime : Primrec stageTime := Primrec.fst.comp Primrec.unpair
private lemma primrec_stageSteps : Primrec stageSteps :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
private lemma primrec_stageInput : Primrec stageInput :=
  Primrec.option_getD_default.comp
    (Primrec.decode.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))

/-- Raw stage evaluation of Kleene code `c` at paired stage `t`. -/
@[expose] def rawMonoStage (c : Nat.Partrec.Code) (t : ℕ) : Option (List Bool) :=
  (c.evaln (stageSteps t) (encode (stageInput t, stageTime t))).bind
    fun n ↦ (decode (α := Option (List Bool)) n).join

private lemma primrec_rawMonoStage :
    Primrec (fun a : Nat.Partrec.Code × ℕ ↦ rawMonoStage a.1 a.2) := by
  have hevaln : Primrec (fun a : Nat.Partrec.Code × ℕ ↦
      a.1.evaln (stageSteps a.2) (encode (stageInput a.2, stageTime a.2))) :=
    Nat.Partrec.Code.primrec_evaln.comp <|
      ((primrec_stageSteps.comp Primrec.snd).pair Primrec.fst).pair
        (Primrec.encode.comp
          ((primrec_stageInput.comp Primrec.snd).pair (primrec_stageTime.comp Primrec.snd)))
  have hdec : Primrec (fun n : ℕ ↦ (decode (α := Option (List Bool)) n).join) :=
    (Primrec.option_getD.comp Primrec.decode (Primrec.const none)).of_eq fun n ↦ by
      rcases decode (α := Option (List Bool)) n with _ | _ <;> rfl
  refine (Primrec.ite
    (Primrec.eq.comp (Primrec.option_isSome.comp hevaln) (Primrec.const true))
    (hdec.comp (Primrec.option_getD.comp hevaln (Primrec.const 0)))
    (Primrec.const none)).of_eq fun a ↦ ?_
  dsimp only [rawMonoStage]
  rcases a.1.evaln (stageSteps a.2) (encode (stageInput a.2, stageTime a.2)) with _ | n <;> simp

/-- Prefix-compatibility predicate on input-output pairs `(ρ₁, y₁)` and `(ρ₂, y₂)`. -/
@[expose] def PairCompatible (p₁ p₂ : List Bool × List Bool) : Prop :=
  (p₁.1 <+: p₂.1 ∨ p₂.1 <+: p₁.1) → (p₁.2 <+: p₂.2 ∨ p₂.2 <+: p₁.2)

instance instDecidableRelPairCompatible : DecidableRel PairCompatible := fun _ _ ↦ by
  dsimp only [PairCompatible]; infer_instance

private lemma primrecRel_pairCompatible : PrimrecRel PairCompatible := by
  have h11 : PrimrecPred (fun p : (List Bool × List Bool) × (List Bool × List Bool) ↦
      p.1.1 <+: p.2.1) :=
    List.primrecRel_isPrefix.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have h12 : PrimrecPred (fun p : (List Bool × List Bool) × (List Bool × List Bool) ↦
      p.2.1 <+: p.1.1) :=
    List.primrecRel_isPrefix.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  have h21 : PrimrecPred (fun p : (List Bool × List Bool) × (List Bool × List Bool) ↦
      p.1.2 <+: p.2.2) :=
    List.primrecRel_isPrefix.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
  have h22 : PrimrecPred (fun p : (List Bool × List Bool) × (List Bool × List Bool) ↦
      p.2.2 <+: p.1.2) :=
    List.primrecRel_isPrefix.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
  exact ((h11.or h12).not.or (h21.or h22)).primrecRel.of_eq fun _ _ ↦ imp_iff_not_or.symm

private def PairwiseCompatible (L : List (List Bool × List Bool)) : Prop :=
  ∀ p₁ ∈ L, ∀ p₂ ∈ L, PairCompatible p₁ p₂

/-- Stage-trimmed list of pairwise prefix-compatible input-output pairs accepted up to stage `t`. -/
@[expose] def monoAcceptedList (c : Nat.Partrec.Code) : ℕ → List (List Bool × List Bool)
  | 0 => []
  | t + 1 =>
    let prev := monoAcceptedList c t
    match rawMonoStage c t with
    | none => prev
    | some w =>
      if ∀ p ∈ prev, PairCompatible (stageInput t, w) p then (stageInput t, w) :: prev else prev

private lemma primrec_monoAcceptedList :
    Primrec (fun a : Nat.Partrec.Code × ℕ ↦ monoAcceptedList a.1 a.2) := by
  have hraw0 := primrec_rawMonoStage
  have hstage0 := primrec_stageInput
  generalize hraw_eq : rawMonoStage = rawFn at hraw0 ⊢
  generalize hstage_eq : stageInput = stageFn at hstage0 ⊢
  let S := (Nat.Partrec.Code × ℕ) × ℕ × List (List Bool × List Bool)
  have hraw : Primrec (fun a : S ↦ rawFn a.1.1 a.2.1) :=
    hraw0.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd))
  have hcand : Primrec (fun a : S ↦ (stageFn a.2.1, (rawFn a.1.1 a.2.1).getD [])) :=
    (hstage0.comp (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.option_getD.comp hraw (Primrec.const []))
  have hall : PrimrecPred (fun a : S ↦
      ∀ p ∈ a.2.2, PairCompatible (stageFn a.2.1, (rawFn a.1.1 a.2.1).getD []) p) :=
    ((PrimrecRel.forall_mem_list primrecRel_pairCompatible).comp
      (Primrec.snd.comp Primrec.snd) hcand).of_eq fun a ↦
        forall_congr' fun p ↦ imp_congr_right fun _ ↦
          ⟨fun h hor ↦ (h hor.symm).symm, fun h hor ↦ (h hor.symm).symm⟩
  have hisSome : PrimrecPred (fun a : S ↦ (rawFn a.1.1 a.2.1).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp hraw) (Primrec.const true)
  refine (Primrec.nat_rec' Primrec.snd (Primrec.const [])
    (Primrec.ite (hisSome.and hall) (Primrec.list_cons.comp hcand (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun ⟨c, t⟩ ↦ ?_
  dsimp only
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [monoAcceptedList]; rw [hraw_eq, hstage_eq, ih]
    rcases rawFn c t with _ | w
    · simp
    · simp only [Option.isSome_some, Option.getD_some, true_and]

private lemma pairwiseCompatible_monoAcceptedList (c : Nat.Partrec.Code) (t : ℕ) :
    PairwiseCompatible (monoAcceptedList c t) := by
  induction t with
  | zero => intro _ h; simp [monoAcceptedList] at h
  | succ t ih =>
    dsimp only [monoAcceptedList]
    rcases h : rawMonoStage c t with _ | w
    · exact ih
    · dsimp only; split_ifs with hcompat
      · intro p₁ hp₁ p₂ hp₂
        rcases List.mem_cons.mp hp₁ with rfl | hp₁' <;>
          rcases List.mem_cons.mp hp₂ with rfl | hp₂'
        · exact fun _ ↦ Or.inl (List.prefix_refl _)
        · exact hcompat p₂ hp₂'
        · exact fun hor ↦ (hcompat p₁ hp₁' hor.symm).symm
        · exact ih p₁ hp₁' p₂ hp₂'
      · exact ih

private lemma monoAcceptedList_subset_succ (c : Nat.Partrec.Code) (t : ℕ) :
    monoAcceptedList c t ⊆ monoAcceptedList c (t + 1) := by
  dsimp only [monoAcceptedList]
  rcases h : rawMonoStage c t with _ | w
  · exact List.Subset.refl _
  · dsimp only; split_ifs
    · exact List.subset_cons_of_subset _ (List.Subset.refl _)
    · exact List.Subset.refl _

/-- Evaluates a compatible pair list `L` on input `ρ` by taking the longest matching output. -/
@[expose] def evalMonoList (L : List (List Bool × List Bool)) (ρ : List Bool) :
    Option (List Bool) :=
  L.foldr (fun p acc ↦ if p.1 <+: ρ then longestOpt acc (some p.2) else acc) none

private lemma evalMonoList_cons (q : List Bool × List Bool) (L : List (List Bool × List Bool))
    (ρ : List Bool) :
    evalMonoList (q :: L) ρ =
      if q.1 <+: ρ then longestOpt (evalMonoList L ρ) (some q.2) else evalMonoList L ρ := rfl

private lemma evalMonoList_eq_none_or_mem (L : List (List Bool × List Bool)) (ρ : List Bool) :
    evalMonoList L ρ = none ∨ ∃ p ∈ L, p.1 <+: ρ ∧ evalMonoList L ρ = some p.2 := by
  induction L with
  | nil => exact Or.inl rfl
  | cons q L ih =>
    rw [evalMonoList_cons]
    split_ifs with hq
    · rcases ih with hnone | ⟨p, hpL, hpρ, heq⟩
      · rw [hnone, longestOpt_none_left]; exact Or.inr ⟨q, List.mem_cons_self .., hq, rfl⟩
      · rw [heq, longestOpt_some_some]; dsimp only [longestWord]
        split_ifs
        · exact Or.inr ⟨q, List.mem_cons_self .., hq, rfl⟩
        · exact Or.inr ⟨p, List.mem_cons_of_mem _ hpL, hpρ, rfl⟩
    · exact ih.imp_right fun ⟨p, hpL, hpρ, heq⟩ ↦ ⟨p, List.mem_cons_of_mem _ hpL, hpρ, heq⟩

private lemma evalMonoList_upper_of_mem {L : List (List Bool × List Bool)}
    (hL : PairwiseCompatible L) {ρ : List Bool} {p : List Bool × List Bool}
    (hpL : p ∈ L) (hpρ : p.1 <+: ρ) :
    OptPrefix (some p.2) (evalMonoList L ρ) := by
  induction L with
  | nil => simp at hpL
  | cons q L ih =>
    have hL' : PairwiseCompatible L :=
      fun a ha b hb ↦ hL a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    rw [evalMonoList_cons]
    split_ifs with hq
    · have hcomp : OptPrefix (evalMonoList L ρ) (some q.2) ∨
          OptPrefix (some q.2) (evalMonoList L ρ) := by
        rcases evalMonoList_eq_none_or_mem L ρ with hnone | ⟨p', hp'L, hp'ρ, heq⟩
        · rw [hnone]; exact Or.inl trivial
        · rw [heq]
          exact hL p' (List.mem_cons_of_mem _ hp'L) q (List.mem_cons_self ..)
            (List.prefix_or_prefix_of_prefix hp'ρ hq)
      rcases List.mem_cons.mp hpL with rfl | hpL'
      · exact (longestOpt_of_optPrefix_or hcomp).2.1
      · exact optPrefix_trans (ih hL' hpL') (longestOpt_of_optPrefix_or hcomp).1
    · rcases List.mem_cons.mp hpL with rfl | hpL'
      · exact absurd hpρ hq
      · exact ih hL' hpL'

private lemma evalMonoList_le_of_forall {L : List (List Bool × List Bool)} {ρ : List Bool}
    {o : Option (List Bool)} (h : ∀ p ∈ L, p.1 <+: ρ → OptPrefix (some p.2) o) :
    OptPrefix (evalMonoList L ρ) o := by
  induction L with
  | nil => trivial
  | cons q L ih =>
    rw [evalMonoList_cons]
    have ih' := ih fun p hpL ↦ h p (List.mem_cons_of_mem _ hpL)
    split_ifs with hq
    · exact longestOpt_le_of_le ih' (h q (List.mem_cons_self ..) hq)
    · exact ih'

private lemma primrec_longestWord : Primrec₂ longestWord :=
  (Primrec.ite (Primrec.nat_le.comp (Primrec.list_length.comp Primrec.fst)
    (Primrec.list_length.comp Primrec.snd)) Primrec.snd Primrec.fst).to₂.of_eq fun _ _ ↦ rfl

private lemma primrec_longestOpt : Primrec₂ longestOpt := by
  have h1 : PrimrecPred (fun p : Option (List Bool) × Option (List Bool) ↦ p.1.isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp Primrec.fst) (Primrec.const true)
  have h2 : PrimrecPred (fun p : Option (List Bool) × Option (List Bool) ↦ p.2.isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp Primrec.snd) (Primrec.const true)
  have hboth := Primrec.option_some.comp (primrec_longestWord.comp
    (Primrec.option_getD.comp Primrec.fst (Primrec.const []))
    (Primrec.option_getD.comp Primrec.snd (Primrec.const [])))
  refine (Primrec.ite (h1.and h2) hboth (Primrec.ite h1 Primrec.fst Primrec.snd)).to₂.of_eq
    fun o₁ o₂ ↦ ?_
  cases o₁ <;> cases o₂ <;> rfl

private lemma primrec_evalMonoList : Primrec₂ evalMonoList := by
  have hstep : Primrec₂ (fun (ρ : List Bool) (pa : (List Bool × List Bool) × Option (List Bool)) ↦
      if pa.1.1 <+: ρ then longestOpt pa.2 (some pa.1.2) else pa.2) :=
    (Primrec.ite (List.primrecRel_isPrefix.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst)
      (primrec_longestOpt.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.option_some.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.list_foldr Primrec.fst (Primrec.const none)
    (hstep.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂.of_eq fun _ _ ↦ rfl

/-- Stage-conflict-trimmed evaluator `evalMonoStep c ρ t` for a Kleene partial-recursive code `c`:
collects pairwise prefix-compatible input-output pairs produced up to stage `t` and returns the
longest compatible output triggered by a prefix of `ρ`. -/
@[expose] def evalMonoStep (c : Nat.Partrec.Code) (ρ : List Bool) (t : ℕ) : Option (List Bool) :=
  evalMonoList (monoAcceptedList c t) ρ

/-- Definitional unfolding of `evalMonoStep`. -/
theorem evalMonoStep_def (c : Nat.Partrec.Code) (ρ : List Bool) (t : ℕ) :
    evalMonoStep c ρ t = evalMonoList (monoAcceptedList c t) ρ := rfl

theorem primrec_evalMonoStep :
    Primrec (fun a : (Nat.Partrec.Code × List Bool) × ℕ ↦ evalMonoStep a.1.1 a.1.2 a.2) :=
  primrec_evalMonoList.comp
    (primrec_monoAcceptedList.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    (Primrec.snd.comp Primrec.fst)

theorem primrec₂_evalMonoStep (c : Nat.Partrec.Code) : Primrec₂ (evalMonoStep c) :=
  (primrec_evalMonoStep.comp (((Primrec.const c).pair Primrec.fst).pair Primrec.snd)).to₂

theorem evalMonoStep_time_mono (c : Nat.Partrec.Code) (ρ : List Bool) (t : ℕ) :
    OptPrefix (evalMonoStep c ρ t) (evalMonoStep c ρ (t + 1)) :=
  evalMonoList_le_of_forall fun _ hpL hpρ ↦
    evalMonoList_upper_of_mem (pairwiseCompatible_monoAcceptedList c (t + 1))
      (monoAcceptedList_subset_succ c t hpL) hpρ

theorem evalMonoStep_prefix_mono (c : Nat.Partrec.Code) {ρ₁ ρ₂ : List Bool} (t : ℕ)
    (h : ρ₁ <+: ρ₂) : OptPrefix (evalMonoStep c ρ₁ t) (evalMonoStep c ρ₂ t) :=
  evalMonoList_le_of_forall fun _ hpL hpρ₁ ↦
    evalMonoList_upper_of_mem (pairwiseCompatible_monoAcceptedList c t) hpL (hpρ₁.trans h)

theorem isMonotoneMachine_evalMonoStep (c : Nat.Partrec.Code) :
    IsMonotoneMachine (evalMonoStep c) :=
  ⟨(primrec₂_evalMonoStep c).to_comp, evalMonoStep_time_mono c, fun _ _ t h ↦
    evalMonoStep_prefix_mono c t h⟩

/-- Every monotone machine `M` is simulated by `evalMonoStep c` for some Kleene code `c`. -/
theorem exists_code_evalMonoStep_sim {M : List Bool → ℕ → Option (List Bool)}
    (hM : IsMonotoneMachine M) :
    ∃ c : Nat.Partrec.Code, ∀ (ρ b : List Bool),
      (∃ t y, evalMonoStep c ρ t = some y ∧ b <+: y) ↔
        (∃ t y, M ρ t = some y ∧ b <+: y) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.map Primrec.decode.to_comp.ofOption
      ((Computable.encode.comp hM.computable₂).comp Computable.snd).to₂)
  have hcode : ∀ (σ : List Bool) (k : ℕ), c.eval (encode (σ, k)) = Part.some (encode (M σ k)) :=
    fun σ k ↦ by simpa [encodek] using congr_fun hc (encode (σ, k))
  have hraw : ∀ (t : ℕ) (w : List Bool),
      rawMonoStage c t = some w → M (stageInput t) (stageTime t) = some w := by
    intro t w hw; dsimp only [rawMonoStage] at hw
    rcases Option.bind_eq_some_iff.mp hw with ⟨n, hn, hdec⟩
    have hmem : n ∈ c.eval (encode (stageInput t, stageTime t)) := Nat.Partrec.Code.evaln_sound hn
    rw [hcode, Part.mem_some_iff] at hmem; subst hmem; simpa [encodek] using hdec
  have hacc : ∀ (t : ℕ) (p : List Bool × List Bool),
      p ∈ monoAcceptedList c t →
        ∃ j < t, stageInput j = p.1 ∧ M p.1 (stageTime j) = some p.2 := by
    intro t; induction t with
    | zero => intro p hp; simp [monoAcceptedList] at hp
    | succ t ih =>
      intro p hp; dsimp only [monoAcceptedList] at hp
      rcases hrt : rawMonoStage c t with _ | w
      · rw [hrt] at hp; rcases ih p hp with ⟨j, hj, h⟩; exact ⟨j, Nat.lt_succ_of_lt hj, h⟩
      · rw [hrt] at hp; dsimp only at hp; split_ifs at hp
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨t, Nat.lt_succ_self t, rfl, hraw t w hrt⟩
          · rcases ih p hp' with ⟨j, hj, h⟩; exact ⟨j, Nat.lt_succ_of_lt hj, h⟩
        · rcases ih p hp with ⟨j, hj, h⟩; exact ⟨j, Nat.lt_succ_of_lt hj, h⟩
  refine ⟨c, fun ρ b ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨t, y, hy, hby⟩
    have hle : OptPrefix (evalMonoStep c ρ t) (M ρ t) :=
      evalMonoList_le_of_forall fun p hpL hpρ ↦ by
        rcases hacc t p hpL with ⟨j, hj, _, hMp⟩
        exact optPrefix_trans (by rw [hMp]; exact optPrefix_refl _)
          (optPrefix_trans (hM.time_mono_le p.1 ((stageTime_le j).trans hj.le))
            (hM.prefix_mono t hpρ))
    rw [hy] at hle
    rcases (optPrefix_some_iff y (M ρ t)).mp hle with ⟨z, hz, hyz⟩
    exact ⟨t, z, hz, hby.trans hyz⟩
  · rintro ⟨k, y, hy, hby⟩
    rcases Nat.Partrec.Code.evaln_complete.mp (by rw [hcode, hy]; exact Part.mem_some _) with
      ⟨s, hs⟩
    let t := Nat.pair k (Nat.pair s (encode ρ))
    obtain ⟨htime, hsteps, hinput⟩ := stage_pair_encode k s ρ
    have hraw_t : rawMonoStage c t = some y := by
      dsimp only [rawMonoStage, t]; rw [htime, hsteps, hinput, hs]; simp [encodek]
    have hcompat : ∀ p ∈ monoAcceptedList c t, PairCompatible (stageInput t, y) p := by
      intro p hpL hor
      rcases hacc t p hpL with ⟨j, _, _, hMp⟩
      rw [hinput] at hor ⊢
      let kmax := max k (stageTime j)
      have hy_max : OptPrefix (some y) (M ρ kmax) := by
        rw [← hy]; exact hM.time_mono_le ρ (le_max_left _ _)
      have hp_max : OptPrefix (some p.2) (M p.1 kmax) := by
        rw [← hMp]; exact hM.time_mono_le p.1 (le_max_right _ _)
      rcases hor with hρp | hpρ
      · exact optPrefix_or_of_le (optPrefix_trans hy_max (hM.prefix_mono kmax hρp)) hp_max
      · exact optPrefix_or_of_le hy_max (optPrefix_trans hp_max (hM.prefix_mono kmax hpρ))
    have hmem_acc : (ρ, y) ∈ monoAcceptedList c (t + 1) := by
      dsimp only [monoAcceptedList]; rw [hraw_t]; dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcompat h, hinput]; exact List.mem_cons_self ..
    rcases (optPrefix_some_iff y (evalMonoStep c ρ (t + 1))).mp
      (evalMonoList_upper_of_mem (pairwiseCompatible_monoAcceptedList c (t + 1))
        hmem_acc (List.prefix_refl ρ)) with ⟨z, hz, hyz⟩
    exact ⟨t + 1, z, hz, hby.trans hyz⟩

/-- Universal monotone machine `univMonoStep`: parses `u` as $0^e 1 \rho$ via
`Computability.decodeWithIndex` and runs `evalMonoStep` for the `e`-th Kleene code on `(ρ, t)`. -/
@[expose] def univMonoStep (u : List Bool) (t : ℕ) : Option (List Bool) :=
  match Computability.decodeWithIndex u with
  | none => none
  | some (e, ρ) => evalMonoStep (Denumerable.ofNat Nat.Partrec.Code e) ρ t

/-- Definitional unfolding of `univMonoStep`. -/
theorem univMonoStep_def (u : List Bool) (t : ℕ) :
    univMonoStep u t = match Computability.decodeWithIndex u with
      | none => none
      | some (e, ρ) => evalMonoStep (Denumerable.ofNat Nat.Partrec.Code e) ρ t := rfl

@[simp, grind =]
theorem univMonoStep_encodeWithIndex (e : ℕ) (ρ : List Bool) (t : ℕ) :
    univMonoStep (Computability.encodeWithIndex e ρ) t =
      evalMonoStep (Denumerable.ofNat Nat.Partrec.Code e) ρ t := by simp [univMonoStep]

theorem primrec₂_univMonoStep : Primrec₂ univMonoStep := by
  have hsome : Primrec (fun p : (List Bool × ℕ) × (ℕ × List Bool) ↦
      evalMonoStep (Denumerable.ofNat Nat.Partrec.Code p.2.1) p.2.2 p.1.2) :=
    primrec_evalMonoStep.comp <|
      (((Primrec.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.snd.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.fst)
  refine (Primrec.option_casesOn (Computability.primrec_decodeWithIndex.comp Primrec.fst)
    (Primrec.const none) hsome.to₂).to₂.of_eq fun u t ↦ ?_
  dsimp only [univMonoStep]; rcases Computability.decodeWithIndex u with _ | ⟨e, ρ⟩ <;> rfl

theorem isMonotoneMachine_univMonoStep : IsMonotoneMachine univMonoStep := by
  refine ⟨primrec₂_univMonoStep.to_comp, fun u t ↦ ?_, fun u₁ u₂ t hpref ↦ ?_⟩
  · dsimp only [univMonoStep]
    rcases Computability.decodeWithIndex u with _ | ⟨e, ρ⟩
    · trivial
    · exact evalMonoStep_time_mono _ ρ t
  · dsimp only [univMonoStep]
    rcases hd₁ : Computability.decodeWithIndex u₁ with _ | ⟨e, ρ₁⟩
    · trivial
    · obtain rfl := Computability.decodeWithIndex_eq_some_iff.mp hd₁
      rcases hpref with ⟨r, rfl⟩
      rw [show Computability.encodeWithIndex e ρ₁ ++ r =
        Computability.encodeWithIndex e (ρ₁ ++ r) by
          rw [Computability.encodeWithIndex_def, Computability.encodeWithIndex_def,
            List.append_assoc, List.cons_append],
        Computability.decodeWithIndex_encodeWithIndex]
      exact evalMonoStep_prefix_mono _ t (List.prefix_append ρ₁ r)

/-- A monotone machine `U` is **universal** if it is a monotone machine and can emulate every
monotone machine `M` up to prefix adjunction `π ++ ρ` on the program tape. -/
@[expose] def IsUniversalMonotoneMachine (U : List Bool → ℕ → Option (List Bool)) : Prop :=
  IsMonotoneMachine U ∧
    ∀ M : List Bool → ℕ → Option (List Bool), IsMonotoneMachine M →
      ∃ π : List Bool, ∀ (ρ b : List Bool),
        (∃ t y, U (π ++ ρ) t = some y ∧ b <+: y) ↔ (∃ t y, M ρ t = some y ∧ b <+: y)

/-- Definitional unfolding of `IsUniversalMonotoneMachine`. -/
theorem isUniversalMonotoneMachine_def (U : List Bool → ℕ → Option (List Bool)) :
    IsUniversalMonotoneMachine U = (IsMonotoneMachine U ∧
      ∀ M : List Bool → ℕ → Option (List Bool), IsMonotoneMachine M →
        ∃ π : List Bool, ∀ (ρ b : List Bool),
          (∃ t y, U (π ++ ρ) t = some y ∧ b <+: y) ↔ (∃ t y, M ρ t = some y ∧ b <+: y)) := rfl

/-- Logical equivalence unfolding `IsUniversalMonotoneMachine`. -/
@[simp, grind =]
theorem isUniversalMonotoneMachine_iff {U : List Bool → ℕ → Option (List Bool)} :
    IsUniversalMonotoneMachine U ↔ IsMonotoneMachine U ∧
      ∀ M : List Bool → ℕ → Option (List Bool), IsMonotoneMachine M →
        ∃ π : List Bool, ∀ (ρ b : List Bool),
          (∃ t y, U (π ++ ρ) t = some y ∧ b <+: y) ↔ (∃ t y, M ρ t = some y ∧ b <+: y) := Iff.rfl

theorem isUniversalMonotoneMachine_univMonoStep :
    IsUniversalMonotoneMachine univMonoStep := by
  refine ⟨isMonotoneMachine_univMonoStep, fun M hM ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_code_evalMonoStep_sim hM
  refine ⟨Computability.encodeWithIndex (encode c) [], fun ρ b ↦ ?_⟩
  rw [Computability.encodeWithIndex_nil_append]
  simp_rw [univMonoStep_encodeWithIndex, Denumerable.ofNat_encode]
  exact hc ρ b

end UniversalMonotoneMachine

end Papers.arxiv_2206_06473
