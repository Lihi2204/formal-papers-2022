module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhad Naderian, "Non-Transferability in
   Communication Channels and Tarski`s Truth Theorem", arXiv:2210.08405,
   https://arxiv.org/abs/2210.08405. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08405.ChannelEquivalence

/-!
# Error Situations, Communication Liar Paradox, and Formalization Counterexamples

This module formalizes the T-scheme situation correspondence and Theorem 3 of Farhad Naderian,
*"Non-Transferability in Communication Channels and Tarski`s Truth Theorem"* (`arXiv:2210.08405`,
Section 3, `paper.md:297–346`), together with compiling counterexamples under standard Lean axioms
documenting the exact scope of Theorems 1–3 and Proofs A–B for `README.md` (`## Formalization
Notes`).

## Main definitions

- `SituationTrue`, `SituationReceivedTrue`: truth of a set of propositions `S` and of its received
  decoding (Section 3, Eq. 3.10, `paper.md:297–303`).
- `ErrorSituationAll`: the universal error condition `Err(0)` / `NT(0)` asserting that every
  proposition is non-transferable over `C` (`paper.md:128, 332`).
- `ErrorSituationExists`: the existential error condition `S_e` asserting that some proposition is
  non-transferable over `C` (`paper.md:319`).

## Main results

- `situation_t_scheme`: Eq. (3.10) — when every proposition in `S` is transferable, `S` is true
  iff the received situation `S'` is true.
- `theorem_3_active_error_not_transferable`: if `ErrorSituationAll C truth` obtains, any
  proposition representing it is non-transferable over `C`.
- `theorem_3_received_polarity_one_not_transferable`: if `Err(0)` is received with polarity `1`
  (`paper.md:341–342`), then `Err(0)` is non-transferable and false.
- `theorem_3_errAll_transferable_iff`: exact characterization showing `Err(0)` is transferable iff
  `¬ ErrorSituationAll C truth ∧ ¬ C.decode (C.ts (C.encode p_err))`.
- `theorem_3_communication_liar_arith`: unconditional communication-channel Liar sentence for
  every arithmetically definable active channel (`paper.md:312, 342`).
- `counterexample_theorem_1_unrestricted_unary`,
  `counterexample_theorem_1_and_2_unrestricted_arith`,
  `counterexample_proof_a_and_theorem_3_arith`, `counterexample_proof_b_diagonal`, and
  `counterexample_theorem_3_existential_error`: compiling counterexamples under standard Lean
  axioms isolating each clarified hypothesis documented in `README.md`.
-/

public section

namespace Papers.arxiv_2210_08405

open FirstOrder FirstOrder.Language
open scoped FirstOrder

/-! ### T-Scheme for Situations (Section 3, Eqs. 3.10–3.11) -/

/-- A situation `S : Set α` is true under `truth : α → Prop` iff all its elements are true
(`paper.md:300–301`, Eq. 3.10). -/
@[expose] public def SituationTrue {α : Type*} (truth : α → Prop) (S : Set α) : Prop :=
  ∀ p ∈ S, truth p

/-- The received situation `S'` constructed by the receiver holds iff every proposition in `S`
decodes as true (`paper.md:297–303`). -/
@[expose] public def SituationReceivedTrue {α δ : Type*} (C : ActiveChannel α δ)
    (S : Set α) : Prop :=
  ∀ p ∈ S, C.decode (C.ts (C.encode p))

/-- **Situation T-Scheme** (Section 3, Eq. 3.10, `paper.md:297–303`): if every proposition in `S`
is transferable over `C`, then `S` is true iff the received situation `S'` is true. -/
public theorem situation_t_scheme {α δ : Type*} (C : ActiveChannel α δ) (truth : α → Prop)
    (S : Set α) (hTr : ∀ p ∈ S, C.Transferable truth p) :
    SituationTrue truth S ↔ SituationReceivedTrue C S := by
  constructor
  · intro hS p hp
    exact (hTr p hp).mpr (hS p hp)
  · intro hR p hp
    exact (hTr p hp).mp (hR p hp)

/-! ### Theorem 3: Error Situations and the Communication Liar Paradox (`paper.md:314–343`) -/

/-- Universal error situation `Err(0)` / `NT(0)`: the channel fails to transfer every proposition
(`paper.md:128, 332`). -/
@[expose] public def ErrorSituationAll {α δ : Type*} (C : ActiveChannel α δ)
    (truth : α → Prop) : Prop :=
  ∀ p : α, C.NonTransferable truth p

/-- Existential error situation `S_e`: the channel fails to transfer at least one proposition
(`paper.md:319`). -/
@[expose] public def ErrorSituationExists {α δ : Type*} (C : ActiveChannel α δ)
    (truth : α → Prop) : Prop :=
  ∃ p : α, C.NonTransferable truth p

/-- **Theorem 3 (Active All-Error Situation)** (`paper.md:314, 332–342`): whenever a channel is
actually in the universal error situation `Err(0)` (every proposition is non-transferable), any
proposition `p_err` expressing `Err(0)` is non-transferable over `C`. -/
public theorem theorem_3_active_error_not_transferable {α δ : Type*} (C : ActiveChannel α δ)
    (truth : α → Prop) (p_err : α)
    (h_all : ErrorSituationAll C truth) :
    C.NonTransferable truth p_err :=
  h_all p_err

/-- **Theorem 3 (Polarity-1 Received `Err(0)` Cannot Be Transferred)** (`paper.md:341–342`):
if `p_err` represents `Err(0)` (`truth p_err ↔ ∀ p, C.NonTransferable truth p`) and the receiver
extracts `p_err` with polarity `1` (`C.decode (C.ts (C.encode p_err))`), then `p_err` is
necessarily non-transferable over `C` and `truth p_err` is false. -/
public theorem theorem_3_received_polarity_one_not_transferable {α δ : Type*}
    (C : ActiveChannel α δ) (truth : α → Prop) (p_err : α)
    (h_sem : truth p_err ↔ ErrorSituationAll C truth)
    (h_pol1 : C.decode (C.ts (C.encode p_err))) :
    C.NonTransferable truth p_err ∧ ¬ truth p_err := by
  have hnotTr : C.NonTransferable truth p_err := by
    intro hTr
    have htrue : truth p_err := hTr.mp h_pol1
    exact (h_sem.mp htrue) p_err hTr
  refine ⟨hnotTr, ?_⟩
  intro htrue
  exact hnotTr ⟨fun _ => htrue, fun _ => h_pol1⟩

/-- **Exact Characterization of Transferability of `Err(0)` / `NT(0)`**: a proposition `p_err`
expressing `ErrorSituationAll C truth` is transferable over `C` iff the channel is NOT in the
universal error situation AND the receiver decodes `p_err` with polarity `0` (false). -/
public theorem theorem_3_errAll_transferable_iff {α δ : Type*}
    (C : ActiveChannel α δ) (truth : α → Prop) (p_err : α)
    (h_sem : truth p_err ↔ ErrorSituationAll C truth) :
    C.Transferable truth p_err ↔
      ¬ ErrorSituationAll C truth ∧ ¬ C.decode (C.ts (C.encode p_err)) := by
  constructor
  · intro hTr
    have hnotAll : ¬ ErrorSituationAll C truth := fun hAll => hAll p_err hTr
    have hnotPol : ¬ C.decode (C.ts (C.encode p_err)) := fun hPol =>
      (theorem_3_received_polarity_one_not_transferable C truth p_err h_sem hPol).1 hTr
    exact ⟨hnotAll, hnotPol⟩
  · rintro ⟨hnotAll, hnotPol⟩
    change C.decode (C.ts (C.encode p_err)) ↔ truth p_err
    rw [h_sem]
    tauto

/-- **Theorem 3 (Communication-Channel Liar Paradox)** (`paper.md:312, 342`): for every
arithmetically definable active channel `C`, there exists a self-referential arithmetic sentence
`σ` asserting that the receiver decodes `σ` as false, which is unconditionally non-transferable
over `C` regardless of its decoded polarity. -/
public theorem theorem_3_communication_liar_arith
    (C : DefinableActiveChannel arithLanguage ℕ godelNumber) :
    ∃ σ : arithLanguage.Sentence,
      ((ℕ ⊨ σ) ↔ ¬ C.decode (C.ts (godelNumber σ))) ∧
        C.toActiveChannel.NonTransferable (fun φ => ℕ ⊨ φ) σ :=
  theorem_1_arith_liar_witness C

/-- Joint non-vacuity witness for Theorem 3's hypotheses: constructs (1) a concrete active channel
on `UnaryProposition` where `ErrorSituationAll` genuinely obtains (truth-negating channel), and
(2) a concrete active channel where `p_err` represents `ErrorSituationAll` and is received with
polarity `1`. -/
public theorem nonvacuity_theorem_3_error_situation :
    (∃ (I : ℕ → ℕ → Prop) (C : ActiveChannel UnaryProposition DataFrame) (p_err : UnaryProposition),
      ErrorSituationAll C (UnaryProposition.holds I) ∧
        C.NonTransferable (UnaryProposition.holds I) p_err) ∧
    (∃ (I : ℕ → ℕ → Prop) (C : ActiveChannel UnaryProposition DataFrame) (p_err : UnaryProposition),
      (UnaryProposition.holds I p_err ↔ ErrorSituationAll C (UnaryProposition.holds I)) ∧
        C.decode (C.ts (C.encode p_err)) ∧
        C.NonTransferable (UnaryProposition.holds I) p_err) := by
  let I : ℕ → ℕ → Prop := fun n m => (n + 1) ∣ m
  let Cflip : ActiveChannel UnaryProposition DataFrame :=
    { encode := UnaryProposition.toFrame
      ts := id
      decode := fun f => ¬ UnaryProposition.holds I f.toProposition
      ts_injective := Function.injective_id }
  have hAllFlip : ErrorSituationAll Cflip (UnaryProposition.holds I) := by
    intro p hTr
    change (¬ UnaryProposition.holds I p) ↔ UnaryProposition.holds I p at hTr
    tauto
  let Cconst : ActiveChannel UnaryProposition DataFrame :=
    { encode := UnaryProposition.toFrame
      ts := id
      decode := fun _ => True
      ts_injective := Function.injective_id }
  -- On `Cconst`, `⟨true, 0, 1⟩` holds (`1 ∣ 1`) and decodes to `True`, so it is transferable;
  -- hence `ErrorSituationAll Cconst (holds I)` is `False`. Choose `p_err = ⟨false, 0, 1⟩`,
  -- whose semantic truth value is also `False`, while `Cconst` decodes it with polarity `1`.
  have hTr1 : Cconst.Transferable (UnaryProposition.holds I) ⟨true, 0, 1⟩ := by
    rw [ActiveChannel.transferable_iff]
    simp [Cconst, I]
  have hNotAllConst : ¬ ErrorSituationAll Cconst (UnaryProposition.holds I) :=
    fun hAll => hAll ⟨true, 0, 1⟩ hTr1
  let pErr : UnaryProposition := ⟨false, 0, 1⟩
  have hSem :
      UnaryProposition.holds I pErr ↔ ErrorSituationAll Cconst (UnaryProposition.holds I) := by
    have hF : ¬ UnaryProposition.holds I pErr := by
      simp [pErr, I]
    tauto
  refine ⟨⟨I, Cflip, ⟨true, 0, 0⟩, hAllFlip,
      theorem_3_active_error_not_transferable Cflip _ _ hAllFlip⟩,
    ⟨I, Cconst, pErr, hSem, trivial,
      (theorem_3_received_polarity_one_not_transferable Cconst _ pErr hSem trivial).1⟩⟩

/-! ### Formalization-Notes Counterexamples to Unrestricted Statements -/

/-- **Counterexample 1 (Unrestricted Theorem 1 on Section 1 Unary-Predicate Frames)**:
under literal Definitions 1–3 (`paper.md:66–115`), without restricting `Decode` to an
arithmetically definable truth predicate, the syntactic bitstring channel
`(toBitString ∘ toFrame, id, ofBitString)` transfers EVERY `UnaryProposition` for EVERY predicate
interpretation `I` (in particular for the concrete non-trivial divisibility interpretation
`I n m := (n + 1) ∣ m`). -/
public theorem counterexample_theorem_1_unrestricted_unary :
    ∃ (I : ℕ → ℕ → Prop) (C : ActiveChannel UnaryProposition (List Bool)),
      (∃ m₁ m₂ : ℕ, 0 < m₁ ∧ 0 < m₂ ∧ I 1 m₁ ∧ ¬ I 1 m₂) ∧
        C.AllTransferable (UnaryProposition.holds I) := by
  let I : ℕ → ℕ → Prop := fun n m => (n + 1) ∣ m
  let S : SyntacticActiveChannel UnaryProposition (List Bool) :=
    { encode := fun p => p.toFrame.toBitString
      ts := id
      decodeProp := fun bs =>
        match DataFrame.ofBitString bs with
        | some f => f.toProposition
        | none => ⟨false, 0, 0⟩
      ts_injective := Function.injective_id }
  refine ⟨I, S.toActiveChannel (UnaryProposition.holds I), ?_, ?_⟩
  · refine ⟨2, 3, by omega, by omega, ?_, ?_⟩
    · simp [I]
    · simp [I]
  · intro p
    apply SyntacticActiveChannel.transferable_of_roundtrip
    simp [S]

/-- **Counterexample 2 (Unrestricted Theorems 1 & 2 on First-Order Arithmetic)**:
if `Decode : ℕ → Prop` is not required to be arithmetically definable, then there exists an
unrestricted `ActiveChannel arithLanguage.Sentence ℕ` (with `encode = godelNumber` and `ts = id`)
that transfers EVERY arithmetic sentence — refuting unrestricted Theorem 1 and breaking the
equivalence with `tarski_undefinability_arith` in Theorem 2. -/
public theorem counterexample_theorem_1_and_2_unrestricted_arith :
    TarskiUndefinability arithLanguage ℕ godelNumber ∧
      ∃ C : ActiveChannel arithLanguage.Sentence ℕ,
        C.encode = godelNumber ∧
          C.ts = id ∧
          C.AllTransferable (fun φ => ℕ ⊨ φ) := by
  refine ⟨tarski_undefinability_arith, ?_⟩
  let C : ActiveChannel arithLanguage.Sentence ℕ :=
    { encode := godelNumber
      ts := id
      decode := fun n => ∃ φ : arithLanguage.Sentence, godelNumber φ = n ∧ ℕ ⊨ φ
      ts_injective := Function.injective_id }
  refine ⟨C, rfl, rfl, ?_⟩
  intro φ
  change (∃ ψ : arithLanguage.Sentence, godelNumber ψ = godelNumber φ ∧ ℕ ⊨ ψ) ↔ ℕ ⊨ φ
  constructor
  · rintro ⟨ψ, hEq, hψ⟩
    rw [← godelNumber_injective hEq]
    exact hψ
  · intro hφ
    exact ⟨φ, rfl, hφ⟩

/-- **Counterexample 3 (Proof A of Theorem 1 & Unqualified Theorem 3 — Even for Arithmetical
Channels)**: constructs a concrete `DefinableActiveChannel arithLanguage ℕ godelNumber` (`ts = id`,
`decode n := (n = godelNumber ⊤)`) on which `⊤` is transferable (so `NT(0)` / `Err(0)` =
`ErrorSituationAll` is false), and the arithmetic sentence `⊥` accurately expresses
`ErrorSituationAll` (`(ℕ ⊨ ⊥) ↔ ErrorSituationAll C (ℕ ⊨ ·)`) yet IS transferable over `C`.
This refutes the unqualified claim in Proof A (`paper.md:137–143`) and Theorem 3
(`paper.md:314, 341–342`) that `NT(0)` / `Err(0)` is non-transferable over every channel. -/
public theorem counterexample_proof_a_and_theorem_3_arith :
    ∃ (C : DefinableActiveChannel arithLanguage ℕ godelNumber) (p_err : arithLanguage.Sentence),
      ((ℕ ⊨ p_err) ↔ ErrorSituationAll C.toActiveChannel (fun φ => ℕ ⊨ φ)) ∧
        C.toActiveChannel.Transferable (fun φ => ℕ ⊨ φ) p_err := by
  let topCode : ℕ := godelNumber (⊤ : arithLanguage.Sentence)
  have hdec : (∅ : Set ℕ).Definable₁ arithLanguage {n | n = topCode} := by
    rw [Set.Definable₁, Set.empty_definable_iff]
    refine ⟨(Term.var (0 : Fin 1)).equal (numeral topCode), ?_⟩
    ext v
    simp
  let C : DefinableActiveChannel arithLanguage ℕ godelNumber :=
    { ts := id
      ts_injective := Function.injective_id
      ts_definable := definable₂_graph_id
      decode := fun n => n = topCode
      decode_definable := hdec }
  have hTopTr : C.toActiveChannel.Transferable (fun φ => ℕ ⊨ φ) (⊤ : arithLanguage.Sentence) := by
    change (godelNumber (⊤ : arithLanguage.Sentence) = topCode) ↔
      (ℕ ⊨ (⊤ : arithLanguage.Sentence))
    simp [topCode]
  have hNotAll : ¬ ErrorSituationAll C.toActiveChannel (fun φ => ℕ ⊨ φ) :=
    fun hAll => hAll ⊤ hTopTr
  have hBotNeTop : godelNumber (⊥ : arithLanguage.Sentence) ≠ topCode := by
    intro hEq
    have hBotEqTop : (⊥ : arithLanguage.Sentence) = (⊤ : arithLanguage.Sentence) :=
      godelNumber_injective hEq
    have hTrue : ℕ ⊨ (⊤ : arithLanguage.Sentence) := by simp
    rw [← hBotEqTop] at hTrue
    exact hTrue
  refine ⟨C, ⊥, ?_, ?_⟩
  · have hBotFalse : ¬ (ℕ ⊨ (⊥ : arithLanguage.Sentence)) := by simp
    tauto
  · change (godelNumber (⊥ : arithLanguage.Sentence) = topCode) ↔
      (ℕ ⊨ (⊥ : arithLanguage.Sentence))
    simp [hBotNeTop]

/-- **Counterexample 4 (Proof B Diagonal Equations 2.3–2.6, `paper.md:156–213`)**:
constructs a non-degenerate predicate enumeration `I : ℕ → ℕ → Prop` (with `I 1 _ = False`,
`I 2 _ = True`, `I (n + 3) m = (n + 2) ∣ m`) and an active channel `C` transferring EVERY
`UnaryProposition`, together with row indices `k = 1` and `k' = 2` satisfying Proof B's
diagonal equations (2.5)–(2.6):
- `∀ n ≥ 1, P_1(n) ↔ NT(F_{P_n(n)})` and in particular `P_1(1) ↔ NT(F_{P_1(1)})`;
- `∀ n ≥ 1, ¬ P_2(n) ↔ ¬ Tr(F_{¬ P_n(n)})` and in particular `¬ P_2(2) ↔ ¬ Tr(F_{¬ P_2(2)})`;
yet BOTH `P_1(1)` and `¬ P_2(2)` ARE transferable over `C` (and false). This pinpoints the exact
logical gap in Proof B (`paper.md:205–212`): `P_k(k) ↔ NT(F_{P_k(k)})` does not imply
`NT(F_{P_k(k)})` when `P_k(k)` is false. -/
public theorem counterexample_proof_b_diagonal :
    ∃ (I : ℕ → ℕ → Prop) (C : ActiveChannel UnaryProposition DataFrame) (k k' : ℕ),
      0 < k ∧ 0 < k' ∧
        (∀ n : ℕ, 0 < n →
          (UnaryProposition.holds I ⟨true, k, n⟩ ↔
            C.NonTransferable (UnaryProposition.holds I) ⟨true, n, n⟩)) ∧
        (∀ n : ℕ, 0 < n →
          (UnaryProposition.holds I ⟨false, k', n⟩ ↔
            ¬ C.Transferable (UnaryProposition.holds I) ⟨false, n, n⟩)) ∧
        (UnaryProposition.holds I ⟨true, k, k⟩ ↔
          C.NonTransferable (UnaryProposition.holds I) ⟨true, k, k⟩) ∧
        (UnaryProposition.holds I ⟨false, k', k'⟩ ↔
          ¬ C.Transferable (UnaryProposition.holds I) ⟨false, k', k'⟩) ∧
        C.Transferable (UnaryProposition.holds I) ⟨true, k, k⟩ ∧
        C.Transferable (UnaryProposition.holds I) ⟨false, k', k'⟩ := by
  let I : ℕ → ℕ → Prop := fun n m =>
    match n with
    | 1 => False
    | 2 => True
    | n' => (n' + 1) ∣ m
  let C : ActiveChannel UnaryProposition DataFrame :=
    { encode := UnaryProposition.toFrame
      ts := id
      decode := fun f => UnaryProposition.holds I f.toProposition
      ts_injective := Function.injective_id }
  have hAll : C.AllTransferable (UnaryProposition.holds I) := by
    intro p
    change UnaryProposition.holds I p.toFrame.toProposition ↔ UnaryProposition.holds I p
    rfl
  have hRow1 : ∀ n : ℕ, 0 < n →
      (UnaryProposition.holds I ⟨true, 1, n⟩ ↔
        C.NonTransferable (UnaryProposition.holds I) ⟨true, n, n⟩) := by
    intro n hn
    have hne : n ≠ 0 := Nat.ne_of_gt hn
    have htr : C.Transferable (UnaryProposition.holds I) ⟨true, n, n⟩ := hAll _
    rw [UnaryProposition.holds_pos_of_ne_zero I 1 hne, ActiveChannel.nonTransferable_iff]
    simp [I, htr]
  have hRow2 : ∀ n : ℕ, 0 < n →
      (UnaryProposition.holds I ⟨false, 2, n⟩ ↔
        ¬ C.Transferable (UnaryProposition.holds I) ⟨false, n, n⟩) := by
    intro n hn
    have hne : n ≠ 0 := Nat.ne_of_gt hn
    have htr : C.Transferable (UnaryProposition.holds I) ⟨false, n, n⟩ := hAll _
    simp [UnaryProposition.holds_neg_of_ne_zero I 2 hne, I, htr]
  refine ⟨I, C, 1, 2, by omega, by omega, hRow1, hRow2,
    hRow1 1 (by omega), hRow2 2 (by omega), hAll _, hAll _⟩

/-- **Counterexample 5 (Existential Error Situation `S_e` Can Be True AND Transferable,
`paper.md:319`)**: on a concrete arithmetical active channel (`ts = id`,
`decode n := (n = godelNumber ⊤)`), the existential error situation `ErrorSituationExists` IS true
(by `theorem_1_arith`), yet the sentence `⊤` accurately expresses `ErrorSituationExists` AND IS
transferable over `C`. -/
public theorem counterexample_theorem_3_existential_error :
    ∃ (C : DefinableActiveChannel arithLanguage ℕ godelNumber) (p_se : arithLanguage.Sentence),
      ErrorSituationExists C.toActiveChannel (fun φ => ℕ ⊨ φ) ∧
        ((ℕ ⊨ p_se) ↔ ErrorSituationExists C.toActiveChannel (fun φ => ℕ ⊨ φ)) ∧
        C.toActiveChannel.Transferable (fun φ => ℕ ⊨ φ) p_se := by
  let topCode : ℕ := godelNumber (⊤ : arithLanguage.Sentence)
  have hdec : (∅ : Set ℕ).Definable₁ arithLanguage {n | n = topCode} := by
    rw [Set.Definable₁, Set.empty_definable_iff]
    refine ⟨(Term.var (0 : Fin 1)).equal (numeral topCode), ?_⟩
    ext v
    simp
  let C : DefinableActiveChannel arithLanguage ℕ godelNumber :=
    { ts := id
      ts_injective := Function.injective_id
      ts_definable := definable₂_graph_id
      decode := fun n => n = topCode
      decode_definable := hdec }
  have hExists : ErrorSituationExists C.toActiveChannel (fun φ => ℕ ⊨ φ) :=
    theorem_1_arith C
  have hTopTr : C.toActiveChannel.Transferable (fun φ => ℕ ⊨ φ) (⊤ : arithLanguage.Sentence) := by
    change (godelNumber (⊤ : arithLanguage.Sentence) = topCode) ↔
      (ℕ ⊨ (⊤ : arithLanguage.Sentence))
    simp [topCode]
  refine ⟨C, ⊤, hExists, ?_, hTopTr⟩
  have hTopTrue : ℕ ⊨ (⊤ : arithLanguage.Sentence) := by simp
  tauto

end Papers.arxiv_2210_08405

end
