module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ori Roth, "Python Type Hints are Turing
   Complete", arXiv:2208.14755, https://arxiv.org/abs/2208.14755. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14755.Undecidability

/-!
# Palindrome Turing Machine and Joint Non-Vacuity Witnesses (Section 4)

This module constructs an explicit, non-degenerate palindrome-recognizing Turing machine over
`{a, b}` (mirroring the $O(n^2)$ palindrome TM benchmarked in Section 4, line 487 of Ori Roth,
*Python Type Hints are Turing Complete*, `arXiv:2208.14755`) and verifies concrete positive and
negative execution and subtyping witnesses.

It also establishes concrete joint non-vacuity witnesses inhabiting every decision problem
(`PythonSubtypingHolds`, `PythonDeclSubtypingHolds`, `PurePythonSubtypingHolds`,
`PurePythonDeclSubtypingHolds`) and their negations, both on the concrete palindrome subtyping
machine and on the fixed universal class tables `universalClassTable` and
`universalPureClassTable`.

## Main definitions

* `PalSym`, `PalState`, `palindromeTM`: concrete 7-state, 3-symbol palindrome recognizer over
  `{a, b}` (with erasure marker `erased`).
* `palindromeProgram`, `palindromePureProgram`: concrete `SubtypingProgram ℕ` instances
  encoding `palindromeTM` on arbitrary input words.

## Main results

* `palindromeTM_acceptsIn_nil`, `palindromeTM_acceptsIn_a`, `palindromeTM_acceptsIn_aba`,
  `palindromeTM_acceptsIn_abba`: concrete acceptance runs on `[]`, `[a]`, `[a, b, a]`, and
  `[a, b, b, a]`.
* `palindromeTM_rejectsIn_ab`, `palindromeTM_rejectsIn_ba`: concrete rejection runs on
  non-palindromes `[a, b]` and `[b, a]`.
* `palindrome_aba_realtime_steps`, `palindrome_abba_realtime_steps`: explicit real-time
  subtyping deduction bounds (`3t + 3 ≤ n ≤ 8t + 3`).
* `palindrome_ab_not_algSubAny`, `palindrome_ab_not_declSub`, `palindrome_ab_not_algSubPure`:
  concrete non-subtyping witnesses for rejected inputs.
* `palindromeProgram_aba_holds`, `palindromeProgram_ab_not_holds`,
  `palindromePureProgram_aba_holds`, `palindromePureProgram_ab_not_holds`,
  `universal_holds_on_zero`, `universal_not_holds_on_diverge`: joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2208_14755

/-! ## Concrete Palindrome Turing Machine (Section 4, line 487) -/

/-- Tape alphabet `{a, b, erased}` for the palindrome recognizer over `{a, b}`. -/
inductive PalSym : Type
  /-- Input symbol `a`. -/
  | a
  /-- Input symbol `b`. -/
  | b
  /-- Matched/erased cell marker. -/
  | erased
  deriving DecidableEq, Repr

/-- Equivalence placing `PalSym` into `Fin 3` for `Fintype`. -/
def PalSym.equivFin : PalSym ≃ Fin 3 where
  toFun
    | .a => 0
    | .b => 1
    | .erased => 2
  invFun
    | ⟨0, _⟩ => .a
    | ⟨1, _⟩ => .b
    | ⟨2, _⟩ => .erased
  left_inv x := by cases x <;> rfl
  right_inv i := by
    rcases i with ⟨n, hn⟩
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | n + 3 => omega

instance instFintypePalSym : Fintype PalSym :=
  Fintype.ofEquiv (Fin 3) PalSym.equivFin.symm

/-- Control states of the concrete palindrome recognizer `palindromeTM`. -/
inductive PalState : Type
  /-- Read the leftmost unmarked symbol (or accept if all matched). -/
  | start
  /-- Scan right to find the rightmost unmarked symbol to match `a`. -/
  | scanRightA
  /-- Scan right to find the rightmost unmarked symbol to match `b`. -/
  | scanRightB
  /-- Verify the rightmost unmarked symbol is `a` (or already `erased` for odd length). -/
  | checkRightA
  /-- Verify the rightmost unmarked symbol is `b` (or already `erased` for odd length). -/
  | checkRightB
  /-- Sweep left back to the left erasure boundary. -/
  | returnLeft
  /-- Accepting halt state `q_h`. -/
  | halt
  deriving DecidableEq, Repr

/-- Equivalence placing `PalState` into `Fin 7` for `Fintype`. -/
def PalState.equivFin : PalState ≃ Fin 7 where
  toFun
    | .start => 0
    | .scanRightA => 1
    | .scanRightB => 2
    | .checkRightA => 3
    | .checkRightB => 4
    | .returnLeft => 5
    | .halt => 6
  invFun
    | ⟨0, _⟩ => .start
    | ⟨1, _⟩ => .scanRightA
    | ⟨2, _⟩ => .scanRightB
    | ⟨3, _⟩ => .checkRightA
    | ⟨4, _⟩ => .checkRightB
    | ⟨5, _⟩ => .returnLeft
    | ⟨6, _⟩ => .halt
  left_inv q := by cases q <;> rfl
  right_inv i := by
    rcases i with ⟨n, hn⟩
    match n with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 => rfl
    | 6 => rfl
    | n + 7 => omega

instance instFintypePalState : Fintype PalState :=
  Fintype.ofEquiv (Fin 7) PalState.equivFin.symm

/-- Concrete $O(n^2)$ palindrome-recognizing `RothTM` over `{a, b}` (Section 4, line 487).
Mismatches (`checkRightA` on `b`, `checkRightB` on `a`) return `none`, causing rejection. -/
@[expose] def palindromeTM : RothTM PalState PalSym where
  init := .start
  halt := .halt
  delta
    | .start, none => some (.halt, .erased, .right)
    | .start, some .erased => some (.halt, .erased, .right)
    | .start, some .a => some (.scanRightA, .erased, .right)
    | .start, some .b => some (.scanRightB, .erased, .right)
    | .scanRightA, some .a => some (.scanRightA, .a, .right)
    | .scanRightA, some .b => some (.scanRightA, .b, .right)
    | .scanRightA, some .erased => some (.checkRightA, .erased, .left)
    | .scanRightA, none => some (.checkRightA, .erased, .left)
    | .scanRightB, some .a => some (.scanRightB, .a, .right)
    | .scanRightB, some .b => some (.scanRightB, .b, .right)
    | .scanRightB, some .erased => some (.checkRightB, .erased, .left)
    | .scanRightB, none => some (.checkRightB, .erased, .left)
    | .checkRightA, some .a => some (.returnLeft, .erased, .left)
    | .checkRightA, some .erased => some (.halt, .erased, .right)
    | .checkRightA, none => some (.halt, .erased, .right)
    | .checkRightA, some .b => none
    | .checkRightB, some .b => some (.returnLeft, .erased, .left)
    | .checkRightB, some .erased => some (.halt, .erased, .right)
    | .checkRightB, none => some (.halt, .erased, .right)
    | .checkRightB, some .a => none
    | .returnLeft, some .a => some (.returnLeft, .a, .left)
    | .returnLeft, some .b => some (.returnLeft, .b, .left)
    | .returnLeft, some .erased => some (.start, .erased, .right)
    | .returnLeft, none => some (.start, .erased, .right)
    | .halt, _ => none
  delta_halt _ := rfl

/-! ## Concrete Execution Witnesses (Accepting & Rejecting Runs) -/

theorem palindromeTM_acceptsIn_nil : palindromeTM.AcceptsIn 1 [] := by
  rw [RothTM.acceptsIn_iff]
  exact ⟨⟨.halt, [.erased], none, []⟩, .succ rfl (.zero _), rfl⟩

theorem palindromeTM_acceptsIn_a : palindromeTM.AcceptsIn 3 [.a] := by
  rw [RothTM.acceptsIn_iff]
  exact ⟨⟨.halt, [.erased], some .erased, []⟩,
    .succ rfl (.succ rfl (.succ rfl (.zero _))), rfl⟩

theorem palindromeTM_acceptsIn_aba : palindromeTM.AcceptsIn 10 [.a, .b, .a] := by
  rw [RothTM.acceptsIn_iff]
  refine ⟨⟨.halt, [.erased, .erased], some .erased, [.erased]⟩, ?_, rfl⟩
  exact .succ rfl (.succ rfl (.succ rfl (.succ rfl (.succ rfl
    (.succ rfl (.succ rfl (.succ rfl (.succ rfl (.succ rfl (.zero _))))))))))

theorem palindromeTM_acceptsIn_abba : palindromeTM.AcceptsIn 15 [.a, .b, .b, .a] := by
  rw [RothTM.acceptsIn_iff]
  refine ⟨⟨.halt, [.erased, .erased, .erased], some .erased, [.erased]⟩, ?_, rfl⟩
  exact .succ rfl (.succ rfl (.succ rfl (.succ rfl (.succ rfl
    (.succ rfl (.succ rfl (.succ rfl (.succ rfl (.succ rfl
      (.succ rfl (.succ rfl (.succ rfl (.succ rfl (.succ rfl (.zero _)))))))))))))))

theorem palindromeTM_rejectsIn_ab : palindromeTM.RejectsIn 3 [.a, .b] := by
  rw [RothTM.rejectsIn_iff]
  refine ⟨⟨.checkRightA, [.erased], some .b, [.erased]⟩, ?_, by decide, rfl⟩
  exact .succ rfl (.succ rfl (.succ rfl (.zero _)))

theorem palindromeTM_rejectsIn_ba : palindromeTM.RejectsIn 3 [.b, .a] := by
  rw [RothTM.rejectsIn_iff]
  refine ⟨⟨.checkRightB, [.erased], some .a, [.erased]⟩, ?_, by decide, rfl⟩
  exact .succ rfl (.succ rfl (.succ rfl (.zero _)))

/-! ## Real-Time Subtyping Machine Witnesses on `palindromeTM` -/

theorem palindromeClassTable_isPythonValid :
    (rtClassTable palindromeTM).IsPythonValid :=
  rtClassTable_isPythonValid palindromeTM

theorem palindromePureClassTable_isPythonValid :
    (rtPureClassTable palindromeTM).IsPythonValid :=
  (rtPureClassTable_isPythonValid palindromeTM).1

theorem palindromePureClassTable_isWildcardFree :
    (rtPureClassTable palindromeTM).IsWildcardFree :=
  (rtPureClassTable_isPythonValid palindromeTM).2

theorem palindromeClassTable_isExpansive :
    (rtClassTable palindromeTM).IsExpansive :=
  rtClassTableOfMode_isExpansive .wildcard palindromeTM
    (fun q => Finset.mem_toList.mpr (Finset.mem_univ q))

theorem palindrome_aba_realtime_steps :
    ∃ n, 33 ≤ n ∧ n ≤ 83 ∧
      AlgSubAnySteps (rtClassTable palindromeTM) n
        (rtInitialQuery palindromeTM [.a, .b, .a]).1
        (rtInitialQuery palindromeTM [.a, .b, .a]).2 :=
  rt_realtime_bound palindromeTM palindromeTM_acceptsIn_aba

theorem palindrome_abba_realtime_steps :
    ∃ n, 48 ≤ n ∧ n ≤ 123 ∧
      AlgSubAnySteps (rtClassTable palindromeTM) n
        (rtInitialQuery palindromeTM [.a, .b, .b, .a]).1
        (rtInitialQuery palindromeTM [.a, .b, .b, .a]).2 :=
  rt_realtime_bound palindromeTM palindromeTM_acceptsIn_abba

theorem palindrome_aba_algSubAny :
    AlgSubAny (rtClassTable palindromeTM)
      (rtInitialQuery palindromeTM [.a, .b, .a]).1
      (rtInitialQuery palindromeTM [.a, .b, .a]).2 :=
  (rt_accepts_iff_algSubAny palindromeTM [.a, .b, .a]).mp
    ((RothTM.accepts_iff _ _).mpr ⟨10, palindromeTM_acceptsIn_aba⟩)

theorem palindrome_aba_declSub :
    DeclSub (rtClassTable palindromeTM)
      (rtInitialQuery palindromeTM [.a, .b, .a]).1
      (rtInitialQuery palindromeTM [.a, .b, .a]).2 :=
  (rt_accepts_iff_declSub palindromeTM [.a, .b, .a]).mp
    ((RothTM.accepts_iff _ _).mpr ⟨10, palindromeTM_acceptsIn_aba⟩)

theorem palindrome_aba_algSubPure :
    AlgSubPure (rtPureClassTable palindromeTM)
      (rtInitialQuery palindromeTM [.a, .b, .a]).1
      (rtInitialQuery palindromeTM [.a, .b, .a]).2 :=
  (rt_pure_accepts_iff_algSubPure palindromeTM [.a, .b, .a]).mp
    ((RothTM.accepts_iff _ _).mpr ⟨10, palindromeTM_acceptsIn_aba⟩)

theorem palindrome_aba_declSubPure :
    DeclSubPure (rtPureClassTable palindromeTM)
      (rtInitialQuery palindromeTM [.a, .b, .a]).1
      (rtInitialQuery palindromeTM [.a, .b, .a]).2 :=
  (rt_pure_accepts_iff_declSubPure palindromeTM [.a, .b, .a]).mp
    ((RothTM.accepts_iff _ _).mpr ⟨10, palindromeTM_acceptsIn_aba⟩)

theorem palindrome_ab_not_algSubAny :
    ¬ AlgSubAny (rtClassTable palindromeTM)
      (rtInitialQuery palindromeTM [.a, .b]).1
      (rtInitialQuery palindromeTM [.a, .b]).2 := by
  rw [← rt_accepts_iff_algSubAny]
  exact palindromeTM.not_accepts_of_rejectsIn palindromeTM_rejectsIn_ab

theorem palindrome_ab_not_declSub :
    ¬ DeclSub (rtClassTable palindromeTM)
      (rtInitialQuery palindromeTM [.a, .b]).1
      (rtInitialQuery palindromeTM [.a, .b]).2 := by
  rw [← rt_accepts_iff_declSub]
  exact palindromeTM.not_accepts_of_rejectsIn palindromeTM_rejectsIn_ab

theorem palindrome_ab_not_algSubPure :
    ¬ AlgSubPure (rtPureClassTable palindromeTM)
      (rtInitialQuery palindromeTM [.a, .b]).1
      (rtInitialQuery palindromeTM [.a, .b]).2 := by
  rw [← rt_pure_accepts_iff_algSubPure]
  exact palindromeTM.not_accepts_of_rejectsIn palindromeTM_rejectsIn_ab

theorem palindrome_ab_not_declSubPure :
    ¬ DeclSubPure (rtPureClassTable palindromeTM)
      (rtInitialQuery palindromeTM [.a, .b]).1
      (rtInitialQuery palindromeTM [.a, .b]).2 := by
  rw [← rt_pure_accepts_iff_declSubPure]
  exact palindromeTM.not_accepts_of_rejectsIn palindromeTM_rejectsIn_ab

/-! ## Joint Non-Vacuity Witnesses on `SubtypingProgram ℕ` -/

/-- Injective encoding of `RTClass PalState PalSym` into `ℕ`. -/
noncomputable def palClassCode : RTClass PalState PalSym → ℕ :=
  fun c => (Fintype.equivFin (RTClass PalState PalSym) c).val

theorem palClassCode_injective : Function.Injective palClassCode := by
  intro c₁ c₂ h
  exact (Fintype.equivFin (RTClass PalState PalSym)).injective (Fin.ext h)

/-- Concrete PEP-484-valid `SubtypingProgram ℕ` encoding `palindromeTM` on word `w`. -/
noncomputable def palindromeProgram (w : List PalSym) : SubtypingProgram ℕ :=
  ⟨(rtClassTable palindromeTM).map palClassCode,
   (rtInitialQuery palindromeTM w).1.map palClassCode,
   (rtInitialQuery palindromeTM w).2.map palClassCode⟩

/-- Concrete wildcard-free `SubtypingProgram ℕ` encoding `palindromeTM` on word `w`. -/
noncomputable def palindromePureProgram (w : List PalSym) : SubtypingProgram ℕ :=
  ⟨(rtPureClassTable palindromeTM).map palClassCode,
   (rtInitialQuery palindromeTM w).1.map palClassCode,
   (rtInitialQuery palindromeTM w).2.map palClassCode⟩

private theorem ty_wf_map {C D : Type*} (f : C → D) {T : Ty C} (h : T.IsWildcardFree) :
    (T.map f).IsWildcardFree := by
  induction T with
  | any => cases h
  | base _ => trivial
  | app _ _ ih => exact ih h

theorem palindromeProgram_aba_holds :
    PythonSubtypingHolds (palindromeProgram [.a, .b, .a]) := by
  rw [pythonSubtypingHolds_iff]
  refine ⟨ClassTable.map_isPythonValid palClassCode_injective
      palindromeClassTable_isPythonValid, ?_⟩
  exact (algSubAny_map_iff palClassCode_injective _ _ _).mpr palindrome_aba_algSubAny

theorem palindromeProgram_ab_not_holds :
    (palindromeProgram [.a, .b]).table.IsPythonValid ∧
      ¬ PythonSubtypingHolds (palindromeProgram [.a, .b]) := by
  refine ⟨ClassTable.map_isPythonValid palClassCode_injective
      palindromeClassTable_isPythonValid, ?_⟩
  rw [pythonSubtypingHolds_iff]
  rintro ⟨_, hsub⟩
  exact palindrome_ab_not_algSubAny ((algSubAny_map_iff palClassCode_injective _ _ _).mp hsub)

theorem palindromePureProgram_aba_holds :
    PurePythonSubtypingHolds (palindromePureProgram [.a, .b, .a]) := by
  rw [purePythonSubtypingHolds_iff]
  obtain ⟨hS, hT⟩ := rtInitialQuery_isWildcardFree palindromeTM [.a, .b, .a]
  refine ⟨ClassTable.map_isPythonValid palClassCode_injective
      palindromePureClassTable_isPythonValid,
    (SubtypingProgram.isWildcardFree_iff _).mpr
      ⟨ClassTable.map_isWildcardFree palindromePureClassTable_isWildcardFree,
        ty_wf_map _ hS, ty_wf_map _ hT⟩,
    (algSubPure_map_iff palClassCode_injective _ _ _).mpr palindrome_aba_algSubPure⟩

theorem palindromePureProgram_ab_not_holds :
    (palindromePureProgram [.a, .b]).table.IsPythonValid ∧
      (palindromePureProgram [.a, .b]).IsWildcardFree ∧
      ¬ PurePythonSubtypingHolds (palindromePureProgram [.a, .b]) := by
  obtain ⟨hS, hT⟩ := rtInitialQuery_isWildcardFree palindromeTM [.a, .b]
  refine ⟨ClassTable.map_isPythonValid palClassCode_injective
      palindromePureClassTable_isPythonValid,
    (SubtypingProgram.isWildcardFree_iff _).mpr
      ⟨ClassTable.map_isWildcardFree palindromePureClassTable_isWildcardFree,
        ty_wf_map _ hS, ty_wf_map _ hT⟩, ?_⟩
  rw [purePythonSubtypingHolds_iff]
  rintro ⟨_, _, hsub⟩
  exact palindrome_ab_not_algSubPure ((algSubPure_map_iff palClassCode_injective _ _ _).mp hsub)

/-! ## Joint Non-Vacuity Witnesses on the Fixed Universal Tables -/

/-- Non-vacuity positive witness on the universal table: `Nat.Partrec.Code.zero` halts on `0`,
so its reduction satisfies `PythonSubtypingHolds`, `PythonDeclSubtypingHolds`,
`PurePythonSubtypingHolds`, and `PurePythonDeclSubtypingHolds`. -/
theorem universal_holds_on_zero :
    PythonSubtypingHolds (rtReduction Nat.Partrec.Code.zero) ∧
      PythonDeclSubtypingHolds (rtReduction Nat.Partrec.Code.zero) ∧
      PurePythonSubtypingHolds (rtPureReduction Nat.Partrec.Code.zero) ∧
      PurePythonDeclSubtypingHolds (rtPureReduction Nat.Partrec.Code.zero) := by
  have hdom : (Nat.Partrec.Code.zero.eval 0).Dom := Part.some_dom 0
  exact ⟨(eval_dom_iff_rtReduction_holds _).mp hdom,
    (eval_dom_iff_rtReduction_declHolds _).mp hdom,
    (eval_dom_iff_rtPureReduction_holds _).mp hdom,
    (eval_dom_iff_rtPureReduction_declHolds _).mp hdom⟩

/-- Non-vacuity negative witness on the universal table: `rfind' succ` never terminates on `0`,
so its reduction fails `PythonSubtypingHolds` and `PurePythonSubtypingHolds`. -/
theorem universal_not_holds_on_diverge :
    ¬ PythonSubtypingHolds (rtReduction (Nat.Partrec.Code.rfind' Nat.Partrec.Code.succ)) ∧
      ¬ PurePythonSubtypingHolds
          (rtPureReduction (Nat.Partrec.Code.rfind' Nat.Partrec.Code.succ)) := by
  have hndom : ¬ ((Nat.Partrec.Code.rfind' Nat.Partrec.Code.succ).eval 0).Dom := by
    intro hdom
    simp only [Nat.Partrec.Code.eval, Part.map_Dom] at hdom
    obtain ⟨n, hn⟩ := Part.dom_iff_mem.mp hdom
    have htrue := (Nat.mem_rfind.mp hn).1
    simp at htrue
  exact ⟨fun h => hndom ((eval_dom_iff_rtReduction_holds _).mpr h),
    fun h => hndom ((eval_dom_iff_rtPureReduction_holds _).mpr h)⟩

end Papers.arxiv_2208_14755
