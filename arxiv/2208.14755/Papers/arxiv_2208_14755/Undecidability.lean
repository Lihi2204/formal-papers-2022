module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ori Roth, "Python Type Hints are Turing
   Complete", arXiv:2208.14755, https://arxiv.org/abs/2208.14755. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14755.RealTimeSimulation
public import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Universal
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce

import Mathlib.Computability.Primrec.List
import Mathlib.Data.Set.Finite.Basic

/-!
# Undecidability and Turing Completeness of Python Type Hints (Sections 2 & 3)

This module proves the main undecidability and Turing-completeness theorems of Ori Roth,
*Python Type Hints are Turing Complete* (`arXiv:2208.14755`), by combining the real-time
subtyping machine simulation (`RealTimeSimulation.lean`) with the universal finite-state
Post–Turing machine `Turing.TM0.Universal.M₀'` from `CslibFrontier` and Mathlib's
unsolvability of the Halting Problem (`ComputablePred.halting_problem`).

We establish primitive recursive many-one reductions (`≤₀`) from the Halting Problem to:
1. PEP 484 algorithmic nominal subtyping (`PythonSubtypingHolds`, using `AlgSubAny`);
2. Full declarative nominal subtyping with transitivity (`PythonDeclSubtypingHolds`, `DeclSub`);
3. Wildcard-free (`Any`-free) algorithmic and declarative nominal subtyping
   (`PurePythonSubtypingHolds`, `PurePythonDeclSubtypingHolds`, Section 3, lines 470–472);
4. Fixed-class-table query subtyping for a single universal PEP-484-valid class hierarchy
   (`universalClassTable` and `universalPureClassTable`).

We also prove that every real-time class table `Δ_M` is expansively recursive (`IsExpansive`).

## Main definitions

* `PythonSubtypingHolds`, `PythonDeclSubtypingHolds`, `PurePythonSubtypingHolds`,
  `PurePythonDeclSubtypingHolds`: formal decision problems on `SubtypingProgram ℕ`.
* `universalRothTM`: universal `RothTM` simulating `Turing.TM0.Universal.M₀'`.
* `universalClassTable`, `universalPureClassTable`: fixed PEP-484-valid universal class
  tables over `ℕ` (wildcard and wildcard-free).
* `rtQueryReduction`, `rtReduction`, `rtPureReduction`: primitive recursive reductions from
  `Nat.Partrec.Code` to query pairs and `SubtypingProgram ℕ`.

## Main results

* `rtClassTableOfMode_isExpansive`, `universalClassTable_isExpansive`: expansiveness of the
  real-time class hierarchy.
* `halting_manyOneReducible_pythonSubtyping`, `not_computablePred_pythonSubtyping`:
  undecidability of Python nominal subtyping (`AlgSubAny`).
* `halting_manyOneReducible_pythonDeclSubtyping`, `not_computablePred_pythonDeclSubtyping`:
  undecidability of declarative Python nominal subtyping (`DeclSub` with transitivity).
* `halting_manyOneReducible_purePythonSubtyping`, `not_computablePred_purePythonSubtyping`,
  `not_computablePred_purePythonDeclSubtyping`: undecidability without `Any` (`?`).
* `not_computablePred_fixedTable_algSubAny`, `not_computablePred_fixedTable_declSub`,
  `not_computablePred_fixedTable_algSubPure`, `not_computablePred_fixedTable_declSubPure`:
  undecidability of query subtyping over a single fixed universal class table.
-/

public section

namespace Papers.arxiv_2208_14755

universe u v

/-! ## Decision Problems for Python Nominal Subtyping -/

/-- The PEP 484 algorithmic nominal subtyping decision problem: given a program `(Δ, S, T)`
with class names in `ℕ`, does `Δ` satisfy PEP 484 validity and `Δ ⊢_alg S <: T`? -/
def PythonSubtypingHolds (P : SubtypingProgram ℕ) : Prop :=
  P.table.IsPythonValid ∧ AlgSubAny P.table P.lhs P.rhs

theorem pythonSubtypingHolds_iff (P : SubtypingProgram ℕ) :
    PythonSubtypingHolds P ↔ P.table.IsPythonValid ∧ AlgSubAny P.table P.lhs P.rhs :=
  Iff.rfl

/-- The declarative nominal subtyping decision problem (with explicit transitivity): given
`(Δ, S, T)`, does `Δ` satisfy PEP 484 validity and `Δ ⊢_decl S <: T`? -/
def PythonDeclSubtypingHolds (P : SubtypingProgram ℕ) : Prop :=
  P.table.IsPythonValid ∧ DeclSub P.table P.lhs P.rhs

theorem pythonDeclSubtypingHolds_iff (P : SubtypingProgram ℕ) :
    PythonDeclSubtypingHolds P ↔ P.table.IsPythonValid ∧ DeclSub P.table P.lhs P.rhs :=
  Iff.rfl

/-- The wildcard-free (`Any`-free) algorithmic nominal subtyping decision problem
(Section 3, lines 470–472). -/
def PurePythonSubtypingHolds (P : SubtypingProgram ℕ) : Prop :=
  P.table.IsPythonValid ∧ P.IsWildcardFree ∧ AlgSubPure P.table P.lhs P.rhs

theorem purePythonSubtypingHolds_iff (P : SubtypingProgram ℕ) :
    PurePythonSubtypingHolds P ↔
      P.table.IsPythonValid ∧ P.IsWildcardFree ∧ AlgSubPure P.table P.lhs P.rhs :=
  Iff.rfl

/-- The wildcard-free (`Any`-free) declarative nominal subtyping decision problem (with
explicit transitivity). -/
def PurePythonDeclSubtypingHolds (P : SubtypingProgram ℕ) : Prop :=
  P.table.IsPythonValid ∧ P.IsWildcardFree ∧ DeclSubPure P.table P.lhs P.rhs

theorem purePythonDeclSubtypingHolds_iff (P : SubtypingProgram ℕ) :
    PurePythonDeclSubtypingHolds P ↔
      P.table.IsPythonValid ∧ P.IsWildcardFree ∧ DeclSubPure P.table P.lhs P.rhs :=
  Iff.rfl

/-! ## Expansiveness of Real-Time Class Tables & Map Transport -/

private def rtGrow {Q : Type u} {Γ : Type v} : ℕ → Ty (RTClass Q Γ)
  | 0 => .app .buf (.base .endMark)
  | k + 1 => .app .buf (.app .blank (rtGrow k))

private theorem rtGrow_size {Q : Type u} {Γ : Type v} (k : ℕ) :
    (rtGrow (Q := Q) (Γ := Γ) k).size = 2 * k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rtGrow, Ty.size_app, ih]
    omega

private theorem rtGrow_injective {Q : Type u} {Γ : Type v} :
    Function.Injective (rtGrow (Q := Q) (Γ := Γ)) := by
  intro k₁ k₂ h
  have hs := congrArg Ty.size h
  rw [rtGrow_size, rtGrow_size] at hs
  omega

private theorem rtGrow_step {Q : Type u} {Γ : Type v} [DecidableEq Q]
    (mode : HaltMode) (M : RothTM Q Γ) {qs : List Q} {syms : List Γ}
    (hqs : ∀ q, q ∈ qs) (k : ℕ) :
    Relation.ReflTransGen (rtClassTableOfMode mode M qs syms).ExpStep
      (rtGrow k) (rtGrow (k + 1)) := by
  have hp := rt_hasParent_rule7 (mode := mode) (M := M) (syms := syms) hqs M.init .left
  cases k with
  | zero =>
    exact .head (.inherit hp) (.head .decomp (.head .decomp .refl))
  | succ k =>
    exact .head (.inherit hp) (.head .decomp (.head .decomp .refl))

private theorem rtGrow_reach {Q : Type u} {Γ : Type v} [DecidableEq Q]
    (mode : HaltMode) (M : RothTM Q Γ) {qs : List Q} {syms : List Γ}
    (hqs : ∀ q, q ∈ qs) (k : ℕ) :
    Relation.ReflTransGen (rtClassTableOfMode mode M qs syms).ExpStep
      (rtGrow 0) (rtGrow k) := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact Relation.ReflTransGen.trans ih (rtGrow_step mode M hqs k)

/-- Every real-time subtyping machine class table `Δ_M` (both wildcard and wildcard-free) is
expansively recursive: Rule (vii) (`N x : Q^{L#L} Q^{RL} N L_# N x`) generates infinitely
many distinct types in the inheritance/decomposition closure of `N[Z]`. -/
theorem rtClassTableOfMode_isExpansive {Q : Type u} {Γ : Type v} [DecidableEq Q]
    (mode : HaltMode) (M : RothTM Q Γ) {qs : List Q} {syms : List Γ}
    (hqs : ∀ q, q ∈ qs) :
    (rtClassTableOfMode mode M qs syms).IsExpansive := by
  rw [ClassTable.isExpansive_iff]
  refine ⟨rtGrow 0, ?_⟩
  exact Set.infinite_of_injective_forall_mem rtGrow_injective
    (fun k => rtGrow_reach mode M hqs k)

private theorem expStep_map {C : Type u} {D : Type v} {f : C → D}
    (hf : Function.Injective f) {Δ : ClassTable C} {S T : Ty C} (h : Δ.ExpStep S T) :
    (Δ.map f).ExpStep (S.map f) (T.map f) := by
  cases h with
  | inherit hp =>
    rw [← TypeExpr.subst_map]
    exact .inherit ((ClassTable.map_hasParent_iff hf Δ _ _).mpr hp)
  | @inheritBase _ P hp hnv =>
    have hsub : (P.map f).subst (.any : Ty D) = (P.subst .any).map f :=
      TypeExpr.subst_map f P .any
    rw [← hsub]
    exact .inheritBase ((ClassTable.map_hasParent_iff hf Δ _ _).mpr hp)
      (by simpa [TypeExpr.hasVar_map] using hnv)
  | decomp => exact .decomp

private theorem expReach_map {C : Type u} {D : Type v} {f : C → D}
    (hf : Function.Injective f) {Δ : ClassTable C} {S T : Ty C}
    (h : Relation.ReflTransGen Δ.ExpStep S T) :
    Relation.ReflTransGen (Δ.map f).ExpStep (S.map f) (T.map f) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (expStep_map hf hstep)

/-- Injectively relabeling class names preserves expansiveness of a class table. -/
theorem ClassTable.map_isExpansive {C : Type u} {D : Type v} {f : C → D}
    (hf : Function.Injective f) {Δ : ClassTable C} (hexp : Δ.IsExpansive) :
    (Δ.map f).IsExpansive := by
  rw [ClassTable.isExpansive_iff] at hexp ⊢
  rcases hexp with ⟨T₀, hinf⟩
  refine ⟨T₀.map f, fun hfin => hinf ?_⟩
  have hsub : Ty.map f '' { u | Relation.ReflTransGen Δ.ExpStep T₀ u } ⊆
      { u | Relation.ReflTransGen (Δ.map f).ExpStep (T₀.map f) u } := by
    rintro _ ⟨u, hu, rfl⟩
    exact expReach_map hf hu
  exact (hfin.subset hsub).of_finite_image (Ty.map_injective hf).injOn

private theorem ClassTable.map_noInvariant {C : Type u} {D : Type v} {f : C → D}
    {Δ : ClassTable C} (hno : Δ.NoInvariant) : (Δ.map f).NoInvariant := by
  rw [ClassTable.noInvariant_iff] at hno ⊢
  intro d hd
  rcases List.mem_map.mp hd with ⟨d₀, hd₀, rfl⟩
  exact hno d₀ hd₀

private theorem ty_isWildcardFree_map {C : Type u} {D : Type v} (f : C → D)
    {T : Ty C} (h : T.IsWildcardFree) : (T.map f).IsWildcardFree := by
  induction T with
  | any => cases h
  | base _ => trivial
  | app _ _ ih => exact ih h

private theorem declSub_map {C : Type u} {D : Type v} {f : C → D}
    (hf : Function.Injective f) {Δ : ClassTable C} {S T : Ty C}
    (h : DeclSub Δ S T) : DeclSub (Δ.map f) (S.map f) (T.map f) := by
  induction h with
  | refl T => exact .refl (T.map f)
  | bot T => exact .bot (T.map f)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | varCov hv _ ih => exact .varCov ((ClassTable.map_hasVariance_iff hf Δ _ _).mpr hv) ih
  | varContra hv _ ih => exact .varContra ((ClassTable.map_hasVariance_iff hf Δ _ _).mpr hv) ih
  | varInv hv _ _ ih₁ ih₂ =>
    exact .varInv ((ClassTable.map_hasVariance_iff hf Δ _ _).mpr hv) ih₁ ih₂
  | super U hp =>
    rw [← TypeExpr.subst_map]
    exact .super (U.map f) ((ClassTable.map_hasParent_iff hf Δ _ _).mpr hp)
  | @superBase _ P hp hnv =>
    have hsub : (P.map f).subst (.any : Ty D) = (P.subst .any).map f :=
      TypeExpr.subst_map f P .any
    rw [← hsub]
    exact .superBase ((ClassTable.map_hasParent_iff hf Δ _ _).mpr hp)
      (by simpa [TypeExpr.hasVar_map] using hnv)

/-! ## Primitive Recursive Half-Tape Encoding -/

private def encodeHalfChain {Q : Type u} {Γ : Type v} (f : RTClass Q Γ → ℕ) :
    List Γ → List ℕ :=
  List.foldr (fun a acc => f (.sym a) :: f .buf :: acc) [f .blank, f .buf]

private theorem encodeHalf_map_eq_applyChain {Q : Type u} {Γ : Type v}
    (f : RTClass Q Γ → ℕ) (w : List Γ) :
    (encodeHalf (Q := Q) w).map f = Ty.applyChain (encodeHalfChain f w) (.base (f .endMark)) := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    simp only [encodeHalf_cons, Ty.map_app, encodeHalfChain, List.foldr_cons, Ty.applyChain_cons]
    rw [← encodeHalfChain, ← ih]

private theorem primrec_encodeHalfChain {Q : Type*} {Γ : Type*}
    [Finite Γ] [Primcodable Γ] (f : RTClass Q Γ → ℕ) :
    Primrec (encodeHalfChain f) := by
  have hf : Primrec (fun a : Γ => f (.sym a)) := Primrec.dom_finite _
  have hstep : Primrec₂ (fun (_ : List Γ) (p : Γ × List ℕ) => f (.sym p.1) :: f .buf :: p.2) :=
    (Primrec.list_cons.comp
      (hf.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.const (f .buf))
        (Primrec.snd.comp Primrec.snd))).to₂
  exact Primrec.list_foldr Primrec.id (Primrec.const [f .blank, f .buf]) hstep

private theorem primrec_encodeHalf_map {Q : Type*} {Γ : Type*}
    [Finite Γ] [Primcodable Γ] (f : RTClass Q Γ → ℕ) :
    Primrec (fun w : List Γ => (encodeHalf (Q := Q) w).map f) := by
  refine ((primrec_ty_applyChain_base (f .endMark)).comp (primrec_encodeHalfChain f)).of_eq ?_
  intro w
  exact (encodeHalf_map_eq_applyChain f w).symm

/-! ## Universal Real-Time Subtyping Machine -/

/-- State space of the universal finite-state `TM0` machine from `CslibFrontier`. -/
abbrev UnivTM0State : Type :=
  (Turing.TM0.Universal.S₀ : Set (Turing.TM1to0.Λ' Turing.TM0.Universal.M₁))

/-- Tape alphabet of the universal finite-state `TM0` machine from `CslibFrontier`. -/
abbrev UnivTM0Sym : Type :=
  Turing.TM2to1.Γ' Turing.PartrecToTM2.K' fun _ => Turing.PartrecToTM2.Γ'

/-- The universal `RothTM` simulating `Turing.TM0.Universal.M₀'`. -/
noncomputable def universalRothTM : RothTM (RothTM.TM0State UnivTM0State) UnivTM0Sym :=
  RothTM.ofTM0 Turing.TM0.Universal.M₀'

/-- Class-name space of the universal real-time subtyping machine. -/
abbrev UnivRTClass : Type :=
  RTClass (RothTM.TM0State UnivTM0State) UnivTM0Sym

/-- Injective encoding of the finitely many classes of `universalRothTM` into `ℕ`. -/
noncomputable def univClassCode : UnivRTClass → ℕ :=
  fun c => (Fintype.equivFin UnivRTClass c).val

theorem univClassCode_injective : Function.Injective univClassCode := by
  intro c₁ c₂ h
  exact (Fintype.equivFin UnivRTClass).injective (Fin.ext h)

private noncomputable def univRawTable (mode : HaltMode) : ClassTable UnivRTClass :=
  let _ : DecidableEq UnivTM0State := Classical.decEq UnivTM0State
  rtClassTableOfMode mode universalRothTM
    (Finset.univ : Finset (RothTM.TM0State UnivTM0State)).toList
    (Finset.univ : Finset UnivTM0Sym).toList

/-- The fixed universal PEP-484-valid Python class table (with Table 1 rule (x) wildcard `Any`)
whose class names are natural numbers. -/
noncomputable def universalClassTable : ClassTable ℕ :=
  (univRawTable .wildcard).map univClassCode

/-- The fixed universal wildcard-free (`Any`-free) PEP-484-valid Python class table
(Section 3, lines 470–472) whose class names are natural numbers. -/
noncomputable def universalPureClassTable : ClassTable ℕ :=
  (univRawTable .pure).map univClassCode

/-- The fixed universal initial LHS type `Q_I^R[L_#[N[Z]]]` mapped to `ℕ`. -/
noncomputable def universalInitLHS : Ty ℕ :=
  (Ty.app (.state universalRothTM.init .right) (encodeHalf ([] : List UnivTM0Sym))).map
    univClassCode

theorem universalClassTable_isPythonValid : universalClassTable.IsPythonValid := by
  let : DecidableEq UnivTM0State := Classical.decEq UnivTM0State
  let : DecidableEq UnivTM0Sym := Classical.decEq UnivTM0Sym
  have hvalid : (univRawTable .wildcard).IsPythonValid :=
    rtClassTableOfMode_isPythonValid .wildcard universalRothTM
      (Finset.nodup_toList _) (fun q => Finset.mem_toList.mpr (Finset.mem_univ q))
      (Finset.nodup_toList _) (fun a => Finset.mem_toList.mpr (Finset.mem_univ a))
  exact ClassTable.map_isPythonValid univClassCode_injective hvalid

theorem universalPureClassTable_isPythonValid : universalPureClassTable.IsPythonValid := by
  let : DecidableEq UnivTM0State := Classical.decEq UnivTM0State
  let : DecidableEq UnivTM0Sym := Classical.decEq UnivTM0Sym
  have hvalid : (univRawTable .pure).IsPythonValid :=
    rtClassTableOfMode_isPythonValid .pure universalRothTM
      (Finset.nodup_toList _) (fun q => Finset.mem_toList.mpr (Finset.mem_univ q))
      (Finset.nodup_toList _) (fun a => Finset.mem_toList.mpr (Finset.mem_univ a))
  exact ClassTable.map_isPythonValid univClassCode_injective hvalid

theorem universalPureClassTable_isWildcardFree : universalPureClassTable.IsWildcardFree := by
  let : DecidableEq UnivTM0State := Classical.decEq UnivTM0State
  have hwf : (univRawTable .pure).IsWildcardFree :=
    rtPureClassTableOf_isWildcardFree universalRothTM _ _
  exact ClassTable.map_isWildcardFree hwf

theorem universalClassTable_isExpansive : universalClassTable.IsExpansive := by
  let : DecidableEq UnivTM0State := Classical.decEq UnivTM0State
  have hexp : (univRawTable .wildcard).IsExpansive :=
    rtClassTableOfMode_isExpansive .wildcard universalRothTM
      (fun q => Finset.mem_toList.mpr (Finset.mem_univ q))
  exact ClassTable.map_isExpansive univClassCode_injective hexp

theorem universalPureClassTable_isExpansive : universalPureClassTable.IsExpansive := by
  let : DecidableEq UnivTM0State := Classical.decEq UnivTM0State
  have hexp : (univRawTable .pure).IsExpansive :=
    rtClassTableOfMode_isExpansive .pure universalRothTM
      (fun q => Finset.mem_toList.mpr (Finset.mem_univ q))
  exact ClassTable.map_isExpansive univClassCode_injective hexp

private theorem universalClassTable_noInvariant : universalClassTable.NoInvariant := by
  let : DecidableEq UnivTM0State := Classical.decEq UnivTM0State
  exact ClassTable.map_noInvariant (rtClassTableOfMode_noInvariant .wildcard universalRothTM _ _)

private theorem universalPureClassTable_noInvariant : universalPureClassTable.NoInvariant := by
  let : DecidableEq UnivTM0State := Classical.decEq UnivTM0State
  exact ClassTable.map_noInvariant (rtClassTableOfMode_noInvariant .pure universalRothTM _ _)

/-! ## Primitive Recursive Reductions from the Halting Problem -/

/-- Query pair `(S_c, T_c)` for `c : Nat.Partrec.Code` over the fixed universal class table. -/
noncomputable def rtQueryReduction (c : Nat.Partrec.Code) : Ty ℕ × Ty ℕ :=
  (universalInitLHS,
    (encodeHalf (Q := RothTM.TM0State UnivTM0State)
      (Turing.TM0.Universal.input (Encodable.encode c))).map univClassCode)

/-- Full program reduction mapping `c : Nat.Partrec.Code` to a PEP-484-valid Python
subtyping program `(universalClassTable, S_c, T_c)`. -/
noncomputable def rtReduction (c : Nat.Partrec.Code) : SubtypingProgram ℕ :=
  ⟨universalClassTable, (rtQueryReduction c).1, (rtQueryReduction c).2⟩

/-- Wildcard-free program reduction mapping `c : Nat.Partrec.Code` to an `Any`-free
PEP-484-valid Python subtyping program `(universalPureClassTable, S_c, T_c)`. -/
noncomputable def rtPureReduction (c : Nat.Partrec.Code) : SubtypingProgram ℕ :=
  ⟨universalPureClassTable, (rtQueryReduction c).1, (rtQueryReduction c).2⟩

theorem primrec_rtQueryReduction : Primrec rtQueryReduction :=
  Primrec.pair (Primrec.const universalInitLHS)
    ((primrec_encodeHalf_map (Q := RothTM.TM0State UnivTM0State) univClassCode).comp
      (Turing.TM0.Universal.primrec_input.comp Primrec.encode))

theorem primrec_rtReduction : Primrec rtReduction :=
  primrec_subtypingProgram_mk (Primrec.const universalClassTable)
    (Primrec.fst.comp primrec_rtQueryReduction)
    (Primrec.snd.comp primrec_rtQueryReduction)

theorem primrec_rtPureReduction : Primrec rtPureReduction :=
  primrec_subtypingProgram_mk (Primrec.const universalPureClassTable)
    (Primrec.fst.comp primrec_rtQueryReduction)
    (Primrec.snd.comp primrec_rtQueryReduction)

private theorem rtQueryReduction_eq_map (c : Nat.Partrec.Code) :
    rtQueryReduction c =
      ((rtInitialQuery universalRothTM (Turing.TM0.Universal.input (Encodable.encode c))).1.map
        univClassCode,
       (rtInitialQuery universalRothTM (Turing.TM0.Universal.input (Encodable.encode c))).2.map
        univClassCode) := rfl

private theorem rtQueryReduction_isWildcardFree (c : Nat.Partrec.Code) :
    (rtQueryReduction c).1.IsWildcardFree ∧ (rtQueryReduction c).2.IsWildcardFree := by
  rw [rtQueryReduction_eq_map]
  obtain ⟨h₁, h₂⟩ := rtInitialQuery_isWildcardFree universalRothTM _
  exact ⟨ty_isWildcardFree_map _ h₁, ty_isWildcardFree_map _ h₂⟩

private theorem eval_dom_iff_universal_accepts (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔
      universalRothTM.Accepts (Turing.TM0.Universal.input (Encodable.encode c)) := by
  have h₁ : (Turing.TM0.eval Turing.TM0.Universal.M₀'
      (Turing.TM0.Universal.input (Encodable.encode c))).Dom ↔ (c.eval 0).Dom := by
    simpa [Denumerable.ofNat_encode] using
      Turing.TM0.Universal.eval_dom_iff (Encodable.encode c)
  exact h₁.symm.trans (RothTM.tm0_eval_dom_iff_accepts Turing.TM0.Universal.M₀' _)

theorem eval_dom_iff_fixedTable_algSubAny (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔
      AlgSubAny universalClassTable (rtQueryReduction c).1 (rtQueryReduction c).2 := by
  let : DecidableEq UnivTM0State := Classical.decEq UnivTM0State
  rw [eval_dom_iff_universal_accepts, rtQueryReduction_eq_map, universalClassTable]
  rw [algSubAny_map_iff univClassCode_injective]
  exact rt_accepts_iff_algSubAny_of
    (fun q => Finset.mem_toList.mpr (Finset.mem_univ q))
    (fun a => Finset.mem_toList.mpr (Finset.mem_univ a)) _

theorem eval_dom_iff_fixedTable_declSub (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔
      DeclSub universalClassTable (rtQueryReduction c).1 (rtQueryReduction c).2 := by
  let : DecidableEq UnivTM0State := Classical.decEq UnivTM0State
  let : DecidableEq UnivTM0Sym := Classical.decEq UnivTM0Sym
  constructor
  · intro hdom
    have hacc := (eval_dom_iff_universal_accepts c).mp hdom
    have hdecl := (rt_accepts_iff_declSub_of (M := universalRothTM)
      (Finset.nodup_toList _) (fun q => Finset.mem_toList.mpr (Finset.mem_univ q))
      (Finset.nodup_toList _) (fun a => Finset.mem_toList.mpr (Finset.mem_univ a)) _).mp hacc
    rw [rtQueryReduction_eq_map, universalClassTable]
    exact declSub_map univClassCode_injective hdecl
  · intro hdecl
    have hbot := (declSub_iff_algSubBot universalClassTable_isPythonValid
      universalClassTable_noInvariant _ _).mp hdecl
    exact (eval_dom_iff_fixedTable_algSubAny c).mpr (algSubBot_to_algSubAny hbot)

theorem eval_dom_iff_fixedTable_algSubPure (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔
      AlgSubPure universalPureClassTable (rtQueryReduction c).1 (rtQueryReduction c).2 := by
  let : DecidableEq UnivTM0State := Classical.decEq UnivTM0State
  rw [eval_dom_iff_universal_accepts, rtQueryReduction_eq_map, universalPureClassTable]
  rw [algSubPure_map_iff univClassCode_injective]
  exact rt_pure_accepts_iff_algSubPure_of
    (fun q => Finset.mem_toList.mpr (Finset.mem_univ q))
    (fun a => Finset.mem_toList.mpr (Finset.mem_univ a)) _

theorem eval_dom_iff_fixedTable_declSubPure (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔
      DeclSubPure universalPureClassTable (rtQueryReduction c).1 (rtQueryReduction c).2 := by
  obtain ⟨hS, hT⟩ := rtQueryReduction_isWildcardFree c
  rw [declSubPure_iff_algSubPure universalPureClassTable_isPythonValid
    universalPureClassTable_noInvariant universalPureClassTable_isWildcardFree hS hT]
  exact eval_dom_iff_fixedTable_algSubPure c

theorem eval_dom_iff_rtReduction_holds (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔ PythonSubtypingHolds (rtReduction c) := by
  rw [pythonSubtypingHolds_iff]
  exact ⟨fun h => ⟨universalClassTable_isPythonValid,
      (eval_dom_iff_fixedTable_algSubAny c).mp h⟩,
    fun ⟨_, h⟩ => (eval_dom_iff_fixedTable_algSubAny c).mpr h⟩

theorem eval_dom_iff_rtReduction_declHolds (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔ PythonDeclSubtypingHolds (rtReduction c) := by
  rw [pythonDeclSubtypingHolds_iff]
  exact ⟨fun h => ⟨universalClassTable_isPythonValid,
      (eval_dom_iff_fixedTable_declSub c).mp h⟩,
    fun ⟨_, h⟩ => (eval_dom_iff_fixedTable_declSub c).mpr h⟩

theorem eval_dom_iff_rtPureReduction_holds (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔ PurePythonSubtypingHolds (rtPureReduction c) := by
  rw [purePythonSubtypingHolds_iff]
  obtain ⟨hS, hT⟩ := rtQueryReduction_isWildcardFree c
  have hwf : (rtPureReduction c).IsWildcardFree :=
    (SubtypingProgram.isWildcardFree_iff _).mpr ⟨universalPureClassTable_isWildcardFree, hS, hT⟩
  exact ⟨fun h => ⟨universalPureClassTable_isPythonValid, hwf,
      (eval_dom_iff_fixedTable_algSubPure c).mp h⟩,
    fun ⟨_, _, h⟩ => (eval_dom_iff_fixedTable_algSubPure c).mpr h⟩

theorem eval_dom_iff_rtPureReduction_declHolds (c : Nat.Partrec.Code) :
    (c.eval 0).Dom ↔ PurePythonDeclSubtypingHolds (rtPureReduction c) := by
  rw [purePythonDeclSubtypingHolds_iff]
  obtain ⟨hS, hT⟩ := rtQueryReduction_isWildcardFree c
  have hwf : (rtPureReduction c).IsWildcardFree :=
    (SubtypingProgram.isWildcardFree_iff _).mpr ⟨universalPureClassTable_isWildcardFree, hS, hT⟩
  exact ⟨fun h => ⟨universalPureClassTable_isPythonValid, hwf,
      (eval_dom_iff_fixedTable_declSubPure c).mp h⟩,
    fun ⟨_, _, h⟩ => (eval_dom_iff_fixedTable_declSubPure c).mpr h⟩

/-! ## Headline Undecidability & Turing Completeness Theorems -/

/-- **Main Theorem (Section 2 & Section 3)**: The Halting Problem (`Nat.Partrec.Code.eval c 0`
terminates) is many-one reducible (`≤₀`) via a primitive recursive function to PEP 484
algorithmic nominal subtyping (`PythonSubtypingHolds`). -/
theorem halting_manyOneReducible_pythonSubtyping :
    (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀ PythonSubtypingHolds :=
  ⟨rtReduction, primrec_rtReduction.to_comp, eval_dom_iff_rtReduction_holds⟩

/-- **Python Subtyping is Undecidable** (Section 2, `section:python`): no computable predicate
decides `PythonSubtypingHolds`. -/
theorem not_computablePred_pythonSubtyping :
    ¬ ComputablePred PythonSubtypingHolds := fun h =>
  ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible halting_manyOneReducible_pythonSubtyping h)

/-- The Halting Problem is many-one reducible (`≤₀`) to full declarative Python nominal
subtyping with explicit transitivity (`PythonDeclSubtypingHolds`). -/
theorem halting_manyOneReducible_pythonDeclSubtyping :
    (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀ PythonDeclSubtypingHolds :=
  ⟨rtReduction, primrec_rtReduction.to_comp, eval_dom_iff_rtReduction_declHolds⟩

/-- **Declarative Python Subtyping (with Transitivity) is Undecidable**. -/
theorem not_computablePred_pythonDeclSubtyping :
    ¬ ComputablePred PythonDeclSubtypingHolds := fun h =>
  ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible halting_manyOneReducible_pythonDeclSubtyping h)

/-- **Wildcard-Free Reduction (Section 3, lines 470–472)**: The Halting Problem is many-one
reducible (`≤₀`) to wildcard-free (`Any`-free) Python nominal subtyping
(`PurePythonSubtypingHolds`). -/
theorem halting_manyOneReducible_purePythonSubtyping :
    (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀ PurePythonSubtypingHolds :=
  ⟨rtPureReduction, primrec_rtPureReduction.to_comp, eval_dom_iff_rtPureReduction_holds⟩

/-- **Wildcard-Free Python Subtyping is Undecidable** (`AlgSubPure`). -/
theorem not_computablePred_purePythonSubtyping :
    ¬ ComputablePred PurePythonSubtypingHolds := fun h =>
  ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible halting_manyOneReducible_purePythonSubtyping h)

/-- The Halting Problem is many-one reducible (`≤₀`) to wildcard-free declarative Python
nominal subtyping (`PurePythonDeclSubtypingHolds`). -/
theorem halting_manyOneReducible_purePythonDeclSubtyping :
    (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀ PurePythonDeclSubtypingHolds :=
  ⟨rtPureReduction, primrec_rtPureReduction.to_comp, eval_dom_iff_rtPureReduction_declHolds⟩

/-- **Wildcard-Free Declarative Python Subtyping (with Transitivity) is Undecidable**. -/
theorem not_computablePred_purePythonDeclSubtyping :
    ¬ ComputablePred PurePythonDeclSubtypingHolds := fun h =>
  ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible
      halting_manyOneReducible_purePythonDeclSubtyping h)

/-- **Fixed-Table Undecidability (`AlgSubAny`)**: subtyping queries over the single fixed
PEP-484-valid Python class table `universalClassTable` are already undecidable. -/
theorem not_computablePred_fixedTable_algSubAny :
    ¬ ComputablePred (fun q : Ty ℕ × Ty ℕ => AlgSubAny universalClassTable q.1 q.2) := by
  intro h
  have hred : (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀
      (fun q : Ty ℕ × Ty ℕ => AlgSubAny universalClassTable q.1 q.2) :=
    ⟨rtQueryReduction, primrec_rtQueryReduction.to_comp, eval_dom_iff_fixedTable_algSubAny⟩
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible hred h)

/-- **Fixed-Table Undecidability (`DeclSub`)**: declarative subtyping queries (with
transitivity) over the single fixed class table `universalClassTable` are undecidable. -/
theorem not_computablePred_fixedTable_declSub :
    ¬ ComputablePred (fun q : Ty ℕ × Ty ℕ => DeclSub universalClassTable q.1 q.2) := by
  intro h
  have hred : (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀
      (fun q : Ty ℕ × Ty ℕ => DeclSub universalClassTable q.1 q.2) :=
    ⟨rtQueryReduction, primrec_rtQueryReduction.to_comp, eval_dom_iff_fixedTable_declSub⟩
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible hred h)

/-- **Fixed-Table Wildcard-Free Undecidability (`AlgSubPure`)**: subtyping queries over the
single fixed `Any`-free class table `universalPureClassTable` are undecidable. -/
theorem not_computablePred_fixedTable_algSubPure :
    ¬ ComputablePred (fun q : Ty ℕ × Ty ℕ => AlgSubPure universalPureClassTable q.1 q.2) := by
  intro h
  have hred : (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀
      (fun q : Ty ℕ × Ty ℕ => AlgSubPure universalPureClassTable q.1 q.2) :=
    ⟨rtQueryReduction, primrec_rtQueryReduction.to_comp, eval_dom_iff_fixedTable_algSubPure⟩
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible hred h)

/-- **Fixed-Table Wildcard-Free Undecidability (`DeclSubPure`)**: declarative wildcard-free
subtyping queries over `universalPureClassTable` are undecidable. -/
theorem not_computablePred_fixedTable_declSubPure :
    ¬ ComputablePred (fun q : Ty ℕ × Ty ℕ => DeclSubPure universalPureClassTable q.1 q.2) := by
  intro h
  have hred : (fun c : Nat.Partrec.Code => (c.eval 0).Dom) ≤₀
      (fun q : Ty ℕ × Ty ℕ => DeclSubPure universalPureClassTable q.1 q.2) :=
    ⟨rtQueryReduction, primrec_rtQueryReduction.to_comp, eval_dom_iff_fixedTable_declSubPure⟩
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible hred h)

end Papers.arxiv_2208_14755
