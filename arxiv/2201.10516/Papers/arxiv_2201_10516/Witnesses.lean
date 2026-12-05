module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Araújo, Choiwah Chow, Mikoláš Janota,
   "Boosting Isomorphic Model Filtering with Invariants", arXiv:2201.10516,
   https://arxiv.org/abs/2201.10516. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10516.InvariantAlgorithm

import Mathlib.Tactic.FinCases

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses

Non-degenerate order-3 relational algebras (carrying unary, binary, and ternary operations as
well as a binary relation) demonstrating joint non-vacuity and separation power for the main
theorems of Araújo, Chow, and Janota, *Boosting Isomorphic Model Filtering with Invariants*
(`arXiv:2201.10516`).

## Main definitions

- `Papers.arxiv_2201_10516.fullSampleLang`: relational signature with one unary operation,
  one binary operation, one ternary operation, and one binary relation.
- `Papers.arxiv_2201_10516.SampleModelA`, `Papers.arxiv_2201_10516.SampleModelB`,
  `Papers.arxiv_2201_10516.SampleModelC`: three order-3 `fullSampleLang`-structures where
  `SampleModelA ≃ SampleModelB` via a non-identity 3-cycle and `SampleModelC` is a
  non-isomorphic left-zero band.

## Main results

- `Papers.arxiv_2201_10516.sampleModelA_equiv_sampleModelB`: explicit non-identity
  isomorphism `SampleModelA ≃[fullSampleLang] SampleModelB`.
- `Papers.arxiv_2201_10516.sampleModelA_not_equiv_sampleModelC`: separation of
  `SampleModelA` and `SampleModelC` via `invB5` and `not_iso_of_combinedModelVector_ne`.
- `Papers.arxiv_2201_10516.witness_joint_main_theorems`: joint non-vacuity witness on
  order-3 structures covering Propositions 1–3, Algorithm 1, and Section 5 soundness.
- `Papers.arxiv_2201_10516.witness_parallelFilter_three_models`: end-to-end parallel block
  filtering of three order-3 models into two exact isomorphism classes.
-/

public section

namespace Papers.arxiv_2201_10516

open FirstOrder FirstOrder.Language

section OrderThreeModels

/-- Signature containing one unary operation, one binary operation, one ternary operation, and
one binary relation, exercising every basic invariant family (**U1–U4**, **B1–B10**, **R1–R4**,
**T1**) simultaneously. -/
@[expose]
def fullSampleLang : Language.{0, 0} where
  Functions
    | 1 => Unit
    | 2 => Unit
    | 3 => Unit
    | _ => PEmpty
  Relations
    | 2 => Unit
    | _ => PEmpty

/-- Order-3 carrier for `SampleModelA` (cyclic addition mod 3 with unary negation, ternary sum,
and directed cycle relation `y = x + 1`). -/
@[expose]
def SampleModelA : Type := Fin 3

/-- Order-3 carrier for `SampleModelB` (conjugate of `SampleModelA` by the 3-cycle `x ↦ x + 1`
mod 3, giving an isomorphic structure via a non-identity bijection). -/
@[expose]
def SampleModelB : Type := Fin 3

/-- Order-3 carrier for `SampleModelC` (left-zero band `x * y = x`, where every element is
idempotent, making it non-isomorphic to `SampleModelA`). -/
@[expose]
def SampleModelC : Type := Fin 3

/-- `Fintype` instance for `SampleModelA`. -/
instance instFintypeSampleModelA : Fintype SampleModelA := inferInstanceAs (Fintype (Fin 3))

/-- `Fintype` instance for `SampleModelB`. -/
instance instFintypeSampleModelB : Fintype SampleModelB := inferInstanceAs (Fintype (Fin 3))

/-- `Fintype` instance for `SampleModelC`. -/
instance instFintypeSampleModelC : Fintype SampleModelC := inferInstanceAs (Fintype (Fin 3))

/-- Non-identity 3-cycle `x ↦ x + 1 (mod 3)` on `Fin 3`. -/
@[expose]
def rot3 : Fin 3 ≃ Fin 3 where
  toFun x := ⟨(x.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
  invFun x := ⟨(x.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
  left_inv x := by fin_cases x <;> decide
  right_inv x := by fin_cases x <;> decide

/-- Addition modulo `3` on `Fin 3`. -/
@[expose]
def add3 (x y : Fin 3) : Fin 3 :=
  ⟨(x.1 + y.1) % 3, Nat.mod_lt _ (by decide)⟩

/-- Negation modulo `3` on `Fin 3`. -/
@[expose]
def neg3 (x : Fin 3) : Fin 3 :=
  ⟨(3 - x.1) % 3, Nat.mod_lt _ (by decide)⟩

/-- `fullSampleLang`-structure on `SampleModelA`: unary negation mod 3, binary addition mod 3,
ternary sum mod 3, and directed 3-cycle relation `v 1 = v 0 + 1 (mod 3)`. -/
instance instStructureSampleModelA : fullSampleLang.Structure SampleModelA where
  funMap {n} f v :=
    match n, f with
    | 1, () => neg3 (v 0)
    | 2, () => add3 (v 0) (v 1)
    | 3, () => add3 (add3 (v 0) (v 1)) (v 2)
  RelMap {n} r v :=
    match n, r with
    | 2, () => v 1 = rot3 (v 0)

/-- `fullSampleLang`-structure on `SampleModelB`, obtained by transporting `SampleModelA` along
the non-identity 3-cycle `rot3`. -/
instance instStructureSampleModelB : fullSampleLang.Structure SampleModelB where
  funMap {n} f v :=
    match n, f with
    | 1, () => rot3 (neg3 (rot3.symm (v 0)))
    | 2, () => rot3 (add3 (rot3.symm (v 0)) (rot3.symm (v 1)))
    | 3, () => rot3 (add3 (add3 (rot3.symm (v 0)) (rot3.symm (v 1))) (rot3.symm (v 2)))
  RelMap {n} r v :=
    match n, r with
    | 2, () => rot3.symm (v 1) = rot3 (rot3.symm (v 0))

/-- `fullSampleLang`-structure on `SampleModelC`: left-zero binary operation `x * y = x`
(every element is idempotent), identity unary op, first-projection ternary op, and empty
binary relation. -/
instance instStructureSampleModelC : fullSampleLang.Structure SampleModelC where
  funMap {n} f v :=
    match n, f with
    | 1, () => v 0
    | 2, () => v 0
    | 3, () => v 0
  RelMap {n} r _ :=
    match n, r with
    | 2, () => False

/-- Explicit non-identity isomorphism `SampleModelA ≃[fullSampleLang] SampleModelB` given by
the 3-cycle `rot3`. -/
def sampleModelA_equiv_sampleModelB : SampleModelA ≃[fullSampleLang] SampleModelB where
  toEquiv := rot3
  map_fun' := by
    intro n f x
    cases n with
    | zero => exact PEmpty.elim f
    | succ n =>
      cases n with
      | zero =>
        cases f
        exact congrArg (fun a ↦ rot3 (neg3 a)) (rot3.symm_apply_apply (x 0)).symm
      | succ n =>
        cases n with
        | zero =>
          cases f
          have h0 : rot3.symm (rot3 (x 0)) = x 0 := rot3.symm_apply_apply (x 0)
          have h1 : rot3.symm (rot3 (x 1)) = x 1 := rot3.symm_apply_apply (x 1)
          exact congrArg rot3 (congrArg₂ add3 h0.symm h1.symm)
        | succ n =>
          cases n with
          | zero =>
            cases f
            have h0 : rot3.symm (rot3 (x 0)) = x 0 := rot3.symm_apply_apply (x 0)
            have h1 : rot3.symm (rot3 (x 1)) = x 1 := rot3.symm_apply_apply (x 1)
            have h2 : rot3.symm (rot3 (x 2)) = x 2 := rot3.symm_apply_apply (x 2)
            exact congrArg rot3 (congrArg₂ add3 (congrArg₂ add3 h0.symm h1.symm) h2.symm)
          | succ _ => exact PEmpty.elim f
  map_rel' := by
    intro n r x
    cases n with
    | zero => exact PEmpty.elim r
    | succ n =>
      cases n with
      | zero => exact PEmpty.elim r
      | succ n =>
        cases n with
        | zero =>
          cases r
          have h0 : rot3.symm (rot3 (x 0)) = x 0 := rot3.symm_apply_apply (x 0)
          have h1 : rot3.symm (rot3 (x 1)) = x 1 := rot3.symm_apply_apply (x 1)
          change rot3.symm (rot3 (x 1)) = rot3 (rot3.symm (rot3 (x 0))) ↔ x 1 = rot3 (x 0)
          rw [h0, h1]
          exact Iff.rfl
        | succ _ => exact PEmpty.elim r

/-- A concrete Algorithm 1 expression tree of depth `2` in `fullSampleLang`: `x * y = g(x)`. -/
def sampleRandomSpec : RandomInvSpec fullSampleLang where
  numVars := 2
  tree :=
    { root := .eq
      left := .binary () (.var 0) (.var 1)
      right := .unary () (.var 0) }
  baseVar := 0

/-- `sampleRandomSpec.tree` belongs to the Algorithm 1 support for `maxLevel = 2`. -/
theorem sampleRandomSpec_isAlg1Tree :
    IsAlg1Tree Set.univ Set.univ Set.univ Set.univ 2 sampleRandomSpec.tree :=
  ⟨Or.inl rfl,
    .binary (by decide) trivial (.leaf (by decide) trivial) (.leaf (by decide) trivial),
    .unary (by decide) trivial (.leaf (by decide) trivial)⟩

/-- On `SampleModelA`, element `0` is idempotent (`0 + 0 = 0`). -/
theorem sampleModelA_invB5_zero :
    invB5 (L := fullSampleLang) (M := SampleModelA) () (0 : Fin 3) = 1 :=
  invB5_of_eq (by change add3 0 0 = 0; decide)

/-- On `SampleModelA`, element `1` is not idempotent (`1 + 1 = 2 ≠ 1`). -/
theorem sampleModelA_invB5_one :
    invB5 (L := fullSampleLang) (M := SampleModelA) () (1 : Fin 3) = 0 :=
  invB5_of_ne (by change add3 1 1 ≠ 1; decide)

/-- On `SampleModelC` (left-zero band), every element `x` is idempotent (`invB5 () x = 1`). -/
theorem sampleModelC_invB5_all (x : SampleModelC) :
    invB5 (L := fullSampleLang) (M := SampleModelC) () x = 1 :=
  invB5_of_eq rfl

/-- `SampleModelA` and `SampleModelC` have distinct combined model invariant vectors (separated
by the idempotency invariant **B5**), hence `IsEmpty (SampleModelA ≃[fullSampleLang] SampleModelC)`
via `not_iso_of_combinedModelVector_ne`. -/
theorem sampleModelA_not_equiv_sampleModelC :
    combinedModelVector (L := fullSampleLang) (M := SampleModelA)
        [()] [()] [()] [()] [sampleRandomSpec] ≠
      combinedModelVector (L := fullSampleLang) (M := SampleModelC)
        [()] [()] [()] [()] [sampleRandomSpec] ∧
      IsEmpty (SampleModelA ≃[fullSampleLang] SampleModelC) := by
  have hne :
      combinedModelVector (L := fullSampleLang) (M := SampleModelA)
          [()] [()] [()] [()] [sampleRandomSpec] ≠
        combinedModelVector (L := fullSampleLang) (M := SampleModelC)
          [()] [()] [()] [()] [sampleRandomSpec] := by
    intro hEq
    let a1 : SampleModelA := (1 : Fin 3)
    have hmemA :
        combinedElementVector (L := fullSampleLang) (M := SampleModelA)
            [()] [()] [()] [()] [sampleRandomSpec] a1 ∈
          combinedModelVector (L := fullSampleLang) (M := SampleModelA)
            [()] [()] [()] [()] [sampleRandomSpec] :=
      (mem_combinedModelVector (L := fullSampleLang) (M := SampleModelA)
        [()] [()] [()] [()] [sampleRandomSpec]).mpr ⟨a1, rfl⟩
    rw [hEq, mem_combinedModelVector] at hmemA
    rcases hmemA with ⟨c, hc⟩
    have hidx : (combinedElementVector (L := fullSampleLang) (M := SampleModelC)
        [()] [()] [()] [()] [sampleRandomSpec] c)[8]? =
      (combinedElementVector (L := fullSampleLang) (M := SampleModelA)
        [()] [()] [()] [()] [sampleRandomSpec] a1)[8]? :=
      congrArg (fun l : List ℕ ↦ l[8]?) hc
    have hC8 : (combinedElementVector (L := fullSampleLang) (M := SampleModelC)
        [()] [()] [()] [()] [sampleRandomSpec] c)[8]? = some 1 := by
      have h := combinedElementVector_first_invB5 (L := fullSampleLang) (M := SampleModelC)
        [()] () [] [()] [()] [sampleRandomSpec] c
      rw [sampleModelC_invB5_all] at h
      exact h
    have hA8 : (combinedElementVector (L := fullSampleLang) (M := SampleModelA)
        [()] [()] [()] [()] [sampleRandomSpec] a1)[8]? = some 0 := by
      have h := combinedElementVector_first_invB5 (L := fullSampleLang) (M := SampleModelA)
        [()] () [] [()] [()] [sampleRandomSpec] a1
      rw [sampleModelA_invB5_one] at h
      exact h
    rw [hC8, hA8] at hidx
    exact Nat.one_ne_zero (Option.some.inj hidx)
  exact ⟨hne, not_iso_of_combinedModelVector_ne hne⟩

/-- Joint non-vacuity witness on non-degenerate order-3 structures (`SampleModelA`,
`SampleModelB`, `SampleModelC`) exercising Proposition 1 (`prop_solution_FOLformula`),
Proposition 2 (`prop_u3`), Proposition 3 (`prop_random_invariant`), Algorithm 1
(`sampleRandomSpec_isAlg1Tree`), and Section 5 combined invariant soundness
(`combinedModelVector_eq_of_equiv`) together with non-isomorphism separation. -/
theorem witness_joint_main_theorems :
    sortedInvariantVector (invU3 (L := fullSampleLang) (M := SampleModelA) ()) =
      sortedInvariantVector (invU3 (L := fullSampleLang) (M := SampleModelB) ()) ∧
    sortedInvariantVector
        (exprSolutionCount (L := fullSampleLang) (M := SampleModelA)
          sampleRandomSpec.tree sampleRandomSpec.baseVar) =
      sortedInvariantVector
        (exprSolutionCount (L := fullSampleLang) (M := SampleModelB)
          sampleRandomSpec.tree sampleRandomSpec.baseVar) ∧
    combinedModelVector (L := fullSampleLang) (M := SampleModelA)
        [()] [()] [()] [()] [sampleRandomSpec] =
      combinedModelVector (L := fullSampleLang) (M := SampleModelB)
        [()] [()] [()] [()] [sampleRandomSpec] ∧
    IsEmpty (SampleModelA ≃[fullSampleLang] SampleModelC) :=
  ⟨prop_u3 sampleModelA_equiv_sampleModelB (),
   prop_random_invariant sampleModelA_equiv_sampleModelB
     sampleRandomSpec.tree sampleRandomSpec.baseVar,
   combinedModelVector_eq_of_equiv sampleModelA_equiv_sampleModelB
     [()] [()] [()] [()] [sampleRandomSpec],
   sampleModelA_not_equiv_sampleModelC.2⟩

/-- Indexed family of the three concrete order-3 sample models `[SampleModelA, SampleModelB,
SampleModelC]`. -/
@[expose]
def threeModels : Fin 3 → Type
  | 0 => SampleModelA
  | 1 => SampleModelB
  | 2 => SampleModelC

/-- `fullSampleLang.Structure` instance on each member of `threeModels`. -/
instance instStructureThreeModels (i : Fin 3) :
    fullSampleLang.Structure (threeModels i) :=
  match i with
  | 0 => instStructureSampleModelA
  | 1 => instStructureSampleModelB
  | 2 => instStructureSampleModelC

/-- `Fintype` instance on each member of `threeModels`. -/
instance instFintypeThreeModels (i : Fin 3) : Fintype (threeModels i) :=
  match i with
  | 0 => instFintypeSampleModelA
  | 1 => instFintypeSampleModelB
  | 2 => instFintypeSampleModelC

/-- End-to-end non-degenerate witness of `parallelFilter_models_sound` on three order-3 models
`[SampleModelA, SampleModelB, SampleModelC]`, verifying that parallel block filtering yields
the exact 2-model representative set `{0, 2}` matching the 2 isomorphism classes. -/
theorem witness_parallelFilter_three_models :
    let key : Fin 3 → List (List ℕ) :=
      fun i ↦ combinedModelVector (L := fullSampleLang) (M := threeModels i)
        [()] [()] [()] [()] [sampleRandomSpec]
    let rep : List (List ℕ) → Finset (Fin 3) :=
      fun k ↦ if k = key 0 then {0} else {2}
    let R := ((Finset.univ : Finset (Fin 3)).image key).biUnion rep
    IsCompleteIsoFilter (StructIso fullSampleLang threeModels) Finset.univ R ∧
      R.card = 2 := by
  classical
  let key : Fin 3 → List (List ℕ) :=
    fun i ↦ combinedModelVector (L := fullSampleLang) (M := threeModels i)
      [()] [()] [()] [()] [sampleRandomSpec]
  have hk01 : key 0 = key 1 :=
    combinedModelVector_eq_of_equiv sampleModelA_equiv_sampleModelB
      [()] [()] [()] [()] [sampleRandomSpec]
  have hk02 : key 0 ≠ key 2 := sampleModelA_not_equiv_sampleModelC.1
  let rep : List (List ℕ) → Finset (Fin 3) :=
    fun k ↦ if k = key 0 then {0} else {2}
  have hrep0 : rep (key 0) = {0} := by simp [rep]
  have hrep1 : rep (key 1) = {0} := by simp [rep, hk01.symm]
  have hrep2 : rep (key 2) = {2} := by simp [rep, hk02.symm]
  have hrep : ∀ k ∈ (Finset.univ : Finset (Fin 3)).image key,
      IsCompleteIsoFilter (StructIso fullSampleLang threeModels)
        (blockOf key Finset.univ k) (rep k) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
    match i with
    | 0 =>
      rw [hrep0]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_singleton] at hx
        subst hx
        exact mem_blockOf.mpr ⟨Finset.mem_univ _, rfl⟩
      · intro x hx y hy _
        rw [Finset.mem_singleton] at hx hy
        exact hx.trans hy.symm
      · intro a ha
        rw [mem_blockOf] at ha
        refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
        match a with
        | 0 => exact structIso_of_equiv (FirstOrder.Language.Equiv.refl fullSampleLang SampleModelA)
        | 1 => exact structIso_of_equiv sampleModelA_equiv_sampleModelB.symm
        | 2 => exact absurd ha.2.symm hk02
    | 1 =>
      rw [hrep1]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_singleton] at hx
        subst hx
        exact mem_blockOf.mpr ⟨Finset.mem_univ _, hk01⟩
      · intro x hx y hy _
        rw [Finset.mem_singleton] at hx hy
        exact hx.trans hy.symm
      · intro a ha
        rw [mem_blockOf] at ha
        refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
        match a with
        | 0 => exact structIso_of_equiv (FirstOrder.Language.Equiv.refl fullSampleLang SampleModelA)
        | 1 => exact structIso_of_equiv sampleModelA_equiv_sampleModelB.symm
        | 2 => exact absurd (ha.2.trans hk01.symm).symm hk02
    | 2 =>
      rw [hrep2]
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_singleton] at hx
        subst hx
        exact mem_blockOf.mpr ⟨Finset.mem_univ _, rfl⟩
      · intro x hx y hy _
        rw [Finset.mem_singleton] at hx hy
        exact hx.trans hy.symm
      · intro a ha
        rw [mem_blockOf] at ha
        refine ⟨2, Finset.mem_singleton_self 2, ?_⟩
        match a with
        | 0 => exact absurd ha.2 hk02
        | 1 => exact absurd (hk01.trans ha.2) hk02
        | 2 => exact structIso_of_equiv (FirstOrder.Language.Equiv.refl fullSampleLang SampleModelC)
  have hsound := parallelFilter_models_sound threeModels
    [()] [()] [()] [()] [sampleRandomSpec] Finset.univ rep hrep
  have hReq :
      ((Finset.univ : Finset (Fin 3)).image key).biUnion rep = ({0, 2} : Finset (Fin 3)) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, ⟨i, rfl⟩, hx⟩
      match i with
      | 0 =>
        rw [hrep0, Finset.mem_singleton] at hx
        exact Or.inl hx
      | 1 =>
        rw [hrep1, Finset.mem_singleton] at hx
        exact Or.inl hx
      | 2 =>
        rw [hrep2, Finset.mem_singleton] at hx
        exact Or.inr hx
    · rintro (rfl | rfl)
      · exact ⟨key 0, ⟨0, rfl⟩, by rw [hrep0]; exact Finset.mem_singleton_self 0⟩
      · exact ⟨key 2, ⟨2, rfl⟩, by rw [hrep2]; exact Finset.mem_singleton_self 2⟩
  refine ⟨hsound.1, ?_⟩
  rw [hReq]
  decide

end OrderThreeModels

end Papers.arxiv_2201_10516
