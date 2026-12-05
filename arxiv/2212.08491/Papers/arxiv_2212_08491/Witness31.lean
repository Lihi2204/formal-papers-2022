module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Lorenzo Mella, "A class of
   highly symmetric Archdeacon embeddings", arXiv:2212.08491, https://arxiv.org/abs/2212.08491.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HeffterArray.BurattiConstruction
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2212_08491.BurattiSymmetries

import Mathlib.Tactic

/-!
# Concrete `ZMod 31` Witness and `ZMod 7` / Prime `13` Counterexamples

Formalizes the concrete `(m, n) = (3, 5)`, `q = 31` Archdeacon embedding example (explicit `3 × 5`
Buratti matrix, `30`-cycle local rotation `ρ₀`, multiplier `η = 9 = 5 ^ 1 * 2 ^ 3`, three
`10`-cycles of `λ₉ ∘ ρ₀`, shifted matrix action, face-map verification, and `|Aut₀| = 15`,
`|Aut| = 465`), together with genuine-carrier counterexamples over `ZMod 7` (`m = 1, n = 3`) and
for `p = 13` documenting missing hypotheses in the source paper, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_08491

open HeffterArray

/-! ### 1. Concrete `(m, n) = (3, 5)`, `q = 31` witness setup -/

section Witness31

/-- Local primality instance for `31`, providing `Field (ZMod 31)`. -/
local instance instFactPrime31 : Fact (Nat.Prime 31) := ⟨by decide⟩

/-- The unit `witnessEps31 = 5 : (ZMod 31)ˣ` has multiplicative order `3`. -/
lemma orderOf_witnessEps31 : orderOf witnessEps31 = 3 :=
  (orderOf_eq_iff (by decide : 0 < 3)).mpr ⟨by decide, by decide⟩

/-- The unit `witnessXi31 = 2 : (ZMod 31)ˣ` has multiplicative order `5`. -/
lemma orderOf_witnessXi31 : orderOf witnessXi31 = 5 :=
  (orderOf_eq_iff (by decide : 0 < 5)).mpr ⟨by decide, by decide⟩

/-- The `3 × 5` Buratti array over `ZMod 31` viewed as a `ClassicalHeffterArray 3 5 3`. -/
abbrev witnessArray31 : ClassicalHeffterArray 3 5 3 :=
  burattiArray (F := ZMod 31) 3 5 witnessEps31 witnessXi31

/-- Definitional unfolding of `witnessArray31`. -/
lemma witnessArray31_def :
    witnessArray31 = burattiArray (F := ZMod 31) 3 5 witnessEps31 witnessXi31 := rfl

/-- `witnessArray31` is a classical Heffter array `H(3, 5)`. -/
theorem witness31_isClassicalHeffterArray : IsClassicalHeffterArray witnessArray31 5 :=
  burattiWitness_isSquareHeffterArray

/-- `witnessArray31` has rank one. -/
theorem witness31_isRankOne : IsRankOne witnessArray31 :=
  burattiWitness_isRankOne

/-- `witnessArray31` is globally simple under the natural row and column orderings. -/
theorem witness31_isGloballySimple : IsGloballySimple witnessArray31 :=
  burattiWitness_isGloballySimple

/-- `witnessArray31` is a quasi-Heffter array `QH(3, 5; 5, 3)`. -/
theorem witnessQuasi31 : IsQuasiHeffterArray witnessArray31 5 3 :=
  witness31_isClassicalHeffterArray.isQuasiHeffterArray

/-- The Archdeacon rotation `Π_{3,5}` on `K_{31}` induced by `witnessArray31`. -/
@[expose] noncomputable def witnessRot31 : Equiv.Perm (⊤ : SimpleGraph (ZMod 31)).Dart :=
  burattiRot (F := ZMod 31) witnessQuasi31 orderOf_witnessEps31 orderOf_witnessXi31

/-- Definitional unfolding of `witnessRot31`. -/
lemma witnessRot31_def :
    witnessRot31 =
      burattiRot (F := ZMod 31) witnessQuasi31 orderOf_witnessEps31 orderOf_witnessXi31 := rfl

/-- `witnessRot31` is a graph rotation system on `(⊤ : SimpleGraph (ZMod 31))`. -/
theorem isGraphRotation_witnessRot31 :
    (⊤ : SimpleGraph (ZMod 31)).IsGraphRotation witnessRot31 :=
  isGraphRotation_burattiRot (F := ZMod 31) (by decide)
    witnessQuasi31 orderOf_witnessEps31 orderOf_witnessXi31

/-! ### 2. Explicit `3 × 5` matrix and `30`-cycle local rotation `ρ₀` -/

/-- Explicit `3 × 5` entry matrix over `ZMod 31` for `(m, n) = (3, 5)`. -/
@[expose] def expectedMatrix31 : Fin 3 → Fin 5 → ZMod 31 :=
  ![![1, 2, 4, 8, 16], ![5, 10, 20, 9, 18], ![25, 19, 7, 14, 28]]

/-- Definitional unfolding of `expectedMatrix31`. -/
lemma expectedMatrix31_def :
    expectedMatrix31 =
      ![![1, 2, 4, 8, 16], ![5, 10, 20, 9, 18], ![25, 19, 7, 14, 28]] := rfl

/-- Evaluation of `burattiMatrix 3 5 witnessEps31 witnessXi31` against `expectedMatrix31`. -/
theorem burattiMatrix_witness31_eq :
    burattiMatrix 3 5 witnessEps31 witnessXi31 = expectedMatrix31 := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit `30`-cycle `ρ₀` of `witnessRot31` around vertex `0 : ZMod 31` starting at `1`. -/
@[expose] def expectedRho31 : Fin 30 → ZMod 31 :=
  ![1, -2, 10, -20, 7, -14, 8, -16, 18, -5, 25, -19, 2, -4, 20, -9,
    14, -28, 16, -1, 5, -10, 19, -7, 4, -8, 9, -18, 28, -25]

/-- Definitional unfolding of `expectedRho31`. -/
lemma expectedRho31_def :
    expectedRho31 =
      ![1, -2, 10, -20, 7, -14, 8, -16, 18, -5, 25, -19, 2, -4, 20, -9,
        14, -28, 16, -1, 5, -10, 19, -7, 4, -8, 9, -18, 28, -25] := rfl

private lemma mem_entrySet_witnessArray31 (i : Fin 3) (j : Fin 5) :
    expectedMatrix31 i j ∈ entrySet witnessArray31 :=
  mem_entrySet_iff.mpr ⟨i, j, by
    rw [witnessArray31_def, burattiArray_def, ofMatrix_apply, burattiMatrix_witness31_eq]⟩

private lemma localRotAtZero_witness31_pos (i : Fin 3) (j : Fin 5)
    (hx : expectedMatrix31 i j ≠ 0) :
    (localRotAtZero isGraphRotation_witnessRot31 ⟨expectedMatrix31 i j, hx⟩).1 =
      -expectedMatrix31 i (finRotate 5 j) := by
  have hmem := mem_entrySet_witnessArray31 i j
  have hcompat := buratti_isCompatibleOrdering (F := ZMod 31) (by decide)
    witnessQuasi31 orderOf_witnessEps31 orderOf_witnessXi31
  have hloc := localRotAtZero_archdeaconRot (G := ZMod 31) witnessQuasi31 hcompat
  change (localRotAtZero (isGraphRotation_archdeaconRot witnessQuasi31 hcompat)
    ⟨expectedMatrix31 i j, hx⟩).1 = _
  rw [hloc, coe_archdeaconLocalRot_of_mem _ _ _ hmem]
  have hmem' : burattiMatrix 3 5 witnessEps31 witnessXi31 i j ∈ entrySet witnessArray31 :=
    burattiMatrix_witness31_eq ▸ hmem
  have hsub : (⟨expectedMatrix31 i j, hmem⟩ : entrySet witnessArray31) =
      ⟨burattiMatrix (F := ZMod 31) 3 5 witnessEps31 witnessXi31 i j, hmem'⟩ :=
    Subtype.ext (congrFun (congrFun burattiMatrix_witness31_eq.symm i) j)
  rw [hsub, burattiRowPerm_matrix (F := ZMod 31) witnessQuasi31 orderOf_witnessXi31 i j hmem',
    burattiMatrix_witness31_eq]

private lemma localRotAtZero_witness31_neg (i : Fin 3) (j : Fin 5)
    (hx : -expectedMatrix31 i j ≠ 0) :
    (localRotAtZero isGraphRotation_witnessRot31 ⟨-expectedMatrix31 i j, hx⟩).1 =
      expectedMatrix31 (finRotate 3 i) j := by
  have hmem := mem_entrySet_witnessArray31 i j
  have hnot : -expectedMatrix31 i j ∉ entrySet witnessArray31 :=
    witnessQuasi31.neg_notMem_entrySet hmem
  have hcompat := buratti_isCompatibleOrdering (F := ZMod 31) (by decide)
    witnessQuasi31 orderOf_witnessEps31 orderOf_witnessXi31
  have hloc := localRotAtZero_archdeaconRot (G := ZMod 31) witnessQuasi31 hcompat
  change (localRotAtZero (isGraphRotation_archdeaconRot witnessQuasi31 hcompat)
    ⟨-expectedMatrix31 i j, hx⟩).1 = _
  rw [hloc, coe_archdeaconLocalRot_of_notMem _ _ _ hnot]
  have hmem' : burattiMatrix 3 5 witnessEps31 witnessXi31 i j ∈ entrySet witnessArray31 :=
    burattiMatrix_witness31_eq ▸ hmem
  have hsub : (⟨-(-expectedMatrix31 i j),
      (witnessQuasi31.mem_or_neg_mem hx).resolve_left hnot⟩ : entrySet witnessArray31) =
      ⟨burattiMatrix (F := ZMod 31) 3 5 witnessEps31 witnessXi31 i j, hmem'⟩ := by
    ext; dsimp only; rw [neg_neg, burattiMatrix_witness31_eq]
  rw [hsub, burattiColPerm_matrix (F := ZMod 31) witnessQuasi31 orderOf_witnessEps31 i j hmem',
    burattiMatrix_witness31_eq]

private lemma expectedRho31_matrix_pattern (t : Fin 30) :
    let i : Fin 3 := ⟨(t.val / 2) % 3, Nat.mod_lt _ (by decide)⟩
    let j : Fin 5 := ⟨((t.val + 1) / 2) % 5, Nat.mod_lt _ (by decide)⟩
    expectedRho31 t ≠ 0 ∧
      ((t.val % 2 = 0 ∧ expectedRho31 t = expectedMatrix31 i j ∧
          expectedRho31 (t + 1) = -expectedMatrix31 i (finRotate 5 j)) ∨
        (t.val % 2 ≠ 0 ∧ expectedRho31 t = -expectedMatrix31 i j ∧
          expectedRho31 (t + 1) = expectedMatrix31 (finRotate 3 i) j)) := by
  fin_cases t <;> decide

/-- One-step verification of `localRotAtZero isGraphRotation_witnessRot31` along `expectedRho31`. -/
theorem localRotAtZero_witness31_step :
    ∀ t : Fin 30, ∃ ht : expectedRho31 t ≠ 0,
      (localRotAtZero isGraphRotation_witnessRot31 ⟨expectedRho31 t, ht⟩).1 =
        expectedRho31 (t + 1) := by
  intro t
  obtain ⟨ht, hpat⟩ := expectedRho31_matrix_pattern t
  refine ⟨ht, ?_⟩
  set i : Fin 3 := ⟨(t.val / 2) % 3, Nat.mod_lt _ (by decide)⟩
  set j : Fin 5 := ⟨((t.val + 1) / 2) % 5, Nat.mod_lt _ (by decide)⟩
  rcases hpat with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
  · have hsub : (⟨expectedRho31 t, ht⟩ : {y : ZMod 31 // y ≠ 0}) =
        ⟨expectedMatrix31 i j, h1 ▸ ht⟩ := Subtype.ext h1
    rw [hsub, localRotAtZero_witness31_pos i j (h1 ▸ ht), ← h2]
  · have hsub : (⟨expectedRho31 t, ht⟩ : {y : ZMod 31 // y ≠ 0}) =
        ⟨-expectedMatrix31 i j, h1 ▸ ht⟩ := Subtype.ext h1
    rw [hsub, localRotAtZero_witness31_neg i j (h1 ▸ ht), ← h2]

/-- Iterated power evaluation `(ρ₀ ^ k) 1 = expectedRho31 ⟨k % 30, _⟩`. -/
theorem localRotAtZero_witness31_pow (k : ℕ) :
    ∃ h1 : (1 : ZMod 31) ≠ 0,
      ((localRotAtZero isGraphRotation_witnessRot31 ^ k) ⟨1, h1⟩).1 =
        expectedRho31 ⟨k % 30, Nat.mod_lt k (by decide)⟩ := by
  have h1 : (1 : ZMod 31) ≠ 0 := by decide
  refine ⟨h1, ?_⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    let t : Fin 30 := ⟨k % 30, Nat.mod_lt k (by decide)⟩
    obtain ⟨ht, hstep⟩ := localRotAtZero_witness31_step t
    have heq : (localRotAtZero isGraphRotation_witnessRot31 ^ k) ⟨1, h1⟩ =
        ⟨expectedRho31 t, ht⟩ := Subtype.ext ih
    rw [heq, hstep]
    congr 1
    ext
    simp [t, Fin.val_add, Nat.add_mod]

/-! ### 3. Multiplier `η = 9 = 5 ^ 1 * 2 ^ 3`, three `10`-cycles, and face map -/

/-- The multiplier `η = 5 ^ 1 * 2 ^ 3` evaluates to `9 : ZMod 31`. -/
theorem witnessEta31_eq :
    ((witnessEps31 ^ 1 * witnessXi31 ^ 3 : (ZMod 31)ˣ) : ZMod 31) = 9 := by
  decide

/-- The orientation-preserving automorphism `λ₉(z) = 9 * z` in `Aut₀⁺(Π_{3,5})`. -/
@[expose] def witnessMulAut9 :
    embeddingAutPlusZero (⊤ : SimpleGraph (ZMod 31)) witnessRot31 :=
  burattiMulAut (F := ZMod 31) witnessQuasi31 orderOf_witnessEps31 orderOf_witnessXi31 1 3

/-- Definitional unfolding of `witnessMulAut9`. -/
lemma witnessMulAut9_def :
    witnessMulAut9 =
      burattiMulAut (F := ZMod 31) witnessQuasi31 orderOf_witnessEps31
        orderOf_witnessXi31 1 3 := rfl

/-- Vertex action of `witnessMulAut9` on `ZMod 31`. -/
@[simp] lemma witnessMulAut9_apply (z : ZMod 31) :
    witnessMulAut9.1 z = 9 * z := by
  change (burattiMulAut (F := ZMod 31) witnessQuasi31 orderOf_witnessEps31
    orderOf_witnessXi31 1 3).1 z = 9 * z
  rw [burattiMulAut_apply (F := ZMod 31) witnessQuasi31 orderOf_witnessEps31
    orderOf_witnessXi31 1 3 z]
  change ((witnessEps31 ^ 1 * witnessXi31 ^ 3 : (ZMod 31)ˣ) : ZMod 31) * z = 9 * z
  rw [witnessEta31_eq]

/-- Multiplication by `9` commutes with the local rotation `ρ₀` on `ZMod 31 \ {0}`. -/
theorem witnessMulAut9_comm_localRotAtZero (x : {y : ZMod 31 // y ≠ 0}) :
    ∃ hx9 : 9 * x.1 ≠ 0,
      9 * (localRotAtZero isGraphRotation_witnessRot31 x).1 =
        (localRotAtZero isGraphRotation_witnessRot31 ⟨9 * x.1, hx9⟩).1 := by
  have hx9 : 9 * x.1 ≠ 0 := mul_ne_zero (by decide) x.2
  refine ⟨hx9, ?_⟩
  have hp := (mem_embeddingAutPlusZero_iff.mp witnessMulAut9.2).1 ⟨(0, x.1), x.2.symm⟩
  have hsnd := congrArg (fun d : (⊤ : SimpleGraph (ZMod 31)).Dart ↦ d.snd) hp
  change witnessMulAut9.1 (witnessRot31 ⟨(0, x.1), x.2.symm⟩).snd =
    (witnessRot31 (witnessMulAut9.1.toIso.toHom.mapDart ⟨(0, x.1), x.2.symm⟩)).snd at hsnd
  have hd : witnessMulAut9.1.toIso.toHom.mapDart ⟨(0, x.1), x.2.symm⟩ =
      ⟨(0, 9 * x.1), hx9.symm⟩ := by
    ext
    · change witnessMulAut9.1 0 = 0
      rw [witnessMulAut9_apply, mul_zero]
    · change witnessMulAut9.1 x.1 = 9 * x.1
      rw [witnessMulAut9_apply]
  rw [hd] at hsnd
  simpa [coe_localRotAtZero, witnessMulAut9_apply] using hsnd

/-- First `10`-cycle of `λ₉ ∘ ρ₀` over `ZMod 31 \ {0}`. -/
@[expose] def expectedMul9Cycle1 : Fin 10 → ZMod 31 :=
  ![1, -18, 4, -10, 16, -9, 2, -5, 8, -20]

/-- Second `10`-cycle of `λ₉ ∘ ρ₀` over `ZMod 31 \ {0}`. -/
@[expose] def expectedMul9Cycle2 : Fin 10 → ZMod 31 :=
  ![-2, 28, -8, 19, -1, 14, -4, 25, -16, 7]

/-- Third `10`-cycle of `λ₉ ∘ ρ₀` over `ZMod 31 \ {0}`. -/
@[expose] def expectedMul9Cycle3 : Fin 10 → ZMod 31 :=
  ![5, -28, 20, -19, 18, -14, 10, -25, 9, -7]

private lemma witness31_mul9_cycle_check (c : Fin 10 → ZMod 31)
    (hc : ∀ t : Fin 10, ∃ idx : Fin 30, expectedRho31 idx = c t ∧
      9 * expectedRho31 (idx + 1) = c (t + 1)) :
    ∀ t : Fin 10, ∃ ht : c t ≠ 0,
      9 * (localRotAtZero isGraphRotation_witnessRot31 ⟨c t, ht⟩).1 = c (t + 1) := by
  intro t
  obtain ⟨idx, h1, h2⟩ := hc t
  obtain ⟨hidx, hstep⟩ := localRotAtZero_witness31_step idx
  refine ⟨h1 ▸ hidx, ?_⟩
  have heq : (⟨c t, h1 ▸ hidx⟩ : {y : ZMod 31 // y ≠ 0}) = ⟨expectedRho31 idx, hidx⟩ :=
    Subtype.ext h1.symm
  rw [heq, hstep, h2]

/-- Verification that the three `10`-tuples are disjoint exact `10`-cycles of `λ₉ ∘ ρ₀`. -/
theorem witness31_mul9_cycles :
    (∀ t : Fin 10, ∃ ht : expectedMul9Cycle1 t ≠ 0,
      9 * (localRotAtZero isGraphRotation_witnessRot31 ⟨expectedMul9Cycle1 t, ht⟩).1 =
        expectedMul9Cycle1 (t + 1)) ∧
    (∀ t : Fin 10, ∃ ht : expectedMul9Cycle2 t ≠ 0,
      9 * (localRotAtZero isGraphRotation_witnessRot31 ⟨expectedMul9Cycle2 t, ht⟩).1 =
        expectedMul9Cycle2 (t + 1)) ∧
    (∀ t : Fin 10, ∃ ht : expectedMul9Cycle3 t ≠ 0,
      9 * (localRotAtZero isGraphRotation_witnessRot31 ⟨expectedMul9Cycle3 t, ht⟩).1 =
        expectedMul9Cycle3 (t + 1)) ∧
    (List.ofFn expectedMul9Cycle1 ++ List.ofFn expectedMul9Cycle2 ++
      List.ofFn expectedMul9Cycle3).Nodup :=
  ⟨witness31_mul9_cycle_check expectedMul9Cycle1 (by decide),
    witness31_mul9_cycle_check expectedMul9Cycle2 (by decide),
    witness31_mul9_cycle_check expectedMul9Cycle3 (by decide), by decide⟩

/-- Explicit shifted `3 × 5` matrix `9 * A_{3,5}` over `ZMod 31`. -/
@[expose] def expectedShiftedMatrix31 : Fin 3 → Fin 5 → ZMod 31 :=
  ![![9, 18, 5, 10, 20], ![14, 28, 25, 19, 7], ![8, 16, 1, 2, 4]]

/-- Definitional unfolding of `expectedShiftedMatrix31`. -/
lemma expectedShiftedMatrix31_def :
    expectedShiftedMatrix31 =
      ![![9, 18, 5, 10, 20], ![14, 28, 25, 19, 7], ![8, 16, 1, 2, 4]] := rfl

/-- Both `9 * A_{3,5}` and the `(1, 3)` index shift of `A_{3,5}` equal `expectedShiftedMatrix31`. -/
theorem witness31_shifted_matrix_eq :
    (∀ (i : Fin 3) (j : Fin 5),
      9 * burattiMatrix 3 5 witnessEps31 witnessXi31 i j = expectedShiftedMatrix31 i j) ∧
    (∀ (i : Fin 3) (j : Fin 5),
      burattiMatrix 3 5 witnessEps31 witnessXi31 (1 + i) (3 + j) =
        expectedShiftedMatrix31 i j) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [burattiMatrix_witness31_eq]
    fin_cases i <;> fin_cases j <;> decide
  · rw [← burattiMatrix_mul_shift orderOf_witnessEps31 orderOf_witnessXi31 1 3 i j]
    change ((witnessEps31 ^ 1 * witnessXi31 ^ 3 : (ZMod 31)ˣ) : ZMod 31) *
      burattiMatrix 3 5 witnessEps31 witnessXi31 i j = expectedShiftedMatrix31 i j
    rw [witnessEta31_eq, burattiMatrix_witness31_eq]
    fin_cases i <;> fin_cases j <;> decide

/-- Initial dart `(0, 2)` of the second-column face `F₁ = (0, 2, 12)`. -/
@[expose] def witnessDart0 : (⊤ : SimpleGraph (ZMod 31)).Dart := ⟨(0, 2), by decide⟩

/-- Initial dart `(0, 16)` of the fifth-column face `(0, 16, 3)`. -/
@[expose] def witnessDart4 : (⊤ : SimpleGraph (ZMod 31)).Dart := ⟨(0, 16), by decide⟩

private lemma burattiColPerm_pow_matrix (i : Fin 3) (j : Fin 5)
    (hi : burattiMatrix 3 5 witnessEps31 witnessXi31 i j ∈ entrySet witnessArray31) (s : ℕ) :
    ((burattiColPerm (F := ZMod 31) witnessQuasi31 orderOf_witnessEps31 ^ s)
      ⟨burattiMatrix 3 5 witnessEps31 witnessXi31 i j, hi⟩).1 =
      burattiMatrix 3 5 witnessEps31 witnessXi31 ((finRotate 3 ^ s) i) j := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hmem' : burattiMatrix 3 5 witnessEps31 witnessXi31 ((finRotate 3 ^ s) i) j ∈
        entrySet witnessArray31 := by
      rw [burattiMatrix_witness31_eq]
      exact mem_entrySet_witnessArray31 _ _
    have hsub : (burattiColPerm (F := ZMod 31) witnessQuasi31 orderOf_witnessEps31 ^ s)
        ⟨burattiMatrix 3 5 witnessEps31 witnessXi31 i j, hi⟩ =
        ⟨burattiMatrix 3 5 witnessEps31 witnessXi31 ((finRotate 3 ^ s) i) j, hmem'⟩ :=
      Subtype.ext ih
    rw [hsub, burattiColPerm_matrix (F := ZMod 31) witnessQuasi31
      orderOf_witnessEps31 _ j hmem', ← Equiv.Perm.mul_apply, ← pow_succ']

private lemma archFacePerm_witness31_pow_fst (d : (⊤ : SimpleGraph (ZMod 31)).Dart)
    (i : Fin 3) (j : Fin 5) (hd : d.snd - d.fst = expectedMatrix31 i j) (t : ℕ) :
    ((archFacePerm (⊤ : SimpleGraph (ZMod 31)) witnessRot31 ^ t) d).fst =
      d.fst + ∑ s ∈ Finset.range t, expectedMatrix31 ((finRotate 3 ^ s) i) j := by
  have hmem : d.snd - d.fst ∈ entrySet witnessArray31 :=
    hd ▸ mem_entrySet_witnessArray31 i j
  rw [witnessRot31_def, burattiRot_def,
    archFacePerm_pow_fst_of_mem (G := ZMod 31) witnessQuasi31
      (burattiRowPerm (F := ZMod 31) witnessQuasi31 orderOf_witnessXi31)
      (burattiColPerm (F := ZMod 31) witnessQuasi31 orderOf_witnessEps31) hmem t]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmem' : burattiMatrix 3 5 witnessEps31 witnessXi31 i j ∈ entrySet witnessArray31 := by
    rw [burattiMatrix_witness31_eq]
    exact mem_entrySet_witnessArray31 i j
  have hsub : (⟨d.snd - d.fst, hmem⟩ : entrySet witnessArray31) =
      ⟨burattiMatrix (F := ZMod 31) 3 5 witnessEps31 witnessXi31 i j, hmem'⟩ :=
    Subtype.ext (hd.trans (congrFun (congrFun burattiMatrix_witness31_eq.symm i) j))
  rw [hsub, burattiColPerm_pow_matrix i j hmem' s, burattiMatrix_witness31_eq]

/-- Face boundary vertices for `witnessDart0` (`(0, 2, 12)`), its `λ₉`-image `(0, 18, 15)`,
`witnessDart4` (`(0, 16, 3)`), and the shifted face `(16, 3, 0) + 15 = (0, 18, 15)`. -/
theorem witness31_face_map :
    List.ofFn (fun t : Fin 3 ↦
      ((archFacePerm (⊤ : SimpleGraph (ZMod 31)) witnessRot31 ^ t.val) witnessDart0).fst) =
        [0, 2, 12] ∧
    List.ofFn (fun t : Fin 3 ↦
      ((archFacePerm (⊤ : SimpleGraph (ZMod 31)) witnessRot31 ^ t.val)
        (witnessMulAut9.1.toIso.toHom.mapDart witnessDart0)).fst) = [0, 18, 15] ∧
    List.ofFn (fun t : Fin 3 ↦
      ((archFacePerm (⊤ : SimpleGraph (ZMod 31)) witnessRot31 ^ t.val) witnessDart4).fst) =
        [0, 16, 3] ∧
    List.ofFn (fun t : Fin 3 ↦
      ((archFacePerm (⊤ : SimpleGraph (ZMod 31)) witnessRot31 ^ (t.val + 1))
        witnessDart4).fst + 15) = [0, 18, 15] := by
  have hf0 : ∀ t : Fin 3,
      ((archFacePerm (⊤ : SimpleGraph (ZMod 31)) witnessRot31 ^ t.val) witnessDart0).fst =
        (witnessDart0).fst +
          ∑ s ∈ Finset.range t.val, expectedMatrix31 ((finRotate 3 ^ s) 0) 1 :=
    fun t ↦ archFacePerm_witness31_pow_fst witnessDart0 0 1 (by decide) t.val
  have hf9 : ∀ t : Fin 3,
      ((archFacePerm (⊤ : SimpleGraph (ZMod 31)) witnessRot31 ^ t.val)
        (witnessMulAut9.1.toIso.toHom.mapDart witnessDart0)).fst =
        (witnessMulAut9.1.toIso.toHom.mapDart witnessDart0).fst +
          ∑ s ∈ Finset.range t.val, expectedMatrix31 ((finRotate 3 ^ s) 1) 4 :=
    fun t ↦ archFacePerm_witness31_pow_fst _ 1 4
      (by
        change witnessMulAut9.1 2 - witnessMulAut9.1 0 = expectedMatrix31 1 4
        simp only [witnessMulAut9_apply]
        decide) t.val
  have hf4 : ∀ t : ℕ,
      ((archFacePerm (⊤ : SimpleGraph (ZMod 31)) witnessRot31 ^ t) witnessDart4).fst =
        (witnessDart4).fst +
          ∑ s ∈ Finset.range t, expectedMatrix31 ((finRotate 3 ^ s) 0) 4 :=
    fun t ↦ archFacePerm_witness31_pow_fst witnessDart4 0 4 (by decide) t
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [hf0]; decide
  · simp_rw [hf9]
    change List.ofFn (fun t : Fin 3 ↦ witnessMulAut9.1 0 +
      ∑ s ∈ Finset.range t.val, expectedMatrix31 ((finRotate 3 ^ s) 1) 4) = [0, 18, 15]
    simp only [witnessMulAut9_apply]
    decide
  · simp_rw [hf4]; decide
  · simp_rw [hf4]; decide

/-- Automorphism group structure and sizes for `Π_{3,5}` over `ZMod 31`:
`Aut₀(Π_{3,5}) ≃* Multiplicative (ZMod 15)`, `|Aut₀(Π_{3,5})| = 15`, and `|Aut(Π_{3,5})| = 465`. -/
theorem witness31_aut_card :
    Nonempty (embeddingAutZero (⊤ : SimpleGraph (ZMod 31)) witnessRot31 ≃*
      Multiplicative (ZMod 15)) ∧
    Nat.card (embeddingAutZero (⊤ : SimpleGraph (ZMod 31)) witnessRot31) = 15 ∧
    Nat.card (EmbeddingAut (⊤ : SimpleGraph (ZMod 31)) witnessRot31) = 465 := by
  have hpc := buratti_pos_cyclic2 (F := ZMod 31) (m := 3) (n := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    orderOf_witnessEps31 orderOf_witnessXi31
  have hcard : Nat.choose (2 * 3 * 5 + 1) 2 = 465 := by decide
  exact ⟨hpc.1, hpc.2.1, hpc.2.2.1.trans hcard⟩

end Witness31

/-! ### 4. Genuine-carrier counterexamples (`m = 1, n = 3, q = 7` and `p = 13`) -/

section ErrataCounterexamples

/-- Local primality instance for `7`, providing `Field (ZMod 7)`. -/
local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The unit `ξ₂ = 2 : (ZMod 7)ˣ` of multiplicative order `3`. -/
@[expose] def witnessXi7 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

/-- `witnessXi7` has multiplicative order `3` in `(ZMod 7)ˣ`. -/
lemma orderOf_witnessXi7 : orderOf witnessXi7 = 3 :=
  (orderOf_eq_iff (by decide : 0 < 3)).mpr ⟨by decide, by decide⟩

/-- `burattiArray 1 3 (1 : (ZMod 7)ˣ) witnessXi7` is a quasi-Heffter array `QH(1, 3; 3, 1)`. -/
theorem witnessQuasi7 :
    IsQuasiHeffterArray (burattiArray 1 3 (1 : (ZMod 7)ˣ) witnessXi7) 3 1 :=
  burattiArray_isQuasiHeffterArray (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) orderOf_one orderOf_witnessXi7

/-- The Archdeacon rotation `ρ₇` on `K₇` induced by the quasi-Heffter array
`burattiArray 1 3 (1 : (ZMod 7)ˣ) witnessXi7`. -/
@[expose] noncomputable def witnessRot7 : Equiv.Perm (⊤ : SimpleGraph (ZMod 7)).Dart :=
  burattiRot witnessQuasi7 orderOf_one orderOf_witnessXi7

/-- Definitional unfolding of `witnessRot7`. -/
lemma witnessRot7_def :
    witnessRot7 = burattiRot witnessQuasi7 orderOf_one orderOf_witnessXi7 := rfl

/-- `witnessRot7` is a valid graph rotation system on `(⊤ : SimpleGraph (ZMod 7))`. -/
theorem isGraphRotation_witnessRot7 :
    (⊤ : SimpleGraph (ZMod 7)).IsGraphRotation witnessRot7 :=
  isGraphRotation_burattiRot (by decide)
    witnessQuasi7 orderOf_one orderOf_witnessXi7

/-- Counterexample for `(m, n) = (1, 3)`, `q = 7`: odd coprime parameters with `|ZMod 7| = 7`
fail to produce a Heffter array (`colEntrySum _ 0 = 1 ≠ 0`), and the induced quasi-Heffter
rotation `witnessRot7` has no `1`-faces (`∀ d, (faceBoundaryWalk ... d).length ≠ 1`), showing
why `1 < m` and `1 < n` are necessary in `lem:glob_simple`/`B1`, `thm:pos_cyclic`, and
`thm:pos_cyclic2`. -/
theorem erratum_zmod7_counterexample :
    (Odd 1 ∧ Odd 3 ∧ Nat.Coprime 1 3 ∧ Fintype.card (ZMod 7) = 2 * 1 * 3 + 1) ∧
    (∀ ε ξ : (ZMod 7)ˣ, orderOf ε = 1 → orderOf ξ = 3 →
      colEntrySum (burattiArray 1 3 ε ξ) 0 ≠ 0 ∧
      ¬ IsSquareHeffterArray (burattiArray 1 3 ε ξ) ∧
      ¬ IsClassicalHeffterArray (k := 1) (burattiArray (F := ZMod 7) 1 3 ε ξ) 3) ∧
    (IsCompatibleOrdering (burattiRowPerm witnessQuasi7 orderOf_witnessXi7)
        (burattiColPerm witnessQuasi7 orderOf_one) ∧
      (⊤ : SimpleGraph (ZMod 7)).IsGraphRotation witnessRot7 ∧
      ¬ HasBiembeddingFaceDegrees (⊤ : SimpleGraph (ZMod 7)) witnessRot7 3 1 ∧
      ∀ d : (⊤ : SimpleGraph (ZMod 7)).Dart,
        (faceBoundaryWalk (⊤ : SimpleGraph (ZMod 7)) witnessRot7
          isGraphRotation_witnessRot7 d).length ≠ 1) := by
  have hcol_ne : ∀ ε ξ : (ZMod 7)ˣ,
      colEntrySum (burattiArray 1 3 ε ξ) 0 ≠ 0 := by
    intro ε ξ
    rw [burattiArray_def, colEntrySum_ofMatrix, Fin.sum_univ_one, burattiMatrix_apply]
    simp only [Fin.val_zero, pow_zero, mul_one, ne_eq, one_ne_zero, not_false_eq_true]
  have hdeg_ne_one : ∀ d : (⊤ : SimpleGraph (ZMod 7)).Dart,
      SimpleGraph.rotationFaceDegree (⊤ : SimpleGraph (ZMod 7)) witnessRot7
        (SimpleGraph.rotationFaceOf (⊤ : SimpleGraph (ZMod 7)) witnessRot7 d) ≠ 1 := by
    intro d hd1
    have hper :
        (SimpleGraph.rotationFacePerm (⊤ : SimpleGraph (ZMod 7)) witnessRot7 ^ 1) d = d := by
      rw [← hd1, SimpleGraph.rotationFaceDegree_eq_minimalPeriod, Equiv.Perm.coe_pow]
      exact Function.iterate_minimalPeriod
    rw [pow_one] at hper
    have hfst := congrArg (fun e : (⊤ : SimpleGraph (ZMod 7)).Dart ↦ e.fst) hper
    rw [SimpleGraph.rotationFacePerm_fst isGraphRotation_witnessRot7 d] at hfst
    exact d.adj.symm hfst
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, fun ε ξ _ _ ↦ ?_, ?_⟩
  · refine ⟨hcol_ne ε ξ, ?_, ?_⟩
    · intro hsq
      rw [isSquareHeffterArray_iff, isHeffterArray_iff] at hsq
      exact hcol_ne ε ξ (hsq.2.2 0)
    · intro hcl
      rw [isClassicalHeffterArray_iff, isHeffterArray_iff] at hcl
      exact hcol_ne ε ξ (hcl.2.2 0)
  · refine ⟨buratti_isCompatibleOrdering (by decide)
        witnessQuasi7 orderOf_one orderOf_witnessXi7,
      isGraphRotation_witnessRot7, fun hbi ↦ ?_, fun d ↦ ?_⟩
    · have d0 : (⊤ : SimpleGraph (ZMod 7)).Dart := ⟨(0, 1), by decide⟩
      rcases hbi d0 with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hdeg_ne_one d0.symm h2
      · exact hdeg_ne_one d0 h1
    · rw [length_faceBoundaryWalk]
      exact hdeg_ne_one d

/-- Counterexample for `p = 13` (Section 3 Remark, `main.tex` L349): `13` is prime and
satisfies `13 ≡ 13 [MOD 18]`, yet `13 = 2 * m * 3 + 1` forces `m = 2`, which is even (`¬ Odd m`),
showing `p ≡ 7, 13 [MOD 18]` alone is strictly weaker than `m` odd and coprime to `3`
(`p ≡ 7, 31 [MOD 36]`). -/
theorem erratum_prime13_even_m :
    Nat.Prime 13 ∧ 13 ≡ 13 [MOD 18] ∧ ∀ m : ℕ, 13 = 2 * m * 3 + 1 → ¬ Odd m :=
  ⟨by decide, by decide, fun m hm ⟨k, hk⟩ ↦ by omega⟩

end ErrataCounterexamples

end Papers.arxiv_2212_08491
