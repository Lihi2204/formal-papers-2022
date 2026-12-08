module

/-
Copyright (c) 2026 Lihi2204. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Source paper attribution (adapted work):
   This module concerns a statement of: Fedor Part, "Lower Bounds for Subset Sum in Resolution
   with Modular Counting", arXiv:2202.08214 (v3), https://arxiv.org/abs/2202.08214v3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: the statement is taken
   from the paper; the counterexample and its proof are new, were found and formalized in Lean 4
   with AI assistance (Claude), and are not part of the paper; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08214.AdditiveComb
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The prime-power form of the 0-1 satisfiability theorem fails over non-prime fields

This package formalizes `arXiv:2202.08214v1`, where linear systems live over the prime field
`ZMod p` and Theorem 5.3 (`eccSat`) states: if the row code of `M` has minimum distance
`d ≥ C_E p * m ^ 3`, then `M x = a` has a 0-1 solution for every right-hand side `a`.

The later revision `arXiv:2202.08214v3` (`gacr_v2.tex:1161-1169`, Theorem `thm:isemptyECC`, part
"Emptyness") states the same conclusion over `𝔽_q` for every prime power `q`, with threshold
`(q ln q) k ^ 3`. This module shows that the prime-power statement fails whenever `q` is not a
prime, for every threshold. Over such a field some `β` lies outside the prime subfield, while
every 0-1 combination of the columns of a 0-1 matrix lies inside it. The `m × (m D)` block matrix
whose `i`-th row is the indicator of the `i`-th block of `D` columns has minimum distance `≥ D`,
and the right-hand side `(β, …, β)` has no 0-1 solution.

The prime case, which is what this package formalizes, is unaffected: over `ZMod p` the
definitions below coincide with the package's own (`boolVecK_zmod`, `hasMatrixMinDistK_zmod`) and
`eccSat` gives a threshold (`zeroOneThreshold_zmod`).

## Main declarations

- `FieldThreshold.ZeroOneThreshold`: the shape of `eccSat`, over an arbitrary field `K`.
- `FieldThreshold.zeroOneThreshold_zmod`: over `ZMod p`, `eccSat` yields a threshold.
- `FieldThreshold.exists_unsolvable`: the explicit counterexample over a non-prime finite field.
- `FieldThreshold.not_zeroOneThreshold`: no threshold exists over a non-prime finite field.
- `FieldThreshold.not_zeroOneThreshold_galoisField`: the same for `GaloisField p e`, `2 ≤ e`.
- `FieldThreshold.not_eccSat_primePower`: the statement `c * m ^ 3 ≤ d → 0-1 solvable` fails over
  a non-prime finite field for every real constant `c`.
-/

public section

namespace Papers.arxiv_2202_08214

namespace FieldThreshold

open Finset Matrix

section Defs

variable (K : Type*) [Field K]

/-- `false ↦ 0`, `true ↦ 1` in `K` (the package's `boolToZMod`, with `ZMod p` replaced by `K`). -/
def boolToK (b : Bool) : K := if b then 1 else 0

/-- A 0-1 vector in `K ^ n` (the package's `boolVec`, with `ZMod p` replaced by `K`). -/
def boolVecK {n : ℕ} (x : Fin n → Bool) : Fin n → K := fun i ↦ boolToK K (x i)

variable {K}

/-- The row code of `A` has minimum distance at least `d` (the package's `HasMatrixMinDist`,
with `ZMod p` replaced by `K`). -/
def HasMatrixMinDistK [DecidableEq K] {k n : ℕ} (A : Matrix (Fin k) (Fin n) K) (d : ℕ) : Prop :=
  ∀ y : Fin k → K, y ≠ 0 → d ≤ hammingNorm (y ᵥ* A)

variable (K)

/-- `D` is a 0-1 solvability threshold for systems of `m` equations over `K`: every `m × n`
system whose row code has minimum distance at least `D` has a 0-1 solution for every right-hand
side (the shape of Theorem 5.3, `eccSat`). -/
def ZeroOneThreshold [DecidableEq K] (m D : ℕ) : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin m) (Fin n) K) (d : ℕ), HasMatrixMinDistK M d → D ≤ d →
    ∀ a : Fin m → K, ∃ x : Fin n → Bool, M *ᵥ boolVecK K x = a

end Defs

/-! ### Agreement with the package's definitions over `ZMod p` -/

theorem boolVecK_zmod (p : ℕ) [Fact p.Prime] {n : ℕ} (x : Fin n → Bool) :
    boolVecK (ZMod p) x = boolVec p x := by
  funext i
  simp [boolVecK, boolToK, boolVec_apply, boolToZMod]

theorem hasMatrixMinDistK_zmod {p k n : ℕ} [Fact p.Prime] (A : Matrix (Fin k) (Fin n) (ZMod p))
    (d : ℕ) : HasMatrixMinDistK A d ↔ HasMatrixMinDist A d := by
  rw [hasMatrixMinDist_iff]
  exact Iff.rfl

/-- Over a prime field, Theorem 5.3 (`eccSat`) yields a threshold. -/
theorem zeroOneThreshold_zmod (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ZeroOneThreshold (ZMod p) m ⌈C_E p * (m : ℝ) ^ 3⌉₊ := by
  intro n M d hM hd a
  have hd' : C_E p * (m : ℝ) ^ 3 ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hd)
  obtain ⟨x, hx⟩ := eccSat ((hasMatrixMinDistK_zmod M d).1 hM) hd' a
  exact ⟨x, by rw [boolVecK_zmod]; exact hx⟩

/-! ### The counterexample over non-prime finite fields -/

/-- A finite sum of zeros and ones in a semiring is a natural-number cast. -/
theorem exists_natCast_eq_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, f i = 0 ∨ f i = 1) : ∃ N : ℕ, ∑ i ∈ s, f i = (N : R) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨N, hN⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, hN]
    rcases hf i (Finset.mem_insert_self i s) with h | h
    · exact ⟨N, by rw [h, zero_add]⟩
    · exact ⟨N + 1, by rw [h, Nat.cast_add, Nat.cast_one, add_comm]⟩

/-- In a finite field whose cardinality is not a prime, some element is not the cast of a
natural number, i.e. lies outside the prime subfield. -/
theorem exists_not_natCast (K : Type*) [Field K] [Finite K] (hK : ¬ (Nat.card K).Prime) :
    ∃ β : K, ∀ N : ℕ, (N : K) ≠ β := by
  classical
  cases nonempty_fintype K
  by_contra hcon
  push Not at hcon
  set p := ringChar K with hp
  have : CharP K p := ringChar.charP K
  obtain ⟨e, hpp, hcard⟩ := FiniteField.card K p
  have hsurj : Function.Surjective (fun i : Fin p ↦ ((i : ℕ) : K)) := by
    intro β
    obtain ⟨N, hN⟩ := hcon β
    have : NeZero p := ⟨hpp.ne_zero⟩
    refine ⟨⟨N % p, Nat.mod_lt _ hpp.pos⟩, ?_⟩
    change ((N % p : ℕ) : K) = β
    rw [← hN]
    exact (CharP.natCast_eq_natCast_mod K p N).symm
  have hle : Fintype.card K ≤ p := by
    simpa using Fintype.card_le_of_surjective _ hsurj
  rw [hcard] at hle
  have he : (e : ℕ) = 1 := by
    have h1 : (e : ℕ) ≤ 1 := by
      by_contra h
      push Not at h
      have : p ^ 2 ≤ p ^ (e : ℕ) := Nat.pow_le_pow_right hpp.pos h
      have : p * p ≤ p := by nlinarith [sq p]
      nlinarith [hpp.two_le]
    have := e.pos
    omega
  apply hK
  rw [Nat.card_eq_fintype_card, hcard, he, pow_one]
  exact hpp

/-- The `m × (m * D)` matrix whose `i`-th row is the indicator of the `i`-th block of `D`
columns. All entries are `0` or `1`. -/
def blockMatrix (K : Type*) [Field K] (m D : ℕ) : Matrix (Fin m) (Fin (m * D)) K :=
  fun i j ↦ if (finProdFinEquiv.symm j).1 = i then 1 else 0

theorem vecMul_blockMatrix {K : Type*} [Field K] (m D : ℕ) (y : Fin m → K) (j : Fin (m * D)) :
    (y ᵥ* blockMatrix K m D) j = y (finProdFinEquiv.symm j).1 := by
  simp [Matrix.vecMul, dotProduct, blockMatrix]

/-- The block matrix has minimum distance at least `D`. -/
theorem hasMatrixMinDistK_blockMatrix {K : Type*} [Field K] [DecidableEq K] (m D : ℕ) :
    HasMatrixMinDistK (blockMatrix K m D) D := by
  intro y hy
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (funext h)
  rw [hammingNorm]
  have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin D)))
    (t := Finset.univ.filter fun j ↦ (y ᵥ* blockMatrix K m D) j ≠ 0)
    (fun t ↦ finProdFinEquiv (i, t))
    (by
      intro t _
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [vecMul_blockMatrix, Equiv.symm_apply_apply]
      exact hi)
    (by
      intro t _ t' _ h
      simpa using finProdFinEquiv.injective h)
  simpa using this

/-- Every 0-1 combination of the columns of the block matrix has natural-number-cast entries. -/
theorem exists_natCast_eq_blockMatrix_mulVec {K : Type*} [Field K] (m D : ℕ)
    (x : Fin (m * D) → Bool) (i : Fin m) :
    ∃ N : ℕ, (blockMatrix K m D *ᵥ boolVecK K x) i = (N : K) := by
  simp only [Matrix.mulVec, dotProduct]
  refine exists_natCast_eq_sum _ _ fun j _ ↦ ?_
  simp only [blockMatrix, boolVecK, boolToK]
  split_ifs <;> simp

/-- **Counterexample over non-prime finite fields.** If `K` is a finite field whose cardinality
is not a prime, then for every number of equations `1 ≤ m` and every candidate threshold `D`
there is an `m × n` matrix whose row code has minimum distance at least `D`, and a right-hand side
without 0-1 solution. -/
theorem exists_unsolvable {K : Type*} [Field K] [Finite K] [DecidableEq K]
    (hK : ¬ (Nat.card K).Prime) (m : ℕ) (hm : 1 ≤ m) (D : ℕ) :
    ∃ (n : ℕ) (M : Matrix (Fin m) (Fin n) K) (a : Fin m → K),
      HasMatrixMinDistK M D ∧ ∀ x : Fin n → Bool, M *ᵥ boolVecK K x ≠ a := by
  obtain ⟨β, hβ⟩ := exists_not_natCast K hK
  refine ⟨m * D, blockMatrix K m D, fun _ ↦ β, hasMatrixMinDistK_blockMatrix m D, ?_⟩
  intro x hx
  obtain ⟨N, hN⟩ := exists_natCast_eq_blockMatrix_mulVec (K := K) m D x ⟨0, hm⟩
  rw [hx] at hN
  exact hβ N hN.symm

/-- Over a non-prime finite field there is no 0-1 solvability threshold, for any `1 ≤ m`. -/
theorem not_zeroOneThreshold {K : Type*} [Field K] [Finite K] [DecidableEq K]
    (hK : ¬ (Nat.card K).Prime) (m : ℕ) (hm : 1 ≤ m) (D : ℕ) : ¬ ZeroOneThreshold K m D := by
  intro h
  obtain ⟨n, M, a, hM, hna⟩ := exists_unsolvable hK m hm D
  obtain ⟨x, hx⟩ := h n M D hM le_rfl a
  exact hna x hx

/-- The prime-power form, for `q = p ^ e` with `2 ≤ e`: `GaloisField p e` has no 0-1
solvability threshold. -/
theorem not_zeroOneThreshold_galoisField (p e : ℕ) [Fact p.Prime] (he : 2 ≤ e)
    [DecidableEq (GaloisField p e)] (m : ℕ) (hm : 1 ≤ m) (D : ℕ) :
    ¬ ZeroOneThreshold (GaloisField p e) m D := by
  refine not_zeroOneThreshold ?_ m hm D
  rw [GaloisField.card p e (by omega)]
  exact Nat.Prime.not_prime_pow he

/-- The statement "`c * m ^ 3 ≤ d` implies 0-1 solvability" fails over every non-prime finite
field, for every real constant `c` (in particular for `c = q ln q` and `c = (q + 1) ln q`). -/
theorem not_eccSat_primePower {K : Type*} [Field K] [Finite K] [DecidableEq K]
    (hK : ¬ (Nat.card K).Prime) (c : ℝ) :
    ¬ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) K) (d : ℕ), HasMatrixMinDistK M d →
        c * (m : ℝ) ^ 3 ≤ (d : ℝ) →
          ∀ a : Fin m → K, ∃ x : Fin n → Bool, M *ᵥ boolVecK K x = a := by
  intro h
  refine not_zeroOneThreshold hK 1 le_rfl ⌈c⌉₊ ?_
  intro n M d hM hd a
  refine h 1 n M d hM ?_ a
  have : c ≤ (d : ℝ) := (Nat.le_ceil c).trans (by exact_mod_cast hd)
  simpa using this

section GF25

/-- `5` is prime (local instance, used only to form `GaloisField 5 2`). -/
local instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

open scoped Classical in
/-- Concrete instance: the field with `25` elements (characteristic `5`, as assumed in
`arXiv:2202.08214v3`) has no 0-1 solvability threshold. -/
theorem not_zeroOneThreshold_GF25 (m : ℕ) (hm : 1 ≤ m) (D : ℕ) :
    ¬ ZeroOneThreshold (GaloisField 5 2) m D :=
  not_zeroOneThreshold_galoisField 5 2 le_rfl m hm D

end GF25

end FieldThreshold

end Papers.arxiv_2202_08214
