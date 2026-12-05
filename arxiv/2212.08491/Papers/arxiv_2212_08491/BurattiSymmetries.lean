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
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2212_08491.EmbeddingAutomorphisms

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

/-!
# Buratti Symmetries, Full Automorphism Group, and Infinite Prime Family

Formalizes Section 3 (`lem:glob_simple`/`B1`, `prop:orderings`, `thm:pos_cyclic`, the
unlabelled proposition characterizing `Aut₀⁺(Π_{m,n}) ≃* Multiplicative (ZMod (m * n))`,
`thm:pos_cyclic2`, and the infinite prime family remark) of Costa and Mella's paper
*A class of highly symmetric Archdeacon embeddings*, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2212_08491

open HeffterArray

/-! ### 1. Rank-one column remark and Buratti theorem `B1` (`lem:glob_simple`) -/

/-- Every rank-one array with `0 < m` rows over a nontrivial commutative semiring has all
columns scalar multiples of a single nonzero column vector. -/
theorem isRankOne_implies_col_multiple {m n : ℕ} {F : Type*} [CommSemiring F] [Nontrivial F]
    (hm : 0 < m) {A : PartiallyFilledArray m n F} (hrank : IsRankOne A) :
    ∃ Y : Fin m → F, Y ≠ 0 ∧ ∀ j : Fin n, ∃ d : F, ∀ i : Fin m, A i j = some (d * Y i) := by
  rw [isRankOne_iff] at hrank
  obtain ⟨X, _, hrows⟩ := hrank
  choose c hc using hrows
  by_cases hc0 : c = 0
  · refine ⟨fun _ ↦ 1, fun h1 ↦ one_ne_zero (congr_fun h1 ⟨0, hm⟩), fun j ↦ ⟨0, fun i ↦ ?_⟩⟩
    rw [hc i j, hc0, Pi.zero_apply, zero_mul, zero_mul]
  · exact ⟨c, hc0, fun j ↦ ⟨X j, fun i ↦ by rw [hc i j, mul_comm]⟩⟩

/-- Buratti's rank-one theorem (`B1` / `lem:glob_simple`): for `1 < m`, `1 < n` odd coprime,
`Fintype.card F = 2 * m * n + 1`, `orderOf ε = m`, and `orderOf ξ = n`, `burattiArray m n ε ξ`
is rank-one, globally simple, and a totally filled rectangular Heffter array `H(m, n)`. -/
theorem burattiArray_theorem_B1 {m n : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F] {ε ξ : Fˣ}
    (hm : 1 < m) (hn : 1 < n) (hm_odd : Odd m) (hn_odd : Odd n)
    (hcop : Nat.Coprime m n) (hcard : Fintype.card F = 2 * m * n + 1)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) :
    IsRankOne (burattiArray m n ε ξ) ∧ IsGloballySimple (burattiArray m n ε ξ) ∧
      IsSquareHeffterArray (burattiArray m n ε ξ) :=
  ⟨burattiArray_isRankOne ε ξ (Nat.zero_lt_of_lt hm) (Nat.zero_lt_of_lt hn),
    burattiArray_isGloballySimple hm hn hε hξ,
    burattiArray_isSquareHeffterArray hm hn hm_odd hn_odd hcop hcard hε hξ⟩

/-- Existential form of `burattiArray_theorem_B1` over any finite field of size `2 * m * n + 1`. -/
theorem exists_burattiArray_theorem_B1 {m n : ℕ} {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    (hm : 1 < m) (hn : 1 < n) (hm_odd : Odd m) (hn_odd : Odd n)
    (hcop : Nat.Coprime m n) (hcard : Fintype.card F = 2 * m * n + 1) :
    ∃ ε ξ : Fˣ, orderOf ε = m ∧ orderOf ξ = n ∧
      IsRankOne (burattiArray m n ε ξ) ∧ IsGloballySimple (burattiArray m n ε ξ) ∧
      IsSquareHeffterArray (burattiArray m n ε ξ) := by
  obtain ⟨⟨ε, hε⟩, ⟨ξ, hξ⟩⟩ :=
    exists_orderOf_eq_of_card_eq (Nat.zero_lt_of_lt hm) (Nat.zero_lt_of_lt hn) hcard
  exact ⟨ε, ξ, hε, hξ, burattiArray_theorem_B1 hm hn hm_odd hn_odd hcop hcard hε hξ⟩

/-! ### 2. Dinitz--Mattern proposition (`prop:orderings`) -/

/-- Dinitz--Mattern Proposition (`prop:orderings`): for any cell-injective `m × n` matrix `M` over
an arbitrary type `α` (`[DecidableEq α]`) and any `ℓ ≤ m` with `Nat.Coprime (m - 2 * ℓ).natAbs n`
(which forces at least one of `m` or `n` to be odd), the Dinitz--Mattern row orderings and natural
column orderings are compatible. -/
theorem prop_orderings {m n : ℕ} {α : Type*} [DecidableEq α]
    (M : Fin m → Fin n → α) (hinj : Function.Injective (Function.uncurry M))
    (ℓ : ℕ) (hℓ : ℓ ≤ m) (hcop : Nat.Coprime (m - 2 * (ℓ : ℤ)).natAbs n) :
    IsCompatibleOrdering
      (matrixRowPerm M hinj (dinitzMatternRowOrderings M hinj ℓ))
      (matrixColPerm M hinj fun j ↦
        naturalColOrdering M j (col_injective_of_uncurry_injective M hinj j)) :=
  dinitzMattern_isCompatibleOrdering M hinj ℓ hℓ hcop

/-! ### 3. Buratti natural orderings and Archdeacon embedding (`thm:pos_cyclic`) -/

private lemma finCongr_finRotate_apply {a b : ℕ} (h : a = b) (j : Fin b) :
    finCongr h (finRotate a ((finCongr h).symm j)) = finRotate b j := by
  subst h; rfl

section Orderings

variable {m n : ℕ} {F : Type*} [Field F] [DecidableEq F]

/-- Natural left-to-right ordering of row `i` of `burattiArray m n ε ξ`. -/
@[expose] noncomputable def burattiRowOrderings (ε ξ : Fˣ) (hξ : orderOf ξ = n) (i : Fin m) :
    SetOrdering (rowEntrySet (burattiArray m n ε ξ) i) :=
  naturalRowOrdering (burattiMatrix m n ε ξ) i (burattiMatrix_row_injective hξ i)

/-- Definitional unfolding of `burattiRowOrderings`. -/
lemma burattiRowOrderings_def (ε ξ : Fˣ) (hξ : orderOf ξ = n) (i : Fin m) :
    burattiRowOrderings ε ξ hξ i =
      naturalRowOrdering (burattiMatrix m n ε ξ) i (burattiMatrix_row_injective hξ i) := rfl

/-- Natural top-to-bottom ordering of column `j` of `burattiArray m n ε ξ`. -/
@[expose] noncomputable def burattiColOrderings (ε ξ : Fˣ) (hε : orderOf ε = m) (j : Fin n) :
    SetOrdering (colEntrySet (burattiArray m n ε ξ) j) :=
  naturalColOrdering (burattiMatrix m n ε ξ) j (burattiMatrix_col_injective hε j)

/-- Definitional unfolding of `burattiColOrderings`. -/
lemma burattiColOrderings_def (ε ξ : Fˣ) (hε : orderOf ε = m) (j : Fin n) :
    burattiColOrderings ε ξ hε j =
      naturalColOrdering (burattiMatrix m n ε ξ) j (burattiMatrix_col_injective hε j) := rfl

/-- Every natural row ordering of `burattiArray m n ε ξ` is simple for `1 < m`, `1 < n`. -/
lemma burattiRowOrderings_isSimple (ε ξ : Fˣ) (hm : 1 < m) (hn : 1 < n)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) :
    ∀ i : Fin m, IsSimpleOrdering (burattiRowOrderings ε ξ hξ i) := by
  have hgs := burattiArray_isGloballySimple hm hn hε hξ
  rw [burattiArray_def, isGloballySimple_ofMatrix_iff (burattiMatrix m n ε ξ)
    (burattiMatrix_row_injective hξ) (burattiMatrix_col_injective hε)] at hgs
  exact hgs.1

/-- Every natural column ordering of `burattiArray m n ε ξ` is simple for `1 < m`, `1 < n`. -/
lemma burattiColOrderings_isSimple (ε ξ : Fˣ) (hm : 1 < m) (hn : 1 < n)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) :
    ∀ j : Fin n, IsSimpleOrdering (burattiColOrderings ε ξ hε j) := by
  have hgs := burattiArray_isGloballySimple hm hn hε hξ
  rw [burattiArray_def, isGloballySimple_ofMatrix_iff (burattiMatrix m n ε ξ)
    (burattiMatrix_row_injective hξ) (burattiMatrix_col_injective hε)] at hgs
  exact hgs.2

end Orderings

section PermsAndRot

variable {m n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Natural row-cycle permutation `ω_r` on `entrySet (burattiArray m n ε ξ)`. -/
@[expose] noncomputable def burattiRowPerm {ε ξ : Fˣ}
    (hA : IsQuasiHeffterArray (burattiArray m n ε ξ) n m) (hξ : orderOf ξ = n) :
    Equiv.Perm (entrySet (burattiArray m n ε ξ)) :=
  rowPerm hA (burattiRowOrderings ε ξ hξ)

/-- Definitional unfolding of `burattiRowPerm`. -/
lemma burattiRowPerm_def {ε ξ : Fˣ}
    (hA : IsQuasiHeffterArray (burattiArray m n ε ξ) n m) (hξ : orderOf ξ = n) :
    burattiRowPerm hA hξ = rowPerm hA (burattiRowOrderings ε ξ hξ) := rfl

/-- Evaluation of `burattiRowPerm` on matrix cell `(i, j)`. -/
lemma burattiRowPerm_matrix {ε ξ : Fˣ}
    (hA : IsQuasiHeffterArray (burattiArray m n ε ξ) n m)
    (hξ : orderOf ξ = n) (i : Fin m) (j : Fin n)
    (hj : burattiMatrix m n ε ξ i j ∈ entrySet (burattiArray m n ε ξ)) :
    (burattiRowPerm hA hξ ⟨burattiMatrix m n ε ξ i j, hj⟩).1 =
      burattiMatrix m n ε ξ i (finRotate n j) := by
  have hrow : burattiMatrix m n ε ξ i j ∈ rowEntrySet (burattiArray m n ε ξ) i :=
    mem_rowEntrySet_iff.mpr ⟨j, burattiArray_apply m n ε ξ i j⟩
  rw [burattiRowPerm_def, coe_rowPerm_apply_of_mem hA (burattiRowOrderings ε ξ hξ) hrow,
    cyclePerm_apply, burattiRowOrderings_def]
  let R := naturalRowOrdering (burattiMatrix m n ε ξ) i (burattiMatrix_row_injective hξ i)
  change (R (finRotate _ (R.symm ⟨burattiMatrix m n ε ξ i j, hrow⟩))).1 = _
  rw [naturalRowOrdering_symm_apply _ i _ j hrow, coe_naturalRowOrdering_apply,
    finCongr_finRotate_apply]

/-- Natural column-cycle permutation `ω_c` on `entrySet (burattiArray m n ε ξ)`. -/
@[expose] noncomputable def burattiColPerm {ε ξ : Fˣ}
    (hA : IsQuasiHeffterArray (burattiArray m n ε ξ) n m) (hε : orderOf ε = m) :
    Equiv.Perm (entrySet (burattiArray m n ε ξ)) :=
  colPerm hA (burattiColOrderings ε ξ hε)

/-- Definitional unfolding of `burattiColPerm`. -/
lemma burattiColPerm_def {ε ξ : Fˣ}
    (hA : IsQuasiHeffterArray (burattiArray m n ε ξ) n m) (hε : orderOf ε = m) :
    burattiColPerm hA hε = colPerm hA (burattiColOrderings ε ξ hε) := rfl

/-- Evaluation of `burattiColPerm` on matrix cell `(i, j)`. -/
lemma burattiColPerm_matrix {ε ξ : Fˣ}
    (hA : IsQuasiHeffterArray (burattiArray m n ε ξ) n m)
    (hε : orderOf ε = m) (i : Fin m) (j : Fin n)
    (hi : burattiMatrix m n ε ξ i j ∈ entrySet (burattiArray m n ε ξ)) :
    (burattiColPerm hA hε ⟨burattiMatrix m n ε ξ i j, hi⟩).1 =
      burattiMatrix m n ε ξ (finRotate m i) j := by
  have hcol : burattiMatrix m n ε ξ i j ∈ colEntrySet (burattiArray m n ε ξ) j :=
    mem_colEntrySet_iff.mpr ⟨i, burattiArray_apply m n ε ξ i j⟩
  rw [burattiColPerm_def, coe_colPerm_apply_of_mem hA (burattiColOrderings ε ξ hε) hcol,
    cyclePerm_apply, burattiColOrderings_def]
  let C := naturalColOrdering (burattiMatrix m n ε ξ) j (burattiMatrix_col_injective hε j)
  change (C (finRotate _ (C.symm ⟨burattiMatrix m n ε ξ i j, hcol⟩))).1 = _
  rw [naturalColOrdering_symm_apply _ j _ i hcol, coe_naturalColOrdering_apply,
    finCongr_finRotate_apply]

/-- Archdeacon dart rotation `Π_{m,n}` induced by `burattiArray m n ε ξ`. -/
@[expose] noncomputable def burattiRot {ε ξ : Fˣ}
    (hA : IsQuasiHeffterArray (burattiArray m n ε ξ) n m)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) : Equiv.Perm (⊤ : SimpleGraph F).Dart :=
  archdeaconRot hA (burattiRowPerm hA hξ) (burattiColPerm hA hε)

/-- Definitional unfolding of `burattiRot`. -/
lemma burattiRot_def {ε ξ : Fˣ}
    (hA : IsQuasiHeffterArray (burattiArray m n ε ξ) n m)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) :
    burattiRot hA hε hξ = archdeaconRot hA (burattiRowPerm hA hξ) (burattiColPerm hA hε) := rfl

/-- Applying `burattiRot` preserves the source vertex `d.fst`. -/
@[simp] lemma burattiRot_fst {ε ξ : Fˣ}
    (hA : IsQuasiHeffterArray (burattiArray m n ε ξ) n m)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) (d : (⊤ : SimpleGraph F).Dart) :
    (burattiRot hA hε hξ d).fst = d.fst := rfl

/-- Head vertex of `burattiRot` in terms of `archdeaconLocalRot`. -/
@[simp] lemma burattiRot_snd {ε ξ : Fˣ}
    (hA : IsQuasiHeffterArray (burattiArray m n ε ξ) n m)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) (d : (⊤ : SimpleGraph F).Dart) :
    (burattiRot hA hε hξ d).snd =
      d.fst + (archdeaconLocalRot hA (burattiRowPerm hA hξ) (burattiColPerm hA hε)
        ⟨d.snd - d.fst, sub_ne_zero.mpr d.adj.symm⟩).1 := rfl

/-- The natural row and column permutations of `burattiArray m n ε ξ` are compatible. -/
theorem buratti_isCompatibleOrdering {ε ξ : Fˣ} (hcop : Nat.Coprime m n)
    (hA : IsQuasiHeffterArray (burattiArray m n ε ξ) n m)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) :
    IsCompatibleOrdering (burattiRowPerm hA hξ) (burattiColPerm hA hε) := by
  have hinj := burattiMatrix_injective hε hξ hcop
  have hA' : IsQuasiHeffterArray (ofMatrix (burattiMatrix m n ε ξ)) n m := hA
  change IsCompatibleOrdering
    (rowPerm hA' fun i ↦ naturalRowOrdering (burattiMatrix m n ε ξ) i
      (row_injective_of_uncurry_injective (burattiMatrix m n ε ξ) hinj i))
    (colPerm hA' fun j ↦ naturalColOrdering (burattiMatrix m n ε ξ) j
      (col_injective_of_uncurry_injective (burattiMatrix m n ε ξ) hinj j))
  rw [← matrixRowPerm_eq_rowPerm (burattiMatrix m n ε ξ) hinj hA',
    ← matrixColPerm_eq_colPerm (burattiMatrix m n ε ξ) hinj hA']
  exact natural_isCompatibleOrdering (burattiMatrix m n ε ξ) hinj hcop

/-- `burattiRot` is a graph rotation system on `(⊤ : SimpleGraph F)`. -/
theorem isGraphRotation_burattiRot {ε ξ : Fˣ} (hcop : Nat.Coprime m n)
    (hA : IsQuasiHeffterArray (burattiArray m n ε ξ) n m)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) :
    (⊤ : SimpleGraph F).IsGraphRotation (burattiRot hA hε hξ) :=
  isGraphRotation_archdeaconRot hA (buratti_isCompatibleOrdering hcop hA hε hξ)

/-- Quasi-Heffter property of `burattiArray m n ε ξ` under `1 < m`, `1 < n`. -/
lemma burattiArray_isQuasi {ε ξ : Fˣ} (hm : 1 < m) (hn : 1 < n) (hm_odd : Odd m) (hn_odd : Odd n)
    (hcop : Nat.Coprime m n) (hcard : Fintype.card F = 2 * m * n + 1)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) :
    IsQuasiHeffterArray (burattiArray m n ε ξ) n m :=
  burattiArray_isQuasiHeffterArray (Nat.zero_lt_of_lt hm) (Nat.zero_lt_of_lt hn)
    hm_odd hn_odd hcop hcard hε hξ

/-- Theorem `thm:pos_cyclic`: for `1 < m`, `1 < n` odd coprime, `Fintype.card F = 2 * m * n + 1`,
`orderOf ε = m`, and `orderOf ξ = n`, the natural row and column orderings of
`burattiArray m n ε ξ` are simple and compatible, inducing an Archdeacon biembedding of `K_F`
whose faces are simple cycles of lengths `m` and `n` with `F ≤ Aut⁺(Π_{m,n})`. -/
theorem buratti_pos_cyclic {ε ξ : Fˣ} (hm : 1 < m) (hn : 1 < n) (hm_odd : Odd m) (hn_odd : Odd n)
    (hcop : Nat.Coprime m n) (hcard : Fintype.card F = 2 * m * n + 1)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) :
    let hA := burattiArray_isQuasi hm hn hm_odd hn_odd hcop hcard hε hξ
    let ρ := burattiRot hA hε hξ
    let hρ := isGraphRotation_burattiRot hcop hA hε hξ
    (∀ i : Fin m, IsSimpleOrdering (burattiRowOrderings ε ξ hξ i)) ∧
      (∀ j : Fin n, IsSimpleOrdering (burattiColOrderings ε ξ hε j)) ∧
      IsCompatibleOrdering (burattiRowPerm hA hξ) (burattiColPerm hA hε) ∧
      (⊤ : SimpleGraph F).IsGraphRotation ρ ∧ HasBiembeddingFaceDegrees (⊤ : SimpleGraph F) ρ n m ∧
      (∀ d : (⊤ : SimpleGraph F).Dart, (faceBoundaryWalk (⊤ : SimpleGraph F) ρ hρ d).IsCycle ∧
        (((faceBoundaryWalk (⊤ : SimpleGraph F) ρ hρ d).length = n ∧
          (faceBoundaryWalk (⊤ : SimpleGraph F) ρ hρ d.symm).length = m) ∨
         ((faceBoundaryWalk (⊤ : SimpleGraph F) ρ hρ d).length = m ∧
          (faceBoundaryWalk (⊤ : SimpleGraph F) ρ hρ d.symm).length = n))) ∧
      (∀ g : F, translationAut hA (burattiRowPerm hA hξ) (burattiColPerm hA hε) g ∈
        embeddingAutPlus (⊤ : SimpleGraph F) ρ) := by
  intro hA ρ hρ
  have hH := burattiArray_isSquareHeffterArray hm hn hm_odd hn_odd hcop hcard hε hξ
  have hR := burattiRowOrderings_isSimple ε ξ hm hn hε hξ
  have hC := burattiColOrderings_isSimple ε ξ hm hn hε hξ
  have hcompat := buratti_isCompatibleOrdering hcop hA hε hξ
  have hbi := heffterBiemb hH (burattiRowOrderings ε ξ hξ) (burattiColOrderings ε ξ hε) hcompat
  have hcyc := (heffterBiemb_simple hH (burattiRowOrderings ε ξ hξ)
    (burattiColOrderings ε ξ hε) hcompat hR hC).2.2.1
  exact ⟨hR, hC, hcompat, hρ, hbi.2.2.1, hcyc, hbi.2.2.2.1⟩

end PermsAndRot

/-! ### 4. Multiplicative symmetries and orientation-preserving stabilizer (`Aut₀⁺(Π_{m,n})`) -/

private lemma pow_mod_of_pow_eq_one {G : Type*} [Monoid G] {x : G} {k : ℕ}
    (hk : x ^ k = 1) (t : ℕ) : x ^ (t % k) = x ^ t := by
  conv_rhs => rw [← Nat.div_add_mod t k, pow_add, pow_mul, hk, one_pow, one_mul]

private lemma unit_pow_add_mod {F : Type*} [Field F] {u : Fˣ} {k : ℕ}
    (hu : orderOf u = k) (a b : Fin k) :
    (u : F) ^ (a.val + b.val) = (u : F) ^ (a + b).val := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Fin.val_add,
    pow_mod_of_pow_eq_one (hu ▸ pow_orderOf_eq_one u)]

section MulGraphIso

variable {F : Type*} [Field F]

/-- Multiplication by a unit `η : Fˣ` as a graph automorphism `z ↦ (η : F) * z`. -/
@[expose] def burattiMulGraphIso (η : Fˣ) : (⊤ : SimpleGraph F) ≃g (⊤ : SimpleGraph F) where
  toEquiv := Equiv.mulLeft₀ (η : F) (Units.ne_zero η)
  map_rel_iff' := by simp

/-- Underlying equivalence of `burattiMulGraphIso η`. -/
lemma burattiMulGraphIso_toEquiv (η : Fˣ) :
    (burattiMulGraphIso η).toEquiv = Equiv.mulLeft₀ (η : F) (Units.ne_zero η) := rfl

/-- Evaluation of `burattiMulGraphIso η`. -/
@[simp] lemma burattiMulGraphIso_apply (η : Fˣ) (z : F) :
    burattiMulGraphIso η z = (η : F) * z := rfl

/-- Evaluation of `(burattiMulGraphIso η).symm`. -/
@[simp] lemma burattiMulGraphIso_symm_apply (η : Fˣ) (z : F) :
    (burattiMulGraphIso η).symm z = ((η⁻¹ : Fˣ) : F) * z := by
  change (Equiv.mulLeft₀ (η : F) (Units.ne_zero η)).symm z = _
  simp [Equiv.mulLeft₀_symm_apply]

end MulGraphIso

/-- Multiplication by `ε ^ i'.val * ξ ^ j'.val` shifts `(i, j)` in `burattiMatrix`. -/
theorem burattiMatrix_mul_shift {m n : ℕ} {F : Type*} [Field F] {ε ξ : Fˣ}
    (hε : orderOf ε = m) (hξ : orderOf ξ = n)
    (i' : Fin m) (j' : Fin n) (i : Fin m) (j : Fin n) :
    ((ε ^ i'.val * ξ ^ j'.val : Fˣ) : F) * burattiMatrix m n ε ξ i j =
      burattiMatrix m n ε ξ (i' + i) (j' + j) := by
  rw [burattiMatrix_apply, burattiMatrix_apply]; push_cast
  rw [← unit_pow_add_mod hε, ← unit_pow_add_mod hξ, pow_add, pow_add]; ring

private lemma mul_mem_entrySet_burattiArray {m n : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {ε ξ : Fˣ} (hε : orderOf ε = m) (hξ : orderOf ξ = n) (i' : Fin m) (j' : Fin n) {a : F}
    (ha : a ∈ entrySet (burattiArray m n ε ξ)) :
    ((ε ^ i'.val * ξ ^ j'.val : Fˣ) : F) * a ∈ entrySet (burattiArray m n ε ξ) := by
  obtain ⟨i, j, hij⟩ := mem_entrySet_iff.mp ha
  rw [burattiArray_def, ofMatrix_apply, Option.some.injEq] at hij
  refine mem_entrySet_iff.mpr ⟨i' + i, j' + j, ?_⟩
  rw [burattiArray_def, ofMatrix_apply, Option.some.injEq, ← hij,
    ← burattiMatrix_mul_shift hε hξ i' j' i j]

/-- Multiplication by `ε ^ i'.val * ξ ^ j'.val` preserves `entrySet (burattiArray m n ε ξ)`. -/
theorem mul_mem_entrySet_burattiArray_iff {m n : ℕ} {F : Type*} [Field F] [DecidableEq F]
    {ε ξ : Fˣ} (hε : orderOf ε = m) (hξ : orderOf ξ = n) (i' : Fin m) (j' : Fin n) (a : F) :
    ((ε ^ i'.val * ξ ^ j'.val : Fˣ) : F) * a ∈ entrySet (burattiArray m n ε ξ) ↔
      a ∈ entrySet (burattiArray m n ε ξ) := by
  have := i'.neZero; have := j'.neZero
  refine ⟨fun ha ↦ ?_, mul_mem_entrySet_burattiArray hε hξ i' j'⟩
  have hinv : (ε ^ (-i').val * ξ ^ (-j').val) * (ε ^ i'.val * ξ ^ j'.val) = 1 := by
    apply Units.ext; push_cast
    have h1 := burattiMatrix_mul_shift hε hξ (-i') (-j') i' j'
    rw [neg_add_cancel, neg_add_cancel] at h1
    simpa [burattiMatrix_apply] using h1
  simpa [← mul_assoc, ← Units.val_mul, hinv] using
    mul_mem_entrySet_burattiArray hε hξ (-i') (-j') ha

section BurattiMulEquivariance

variable {m n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ε ξ : Fˣ}

/-- Equivariance of `burattiRowPerm` under multiplication by `ε ^ i'.val * ξ ^ j'.val`. -/
lemma mul_burattiRowPerm_eq (hA : IsQuasiHeffterArray (burattiArray m n ε ξ) n m)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) (i' : Fin m) (j' : Fin n)
    {a : F} (ha : a ∈ entrySet (burattiArray m n ε ξ))
    (ha' : ((ε ^ i'.val * ξ ^ j'.val : Fˣ) : F) * a ∈ entrySet (burattiArray m n ε ξ)) :
    ((ε ^ i'.val * ξ ^ j'.val : Fˣ) : F) * (burattiRowPerm hA hξ ⟨a, ha⟩).1 =
      (burattiRowPerm hA hξ ⟨((ε ^ i'.val * ξ ^ j'.val : Fˣ) : F) * a, ha'⟩).1 := by
  obtain ⟨i, j, hij⟩ := mem_entrySet_iff.mp ha
  rw [burattiArray_def, ofMatrix_apply, Option.some.injEq] at hij
  subst hij; have := j.neZero
  have ha'' : burattiMatrix m n ε ξ (i' + i) (j' + j) ∈ entrySet (burattiArray m n ε ξ) :=
    burattiMatrix_mul_shift hε hξ i' j' i j ▸ ha'
  rw [burattiRowPerm_matrix hA hξ i j ha, burattiMatrix_mul_shift hε hξ i' j' i (finRotate n j),
    show (⟨_, ha'⟩ : entrySet (burattiArray m n ε ξ)) = ⟨_, ha''⟩ from
      Subtype.ext (burattiMatrix_mul_shift hε hξ i' j' i j),
    burattiRowPerm_matrix hA hξ (i' + i) (j' + j) ha'', finRotate_apply, finRotate_apply,
    add_assoc]

/-- Equivariance of `burattiColPerm` under multiplication by `ε ^ i'.val * ξ ^ j'.val`. -/
lemma mul_burattiColPerm_eq (hA : IsQuasiHeffterArray (burattiArray m n ε ξ) n m)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) (i' : Fin m) (j' : Fin n)
    {a : F} (ha : a ∈ entrySet (burattiArray m n ε ξ))
    (ha' : ((ε ^ i'.val * ξ ^ j'.val : Fˣ) : F) * a ∈ entrySet (burattiArray m n ε ξ)) :
    ((ε ^ i'.val * ξ ^ j'.val : Fˣ) : F) * (burattiColPerm hA hε ⟨a, ha⟩).1 =
      (burattiColPerm hA hε ⟨((ε ^ i'.val * ξ ^ j'.val : Fˣ) : F) * a, ha'⟩).1 := by
  obtain ⟨i, j, hij⟩ := mem_entrySet_iff.mp ha
  rw [burattiArray_def, ofMatrix_apply, Option.some.injEq] at hij
  subst hij; have := i.neZero
  have ha'' : burattiMatrix m n ε ξ (i' + i) (j' + j) ∈ entrySet (burattiArray m n ε ξ) :=
    burattiMatrix_mul_shift hε hξ i' j' i j ▸ ha'
  rw [burattiColPerm_matrix hA hε i j ha, burattiMatrix_mul_shift hε hξ i' j' (finRotate m i) j,
    show (⟨_, ha'⟩ : entrySet (burattiArray m n ε ξ)) = ⟨_, ha''⟩ from
      Subtype.ext (burattiMatrix_mul_shift hε hξ i' j' i j),
    burattiColPerm_matrix hA hε (i' + i) (j' + j) ha'', finRotate_apply, finRotate_apply,
    add_assoc]

/-- `burattiMulGraphIso (ε ^ i'.val * ξ ^ j'.val)` is an orientation-preserving embedding
automorphism of `burattiRot hA hε hξ`. -/
theorem isPreservingEmbeddingIso_burattiMulGraphIso
    (hA : IsQuasiHeffterArray (burattiArray m n ε ξ) n m)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) (i' : Fin m) (j' : Fin n) :
    IsPreservingEmbeddingIso (burattiRot hA hε hξ) (burattiRot hA hε hξ)
      (burattiMulGraphIso (ε ^ i'.val * ξ ^ j'.val)) := by
  intro d; set η : Fˣ := ε ^ i'.val * ξ ^ j'.val
  refine SimpleGraph.Dart.ext _ _ (Prod.ext rfl ?_)
  change (η : F) * (burattiRot hA hε hξ d).snd =
    (burattiRot hA hε hξ ((burattiMulGraphIso η).toHom.mapDart d)).snd
  rw [burattiRot_snd, burattiRot_snd]
  set d' := (burattiMulGraphIso η).toHom.mapDart d
  have hsub : d'.snd - d'.fst = (η : F) * (d.snd - d.fst) := by
    change (η : F) * d.snd - (η : F) * d.fst = _; rw [← mul_sub]
  by_cases ha : d.snd - d.fst ∈ entrySet (burattiArray m n ε ξ)
  · have ha' : d'.snd - d'.fst ∈ entrySet (burattiArray m n ε ξ) :=
      hsub ▸ (mul_mem_entrySet_burattiArray_iff hε hξ i' j' _).mpr ha
    rw [coe_archdeaconLocalRot_of_mem hA _ _ ha, coe_archdeaconLocalRot_of_mem hA _ _ ha',
      mul_add]
    congr 1; rw [mul_neg, neg_inj, mul_burattiRowPerm_eq hA hε hξ i' j' ha (hsub ▸ ha')]
    congr 2; exact Subtype.ext hsub.symm
  · have ha' : d'.snd - d'.fst ∉ entrySet (burattiArray m n ε ξ) :=
      fun h ↦ ha ((mul_mem_entrySet_burattiArray_iff hε hξ i' j' _).mp (hsub ▸ h))
    have hneg := (hA.mem_or_neg_mem (sub_ne_zero.mpr d.adj.symm)).resolve_left ha
    rw [coe_archdeaconLocalRot_of_notMem hA _ _ ha,
      coe_archdeaconLocalRot_of_notMem hA _ _ ha', mul_add]
    congr 1; rw [mul_burattiColPerm_eq hA hε hξ i' j' hneg
      ((mul_mem_entrySet_burattiArray_iff hε hξ i' j' _).mpr hneg)]
    exact congrArg (fun x : entrySet (burattiArray m n ε ξ) ↦ (burattiColPerm hA hε x).1)
      (Subtype.ext (by dsimp only; rw [hsub, mul_neg]))

/-- Multiplicative automorphism `λ_{i', j'}(z) = ε^{i'} ξ^{j'} z` in `Aut₀⁺(Π_{m,n})`. -/
@[expose] def burattiMulAut (hA : IsQuasiHeffterArray (burattiArray m n ε ξ) n m)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) (i' : Fin m) (j' : Fin n) :
    embeddingAutPlusZero (⊤ : SimpleGraph F) (burattiRot hA hε hξ) :=
  ⟨⟨burattiMulGraphIso (ε ^ i'.val * ξ ^ j'.val),
      Or.inl (isPreservingEmbeddingIso_burattiMulGraphIso hA hε hξ i' j')⟩,
    isPreservingEmbeddingIso_burattiMulGraphIso hA hε hξ i' j', mul_zero _⟩

/-- Vertex action of `burattiMulAut`. -/
@[simp] lemma burattiMulAut_apply (hA : IsQuasiHeffterArray (burattiArray m n ε ξ) n m)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) (i' : Fin m) (j' : Fin n) (z : F) :
    (burattiMulAut hA hε hξ i' j').1 z = ((ε ^ i'.val * ξ ^ j'.val : Fˣ) : F) * z := rfl

end BurattiMulEquivariance

section BurattiAutEquiv

variable {m n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ε ξ : Fˣ}

/-- The injective homomorphism `Multiplicative (ZMod (m * n)) →* Aut₀⁺(Π_{m,n})`. -/
@[expose] noncomputable def burattiAutPlusZeroInvHom (hm : 0 < m) (hn : 0 < n)
    (hA : IsQuasiHeffterArray (burattiArray m n ε ξ) n m)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) :
    Multiplicative (ZMod (m * n)) →*
      embeddingAutPlusZero (⊤ : SimpleGraph F) (burattiRot hA hε hξ) where
  toFun k :=
    let t := (Multiplicative.toAdd k).val
    burattiMulAut hA hε hξ ⟨t % m, Nat.mod_lt t hm⟩ ⟨t % n, Nat.mod_lt t hn⟩
  map_one' := by apply Subtype.ext; ext z; simp
  map_mul' k₁ k₂ := by
    have : NeZero (m * n) := ⟨Nat.mul_ne_zero hm.ne' hn.ne'⟩
    have hεm : ε ^ m = 1 := hε ▸ pow_orderOf_eq_one ε
    have hξn : ξ ^ n = 1 := hξ ▸ pow_orderOf_eq_one ξ
    have hmn : (ε * ξ) ^ (m * n) = 1 := by
      rw [mul_pow, pow_mul, hεm, one_pow, one_mul, mul_comm m n, pow_mul, hξn, one_pow]
    apply Subtype.ext; ext z
    simp only [EmbeddingAut.coe_toIso, Subgroup.coe_mul, EmbeddingAut.mul_apply,
      burattiMulAut_apply, pow_mod_of_pow_eq_one hεm, pow_mod_of_pow_eq_one hξn, ← mul_pow,
      toAdd_mul, ZMod.val_add, pow_mod_of_pow_eq_one hmn, pow_add, Units.val_mul, mul_assoc]

/-- Evaluation of `burattiAutPlusZeroInvHom`. -/
@[simp] lemma burattiAutPlusZeroInvHom_apply (hm : 0 < m) (hn : 0 < n)
    (hA : IsQuasiHeffterArray (burattiArray m n ε ξ) n m)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) (k : Multiplicative (ZMod (m * n))) (z : F) :
    (burattiAutPlusZeroInvHom hm hn hA hε hξ k).1 z =
      (((ε * ξ) ^ (Multiplicative.toAdd k).val : Fˣ) : F) * z := by
  change (((ε ^ ((Multiplicative.toAdd k).val % m) *
      ξ ^ ((Multiplicative.toAdd k).val % n) : Fˣ) : F) * z) = _
  rw [pow_mod_of_pow_eq_one (hε ▸ pow_orderOf_eq_one ε),
    pow_mod_of_pow_eq_one (hξ ▸ pow_orderOf_eq_one ξ), ← mul_pow]

/-- `burattiAutPlusZeroInvHom` is injective whenever `Nat.Coprime m n`. -/
theorem burattiAutPlusZeroInvHom_injective (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (hA : IsQuasiHeffterArray (burattiArray m n ε ξ) n m)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) :
    Function.Injective (burattiAutPlusZeroInvHom hm hn hA hε hξ) := by
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero hm.ne' hn.ne'⟩
  have hord : orderOf (ε * ξ) = m * n := by
    rw [← hε, ← hξ]
    exact (Commute.all ε ξ).orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [hε, hξ])
  intro k₁ k₂ hEq
  have h1 := congrArg (fun σ ↦ σ.1 (1 : F)) hEq
  simp only [burattiAutPlusZeroInvHom_apply, mul_one] at h1
  have hmod := pow_eq_pow_iff_modEq.mp (Units.ext h1)
  exact Multiplicative.toAdd.injective (ZMod.val_injective (m * n)
    (hmod.eq_of_lt_of_lt (hord.symm ▸ (Multiplicative.toAdd k₁).val_lt)
      (hord.symm ▸ (Multiplicative.toAdd k₂).val_lt)))

/-- Explicit multiplicative isomorphism `Aut₀⁺(Π_{m,n}) ≃* Multiplicative (ZMod (m * n))`. -/
noncomputable def burattiAutPlusZeroMulEquiv (hm : 1 < m) (hn : 1 < n) (hm_odd : Odd m)
    (hn_odd : Odd n) (hcop : Nat.Coprime m n) (hcard : Fintype.card F = 2 * m * n + 1)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) :
    embeddingAutPlusZero (⊤ : SimpleGraph F)
      (burattiRot (burattiArray_isQuasi hm hn hm_odd hn_odd hcop hcard hε hξ) hε hξ) ≃*
      Multiplicative (ZMod (m * n)) := by
  have hm0 := Nat.zero_lt_of_lt hm; have hn0 := Nat.zero_lt_of_lt hn
  have hmne : n ≠ m := fun h ↦ by have := hcop.symm; rw [h, Nat.coprime_self] at this; omega
  have hA := burattiArray_isQuasi hm hn hm_odd hn_odd hcop hcard hε hξ
  have hρ := isGraphRotation_burattiRot hcop hA hε hξ
  have hbi := heffterBiemb (burattiArray_isSquareHeffterArray hm hn hm_odd hn_odd hcop hcard hε hξ)
    (burattiRowOrderings ε ξ hξ) (burattiColOrderings ε ξ hε)
    (buratti_isCompatibleOrdering hcop hA hε hξ)
  have hle := card_embeddingAutPlusZero_le hρ (Nat.mul_pos hm0 hn0) (by rw [hcard, mul_assoc])
    hmne hbi.2.2.1
  have hinj := burattiAutPlusZeroInvHom_injective hm0 hn0 hcop hA hε hξ
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm0 hn0).ne'⟩
  have hdom : Nat.card (Multiplicative (ZMod (m * n))) = m * n := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
  exact (MulEquiv.ofBijective (burattiAutPlusZeroInvHom hm0 hn0 hA hε hξ)
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, le_antisymm
      (Finite.card_le_of_injective' hinj fun h0 ↦ absurd h0 Nat.card_pos.ne')
      (hle.trans_eq hdom.symm)⟩)).symm

/-- Applying `(burattiAutPlusZeroMulEquiv ...).symm` recovers `burattiAutPlusZeroInvHom`. -/
@[simp] lemma burattiAutPlusZeroMulEquiv_symm_apply (hm : 1 < m) (hn : 1 < n) (hm_odd : Odd m)
    (hn_odd : Odd n) (hcop : Nat.Coprime m n) (hcard : Fintype.card F = 2 * m * n + 1)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) (k : Multiplicative (ZMod (m * n))) :
    (burattiAutPlusZeroMulEquiv hm hn hm_odd hn_odd hcop hcard hε hξ).symm k =
      burattiAutPlusZeroInvHom (Nat.zero_lt_of_lt hm) (Nat.zero_lt_of_lt hn)
        (burattiArray_isQuasi hm hn hm_odd hn_odd hcop hcard hε hξ) hε hξ k := by
  simp [burattiAutPlusZeroMulEquiv]

/-- Unlabelled Proposition (Section 3): `Aut₀⁺(Π_{m,n}) ≃* Multiplicative (ZMod (m * n))` and
`|Aut₀⁺(Π_{m,n})| = m * n`. -/
theorem buratti_unlabelled_prop (hm : 1 < m) (hn : 1 < n) (hm_odd : Odd m) (hn_odd : Odd n)
    (hcop : Nat.Coprime m n) (hcard : Fintype.card F = 2 * m * n + 1)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) :
    let hA := burattiArray_isQuasi hm hn hm_odd hn_odd hcop hcard hε hξ
    Nonempty (embeddingAutPlusZero (⊤ : SimpleGraph F) (burattiRot hA hε hξ) ≃*
        Multiplicative (ZMod (m * n))) ∧
      Nat.card (embeddingAutPlusZero (⊤ : SimpleGraph F) (burattiRot hA hε hξ)) = m * n := by
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero (Nat.zero_lt_of_lt hm).ne' (Nat.zero_lt_of_lt hn).ne'⟩
  let e := burattiAutPlusZeroMulEquiv hm hn hm_odd hn_odd hcop hcard hε hξ
  exact ⟨⟨e⟩, by rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_eq_fintype_card, ZMod.card]⟩

end BurattiAutEquiv

/-! ### 5. Full automorphism group of Buratti embeddings (`thm:pos_cyclic2`) -/

section ZeroEquiv

variable {m n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ε ξ : Fˣ}

/-- Explicit multiplicative isomorphism `Aut₀(Π_{m,n}) ≃* Multiplicative (ZMod (m * n))`. -/
noncomputable def burattiAutZeroMulEquiv (hm : 1 < m) (hn : 1 < n) (hm_odd : Odd m)
    (hn_odd : Odd n) (hcop : Nat.Coprime m n) (hcard : Fintype.card F = 2 * m * n + 1)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) :
    embeddingAutZero (⊤ : SimpleGraph F)
      (burattiRot (burattiArray_isQuasi hm hn hm_odd hn_odd hcop hcard hε hξ) hε hξ) ≃*
      Multiplicative (ZMod (m * n)) := by
  have hmne : n ≠ m := fun h ↦ by have := hcop.symm; rw [h, Nat.coprime_self] at this; omega
  have hpc := buratti_pos_cyclic hm hn hm_odd hn_odd hcop hcard hε hξ
  have hempty := isEmpty_embeddingAutMinusZero hpc.2.2.2.1
    (Nat.mul_pos (Nat.zero_lt_of_lt hm) (Nat.zero_lt_of_lt hn)) (by rw [hcard, mul_assoc])
    hn_odd hm_odd hmne (fun d ↦ (hpc.2.2.2.2.2.1 d).1) hpc.2.2.2.2.1
  exact (embeddingAutPlusZeroEquivZero hempty).symm.trans
    (burattiAutPlusZeroMulEquiv hm hn hm_odd hn_odd hcop hcard hε hξ)

/-- Applying `(burattiAutZeroMulEquiv ...).symm` recovers `burattiAutPlusZeroInvHom` inside
`Aut₀(Π_{m,n})`. -/
@[simp] lemma burattiAutZeroMulEquiv_symm_apply (hm : 1 < m) (hn : 1 < n) (hm_odd : Odd m)
    (hn_odd : Odd n) (hcop : Nat.Coprime m n) (hcard : Fintype.card F = 2 * m * n + 1)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) (k : Multiplicative (ZMod (m * n))) :
    ((burattiAutZeroMulEquiv hm hn hm_odd hn_odd hcop hcard hε hξ).symm k).1 =
      (burattiAutPlusZeroInvHom (Nat.zero_lt_of_lt hm) (Nat.zero_lt_of_lt hn)
        (burattiArray_isQuasi hm hn hm_odd hn_odd hcop hcard hε hξ) hε hξ k).1 := by
  simp [burattiAutZeroMulEquiv]

/-- Theorem `thm:pos_cyclic2`: `Aut₀(Π_{m,n}) ≃* Multiplicative (ZMod (m * n))`,
`|Aut₀(Π_{m,n})| = m * n`, `|Aut(Π_{m,n})| = Nat.choose (2 * m * n + 1) 2`, and every face
boundary walk is a simple cycle of degree `m` or `n`. -/
theorem buratti_pos_cyclic2 (hm : 1 < m) (hn : 1 < n) (hm_odd : Odd m) (hn_odd : Odd n)
    (hcop : Nat.Coprime m n) (hcard : Fintype.card F = 2 * m * n + 1)
    (hε : orderOf ε = m) (hξ : orderOf ξ = n) :
    let hA := burattiArray_isQuasi hm hn hm_odd hn_odd hcop hcard hε hξ
    let ρ := burattiRot hA hε hξ
    let hρ := isGraphRotation_burattiRot hcop hA hε hξ
    Nonempty (embeddingAutZero (⊤ : SimpleGraph F) ρ ≃* Multiplicative (ZMod (m * n))) ∧
      Nat.card (embeddingAutZero (⊤ : SimpleGraph F) ρ) = m * n ∧
      Nat.card (EmbeddingAut (⊤ : SimpleGraph F) ρ) = Nat.choose (2 * m * n + 1) 2 ∧
      HasBiembeddingFaceDegrees (⊤ : SimpleGraph F) ρ n m ∧
      ∀ d : (⊤ : SimpleGraph F).Dart,
        (faceBoundaryWalk (⊤ : SimpleGraph F) ρ hρ d).IsCycle := by
  intro hA ρ hρ
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero (Nat.zero_lt_of_lt hm).ne' (Nat.zero_lt_of_lt hn).ne'⟩
  have hpc := buratti_pos_cyclic hm hn hm_odd hn_odd hcop hcard hε hξ
  let e := burattiAutZeroMulEquiv hm hn hm_odd hn_odd hcop hcard hε hξ
  have hcard0 : Nat.card (embeddingAutZero (⊤ : SimpleGraph F) ρ) = m * n := by
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card,
      ZMod.card]
  have hcard_full : Nat.card (EmbeddingAut (⊤ : SimpleGraph F) ρ) =
      Nat.choose (2 * m * n + 1) 2 := by
    dsimp only [ρ]
    rw [burattiRot_def, card_embeddingAut_archdeaconRot_eq hA, ← burattiRot_def, hcard, hcard0,
      Nat.choose_two_right, Nat.add_sub_cancel,
      show (2 * m * n + 1) * (2 * m * n) = 2 * ((2 * m * n + 1) * (m * n)) by ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact ⟨⟨e⟩, hcard0, hcard_full, hpc.2.2.2.2.1, fun d ↦ (hpc.2.2.2.2.2.1 d).1⟩

end ZeroEquiv

/-- Prime-power existence form of `thm:pos_cyclic2`: for `1 < m`, `1 < n` odd coprime with
`IsPrimePow (2 * m * n + 1)`, there exists a field `F` of size `2 * m * n + 1` realizing
`buratti_pos_cyclic2`. -/
theorem exists_buratti_pos_cyclic2_of_isPrimePow {m n : ℕ}
    (hm : 1 < m) (hn : 1 < n) (hm_odd : Odd m) (hn_odd : Odd n) (hcop : Nat.Coprime m n)
    (hq : IsPrimePow (2 * m * n + 1)) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (hcard : Fintype.card F = 2 * m * n + 1)
      (ε ξ : Fˣ) (hε : orderOf ε = m) (hξ : orderOf ξ = n),
      let hA := burattiArray_isQuasi hm hn hm_odd hn_odd hcop hcard hε hξ
      let ρ := burattiRot hA hε hξ
      let hρ := isGraphRotation_burattiRot hcop hA hε hξ
      Nonempty (embeddingAutZero (⊤ : SimpleGraph F) ρ ≃* Multiplicative (ZMod (m * n))) ∧
        Nat.card (embeddingAutZero (⊤ : SimpleGraph F) ρ) = m * n ∧
        Nat.card (EmbeddingAut (⊤ : SimpleGraph F) ρ) = Nat.choose (2 * m * n + 1) 2 ∧
        HasBiembeddingFaceDegrees (⊤ : SimpleGraph F) ρ n m ∧
        ∀ d : (⊤ : SimpleGraph F).Dart, (faceBoundaryWalk (⊤ : SimpleGraph F) ρ hρ d).IsCycle := by
  obtain ⟨p, r, hp, hr, hpr⟩ := (isPrimePow_nat_iff (2 * m * n + 1)).mp hq
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let _ : Fintype (GaloisField p r) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField p r) := Classical.decEq _
  have hcard : Fintype.card (GaloisField p r) = 2 * m * n + 1 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p r hr.ne', hpr]
  obtain ⟨⟨ε, hε⟩, ⟨ξ, hξ⟩⟩ :=
    exists_orderOf_eq_of_card_eq (Nat.zero_lt_of_lt hm) (Nat.zero_lt_of_lt hn) hcard
  exact ⟨GaloisField p r, inferInstance, inferInstance, inferInstance, hcard, ε, ξ, hε, hξ,
    buratti_pos_cyclic2 hm hn hm_odd hn_odd hcop hcard hε hξ⟩

/-! ### 6. Infinitely many classical Heffter prime embeddings -/

private lemma exists_prime_gt_buratti_mod36 (N r : ℕ) (hr_lt : r < 36) (hrcop : Nat.Coprime r 36) :
    ∃ p k : ℕ, p > N ∧ Nat.Prime p ∧ p = 36 * k + r := by
  obtain ⟨p, hp_gt, hp, hmod36⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max N 36) (by decide : 36 ≠ 0) hrcop
  have hp_gt36 : 36 < p := lt_of_le_of_lt (le_max_right N 36) hp_gt
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (by omega)).mp hmod36.symm
  exact ⟨p, k, lt_of_le_of_lt (le_max_left N 36) hp_gt, hp, by omega⟩

/-- Infinitely many primes `p ≡ 7 [MOD 18]` of the form `p = 2 * m * 3 + 1` with `1 < m`,
`Odd m`, and `Nat.Coprime m 3` (taking `p ≡ 7 [MOD 36]`). -/
theorem exists_prime_gt_buratti_7 (N : ℕ) :
    ∃ p m : ℕ, p > N ∧ Nat.Prime p ∧ p ≡ 7 [MOD 18] ∧ 1 < m ∧ Odd m ∧ Nat.Coprime m 3 ∧
      p = 2 * m * 3 + 1 := by
  obtain ⟨p, k, hpN, hp, hpeq⟩ :=
    exists_prime_gt_buratti_mod36 (max N 18) 7 (by decide) (by decide)
  refine ⟨p, 6 * k + 1, lt_of_le_of_lt (le_max_left N 18) hpN, hp,
    by rw [Nat.ModEq, hpeq]; omega, by omega, ⟨3 * k, by ring⟩, ?_, by omega⟩
  rw [Nat.coprime_iff_gcd_eq_one, show 6 * k + 1 = 3 * (2 * k) + 1 by ring,
    Nat.gcd_mul_left_add_left]; decide

/-- Infinitely many primes `p ≡ 13 [MOD 18]` of the form `p = 2 * m * 3 + 1` with `1 < m`,
`Odd m`, and `Nat.Coprime m 3` (taking `p ≡ 31 [MOD 36]`). -/
theorem exists_prime_gt_buratti_13 (N : ℕ) :
    ∃ p m : ℕ, p > N ∧ Nat.Prime p ∧ p ≡ 13 [MOD 18] ∧ 1 < m ∧ Odd m ∧ Nat.Coprime m 3 ∧
      p = 2 * m * 3 + 1 := by
  obtain ⟨p, k, hpN, hp, hpeq⟩ := exists_prime_gt_buratti_mod36 N 31 (by decide) (by decide)
  refine ⟨p, 6 * k + 5, hpN, hp, by rw [Nat.ModEq, hpeq]; omega, by omega, ⟨3 * k + 2, by ring⟩,
    ?_, by omega⟩
  rw [Nat.coprime_iff_gcd_eq_one, show 6 * k + 5 = 3 * (2 * k + 1) + 2 by ring,
    Nat.gcd_mul_left_add_left]; decide

/-- Classical Heffter array realization over `ZMod (2 * 3 * m + 1)` for prime `2 * 3 * m + 1`
with `1 < m`, `Odd m`, and `Nat.Coprime m 3`, reaching `|Aut₀(Π)| = (2 * 3 * m) / 2`. -/
theorem classical_buratti_prime_aut (m : ℕ) (hm : 1 < m) (hm_odd : Odd m)
    (hcop : Nat.Coprime m 3) [Fact (Nat.Prime (2 * 3 * m + 1))] :
    ∃ (ε ξ : (ZMod (2 * 3 * m + 1))ˣ) (hε : orderOf ε = m) (hξ : orderOf ξ = 3)
      (hA : IsQuasiHeffterArray (burattiArray m 3 ε ξ) 3 m),
      let A : ClassicalHeffterArray m 3 m := burattiArray m 3 ε ξ
      let ρ := burattiRot hA hε hξ
      IsClassicalHeffterArray A 3 ∧ IsRankOne A ∧ IsGloballySimple A ∧
        Nonempty (embeddingAutZero (⊤ : SimpleGraph (ZMod (2 * 3 * m + 1))) ρ ≃*
          Multiplicative (ZMod (m * 3))) ∧
        Nat.card (embeddingAutZero (⊤ : SimpleGraph (ZMod (2 * 3 * m + 1))) ρ) =
          (2 * 3 * m) / 2 ∧
        Nat.card (EmbeddingAut (⊤ : SimpleGraph (ZMod (2 * 3 * m + 1))) ρ) =
          Nat.choose (2 * 3 * m + 1) 2 := by
  have hcard : Fintype.card (ZMod (2 * 3 * m + 1)) = 2 * m * 3 + 1 := by rw [ZMod.card]; ring
  obtain ⟨⟨ε, hε⟩, ⟨ξ, hξ⟩⟩ :=
    exists_orderOf_eq_of_card_eq (Nat.zero_lt_of_lt hm) (by decide : 0 < 3) hcard
  have hA := burattiArray_isQuasiHeffterArray
    (Nat.zero_lt_of_lt hm) (by decide : 0 < 3) hm_odd (by decide : Odd 3) hcop hcard hε hξ
  have hB := burattiArray_theorem_B1 hm (by decide : 1 < 3) hm_odd (by decide : Odd 3)
    hcop hcard hε hξ
  have hpc2 := buratti_pos_cyclic2 hm (by decide : 1 < 3) hm_odd (by decide : Odd 3)
    hcop hcard hε hξ
  refine ⟨ε, ξ, hε, hξ, hA, hB.2.2, hB.1, hB.2.1, hpc2.1,
    (by omega : (2 * 3 * m) / 2 = m * 3) ▸ hpc2.2.1,
    (by ring_nf : Nat.choose (2 * m * 3 + 1) 2 = Nat.choose (2 * 3 * m + 1) 2) ▸ hpc2.2.2.1⟩

/-- For every `N : ℕ`, there exists a prime `p = 2 * 3 * m + 1 > N` supporting a classical
rank-one globally simple Heffter array `H(m, 3)` over `ZMod p` whose Archdeacon embedding has
`Aut₀(Π) ≃* Multiplicative (ZMod (m * 3))` of size `(p - 1) / 2` and `|Aut(Π)| = Nat.choose p 2`. -/
theorem exists_classical_heffter_buratti_prime (N : ℕ) :
    ∃ (p m : ℕ) (_ : Fact (Nat.Prime (2 * 3 * m + 1))),
      p > N ∧ p = 2 * 3 * m + 1 ∧ 1 < m ∧ Odd m ∧ Nat.Coprime m 3 ∧
      ∃ (ε ξ : (ZMod (2 * 3 * m + 1))ˣ) (hε : orderOf ε = m) (hξ : orderOf ξ = 3)
        (hA : IsQuasiHeffterArray (burattiArray m 3 ε ξ) 3 m),
        let A : ClassicalHeffterArray m 3 m := burattiArray m 3 ε ξ
        let ρ := burattiRot hA hε hξ
        IsClassicalHeffterArray A 3 ∧ IsRankOne A ∧ IsGloballySimple A ∧
          Nonempty (embeddingAutZero (⊤ : SimpleGraph (ZMod (2 * 3 * m + 1))) ρ ≃*
            Multiplicative (ZMod (m * 3))) ∧
          Nat.card (embeddingAutZero (⊤ : SimpleGraph (ZMod (2 * 3 * m + 1))) ρ) =
            (2 * 3 * m) / 2 ∧
          Nat.card (EmbeddingAut (⊤ : SimpleGraph (ZMod (2 * 3 * m + 1))) ρ) =
            Nat.choose (2 * 3 * m + 1) 2 := by
  obtain ⟨p, m, hpN, hp, _, hm1, hmodd, hmcop, hpeq⟩ := exists_prime_gt_buratti_7 N
  have : Fact (Nat.Prime (2 * 3 * m + 1)) := ⟨(by omega : 2 * 3 * m + 1 = p) ▸ hp⟩
  exact ⟨p, m, inferInstance, hpN, by omega, hm1, hmodd, hmcop,
    classical_buratti_prime_aut m hm1 hmodd hmcop⟩

end Papers.arxiv_2212_08491
