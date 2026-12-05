module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Xu, "The classification of
   $n$-dimensional nilpotent non-Tortkara anticommutative algebras with $(n-4)$-dimensional
   annihilator", arXiv:2203.03416, https://arxiv.org/abs/2203.03416. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03416.SkjelbredSund
public import Papers.arxiv_2203_03416.DimFourBase

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Classified Nilpotent Non-Tortkara Anticommutative Algebras $A_{n, i}$

Explicit construction and structural verification of the `n`-dimensional nilpotent non-Tortkara
anticommutative algebras `A_{n, i}` with `(n - 4)`-dimensional annihilator over a field `K` from
Theorem 1 of Shun Xu (`arXiv:2203.03416`):

1. **Explicit multiplication tables (`classifiedAlgCount`, `classifiedAlgMul`, `classifiedAlg`)**:
   - Count of algebras by dimension `n`: `0` for `n < 5`, `1` for `n = 5`, `5` for `n = 6`,
     `9` for `n = 7`, and `10` for `n ≥ 8`.
   - `classifiedAlg K n i` (`0 ≤ i.1 < classifiedAlgCount n`, corresponding to `A_{n, i + 1}` in
     1-based notation) on `Fin n → K` with common brackets `e₀ * e₁ = e₂`, `e₀ * e₂ = e₃`,
     `e₂ * e₃ = e₄` and family-specific extra brackets into `e₅, e₆, e₇`.
2. **Realization and structural invariants**:
   - Anticommutativity (`isAnticommutativeMul_classifiedAlg`) and nilpotency of index `≤ 4`
     (`isNilpotentAlg_classifiedAlg`).
   - Failure of the Tortkara identity on `(e₁, e₀, e₂)` (`not_isTortkaraAlg_classifiedAlg`).
   - Exact characterization of `annihilator K (classifiedAlg K n i)` as the span of
     `{e_k | 4 ≤ k < n}` and dimension formula `finrank = n - 4`
     (`mem_annihilator_classifiedAlg_iff`, `annihilator_classifiedAlg_eq_span`,
     `finrank_annihilator_classifiedAlg`).
   - Exact criterion for admitting an annihilator component
     (`hasAnnihilatorComponent_classifiedAlg_iff`) and split-extension isomorphism
     `A_{n+1, i} ≃ₙₐ[K] A_{n, i} ⊕ K` (`classifiedAlgSuccEquiv`, `classifiedAlg_succ_equiv_split`).
   - Explicit realization as central extensions of `Alg4_3 K` (`classifiedCocycle`,
     `classifiedAlgCentralExtEquiv`).

## Main declarations

- `Papers.arxiv_2203_03416.classifiedAlgCount`,
  `Papers.arxiv_2203_03416.classifiedAlgMulCoord`,
  `Papers.arxiv_2203_03416.classifiedAlgMul`, `Papers.arxiv_2203_03416.classifiedAlg`,
  `Papers.arxiv_2203_03416.classifiedBasisVec`
- `Papers.arxiv_2203_03416.isAnticommutativeMul_classifiedAlg`,
  `Papers.arxiv_2203_03416.isNilpotentAlg_classifiedAlg`,
  `Papers.arxiv_2203_03416.not_isTortkaraAlg_classifiedAlg`
- `Papers.arxiv_2203_03416.mem_annihilator_classifiedAlg_iff`,
  `Papers.arxiv_2203_03416.annihilator_classifiedAlg_eq_span`,
  `Papers.arxiv_2203_03416.finrank_annihilator_classifiedAlg`
- `Papers.arxiv_2203_03416.hasAnnihilatorComponent_classifiedAlg_iff`,
  `Papers.arxiv_2203_03416.classifiedAlgLiftIndex`,
  `Papers.arxiv_2203_03416.classifiedAlgSuccEquiv`,
  `Papers.arxiv_2203_03416.classifiedAlg_succ_equiv_split`
- `Papers.arxiv_2203_03416.classifiedCocycle`,
  `Papers.arxiv_2203_03416.classifiedAlgCentralExtEquiv`

## Source correspondence

- `document.tex` (Section 1, Theorem 1 , lines 53–117;
  Section 3, lines 248–581):
  - Classified multiplication tables `A_{5,1}`, `A_{6,1..5}`, `A_{7,1..9}`, `A_{8,1..10}`, and
    `A_{n,i} = A_{8,i} ⊕ ℂ e_9 ⊕ ⋯ ⊕ ℂ e_n` (`n ≥ 9`): `classifiedAlgCount`, `classifiedAlgMul`,
    `classifiedAlg`, `classifiedAlgSuccEquiv`, `classifiedAlg_succ_equiv_split`.
  - Realization of `A_{n, i}` as nilpotent non-Tortkara anticommutative algebras with
    `(n - 4)`-dimensional annihilator and annihilator-component splitting:
    `isAnticommutativeMul_classifiedAlg`, `isNilpotentAlg_classifiedAlg`,
    `not_isTortkaraAlg_classifiedAlg`, `finrank_annihilator_classifiedAlg`,
    `hasAnnihilatorComponent_classifiedAlg_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_03416

/-! ### 1. Explicit Classified Algebras `A_{n, i}` -/

section ClassifiedAlgebras

/-- Number of isomorphism classes of `n`-dimensional nilpotent non-Tortkara anticommutative
algebras with `(n - 4)`-dimensional annihilator: `0` for `n < 5`, `1` for `n = 5`, `5` for
`n = 6`, `9` for `n = 7`, and `10` for `n ≥ 8`. -/
def classifiedAlgCount : ℕ → ℕ
  | 5 => 1
  | 6 => 5
  | 7 => 9
  | n => if 8 ≤ n then 10 else 0

@[simp]
theorem classifiedAlgCount_five : classifiedAlgCount 5 = 1 := by simp [classifiedAlgCount]

@[simp]
theorem classifiedAlgCount_six : classifiedAlgCount 6 = 5 := by simp [classifiedAlgCount]

@[simp]
theorem classifiedAlgCount_seven : classifiedAlgCount 7 = 9 := by simp [classifiedAlgCount]

/-- For `8 ≤ n`, there are `10` classified isomorphism classes `A_{n, 1}, …, A_{n, 10}`. -/
@[simp]
theorem classifiedAlgCount_of_eight_le {n : ℕ} (hn : 8 ≤ n) : classifiedAlgCount n = 10 := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp [classifiedAlgCount]

/-- For `n < 5`, there are no `n`-dimensional nilpotent non-Tortkara anticommutative algebras
with `(n - 4)`-dimensional annihilator. -/
@[simp]
theorem classifiedAlgCount_of_lt_five {n : ℕ} (hn : n < 5) : classifiedAlgCount n = 0 := by
  interval_cases n <;> simp [classifiedAlgCount]

/-- `classifiedAlgCount n` is always at most `10`. -/
theorem classifiedAlgCount_le_ten (n : ℕ) : classifiedAlgCount n ≤ 10 := by
  rcases lt_or_ge n 5 with hlt | hge
  · rw [classifiedAlgCount_of_lt_five hlt]; omega
  · rcases lt_or_ge n 8 with hlt8 | hge8
    · interval_cases n <;> simp
    · rw [classifiedAlgCount_of_eight_le hge8]

/-- `0 < classifiedAlgCount n` if and only if `5 ≤ n`. -/
@[simp]
theorem classifiedAlgCount_pos_iff {n : ℕ} : 0 < classifiedAlgCount n ↔ 5 ≤ n := by
  constructor
  · intro hpos; by_contra hlt
    rw [classifiedAlgCount_of_lt_five (by omega)] at hpos; omega
  · intro hge
    rcases lt_or_ge n 8 with hlt | h8
    · interval_cases n <;> simp
    · rw [classifiedAlgCount_of_eight_le h8]; omega

/-- Any index `i : Fin (classifiedAlgCount n)` forces `5 ≤ n`. -/
theorem five_le_of_fin_classifiedAlgCount {n : ℕ} (i : Fin (classifiedAlgCount n)) : 5 ≤ n :=
  classifiedAlgCount_pos_iff.mp i.pos

/-- `classifiedAlgCount` is monotone under `n ↦ n + 1`. -/
theorem classifiedAlgCount_le_succ (n : ℕ) : classifiedAlgCount n ≤ classifiedAlgCount (n + 1) := by
  rcases lt_or_ge n 5 with hlt | hge
  · rw [classifiedAlgCount_of_lt_five hlt]; exact Nat.zero_le _
  · rcases lt_or_ge n 8 with hlt8 | hge8
    · interval_cases n <;> simp
    · rw [classifiedAlgCount_of_eight_le hge8, classifiedAlgCount_of_eight_le (by omega)]

private def coord {K : Type*} [Zero K] {n : ℕ} (u : Fin n → K) (k : ℕ) : K :=
  if h : k < n then u ⟨k, h⟩ else 0

private lemma coord_of_lt {K : Type*} [Zero K] {n : ℕ} (u : Fin n → K) {k : ℕ} (hk : k < n) :
    coord u k = u ⟨k, hk⟩ := by simp [coord, hk]

private lemma coord_zero {K : Type*} [Zero K] (n k : ℕ) : coord (0 : Fin n → K) k = 0 := by
  simp [coord]

private lemma coord_add {K : Type*} [AddZeroClass K] {n : ℕ} (u v : Fin n → K) (k : ℕ) :
    coord (u + v) k = coord u k + coord v k := by
  by_cases hk : k < n <;> simp [coord, hk]

private lemma coord_smul {K : Type*} [MulZeroClass K] {n : ℕ} (r : K) (u : Fin n → K) (k : ℕ) :
    coord (r • u) k = r * coord u k := by
  by_cases hk : k < n <;> simp [coord, hk]

private lemma coord_single {K : Type*} [Zero K] [One K] {n : ℕ} (j : Fin n) (k : ℕ) :
    coord (Pi.single j (1 : K)) k = if j.1 = k then 1 else 0 := by
  by_cases hk : k < n
  · simp only [coord, hk, ↓reduceDIte, Pi.single_apply]
    by_cases hjk : j.1 = k
    · have hj : j = ⟨k, hk⟩ := Fin.ext hjk
      simp [hj]
    · have hj : (⟨k, hk⟩ : Fin n) ≠ j := fun h ↦ hjk (congrArg Fin.val h).symm
      simp [hj, hjk]
  · have hjk : j.1 ≠ k := fun h ↦ hk (h ▸ j.2)
    simp [coord, hk, hjk]

private def skewForm {K : Type*} [Ring K] {n : ℕ} (u v : Fin n → K) (a b : ℕ) : K :=
  coord u a * coord v b - coord u b * coord v a

private lemma skewForm_add_left {K : Type*} [Ring K] {n : ℕ} (u₁ u₂ v : Fin n → K) (a b : ℕ) :
    skewForm (u₁ + u₂) v a b = skewForm u₁ v a b + skewForm u₂ v a b := by
  simp only [skewForm, coord_add, add_mul]; abel

private lemma skewForm_add_right {K : Type*} [Ring K] {n : ℕ} (u v₁ v₂ : Fin n → K) (a b : ℕ) :
    skewForm u (v₁ + v₂) a b = skewForm u v₁ a b + skewForm u v₂ a b := by
  simp only [skewForm, coord_add, mul_add]; abel

private lemma skewForm_smul_left {K : Type*} [CommRing K] {n : ℕ} (r : K) (u v : Fin n → K)
    (a b : ℕ) : skewForm (r • u) v a b = r * skewForm u v a b := by
  simp only [skewForm, coord_smul]; ring

private lemma skewForm_smul_right {K : Type*} [CommRing K] {n : ℕ} (r : K) (u v : Fin n → K)
    (a b : ℕ) : skewForm u (r • v) a b = r * skewForm u v a b := by
  simp only [skewForm, coord_smul]; ring

private lemma skewForm_self {K : Type*} [CommRing K] {n : ℕ} (u : Fin n → K) (a b : ℕ) :
    skewForm u u a b = 0 := by
  simp only [skewForm]; ring

private lemma skewForm_swap {K : Type*} [CommRing K] {n : ℕ} (u v : Fin n → K) (a b : ℕ) :
    skewForm v u a b = -skewForm u v a b := by
  simp only [skewForm]; ring

private lemma skewForm_zero_left_of_lt_four {K : Type*} [Ring K] {n : ℕ} {u v : Fin n → K}
    (hu : ∀ k : Fin n, k.1 < 4 → u k = 0) {a b : ℕ} (ha : a < 4) (hb : b < 4) :
    skewForm u v a b = 0 := by
  have hua : coord u a = 0 := by
    by_cases h : a < n
    · rw [coord_of_lt u h]; exact hu ⟨a, h⟩ ha
    · simp [coord, h]
  have hub : coord u b = 0 := by
    by_cases h : b < n
    · rw [coord_of_lt u h]; exact hu ⟨b, h⟩ hb
    · simp [coord, h]
  simp [skewForm, hua, hub]

/-- Coordinate `m : ℕ` of the product `u * v` in the classified algebra `A_{n, i + 1}`. -/
def classifiedAlgMulCoord {K : Type*} [Field K] {n : ℕ} (i : Fin (classifiedAlgCount n))
    (u v : Fin n → K) (m : ℕ) : K :=
  match m with
  | 2 => skewForm u v 0 1
  | 3 => skewForm u v 0 2
  | 4 => skewForm u v 2 3
  | 5 =>
      match i.1 with
      | 1 | 5 | 6 | 8 | 9 => skewForm u v 1 3
      | 2 => skewForm u v 1 2
      | 3 => skewForm u v 0 3
      | 4 => skewForm u v 1 2 + skewForm u v 0 3
      | 7 => skewForm u v 0 3
      | _ => 0
  | 6 =>
      match i.1 with
      | 5 | 7 | 9 => skewForm u v 1 2
      | 6 => skewForm u v 0 3
      | 8 => skewForm u v 0 3 + skewForm u v 1 2
      | _ => 0
  | 7 => if i.1 = 9 then skewForm u v 0 3 else 0
  | _ => 0

private lemma classifiedAlgMulCoord_add_left {K : Type*} [Field K] {n : ℕ}
    (i : Fin (classifiedAlgCount n)) (u₁ u₂ v : Fin n → K) (m : ℕ) :
    classifiedAlgMulCoord i (u₁ + u₂) v m =
      classifiedAlgMulCoord i u₁ v m + classifiedAlgMulCoord i u₂ v m := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | m
  · simp [classifiedAlgMulCoord]
  · simp [classifiedAlgMulCoord]
  · exact skewForm_add_left u₁ u₂ v 0 1
  · exact skewForm_add_left u₁ u₂ v 0 2
  · exact skewForm_add_left u₁ u₂ v 2 3
  · dsimp only [classifiedAlgMulCoord]
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩
    · simp
    · exact skewForm_add_left u₁ u₂ v 1 3
    · exact skewForm_add_left u₁ u₂ v 1 2
    · exact skewForm_add_left u₁ u₂ v 0 3
    · simp only [skewForm_add_left]; abel
    · exact skewForm_add_left u₁ u₂ v 1 3
    · exact skewForm_add_left u₁ u₂ v 1 3
    · exact skewForm_add_left u₁ u₂ v 0 3
    · exact skewForm_add_left u₁ u₂ v 1 3
    · exact skewForm_add_left u₁ u₂ v 1 3
    · simp
  · dsimp only [classifiedAlgMulCoord]
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩
    · simp
    · simp
    · simp
    · simp
    · simp
    · exact skewForm_add_left u₁ u₂ v 1 2
    · exact skewForm_add_left u₁ u₂ v 0 3
    · exact skewForm_add_left u₁ u₂ v 1 2
    · simp only [skewForm_add_left]; abel
    · exact skewForm_add_left u₁ u₂ v 1 2
    · simp
  · dsimp only [classifiedAlgMulCoord]
    split_ifs <;> simp [skewForm_add_left]
  · simp [classifiedAlgMulCoord]

private lemma classifiedAlgMulCoord_add_right {K : Type*} [Field K] {n : ℕ}
    (i : Fin (classifiedAlgCount n)) (u v₁ v₂ : Fin n → K) (m : ℕ) :
    classifiedAlgMulCoord i u (v₁ + v₂) m =
      classifiedAlgMulCoord i u v₁ m + classifiedAlgMulCoord i u v₂ m := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | m
  · simp [classifiedAlgMulCoord]
  · simp [classifiedAlgMulCoord]
  · exact skewForm_add_right u v₁ v₂ 0 1
  · exact skewForm_add_right u v₁ v₂ 0 2
  · exact skewForm_add_right u v₁ v₂ 2 3
  · dsimp only [classifiedAlgMulCoord]
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩
    · simp
    · exact skewForm_add_right u v₁ v₂ 1 3
    · exact skewForm_add_right u v₁ v₂ 1 2
    · exact skewForm_add_right u v₁ v₂ 0 3
    · simp only [skewForm_add_right]; abel
    · exact skewForm_add_right u v₁ v₂ 1 3
    · exact skewForm_add_right u v₁ v₂ 1 3
    · exact skewForm_add_right u v₁ v₂ 0 3
    · exact skewForm_add_right u v₁ v₂ 1 3
    · exact skewForm_add_right u v₁ v₂ 1 3
    · simp
  · dsimp only [classifiedAlgMulCoord]
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩
    · simp
    · simp
    · simp
    · simp
    · simp
    · exact skewForm_add_right u v₁ v₂ 1 2
    · exact skewForm_add_right u v₁ v₂ 0 3
    · exact skewForm_add_right u v₁ v₂ 1 2
    · simp only [skewForm_add_right]; abel
    · exact skewForm_add_right u v₁ v₂ 1 2
    · simp
  · dsimp only [classifiedAlgMulCoord]
    split_ifs <;> simp [skewForm_add_right]
  · simp [classifiedAlgMulCoord]

private lemma classifiedAlgMulCoord_smul_left {K : Type*} [Field K] {n : ℕ}
    (i : Fin (classifiedAlgCount n)) (r : K) (u v : Fin n → K) (m : ℕ) :
    classifiedAlgMulCoord i (r • u) v m = r * classifiedAlgMulCoord i u v m := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | m
  · simp [classifiedAlgMulCoord]
  · simp [classifiedAlgMulCoord]
  · exact skewForm_smul_left r u v 0 1
  · exact skewForm_smul_left r u v 0 2
  · exact skewForm_smul_left r u v 2 3
  · dsimp only [classifiedAlgMulCoord]
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩
    · simp
    · exact skewForm_smul_left r u v 1 3
    · exact skewForm_smul_left r u v 1 2
    · exact skewForm_smul_left r u v 0 3
    · simp only [skewForm_smul_left]; ring
    · exact skewForm_smul_left r u v 1 3
    · exact skewForm_smul_left r u v 1 3
    · exact skewForm_smul_left r u v 0 3
    · exact skewForm_smul_left r u v 1 3
    · exact skewForm_smul_left r u v 1 3
    · simp
  · dsimp only [classifiedAlgMulCoord]
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩
    · simp
    · simp
    · simp
    · simp
    · simp
    · exact skewForm_smul_left r u v 1 2
    · exact skewForm_smul_left r u v 0 3
    · exact skewForm_smul_left r u v 1 2
    · simp only [skewForm_smul_left]; ring
    · exact skewForm_smul_left r u v 1 2
    · simp
  · dsimp only [classifiedAlgMulCoord]
    split_ifs <;> simp [skewForm_smul_left]
  · simp [classifiedAlgMulCoord]

private lemma classifiedAlgMulCoord_smul_right {K : Type*} [Field K] {n : ℕ}
    (i : Fin (classifiedAlgCount n)) (r : K) (u v : Fin n → K) (m : ℕ) :
    classifiedAlgMulCoord i u (r • v) m = r * classifiedAlgMulCoord i u v m := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | m
  · simp [classifiedAlgMulCoord]
  · simp [classifiedAlgMulCoord]
  · exact skewForm_smul_right r u v 0 1
  · exact skewForm_smul_right r u v 0 2
  · exact skewForm_smul_right r u v 2 3
  · dsimp only [classifiedAlgMulCoord]
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩
    · simp
    · exact skewForm_smul_right r u v 1 3
    · exact skewForm_smul_right r u v 1 2
    · exact skewForm_smul_right r u v 0 3
    · simp only [skewForm_smul_right]; ring
    · exact skewForm_smul_right r u v 1 3
    · exact skewForm_smul_right r u v 1 3
    · exact skewForm_smul_right r u v 0 3
    · exact skewForm_smul_right r u v 1 3
    · exact skewForm_smul_right r u v 1 3
    · simp
  · dsimp only [classifiedAlgMulCoord]
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩
    · simp
    · simp
    · simp
    · simp
    · simp
    · exact skewForm_smul_right r u v 1 2
    · exact skewForm_smul_right r u v 0 3
    · exact skewForm_smul_right r u v 1 2
    · simp only [skewForm_smul_right]; ring
    · exact skewForm_smul_right r u v 1 2
    · simp
  · dsimp only [classifiedAlgMulCoord]
    split_ifs <;> simp [skewForm_smul_right]
  · simp [classifiedAlgMulCoord]

private lemma classifiedAlgMulCoord_self {K : Type*} [Field K] {n : ℕ}
    (i : Fin (classifiedAlgCount n)) (u : Fin n → K) (m : ℕ) :
    classifiedAlgMulCoord i u u m = 0 := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | m <;>
    simp only [classifiedAlgMulCoord, skewForm_self, add_zero, ite_self]
  · rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;> simp
  · rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;> simp

private lemma classifiedAlgMulCoord_zero_of_lt_two {K : Type*} [Field K] {n : ℕ}
    (i : Fin (classifiedAlgCount n)) (u v : Fin n → K) {m : ℕ} (hm : m < 2) :
    classifiedAlgMulCoord i u v m = 0 := by
  interval_cases m <;> rfl

private lemma classifiedAlgMulCoord_zero_of_eight_le {K : Type*} [Field K] {n : ℕ}
    (i : Fin (classifiedAlgCount n)) (u v : Fin n → K) {m : ℕ} (hm : 8 ≤ m) :
    classifiedAlgMulCoord i u v m = 0 := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | m
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rfl

private lemma classifiedAlgMulCoord_zero_of_lt_four {K : Type*} [Field K] {n : ℕ}
    (i : Fin (classifiedAlgCount n)) {u v : Fin n → K}
    (hu : ∀ k : Fin n, k.1 < 4 → u k = 0) (m : ℕ) :
    classifiedAlgMulCoord i u v m = 0 := by
  have h01 := skewForm_zero_left_of_lt_four (v := v) (a := 0) (b := 1) hu (by omega) (by omega)
  have h02 := skewForm_zero_left_of_lt_four (v := v) (a := 0) (b := 2) hu (by omega) (by omega)
  have h23 := skewForm_zero_left_of_lt_four (v := v) (a := 2) (b := 3) hu (by omega) (by omega)
  have h13 := skewForm_zero_left_of_lt_four (v := v) (a := 1) (b := 3) hu (by omega) (by omega)
  have h12 := skewForm_zero_left_of_lt_four (v := v) (a := 1) (b := 2) hu (by omega) (by omega)
  have h03 := skewForm_zero_left_of_lt_four (v := v) (a := 0) (b := 3) hu (by omega) (by omega)
  rcases m with _ | _ | _ | _ | _ | _ | _ | _ | m
  · rfl
  · rfl
  · exact h01
  · exact h02
  · exact h23
  · dsimp only [classifiedAlgMulCoord]
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;> simp [h13, h12, h03]
  · dsimp only [classifiedAlgMulCoord]
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;> simp [h12, h03]
  · dsimp only [classifiedAlgMulCoord]
    split_ifs <;> simp [h03]
  · rfl

/-- `K`-bilinear multiplication on `Fin n → K` defining the classified algebra `A_{n, i + 1}`
from Theorem 1 of `arXiv:2203.03416`. -/
def classifiedAlgMul (K : Type*) [Field K] (n : ℕ) (i : Fin (classifiedAlgCount n)) :
    (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun u :=
    { toFun := fun v m ↦ classifiedAlgMulCoord i u v m.1
      map_add' := fun v₁ v₂ ↦ by
        ext m; exact classifiedAlgMulCoord_add_right i u v₁ v₂ m.1
      map_smul' := fun r v ↦ by
        ext m; exact classifiedAlgMulCoord_smul_right i r u v m.1 }
  map_add' u₁ u₂ := by
    refine LinearMap.ext fun v ↦ ?_
    ext m
    exact classifiedAlgMulCoord_add_left i u₁ u₂ v m.1
  map_smul' r u := by
    refine LinearMap.ext fun v ↦ ?_
    ext m
    exact classifiedAlgMulCoord_smul_left i r u v m.1

/-- The `n`-dimensional nilpotent non-Tortkara anticommutative `K`-algebra `A_{n, i + 1}`
(`0 ≤ i.1 < classifiedAlgCount n`) with `(n - 4)`-dimensional annihilator. -/
abbrev classifiedAlg (K : Type*) [Field K] (n : ℕ) (i : Fin (classifiedAlgCount n)) : Type _ :=
  LinearMap.BilinAlg (classifiedAlgMul K n i)

/-- Coordinate evaluation of `classifiedAlgMul`. -/
@[simp, grind =]
theorem classifiedAlgMul_apply (K : Type*) [Field K] (n : ℕ)
    (i : Fin (classifiedAlgCount n)) (u v : Fin n → K) (m : Fin n) :
    classifiedAlgMul K n i u v m = classifiedAlgMulCoord i u v m.1 := by
  simp [classifiedAlgMul]

end ClassifiedAlgebras

/-! ### 2. Basis Elements and Multiplication Table Identities -/

section BasisBrackets

/-- The `k`-th standard basis vector `e_k` of `classifiedAlg K n i`. -/
def classifiedBasisVec (K : Type*) [Field K] {n : ℕ} (i : Fin (classifiedAlgCount n))
    (k : Fin n) : classifiedAlg K n i :=
  ⟨Pi.single k 1⟩

@[simp, grind =]
theorem classifiedBasisVec_val (K : Type*) [Field K] {n : ℕ} (i : Fin (classifiedAlgCount n))
    (k : Fin n) : (classifiedBasisVec K i k).val = Pi.single k 1 := by
  simp [classifiedBasisVec]

private lemma skewForm_single {K : Type*} [Ring K] {n : ℕ} (j k : Fin n) (a b : ℕ) :
    skewForm (Pi.single j (1 : K)) (Pi.single k (1 : K)) a b =
      (if j.1 = a then 1 else 0) * (if k.1 = b then 1 else 0) -
        (if j.1 = b then 1 else 0) * (if k.1 = a then 1 else 0) := by
  simp only [skewForm, coord_single]

/-- Common bracket `e₀ * e₁ = e₂` in `classifiedAlg K n i`. -/
theorem classifiedBasisVec_mul_zero_one (K : Type*) [Field K] {n : ℕ}
    (i : Fin (classifiedAlgCount n)) :
    let hn := five_le_of_fin_classifiedAlgCount i
    classifiedBasisVec K i ⟨0, by omega⟩ * classifiedBasisVec K i ⟨1, by omega⟩ =
      classifiedBasisVec K i ⟨2, by omega⟩ := by
  intro hn
  ext m
  rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hm⟩ <;>
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;>
    simp [classifiedAlgMulCoord, skewForm_single, Fin.ext_iff]

/-- Common bracket `e₀ * e₂ = e₃` in `classifiedAlg K n i`. -/
theorem classifiedBasisVec_mul_zero_two (K : Type*) [Field K] {n : ℕ}
    (i : Fin (classifiedAlgCount n)) :
    let hn := five_le_of_fin_classifiedAlgCount i
    classifiedBasisVec K i ⟨0, by omega⟩ * classifiedBasisVec K i ⟨2, by omega⟩ =
      classifiedBasisVec K i ⟨3, by omega⟩ := by
  intro hn
  ext m
  rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hm⟩ <;>
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;>
    simp [classifiedAlgMulCoord, skewForm_single, Fin.ext_iff]

/-- Common bracket `e₂ * e₃ = e₄` in `classifiedAlg K n i`. -/
theorem classifiedBasisVec_mul_two_three (K : Type*) [Field K] {n : ℕ}
    (i : Fin (classifiedAlgCount n)) :
    let hn := five_le_of_fin_classifiedAlgCount i
    classifiedBasisVec K i ⟨2, by omega⟩ * classifiedBasisVec K i ⟨3, by omega⟩ =
      classifiedBasisVec K i ⟨4, by omega⟩ := by
  intro hn
  ext m
  rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hm⟩ <;>
    rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;>
    simp [classifiedAlgMulCoord, skewForm_single, Fin.ext_iff]

end BasisBrackets

/-! ### 3. Anticommutativity, Nilpotency, Non-Tortkara Property, and Annihilator -/

section StructuralInvariants

/-- Every `classifiedAlg K n i` is anticommutative. -/
theorem isAnticommutativeMul_classifiedAlg (K : Type*) [Field K] (n : ℕ)
    (i : Fin (classifiedAlgCount n)) :
    NonAssocAlg.IsAnticommutativeMul (classifiedAlg K n i) := by
  intro x
  ext m
  exact classifiedAlgMulCoord_self i x.val m.1

private lemma skewForm_zero_left_of_lt {K : Type*} [Ring K] {n : ℕ} {u v : Fin n → K}
    {m a b : ℕ} (hu : ∀ k : Fin n, k.1 < m → u k = 0) (ha : a < m) (hb : b < m) :
    skewForm u v a b = 0 := by
  have hua : coord u a = 0 := by
    by_cases h : a < n
    · rw [coord_of_lt u h]; exact hu ⟨a, h⟩ ha
    · simp [coord, h]
  have hub : coord u b = 0 := by
    by_cases h : b < n
    · rw [coord_of_lt u h]; exact hu ⟨b, h⟩ hb
    · simp [coord, h]
  simp [skewForm, hua, hub]

private theorem classifiedAlg_mul_four_eq_zero (K : Type*) [Field K] {n : ℕ}
    (i : Fin (classifiedAlgCount n)) (x y z w v : classifiedAlg K n i) :
    (((x * y) * z) * w) * v = 0 := by
  have hxy : ∀ k : Fin n, k.1 < 2 → (x * y).val k = 0 := fun k hk ↦
    classifiedAlgMulCoord_zero_of_lt_two i x.val y.val hk
  have hxyz : ∀ k : Fin n, k.1 < 3 → ((x * y) * z).val k = 0 := by
    intro k hk
    have h01 : skewForm (classifiedAlgMul K n i x.val y.val) z.val 0 1 = 0 :=
      skewForm_zero_left_of_lt hxy (by omega) (by omega)
    interval_cases hk' : k.1 <;>
      simp [hk', LinearMap.BilinAlg.mul_val, classifiedAlgMulCoord, h01]
  have hxyzw : ∀ k : Fin n, k.1 < 4 → (((x * y) * z) * w).val k = 0 := by
    intro k hk
    have h01 : skewForm
        (classifiedAlgMul K n i (classifiedAlgMul K n i x.val y.val) z.val) w.val 0 1 = 0 :=
      skewForm_zero_left_of_lt hxyz (by omega) (by omega)
    have h02 : skewForm
        (classifiedAlgMul K n i (classifiedAlgMul K n i x.val y.val) z.val) w.val 0 2 = 0 :=
      skewForm_zero_left_of_lt hxyz (by omega) (by omega)
    interval_cases hk' : k.1 <;>
      simp [hk', LinearMap.BilinAlg.mul_val, classifiedAlgMulCoord, h01, h02]
  ext m
  exact classifiedAlgMulCoord_zero_of_lt_four i hxyzw m.1

/-- Every `classifiedAlg K n i` is nilpotent (`L₅ = ⊥`). -/
theorem isNilpotentAlg_classifiedAlg (K : Type*) [Field K] (n : ℕ)
    (i : Fin (classifiedAlgCount n)) :
    NonAssocAlg.IsNilpotentAlg K (classifiedAlg K n i) := by
  have hanti := isAnticommutativeMul_classifiedAlg K n i
  refine ⟨5, le_bot_iff.mp fun x hx ↦ (Submodule.mem_bot K).mpr ?_⟩
  rw [hanti.lowerCentralSubmodule_succ_eq_right 4, hanti.lowerCentralSubmodule_succ_eq_right 3,
    hanti.lowerCentralSubmodule_succ_eq_right 2, hanti.lowerCentralSubmodule_succ_eq_right 1,
    hanti.lowerCentralSubmodule_succ_eq_right 0] at hx
  refine Submodule.span_induction (p := fun z _ ↦ z = 0) ?_ rfl
    (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ ↦ by simp [h₁]) hx
  rintro _ ⟨u, hu, v, _, rfl⟩
  refine Submodule.span_induction (p := fun p _ ↦ p * v = 0) ?_ (zero_mul v)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, h₁, h₂, add_zero])
    (fun _ _ _ h₁ ↦ by rw [smul_mul_assoc, h₁, smul_zero]) hu
  rintro _ ⟨q, hq, w, _, rfl⟩
  refine Submodule.span_induction (p := fun r _ ↦ (r * w) * v = 0) ?_
    (by rw [zero_mul, zero_mul])
    (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, add_mul, h₁, h₂, add_zero])
    (fun _ _ _ h₁ ↦ by rw [smul_mul_assoc, smul_mul_assoc, h₁, smul_zero]) hq
  rintro _ ⟨s, hs, z, _, rfl⟩
  refine Submodule.span_induction (p := fun t _ ↦ ((t * z) * w) * v = 0) ?_
    (by rw [zero_mul, zero_mul, zero_mul])
    (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, add_mul, add_mul, h₁, h₂, add_zero])
    (fun _ _ _ h₁ ↦ by rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, h₁, smul_zero]) hs
  rintro _ ⟨a, _, b, _, rfl⟩
  exact classifiedAlg_mul_four_eq_zero K i a b z w v

/-- Every `classifiedAlg K n i` is non-Tortkara: `(e₁ * e₀) * (e₂ * e₀) = e₄ ≠ 0` while
`algJacobian e₁ e₀ e₂ * e₀ = 0`. -/
theorem not_isTortkaraAlg_classifiedAlg (K : Type*) [Field K] (n : ℕ)
    (i : Fin (classifiedAlgCount n)) :
    ¬ NonAssocAlg.IsTortkaraAlg (classifiedAlg K n i) := by
  intro htort
  have hn : 5 ≤ n := five_le_of_fin_classifiedAlgCount i
  have hanti := isAnticommutativeMul_classifiedAlg K n i
  let e0 : classifiedAlg K n i := classifiedBasisVec K i ⟨0, by omega⟩
  let e1 : classifiedAlg K n i := classifiedBasisVec K i ⟨1, by omega⟩
  let e2 : classifiedAlg K n i := classifiedBasisVec K i ⟨2, by omega⟩
  let e3 : classifiedAlg K n i := classifiedBasisVec K i ⟨3, by omega⟩
  let e4 : classifiedAlg K n i := classifiedBasisVec K i ⟨4, by omega⟩
  have he10 : e1 * e0 = -e2 := by
    rw [hanti.mul_swap e1 e0]; exact congrArg Neg.neg (classifiedBasisVec_mul_zero_one K i)
  have he20 : e2 * e0 = -e3 := by
    rw [hanti.mul_swap e2 e0]; exact congrArg Neg.neg (classifiedBasisVec_mul_zero_two K i)
  have hlhs : (e1 * e0) * (e2 * e0) = e4 := by
    rw [he10, he20, neg_mul, mul_neg, neg_neg]
    exact classifiedBasisVec_mul_two_three K i
  have hjac_lt4 : ∀ k : Fin n, k.1 < 4 → (NonAssocAlg.algJacobian e1 e0 e2).val k = 0 := by
    intro k hk
    have h13 : ∀ m : Fin n, m.1 < 4 → (e3 * e1).val m = 0 := by
      intro m hm
      interval_cases hm' : m.1 <;>
        simp [hm', e3, e1, LinearMap.BilinAlg.mul_val, classifiedAlgMulCoord, skewForm_single]
    have h21 : ∀ m : Fin n, m.1 < 4 → (e2 * e1).val m = 0 := by
      intro m hm
      interval_cases hm' : m.1 <;>
        simp [hm', e2, e1, LinearMap.BilinAlg.mul_val, classifiedAlgMulCoord, skewForm_single]
    have h21_0 : ((e2 * e1) * e0).val k = 0 :=
      classifiedAlgMulCoord_zero_of_lt_four i h21 k.1
    rw [NonAssocAlg.algJacobian_apply, he10, neg_mul, hanti.mul_self e2, neg_zero, zero_add,
      classifiedBasisVec_mul_zero_two K i]
    change (e3 * e1 + (e2 * e1) * e0).val k = 0
    rw [LinearMap.BilinAlg.add_val, Pi.add_apply, h13 k hk, h21_0, add_zero]
  have hrhs : NonAssocAlg.algJacobian e1 e0 e2 * e0 = 0 := by
    ext m
    exact classifiedAlgMulCoord_zero_of_lt_four i hjac_lt4 m.1
  have heq := htort.2 e1 e0 e2
  rw [hlhs, hrhs] at heq
  have hval4 := congrArg (fun x : classifiedAlg K n i ↦ x.val ⟨4, by omega⟩) heq
  simp [e4] at hval4

/-- Membership characterization for `annihilator K (classifiedAlg K n i)`: an element lies in
the annihilator if and only if its first four coordinates (`0, 1, 2, 3`) vanish. -/
theorem mem_annihilator_classifiedAlg_iff (K : Type*) [Field K] (n : ℕ)
    (i : Fin (classifiedAlgCount n)) (x : classifiedAlg K n i) :
    x ∈ annihilator K (classifiedAlg K n i) ↔ ∀ k : Fin n, k.1 < 4 → x.val k = 0 := by
  have hanti := isAnticommutativeMul_classifiedAlg K n i
  have hn : 5 ≤ n := five_le_of_fin_classifiedAlgCount i
  rw [mem_annihilator_iff_of_anticommutative hanti]
  refine ⟨fun hx k hk ↦ ?_, fun hx y ↦ ?_⟩
  · interval_cases hk' : k.1
    · have h0 := congrArg (fun z : classifiedAlg K n i ↦ z.val ⟨2, by omega⟩)
        (hx (classifiedBasisVec K i ⟨1, by omega⟩))
      have hlt0 : 0 < n := by omega
      rw [show k = ⟨0, hlt0⟩ from Fin.ext hk']
      simpa [classifiedAlgMulCoord, skewForm, coord_of_lt x.val hlt0, coord_single] using h0
    · have h1 := congrArg (fun z : classifiedAlg K n i ↦ z.val ⟨2, by omega⟩)
        (hx (classifiedBasisVec K i ⟨0, by omega⟩))
      have hlt1 : 1 < n := by omega
      rw [show k = ⟨1, hlt1⟩ from Fin.ext hk']
      simpa [classifiedAlgMulCoord, skewForm, coord_of_lt x.val hlt1, coord_single] using h1
    · have h2 := congrArg (fun z : classifiedAlg K n i ↦ z.val ⟨3, by omega⟩)
        (hx (classifiedBasisVec K i ⟨0, by omega⟩))
      have hlt2 : 2 < n := by omega
      rw [show k = ⟨2, hlt2⟩ from Fin.ext hk']
      simpa [classifiedAlgMulCoord, skewForm, coord_of_lt x.val hlt2, coord_single] using h2
    · have h3 := congrArg (fun z : classifiedAlg K n i ↦ z.val ⟨4, by omega⟩)
        (hx (classifiedBasisVec K i ⟨2, by omega⟩))
      have hlt3 : 3 < n := by omega
      rw [show k = ⟨3, hlt3⟩ from Fin.ext hk']
      simpa [classifiedAlgMulCoord, skewForm, coord_of_lt x.val hlt3, coord_single] using h3
  · ext m
    exact classifiedAlgMulCoord_zero_of_lt_four i hx m.1

private lemma bilinAlg_sum_val {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {μ : V →ₗ[K] V →ₗ[K] V} {ι : Type*} (s : Finset ι)
    (f : ι → LinearMap.BilinAlg μ) :
    (∑ j ∈ s, f j).val = ∑ j ∈ s, (f j).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, LinearMap.BilinAlg.add_val, ih]

/-- `annihilator K (classifiedAlg K n i)` is the `K`-span of `{e_k | 4 ≤ k < n}`. -/
theorem annihilator_classifiedAlg_eq_span (K : Type*) [Field K] (n : ℕ)
    (i : Fin (classifiedAlgCount n)) :
    annihilator K (classifiedAlg K n i) =
      Submodule.span K
        {x : classifiedAlg K n i | ∃ k : Fin n, 4 ≤ k.1 ∧ x = classifiedBasisVec K i k} := by
  ext x
  rw [mem_annihilator_classifiedAlg_iff]
  refine ⟨fun hx ↦ ?_, fun hx k hk ↦ ?_⟩
  · have hx_sum : x = ∑ k : Fin n, x.val k • classifiedBasisVec K i k := by
      ext m
      simp [bilinAlg_sum_val, Finset.sum_apply, Pi.single_apply]
    rw [hx_sum]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rcases lt_or_ge k.1 4 with hlt | hge
    · rw [hx k hlt, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hge, rfl⟩)
  · refine Submodule.span_induction (p := fun z _ ↦ z.val k = 0) ?_ rfl
      (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h₁ ↦ by simp [h₁]) hx
    rintro _ ⟨j, hj, rfl⟩
    have hjk : k ≠ j := fun h ↦ by omega
    simp [Pi.single_eq_of_ne hjk]

/-- The annihilator of `classifiedAlg K n i` has `K`-dimension `n - 4`. -/
theorem finrank_annihilator_classifiedAlg (K : Type*) [Field K] (n : ℕ)
    (i : Fin (classifiedAlgCount n)) :
    Module.finrank K (annihilator K (classifiedAlg K n i)) = n - 4 := by
  have hn : 5 ≤ n := five_le_of_fin_classifiedAlgCount i
  let e : annihilator K (classifiedAlg K n i) ≃ₗ[K] (Fin (n - 4) → K) :=
    { toFun := fun x j ↦ x.1.val ⟨j.1 + 4, by omega⟩
      invFun := fun w ↦
        ⟨⟨fun k ↦ if hk : 4 ≤ k.1 then w ⟨k.1 - 4, by omega⟩ else 0⟩,
         (mem_annihilator_classifiedAlg_iff K n i _).mpr fun k hk ↦ by
           dsimp only
           split_ifs with h4
           · exfalso; omega
           · rfl⟩
      left_inv := fun x ↦ by
        ext k
        by_cases hk : 4 ≤ k.1
        · have hk_eq : (⟨k.1 - 4 + 4, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
          simp only [hk, ↓reduceDIte, hk_eq]
        · have hx0 := (mem_annihilator_classifiedAlg_iff K n i x.1).mp x.2 k (by omega)
          simp only [hk, ↓reduceDIte, hx0]
      right_inv := fun w ↦ by
        ext j
        have hj_eq : (⟨j.1 + 4 - 4, by omega⟩ : Fin (n - 4)) = j := Fin.ext (by dsimp; omega)
        simp only [hj_eq, le_add_iff_nonneg_left, zero_le, ↓reduceDIte]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.finrank_eq.trans (Module.finrank_fin_fun K)

end StructuralInvariants

/-! ### 4. Annihilator Components and Split Extensions `A_{n+1, i} ≃ₙₐ[K] A_{n, i} ⊕ K` -/

section AnnihilatorComponentAndSplit

private lemma classifiedAlgMulCoord_last_eq_zero {K : Type*} [Field K] {n : ℕ}
    (i : Fin (classifiedAlgCount n))
    (hcase : (n = 6 ∧ i.1 = 0) ∨ (n = 7 ∧ i.1 < 5) ∨ (n = 8 ∧ i.1 < 9) ∨ 9 ≤ n)
    (u v : Fin n → K) :
    classifiedAlgMulCoord i u v (n - 1) = 0 := by
  rcases hcase with ⟨rfl, hi0⟩ | ⟨rfl, hi5⟩ | ⟨rfl, hi9⟩ | h9
  · simp [classifiedAlgMulCoord, hi0]
  · dsimp only [classifiedAlgMulCoord]
    have hi_lt : i.1 < 5 := hi5
    rcases i with ⟨_ | _ | _ | _ | _ | k, hi⟩
    · simp
    · simp
    · simp
    · simp
    · simp
    · exfalso; simp only at hi_lt; omega
  · dsimp only [classifiedAlgMulCoord]
    have hi9' : i.1 ≠ 9 := by omega
    simp [hi9']
  · exact classifiedAlgMulCoord_zero_of_eight_le i u v (by omega)

private noncomputable def splitAnnCompFunctional {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] {I : Submodule K A} {u₀ : A} (hu₀ : u₀ ≠ 0)
    (hcompl : IsCompl I (Submodule.span K ({u₀} : Set A))) : A →ₗ[K] K :=
  ((LinearEquiv.toSpanNonzeroSingleton K A u₀ hu₀).symm.toLinearMap.comp
    (Submodule.quotientEquivOfIsCompl I (Submodule.span K ({u₀} : Set A)) hcompl).toLinearMap).comp
    I.mkQ

private theorem splitAnnCompFunctional_self {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] {I : Submodule K A} {u₀ : A} (hu₀ : u₀ ≠ 0)
    (hcompl : IsCompl I (Submodule.span K ({u₀} : Set A))) :
    splitAnnCompFunctional hu₀ hcompl u₀ = 1 := by
  simp only [splitAnnCompFunctional, LinearMap.comp_apply, LinearEquiv.coe_coe]
  let qEquiv := Submodule.quotientEquivOfIsCompl I (Submodule.span K ({u₀} : Set A)) hcompl
  have h1 : qEquiv (I.mkQ u₀) = ⟨u₀, Submodule.subset_span (Set.mem_singleton u₀)⟩ := by
    apply qEquiv.symm.injective; rw [LinearEquiv.symm_apply_apply]; rfl
  rw [h1, ← LinearEquiv.toSpanNonzeroSingleton_one K A u₀ hu₀]
  exact (LinearEquiv.toSpanNonzeroSingleton K A u₀ hu₀).symm_apply_apply 1

private theorem sub_splitAnnCompFunctional_smul_mem {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] {I : Submodule K A} {u₀ : A} (hu₀ : u₀ ≠ 0)
    (hcompl : IsCompl I (Submodule.span K ({u₀} : Set A))) (p : A) :
    p - splitAnnCompFunctional hu₀ hcompl p • u₀ ∈ I := by
  rw [← Submodule.Quotient.mk_eq_zero I]
  apply (Submodule.quotientEquivOfIsCompl I (Submodule.span K ({u₀} : Set A)) hcompl).injective
  rw [map_zero]
  apply (LinearEquiv.toSpanNonzeroSingleton K A u₀ hu₀).symm.injective
  rw [map_zero]
  change splitAnnCompFunctional hu₀ hcompl (p - splitAnnCompFunctional hu₀ hcompl p • u₀) = 0
  rw [map_sub, map_smul, splitAnnCompFunctional_self, smul_eq_mul, mul_one, sub_self]

private lemma basis_k_in_range_of_not_split {K : Type*} [Field K] {n : ℕ}
    (i : Fin (classifiedAlgCount n))
    (hnot : ¬ ((n = 6 ∧ i.1 = 0) ∨ (n = 7 ∧ i.1 < 5) ∨ (n = 8 ∧ i.1 < 9) ∨ 9 ≤ n))
    (k : Fin n) (hk4 : 4 ≤ k.1) :
    ∃ a b : classifiedAlg K n i, a * b = classifiedBasisVec K i k := by
  have hn : 5 ≤ n := five_le_of_fin_classifiedAlgCount i
  let e (m : ℕ) (hm : m < n) : classifiedAlg K n i := classifiedBasisVec K i ⟨m, hm⟩
  have hk_case : k.1 = 4 ∨ (k.1 = 5 ∧ 6 ≤ n) ∨ (k.1 = 6 ∧ 7 ≤ n) ∨ (k.1 = 7 ∧ 8 ≤ n) := by
    omega
  rcases hk_case with hk4' | ⟨hk5, hn6⟩ | ⟨hk6, hn7⟩ | ⟨hk7, hn8⟩
  · have hkeq : k = ⟨4, by omega⟩ := Fin.ext hk4'
    rw [hkeq]
    exact ⟨e 2 (by omega), e 3 (by omega), classifiedBasisVec_mul_two_three K i⟩
  · have hkeq : k = ⟨5, hn6⟩ := Fin.ext hk5
    rw [hkeq]
    have hi_ne0 : i.1 ≠ 0 := by
      intro hi0
      rcases lt_or_ge n 7 with hlt7 | hge7
      · exact hnot (Or.inl ⟨by omega, hi0⟩)
      · rcases lt_or_ge n 8 with hlt8 | hge8
        · exact hnot (Or.inr (Or.inl ⟨by omega, by omega⟩))
        · rcases lt_or_ge n 9 with hlt9 | hge9
          · exact hnot (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
          · exact hnot (Or.inr (Or.inr (Or.inr hge9)))
    have hi_lt10 : i.1 < 10 := Nat.lt_of_lt_of_le i.2 (classifiedAlgCount_le_ten n)
    interval_cases hi : i.1
    · exact False.elim (hi_ne0 rfl)
    · refine ⟨e 1 (by omega), e 3 (by omega), ?_⟩
      ext m; rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hm⟩ <;>
        simp [e, classifiedAlgMulCoord, hi, skewForm_single, Fin.ext_iff]
    · refine ⟨e 1 (by omega), e 2 (by omega), ?_⟩
      ext m; rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hm⟩ <;>
        simp [e, classifiedAlgMulCoord, hi, skewForm_single, Fin.ext_iff]
    · refine ⟨e 0 (by omega), e 3 (by omega), ?_⟩
      ext m; rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hm⟩ <;>
        simp [e, classifiedAlgMulCoord, hi, skewForm_single, Fin.ext_iff]
    · refine ⟨e 1 (by omega), e 2 (by omega), ?_⟩
      ext m; rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hm⟩ <;>
        simp [e, classifiedAlgMulCoord, hi, skewForm_single, Fin.ext_iff]
    · refine ⟨e 1 (by omega), e 3 (by omega), ?_⟩
      ext m; rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hm⟩ <;>
        simp [e, classifiedAlgMulCoord, hi, skewForm_single, Fin.ext_iff]
    · refine ⟨e 1 (by omega), e 3 (by omega), ?_⟩
      ext m; rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hm⟩ <;>
        simp [e, classifiedAlgMulCoord, hi, skewForm_single, Fin.ext_iff]
    · refine ⟨e 0 (by omega), e 3 (by omega), ?_⟩
      ext m; rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hm⟩ <;>
        simp [e, classifiedAlgMulCoord, hi, skewForm_single, Fin.ext_iff]
    · refine ⟨e 1 (by omega), e 3 (by omega), ?_⟩
      ext m; rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hm⟩ <;>
        simp [e, classifiedAlgMulCoord, hi, skewForm_single, Fin.ext_iff]
    · refine ⟨e 1 (by omega), e 3 (by omega), ?_⟩
      ext m; rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hm⟩ <;>
        simp [e, classifiedAlgMulCoord, hi, skewForm_single, Fin.ext_iff]
  · have hkeq : k = ⟨6, hn7⟩ := Fin.ext hk6
    rw [hkeq]
    have hi_ge5 : 5 ≤ i.1 := by
      by_contra hlt5
      rcases lt_or_ge n 8 with hlt8 | hge8
      · exact hnot (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · rcases lt_or_ge n 9 with hlt9 | hge9
        · exact hnot (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        · exact hnot (Or.inr (Or.inr (Or.inr hge9)))
    have hi_lt10 : i.1 < 10 := Nat.lt_of_lt_of_le i.2 (classifiedAlgCount_le_ten n)
    interval_cases hi : i.1
    · refine ⟨e 1 (by omega), e 2 (by omega), ?_⟩
      ext m; rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hm⟩ <;>
        simp [e, classifiedAlgMulCoord, hi, skewForm_single, Fin.ext_iff]
    · refine ⟨e 0 (by omega), e 3 (by omega), ?_⟩
      ext m; rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hm⟩ <;>
        simp [e, classifiedAlgMulCoord, hi, skewForm_single, Fin.ext_iff]
    · refine ⟨e 1 (by omega), e 2 (by omega), ?_⟩
      ext m; rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hm⟩ <;>
        simp [e, classifiedAlgMulCoord, hi, skewForm_single, Fin.ext_iff]
    · refine ⟨e 1 (by omega), e 2 (by omega), ?_⟩
      ext m; rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hm⟩ <;>
        simp [e, classifiedAlgMulCoord, hi, skewForm_single, Fin.ext_iff]
    · refine ⟨e 1 (by omega), e 2 (by omega), ?_⟩
      ext m; rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hm⟩ <;>
        simp [e, classifiedAlgMulCoord, hi, skewForm_single, Fin.ext_iff]
  · have hkeq : k = ⟨7, hn8⟩ := Fin.ext hk7
    rw [hkeq]
    have hi_eq9 : i.1 = 9 := by
      have hi_lt10 : i.1 < 10 := Nat.lt_of_lt_of_le i.2 (classifiedAlgCount_le_ten n)
      by_contra hne9
      rcases lt_or_ge n 9 with hlt9 | hge9
      · exact hnot (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact hnot (Or.inr (Or.inr (Or.inr hge9)))
    refine ⟨e 0 (by omega), e 3 (by omega), ?_⟩
    ext m; rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hm⟩ <;>
      simp [e, classifiedAlgMulCoord, hi_eq9, skewForm_single, Fin.ext_iff]

/-- `classifiedAlg K n i` admits an annihilator component (`A = I ⊕ K u₀`) if and only if
`(n = 6 ∧ i.1 = 0) ∨ (n = 7 ∧ i.1 < 5) ∨ (n = 8 ∧ i.1 < 9) ∨ 9 ≤ n`, i.e., precisely when the
last basis vector `e_{n-1}` does not appear in `A * A`. -/
theorem hasAnnihilatorComponent_classifiedAlg_iff (K : Type*) [Field K] (n : ℕ)
    (i : Fin (classifiedAlgCount n)) :
    HasAnnihilatorComponent K (classifiedAlg K n i) ↔
      (n = 6 ∧ i.1 = 0) ∨ (n = 7 ∧ i.1 < 5) ∨ (n = 8 ∧ i.1 < 9) ∨ 9 ≤ n := by
  have hn : 5 ≤ n := five_le_of_fin_classifiedAlgCount i
  have hanti := isAnticommutativeMul_classifiedAlg K n i
  constructor
  · intro hcomp
    rw [hasAnnihilatorComponent_iff] at hcomp
    obtain ⟨I, u₀, hu₀, hI, hu₀id, hcompl⟩ := hcomp
    by_contra hnot
    let φ := splitAnnCompFunctional hu₀ hcompl
    have hφu₀ : φ u₀ = 1 := splitAnnCompFunctional_self hu₀ hcompl
    have hφI : ∀ a ∈ I, φ a = 0 := fun a ha ↦ by
      have hmk : I.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero I).mpr ha
      simp only [φ, splitAnnCompFunctional, LinearMap.comp_apply, hmk, map_zero]
    have hsubI : ∀ p : classifiedAlg K n i, p - φ p • u₀ ∈ I :=
      sub_splitAnnCompFunctional_smul_mem hu₀ hcompl
    have hφmul : ∀ p q : classifiedAlg K n i, φ (p * q) = 0 := by
      intro p q
      apply hφI
      have hp : p = (p - φ p • u₀) + φ p • u₀ := (sub_add_cancel p _).symm
      have hq : q = (q - φ q • u₀) + φ q • u₀ := (sub_add_cancel q _).symm
      have hprod : p * q = (p - φ p • u₀) * (q - φ q • u₀) +
          φ q • ((p - φ p • u₀) * u₀) + φ p • (u₀ * (q - φ q • u₀)) := by
        calc p * q = ((p - φ p • u₀) + φ p • u₀) * ((q - φ q • u₀) + φ q • u₀) := by
              conv_lhs => rw [hp, hq]
          _ = (p - φ p • u₀) * (q - φ q • u₀) + φ q • ((p - φ p • u₀) * u₀) +
                φ p • (u₀ * (q - φ q • u₀)) + (φ p * φ q) • (u₀ * u₀) := by
              rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
                mul_smul_comm, smul_smul]; abel
          _ = _ := by rw [hanti u₀, smul_zero, add_zero]
      rw [hprod]
      exact I.add_mem (I.add_mem (hI _ (hsubI p) _).1 (I.smul_mem _ (hI _ (hsubI p) u₀).1))
        (I.smul_mem _ (hI _ (hsubI q) u₀).2)
    have hu₀ann : u₀ ∈ annihilator K (classifiedAlg K n i) := by
      rw [mem_annihilator_iff_of_anticommutative hanti]
      intro q
      have hq : q = (q - φ q • u₀) + φ q • u₀ := (sub_add_cancel q _).symm
      have hmul : u₀ * q = u₀ * (q - φ q • u₀) := by
        calc u₀ * q = u₀ * ((q - φ q • u₀) + φ q • u₀) := by conv_lhs => rw [hq]
          _ = u₀ * (q - φ q • u₀) + φ q • (u₀ * u₀) := by rw [mul_add, mul_smul_comm]
          _ = u₀ * (q - φ q • u₀) := by rw [hanti u₀, smul_zero, add_zero]
      rw [hmul]
      exact (Submodule.disjoint_def.mp hcompl.disjoint) _ (hI _ (hsubI q) u₀).2
        ((hu₀id u₀ (Submodule.subset_span (Set.mem_singleton u₀)) _).1)
    have hu₀_sum : u₀ = ∑ k : Fin n, u₀.val k • classifiedBasisVec K i k := by
      ext m; simp [bilinAlg_sum_val, Finset.sum_apply, Pi.single_apply]
    have hφu₀_zero : φ u₀ = 0 := by
      rw [hu₀_sum, map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      rcases lt_or_ge k.1 4 with hlt4 | hge4
      · rw [(mem_annihilator_classifiedAlg_iff K n i u₀).mp hu₀ann k hlt4, zero_mul]
      · obtain ⟨a, b, hab⟩ := basis_k_in_range_of_not_split (K := K) i hnot k hge4
        rw [← hab, hφmul a b, mul_zero]
    rw [hφu₀_zero] at hφu₀
    exact zero_ne_one hφu₀
  · intro hcase
    have hn6 : 6 ≤ n := by omega
    let last : Fin n := ⟨n - 1, by omega⟩
    let u₀ : classifiedAlg K n i := classifiedBasisVec K i last
    have hu₀ : u₀ ≠ 0 := by
      intro h0
      have h1 := congrArg (fun x : classifiedAlg K n i ↦ x.val last) h0
      simp [u₀] at h1
    have hu₀ann : u₀ ∈ annihilator K (classifiedAlg K n i) :=
      (mem_annihilator_classifiedAlg_iff K n i u₀).mpr fun k hk ↦
        Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp [last] at this; omega) _
    let I : Submodule K (classifiedAlg K n i) :=
      { carrier := {x | x.val last = 0}
        zero_mem' := rfl
        add_mem' := fun {a b} (hx : a.val last = 0) (hy : b.val last = 0) ↦ by
          change (a + b).val last = 0
          simp only [LinearMap.BilinAlg.add_val, Pi.add_apply, hx, hy, add_zero]
        smul_mem' := fun r {a} (hx : a.val last = 0) ↦ by
          change (r • a).val last = 0
          simp only [LinearMap.BilinAlg.smul_val, Pi.smul_apply, hx, smul_eq_mul, mul_zero] }
    have hlast_mul : ∀ a b : classifiedAlg K n i, (a * b).val last = 0 := fun a b ↦
      classifiedAlgMulCoord_last_eq_zero i hcase a.val b.val
    rw [hasAnnihilatorComponent_iff]
    refine ⟨I, u₀, hu₀,
      fun a _ b ↦ ⟨hlast_mul a b, hlast_mul b a⟩,
      fun a ha b ↦ ?_,
      ?_⟩
    · rcases Submodule.mem_span_singleton.mp ha with ⟨r, rfl⟩
      have h0l : (r • u₀) * b = 0 := by
        rw [smul_mul_assoc, mul_eq_zero_of_mem_annihilator hu₀ann b, smul_zero]
      have h0r : b * (r • u₀) = 0 := by
        rw [mul_smul_comm, zero_mul_of_mem_annihilator hu₀ann b, smul_zero]
      rw [h0l, h0r]; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · rw [isCompl_iff]; refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]; intro x hxI hxS
        rcases Submodule.mem_span_singleton.mp hxS with ⟨r, rfl⟩
        have hr0 : r = 0 := by
          have hval : (r • u₀).val last = 0 := hxI
          simpa [u₀] using hval
        rw [hr0, zero_smul]
      · rw [codisjoint_iff, eq_top_iff]; intro x _
        rw [(sub_add_cancel x (x.val last • u₀)).symm]
        refine Submodule.add_mem_sup ?_ (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
        change (x - x.val last • u₀).val last = 0
        simp [u₀]

/-- Lifting an algebra index `i : Fin (classifiedAlgCount n)` to `Fin (classifiedAlgCount (n + 1))`
preserving `i.1`. -/
@[expose] def classifiedAlgLiftIndex {n : ℕ} (i : Fin (classifiedAlgCount n)) :
    Fin (classifiedAlgCount (n + 1)) :=
  ⟨i.1, Nat.lt_of_lt_of_le i.2 (classifiedAlgCount_le_succ n)⟩

@[simp, grind =]
theorem classifiedAlgLiftIndex_val {n : ℕ} (i : Fin (classifiedAlgCount n)) :
    (classifiedAlgLiftIndex i).1 = i.1 := rfl

/-- Explicit `K`-algebra isomorphism `classifiedAlg K (n + 1) (classifiedAlgLiftIndex i) ≃ₙₐ[K]
CentralExt (0 : twoCocycle K (classifiedAlg K n i) K)` (`A_{n+1, i} ≃ₙₐ[K] A_{n, i} ⊕ K`)
for `5 ≤ n`. -/
def classifiedAlgSuccEquiv (K : Type*) [Field K] {n : ℕ} (hn : 5 ≤ n)
    (i : Fin (classifiedAlgCount n)) :
    classifiedAlg K (n + 1) (classifiedAlgLiftIndex i) ≃ₙₐ[K]
      CentralExt (0 : twoCocycle K (classifiedAlg K n i) K) where
  toFun x := ⟨(⟨fun j : Fin n ↦ x.val j.castSucc⟩, x.val (Fin.last n))⟩
  invFun p := ⟨Fin.snoc p.val.1.val p.val.2⟩
  left_inv x := by
    apply LinearMap.BilinAlg.ext
    ext k
    refine Fin.lastCases ?_ ?_ k <;> simp
  right_inv p := by
    apply LinearMap.BilinAlg.ext
    apply Prod.ext
    · ext j; simp
    · simp
  map_mul' x y := by
    have hcoord : ∀ (u : Fin (n + 1) → K) {a : ℕ} (ha : a < 4),
        coord u a = coord (fun j : Fin n ↦ u j.castSucc) a := fun u {a} ha ↦ by
      rw [coord_of_lt u (by omega), coord_of_lt _ (by omega)]; rfl
    have hskew : ∀ {a b : ℕ}, a < 4 → b < 4 →
        skewForm x.val y.val a b =
          skewForm (fun j : Fin n ↦ x.val j.castSucc) (fun j : Fin n ↦ y.val j.castSucc) a b :=
      fun ha hb ↦ by simp only [skewForm, hcoord x.val ha, hcoord x.val hb, hcoord y.val ha,
        hcoord y.val hb]
    apply LinearMap.BilinAlg.ext
    apply Prod.ext
    · ext j
      change classifiedAlgMulCoord (classifiedAlgLiftIndex i) x.val y.val j.1 =
        classifiedAlgMulCoord i (fun k : Fin n ↦ x.val k.castSucc)
          (fun k : Fin n ↦ y.val k.castSucc) j.1
      rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hj⟩
      · rfl
      · rfl
      · exact hskew (by omega) (by omega)
      · exact hskew (by omega) (by omega)
      · exact hskew (by omega) (by omega)
      · dsimp only [classifiedAlgMulCoord, classifiedAlgLiftIndex_val]
        have h13 : skewForm x.val y.val 1 3 =
            skewForm (fun k : Fin n ↦ x.val k.castSucc) (fun k : Fin n ↦ y.val k.castSucc) 1 3 :=
          hskew (by omega) (by omega)
        have h12 : skewForm x.val y.val 1 2 =
            skewForm (fun k : Fin n ↦ x.val k.castSucc) (fun k : Fin n ↦ y.val k.castSucc) 1 2 :=
          hskew (by omega) (by omega)
        have h03 : skewForm x.val y.val 0 3 =
            skewForm (fun k : Fin n ↦ x.val k.castSucc) (fun k : Fin n ↦ y.val k.castSucc) 0 3 :=
          hskew (by omega) (by omega)
        rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;>
          simp only [h13, h12, h03]
      · dsimp only [classifiedAlgMulCoord, classifiedAlgLiftIndex_val]
        have h12 : skewForm x.val y.val 1 2 =
            skewForm (fun k : Fin n ↦ x.val k.castSucc) (fun k : Fin n ↦ y.val k.castSucc) 1 2 :=
          hskew (by omega) (by omega)
        have h03 : skewForm x.val y.val 0 3 =
            skewForm (fun k : Fin n ↦ x.val k.castSucc) (fun k : Fin n ↦ y.val k.castSucc) 0 3 :=
          hskew (by omega) (by omega)
        rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;>
          simp only [h12, h03]
      · dsimp only [classifiedAlgMulCoord, classifiedAlgLiftIndex_val]
        split_ifs with hi9
        · simp only [hi9, ↓reduceIte]; exact hskew (by omega) (by omega)
        · simp only [hi9, ↓reduceIte]
      · rfl
    · change classifiedAlgMulCoord (classifiedAlgLiftIndex i) x.val y.val n = 0
      have hcase : (n + 1 = 6 ∧ (classifiedAlgLiftIndex i).1 = 0) ∨
          (n + 1 = 7 ∧ (classifiedAlgLiftIndex i).1 < 5) ∨
          (n + 1 = 8 ∧ (classifiedAlgLiftIndex i).1 < 9) ∨ 9 ≤ n + 1 := by
        rcases lt_or_ge n 8 with hlt8 | hge8
        · interval_cases n
          · left; refine ⟨rfl, ?_⟩
            have hi := i.2; simp [classifiedAlgLiftIndex_val] at hi ⊢; omega
          · right; left; refine ⟨rfl, ?_⟩
            have hi := i.2; simp [classifiedAlgLiftIndex_val] at hi ⊢; omega
          · right; right; left; refine ⟨rfl, ?_⟩
            have hi := i.2; simp [classifiedAlgLiftIndex_val] at hi ⊢; omega
        · right; right; right; omega
      have hlast := classifiedAlgMulCoord_last_eq_zero (classifiedAlgLiftIndex i) hcase x.val y.val
      simpa using hlast
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For `5 ≤ n`, `classifiedAlg K (n + 1) (classifiedAlgLiftIndex i)` is isomorphic to the split
central extension `CentralExt (0 : twoCocycle K (classifiedAlg K n i) K)`. -/
theorem classifiedAlg_succ_equiv_split (K : Type*) [Field K] {n : ℕ} (hn : 5 ≤ n)
    (i : Fin (classifiedAlgCount n)) :
    Nonempty (classifiedAlg K (n + 1) (classifiedAlgLiftIndex i) ≃ₙₐ[K]
      CentralExt (0 : twoCocycle K (classifiedAlg K n i) K)) :=
  ⟨classifiedAlgSuccEquiv K hn i⟩

end AnnihilatorComponentAndSplit

/-! ### 5. Realization as Central Extensions of `Alg4_3` -/

section CentralExtBridge

private def classifiedCocycleCoord {K : Type*} [Field K] {n : ℕ}
    (i : Fin (classifiedAlgCount n)) (m : ℕ) (x y : Alg4_3 K) : K :=
  match m with
  | 0 => x.val 2 * y.val 3 - x.val 3 * y.val 2
  | 1 =>
      match i.1 with
      | 1 | 5 | 6 | 8 | 9 => x.val 1 * y.val 3 - x.val 3 * y.val 1
      | 2 => x.val 1 * y.val 2 - x.val 2 * y.val 1
      | 3 | 7 => x.val 0 * y.val 3 - x.val 3 * y.val 0
      | 4 => (x.val 1 * y.val 2 - x.val 2 * y.val 1) +
          (x.val 0 * y.val 3 - x.val 3 * y.val 0)
      | _ => 0
  | 2 =>
      match i.1 with
      | 5 | 7 | 9 => x.val 1 * y.val 2 - x.val 2 * y.val 1
      | 6 => x.val 0 * y.val 3 - x.val 3 * y.val 0
      | 8 => (x.val 0 * y.val 3 - x.val 3 * y.val 0) +
          (x.val 1 * y.val 2 - x.val 2 * y.val 1)
      | _ => 0
  | 3 => if i.1 = 9 then x.val 0 * y.val 3 - x.val 3 * y.val 0 else 0
  | _ => 0

private lemma classifiedCocycleCoord_add_right {K : Type*} [Field K] {n : ℕ}
    (i : Fin (classifiedAlgCount n)) (m : ℕ) (x y₁ y₂ : Alg4_3 K) :
    classifiedCocycleCoord i m x (y₁ + y₂) =
      classifiedCocycleCoord i m x y₁ + classifiedCocycleCoord i m x y₂ := by
  rcases m with _ | _ | _ | _ | m
  · simp [classifiedCocycleCoord]; ring
  · rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;>
      simp [classifiedCocycleCoord] <;> ring
  · rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;>
      simp [classifiedCocycleCoord] <;> ring
  · simp only [classifiedCocycleCoord, LinearMap.BilinAlg.add_val, Pi.add_apply]
    split_ifs <;> ring
  · simp [classifiedCocycleCoord]

private lemma classifiedCocycleCoord_smul_right {K : Type*} [Field K] {n : ℕ}
    (i : Fin (classifiedAlgCount n)) (m : ℕ) (r : K) (x y : Alg4_3 K) :
    classifiedCocycleCoord i m x (r • y) = r * classifiedCocycleCoord i m x y := by
  rcases m with _ | _ | _ | _ | m
  · simp [classifiedCocycleCoord]; ring
  · rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;>
      simp [classifiedCocycleCoord] <;> ring
  · rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;>
      simp [classifiedCocycleCoord] <;> ring
  · simp only [classifiedCocycleCoord, LinearMap.BilinAlg.smul_val, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  · simp [classifiedCocycleCoord]

private lemma classifiedCocycleCoord_add_left {K : Type*} [Field K] {n : ℕ}
    (i : Fin (classifiedAlgCount n)) (m : ℕ) (x₁ x₂ y : Alg4_3 K) :
    classifiedCocycleCoord i m (x₁ + x₂) y =
      classifiedCocycleCoord i m x₁ y + classifiedCocycleCoord i m x₂ y := by
  rcases m with _ | _ | _ | _ | m
  · simp [classifiedCocycleCoord]; ring
  · rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;>
      simp [classifiedCocycleCoord] <;> ring
  · rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;>
      simp [classifiedCocycleCoord] <;> ring
  · simp only [classifiedCocycleCoord, LinearMap.BilinAlg.add_val, Pi.add_apply]
    split_ifs <;> ring
  · simp [classifiedCocycleCoord]

private lemma classifiedCocycleCoord_smul_left {K : Type*} [Field K] {n : ℕ}
    (i : Fin (classifiedAlgCount n)) (m : ℕ) (r : K) (x y : Alg4_3 K) :
    classifiedCocycleCoord i m (r • x) y = r * classifiedCocycleCoord i m x y := by
  rcases m with _ | _ | _ | _ | m
  · simp [classifiedCocycleCoord]; ring
  · rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;>
      simp [classifiedCocycleCoord] <;> ring
  · rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;>
      simp [classifiedCocycleCoord] <;> ring
  · simp only [classifiedCocycleCoord, LinearMap.BilinAlg.smul_val, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  · simp [classifiedCocycleCoord]

private lemma classifiedCocycleCoord_self {K : Type*} [Field K] {n : ℕ}
    (i : Fin (classifiedAlgCount n)) (m : ℕ) (x : Alg4_3 K) :
    classifiedCocycleCoord i m x x = 0 := by
  rcases m with _ | _ | _ | _ | m
  · simp [classifiedCocycleCoord]; ring
  · rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;>
      simp [classifiedCocycleCoord] <;> ring
  · rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;>
      simp [classifiedCocycleCoord] <;> ring
  · simp only [classifiedCocycleCoord]; split_ifs <;> ring
  · simp [classifiedCocycleCoord]

/-- Coordinate `2`-cocycle on `Alg4_3 K` valued in `Fin (n - 4) → K` whose central extension is
isomorphic to `classifiedAlg K n i`. -/
def classifiedCocycle (K : Type*) [Field K] (n : ℕ) (i : Fin (classifiedAlgCount n)) :
    twoCocycle K (Alg4_3 K) (Fin (n - 4) → K) where
  val :=
    { toFun := fun x ↦
        { toFun := fun y m ↦ classifiedCocycleCoord i m.1 x y
          map_add' := fun y₁ y₂ ↦ by ext m; exact classifiedCocycleCoord_add_right i m.1 x y₁ y₂
          map_smul' := fun r y ↦ by ext m; exact classifiedCocycleCoord_smul_right i m.1 r x y }
      map_add' := fun x₁ x₂ ↦ by ext y m; exact classifiedCocycleCoord_add_left i m.1 x₁ x₂ y
      map_smul' := fun r x ↦ by ext y m; exact classifiedCocycleCoord_smul_left i m.1 r x y }
  property x := by ext m; exact classifiedCocycleCoord_self i m.1 x

/-- Coordinate evaluation formula for `classifiedCocycle K n i`. -/
@[simp, grind =]
theorem classifiedCocycle_apply (K : Type*) [Field K] (n : ℕ) (i : Fin (classifiedAlgCount n))
    (x y : Alg4_3 K) (m : Fin (n - 4)) :
    ((classifiedCocycle K n i : twoCocycle K (Alg4_3 K) (Fin (n - 4) → K)) :
      Alg4_3 K →ₗ[K] Alg4_3 K →ₗ[K] (Fin (n - 4) → K)) x y m =
      match m.1 with
      | 0 => x.val 2 * y.val 3 - x.val 3 * y.val 2
      | 1 =>
          match i.1 with
          | 1 | 5 | 6 | 8 | 9 => x.val 1 * y.val 3 - x.val 3 * y.val 1
          | 2 => x.val 1 * y.val 2 - x.val 2 * y.val 1
          | 3 | 7 => x.val 0 * y.val 3 - x.val 3 * y.val 0
          | 4 => (x.val 1 * y.val 2 - x.val 2 * y.val 1) +
              (x.val 0 * y.val 3 - x.val 3 * y.val 0)
          | _ => 0
      | 2 =>
          match i.1 with
          | 5 | 7 | 9 => x.val 1 * y.val 2 - x.val 2 * y.val 1
          | 6 => x.val 0 * y.val 3 - x.val 3 * y.val 0
          | 8 => (x.val 0 * y.val 3 - x.val 3 * y.val 0) +
              (x.val 1 * y.val 2 - x.val 2 * y.val 1)
          | _ => 0
      | 3 => if i.1 = 9 then x.val 0 * y.val 3 - x.val 3 * y.val 0 else 0
      | _ => 0 := by
  dsimp only [classifiedCocycle, classifiedCocycleCoord]
  rfl

/-- Explicit `K`-algebra isomorphism identifying `classifiedAlg K n i` as the `(n - 4)`-dimensional
central extension `CentralExt (classifiedCocycle K n i)` of `Alg4_3 K`. -/
def classifiedAlgCentralExtEquiv (K : Type*) [Field K] (n : ℕ)
    (i : Fin (classifiedAlgCount n)) :
    classifiedAlg K n i ≃ₙₐ[K] CentralExt (classifiedCocycle K n i) where
  toFun x :=
    have hn := five_le_of_fin_classifiedAlgCount i
    ⟨(⟨![x.val ⟨0, by omega⟩, x.val ⟨1, by omega⟩,
         x.val ⟨2, by omega⟩, x.val ⟨3, by omega⟩]⟩,
      fun m : Fin (n - 4) ↦ x.val ⟨m.1 + 4, by omega⟩)⟩
  invFun p :=
    ⟨fun k : Fin n ↦
      if hk : k.1 < 4 then p.val.1.val ⟨k.1, hk⟩
      else p.val.2 ⟨k.1 - 4, by omega⟩⟩
  left_inv x := by
    have hn := five_le_of_fin_classifiedAlgCount i
    ext k
    by_cases hk : k.1 < 4
    · interval_cases hk' : k.1
      · simp [hk, show k = ⟨0, by omega⟩ from Fin.ext hk']
      · simp [hk, show k = ⟨1, by omega⟩ from Fin.ext hk']
      · simp [hk, show k = ⟨2, by omega⟩ from Fin.ext hk']
      · simp [hk, show k = ⟨3, by omega⟩ from Fin.ext hk']
    · have hk_eq : (⟨k.1 - 4 + 4, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
      simp [hk, hk_eq]
  right_inv p := by
    have hn := five_le_of_fin_classifiedAlgCount i
    apply LinearMap.BilinAlg.ext
    apply Prod.ext
    · ext j; fin_cases j <;> simp
    · ext m
      simp
  map_mul' x y := by
    have hn := five_le_of_fin_classifiedAlgCount i
    have hc : ∀ (z : classifiedAlg K n i) {a : ℕ} (ha : a < 4),
        coord z.val a = z.val ⟨a, by omega⟩ := fun z {a} ha ↦ coord_of_lt z.val (by omega)
    have hsk : ∀ (a b : ℕ) (ha : a < 4) (hb : b < 4),
        skewForm x.val y.val a b =
          x.val ⟨a, by omega⟩ * y.val ⟨b, by omega⟩ -
            x.val ⟨b, by omega⟩ * y.val ⟨a, by omega⟩ := fun a b ha hb ↦ by
      simp only [skewForm, hc x ha, hc x hb, hc y ha, hc y hb]
    apply LinearMap.BilinAlg.ext
    apply Prod.ext
    · ext j
      fin_cases j <;>
        simp [classifiedAlgMulCoord, hsk]
    · ext m
      change classifiedAlgMulCoord i x.val y.val (m.1 + 4) =
        classifiedCocycleCoord i m.1
          ⟨![x.val ⟨0, by omega⟩, x.val ⟨1, by omega⟩,
             x.val ⟨2, by omega⟩, x.val ⟨3, by omega⟩]⟩
          ⟨![y.val ⟨0, by omega⟩, y.val ⟨1, by omega⟩,
             y.val ⟨2, by omega⟩, y.val ⟨3, by omega⟩]⟩
      rcases m with ⟨_ | _ | _ | _ | m, hm⟩
      · simp [classifiedCocycleCoord, classifiedAlgMulCoord, hsk]
      · simp only [classifiedCocycleCoord, classifiedAlgMulCoord]
        rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;> simp [hsk]
      · simp only [classifiedCocycleCoord, classifiedAlgMulCoord]
        rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, hi⟩ <;> simp [hsk]
      · simp only [classifiedCocycleCoord, classifiedAlgMulCoord]
        split_ifs <;> simp [hsk]
      · rfl
  map_add' x y := by
    apply LinearMap.BilinAlg.ext
    apply Prod.ext
    · ext j; fin_cases j <;> rfl
    · ext m; rfl
  map_smul' r x := by
    apply LinearMap.BilinAlg.ext
    apply Prod.ext
    · ext j; fin_cases j <;> rfl
    · ext m; rfl

end CentralExtBridge

end Papers.arxiv_2203_03416
