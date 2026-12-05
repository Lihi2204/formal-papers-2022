module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Towers, "Zinbiel algebras are
   nilpotent", arXiv:2202.12026, https://arxiv.org/abs/2202.12026, DOI:
   https://doi.org/10.1142/s0219498823501669. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Zinbiel.BaseChange
public import PaperLib.Algebra.NonAssociative.Zinbiel.Solvable
public import Mathlib.Algebra.Field.ZMod

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Minimal Ideals and Minimal Right Ideals of Zinbiel Algebras

Lean 4 formalization of Section 1 (introductory definitions and remarks) and Section 2 (Lemma 2.1,
Proposition 2.2, and Corollary 2.3) of David A. Towers, *Zinbiel algebras are nilpotent*
(`main.tex`, `arXiv:2202.12026v1`).

## Main declarations

- **One-indexed filtrations, word vanishing, scalar extension, and zero ideals
  (`Papers.arxiv_2202_12026`)**:
  - `leftPowerSeries`, `leftPowerSeries_def`, `leftPowerSeries_zero`, `leftPowerSeries_one`,
    `leftPowerSeries_succ`, `leftPowerSeries_antitone`, `leftPowerSeries_eq_leftPower`,
    `leftPowerSeries_eq_lowerPower`, `isTwoSidedIdealSubmodule_leftPowerSeries`,
    `isNilpotent_iff_exists_leftPowerSeries_eq_bot`.
  - `derivedPowerSeries`, `derivedPowerSeries_def`, `derivedPowerSeries_zero`,
    `derivedPowerSeries_one`, `derivedPowerSeries_succ`, `derivedPowerSeries_antitone`,
    `derivedPowerSeries_eq_derivedSeries`, `isSolvable_iff_exists_derivedPowerSeries_eq_bot`.
  - `magmaWord_eval_eq_zero_of_leftPowerSeries_eq_bot`,
    `exists_word_length_eval_eq_zero_of_isNilpotent`, `isSolvable_extension_iff`,
    `isNilpotent_extension_iff`.
  - `IsZeroIdeal`, `isZeroIdeal_def`, `isZeroIdeal_iff`, `isZeroIdeal_iff_forall_mul_eq_zero`.
- **Two-sided ideal generation from right ideals**:
  - `isTwoSidedIdeal_mul_top_of_isRightIdeal`, `leftMulTop_toSubmodule`.
- **Coincidence of minimal ideals and minimal right ideals**:
  - `minimalIdeal_eq_minimalRightIdeal_of_isSolvable`, `minimalIdeal_eq_minimalRightIdeal`.
- **Centrality and one-dimensionality of minimal ideals**:
  - `exists_isAtom_rightIdeal_le`, `exists_isAtom_ideal`, `mul_top_minimalIdeal_eq_bot`,
    `mul_minimalIdeal_top_eq_bot`, `finrank_minimalIdeal_eq_one`,
    `minimalIdeal_central_and_finrank_eq_one`, `isZeroIdeal_of_isAtom`.
- **Intended-domain non-vacuity witnesses on `TruncatedDividedPowerZinbiel F 3`**:
  - `lastBasisIdeal`, `isTwoSidedIdealSubmodule_lastBasis`, `lastBasisIdeal_toSubmodule`,
    `isAtom_lastBasisIdeal`, `isAtom_lastBasisIdeal_toRightIdeal`,
    `truncatedDividedPower_three_witness`, `truncatedDividedPower_three_zmod_two_witness`.

## Source correspondence

- `main.tex` (`arXiv:2202.12026v1`):
  - **Section 1 (`lines 35–48`)**:
    - Field-extension descent remark (`line 41`):
      `Papers.arxiv_2202_12026.isSolvable_extension_iff`,
      `Papers.arxiv_2202_12026.isNilpotent_extension_iff`.
    - One-indexed left-power and derived series (`lines 45–47`):
      `Papers.arxiv_2202_12026.leftPowerSeries`,
      `Papers.arxiv_2202_12026.leftPowerSeries_eq_leftPower`,
      `Papers.arxiv_2202_12026.leftPowerSeries_eq_lowerPower`,
      `Papers.arxiv_2202_12026.isNilpotent_iff_exists_leftPowerSeries_eq_bot`,
      `Papers.arxiv_2202_12026.derivedPowerSeries`,
      `Papers.arxiv_2202_12026.derivedPowerSeries_eq_derivedSeries`,
      `Papers.arxiv_2202_12026.isSolvable_iff_exists_derivedPowerSeries_eq_bot`.
    - Nilpotent word vanishing (`line 47`):
      `Papers.arxiv_2202_12026.magmaWord_eval_eq_zero_of_leftPowerSeries_eq_bot`,
      `Papers.arxiv_2202_12026.exists_word_length_eval_eq_zero_of_isNilpotent`.
    - Zero ideals (`line 47`): `Papers.arxiv_2202_12026.IsZeroIdeal`.
  - **Section 2 (`lines 50–80`)**:
    - Lemma 2.1 (, `lines 51–54`):
      `Papers.arxiv_2202_12026.isTwoSidedIdeal_mul_top_of_isRightIdeal`,
      `Papers.arxiv_2202_12026.leftMulTop_toSubmodule`.
    - Proposition 2.2 (, `lines 56–72`):
      `Papers.arxiv_2202_12026.minimalIdeal_eq_minimalRightIdeal_of_isSolvable`,
      `Papers.arxiv_2202_12026.minimalIdeal_eq_minimalRightIdeal`.
    - Corollary 2.3 (, `lines 74–80`):
      `Papers.arxiv_2202_12026.exists_isAtom_rightIdeal_le`,
      `Papers.arxiv_2202_12026.exists_isAtom_ideal`,
      `Papers.arxiv_2202_12026.mul_top_minimalIdeal_eq_bot`,
      `Papers.arxiv_2202_12026.mul_minimalIdeal_top_eq_bot`,
      `Papers.arxiv_2202_12026.finrank_minimalIdeal_eq_one`,
      `Papers.arxiv_2202_12026.minimalIdeal_central_and_finrank_eq_one`,
      `Papers.arxiv_2202_12026.isZeroIdeal_of_isAtom`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_12026

open Zinbiel

/-! ### 1. Zero ideals and left-ideal generation -/

section ZeroIdeal
variable {R Z : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring Z] [Module R Z]

/-- A two-sided ideal `A` of a non-associative `R`-algebra `Z` is a zero ideal if `A * A = ⊥`. -/
def IsZeroIdeal (A : ZinbielIdeal R Z) : Prop :=
  NonAssocAlgebra.mulSubmodule R A.toSubmodule A.toSubmodule = ⊥

theorem isZeroIdeal_def (A : ZinbielIdeal R Z) :
    IsZeroIdeal A = (NonAssocAlgebra.mulSubmodule R A.toSubmodule A.toSubmodule = ⊥) :=
  rfl

@[simp, grind =] theorem isZeroIdeal_iff (A : ZinbielIdeal R Z) :
    IsZeroIdeal A ↔ NonAssocAlgebra.mulSubmodule R A.toSubmodule A.toSubmodule = ⊥ :=
  Iff.rfl

/-- An ideal `A` is a zero ideal if and only if every product of two elements in `A` is `0`. -/
theorem isZeroIdeal_iff_forall_mul_eq_zero (A : ZinbielIdeal R Z) :
    IsZeroIdeal A ↔ ∀ x ∈ A, ∀ y ∈ A, x * y = 0 := by
  rw [isZeroIdeal_iff, eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
  simp only [Submodule.mem_bot]
  rfl

end ZeroIdeal

section LeftMulTop
variable {R Z : Type*} [CommRing R] [ZinbielRing Z] [Module R Z] [IsScalarTower R Z Z]
  [SMulCommClass R Z Z]

/-- The underlying submodule of the two-sided ideal `B.leftMulTop` generated on the left by a
right ideal `B` equals `NonAssocAlgebra.mulSubmodule R ⊤ B.toSubmodule`. -/
theorem leftMulTop_toSubmodule (B : ZinbielRightIdeal R Z) :
    (B.leftMulTop : ZinbielIdeal R Z).toSubmodule =
      NonAssocAlgebra.mulSubmodule R ⊤ B.toSubmodule :=
  B.toSubmodule_leftMulTop

end LeftMulTop

/-! ### 2. One-indexed power/derived series, word vanishing, and scalar extension -/

section OneIndexedSeries
variable (R Z : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring Z] [Module R Z]

/-- One-indexed left-power series `Z^1 = Z`, `Z^{k+1} = [Z, Z^k]` (with `0 ↦ ⊤`). -/
def leftPowerSeries : ℕ → Submodule R Z
  | 0 => ⊤
  | 1 => ⊤
  | k + 2 => NonAssocAlgebra.mulSubmodule R ⊤ (leftPowerSeries (k + 1))

theorem leftPowerSeries_def :
    leftPowerSeries R Z =
      Nat.rec ⊤ (fun n ih ↦ if n = 0 then ⊤ else NonAssocAlgebra.mulSubmodule R ⊤ ih) := by
  ext1 k
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases k with _ | k
    · rfl
    · change NonAssocAlgebra.mulSubmodule R ⊤ (leftPowerSeries R Z (k + 1)) =
        if k + 1 = 0 then ⊤ else NonAssocAlgebra.mulSubmodule R ⊤ _
      simp [ih]

@[simp, grind =] theorem leftPowerSeries_zero : leftPowerSeries R Z 0 = ⊤ := rfl

@[simp, grind =] theorem leftPowerSeries_one : leftPowerSeries R Z 1 = ⊤ := rfl

@[simp, grind =] theorem leftPowerSeries_succ {k : ℕ} (hk : 1 ≤ k) :
    leftPowerSeries R Z (k + 1) =
      NonAssocAlgebra.mulSubmodule R ⊤ (leftPowerSeries R Z k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- One-indexed derived series `Z^{(1)} = Z`, `Z^{(k+1)} = [Z^{(k)}, Z^{(k)}]`
(with `0 ↦ ⊤`). -/
def derivedPowerSeries : ℕ → Submodule R Z
  | 0 => ⊤
  | 1 => ⊤
  | k + 2 =>
    NonAssocAlgebra.mulSubmodule R (derivedPowerSeries (k + 1)) (derivedPowerSeries (k + 1))

theorem derivedPowerSeries_def :
    derivedPowerSeries R Z =
      Nat.rec ⊤ (fun n ih ↦ if n = 0 then ⊤ else NonAssocAlgebra.mulSubmodule R ih ih) := by
  ext1 k
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases k with _ | k
    · rfl
    · change NonAssocAlgebra.mulSubmodule R (derivedPowerSeries R Z (k + 1))
          (derivedPowerSeries R Z (k + 1)) =
        if k + 1 = 0 then ⊤ else NonAssocAlgebra.mulSubmodule R _ _
      simp [ih]

@[simp, grind =] theorem derivedPowerSeries_zero : derivedPowerSeries R Z 0 = ⊤ := rfl

@[simp, grind =] theorem derivedPowerSeries_one : derivedPowerSeries R Z 1 = ⊤ := rfl

@[simp, grind =] theorem derivedPowerSeries_succ {k : ℕ} (hk : 1 ≤ k) :
    derivedPowerSeries R Z (k + 1) =
      NonAssocAlgebra.mulSubmodule R (derivedPowerSeries R Z k) (derivedPowerSeries R Z k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- For `k ≥ 1`, `leftPowerSeries R Z k` equals `leftPower R Z (k - 1)`. -/
theorem leftPowerSeries_eq_leftPower {k : ℕ} (hk : 1 ≤ k) :
    leftPowerSeries R Z k = leftPower R Z (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  rw [Nat.add_sub_cancel]
  induction m with
  | zero => rw [zero_add, leftPowerSeries_one, leftPower_zero]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, leftPowerSeries_succ R Z (by omega),
      leftPower_succ, ih]

/-- For `k ≥ 1`, `derivedPowerSeries R Z k` equals `NonAssocAlgebra.derivedSeries R Z (k - 1)`. -/
theorem derivedPowerSeries_eq_derivedSeries {k : ℕ} (hk : 1 ≤ k) :
    derivedPowerSeries R Z k = NonAssocAlgebra.derivedSeries R Z (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  rw [Nat.add_sub_cancel]
  induction m with
  | zero => rw [zero_add, derivedPowerSeries_one, NonAssocAlgebra.derivedSeries_zero]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, derivedPowerSeries_succ R Z (by omega),
      NonAssocAlgebra.derivedSeries_succ, ih]

/-- The one-indexed left-power series is antitone. -/
theorem leftPowerSeries_antitone : Antitone (leftPowerSeries R Z) := by
  intro m n hmn
  rcases m with _ | m
  · rw [leftPowerSeries_zero]
    exact le_top
  · have hn : 1 ≤ n := by omega
    rw [leftPowerSeries_eq_leftPower R Z (k := m + 1) (by omega),
      leftPowerSeries_eq_leftPower R Z (k := n) hn]
    exact leftPower_antitone R Z (by omega)

/-- The one-indexed derived series is antitone. -/
theorem derivedPowerSeries_antitone : Antitone (derivedPowerSeries R Z) := by
  intro m n hmn
  rcases m with _ | m
  · rw [derivedPowerSeries_zero]
    exact le_top
  · have hn : 1 ≤ n := by omega
    rw [derivedPowerSeries_eq_derivedSeries R Z (k := m + 1) (by omega),
      derivedPowerSeries_eq_derivedSeries R Z (k := n) hn]
    exact derivedSeries_antitone R Z (by omega)

/-- A non-associative `R`-algebra is solvable if and only if `derivedPowerSeries R Z n = ⊥`
for some `n ≥ 1`. -/
theorem isSolvable_iff_exists_derivedPowerSeries_eq_bot :
    NonAssocAlgebra.IsSolvable R Z ↔ ∃ n ≥ 1, derivedPowerSeries R Z n = ⊥ := by
  rw [NonAssocAlgebra.isSolvable_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m + 1, by omega, ?_⟩, fun ⟨n, hn, hbot⟩ ↦ ⟨n - 1, ?_⟩⟩
  · rwa [derivedPowerSeries_eq_derivedSeries R Z (by omega), Nat.add_sub_cancel]
  · rwa [← derivedPowerSeries_eq_derivedSeries R Z hn]

end OneIndexedSeries

section ZinbielSeriesBridge
variable (R Z : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring Z] [IsZinbiel Z]
  [Module R Z] [IsScalarTower R Z Z]

/-- In a Zinbiel `R`-algebra, `leftPowerSeries R Z k = NonAssocAlgebra.lowerPower R Z k` for all
`k ≥ 1`. -/
theorem leftPowerSeries_eq_lowerPower {k : ℕ} (hk : 1 ≤ k) :
    leftPowerSeries R Z k = NonAssocAlgebra.lowerPower R Z k := by
  rw [leftPowerSeries_eq_leftPower R Z hk, leftPower_eq_lowerPower R Z (k - 1),
    Nat.sub_add_cancel hk]

/-- For every `k : ℕ`, `leftPowerSeries R Z k` is a two-sided ideal submodule of `Z`. -/
theorem isTwoSidedIdealSubmodule_leftPowerSeries (k : ℕ) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R (leftPowerSeries R Z k) := by
  rcases k with _ | k
  · rw [leftPowerSeries_zero]
    exact NonAssocAlgebra.isTwoSidedIdealSubmodule_top R
  · rw [leftPowerSeries_eq_leftPower R Z (Nat.succ_pos k)]
    exact isTwoSidedIdealSubmodule_leftPower R Z k

/-- A Zinbiel `R`-algebra is nilpotent if and only if `leftPowerSeries R Z n = ⊥` for some
`n ≥ 1`. -/
theorem isNilpotent_iff_exists_leftPowerSeries_eq_bot :
    NonAssocAlgebra.IsNilpotent R Z ↔ ∃ n ≥ 1, leftPowerSeries R Z n = ⊥ := by
  rw [isNilpotent_iff_exists_leftPower_eq_bot]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨m + 1, by omega, ?_⟩, fun ⟨n, hn, hbot⟩ ↦ ⟨n - 1, ?_⟩⟩
  · rwa [leftPowerSeries_eq_leftPower R Z (by omega), Nat.add_sub_cancel]
  · rwa [← leftPowerSeries_eq_leftPower R Z hn]

end ZinbielSeriesBridge

section WordVanishing
variable {R Z : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring Z] [IsZinbiel Z]
  [Module R Z] [IsScalarTower R Z Z]

/-- In a Zinbiel `R`-algebra satisfying `leftPowerSeries R Z n = ⊥` (`n ≥ 1`), every
parenthesized magma word of length at least `n` evaluates to `0`. -/
theorem magmaWord_eval_eq_zero_of_leftPowerSeries_eq_bot {n : ℕ} (hn : 1 ≤ n)
    (hbot : leftPowerSeries R Z n = ⊥) (w : MagmaWord Z) (hw : n ≤ w.length) :
    w.eval = 0 := by
  rw [leftPowerSeries_eq_lowerPower R Z hn] at hbot
  exact eval_eq_zero_of_lowerPower_eq_bot R hn hbot w hw

/-- In a nilpotent Zinbiel `R`-algebra, there exists `n ≥ 1` such that every parenthesized magma
word of length at least `n` evaluates to `0`. -/
theorem exists_word_length_eval_eq_zero_of_isNilpotent (h : NonAssocAlgebra.IsNilpotent R Z) :
    ∃ n ≥ 1, ∀ w : MagmaWord Z, n ≤ w.length → w.eval = 0 := by
  obtain ⟨n, hn, hbot⟩ := (isNilpotent_iff_exists_leftPowerSeries_eq_bot R Z).mp h
  exact ⟨n, hn, fun w hw ↦ magmaWord_eval_eq_zero_of_leftPowerSeries_eq_bot hn hbot w hw⟩

end WordVanishing

section BaseChangeDescent
variable {F Ω Z : Type*} [Field F] [Field Ω] [Algebra F Ω] [ZinbielRing Z] [Module F Z]
  [IsScalarTower F Z Z] [SMulCommClass F Z Z]

/-- Solvability of a Zinbiel `F`-algebra is invariant under field extension `F →+* Ω`. -/
theorem isSolvable_extension_iff :
    NonAssocAlgebra.IsSolvable Ω (BaseChange Ω F Z) ↔ NonAssocAlgebra.IsSolvable F Z :=
  isSolvable_baseChange_iff Ω

/-- Nilpotency of a Zinbiel `F`-algebra is invariant under field extension `F →+* Ω`. -/
theorem isNilpotent_extension_iff :
    NonAssocAlgebra.IsNilpotent Ω (BaseChange Ω F Z) ↔ NonAssocAlgebra.IsNilpotent F Z :=
  isNilpotent_baseChange_iff Ω

end BaseChangeDescent

/-! ### 3. Two-sided ideal generation and minimal ideals vs. minimal right ideals -/

section RightIdealLeftMul
variable {R Z : Type*} [CommRing R] [ZinbielRing Z] [Module R Z] [IsScalarTower R Z Z]
  [SMulCommClass R Z Z]

/-- For every right ideal `B` of a Zinbiel `R`-algebra `Z`, `[Z, B]` is a two-sided ideal of `Z`. -/
theorem isTwoSidedIdeal_mul_top_of_isRightIdeal {B : Submodule R Z}
    (hB : NonAssocAlgebra.IsRightIdealSubmodule R B) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R (NonAssocAlgebra.mulSubmodule R ⊤ B) :=
  isTwoSidedIdealSubmodule_mulSubmodule_top_of_rightIdeal hB

end RightIdealLeftMul

section MulSubmoduleBotHelpers
variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

private lemma mulSubmodule_bot_left (I : Submodule R A) :
    NonAssocAlgebra.mulSubmodule R ⊥ I = ⊥ :=
  eq_bot_iff.mpr (NonAssocAlgebra.mulSubmodule_le_iff.mpr fun x hx _ _ ↦ by
    rw [(Submodule.mem_bot R).mp hx, zero_mul]
    exact Submodule.zero_mem _)

private lemma mulSubmodule_bot_right (I : Submodule R A) :
    NonAssocAlgebra.mulSubmodule R I ⊥ = ⊥ :=
  eq_bot_iff.mpr (NonAssocAlgebra.mulSubmodule_le_iff.mpr fun _ _ y hy ↦ by
    rw [(Submodule.mem_bot R).mp hy, mul_zero]
    exact Submodule.zero_mem _)

end MulSubmoduleBotHelpers

section SolvableMinimalRightHelpers
variable {F Z : Type*} [Field F] [ZinbielRing Z] [Module F Z] [IsScalarTower F Z Z]

private lemma isTwoSidedIdealSubmodule_derivedOne :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule F (NonAssocAlgebra.derivedSeries F Z 1) := by
  have hEq : NonAssocAlgebra.derivedSeries F Z 1 = leftPower F Z 1 := by
    rw [NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.derivedSeries_zero,
      leftPower_succ, leftPower_zero]
  rw [hEq]
  exact isTwoSidedIdealSubmodule_leftPower F Z 1

private lemma eq_bot_of_le_mulSubmodule_derivedOne_right
    (hsolv : NonAssocAlgebra.IsSolvable F Z) {S : Submodule F Z}
    (hS : S ≤ NonAssocAlgebra.mulSubmodule F S (NonAssocAlgebra.derivedSeries F Z 1)) :
    S = ⊥ := by
  have hstep : ∀ m : ℕ, 1 ≤ m →
      S ≤ NonAssocAlgebra.mulSubmodule F S (NonAssocAlgebra.derivedSeries F Z m) := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    clear hm
    induction k with
    | zero => simpa using hS
    | succ k ih =>
      calc S
          ≤ NonAssocAlgebra.mulSubmodule F S (NonAssocAlgebra.derivedSeries F Z (k + 1)) := ih
        _ ≤ NonAssocAlgebra.mulSubmodule F
              (NonAssocAlgebra.mulSubmodule F S (NonAssocAlgebra.derivedSeries F Z (k + 1)))
              (NonAssocAlgebra.derivedSeries F Z (k + 1)) :=
            NonAssocAlgebra.mulSubmodule_mono ih le_rfl
        _ ≤ NonAssocAlgebra.mulSubmodule F S
              (NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.derivedSeries F Z (k + 1))
                  (NonAssocAlgebra.derivedSeries F Z (k + 1)) ⊔
                NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.derivedSeries F Z (k + 1))
                  (NonAssocAlgebra.derivedSeries F Z (k + 1))) :=
            mulSubmodule_assoc_le S _ _
        _ = NonAssocAlgebra.mulSubmodule F S (NonAssocAlgebra.derivedSeries F Z (k + 2)) := by
            rw [sup_idem, ← NonAssocAlgebra.derivedSeries_succ]
  rw [NonAssocAlgebra.isSolvable_iff] at hsolv
  obtain ⟨M, hM⟩ := hsolv
  have hM1 : NonAssocAlgebra.derivedSeries F Z (M + 1) = ⊥ :=
    le_bot_iff.mp (hM ▸ derivedSeries_antitone F Z (Nat.le_succ M))
  exact eq_bot_iff.mpr ((hstep (M + 1) (by omega)).trans (by rw [hM1, mulSubmodule_bot_right]))

private lemma mulSubmodule_minimalRightIdeal_top_eq_bot_of_isSolvable
    (hsolv : NonAssocAlgebra.IsSolvable F Z) {B : ZinbielRightIdeal F Z} (hB : IsAtom B) :
    NonAssocAlgebra.mulSubmodule F B.toSubmodule ⊤ = ⊥ := by
  have hBne : B.toSubmodule ≠ ⊥ := (ZinbielRightIdeal.isAtom_iff_toSubmodule.mp hB).1
  let BZ : ZinbielRightIdeal F Z :=
    ZinbielRightIdeal.ofIsRightIdealSubmodule
      (isRightIdealSubmodule_mulSubmodule_of_twoSided (B := B.toSubmodule)
        (NonAssocAlgebra.isTwoSidedIdealSubmodule_top F))
  have hBZ_le : BZ ≤ B := by
    change BZ.toSubmodule ≤ B.toSubmodule
    rw [ZinbielRightIdeal.toSubmodule_ofIsRightIdealSubmodule, NonAssocAlgebra.mulSubmodule_le_iff]
    exact fun b hb a _ ↦ B.mul_mem_right hb a
  rcases hBZ_le.eq_or_lt with hBZ_eq | hBZ_lt
  · have hB_eq : NonAssocAlgebra.mulSubmodule F B.toSubmodule ⊤ = B.toSubmodule := by
      have hsub : BZ.toSubmodule = B.toSubmodule := congrArg ZinbielRightIdeal.toSubmodule hBZ_eq
      rwa [ZinbielRightIdeal.toSubmodule_ofIsRightIdealSubmodule] at hsub
    have hB_le : B.toSubmodule ≤
        NonAssocAlgebra.mulSubmodule F B.toSubmodule (NonAssocAlgebra.derivedSeries F Z 1) := by
      calc B.toSubmodule
          = NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.mulSubmodule F B.toSubmodule ⊤) ⊤ := by
            rw [hB_eq, hB_eq]
        _ ≤ NonAssocAlgebra.mulSubmodule F B.toSubmodule
              (NonAssocAlgebra.mulSubmodule F ⊤ ⊤ ⊔ NonAssocAlgebra.mulSubmodule F ⊤ ⊤) :=
            mulSubmodule_assoc_le B.toSubmodule ⊤ ⊤
        _ = NonAssocAlgebra.mulSubmodule F B.toSubmodule (NonAssocAlgebra.derivedSeries F Z 1) := by
            rw [sup_idem, NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.derivedSeries_zero]
    exact absurd (eq_bot_of_le_mulSubmodule_derivedOne_right hsolv hB_le) hBne
  · have h := (ZinbielRightIdeal.isAtom_iff_toSubmodule.mp hB).2 BZ hBZ_lt
    rwa [ZinbielRightIdeal.toSubmodule_ofIsRightIdealSubmodule] at h

end SolvableMinimalRightHelpers

section SolvableMinimalLeftHelpers
variable {F Z : Type*} [Field F] [ZinbielRing Z] [Module F Z] [SMulCommClass F Z Z]

private lemma eq_bot_of_le_mulSubmodule_derivedOne_left
    (hsolv : NonAssocAlgebra.IsSolvable F Z) {S : Submodule F Z}
    (hSZ : NonAssocAlgebra.mulSubmodule F S ⊤ = ⊥)
    (hS : S ≤ NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.derivedSeries F Z 1) S) :
    S = ⊥ := by
  have hmul_zero : ∀ s ∈ S, ∀ y : Z, s * y = 0 := fun s hs y ↦
    (Submodule.mem_bot F).mp (hSZ ▸ NonAssocAlgebra.mul_mem_mulSubmodule hs Submodule.mem_top)
  have hstep : ∀ m : ℕ, 1 ≤ m →
      S ≤ NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.derivedSeries F Z m) S := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    clear hm
    induction k with
    | zero => simpa using hS
    | succ k ih =>
      refine ih.trans (le_trans (NonAssocAlgebra.mulSubmodule_mono le_rfl ih) ?_)
      rw [NonAssocAlgebra.mulSubmodule_le_iff]
      intro x hx v hv
      have hcomap : NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.derivedSeries F Z (k + 1)) S ≤
          (NonAssocAlgebra.mulSubmodule F
            (NonAssocAlgebra.derivedSeries F Z (k + 2)) S).comap (LinearMap.mulLeft F x) := by
        rw [NonAssocAlgebra.mulSubmodule_le_iff]
        intro y hy s hs
        change x * (y * s) ∈
          NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.derivedSeries F Z (k + 2)) S
        have hzy : x * (y * s) = (x * y) * s := by
          have hz := IsZinbiel.mul_zinbiel x y s
          rw [hmul_zero s hs y, mul_zero, add_zero] at hz
          exact hz.symm
        rw [hzy, show k + 2 = (k + 1) + 1 from rfl, NonAssocAlgebra.derivedSeries_succ]
        exact NonAssocAlgebra.mul_mem_mulSubmodule
          (NonAssocAlgebra.mul_mem_mulSubmodule hx hy) hs
      exact hcomap hv
  rw [NonAssocAlgebra.isSolvable_iff] at hsolv
  obtain ⟨M, hM⟩ := hsolv
  have hM1 : NonAssocAlgebra.derivedSeries F Z (M + 1) = ⊥ :=
    le_bot_iff.mp (hM ▸ derivedSeries_antitone F Z (Nat.le_succ M))
  exact eq_bot_iff.mpr ((hstep (M + 1) (by omega)).trans (by rw [hM1, mulSubmodule_bot_left]))

end SolvableMinimalLeftHelpers

section IdealAtomHelper
variable {F Z : Type*} [Field F] [ZinbielRing Z] [Module F Z]

private lemma eq_of_isAtom_ideal_of_sub_le {A : ZinbielIdeal F Z} (hA : IsAtom A)
    {I : ZinbielIdeal F Z} (hI_ne : I.toSubmodule ≠ ⊥) (hIA : I ≤ A) :
    A.toSubmodule = I.toSubmodule := by
  rcases hIA.eq_or_lt with rfl | hlt
  · rfl
  · exact absurd ((ZinbielIdeal.isAtom_iff_toSubmodule.mp hA).2 I hlt) hI_ne

end IdealAtomHelper

section MinimalIdealEqMinimalRightIdeal
variable {F Z : Type*} [Field F] [ZinbielRing Z] [Module F Z] [IsScalarTower F Z Z]
  [SMulCommClass F Z Z]

private lemma mulSubmodule_derivedOne_minimalRightIdeal_eq_bot_of_isSolvable
    (hsolv : NonAssocAlgebra.IsSolvable F Z) {A : ZinbielIdeal F Z} (hA : IsAtom A)
    {B : ZinbielRightIdeal F Z} (hB : IsAtom B) (hBA : B.toSubmodule ≤ A.toSubmodule) :
    NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.derivedSeries F Z 1) B.toSubmodule = ⊥ := by
  have hBne : B.toSubmodule ≠ ⊥ := (ZinbielRightIdeal.isAtom_iff_toSubmodule.mp hB).1
  have hBZ_bot := mulSubmodule_minimalRightIdeal_top_eq_bot_of_isSolvable hsolv hB
  have hB_mul_zero : ∀ b ∈ B.toSubmodule, ∀ y : Z, b * y = 0 := fun b hb y ↦
    (Submodule.mem_bot F).mp (hBZ_bot ▸ NonAssocAlgebra.mul_mem_mulSubmodule hb Submodule.mem_top)
  have hD1_two := isTwoSidedIdealSubmodule_derivedOne (F := F) (Z := Z)
  have hD1B_two : NonAssocAlgebra.IsTwoSidedIdealSubmodule F
      (NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.derivedSeries F Z 1) B.toSubmodule) := by
    refine ⟨?_, ?_⟩
    · rw [NonAssocAlgebra.isLeftIdealSubmodule_iff]
      intro x v hv
      have hcomap : NonAssocAlgebra.mulSubmodule F
          (NonAssocAlgebra.derivedSeries F Z 1) B.toSubmodule ≤
          (NonAssocAlgebra.mulSubmodule F
            (NonAssocAlgebra.derivedSeries F Z 1) B.toSubmodule).comap
            (LinearMap.mulLeft F x) := by
        rw [NonAssocAlgebra.mulSubmodule_le_iff]
        intro u hu b hb
        change x * (u * b) ∈
          NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.derivedSeries F Z 1) B.toSubmodule
        have hxu : x * (u * b) = (x * u) * b := by
          have hz := IsZinbiel.mul_zinbiel x u b
          rw [hB_mul_zero b hb u, mul_zero, add_zero] at hz
          exact hz.symm
        rw [hxu]
        exact NonAssocAlgebra.mul_mem_mulSubmodule (hD1_two.1 x u hu) hb
      exact hcomap hv
    · rw [NonAssocAlgebra.isRightIdealSubmodule_iff]
      intro v hv a
      have hle : NonAssocAlgebra.mulSubmodule F
          (NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.derivedSeries F Z 1) B.toSubmodule) ⊤ ≤
          NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.derivedSeries F Z 1) B.toSubmodule := by
        rw [mulSubmodule_right_comm]
        exact NonAssocAlgebra.mulSubmodule_mono
          (NonAssocAlgebra.mulSubmodule_le_iff.mpr fun u hu y _ ↦ hD1_two.2 u hu y) le_rfl
      exact hle (NonAssocAlgebra.mul_mem_mulSubmodule hv Submodule.mem_top)
  let D1B : ZinbielIdeal F Z := ZinbielIdeal.ofIsTwoSidedIdealSubmodule hD1B_two
  have hD1B_le : D1B ≤ A := by
    change D1B.toSubmodule ≤ A.toSubmodule
    rw [ZinbielIdeal.toSubmodule_ofIsTwoSidedIdealSubmodule, NonAssocAlgebra.mulSubmodule_le_iff]
    exact fun u _ b hb ↦ A.mul_mem_left u (hBA hb)
  rcases hD1B_le.eq_or_lt with hD1B_eq | hD1B_lt
  · have hB_le : B.toSubmodule ≤
        NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.derivedSeries F Z 1) B.toSubmodule := by
      have hsub : D1B.toSubmodule = A.toSubmodule := congrArg ZinbielIdeal.toSubmodule hD1B_eq
      rw [ZinbielIdeal.toSubmodule_ofIsTwoSidedIdealSubmodule] at hsub
      exact hBA.trans hsub.symm.le
    exact absurd (eq_bot_of_le_mulSubmodule_derivedOne_left hsolv hBZ_bot hB_le) hBne
  · have h := (ZinbielIdeal.isAtom_iff_toSubmodule.mp hA).2 D1B hD1B_lt
    rwa [ZinbielIdeal.toSubmodule_ofIsTwoSidedIdealSubmodule] at h

/-- In a solvable Zinbiel `F`-algebra, every minimal two-sided ideal `A` containing a minimal
right ideal `B` coincides with `B`. -/
theorem minimalIdeal_eq_minimalRightIdeal_of_isSolvable
    (hsolv : NonAssocAlgebra.IsSolvable F Z) {A : ZinbielIdeal F Z} (hA : IsAtom A)
    {B : ZinbielRightIdeal F Z} (hB : IsAtom B) (hBA : B.toSubmodule ≤ A.toSubmodule) :
    A.toSubmodule = B.toSubmodule := by
  have hBne : B.toSubmodule ≠ ⊥ := (ZinbielRightIdeal.isAtom_iff_toSubmodule.mp hB).1
  have hTopB_le : B.leftMulTop ≤ A := by
    change B.leftMulTop.toSubmodule ≤ A.toSubmodule
    rw [ZinbielRightIdeal.toSubmodule_leftMulTop, NonAssocAlgebra.mulSubmodule_le_iff]
    exact fun a _ b hb ↦ A.mul_mem_left a (hBA hb)
  rcases hTopB_le.eq_or_lt with hEq | hLt
  · have hTopB_eq : NonAssocAlgebra.mulSubmodule F ⊤ B.toSubmodule = A.toSubmodule := by
      rw [← ZinbielRightIdeal.toSubmodule_leftMulTop, hEq]
    have hBZ_bot := mulSubmodule_minimalRightIdeal_top_eq_bot_of_isSolvable hsolv hB
    have hB_mul_zero : ∀ b ∈ B.toSubmodule, ∀ y : Z, b * y = 0 := fun b hb y ↦
      (Submodule.mem_bot F).mp (hBZ_bot ▸ NonAssocAlgebra.mul_mem_mulSubmodule hb Submodule.mem_top)
    have hD1B_bot := mulSubmodule_derivedOne_minimalRightIdeal_eq_bot_of_isSolvable hsolv hA hB hBA
    have hZA_bot : NonAssocAlgebra.mulSubmodule F ⊤ A.toSubmodule = ⊥ := by
      rw [← hTopB_eq, eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
      intro x _ v hv
      have hcomap : NonAssocAlgebra.mulSubmodule F ⊤ B.toSubmodule ≤
          (⊥ : Submodule F Z).comap (LinearMap.mulLeft F x) := by
        rw [NonAssocAlgebra.mulSubmodule_le_iff]
        intro y _ b hb
        change x * (y * b) ∈ (⊥ : Submodule F Z)
        rw [Submodule.mem_bot]
        have hxy : (x * y) * b = 0 := (Submodule.mem_bot F).mp <| hD1B_bot ▸
          NonAssocAlgebra.mul_mem_mulSubmodule
            (by rw [NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.derivedSeries_zero]
                exact NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top Submodule.mem_top) hb
        have hz := IsZinbiel.mul_zinbiel x y b
        rw [hB_mul_zero b hb y, mul_zero, add_zero, hxy] at hz
        exact hz.symm
      exact hcomap hv
    have hB_two : NonAssocAlgebra.IsTwoSidedIdealSubmodule F B.toSubmodule := by
      refine ⟨?_, B.isRightIdealSubmodule⟩
      intro a b hb
      have h0 : a * b = 0 := (Submodule.mem_bot F).mp
        (hZA_bot ▸ NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top (hBA hb))
      rw [h0]
      exact B.toSubmodule.zero_mem
    exact eq_of_isAtom_ideal_of_sub_le hA hBne
      (show ZinbielIdeal.ofIsTwoSidedIdealSubmodule hB_two ≤ A from hBA)
  · have hTopB_bot : NonAssocAlgebra.mulSubmodule F ⊤ B.toSubmodule = ⊥ := by
      rw [← ZinbielRightIdeal.toSubmodule_leftMulTop]
      exact (ZinbielIdeal.isAtom_iff_toSubmodule.mp hA).2 B.leftMulTop hLt
    have hB_two : NonAssocAlgebra.IsTwoSidedIdealSubmodule F B.toSubmodule := by
      refine ⟨?_, B.isRightIdealSubmodule⟩
      intro a b hb
      have h0 : a * b = 0 := (Submodule.mem_bot F).mp
        (hTopB_bot ▸ NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top hb)
      rw [h0]
      exact B.toSubmodule.zero_mem
    exact eq_of_isAtom_ideal_of_sub_le hA hBne
      (show ZinbielIdeal.ofIsTwoSidedIdealSubmodule hB_two ≤ A from hBA)

/-- In a finite-dimensional Zinbiel algebra over an arbitrary field `F`, every minimal two-sided
ideal `A` containing a minimal right ideal `B` coincides with `B`. -/
theorem minimalIdeal_eq_minimalRightIdeal [FiniteDimensional F Z]
    {A : ZinbielIdeal F Z} (hA : IsAtom A) {B : ZinbielRightIdeal F Z} (hB : IsAtom B)
    (hBA : B.toSubmodule ≤ A.toSubmodule) : A.toSubmodule = B.toSubmodule :=
  minimalIdeal_eq_minimalRightIdeal_of_isSolvable
    (isSolvable_of_finiteDimensional (F := F) (Z := Z)) hA hB hBA

end MinimalIdealEqMinimalRightIdeal

/-! ### 4. Minimal ideals are central and one-dimensional -/

section MinimalExistence
variable {F Z : Type*} [Field F] [NonUnitalNonAssocRing Z] [Module F Z] [FiniteDimensional F Z]

private lemma exists_isAtom_le_of_embedding {α : Type*} [PartialOrder α] [OrderBot α]
    (f : α ↪o Submodule F Z) {c : α} (hc : c ≠ ⊥) :
    ∃ b : α, IsAtom b ∧ b ≤ c := by
  suffices h : ∀ n : ℕ, ∀ c : α, Module.finrank F (f c) = n → c ≠ ⊥ →
      ∃ b : α, IsAtom b ∧ b ≤ c from
    h (Module.finrank F (f c)) c rfl hc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c hfin hcne
    by_cases hAtom : IsAtom c
    · exact ⟨c, hAtom, le_rfl⟩
    · have hex : ∃ d : α, d < c ∧ d ≠ ⊥ := by
        by_contra hno
        push Not at hno
        exact hAtom ⟨hcne, hno⟩
      obtain ⟨d, hdc, hdne⟩ := hex
      have hflt : f d < f c := f.lt_iff_lt.mpr hdc
      have hdlt : Module.finrank F (f d) < n := by
        rw [← hfin]
        exact Submodule.finrank_lt_finrank_of_lt hflt
      obtain ⟨b, hbAtom, hbd⟩ := ih (Module.finrank F (f d)) hdlt d rfl hdne
      exact ⟨b, hbAtom, hbd.trans hdc.le⟩

/-- Every nonzero right ideal of a finite-dimensional algebra over a field contains a minimal right
ideal. -/
theorem exists_isAtom_rightIdeal_le {C : ZinbielRightIdeal F Z} (hC : C ≠ ⊥) :
    ∃ B : ZinbielRightIdeal F Z, IsAtom B ∧ B ≤ C :=
  exists_isAtom_le_of_embedding ZinbielRightIdeal.toSubmoduleOrderEmbedding hC

/-- Every nontrivial finite-dimensional algebra over a field admits a minimal two-sided ideal. -/
theorem exists_isAtom_ideal [Nontrivial Z] : ∃ A : ZinbielIdeal F Z, IsAtom A := by
  have htop : (⊤ : ZinbielIdeal F Z) ≠ ⊥ := by
    intro h
    have hsub : (⊤ : Submodule F Z) = ⊥ := congrArg ZinbielIdeal.toSubmodule h
    obtain ⟨x, hx⟩ := exists_ne (0 : Z)
    exact hx ((Submodule.mem_bot F).mp (hsub ▸ Submodule.mem_top))
  obtain ⟨A, hA, -⟩ := exists_isAtom_le_of_embedding ZinbielIdeal.toSubmoduleOrderEmbedding htop
  exact ⟨A, hA⟩

end MinimalExistence

section CentralityAndDimOne
variable {F Z : Type*} [Field F] [ZinbielRing Z] [Module F Z] [IsScalarTower F Z Z]
  [SMulCommClass F Z Z] [FiniteDimensional F Z]

/-- For every minimal two-sided ideal `A` of a finite-dimensional Zinbiel algebra over a field `F`,
`[A, Z] = 0`. -/
theorem mul_minimalIdeal_top_eq_bot {A : ZinbielIdeal F Z} (hA : IsAtom A) :
    NonAssocAlgebra.mulSubmodule F A.toSubmodule ⊤ = ⊥ := by
  let AZ : ZinbielRightIdeal F Z :=
    ZinbielRightIdeal.ofIsRightIdealSubmodule
      (isRightIdealSubmodule_mulSubmodule_of_twoSided (B := A.toSubmodule)
        (NonAssocAlgebra.isTwoSidedIdealSubmodule_top F))
  by_contra hne
  have hAZ_ne : AZ ≠ ⊥ := by
    intro hbot
    apply hne
    simpa [AZ] using congrArg ZinbielRightIdeal.toSubmodule hbot
  obtain ⟨B, hB, hBAZ⟩ := exists_isAtom_rightIdeal_le hAZ_ne
  have hAZ_le_A : AZ.toSubmodule ≤ A.toSubmodule := by
    rw [ZinbielRightIdeal.toSubmodule_ofIsRightIdealSubmodule, NonAssocAlgebra.mulSubmodule_le_iff]
    exact fun a ha z _ ↦ A.mul_mem_right ha z
  have hAB : A.toSubmodule = B.toSubmodule :=
    minimalIdeal_eq_minimalRightIdeal hA hB
      ((ZinbielRightIdeal.toSubmodule_le_toSubmodule.mpr hBAZ).trans hAZ_le_A)
  have hBA_le : A.toSubmodule ≤ NonAssocAlgebra.mulSubmodule F A.toSubmodule ⊤ := by
    conv_lhs => rw [hAB]
    exact (ZinbielRightIdeal.toSubmodule_le_toSubmodule.mpr hBAZ).trans_eq
      (ZinbielRightIdeal.toSubmodule_ofIsRightIdealSubmodule _)
  have hAZ_eq_A : NonAssocAlgebra.mulSubmodule F A.toSubmodule ⊤ = A.toSubmodule :=
    le_antisymm hAZ_le_A hBA_le
  have hA_le : A.toSubmodule ≤
      NonAssocAlgebra.mulSubmodule F A.toSubmodule (NonAssocAlgebra.derivedSeries F Z 1) := by
    calc A.toSubmodule
        = NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.mulSubmodule F A.toSubmodule ⊤) ⊤ := by
          rw [hAZ_eq_A, hAZ_eq_A]
      _ ≤ NonAssocAlgebra.mulSubmodule F A.toSubmodule
            (NonAssocAlgebra.mulSubmodule F ⊤ ⊤ ⊔ NonAssocAlgebra.mulSubmodule F ⊤ ⊤) :=
          mulSubmodule_assoc_le A.toSubmodule ⊤ ⊤
      _ = NonAssocAlgebra.mulSubmodule F A.toSubmodule (NonAssocAlgebra.derivedSeries F Z 1) := by
          rw [sup_idem, NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.derivedSeries_zero]
  have hAbot := eq_bot_of_le_mulSubmodule_derivedOne_right
    (isSolvable_of_finiteDimensional (F := F) (Z := Z)) hA_le
  exact (ZinbielIdeal.isAtom_iff_toSubmodule.mp hA).1 hAbot

/-- For every minimal two-sided ideal `A` of a finite-dimensional Zinbiel algebra over a field `F`,
`[Z, A] = 0`. -/
theorem mul_top_minimalIdeal_eq_bot {A : ZinbielIdeal F Z} (hA : IsAtom A) :
    NonAssocAlgebra.mulSubmodule F ⊤ A.toSubmodule = ⊥ := by
  have hle : A.toRightIdeal.leftMulTop ≤ A := by
    change A.toRightIdeal.leftMulTop.toSubmodule ≤ A.toSubmodule
    rw [ZinbielRightIdeal.toSubmodule_leftMulTop, NonAssocAlgebra.mulSubmodule_le_iff]
    exact fun x _ a ha ↦ A.mul_mem_left x ha
  rcases hle.eq_or_lt with hEq | hLt
  · have hZA_eq : NonAssocAlgebra.mulSubmodule F ⊤ A.toSubmodule = A.toSubmodule := by
      have hsub : A.toRightIdeal.leftMulTop.toSubmodule = A.toSubmodule :=
        congrArg ZinbielIdeal.toSubmodule hEq
      rwa [ZinbielRightIdeal.toSubmodule_leftMulTop] at hsub
    have hAZ_bot : NonAssocAlgebra.mulSubmodule F A.toSubmodule ⊤ = ⊥ :=
      mul_minimalIdeal_top_eq_bot hA
    have hmul_zero : ∀ a ∈ A.toSubmodule, ∀ y : Z, a * y = 0 := fun a ha y ↦
      (Submodule.mem_bot F).mp (hAZ_bot ▸ NonAssocAlgebra.mul_mem_mulSubmodule ha Submodule.mem_top)
    have hA_le : A.toSubmodule ≤
        NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.derivedSeries F Z 1) A.toSubmodule := by
      calc A.toSubmodule
          = NonAssocAlgebra.mulSubmodule F ⊤ (NonAssocAlgebra.mulSubmodule F ⊤ A.toSubmodule) := by
            rw [hZA_eq, hZA_eq]
        _ ≤ NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.derivedSeries F Z 1) A.toSubmodule := by
            rw [NonAssocAlgebra.mulSubmodule_le_iff]
            intro x _ v hv
            have hcomap : NonAssocAlgebra.mulSubmodule F ⊤ A.toSubmodule ≤
                (NonAssocAlgebra.mulSubmodule F
                  (NonAssocAlgebra.derivedSeries F Z 1) A.toSubmodule).comap
                  (LinearMap.mulLeft F x) := by
              rw [NonAssocAlgebra.mulSubmodule_le_iff]
              intro y _ a ha
              change x * (y * a) ∈
                NonAssocAlgebra.mulSubmodule F (NonAssocAlgebra.derivedSeries F Z 1) A.toSubmodule
              have hxy : x * (y * a) = (x * y) * a := by
                have hz := IsZinbiel.mul_zinbiel x y a
                rw [hmul_zero a ha y, mul_zero, add_zero] at hz
                exact hz.symm
              rw [hxy, NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.derivedSeries_zero]
              exact NonAssocAlgebra.mul_mem_mulSubmodule
                (NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top Submodule.mem_top) ha
            exact hcomap hv
    have hAbot := eq_bot_of_le_mulSubmodule_derivedOne_left
      (isSolvable_of_finiteDimensional (F := F) (Z := Z)) hAZ_bot hA_le
    exact absurd hAbot (ZinbielIdeal.isAtom_iff_toSubmodule.mp hA).1
  · have hbot := (ZinbielIdeal.isAtom_iff_toSubmodule.mp hA).2 A.toRightIdeal.leftMulTop hLt
    simpa [ZinbielRightIdeal.toSubmodule_leftMulTop] using hbot

/-- Every minimal two-sided ideal `A` of a finite-dimensional Zinbiel algebra over a field `F` has
dimension `1`. -/
theorem finrank_minimalIdeal_eq_one {A : ZinbielIdeal F Z} (hA : IsAtom A) :
    Module.finrank F A.toSubmodule = 1 := by
  have hAne : A.toSubmodule ≠ ⊥ := (ZinbielIdeal.isAtom_iff_toSubmodule.mp hA).1
  obtain ⟨v, hvA, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hAne
  have hZA : NonAssocAlgebra.mulSubmodule F ⊤ A.toSubmodule = ⊥ := mul_top_minimalIdeal_eq_bot hA
  have hAZ : NonAssocAlgebra.mulSubmodule F A.toSubmodule ⊤ = ⊥ := mul_minimalIdeal_top_eq_bot hA
  have hspan_two : NonAssocAlgebra.IsTwoSidedIdealSubmodule F (Submodule.span F {v}) := by
    rw [NonAssocAlgebra.isTwoSidedIdealSubmodule_span_singleton_iff]
    refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
    · have h0 : a * v = 0 := (Submodule.mem_bot F).mp
        (hZA ▸ NonAssocAlgebra.mul_mem_mulSubmodule Submodule.mem_top hvA)
      rw [h0]
      exact (Submodule.span F {v}).zero_mem
    · have h0 : v * a = 0 := (Submodule.mem_bot F).mp
        (hAZ ▸ NonAssocAlgebra.mul_mem_mulSubmodule hvA Submodule.mem_top)
      rw [h0]
      exact (Submodule.span F {v}).zero_mem
  let I : ZinbielIdeal F Z := ZinbielIdeal.ofIsTwoSidedIdealSubmodule hspan_two
  have hIne : I.toSubmodule ≠ ⊥ := by
    intro hbot
    apply hv0
    exact (Submodule.mem_bot F).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton v))
  have hIA : I ≤ A := by
    change I.toSubmodule ≤ A.toSubmodule
    rw [ZinbielIdeal.toSubmodule_ofIsTwoSidedIdealSubmodule, Submodule.span_singleton_le_iff_mem]
    exact hvA
  have hAI : A.toSubmodule = I.toSubmodule := eq_of_isAtom_ideal_of_sub_le hA hIne hIA
  rw [hAI, ZinbielIdeal.toSubmodule_ofIsTwoSidedIdealSubmodule]
  exact finrank_span_singleton hv0

/-- Every minimal two-sided ideal `A` of a finite-dimensional Zinbiel algebra over a field `F`
satisfies `[Z, A] = 0`, `[A, Z] = 0`, and `Module.finrank F A.toSubmodule = 1`. -/
theorem minimalIdeal_central_and_finrank_eq_one {A : ZinbielIdeal F Z} (hA : IsAtom A) :
    NonAssocAlgebra.mulSubmodule F ⊤ A.toSubmodule = ⊥ ∧
      NonAssocAlgebra.mulSubmodule F A.toSubmodule ⊤ = ⊥ ∧
      Module.finrank F A.toSubmodule = 1 :=
  ⟨mul_top_minimalIdeal_eq_bot hA, mul_minimalIdeal_top_eq_bot hA, finrank_minimalIdeal_eq_one hA⟩

/-- Every minimal two-sided ideal of a finite-dimensional Zinbiel algebra over a field `F` is a
zero ideal. -/
theorem isZeroIdeal_of_isAtom {A : ZinbielIdeal F Z} (hA : IsAtom A) : IsZeroIdeal A := by
  rw [isZeroIdeal_iff, eq_bot_iff, ← mul_top_minimalIdeal_eq_bot hA]
  exact NonAssocAlgebra.mulSubmodule_mono le_top le_rfl

end CentralityAndDimOne

/-! ### 5. Intended-domain non-vacuity witnesses on `TruncatedDividedPowerZinbiel F 3` -/

section NonVacuityWitnesses

private lemma mul_lastBasis_eq_zero (F : Type*) [Field F]
    (a : TruncatedDividedPowerZinbiel F 3) :
    a * TruncatedDividedPowerZinbiel.basisElem F 3 ⟨2, by decide⟩ = 0 := by
  ext k
  rw [TruncatedDividedPowerZinbiel.mul_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hij
  · have hj : j ≠ ⟨2, by decide⟩ := fun h ↦ by
      rw [h] at hij
      have hk := k.isLt
      dsimp at hij
      omega
    rw [TruncatedDividedPowerZinbiel.basisElem_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
      mul_zero, zero_mul]
  · rfl

private lemma lastBasis_mul_eq_zero (F : Type*) [Field F]
    (a : TruncatedDividedPowerZinbiel F 3) :
    TruncatedDividedPowerZinbiel.basisElem F 3 ⟨2, by decide⟩ * a = 0 := by
  ext k
  rw [TruncatedDividedPowerZinbiel.mul_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hij
  · have hi : i ≠ ⟨2, by decide⟩ := fun h ↦ by
      rw [h] at hij
      have hk := k.isLt
      dsimp at hij
      omega
    rw [TruncatedDividedPowerZinbiel.basisElem_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
      zero_mul, zero_mul]
  · rfl

/-- The span of `e₂` in `TruncatedDividedPowerZinbiel F 3` is a two-sided ideal submodule. -/
theorem isTwoSidedIdealSubmodule_lastBasis (F : Type*) [Field F] :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule F
      (Submodule.span F {TruncatedDividedPowerZinbiel.basisElem F 3 ⟨2, by decide⟩}) := by
  rw [NonAssocAlgebra.isTwoSidedIdealSubmodule_span_singleton_iff]
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [mul_lastBasis_eq_zero]
    exact Submodule.zero_mem _
  · rw [lastBasis_mul_eq_zero]
    exact Submodule.zero_mem _

/-- The top-degree minimal ideal of `TruncatedDividedPowerZinbiel F 3`, spanned by `e₂`. -/
def lastBasisIdeal (F : Type*) [Field F] :
    ZinbielIdeal F (TruncatedDividedPowerZinbiel F 3) :=
  ZinbielIdeal.ofIsTwoSidedIdealSubmodule (isTwoSidedIdealSubmodule_lastBasis F)

/-- Underlying submodule of `lastBasisIdeal F` as `Submodule.span F {e₂}`. -/
theorem lastBasisIdeal_toSubmodule (F : Type*) [Field F] :
    (lastBasisIdeal F).toSubmodule =
      Submodule.span F {TruncatedDividedPowerZinbiel.basisElem F 3 ⟨2, by decide⟩} :=
  ZinbielIdeal.toSubmodule_ofIsTwoSidedIdealSubmodule _

private lemma lastBasisElem_ne_zero (F : Type*) [Field F] :
    TruncatedDividedPowerZinbiel.basisElem F 3 ⟨2, by decide⟩ ≠ 0 := by
  intro h
  have h2 := congrArg (fun x : TruncatedDividedPowerZinbiel F 3 ↦ x ⟨2, by decide⟩) h
  change TruncatedDividedPowerZinbiel.basisElem F 3 ⟨2, by decide⟩ ⟨2, by decide⟩ = 0 at h2
  rw [TruncatedDividedPowerZinbiel.basisElem_apply, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
    at h2
  exact one_ne_zero h2

/-- `lastBasisIdeal F` is a minimal two-sided ideal of `TruncatedDividedPowerZinbiel F 3`. -/
theorem isAtom_lastBasisIdeal (F : Type*) [Field F] : IsAtom (lastBasisIdeal F) := by
  rw [ZinbielIdeal.isAtom_iff_toSubmodule]
  have hne : (lastBasisIdeal F).toSubmodule ≠ ⊥ := by
    intro hbot
    apply lastBasisElem_ne_zero F
    exact (Submodule.mem_bot F).mp (hbot ▸
      (lastBasisIdeal_toSubmodule F ▸ Submodule.subset_span (Set.mem_singleton _)))
  refine ⟨hne, fun J hJ ↦ ?_⟩
  have hfin1 : Module.finrank F (lastBasisIdeal F).toSubmodule = 1 := by
    rw [lastBasisIdeal_toSubmodule]
    exact finrank_span_singleton (lastBasisElem_ne_zero F)
  have hJlt : Module.finrank F J.toSubmodule < 1 := by
    rw [← hfin1]
    exact Submodule.finrank_lt_finrank_of_lt hJ
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- `(lastBasisIdeal F).toRightIdeal` is a minimal right ideal of
`TruncatedDividedPowerZinbiel F 3`. -/
theorem isAtom_lastBasisIdeal_toRightIdeal (F : Type*) [Field F] :
    IsAtom (lastBasisIdeal F).toRightIdeal := by
  rw [ZinbielRightIdeal.isAtom_iff_toSubmodule]
  have hne : (lastBasisIdeal F).toRightIdeal.toSubmodule ≠ ⊥ := by
    rw [ZinbielIdeal.toRightIdeal_toSubmodule]
    exact (ZinbielIdeal.isAtom_iff_toSubmodule.mp (isAtom_lastBasisIdeal F)).1
  refine ⟨hne, fun C hC ↦ ?_⟩
  have hfin1 : Module.finrank F (lastBasisIdeal F).toRightIdeal.toSubmodule = 1 := by
    rw [ZinbielIdeal.toRightIdeal_toSubmodule, lastBasisIdeal_toSubmodule]
    exact finrank_span_singleton (lastBasisElem_ne_zero F)
  have hClt : Module.finrank F C.toSubmodule < 1 := by
    rw [← hfin1]
    exact Submodule.finrank_lt_finrank_of_lt hC
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- Joint non-vacuity witness on `TruncatedDividedPowerZinbiel F 3` over any field `F`:
`lastBasisIdeal F` is a minimal ideal and minimal right ideal satisfying `[Z, A] = [A, Z] = 0`,
`dim A = 1`, and `IsZeroIdeal A`, while `TruncatedDividedPowerZinbiel F 3` is non-commutative and
non-associative. -/
theorem truncatedDividedPower_three_witness (F : Type*) [Field F] :
    IsAtom (lastBasisIdeal F) ∧
      IsAtom (lastBasisIdeal F).toRightIdeal ∧
      NonAssocAlgebra.mulSubmodule F ⊤ (lastBasisIdeal F).toSubmodule = ⊥ ∧
      NonAssocAlgebra.mulSubmodule F (lastBasisIdeal F).toSubmodule ⊤ = ⊥ ∧
      Module.finrank F (lastBasisIdeal F).toSubmodule = 1 ∧
      IsZeroIdeal (lastBasisIdeal F) ∧
      (∃ x y : TruncatedDividedPowerZinbiel F 3, x * y ≠ y * x) ∧
      (∃ x y z : TruncatedDividedPowerZinbiel F 3, (x * y) * z ≠ x * (y * z)) :=
  ⟨isAtom_lastBasisIdeal F, isAtom_lastBasisIdeal_toRightIdeal F,
    mul_top_minimalIdeal_eq_bot (isAtom_lastBasisIdeal F),
    mul_minimalIdeal_top_eq_bot (isAtom_lastBasisIdeal F),
    finrank_minimalIdeal_eq_one (isAtom_lastBasisIdeal F),
    isZeroIdeal_of_isAtom (isAtom_lastBasisIdeal F),
    TruncatedDividedPowerZinbiel.exists_mul_ne_comm (R := F) (by decide),
    TruncatedDividedPowerZinbiel.exists_mul_assoc_ne (R := F) (by decide)⟩

/-- Positive-characteristic witness over `ZMod 2` on `TruncatedDividedPowerZinbiel (ZMod 2) 3`. -/
theorem truncatedDividedPower_three_zmod_two_witness :
    IsAtom (lastBasisIdeal (ZMod 2)) ∧
      IsAtom (lastBasisIdeal (ZMod 2)).toRightIdeal ∧
      NonAssocAlgebra.mulSubmodule (ZMod 2) ⊤ (lastBasisIdeal (ZMod 2)).toSubmodule = ⊥ ∧
      NonAssocAlgebra.mulSubmodule (ZMod 2) (lastBasisIdeal (ZMod 2)).toSubmodule ⊤ = ⊥ ∧
      Module.finrank (ZMod 2) (lastBasisIdeal (ZMod 2)).toSubmodule = 1 ∧
      IsZeroIdeal (lastBasisIdeal (ZMod 2)) ∧
      (∃ x y : TruncatedDividedPowerZinbiel (ZMod 2) 3, x * y ≠ y * x) ∧
      (∃ x y z : TruncatedDividedPowerZinbiel (ZMod 2) 3, (x * y) * z ≠ x * (y * z)) :=
  truncatedDividedPower_three_witness (ZMod 2)

end NonVacuityWitnesses

end Papers.arxiv_2202_12026
