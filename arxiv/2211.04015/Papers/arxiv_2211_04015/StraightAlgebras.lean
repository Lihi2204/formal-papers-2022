module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sin-Ei Takahasi, Kiyoshi Shirayanagi,
   Makoto Tsukada, "A Classification of Two-dimensional Endo-commutative Algebras over F_2",
   arXiv:2211.04015v1, https://arxiv.org/abs/2211.04015. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04015.CurledAlgebras

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

open scoped Papers.arxiv_2211_04015.NonUnitalAlgEquiv

/-!
# Endo-Commutative Two-Dimensional Straight Algebras over $\mathbb{F}_2$

This module formalizes Sections 7, 8, and 9 of Takahasi, Shirayanagi, and Tsukada
(`arXiv:2211.04015` v1), including the normal form `S(p, q, a, b, c, d)` for straight
two-dimensional $\mathbb{F}_2$-algebras, the polynomial criterion for endo-commutativity
(Lemma 14 and Proposition 6), the unital/commutative/associative characterizations
(Lemmas 15–17, Proposition 7), the thirteen pairwise non-isomorphic classes `ECS^2_1, ..., ECS^2_13`
split by rank into `ECS_1` and `ECS_2` (Lemmas 18–19, Theorem 2), and the repaired version of
Proposition 8 (where `S'_{10} = S_{11} = ECS^2_{11}` is endo-commutative).
-/

@[expose] public section

namespace Papers.arxiv_2211_04015

open NonAssocAlgebra

/-! ### 1. Straight Structure Matrices and Endo-Commutativity Criterion (Section 7) -/

/-- The structure matrix `S(p, q, a, b, c, d)` of Section 7:
`e² = f`, `f² = p e + q f`, `ef = a e + b f`, `fe = c e + d f`. -/
def straightMat (p q a b c d : ZMod 2) : StructMat :=
  structMat 0 1 p q a b c d

/-- The two-dimensional `F_2`-algebra `S(p, q, a, b, c, d)` defined by `straightMat p q a b c d`. -/
abbrev StraightAlg (p q a b c d : ZMod 2) := AlgOfMat (straightMat p q a b c d)

/-- Every algebra `S(p, q, a, b, c, d)` is straight (`e` and `e² = f` are linearly independent). -/
theorem isStraight_straightAlg (p q a b c d : ZMod 2) :
    IsStraight (ZMod 2) (StraightAlg p q a b c d) := by
  rw [isStraight_iff, isCurled_algOfMat_iff]
  simp [straightMat]

/-- Every two-dimensional straight `ZMod 2`-algebra is isomorphic to `StraightAlg p q a b c d`
for some parameters `p, q, a, b, c, d ∈ ZMod 2`. -/
private theorem straight_gl2_normal_form (m00 m01 m10 m11 m20 m21 m30 m31 : ZMod 2)
    (h : ¬(m01 = 0 ∧ m10 = 0 ∧ m00 + m20 + m30 = m11 + m21 + m31)) :
    ∃ a b c d : ZMod 2, a * d + b * c = 1 ∧
      let Xinv : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
        Matrix.of fun i j ↦ match i, j with | 0, 0 => d | 0, 1 => b | 1, 0 => c | 1, 1 => a
      let X : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
        Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d
      let M' := tensorLift Xinv * structMat m00 m01 m10 m11 m20 m21 m30 m31 * X
      M' 0 0 = 0 ∧ M' 0 1 = 1 := by
  revert m00 m01 m10 m11 m20 m21 m30 m31; decide

theorem exists_straightAlg_algEquiv {A : Type*} [NonUnitalNonAssocRing A] [Module (ZMod 2) A]
    (hdim : Module.finrank (ZMod 2) A = 2) (hstraight : IsStraight (ZMod 2) A) :
    ∃ p q a b c d : ZMod 2, Nonempty (A ≃ₙₐ[ZMod 2] StraightAlg p q a b c d) := by
  rcases exists_algEquiv_algOfMat hdim with ⟨M, ⟨φ⟩⟩
  have hnotcurled : ¬IsCurled (ZMod 2) (AlgOfMat M) := fun hc ↦
    hstraight ((isCurled_congr φ.symm).mp hc)
  rw [isCurled_algOfMat_iff] at hnotcurled
  rcases straight_gl2_normal_form (M 0 0) (M 0 1) (M 1 0) (M 1 1)
      (M 2 0) (M 2 1) (M 3 0) (M 3 1) hnotcurled with ⟨a, b, c, d, hdet, h00, h01⟩
  let X := mkGL2 a b c d hdet
  let M' : StructMat := tensorLift X⁻¹.val * M * X.val
  have hM'eq : M' =
      tensorLift (Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => d | 0, 1 => b | 1, 0 => c | 1, 1 => a) *
      structMat (M 0 0) (M 0 1) (M 1 0) (M 1 1) (M 2 0) (M 2 1) (M 3 0) (M 3 1) *
      (Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d) := by
    dsimp only [M', X]
    rw [mkGL2_val, mkGL2_inv_val, structMat_eta M]; rfl
  have h00' : M' 0 0 = 0 := hM'eq ▸ h00
  have h01' : M' 0 1 = 1 := hM'eq ▸ h01
  have hψ : Nonempty (AlgOfMat M ≃ₙₐ[ZMod 2] AlgOfMat M') :=
    (algEquiv_algOfMat_iff_exists_gl2 M M').mpr ⟨X, rfl⟩
  have hmat : straightMat (M' 1 0) (M' 1 1) (M' 2 0) (M' 2 1) (M' 3 0) (M' 3 1) = M' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [straightMat, h00', h01']
  exact ⟨M' 1 0, M' 1 1, M' 2 0, M' 2 1, M' 3 0, M' 3 1, ⟨φ.trans (hmat ▸ hψ.some)⟩⟩

/-- **Lemma 14 (Section 7)**: `S(p, q, a, b, c, d)` is endo-commutative if and only if
the six scalars satisfy the eight equations of Lemma 14 (eq. (11)). -/
theorem isEndoCommutative_straightAlg_iff (p q a b c d : ZMod 2) :
    IsEndoCommutative (StraightAlg p q a b c d) ↔
      (p * q + p * c + p * b + a * b + a * b * c = 0) ∧
      (p * q + p * a + p * d + a * c * d + c * d = 0) ∧
      (c + p * b + p * d + a = 0) ∧
      (p * c * d + p * q * d + p * q * b + p * a * b = 0) ∧
      (q + p * d + a + q * b + a * b + a * b * d = 0) ∧
      (q + p * b + c + q * d + b * c * d + c * d = 0) ∧
      (c * d + q * b + q * d + a * b = 0) ∧
      (p * a + p * c + q * b * c + q * b + q * d + p * d + p * b + q * a * d = 0) := by
  rw [isEndoCommutative_algOfMat_iff, IsEndoCommutativeMat_def]
  revert p q a b c d
  decide

/-! ### 2. The Thirteen Endo-Commutative Straight Matrices `S₁, ..., S₁₃` (Section 7) -/

/-- `S₁ = S(0, 0, 0, 0, 0, 1)`. -/
def S1 : StructMat := straightMat 0 0 0 0 0 1
/-- `S₂ = S(0, 0, 0, 1, 0, 0)`. -/
def S2 : StructMat := straightMat 0 0 0 1 0 0
/-- `S₃ = S(0, 1, 1, 1, 1, 0)`. -/
def S3 : StructMat := straightMat 0 1 1 1 1 0
/-- `S₄ = S(0, 1, 1, 0, 1, 1)`. -/
def S4 : StructMat := straightMat 0 1 1 0 1 1
/-- `S₅ = S(1, 1, 1, 0, 1, 0)`. -/
def S5 : StructMat := straightMat 1 1 1 0 1 0
/-- `S₆ = S(1, 0, 0, 0, 0, 0)`. -/
def S6 : StructMat := straightMat 1 0 0 0 0 0
/-- `S₇ = S(1, 0, 1, 1, 1, 1)`. -/
def S7 : StructMat := straightMat 1 0 1 1 1 1
/-- `S₈ = S(0, 0, 0, 0, 0, 0)`. -/
def S8 : StructMat := straightMat 0 0 0 0 0 0
/-- `S₉ = S(0, 0, 0, 1, 0, 1)`. -/
def S9 : StructMat := straightMat 0 0 0 1 0 1
/-- `S₁₀ = S(0, 1, 0, 1, 0, 1)`. -/
def S10 : StructMat := straightMat 0 1 0 1 0 1
/-- `S₁₁ = S(0, 1, 1, 0, 1, 0)`. -/
def S11 : StructMat := straightMat 0 1 1 0 1 0
/-- `S₁₂ = S(1, 0, 0, 1, 1, 0)`. -/
def S12 : StructMat := straightMat 1 0 0 1 1 0
/-- `S₁₃ = S(1, 0, 1, 0, 0, 1)`. -/
def S13 : StructMat := straightMat 1 0 1 0 0 1

/-- The set `{S₁, ..., S₁₃}` of all thirteen endo-commutative straight structure matrices. -/
def ECSSet : Finset StructMat := {S1, S2, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12, S13}

/-- **Proposition 6 (`prop:ec-straight`)**: `S(p, q, a, b, c, d)` is endo-commutative if and only
if it is equal to one of `S₁, ..., S₁₃`. -/
theorem isEndoCommutative_straightAlg_iff_mem (p q a b c d : ZMod 2) :
    IsEndoCommutative (StraightAlg p q a b c d) ↔ straightMat p q a b c d ∈ ECSSet := by
  rw [isEndoCommutative_straightAlg_iff]
  revert p q a b c d
  decide

/-- Every algebra in `ECSSet` is endo-commutative and straight. -/
theorem mem_ecsSet_isEndoCommutative_and_isStraight {M : StructMat} (hM : M ∈ ECSSet) :
    IsEndoCommutative (AlgOfMat M) ∧ IsStraight (ZMod 2) (AlgOfMat M) := by
  simp only [ECSSet, Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨(isEndoCommutative_straightAlg_iff_mem _ _ _ _ _ _).mpr (by decide),
      isStraight_straightAlg _ _ _ _ _ _⟩

/-! ### 3. Unital, Commutative, and Associative Straight Algebras (Section 8) -/

/-- **Lemma 15 (`lem:unital-straight`)**: `S(p, q, a, b, c, d)` is unital if and only if it is
equal to `S₇` or `S₁₁`. -/
theorem isUnitalMul_straightAlg_iff (p q a b c d : ZMod 2) :
    IsUnitalMul (StraightAlg p q a b c d) ↔
      straightMat p q a b c d ∈ ({S7, S11} : Finset StructMat) := by
  rw [isUnitalMul_algOfMat_iff]
  simp only [AlgOfMat.e₀_val, AlgOfMat.e₁_val, OfBilin.mul_val, bilinOfMat_apply,
    OfBilin.ext_iff, Prod.mk.injEq]
  revert p q a b c d
  decide

/-- `S'_{1} = S(0, 0, 1, 0, 1, 0)` (commutative, straight, not endo-commutative). -/
def S'1 : StructMat := straightMat 0 0 1 0 1 0
/-- `S'_{2} = S(0, 0, 1, 1, 1, 1)`. -/
def S'2 : StructMat := straightMat 0 0 1 1 1 1
/-- `S'_{3} = S(0, 1, 0, 0, 0, 0)`. -/
def S'3 : StructMat := straightMat 0 1 0 0 0 0
/-- `S'_{4} = S(0, 1, 1, 1, 1, 1)`. -/
def S'4 : StructMat := straightMat 0 1 1 1 1 1
/-- `S'_{5} = S(1, 0, 0, 1, 0, 1)`. -/
def S'5 : StructMat := straightMat 1 0 0 1 0 1
/-- `S'_{6} = S(1, 0, 1, 0, 1, 0)`. -/
def S'6 : StructMat := straightMat 1 0 1 0 1 0
/-- `S'_{7} = S(1, 1, 0, 0, 0, 0)`. -/
def S'7 : StructMat := straightMat 1 1 0 0 0 0
/-- `S'_{8} = S(1, 1, 0, 1, 0, 1)`. -/
def S'8 : StructMat := straightMat 1 1 0 1 0 1
/-- `S'_{9} = S(1, 1, 1, 1, 1, 1)`. -/
def S'9 : StructMat := straightMat 1 1 1 1 1 1

/-- The nine commutative non-endo-commutative straight structure matrices `S'_1, ..., S'_9`. -/
def S'CommSet : Finset StructMat := {S'1, S'2, S'3, S'4, S'5, S'6, S'7, S'8, S'9}

/-- **Lemma 16 (`lem:comm-straight`)**: `S(p, q, a, b, c, d)` is commutative if and only if it is
equal to one of `S₅, ..., S₁₁` or `S'_1, ..., S'_9`. -/
theorem isCommutativeMul_straightAlg_iff (p q a b c d : ZMod 2) :
    IsCommutativeMul (StraightAlg p q a b c d) ↔
      straightMat p q a b c d ∈
        (({S5, S6, S7, S8, S9, S10, S11} : Finset StructMat) ∪ S'CommSet) := by
  rw [isCommutativeMul_algOfMat_iff]
  revert p q a b c d
  decide

/-- None of `S'_1, ..., S'_9` is endo-commutative. -/
theorem not_isEndoCommutative_of_mem_S'CommSet {M : StructMat} (hM : M ∈ S'CommSet) :
    ¬IsEndoCommutative (AlgOfMat M) := by
  simp only [S'CommSet, Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact fun h ↦ (by decide : ¬(_ ∈ ECSSet))
      ((isEndoCommutative_straightAlg_iff_mem _ _ _ _ _ _).mp h)

/-- `S'_{10} = S(0, 1, 1, 0, 1, 0)` defined in Section 8. -/
def S'10 : StructMat := straightMat 0 1 1 0 1 0

/-- `S'_{10}` is identical to `S₁₁ = S(0, 1, 1, 0, 1, 0)`. -/
theorem S'10_eq_S11 : S'10 = S11 := rfl

/-- `S'_{10}` is endo-commutative (and isomorphic to `F_2[t]/(t^2)` via `f ↦ 1`, `e ↦ 1 + t`),
correcting Proposition 8(iii) of `arXiv:2211.04015` v1. -/
theorem isEndoCommutative_S'10 : IsEndoCommutative (AlgOfMat S'10) := by
  rw [S'10_eq_S11]
  exact (mem_ecsSet_isEndoCommutative_and_isStraight (by decide)).1

/-- **Lemma 17 (`lem:assoc-straight`)**: `S(p, q, a, b, c, d)` is associative if and only if it
is equal to one of `S₇, S₈, S₁₀, S'_{10}`. -/
theorem isAssociativeMul_straightAlg_iff (p q a b c d : ZMod 2) :
    IsAssociativeMul (StraightAlg p q a b c d) ↔
      straightMat p q a b c d ∈ ({S7, S8, S10, S'10} : Finset StructMat) := by
  rw [isAssociativeMul_algOfMat_iff_coords]
  simp only [OfBilin.mul_val, bilinOfMat_apply, OfBilin.ext_iff, Prod.mk.injEq]
  revert p q a b c d
  decide

/-- **Proposition 7 (`pro:3special-straight`)**: Unital, commutative, and associative
characterizations for two-dimensional straight algebras over `F_2` up to isomorphism. -/
theorem straight_special_iso_characterization {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] (hdim : Module.finrank (ZMod 2) A = 2)
    (hstraight : IsStraight (ZMod 2) A) :
    (IsUnitalMul A ↔
      ∃ M ∈ ({S7, S11} : Finset StructMat), Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat M)) ∧
    (IsCommutativeMul A ↔
      ∃ M ∈ (({S5, S6, S7, S8, S9, S10, S11} : Finset StructMat) ∪ S'CommSet),
        Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat M)) ∧
    (IsAssociativeMul A ↔
      ∃ M ∈ ({S7, S8, S10, S'10} : Finset StructMat), Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat M)) := by
  rcases exists_straightAlg_algEquiv hdim hstraight with ⟨p, q, a, b, c, d, ⟨φ⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hu
      exact ⟨straightMat p q a b c d,
        (isUnitalMul_straightAlg_iff p q a b c d).mp ((isUnitalMul_congr φ).mp hu), ⟨φ⟩⟩
    · rintro ⟨M, hM, ⟨ψ⟩⟩
      have huM : IsUnitalMul (AlgOfMat M) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hM
        rcases hM with rfl | rfl <;>
          exact (isUnitalMul_straightAlg_iff _ _ _ _ _ _).mpr (by decide)
      exact (isUnitalMul_congr ψ).mpr huM
  · constructor
    · intro hcomm
      exact ⟨straightMat p q a b c d,
        (isCommutativeMul_straightAlg_iff p q a b c d).mp ((isCommutativeMul_congr φ).mp hcomm),
        ⟨φ⟩⟩
    · rintro ⟨M, hM, ⟨ψ⟩⟩
      have hcM : IsCommutativeMul (AlgOfMat M) := by
        simp only [S'CommSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hM
        rcases hM with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
          (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
          exact (isCommutativeMul_straightAlg_iff _ _ _ _ _ _).mpr (by decide)
      exact (isCommutativeMul_congr ψ).mpr hcM
  · constructor
    · intro hassoc
      exact ⟨straightMat p q a b c d,
        (isAssociativeMul_straightAlg_iff p q a b c d).mp ((isAssociativeMul_congr φ).mp hassoc),
        ⟨φ⟩⟩
    · rintro ⟨M, hM, ⟨ψ⟩⟩
      have haM : IsAssociativeMul (AlgOfMat M) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hM
        rcases hM with rfl | rfl | rfl | rfl <;>
          exact (isAssociativeMul_straightAlg_iff _ _ _ _ _ _).mpr (by decide)
      exact (isAssociativeMul_congr ψ).mpr haM

/-! ### 4. Rank Partition and Classification of Straight Algebras (Section 9) -/

/-- The rank-1 subset `ECS₁ = {S₁, S₂, S₈, S₉, S₁₀}` of Section 9. -/
def ECS1 : Finset StructMat := {S1, S2, S8, S9, S10}

/-- The rank-2 subset `ECS₂ = {S₃, S₄, S₅, S₆, S₇, S₁₁, S₁₂, S₁₃}` of Section 9. -/
def ECS2 : Finset StructMat := {S3, S4, S5, S6, S7, S11, S12, S13}

private theorem rank_eq_one_of_col_zero_zero (M : StructMat)
    (hcol0 : Matrix.col M 0 = 0) (hne : Matrix.col M 1 ≠ 0) : M.rank = 1 := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have hrange : Set.range (Matrix.col M) = {0, Matrix.col M 1} := by
    ext v; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩; fin_cases j
      · exact Or.inl hcol0
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, hcol0⟩
      · exact ⟨1, rfl⟩
  rw [hrange, Submodule.span_insert_zero]
  exact finrank_span_singleton hne

private theorem rank_eq_two_of_cols_li (M : StructMat)
    (hli : LinearIndependent (ZMod 2) (Matrix.col M)) : M.rank = 2 := by
  rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli, Fintype.card_fin]

/-- Every matrix in `ECS₁` has rank `1`. -/
theorem ecs1_rank_one {M : StructMat} (hM : M ∈ ECS1) : M.rank = 1 := by
  simp only [ECS1, Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl <;>
    exact rank_eq_one_of_col_zero_zero _ (by decide) (by decide)

/-- Every matrix in `ECS₂` has rank `2`. -/
theorem ecs2_rank_two {M : StructMat} (hM : M ∈ ECS2) : M.rank = 2 := by
  simp only [ECS2, Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine rank_eq_two_of_cols_li _ (Fintype.linearIndependent_iff.mpr ?_) <;>
    decide

/-- Canonical representative `ECS²₁ = S₁` (Theorem 2). -/
def ECS2_1 : StructMat := S1
/-- Canonical representative `ECS²₂ = S₂` (Theorem 2). -/
def ECS2_2 : StructMat := S2
/-- Canonical representative `ECS²₃ = S₃` (Theorem 2). -/
def ECS2_3 : StructMat := S3
/-- Canonical representative `ECS²₄ = S₄` (Theorem 2). -/
def ECS2_4 : StructMat := S4
/-- Canonical representative `ECS²₅ = S₅` (Theorem 2). -/
def ECS2_5 : StructMat := S5
/-- Canonical representative `ECS²₆ = S₆` (Theorem 2). -/
def ECS2_6 : StructMat := S6
/-- Canonical representative `ECS²₇ = S₇` (Theorem 2). -/
def ECS2_7 : StructMat := S7
/-- Canonical representative `ECS²₈ = S₈` (Theorem 2). -/
def ECS2_8 : StructMat := S8
/-- Canonical representative `ECS²₉ = S₉` (Theorem 2). -/
def ECS2_9 : StructMat := S9
/-- Canonical representative `ECS²₁₀ = S₁₀` (Theorem 2). -/
def ECS2_10 : StructMat := S10
/-- Canonical representative `ECS²₁₁ = S₁₁` (Theorem 2). -/
def ECS2_11 : StructMat := S11
/-- Canonical representative `ECS²₁₂ = S₁₂` (Theorem 2). -/
def ECS2_12 : StructMat := S12
/-- Canonical representative `ECS²₁₃ = S₁₃` (Theorem 2). -/
def ECS2_13 : StructMat := S13

/-- Indexed family `i ↦ ECS²_{i+1}` for `i : Fin 13`. -/
def ecs2Rep (i : Fin 13) : StructMat :=
  match i with
  | 0 => ECS2_1
  | 1 => ECS2_2
  | 2 => ECS2_3
  | 3 => ECS2_4
  | 4 => ECS2_5
  | 5 => ECS2_6
  | 6 => ECS2_7
  | 7 => ECS2_8
  | 8 => ECS2_9
  | 9 => ECS2_10
  | 10 => ECS2_11
  | 11 => ECS2_12
  | 12 => ECS2_13

private theorem not_algEquiv_S1_S2 : ¬Nonempty (AlgOfMat S1 ≃ₙₐ[ZMod 2] AlgOfMat S2) :=
  not_algEquiv_of_no_matrix S1 S2 (by decide)
private theorem not_algEquiv_S8_S10 : ¬Nonempty (AlgOfMat S8 ≃ₙₐ[ZMod 2] AlgOfMat S10) :=
  not_algEquiv_of_no_matrix S8 S10 (by decide)
private theorem not_algEquiv_S5_S6 : ¬Nonempty (AlgOfMat S5 ≃ₙₐ[ZMod 2] AlgOfMat S6) :=
  not_algEquiv_of_no_matrix S5 S6 (by decide)
private theorem not_algEquiv_S3_S4 : ¬Nonempty (AlgOfMat S3 ≃ₙₐ[ZMod 2] AlgOfMat S4) :=
  not_algEquiv_of_no_matrix S3 S4 (by decide)
private theorem not_algEquiv_S3_S12 : ¬Nonempty (AlgOfMat S3 ≃ₙₐ[ZMod 2] AlgOfMat S12) :=
  not_algEquiv_of_no_matrix S3 S12 (by decide)
private theorem not_algEquiv_S3_S13 : ¬Nonempty (AlgOfMat S3 ≃ₙₐ[ZMod 2] AlgOfMat S13) :=
  not_algEquiv_of_no_matrix S3 S13 (by decide)
private theorem not_algEquiv_S4_S12 : ¬Nonempty (AlgOfMat S4 ≃ₙₐ[ZMod 2] AlgOfMat S12) :=
  not_algEquiv_of_no_matrix S4 S12 (by decide)
private theorem not_algEquiv_S4_S13 : ¬Nonempty (AlgOfMat S4 ≃ₙₐ[ZMod 2] AlgOfMat S13) :=
  not_algEquiv_of_no_matrix S4 S13 (by decide)
private theorem not_algEquiv_S12_S13 : ¬Nonempty (AlgOfMat S12 ≃ₙₐ[ZMod 2] AlgOfMat S13) :=
  not_algEquiv_of_no_matrix S12 S13 (by decide)
private theorem not_algEquiv_S7_S11 : ¬Nonempty (AlgOfMat S7 ≃ₙₐ[ZMod 2] AlgOfMat S11) :=
  not_algEquiv_of_no_matrix S7 S11 (by decide)

private theorem ecs2Rep_rank (i : Fin 13) :
    (ecs2Rep i).rank =
      if i = 0 ∨ i = 1 ∨ i = 7 ∨ i = 8 ∨ i = 9 then 1 else 2 := by
  fin_cases i
  all_goals first
    | exact ecs1_rank_one (by decide)
    | exact ecs2_rank_two (by decide)

private theorem ecs2Rep_isUnital (i : Fin 13) :
    IsUnitalMul (AlgOfMat (ecs2Rep i)) ↔ i = 6 ∨ i = 10 := by
  fin_cases i <;> exact (isUnitalMul_straightAlg_iff _ _ _ _ _ _).trans (by decide)

private theorem ecs2Rep_isComm (i : Fin 13) :
    IsCommutativeMul (AlgOfMat (ecs2Rep i)) ↔ 4 ≤ i.val ∧ i.val ≤ 10 := by
  fin_cases i <;> exact (isCommutativeMul_straightAlg_iff _ _ _ _ _ _).trans (by decide)

private theorem ecs2Rep_isAssoc (i : Fin 13) :
    IsAssociativeMul (AlgOfMat (ecs2Rep i)) ↔ i = 6 ∨ i = 7 ∨ i = 9 ∨ i = 10 := by
  fin_cases i <;> exact (isAssociativeMul_straightAlg_iff _ _ _ _ _ _).trans (by decide)

private theorem not_algEquiv_ecs2Rep_lt {i j : Fin 13} (hlt : i < j) :
    ¬Nonempty (AlgOfMat (ecs2Rep i) ≃ₙₐ[ZMod 2] AlgOfMat (ecs2Rep j)) := by
  intro ⟨φ⟩
  by_cases hrank : (ecs2Rep i).rank = (ecs2Rep j).rank
  · by_cases hunital : IsUnitalMul (AlgOfMat (ecs2Rep i)) ↔ IsUnitalMul (AlgOfMat (ecs2Rep j))
    · by_cases hcomm :
          IsCommutativeMul (AlgOfMat (ecs2Rep i)) ↔ IsCommutativeMul (AlgOfMat (ecs2Rep j))
      · by_cases hassoc :
            IsAssociativeMul (AlgOfMat (ecs2Rep i)) ↔ IsAssociativeMul (AlgOfMat (ecs2Rep j))
        · rw [ecs2Rep_rank, ecs2Rep_rank] at hrank
          rw [ecs2Rep_isUnital, ecs2Rep_isUnital] at hunital
          rw [ecs2Rep_isComm, ecs2Rep_isComm] at hcomm
          rw [ecs2Rep_isAssoc, ecs2Rep_isAssoc] at hassoc
          have hpair :
              (i = 0 ∧ j = 1) ∨ (i = 7 ∧ j = 9) ∨ (i = 4 ∧ j = 5) ∨
              (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 11) ∨ (i = 2 ∧ j = 12) ∨
              (i = 3 ∧ j = 11) ∨ (i = 3 ∧ j = 12) ∨ (i = 6 ∧ j = 10) ∨
              (i = 11 ∧ j = 12) := by
            clear φ; fin_cases i <;> fin_cases j <;> simp_all
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact not_algEquiv_S1_S2 ⟨φ⟩
          · exact not_algEquiv_S8_S10 ⟨φ⟩
          · exact not_algEquiv_S5_S6 ⟨φ⟩
          · exact not_algEquiv_S3_S4 ⟨φ⟩
          · exact not_algEquiv_S3_S12 ⟨φ⟩
          · exact not_algEquiv_S3_S13 ⟨φ⟩
          · exact not_algEquiv_S4_S12 ⟨φ⟩
          · exact not_algEquiv_S4_S13 ⟨φ⟩
          · exact not_algEquiv_S7_S11 ⟨φ⟩
          · exact not_algEquiv_S12_S13 ⟨φ⟩
        · exact hassoc (isAssociativeMul_congr φ)
      · exact hcomm (isCommutativeMul_congr φ)
    · exact hunital (isUnitalMul_congr φ)
  · exact hrank (matrix_rank_eq_of_algEquiv φ)

/-- **Lemmas 18 & 19 (`lem:es1`, `lem:es2`) & rank separation**: No two distinct
representatives `ECS²_{i+1}` and `ECS²_{j+1}` (`i ≠ j`) are isomorphic. -/
theorem not_algEquiv_ecs2Rep {i j : Fin 13} (hij : i ≠ j) :
    ¬Nonempty (AlgOfMat (ecs2Rep i) ≃ₙₐ[ZMod 2] AlgOfMat (ecs2Rep j)) := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact not_algEquiv_ecs2Rep_lt hlt
  · exact absurd rfl hij
  · exact fun ⟨φ⟩ ↦ not_algEquiv_ecs2Rep_lt hgt ⟨φ.symm⟩

/-- **Theorem 2 (`thm:ec-straight`)**: Up to algebra isomorphism, two-dimensional
endo-commutative straight algebras over `F_2` are classified into the thirteen pairwise
non-isomorphic classes `ECS²₁, ..., ECS²₁₃`. -/
theorem classification_twoDim_endoCommutative_straight {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] (hdim : Module.finrank (ZMod 2) A = 2)
    (hstraight : IsStraight (ZMod 2) A) :
    IsEndoCommutative A ↔ ∃! i : Fin 13, Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat (ecs2Rep i)) := by
  constructor
  · intro hec
    rcases exists_straightAlg_algEquiv hdim hstraight with ⟨p, q, a, b, c, d, ⟨φ⟩⟩
    have hmem : straightMat p q a b c d ∈ ECSSet :=
      (isEndoCommutative_straightAlg_iff_mem p q a b c d).mp ((isEndoCommutative_congr φ).mp hec)
    have hφ : ∀ M, straightMat p q a b c d = M → Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat M) := by
      rintro M rfl; exact ⟨φ⟩
    have hex : ∃ i : Fin 13, Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat (ecs2Rep i)) := by
      simp only [ECSSet, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact ⟨0, hφ _ h⟩
      · exact ⟨1, hφ _ h⟩
      · exact ⟨2, hφ _ h⟩
      · exact ⟨3, hφ _ h⟩
      · exact ⟨4, hφ _ h⟩
      · exact ⟨5, hφ _ h⟩
      · exact ⟨6, hφ _ h⟩
      · exact ⟨7, hφ _ h⟩
      · exact ⟨8, hφ _ h⟩
      · exact ⟨9, hφ _ h⟩
      · exact ⟨10, hφ _ h⟩
      · exact ⟨11, hφ _ h⟩
      · exact ⟨12, hφ _ h⟩
    rcases hex with ⟨i, hi⟩
    refine ⟨i, hi, fun j hj ↦ ?_⟩
    by_contra hne
    rcases hi with ⟨ψi⟩
    rcases hj with ⟨ψj⟩
    exact not_algEquiv_ecs2Rep hne ⟨ψj.symm.trans ψi⟩
  · rintro ⟨i, ⟨φ⟩, _⟩
    have hmem : ecs2Rep i ∈ ECSSet := by fin_cases i <;> decide
    exact (isEndoCommutative_congr φ).mpr (mem_ecsSet_isEndoCommutative_and_isStraight hmem).1

/-- **Proposition 8 (`pro:restate-3special-straight`, corrected)**: Restatement of Proposition 7
in terms of `ECS²₁, ..., ECS²₁₃`, noting that `S'_{10} = S_{11} = ECS²_{11}` is endo-commutative. -/
theorem straight_special_classification_corrected {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] (hdim : Module.finrank (ZMod 2) A = 2)
    (hstraight : IsStraight (ZMod 2) A) :
    (IsUnitalMul A ↔
      Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECS2_7) ∨ Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECS2_11)) ∧
    (IsCommutativeMul A ↔
      (∃ i : Fin 13, 4 ≤ i.val ∧ i.val ≤ 10 ∧ Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat (ecs2Rep i))) ∨
      (∃ M ∈ S'CommSet, Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat M))) ∧
    (∀ M ∈ S'CommSet, ¬IsEndoCommutative (AlgOfMat M)) ∧
    (IsAssociativeMul A ↔
      Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECS2_7) ∨ Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECS2_8) ∨
      Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECS2_10) ∨ Nonempty (A ≃ₙₐ[ZMod 2] AlgOfMat ECS2_11)) ∧
    (IsAssociativeMul A → IsCommutativeMul A ∧ IsEndoCommutative A) := by
  rcases straight_special_iso_characterization hdim hstraight with ⟨hu, hc, ha⟩
  refine ⟨?_, ?_, fun M hM ↦ not_isEndoCommutative_of_mem_S'CommSet hM, ?_, ?_⟩
  · rw [hu]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨M, rfl | rfl, hφ⟩
      · exact Or.inl hφ
      · exact Or.inr hφ
    · rintro (hφ | hφ)
      · exact ⟨S7, Or.inl rfl, hφ⟩
      · exact ⟨S11, Or.inr rfl, hφ⟩
  · rw [hc]
    constructor
    · rintro ⟨M, hM, hφ⟩
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hS'
      · exact Or.inl ⟨4, by decide, by decide, hφ⟩
      · exact Or.inl ⟨5, by decide, by decide, hφ⟩
      · exact Or.inl ⟨6, by decide, by decide, hφ⟩
      · exact Or.inl ⟨7, by decide, by decide, hφ⟩
      · exact Or.inl ⟨8, by decide, by decide, hφ⟩
      · exact Or.inl ⟨9, by decide, by decide, hφ⟩
      · exact Or.inl ⟨10, by decide, by decide, hφ⟩
      · exact Or.inr ⟨M, hS', hφ⟩
    · rintro (⟨i, hi1, hi2, hφ⟩ | ⟨M, hS', hφ⟩)
      · fin_cases i <;> simp at hi1 hi2
        · exact ⟨S5, by decide, hφ⟩
        · exact ⟨S6, by decide, hφ⟩
        · exact ⟨S7, by decide, hφ⟩
        · exact ⟨S8, by decide, hφ⟩
        · exact ⟨S9, by decide, hφ⟩
        · exact ⟨S10, by decide, hφ⟩
        · exact ⟨S11, by decide, hφ⟩
      · exact ⟨M, Finset.mem_union_right _ hS', hφ⟩
  · rw [ha]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨M, rfl | rfl | rfl | rfl, hφ⟩
      · exact Or.inl hφ
      · exact Or.inr (Or.inl hφ)
      · exact Or.inr (Or.inr (Or.inl hφ))
      · exact Or.inr (Or.inr (Or.inr hφ))
    · rintro (hφ | hφ | hφ | hφ)
      · exact ⟨S7, Or.inl rfl, hφ⟩
      · exact ⟨S8, Or.inr (Or.inl rfl), hφ⟩
      · exact ⟨S10, Or.inr (Or.inr (Or.inl rfl)), hφ⟩
      · exact ⟨S'10, Or.inr (Or.inr (Or.inr rfl)), hφ⟩
  · intro hassoc
    rcases ha.mp hassoc with ⟨M, hM, ⟨φ⟩⟩
    have hM' : M ∈ ({S7, S8, S10, S11} : Finset StructMat) := by
      simpa [S'10_eq_S11] using hM
    have hcommM : IsCommutativeMul (AlgOfMat M) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM'
      rcases hM' with rfl | rfl | rfl | rfl <;>
        exact (isCommutativeMul_straightAlg_iff _ _ _ _ _ _).mpr (by decide)
    have hecM : IsEndoCommutative (AlgOfMat M) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM'
      rcases hM' with rfl | rfl | rfl | rfl <;>
        exact (mem_ecsSet_isEndoCommutative_and_isStraight (by decide)).1
    exact ⟨(isCommutativeMul_congr φ).mpr hcommM, (isEndoCommutative_congr φ).mpr hecM⟩

end Papers.arxiv_2211_04015
