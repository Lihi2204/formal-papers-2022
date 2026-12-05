module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Markhinina, T. Nasybullov, "Verbal
   quandles with one parameter", arXiv:2204.11308 (v1), https://arxiv.org/abs/2204.11308.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11308.Classification
public import Papers.arxiv_2204_11308.Reduction

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Main Verbal Quandle Classification Theorems and Formal Counterexamples

This module establishes the main classification results of Markhinina--Nasybullov
(`arXiv:2204.11308v1`) together with explicit formal disproofs and sharp repairs for the source
statement discrepancies, formalized in Lean with standard axioms.

Specifically, we establish:
1. **Repaired one-parameter classification**: `theorem2_repaired_iff` and
   `theorem2_repaired_forward`, proving that $W \in F(x, y, z)$ induces a quandle operation
   $a *_{W, c} b = W(a, b, c)$ for all groups $G$ and $c \in G$ if and only if $W$ lies in the
   six explicit families (with $k \ge 1$ powers in the shifted-conjugation branches).
2. **Parameter-free classification**: `theorem1_verbrack` and
   `verbalOp₀_isQuandleOp_forall_iff`, deduced directly from `theorem2_repaired_forward`.
3. **Repaired $n$-parameter classification and Yang--Baxter corollaries**: `theorem3_repaired_iff`,
   `theorem3_repaired_forward`, `isNondegenerateYBESolution_of_repaired_theorem2_family`, and
   `bijective_quandleBraiding_of_repaired_theorem2_family`.
4. **Formal counterexamples and disproofs**: `zSyllableCount` (`|A|_c`),
   `not_theorem2_literal_claim`, `not_case5_literal_claim`, `not_theorem3_literal_neg_exponent`,
   `not_theorem3_literal_power_ge_two`, and `not_theorem3_literal_claim`.
5. **Non-vacuity on `Equiv.Perm (Fin 4)`**: `nonvacuous_verbalOp₁_perm_fin4` and
   `nonvacuous_verbalOpN_perm_fin4` witnessing all requirements of the repaired one-parameter and
   $n$-parameter quandle classifications and non-degenerate Yang--Baxter braidings on a concrete
   non-abelian finite group.

## Main declarations

- `Papers.arxiv_2204_11308.leftParamWord_of_zero_zpow`,
  `Papers.arxiv_2204_11308.rightParamWord_of_zero_zpow`,
  `Papers.arxiv_2204_11308.shiftedConjWord_of_zero_zpow`: explicit one-parameter evaluations.
- `Papers.arxiv_2204_11308.theorem2_repaired_iff`,
  `Papers.arxiv_2204_11308.theorem2_repaired_forward`: sharp classification of verbal quandles
  with one parameter.
- `Papers.arxiv_2204_11308.theorem1_verbrack`,
  `Papers.arxiv_2204_11308.verbalOp₀_isQuandleOp_forall_iff`: zero-parameter classification
  deduced from the repaired one-parameter theorem.
- `Papers.arxiv_2204_11308.theorem3_repaired_iff`,
  `Papers.arxiv_2204_11308.theorem3_repaired_forward`,
  `Papers.arxiv_2204_11308.isNondegenerateYBESolution_of_repaired_theorem2_family`,
  `Papers.arxiv_2204_11308.bijective_quandleBraiding_of_repaired_theorem2_family`: repaired
  $n$-parameter classification and bijective non-degenerate set-theoretic Yang--Baxter solutions.
- `Papers.arxiv_2204_11308.countTrueRuns`,
  `Papers.arxiv_2204_11308.zSyllableCount` (`zSyllableCount_def`): reduced $c$-syllable count
  $|A|_c$ in $F(a, b, c, d)$.
- `Papers.arxiv_2204_11308.not_theorem2_literal_claim`,
  `Papers.arxiv_2204_11308.not_case5_literal_claim`,
  `Papers.arxiv_2204_11308.not_theorem3_literal_neg_exponent`,
  `Papers.arxiv_2204_11308.not_theorem3_literal_power_ge_two`,
  `Papers.arxiv_2204_11308.not_theorem3_literal_claim`: disproofs of the literal omissions in
  Theorems 2, 3, and Section 2 Case 5.
- `Papers.arxiv_2204_11308.nonvacuous_verbalOp₁_perm_fin4`,
  `Papers.arxiv_2204_11308.nonvacuous_verbalOpN_perm_fin4`: non-vacuity checks on
  `Equiv.Perm (Fin 4)`.

## Source correspondence

`main.tex`:
- Section 1, Theorem 1  (lines 68--73) and deduction remark (line 89):
  `theorem1_verbrack`, `verbalOp₀_isQuandleOp_forall_iff`.
- Section 1, Theorem 2  (lines 79--88) and Yang--Baxter application (lines 55--59,
  89): `theorem2_repaired_iff`, `theorem2_repaired_forward`,
  `isNondegenerateYBESolution_of_repaired_theorem2_family`,
  `bijective_quandleBraiding_of_repaired_theorem2_family`, `not_theorem2_literal_claim`.
- Section 2, Case 5 (lines 327--333): `zSyllableCount`, `not_case5_literal_claim`.
- Section 3, Theorem 3 (lines 336--347): `theorem3_repaired_iff`, `theorem3_repaired_forward`,
  `not_theorem3_literal_neg_exponent`, `not_theorem3_literal_power_ge_two`,
  `not_theorem3_literal_claim`.

## Formalization notes

1. `main.tex` Theorem 2 (, lines 79--88) and Case 5 (lines 327--333) omit the
   $k \ge 2$ repeating families $(y z^{-s})^k x (y^{-1} z^s)^k$ and $(z^{-s} y^{-1})^k x (z^s y)^k$
   (`not_theorem2_literal_claim`, `not_case5_literal_claim`); `theorem2_repaired_iff` repairs the
   statement by allowing $1 \le k$ ($k \in \mathbb{N}$) in branches (4) and (5).
2. `main.tex` Section 3 unlabelled Theorem 3 (lines 336--347) prints $n \in \mathbb{N}$ instead of
   $s \in \mathbb{Z}$ in branch (2) (`not_theorem3_literal_neg_exponent`) and omits $k \ge 2$
   powers in branches (3) and (6) (`not_theorem3_literal_power_ge_two`); `theorem3_repaired_iff`
   establishes the repaired equivalence for all $n \in \mathbb{N}$.
-/

public section

namespace Papers.arxiv_2204_11308

open PaperLib

/-! ### Section 1: Explicit One-Parameter Word Identifications and Repaired Theorem 2 -/

private theorem exists_zpow_of_freeGroup_fin_one (u : FreeGroup (Fin 1)) :
    ∃ s : ℤ, u = FreeGroup.of 0 ^ s := by
  induction u with
  | one => exact ⟨0, by simp⟩
  | of i => fin_cases i; exact ⟨1, by simp⟩
  | inv_of i _ => fin_cases i; exact ⟨-1, by simp⟩
  | mul _ _ hx hy =>
    obtain ⟨s₁, rfl⟩ := hx; obtain ⟨s₂, rfl⟩ := hy
    exact ⟨s₁ + s₂, (zpow_add _ s₁ s₂).symm⟩

/-- Specialization of `leftParamWord` at $u = z^s \in \mathrm{FreeGroup}(\mathrm{Fin}\,1)$ to
$y z^{-s} y^{-1} x z^s$. -/
theorem leftParamWord_of_zero_zpow (s : ℤ) :
    leftParamWord (FreeGroup.of 0 ^ s) =
      genY 1 * genZ ^ (-s) * (genY 1)⁻¹ * genX 1 * genZ ^ s := by
  rw [leftParamWord_def, map_zpow, paramEmbed_one_of_zero, zpow_neg]

/-- Specialization of `rightParamWord` at $u = z^s \in \mathrm{FreeGroup}(\mathrm{Fin}\,1)$ to
$z^{-s} x y^{-1} z^s y$. -/
theorem rightParamWord_of_zero_zpow (s : ℤ) :
    rightParamWord (FreeGroup.of 0 ^ s) =
      genZ ^ (-s) * genX 1 * (genY 1)⁻¹ * genZ ^ s * genY 1 := by
  rw [rightParamWord_def, map_zpow, paramEmbed_one_of_zero, zpow_neg]

/-- Specialization of `shiftedConjWord` at $u = z^s \in \mathrm{FreeGroup}(\mathrm{Fin}\,1)$ to
$(y z^{-s})^k x (y^{-1} z^s)^k$. -/
theorem shiftedConjWord_of_zero_zpow (s k : ℤ) :
    shiftedConjWord (FreeGroup.of 0 ^ s) k =
      (genY 1 * genZ ^ (-s)) ^ k * genX 1 * ((genY 1)⁻¹ * genZ ^ s) ^ k := by
  rw [shiftedConjWord_def, map_zpow, paramEmbed_one_of_zero, zpow_neg]

private theorem altRightNatPow_of_zero_zpow (s : ℤ) (k : ℕ) :
    ((paramEmbed 1 (FreeGroup.of 0 ^ s))⁻¹ * (genY 1)⁻¹) ^ k * genX 1 *
        (paramEmbed 1 (FreeGroup.of 0 ^ s) * genY 1) ^ k =
      (genZ ^ (-s) * (genY 1)⁻¹) ^ k * genX 1 * (genZ ^ s * genY 1) ^ k := by
  rw [map_zpow, paramEmbed_one_of_zero, zpow_neg]

/-- Repaired classification of verbal quandles with one parameter (`arXiv:2204.11308v1`,
Theorem 2, ): a word $W \in F(x, y, z) = \mathrm{FreeGroup}(\mathrm{Fin}\,3)$
satisfies `IsQuandleOp (verbalOp₁ W c)` for every group $G$ in universe `u` and every $c \in G$ if
and only if $W$ lies in one of the six explicit families, with exponent $1 \le k$ ($k \in
\mathbb{N}$) in the shifted-conjugation branches (4) and (5). -/
theorem theorem2_repaired_iff.{u} (W : FreeGroup (Fin 3)) :
    (∀ (G : Type u) [Group G] (c : G), IsQuandleOp (verbalOp₁ W c)) ↔
      W = genY 1 * (genX 1)⁻¹ * genY 1 ∨
      (∃ s : ℤ, W = (genY 1) ^ (-s) * genX 1 * (genY 1) ^ s) ∨
      (∃ s : ℤ, W = genY 1 * genZ ^ (-s) * (genY 1)⁻¹ * genX 1 * genZ ^ s) ∨
      (∃ (s : ℤ) (k : ℕ), 1 ≤ k ∧
        W = (genY 1 * genZ ^ (-s)) ^ k * genX 1 * ((genY 1)⁻¹ * genZ ^ s) ^ k) ∨
      (∃ (s : ℤ) (k : ℕ), 1 ≤ k ∧
        W = (genZ ^ (-s) * (genY 1)⁻¹) ^ k * genX 1 * (genZ ^ s * genY 1) ^ k) ∨
      (∃ s : ℤ, W = genZ ^ (-s) * genX 1 * (genY 1)⁻¹ * genZ ^ s * genY 1) := by
  constructor
  · intro h
    obtain ⟨ε, w, hε, rfl⟩ := exists_generalWord_of_isQuandleOp_verbalOp₁_forall.{u} W h
    have hN : ∀ (G : Type u) [Group G] (c : Fin 1 → G),
        IsQuandleOp (verbalOpN (generalWord ε w) c) := fun G _ c ↦ by
      rw [verbalOpN_fin_one]; exact h G (c 0)
    rcases generalWord_isQuandleOp_forall_classification.{u} ε w hε hN with
      h1 | ⟨s, h2⟩ | ⟨u, k, _, h3⟩ | ⟨u, h4⟩ | ⟨u, h5⟩ | ⟨u, k, _, h6⟩
    · exact Or.inl (h1.trans (coreWord_def 1))
    · exact Or.inr (Or.inl ⟨s, h2.trans (conjPowerWord_def 1 s)⟩)
    · obtain ⟨s, rfl⟩ := exists_zpow_of_freeGroup_fin_one u
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨s, k, ?_, ?_⟩)))
      · exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by omega))
      · rw [h3, shiftedConjWord_of_zero_zpow, zpow_natCast, zpow_natCast]
    · obtain ⟨s, rfl⟩ := exists_zpow_of_freeGroup_fin_one u
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, h4.trans (rightParamWord_of_zero_zpow s)⟩))))
    · obtain ⟨s, rfl⟩ := exists_zpow_of_freeGroup_fin_one u
      exact Or.inr (Or.inr (Or.inl ⟨s, h5.trans (leftParamWord_of_zero_zpow s)⟩))
    · obtain ⟨s, rfl⟩ := exists_zpow_of_freeGroup_fin_one u
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, k, ?_, ?_⟩))))
      · exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by omega))
      · rw [h6, altRightNatPow_of_zero_zpow]
  · intro h G _ c
    rw [← verbalOpN_one_eq_verbalOp₁]
    rcases h with rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨s, k, _, rfl⟩ | ⟨s, k, _, rfl⟩ | ⟨s, rfl⟩
    · simpa only [coreWord_def] using isQuandleOp_verbalOpN_coreWord (n := 1) ![c]
    · simpa only [conjPowerWord_def] using isQuandleOp_verbalOpN_conjPowerWord (n := 1) s ![c]
    · rw [← leftParamWord_of_zero_zpow s]
      exact isQuandleOp_verbalOpN_leftParamWord (FreeGroup.of 0 ^ s) ![c]
    · rw [← zpow_natCast (genY 1 * genZ ^ (-s)), ← zpow_natCast ((genY 1)⁻¹ * genZ ^ s),
        ← shiftedConjWord_of_zero_zpow s (k : ℤ)]
      exact isQuandleOp_verbalOpN_shiftedConjWord (FreeGroup.of 0 ^ s) (k : ℤ) ![c]
    · rw [← altRightNatPow_of_zero_zpow s k]
      exact isQuandleOp_verbalOpN_altRightNatPow (FreeGroup.of 0 ^ s) k ![c]
    · rw [← rightParamWord_of_zero_zpow s]
      exact isQuandleOp_verbalOpN_rightParamWord (FreeGroup.of 0 ^ s) ![c]

/-- Forward direction of the repaired one-parameter classification (`theorem2_repaired_iff`). -/
theorem theorem2_repaired_forward.{u} (W : FreeGroup (Fin 3))
    (h : ∀ (G : Type u) [Group G] (c : G), IsQuandleOp (verbalOp₁ W c)) :
    W = genY 1 * (genX 1)⁻¹ * genY 1 ∨
    (∃ s : ℤ, W = (genY 1) ^ (-s) * genX 1 * (genY 1) ^ s) ∨
    (∃ s : ℤ, W = genY 1 * genZ ^ (-s) * (genY 1)⁻¹ * genX 1 * genZ ^ s) ∨
    (∃ (s : ℤ) (k : ℕ), 1 ≤ k ∧
      W = (genY 1 * genZ ^ (-s)) ^ k * genX 1 * ((genY 1)⁻¹ * genZ ^ s) ^ k) ∨
    (∃ (s : ℤ) (k : ℕ), 1 ≤ k ∧
      W = (genZ ^ (-s) * (genY 1)⁻¹) ^ k * genX 1 * (genZ ^ s * genY 1) ^ k) ∨
    (∃ s : ℤ, W = genZ ^ (-s) * genX 1 * (genY 1)⁻¹ * genZ ^ s * genY 1) :=
  (theorem2_repaired_iff.{u} W).mp h

/-! ### Section 2: Parameter-Free Classification (Theorem 1, ) -/

private def killZHom : FreeGroup (Fin 3) →* FreeGroup (Fin 2) :=
  FreeGroup.lift ![FreeGroup.of 0, FreeGroup.of 1, 1]

private theorem killZHom_castSucc (w : FreeGroup (Fin 2)) :
    killZHom (FreeGroup.map Fin.castSucc w) = w := by
  have hhom : killZHom.comp (FreeGroup.map Fin.castSucc) = MonoidHom.id (FreeGroup (Fin 2)) := by
    ext i; fin_cases i <;> simp [killZHom]
  exact DFunLike.congr_fun hhom w

/-- Classification of parameter-free verbal quandles (`arXiv:2204.11308v1`, Theorem 1,
), deduced directly from the repaired one-parameter theorem
`theorem2_repaired_forward` by setting $z = 1$. -/
theorem theorem1_verbrack.{u} (w : FreeGroup (Fin 2))
    (h : ∀ (G : Type u) [Group G], IsQuandleOp (verbalOp₀ w (G := G))) :
    w = genY 0 * (genX 0)⁻¹ * genY 0 ∨
      ∃ s : ℤ, w = (genY 0) ^ (-s) * genX 0 * (genY 0) ^ s := by
  have h₁ : ∀ (G : Type u) [Group G] (c : G),
      IsQuandleOp (verbalOp₁ (FreeGroup.map Fin.castSucc w) c) := fun G _ c ↦ by
    have hop : verbalOp₁ (FreeGroup.map Fin.castSucc w) c = verbalOp₀ w := by
      ext a b; rw [verbalOp₁_def, verbalOp₀_def]
      have hhom : (FreeGroup.lift ![a, b, c]).comp (FreeGroup.map Fin.castSucc) =
          FreeGroup.lift ![a, b] := by ext i; fin_cases i <;> rfl
      exact DFunLike.congr_fun hhom w
    exact hop ▸ h G
  have h2 := theorem2_repaired_forward.{u} (FreeGroup.map Fin.castSucc w) h₁
  have hkX : killZHom (genX 1) = genX 0 := by simp [killZHom, genX_def]
  have hkY : killZHom (genY 1) = genY 0 := by simp [killZHom, genY_def]
  have hkZ : killZHom genZ = 1 := by simp [killZHom, genZ_def]
  rcases h2 with h2 | ⟨s, h2⟩ | ⟨s, h2⟩ | ⟨s, k, _, h2⟩ | ⟨s, k, _, h2⟩ | ⟨s, h2⟩
  · refine Or.inl ?_
    simpa only [killZHom_castSucc, map_mul, map_inv, hkX, hkY] using congrArg killZHom h2
  · refine Or.inr ⟨s, ?_⟩
    simpa only [killZHom_castSucc, map_mul, map_zpow, hkX, hkY] using congrArg killZHom h2
  · refine Or.inr ⟨0, ?_⟩
    have hm := congrArg killZHom h2
    simp only [killZHom_castSucc, map_mul, map_zpow, map_inv, hkX, hkY, hkZ, one_zpow,
      mul_one] at hm
    simpa [mul_inv_cancel_left] using hm
  · refine Or.inr ⟨-(k : ℤ), ?_⟩
    have hm := congrArg killZHom h2
    simp only [killZHom_castSucc, map_mul, map_pow, map_zpow, map_inv, hkX, hkY, hkZ, one_zpow,
      mul_one] at hm
    simpa [← zpow_natCast] using hm
  · refine Or.inr ⟨(k : ℤ), ?_⟩
    have hm := congrArg killZHom h2
    simp only [killZHom_castSucc, map_mul, map_pow, map_zpow, map_inv, hkX, hkY, hkZ, one_zpow,
      one_mul] at hm
    simpa [← zpow_natCast, zpow_neg] using hm
  · refine Or.inr ⟨0, ?_⟩
    have hm := congrArg killZHom h2
    simp only [killZHom_castSucc, map_mul, map_zpow, map_inv, hkX, hkY, hkZ, one_zpow, one_mul,
      mul_one] at hm
    simpa [mul_assoc, inv_mul_cancel_right] using hm

/-- Full equivalence form of the zero-parameter verbal quandle classification
(`arXiv:2204.11308v1`, Theorem 1, ). -/
theorem verbalOp₀_isQuandleOp_forall_iff.{u} (w : FreeGroup (Fin 2)) :
    (∀ (G : Type u) [Group G], IsQuandleOp (verbalOp₀ w (G := G))) ↔
      w = genY 0 * (genX 0)⁻¹ * genY 0 ∨
        ∃ s : ℤ, w = (genY 0) ^ (-s) * genX 0 * (genY 0) ^ s := by
  constructor
  · exact theorem1_verbrack.{u} w
  · intro h G _
    rcases h with rfl | ⟨s, rfl⟩
    · simpa only [coreWord_def] using isQuandleOp_verbalOp₀_coreWord (G := G)
    · simpa only [conjPowerWord_def] using isQuandleOp_verbalOp₀_conjPowerWord s (G := G)

/-! ### Section 3: Repaired $n$-Parameter Theorem 3 and Yang--Baxter Solutions -/

/-- Repaired $n$-parameter verbal quandle classification (`arXiv:2204.11308v1`, Section 3,
unlabelled Theorem 3, lines 336--347): a word $W \in F(x, y, z_1, \dots, z_n)$ induces a quandle
operation for every group $G$ in universe `u` and parameter tuple $c : \mathrm{Fin}\,n \to G$ if
and only if $W$ lies in one of the six families with integer exponents $s \in \mathbb{Z}$ in
branch (2) and powers $1 \le k$ ($k \in \mathbb{N}$) in branches (3) and (6). -/
theorem theorem3_repaired_iff.{u} (n : ℕ) (W : FreeGroup (Fin (n + 2))) :
    (∀ (G : Type u) [Group G] (c : Fin n → G), IsQuandleOp (verbalOpN W c)) ↔
      W = coreWord n ∨
      (∃ s : ℤ, W = conjPowerWord n s) ∨
      (∃ (u : FreeGroup (Fin n)) (k : ℕ), 1 ≤ k ∧ W = shiftedConjWord u k) ∨
      (∃ u : FreeGroup (Fin n), W = rightParamWord u) ∨
      (∃ u : FreeGroup (Fin n), W = leftParamWord u) ∨
      (∃ (u : FreeGroup (Fin n)) (k : ℕ), 1 ≤ k ∧
        W = ((paramEmbed n u)⁻¹ * (genY n)⁻¹) ^ k * genX n * (paramEmbed n u * genY n) ^ k) := by
  constructor
  · intro h
    obtain ⟨ε, w, hε, rfl⟩ := exists_generalWord_of_isQuandleOp_forall.{u} W h
    exact generalWord_isQuandleOp_forall_classification.{u} ε w hε h
  · intro h G _ c
    rcases h with rfl | ⟨s, rfl⟩ | ⟨u, k, _, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, k, _, rfl⟩
    · exact isQuandleOp_verbalOpN_coreWord c
    · exact isQuandleOp_verbalOpN_conjPowerWord s c
    · exact isQuandleOp_verbalOpN_shiftedConjWord u (k : ℤ) c
    · exact isQuandleOp_verbalOpN_rightParamWord u c
    · exact isQuandleOp_verbalOpN_leftParamWord u c
    · exact isQuandleOp_verbalOpN_altRightNatPow u k c

/-- Forward direction of the repaired $n$-parameter classification (`theorem3_repaired_iff`). -/
theorem theorem3_repaired_forward.{u} (n : ℕ) (W : FreeGroup (Fin (n + 2)))
    (h : ∀ (G : Type u) [Group G] (c : Fin n → G), IsQuandleOp (verbalOpN W c)) :
    W = coreWord n ∨
    (∃ s : ℤ, W = conjPowerWord n s) ∨
    (∃ (u : FreeGroup (Fin n)) (k : ℕ), 1 ≤ k ∧ W = shiftedConjWord u k) ∨
    (∃ u : FreeGroup (Fin n), W = rightParamWord u) ∨
    (∃ u : FreeGroup (Fin n), W = leftParamWord u) ∨
    (∃ (u : FreeGroup (Fin n)) (k : ℕ), 1 ≤ k ∧
      W = ((paramEmbed n u)⁻¹ * (genY n)⁻¹) ^ k * genX n * (paramEmbed n u * genY n) ^ k) :=
  (theorem3_repaired_iff.{u} n W).mp h

/-- Any word $W \in F(x, y, z)$ in the repaired Theorem 2 families generates a non-degenerate
set-theoretic solution `quandleBraiding (verbalOp₁ W c)` of the Yang--Baxter equation on every
group $G$ and parameter $c \in G$. -/
theorem isNondegenerateYBESolution_of_repaired_theorem2_family (W : FreeGroup (Fin 3))
    (hW : W = genY 1 * (genX 1)⁻¹ * genY 1 ∨
      (∃ s : ℤ, W = (genY 1) ^ (-s) * genX 1 * (genY 1) ^ s) ∨
      (∃ s : ℤ, W = genY 1 * genZ ^ (-s) * (genY 1)⁻¹ * genX 1 * genZ ^ s) ∨
      (∃ (s : ℤ) (k : ℕ), 1 ≤ k ∧
        W = (genY 1 * genZ ^ (-s)) ^ k * genX 1 * ((genY 1)⁻¹ * genZ ^ s) ^ k) ∨
      (∃ (s : ℤ) (k : ℕ), 1 ≤ k ∧
        W = (genZ ^ (-s) * (genY 1)⁻¹) ^ k * genX 1 * (genZ ^ s * genY 1) ^ k) ∨
      (∃ s : ℤ, W = genZ ^ (-s) * genX 1 * (genY 1)⁻¹ * genZ ^ s * genY 1))
    (G : Type*) [Group G] (c : G) :
    YangBaxter.IsNondegenerateYBESolution (quandleBraiding (verbalOp₁ W c)) :=
  isNondegenerateYBESolution_quandleBraiding_of_isQuandleOp
    ((theorem2_repaired_iff W).mpr hW G c)

/-- Any word $W \in F(x, y, z)$ in the repaired Theorem 2 families generates a bijective braiding
`quandleBraiding (verbalOp₁ W c)` on $G \times G$ for every group $G$ and parameter $c \in G$. -/
theorem bijective_quandleBraiding_of_repaired_theorem2_family (W : FreeGroup (Fin 3))
    (hW : W = genY 1 * (genX 1)⁻¹ * genY 1 ∨
      (∃ s : ℤ, W = (genY 1) ^ (-s) * genX 1 * (genY 1) ^ s) ∨
      (∃ s : ℤ, W = genY 1 * genZ ^ (-s) * (genY 1)⁻¹ * genX 1 * genZ ^ s) ∨
      (∃ (s : ℤ) (k : ℕ), 1 ≤ k ∧
        W = (genY 1 * genZ ^ (-s)) ^ k * genX 1 * ((genY 1)⁻¹ * genZ ^ s) ^ k) ∨
      (∃ (s : ℤ) (k : ℕ), 1 ≤ k ∧
        W = (genZ ^ (-s) * (genY 1)⁻¹) ^ k * genX 1 * (genZ ^ s * genY 1) ^ k) ∨
      (∃ s : ℤ, W = genZ ^ (-s) * genX 1 * (genY 1)⁻¹ * genZ ^ s * genY 1))
    (G : Type*) [Group G] (c : G) :
    Function.Bijective (quandleBraiding (verbalOp₁ W c)) :=
  bijective_quandleBraiding_of_isQuandleOp ((theorem2_repaired_iff W).mpr hW G c)

/-! ### Section 4: Reduced $c$-Syllable Count and Formal Literal-Statement Disproofs -/

/-- Number of maximal contiguous `true`-runs in a boolean list. -/
@[expose] def countTrueRuns : List Bool → ℕ
  | [] => 0
  | false :: xs => countTrueRuns xs
  | [true] => 1
  | true :: true :: xs => countTrueRuns (true :: xs)
  | true :: false :: xs => 1 + countTrueRuns xs

/-- Evaluation of `countTrueRuns` on the empty list. -/
@[simp, grind =] theorem countTrueRuns_nil : countTrueRuns [] = 0 := rfl

/-- Evaluation of `countTrueRuns` on `false :: xs`. -/
@[simp, grind =] theorem countTrueRuns_false (xs : List Bool) :
    countTrueRuns (false :: xs) = countTrueRuns xs := rfl

/-- Evaluation of `countTrueRuns` on `[true]`. -/
@[simp, grind =] theorem countTrueRuns_singleton_true : countTrueRuns [true] = 1 := rfl

/-- Evaluation of `countTrueRuns` on `true :: true :: xs`. -/
@[simp, grind =] theorem countTrueRuns_true_true (xs : List Bool) :
    countTrueRuns (true :: true :: xs) = countTrueRuns (true :: xs) := rfl

/-- Evaluation of `countTrueRuns` on `true :: false :: xs`. -/
@[simp, grind =] theorem countTrueRuns_true_false (xs : List Bool) :
    countTrueRuns (true :: false :: xs) = 1 + countTrueRuns xs := rfl

/-- Number $|A|_c$ of syllables that are powers of the third generator $c = \mathrm{of}\,2$ in the
reduced form of $A \in F(a, b, c, d) = \mathrm{FreeGroup}(\mathrm{Fin}\,4)$. -/
@[expose] def zSyllableCount (A : FreeGroup (Fin 4)) : ℕ :=
  countTrueRuns (A.toWord.map fun l ↦ decide (l.1 = 2))

/-- Definitional equality for `zSyllableCount`. -/
theorem zSyllableCount_def (A : FreeGroup (Fin 4)) :
    zSyllableCount A = countTrueRuns (A.toWord.map fun l ↦ decide (l.1 = 2)) := rfl

private theorem toWord_paramToYZ {n : ℕ} (u : FreeGroup (Fin n)) :
    (paramToYZ n u).toWord = u.toWord.map fun p ↦ (p.1.succ, p.2) := by
  have hred : FreeGroup.IsReduced (u.toWord.map fun p ↦ (p.1.succ, p.2)) := by
    rw [FreeGroup.IsReduced, List.isChain_map]
    exact FreeGroup.isReduced_toWord.imp fun _ _ h hab ↦ h (Fin.succ_injective _ hab)
  conv_lhs =>
    rw [← FreeGroup.mk_toWord (x := u), paramToYZ_def, FreeGroup.map.mk, FreeGroup.toWord_mk,
      hred.reduce_eq]

private theorem countBoolRuns_true_false_rep_true (k : ℕ) (hk : 0 < k) :
    countBoolRuns (true :: (List.replicate k false ++ [true])) = 3 := by
  cases k with
  | zero => omega
  | succ m =>
    rw [List.replicate_succ, List.cons_append]
    rw [countBoolRuns_cons_cons, show (true == false) = false by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    suffices ∀ j : ℕ, countBoolRuns (false :: (List.replicate j false ++ [true])) = 2 by
      have := this m; omega
    intro j; induction j with
    | zero => rfl
    | succ j' ihj =>
      rw [List.replicate_succ, List.cons_append]
      rw [countBoolRuns_cons_cons, show (false == false) = true by decide]
      simp only [↓reduceIte, Nat.zero_add]
      exact ihj

private theorem yzSyllableLength_inv_y_mul_param_mul_y_le_three {n : ℕ}
    (u : FreeGroup (Fin n)) :
    yzSyllableLength ((FreeGroup.of 0 : FreeGroup (Fin (n + 1)))⁻¹ * paramToYZ n u *
      FreeGroup.of 0) ≤ 3 := by
  by_cases hu : u = 1
  · simp [hu]
  · set L := (paramToYZ n u).toWord
    have hL_ne : L ≠ [] := by
      simp [L, FreeGroup.toWord_eq_nil_iff, (paramToYZ_injective n).eq_iff' (map_one _), hu]
    have hL_ne0 : ∀ l ∈ L, l.1 ≠ 0 := by
      intro l hl; rw [show L = u.toWord.map fun p ↦ (p.1.succ, p.2) from toWord_paramToYZ u,
        List.mem_map] at hl
      obtain ⟨p, _, rfl⟩ := hl; exact Fin.succ_ne_zero p.1
    have hL_red : FreeGroup.IsReduced L := FreeGroup.isReduced_toWord
    have hred1 : FreeGroup.IsReduced (L ++ [(0, true)]) :=
      List.isChain_append.mpr ⟨hL_red, List.isChain_singleton _, fun x hx y hy hxy ↦ by
        have hy0 : y.1 = 0 := by
          simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
          exact (congrArg Prod.fst hy).symm
        exact absurd (hxy.trans hy0) (hL_ne0 x (List.mem_of_mem_getLast? hx))⟩
    have hred2 : FreeGroup.IsReduced ([(0, false)] ++ (L ++ [(0, true)])) :=
      List.isChain_append.mpr ⟨List.isChain_singleton _, hred1, fun x hx y hy hxy ↦ by
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx; subst hx
        have hy_mem : y ∈ L := by
          rcases List.exists_cons_of_ne_nil hL_ne with ⟨hd, tl, hcons⟩
          rw [hcons, List.cons_append] at hy
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          rw [← hy, hcons]; exact List.mem_cons_self
        exact absurd hxy.symm (hL_ne0 y hy_mem)⟩
    have hword : ((FreeGroup.of 0 : FreeGroup (Fin (n + 1)))⁻¹ * paramToYZ n u *
        FreeGroup.of 0).toWord = [(0, false)] ++ (L ++ [(0, true)]) := by
      have hinv0 : (FreeGroup.of (0 : Fin (n + 1)))⁻¹ = FreeGroup.mk [(0, false)] := by
        rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
      have hmk : FreeGroup.mk ([(0, false)] ++ (L ++ [(0, true)])) =
          (FreeGroup.of 0 : FreeGroup (Fin (n + 1)))⁻¹ * paramToYZ n u * FreeGroup.of 0 := by
        rw [← List.append_assoc, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, FreeGroup.mk_toWord,
          ← hinv0]
        rfl
      rw [← hmk, FreeGroup.toWord_mk, hred2.reduce_eq]
    have hmap : L.map (fun l ↦ decide (l.1 = 0)) = List.replicate L.length false := by
      refine List.eq_replicate_iff.mpr ⟨by simp, fun b hb ↦ ?_⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb; exact decide_eq_false (hL_ne0 l hl)
    rw [yzSyllableLength_def, hword, List.map_append, List.map_append, hmap]
    simp only [List.map_cons, List.map_nil, decide_true, List.singleton_append]
    rw [countBoolRuns_true_false_rep_true L.length (List.length_pos_iff.mpr hL_ne)]

private theorem not_mem_literal_branches_of_length_gt_three {n : ℕ}
    {w₀ : FreeGroup (Fin (n + 1))} (hgt : 3 < yzSyllableLength w₀) :
    ¬ (generalWord 1 w₀ = coreWord n ∨
      (∃ s : ℤ, generalWord 1 w₀ = conjPowerWord n s) ∨
      (∃ u : FreeGroup (Fin n), generalWord 1 w₀ = shiftedConjWord u 1) ∨
      (∃ u : FreeGroup (Fin n), generalWord 1 w₀ = rightParamWord u) ∨
      (∃ u : FreeGroup (Fin n), generalWord 1 w₀ = leftParamWord u) ∨
      (∃ u : FreeGroup (Fin n), generalWord 1 w₀ =
        (paramEmbed n u)⁻¹ * (genY n)⁻¹ * genX n * paramEmbed n u * genY n)) := by
  intro h
  rcases h with h1 | ⟨s, h2⟩ | ⟨u, h3⟩ | ⟨u, h4⟩ | ⟨u, h5⟩ | ⟨u, h6⟩
  · exact generalWord_one_ne_coreWord w₀ h1
  · have hw : w₀ = FreeGroup.of 0 ^ s :=
      generalWord_one_injective n (by rw [h2, generalWord_of_zero_zpow, conjPowerWord_def]; group)
    have hle := yzSyllableLength_of_zero_zpow_le_one n s
    rw [← hw] at hle; omega
  · have hw : w₀ = (FreeGroup.of 0)⁻¹ * paramToYZ n u := generalWord_one_injective n <| by
      rw [h3, generalWord_def, shiftedConjWord_one, map_mul, map_inv, yzEmbed_of_zero,
        yzEmbed_paramToYZ]; group
    have hle := yzSyllableLength_inv_y_mul_param_le_two u
    rw [← hw] at hle; omega
  · have hw : w₀ = (FreeGroup.of 0)⁻¹ * paramToYZ n u * FreeGroup.of 0 :=
      generalWord_one_injective n <| by
        rw [h4, generalWord_def, rightParamWord_def, map_mul, map_mul, map_inv, yzEmbed_of_zero,
          yzEmbed_paramToYZ]; group
    have hle := yzSyllableLength_inv_y_mul_param_mul_y_le_three u
    rw [← hw] at hle; omega
  · have hw : w₀ = paramToYZ n u := generalWord_one_injective n <| by
      rw [h5, generalWord_def, leftParamWord_def, yzEmbed_paramToYZ]; group
    have hle := yzSyllableLength_paramToYZ_le_one u
    rw [← hw] at hle; omega
  · have hw : w₀ = paramToYZ n u * FreeGroup.of 0 := generalWord_one_injective n <| by
      rw [h6, generalWord_def, map_mul, yzEmbed_of_zero, yzEmbed_paramToYZ]; group
    have hle := yzSyllableLength_param_mul_y_le_two u
    rw [← hw] at hle; omega

/-- Formal disproof (under standard Lean axioms) of the literal statement of Theorem 2
(`arXiv:2204.11308v1`, , lines 79--88), witnessed by
$W_0 = (y z^{-1})^2 x (y^{-1} z)^2 = \mathrm{shiftedConjWord}(\mathrm{of}\,0, 2)$. -/
theorem not_theorem2_literal_claim.{u} :
    ¬ (∀ W : FreeGroup (Fin 3),
        (∀ (G : Type u) [Group G] (c : G), IsQuandleOp (verbalOp₁ W c)) →
        W = genY 1 * (genX 1)⁻¹ * genY 1 ∨
        (∃ s : ℤ, W = (genY 1) ^ (-s) * genX 1 * (genY 1) ^ s) ∨
        (∃ s : ℤ, W = genY 1 * genZ ^ (-s) * (genY 1)⁻¹ * genX 1 * genZ ^ s) ∨
        (∃ s : ℤ, W = genY 1 * genZ ^ (-s) * genX 1 * (genY 1)⁻¹ * genZ ^ s) ∨
        (∃ s : ℤ, W = genZ ^ (-s) * (genY 1)⁻¹ * genX 1 * genZ ^ s * genY 1) ∨
        (∃ s : ℤ, W = genZ ^ (-s) * genX 1 * (genY 1)⁻¹ * genZ ^ s * genY 1)) := by
  intro hlit
  let w₀ : FreeGroup (Fin 2) := ((FreeGroup.of 0)⁻¹ * paramToYZ 1 (FreeGroup.of 0)) ^ 2
  have hW₀ : shiftedConjWord (FreeGroup.of 0) 2 = generalWord 1 w₀ := by
    rw [generalWord_def, shiftedConjWord_def, map_pow, map_mul, map_inv, yzEmbed_of_zero,
      yzEmbed_paramToYZ, zpow_neg, zpow_one, zpow_one, zpow_ofNat, zpow_ofNat]
    simp only [sq]; group
  have hQ : ∀ (G : Type u) [Group G] (c : G),
      IsQuandleOp (verbalOp₁ (shiftedConjWord (FreeGroup.of 0) 2) c) := fun G _ c ↦ by
    rw [← verbalOpN_one_eq_verbalOp₁]; exact isQuandleOp_verbalOpN_shiftedConjWord _ 2 ![c]
  have hlen : 3 < yzSyllableLength w₀ := by
    rw [yzSyllableLength_inv_y_mul_param_pow (FreeGroup.of_ne_one 0) 2 (by decide)]; decide
  refine not_mem_literal_branches_of_length_gt_three hlen ?_
  rw [← hW₀]
  rcases hlit (shiftedConjWord (FreeGroup.of 0) 2) hQ with
    h1 | ⟨s, h2⟩ | ⟨s, h3⟩ | ⟨s, h4⟩ | ⟨s, h5⟩ | ⟨s, h6⟩
  · exact Or.inl (h1.trans (coreWord_def 1).symm)
  · exact Or.inr (Or.inl ⟨s, h2.trans (conjPowerWord_def 1 s).symm⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨FreeGroup.of 0 ^ s, h3.trans (leftParamWord_of_zero_zpow s).symm⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨FreeGroup.of 0 ^ s, by
      rw [h4, shiftedConjWord_of_zero_zpow, zpow_one, zpow_one, mul_assoc]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨FreeGroup.of 0 ^ s, by
      rw [h5, map_zpow, paramEmbed_one_of_zero, zpow_neg]⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨FreeGroup.of 0 ^ s, h6.trans (rightParamWord_of_zero_zpow s).symm⟩)))

/-- Formal disproof (under standard Lean axioms) of Section 2 Case 5 (`arXiv:2204.11308v1`,
lines 327--333): there exists $w \in F(y, z)$ with $|w| \ge 4$ (namely $w_0 = (y^{-1} z)^2$ of
syllabic length $4$) such that $W = y w^{-1} y^{-1} x w$ satisfies $(a *_{W, c} b) *_{W, c} d =
(a *_{W, c} d) *_{W, c} (b *_{W, c} d)$ in $F(a, b, c, d)$ (refuting the strict inequality
$|(a *_{W, c} b) *_{W, c} d|_c < |(a *_{W, c} d) *_{W, c} (b *_{W, c} d)|_c$) and induces a
quandle on every group $G$ and element $c \in G$. -/
theorem not_case5_literal_claim.{u} :
    ∃ w : FreeGroup (Fin 2), 4 ≤ yzSyllableLength w ∧
      let W := generalWord 1 w
      (let a : FreeGroup (Fin 4) := FreeGroup.of 0
       let b : FreeGroup (Fin 4) := FreeGroup.of 1
       let c : FreeGroup (Fin 4) := FreeGroup.of 2
       let d : FreeGroup (Fin 4) := FreeGroup.of 3
       verbalOp₁ W c (verbalOp₁ W c a b) d =
         verbalOp₁ W c (verbalOp₁ W c a d) (verbalOp₁ W c b d) ∧
       ¬ (zSyllableCount (verbalOp₁ W c (verbalOp₁ W c a b) d) <
           zSyllableCount (verbalOp₁ W c (verbalOp₁ W c a d) (verbalOp₁ W c b d)))) ∧
      (∀ (G : Type u) [Group G] (g : G), IsQuandleOp (verbalOp₁ W g)) := by
  let w₀ : FreeGroup (Fin 2) := ((FreeGroup.of 0)⁻¹ * paramToYZ 1 (FreeGroup.of 0)) ^ 2
  have hW_eq : generalWord 1 w₀ = shiftedConjWord (FreeGroup.of 0) 2 := by
    rw [generalWord_def, shiftedConjWord_def, map_pow, map_mul, map_inv, yzEmbed_of_zero,
      yzEmbed_paramToYZ, zpow_neg, zpow_one, zpow_one, zpow_ofNat, zpow_ofNat]
    simp only [sq]; group
  have hQ0 : IsQuandleOp (verbalOp₁ (generalWord 1 w₀) (FreeGroup.of 2 : FreeGroup (Fin 4))) := by
    rw [hW_eq, ← verbalOpN_one_eq_verbalOp₁]
    exact isQuandleOp_verbalOpN_shiftedConjWord _ 2 ![(FreeGroup.of 2 : FreeGroup (Fin 4))]
  have hQ : ∀ (G : Type u) [Group G] (g : G), IsQuandleOp (verbalOp₁ (generalWord 1 w₀) g) :=
    fun G _ g ↦ by
      rw [hW_eq, ← verbalOpN_one_eq_verbalOp₁]
      exact isQuandleOp_verbalOpN_shiftedConjWord _ 2 ![g]
  refine ⟨w₀, ?_, ⟨?_, ?_⟩, hQ⟩
  · rw [yzSyllableLength_inv_y_mul_param_pow (FreeGroup.of_ne_one 0) 2 (by decide)]
  · exact hQ0.right_distrib _ _ _
  · rw [hQ0.right_distrib]; exact Nat.lt_irrefl _

/-- Formal disproof (under standard Lean axioms) of the $\mathbb{N}$-exponent typo in branch (2) of
Theorem 3 (`arXiv:2204.11308v1`, line 341): $W = y^2 x y^{-2} = \mathrm{conjPowerWord}\,n\,(-2)$
induces a quandle on every group and tuple $c : \mathrm{Fin}\,n \to G$, yet cannot lie in any of
the six literal branches of Theorem 3 for any $n \in \mathbb{N}$ (even under either convention
$0 \in \mathbb{N}$ or $1 \le m$). -/
theorem not_theorem3_literal_neg_exponent.{u} (n : ℕ) :
    ¬ (∀ W : FreeGroup (Fin (n + 2)),
        (∀ (G : Type u) [Group G] (c : Fin n → G), IsQuandleOp (verbalOpN W c)) →
        W = coreWord n ∨
        (∃ m : ℕ, W = conjPowerWord n (m : ℤ)) ∨
        (∃ u : FreeGroup (Fin n), W = shiftedConjWord u 1) ∨
        (∃ u : FreeGroup (Fin n), W = rightParamWord u) ∨
        (∃ u : FreeGroup (Fin n), W = leftParamWord u) ∨
        (∃ u : FreeGroup (Fin n),
          W = (paramEmbed n u)⁻¹ * (genY n)⁻¹ * genX n * paramEmbed n u * genY n)) := by
  intro hlit
  have hQ : ∀ (G : Type u) [Group G] (c : Fin n → G),
      IsQuandleOp (verbalOpN (conjPowerWord n (-2)) c) :=
    fun G _ c ↦ isQuandleOp_verbalOpN_conjPowerWord (-2) c
  have hW₁_gen : conjPowerWord n (-2) = generalWord 1 (FreeGroup.of 0 ^ (-2 : ℤ)) := by
    rw [generalWord_def, conjPowerWord_def, map_zpow, yzEmbed_of_zero]; group
  let yProj : FreeGroup (Fin (n + 1)) →* Multiplicative ℤ :=
    FreeGroup.lift (Fin.cons (Multiplicative.ofAdd 1) (fun _ ↦ 1))
  have hy0 : yProj (FreeGroup.of 0) = Multiplicative.ofAdd 1 := FreeGroup.lift_apply_of
  have hyPar : ∀ u : FreeGroup (Fin n), yProj (paramToYZ n u) = 1 := fun u ↦
    DFunLike.congr_fun (by ext i; simp [paramToYZ_def, yProj] : yProj.comp _ = 1) u
  rcases hlit (conjPowerWord n (-2)) hQ with h1 | ⟨m, h2⟩ | ⟨u, h3⟩ | ⟨u, h4⟩ | ⟨u, h5⟩ | ⟨u, h6⟩
  · exact generalWord_one_ne_coreWord (FreeGroup.of 0 ^ (-2 : ℤ)) (hW₁_gen.symm.trans h1)
  · have hw : (FreeGroup.of 0 : FreeGroup (Fin (n + 1))) ^ (-2 : ℤ) = FreeGroup.of 0 ^ (m : ℤ) :=
      generalWord_one_injective n <| by
        calc generalWord 1 (FreeGroup.of 0 ^ (-2 : ℤ)) = conjPowerWord n (-2) := hW₁_gen.symm
          _ = conjPowerWord n (m : ℤ) := h2
          _ = generalWord 1 (FreeGroup.of 0 ^ (m : ℤ)) := by
              rw [generalWord_of_zero_zpow, conjPowerWord_def]; group
    have hp := congrArg (Multiplicative.toAdd ∘ yProj) hw
    simp only [Function.comp_apply, map_zpow, hy0, toAdd_zpow, toAdd_ofAdd, smul_eq_mul,
      mul_one] at hp
    omega
  · have hw : FreeGroup.of 0 ^ (-2 : ℤ) = (FreeGroup.of 0)⁻¹ * paramToYZ n u :=
      generalWord_one_injective n <| by
        calc generalWord 1 (FreeGroup.of 0 ^ (-2 : ℤ)) = conjPowerWord n (-2) := hW₁_gen.symm
          _ = shiftedConjWord u 1 := h3
          _ = generalWord 1 ((FreeGroup.of 0)⁻¹ * paramToYZ n u) := by
              rw [generalWord_def, shiftedConjWord_one, map_mul, map_inv, yzEmbed_of_zero,
                yzEmbed_paramToYZ]; group
    have hp := congrArg (Multiplicative.toAdd ∘ yProj) hw
    simp only [Function.comp_apply, map_mul, map_inv, map_zpow, hy0, hyPar, toAdd_inv, toAdd_zpow,
      toAdd_ofAdd, smul_eq_mul, mul_one] at hp
    omega
  · have hw : FreeGroup.of 0 ^ (-2 : ℤ) = (FreeGroup.of 0)⁻¹ * paramToYZ n u * FreeGroup.of 0 :=
      generalWord_one_injective n <| by
        calc generalWord 1 (FreeGroup.of 0 ^ (-2 : ℤ)) = conjPowerWord n (-2) := hW₁_gen.symm
          _ = rightParamWord u := h4
          _ = generalWord 1 ((FreeGroup.of 0)⁻¹ * paramToYZ n u * FreeGroup.of 0) := by
              rw [generalWord_def, rightParamWord_def, map_mul, map_mul, map_inv, yzEmbed_of_zero,
                yzEmbed_paramToYZ]; group
    have hp := congrArg (Multiplicative.toAdd ∘ yProj) hw
    simp only [Function.comp_apply, map_mul, map_inv, map_zpow, hy0, hyPar, mul_one, inv_mul_cancel,
      toAdd_zpow, toAdd_ofAdd, toAdd_one, smul_eq_mul] at hp
    omega
  · have hw : FreeGroup.of 0 ^ (-2 : ℤ) = paramToYZ n u :=
      generalWord_one_injective n <| by
        calc generalWord 1 (FreeGroup.of 0 ^ (-2 : ℤ)) = conjPowerWord n (-2) := hW₁_gen.symm
          _ = leftParamWord u := h5
          _ = generalWord 1 (paramToYZ n u) := by
              rw [generalWord_def, leftParamWord_def, yzEmbed_paramToYZ]; group
    have hp := congrArg (Multiplicative.toAdd ∘ yProj) hw
    simp only [Function.comp_apply, map_zpow, hy0, hyPar, toAdd_zpow, toAdd_ofAdd, toAdd_one,
      smul_eq_mul, mul_one] at hp
    omega
  · have hw : FreeGroup.of 0 ^ (-2 : ℤ) = paramToYZ n u * FreeGroup.of 0 :=
      generalWord_one_injective n <| by
        calc generalWord 1 (FreeGroup.of 0 ^ (-2 : ℤ)) = conjPowerWord n (-2) := hW₁_gen.symm
          _ = (paramEmbed n u)⁻¹ * (genY n)⁻¹ * genX n * paramEmbed n u * genY n := h6
          _ = generalWord 1 (paramToYZ n u * FreeGroup.of 0) := by
              rw [generalWord_def, map_mul, yzEmbed_of_zero, yzEmbed_paramToYZ]; group
    have hp := congrArg (Multiplicative.toAdd ∘ yProj) hw
    simp only [Function.comp_apply, map_mul, map_zpow, hy0, hyPar, toAdd_mul, toAdd_zpow,
      toAdd_ofAdd, toAdd_one, smul_eq_mul, mul_one, zero_add] at hp
    omega

/-- Formal disproof (under standard Lean axioms) of the missing $k \ge 2$ powers in branches (3) and
(6) of Theorem 3 (`arXiv:2204.11308v1`, lines 342, 345) whenever $1 \le n$, even if branch (2) is
first widened from $m \in \mathbb{N}$ to $s \in \mathbb{Z}$. -/
theorem not_theorem3_literal_power_ge_two.{u} {n : ℕ} (hn : 1 ≤ n) :
    ¬ (∀ W : FreeGroup (Fin (n + 2)),
        (∀ (G : Type u) [Group G] (c : Fin n → G), IsQuandleOp (verbalOpN W c)) →
        W = coreWord n ∨
        (∃ s : ℤ, W = conjPowerWord n s) ∨
        (∃ u : FreeGroup (Fin n), W = shiftedConjWord u 1) ∨
        (∃ u : FreeGroup (Fin n), W = rightParamWord u) ∨
        (∃ u : FreeGroup (Fin n), W = leftParamWord u) ∨
        (∃ u : FreeGroup (Fin n),
          W = (paramEmbed n u)⁻¹ * (genY n)⁻¹ * genX n * paramEmbed n u * genY n)) := by
  intro hlit
  let u₀ : FreeGroup (Fin n) := FreeGroup.of ⟨0, hn⟩
  let w₀ : FreeGroup (Fin (n + 1)) := ((FreeGroup.of 0)⁻¹ * paramToYZ n u₀) ^ 2
  have hW₀ : shiftedConjWord u₀ 2 = generalWord 1 w₀ := by
    rw [generalWord_def, shiftedConjWord_def, map_pow, map_mul, map_inv, yzEmbed_of_zero,
      yzEmbed_paramToYZ, zpow_neg, zpow_one, zpow_one, zpow_ofNat, zpow_ofNat]
    simp only [sq]; group
  have hQ : ∀ (G : Type u) [Group G] (c : Fin n → G),
      IsQuandleOp (verbalOpN (shiftedConjWord u₀ 2) c) :=
    fun G _ c ↦ isQuandleOp_verbalOpN_shiftedConjWord u₀ 2 c
  have hlen : 3 < yzSyllableLength w₀ := by
    rw [yzSyllableLength_inv_y_mul_param_pow (FreeGroup.of_ne_one ⟨0, hn⟩) 2 (by decide)]; decide
  refine not_mem_literal_branches_of_length_gt_three hlen ?_
  rw [← hW₀]; exact hlit (shiftedConjWord u₀ 2) hQ

/-- Direct refutation of the exact literal statement of Theorem 3 (`arXiv:2204.11308v1`, Section 3,
lines 336--347) for every $n \in \mathbb{N}$. -/
theorem not_theorem3_literal_claim.{u} (n : ℕ) :
    ¬ (∀ W : FreeGroup (Fin (n + 2)),
        (∀ (G : Type u) [Group G] (c : Fin n → G), IsQuandleOp (verbalOpN W c)) →
        W = coreWord n ∨
        (∃ m : ℕ, W = conjPowerWord n (m : ℤ)) ∨
        (∃ u : FreeGroup (Fin n), W = shiftedConjWord u 1) ∨
        (∃ u : FreeGroup (Fin n), W = rightParamWord u) ∨
        (∃ u : FreeGroup (Fin n), W = leftParamWord u) ∨
        (∃ u : FreeGroup (Fin n),
          W = (paramEmbed n u)⁻¹ * (genY n)⁻¹ * genX n * paramEmbed n u * genY n)) :=
  not_theorem3_literal_neg_exponent.{u} n

/-! ### Section 5: Non-Vacuity on `Equiv.Perm (Fin 4)` -/

/-- Joint non-vacuity and distinctness benchmark on the non-abelian group $S_4 =
\mathrm{Equiv.Perm}(\mathrm{Fin}\,4)$: the hypotheses and conclusions of the repaired quandle
classification (including the $k = 2$ counterexample `shiftedConjWord (FreeGroup.of 0) 2`) yield
nontrivial quandles and non-degenerate, non-involutive set-theoretic Yang--Baxter solutions. -/
theorem nonvacuous_verbalOp₁_perm_fin4 :
    let c : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let a : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    let b : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    let W₀ : FreeGroup (Fin 3) := shiftedConjWord (FreeGroup.of 0) 2
    IsQuandleOp (verbalOp₁ W₀ c) ∧
    Nonempty (Quandle.RightQuandle (Equiv.Perm (Fin 4))) ∧
    Nontrivial (Quandle.RightShelf.Left (Equiv.Perm (Fin 4))) ∧
    YangBaxter.IsNondegenerateYBESolution (quandleBraiding (verbalOp₁ W₀ c)) ∧
    ¬ YangBaxter.IsInvolutiveYBESolution (quandleBraiding (verbalOp₁ W₀ c)) ∧
    verbalOp₁ W₀ c a b ≠ verbalOp₁ (coreWord 1) c a b ∧
    verbalOp₁ W₀ c a b ≠ verbalOp₁ (conjPowerWord 1 1) c a b ∧
    verbalOp₁ W₀ c a b ≠ verbalOp₁ (shiftedConjWord (FreeGroup.of 0) 1) c a b := by
  dsimp only
  have hQ : IsQuandleOp
      (verbalOp₁ (shiftedConjWord (FreeGroup.of 0) 2) (Equiv.swap (0 : Fin 4) 1)) := by
    rw [← verbalOpN_one_eq_verbalOp₁]
    exact isQuandleOp_verbalOpN_shiftedConjWord _ 2 ![Equiv.swap (0 : Fin 4) 1]
  refine ⟨hQ, ⟨rightQuandleOfIsQuandleOp hQ⟩,
    (Quandle.RightShelf.Left.equiv (Equiv.Perm (Fin 4))).symm.injective.nontrivial,
    isNondegenerateYBESolution_quandleBraiding_of_isQuandleOp hQ,
    fun hinv ↦ ?_, ?_, ?_, ?_⟩
  · have hstep := congrArg Prod.snd (hinv.2 (Equiv.swap (1 : Fin 4) 2, Equiv.swap 2 3))
    simp only [quandleBraiding_apply, ← verbalOpN_one_eq_verbalOp₁, verbalOpN_shiftedConjWord,
      zpow_ofNat, FreeGroup.lift_apply_of, Matrix.cons_val_zero] at hstep
    exact absurd hstep (by decide)
  · simp only [← verbalOpN_one_eq_verbalOp₁, verbalOpN_shiftedConjWord, verbalOpN_coreWord,
      zpow_ofNat, FreeGroup.lift_apply_of, Matrix.cons_val_zero]
    decide
  · simp only [← verbalOpN_one_eq_verbalOp₁, verbalOpN_shiftedConjWord,
      verbalOpN_conjPowerWord, zpow_ofNat, zpow_neg, FreeGroup.lift_apply_of,
      Matrix.cons_val_zero]
    decide
  · simp only [← verbalOpN_one_eq_verbalOp₁, verbalOpN_shiftedConjWord, zpow_ofNat,
      FreeGroup.lift_apply_of, Matrix.cons_val_zero]
    decide

/-- Joint non-vacuity witness for the $n$-parameter Theorem 3 classification at $n = 2$ on
$S_4 = \mathrm{Equiv.Perm}(\mathrm{Fin}\,4)$ with parameter tuple
$c = ((0\,1), (1\,2))$ and parameter word $u = z_0 z_1$: the verbal operation induced by
`shiftedConjWord u 2` is a right-distributive quandle operation and inhabits
`Quandle.RightQuandle (Equiv.Perm (Fin 4))`. -/
theorem nonvacuous_verbalOpN_perm_fin4 :
    let c : Fin 2 → Equiv.Perm (Fin 4) := ![Equiv.swap 0 1, Equiv.swap 1 2]
    let u : FreeGroup (Fin 2) := FreeGroup.of 0 * FreeGroup.of 1
    IsQuandleOp (verbalOpN (shiftedConjWord u 2) c) ∧
      Nonempty (Quandle.RightQuandle (Equiv.Perm (Fin 4))) := by
  dsimp only
  have hQ : IsQuandleOp
      (verbalOpN (shiftedConjWord (FreeGroup.of 0 * FreeGroup.of 1) 2)
        (![Equiv.swap (0 : Fin 4) 1, Equiv.swap 1 2])) :=
    isQuandleOp_verbalOpN_shiftedConjWord _ 2 _
  exact ⟨hQ, ⟨rightQuandleOfIsQuandleOp hQ⟩⟩

end Papers.arxiv_2204_11308
