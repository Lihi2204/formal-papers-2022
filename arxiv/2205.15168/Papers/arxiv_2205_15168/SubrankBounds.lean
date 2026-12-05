module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Visu Makam, Jeroen Zuiddam,
   "Subrank and optimal reduction of scalar multiplications to generic tensors",
   arXiv:2205.15168, https://arxiv.org/abs/2205.15168, DOI: https://doi.org/10.1112/jlms.12963.
   Original paper copyright (c) 2022–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15168.HigherOrderDecomp
public import Papers.arxiv_2205_15168.TechnicalLowerBoundStrong
public import Papers.arxiv_2205_15168.NonAdditivity
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Generic Subrank Lower Bounds, Asymptotics, and Main Theorems

Main order-three and higher-order generic subrank lower bounds, tight additive-constant gap,
asymptotic `Θ` theorems, asymptotic direct-sum non-additivity, and the sharp maximum
characterization for Theorem 3.9 from Harm Derksen, Visu Makam, and Jeroen Zuiddam, *Subrank and
optimal reduction of scalar multiplications to generic tensors*
(`main-arxiv.tex`, `arXiv:2205.15168`), formalized under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2205.15168».three_mul_le_genericSubrank3_of_sq_le_sub`:
  Theorem 3.12 (`\label{thm:intermediate}`): if `0 < d` and `3 * d ^ 2 ≤ n - 3 * d`, then
  `3 * d ≤ genericSubrank3 K n`.
- `Papers.«arxiv-2205.15168».three_mul_floor_le_genericSubrank3`,
  `Papers.«arxiv-2205.15168».three_mul_natFloor_le_genericSubrank3`:
  Theorem 1.3 (`\label{thm:subrank-lower-3-tensor}`):
  `3 * ⌊√(n / 3 + 1 / 4) - 1 / 2⌋ ≤ genericSubrank3 K n`.
- `Papers.«arxiv-2205.15168».upper_sub_lower_three_le_five`:
  Footnote 4 (`main-arxiv.tex:263`):
  `⌊√(3n - 2)⌋ - 3 * ⌊√(n / 3 + 1 / 4) - 1 / 2⌋ ≤ 5`.
- `Papers.«arxiv-2205.15168».genericSubrank3_isTheta_sqrt`:
  Theorem 1.1 (`\label{thm:main-3-tensor}`): `genericSubrank3 K n = Θ(√n)`.
- `Papers.«arxiv-2205.15168».rpow_isBigO_genericSubrankK`,
  `Papers.«arxiv-2205.15168».exists_pos_const_rpow_le_genericSubrankK`:
  Theorem 1.6 (`\label{thm:subrank-lower-k-tensor}`):
  `genericSubrankK K k n = Ω(n ^ (1 / (k - 1)))` for every `k ≥ 3`.
- `Papers.«arxiv-2205.15168».genericSubrankK_isTheta_rpow`:
  Theorem 1.4 (`\label{thm:main-k-tensor}`):
  `genericSubrankK K k n = Θ(n ^ (1 / (k - 1)))` for every `k ≥ 3`.
- `Papers.«arxiv-2205.15168».exists_bilin_nonAdditivity_isTheta_sqrt`:
  Section 1.2 (lines 238–239): bilinear maps `S n, T n` on `K^n` with
  `bilinSubrank K (T n) + bilinSubrank K (S n) = Θ(√n)` and `n ≤ bilinSubrank K (T n ⊕ S n)`.
- `Papers.«arxiv-2205.15168».not_isLeast_technical_lower_bound_strong_set_six`,
  `Papers.«arxiv-2205.15168».isGreatest_strongCharacterizationSet`:
  counterexample to the prose "smallest number `r`" remark on Theorem 3.9
  (`main-arxiv.tex:397, 817`) and its sharp repair replacing "smallest" with "largest".

## Source correspondence

`main-arxiv.tex` (`arXiv:2205.15168`):
- Theorem 1.1 (`\label{thm:main-3-tensor}`, lines 229–231): `genericSubrank3_isBigO_sqrt`,
  `sqrt_isBigO_genericSubrank3`, `genericSubrank3_isTheta_sqrt`.
- Section 1.2, lines 238–239 (asymptotic bilinear non-additivity):
  `exists_bilin_nonAdditivity_isTheta_sqrt`, `exists_coord_higher_nonAdditivity_isTheta_rpow`.
- Theorem 1.3 (`\label{thm:subrank-lower-3-tensor}`, lines 255–257 & 875–878):
  `three_mul_natFloor_le_genericSubrank3`, `three_mul_floor_le_genericSubrank3`,
  `genericSubrank3_bounds_sandwich`.
- Footnote 4 (line 263): `upper_sub_lower_three_le_four`, `upper_sub_lower_three_le_five`,
  `upper_sub_lower_three_nat_le_five`.
- Theorem 1.4 (`\label{thm:main-k-tensor}`, lines 286–288): `genericSubrankK_isBigO_rpow`,
  `genericSubrankK_isTheta_rpow`.
- Theorem 1.6 (`\label{thm:subrank-lower-k-tensor}`, lines 306–308 & 880–881):
  `mul_le_genericSubrankK_of_le`, `mul_natFloor_le_genericSubrankK`,
  `exists_pos_const_rpow_le_genericSubrankK`, `rpow_isBigO_genericSubrankK`.
- Theorem 3.9 prose remark (lines 397–400 & 817–820): `distinctCoordTensorSubmodule_two_eq_top`,
  `strongCharacterizationSet`, `not_isLeast_technical_lower_bound_strong_set_six`,
  `le_genericSubrank_of_mem_strongCharacterizationSet`, `isGreatest_strongCharacterizationSet`.
- Theorem 3.12 (`\label{thm:intermediate}`, lines 868–873):
  `three_mul_le_genericSubrank3_of_sq_le_sub`, `three_mul_le_genericSubrank3`.

## Formalization notes

See `README.md#formalization-notes` §2: the prose summaries of Theorem 3.9 at
`main-arxiv.tex:397, 817` state "smallest number `r`" instead of "largest number `r`". This module
formalizes the counterexample at `n = (6, 6, 6)`
(`not_isLeast_technical_lower_bound_strong_set_six`) and the sharp maximum repair
(`le_genericSubrank_of_mem_strongCharacterizationSet`, `isGreatest_strongCharacterizationSet`).
-/

public section

namespace Papers.arxiv_2205_15168

open Asymptotics Filter PiTensorProduct

/-! ### Order-three intermediate lower bound, Theorem 1.3, and Footnote 4 -/

/-- **Theorem 3.12** (`\label{thm:intermediate}`): over any infinite field `K`, if `d` is a
positive integer with `3 * d ^ 2 ≤ n - 3 * d`, then `3 * d ≤ genericSubrank3 K n`. -/
theorem three_mul_le_genericSubrank3_of_sq_le_sub {K : Type*} [Field K] [Infinite K] {n d : ℕ}
    (hd : 0 < d) (hnd : 3 * d ^ 2 ≤ n - 3 * d) :
    3 * d ≤ genericSubrank3 K n := by
  have hpos : 0 < 3 * d ^ 2 := by positivity
  have hle_n : 3 * d + 3 * d ^ 2 ≤ n := by omega
  set m := 3 * d + 3 * d ^ 2
  have hmr : ∀ _ : Fin 3, 3 * d ≤ m := fun _ ↦ by omega
  have hsub : (fun _ : Fin 3 ↦ m - 3 * d) = (fun _ : Fin 3 ↦ 3 * d ^ 2) :=
    funext fun _ ↦ by omega
  have hmem : decompMat (fun _ : Fin 3 ↦ 3 * d) (fun _ : Fin 3 ↦ m - 3 * d) ∈ decompSet K 3 := by
    rw [hsub]; exact mem_decompSet_333_blowup hd
  have hm : 3 * d ≤ genericSubrank3 K m := by
    rw [genericSubrank3_def]
    exact le_genericSubrank_of_mem_decompSet (by decide : 2 ≤ 3) hmr hmem
  exact hm.trans (genericSubrank3_mono hle_n)

/-- Unconditional-in-`d` form of Theorem 3.12 (`\label{thm:intermediate}`): if
`3 * d + 3 * d ^ 2 ≤ n`, then `3 * d ≤ genericSubrank3 K n`. -/
theorem three_mul_le_genericSubrank3 {K : Type*} [Field K] [Infinite K] {n d : ℕ}
    (hnd : 3 * d + 3 * d ^ 2 ≤ n) :
    3 * d ≤ genericSubrank3 K n := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact three_mul_le_genericSubrank3_of_sq_le_sub hd (by omega)

private lemma nonneg_sqrt_div_three_sub_half (n : ℕ) :
    0 ≤ Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2 := by
  have hquarter : (1 / 4 : ℝ) ≤ (n : ℝ) / 3 + 1 / 4 := by
    have : (0 : ℝ) ≤ (n : ℝ) / 3 := by positivity
    linarith
  have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt ((n : ℝ) / 3 + 1 / 4) := by
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = Real.sqrt (1 / 4) := by norm_num
      _ ≤ Real.sqrt ((n : ℝ) / 3 + 1 / 4) := Real.sqrt_le_sqrt hquarter
  linarith

/-- **Theorem 1.3** (`\label{thm:subrank-lower-3-tensor}`, natural-number floor form): over any
infinite field `K` and for all `n : ℕ`,
`3 * Nat.floor (√(n / 3 + 1 / 4) - 1 / 2) ≤ genericSubrank3 K n`. -/
theorem three_mul_natFloor_le_genericSubrank3 {K : Type*} [Field K] [Infinite K] (n : ℕ) :
    3 * Nat.floor (Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2) ≤ genericSubrank3 K n := by
  set d := Nat.floor (Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2)
  have hd_le : (d : ℝ) ≤ Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2 :=
    Nat.floor_le (nonneg_sqrt_div_three_sub_half n)
  have h1 : (d : ℝ) + 1 / 2 ≤ Real.sqrt ((n : ℝ) / 3 + 1 / 4) := by linarith
  have hsq : ((d : ℝ) + 1 / 2) ^ 2 ≤ (n : ℝ) / 3 + 1 / 4 := by
    have hnn : (0 : ℝ) ≤ (n : ℝ) / 3 + 1 / 4 := by positivity
    calc ((d : ℝ) + 1 / 2) ^ 2
        ≤ (Real.sqrt ((n : ℝ) / 3 + 1 / 4)) ^ 2 := by
          exact pow_le_pow_left₀ (by positivity) h1 2
      _ = (n : ℝ) / 3 + 1 / 4 := Real.sq_sqrt hnn
  have hreal : (3 * d + 3 * d ^ 2 : ℕ) ≤ (n : ℝ) := by
    push_cast; nlinarith
  exact three_mul_le_genericSubrank3 (by exact_mod_cast hreal)

/-- **Theorem 1.3** (`\label{thm:subrank-lower-3-tensor}`, integer floor form): over any infinite
field `K` and for all `n : ℕ`,
`3 * ⌊√(n / 3 + 1 / 4) - 1 / 2⌋ ≤ (genericSubrank3 K n : ℤ)`. -/
theorem three_mul_floor_le_genericSubrank3 {K : Type*} [Field K] [Infinite K] (n : ℕ) :
    3 * ⌊Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2⌋ ≤ (genericSubrank3 K n : ℤ) := by
  have hnn := nonneg_sqrt_div_three_sub_half n
  have hfloor : ⌊Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2⌋ =
      (Nat.floor (Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2) : ℤ) :=
    (Int.natCast_floor_eq_floor hnn).symm
  rw [hfloor]
  exact_mod_cast three_mul_natFloor_le_genericSubrank3 (K := K) n

/-- Combined Theorem 1.2 and Theorem 1.3 bounds for `genericSubrank3 K n` when `1 ≤ n`. -/
theorem genericSubrank3_bounds_sandwich {K : Type*} [Field K] [Infinite K] {n : ℕ} (hn : 1 ≤ n) :
    3 * ⌊Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2⌋ ≤ (genericSubrank3 K n : ℤ) ∧
      (genericSubrank3 K n : ℤ) ≤ ⌊Real.sqrt (3 * (n : ℝ) - 2)⌋ :=
  ⟨three_mul_floor_le_genericSubrank3 n, genericSubrank3_le_floor_sqrt hn⟩

/-- Sharp additive gap between the order-3 upper and lower bounds:
`⌊√(3n - 2)⌋ - 3 * ⌊√(n / 3 + 1 / 4) - 1 / 2⌋ ≤ 4` for all `n ≥ 1`. -/
theorem upper_sub_lower_three_le_four {n : ℕ} (hn : 1 ≤ n) :
    ⌊Real.sqrt (3 * (n : ℝ) - 2)⌋ - 3 * ⌊Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2⌋ ≤ 4 := by
  have hnn := nonneg_sqrt_div_three_sub_half n
  set d := Nat.floor (Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2)
  have hfloor_d : ⌊Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2⌋ = (d : ℤ) :=
    (Int.natCast_floor_eq_floor hnn).symm
  rw [hfloor_d]
  have hlt : Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2 < (d : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : Real.sqrt ((n : ℝ) / 3 + 1 / 4) < (d : ℝ) + 3 / 2 := by linarith
  have hsq : (n : ℝ) / 3 + 1 / 4 < ((d : ℝ) + 3 / 2) ^ 2 := by
    have hnn' : (0 : ℝ) ≤ (n : ℝ) / 3 + 1 / 4 := by positivity
    calc (n : ℝ) / 3 + 1 / 4 = (Real.sqrt ((n : ℝ) / 3 + 1 / 4)) ^ 2 := (Real.sq_sqrt hnn').symm
      _ < ((d : ℝ) + 3 / 2) ^ 2 := by
          exact pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by decide)
  have hn_lt : n < 3 * d ^ 2 + 9 * d + 6 := by
    have hreal : (n : ℝ) < ((3 * d ^ 2 + 9 * d + 6 : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast hreal
  have h3n_lt : 3 * (n : ℝ) - 2 < ((3 * d + 5 : ℕ) : ℝ) ^ 2 := by
    have hn_le : (n : ℝ) ≤ ((3 * d ^ 2 + 9 * d + 5 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 3 * d ^ 2 + 9 * d + 5 by omega)
    push_cast at hn_le ⊢
    nlinarith
  have hsqrt_lt : Real.sqrt (3 * (n : ℝ) - 2) < ((3 * d + 5 : ℕ) : ℝ) := by
    have h3n_nn : (0 : ℝ) ≤ 3 * (n : ℝ) - 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc Real.sqrt (3 * (n : ℝ) - 2)
        < Real.sqrt (((3 * d + 5 : ℕ) : ℝ) ^ 2) := Real.sqrt_lt_sqrt h3n_nn h3n_lt
      _ = ((3 * d + 5 : ℕ) : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
  have hfloor_lt : ⌊Real.sqrt (3 * (n : ℝ) - 2)⌋ < (3 * d + 5 : ℤ) :=
    Int.floor_lt.mpr (by exact_mod_cast hsqrt_lt)
  omega

/-- **Footnote 4** (`main-arxiv.tex:263`): for all `n ≥ 1`,
`⌊√(3n - 2)⌋ - 3 * ⌊√(n / 3 + 1 / 4) - 1 / 2⌋ ≤ 5`. -/
theorem upper_sub_lower_three_le_five {n : ℕ} (hn : 1 ≤ n) :
    ⌊Real.sqrt (3 * (n : ℝ) - 2)⌋ - 3 * ⌊Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2⌋ ≤ 5 :=
  (upper_sub_lower_three_le_four hn).trans (by decide)

/-- Natural-number floor form of Footnote 4 (`main-arxiv.tex:263`). -/
theorem upper_sub_lower_three_nat_le_five {n : ℕ} (hn : 1 ≤ n) :
    Nat.floor (Real.sqrt (3 * (n : ℝ) - 2)) -
      3 * Nat.floor (Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2) ≤ 5 := by
  have h4 := upper_sub_lower_three_le_five hn
  have h1 : ⌊Real.sqrt (3 * (n : ℝ) - 2)⌋ = (Nat.floor (Real.sqrt (3 * (n : ℝ) - 2)) : ℤ) :=
    (Int.natCast_floor_eq_floor (Real.sqrt_nonneg _)).symm
  have h2 : ⌊Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2⌋ =
      (Nat.floor (Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2) : ℤ) :=
    (Int.natCast_floor_eq_floor (nonneg_sqrt_div_three_sub_half n)).symm
  rw [h1, h2] at h4
  omega

/-! ### Theorem 1.1 (`thm:main-3-tensor`): `genericSubrank3 K n = Θ(√n)` -/

/-- Upper asymptotic bound `genericSubrank3 K n = O(√n)`. -/
theorem genericSubrank3_isBigO_sqrt (K : Type*) [Field K] [Infinite K] :
    (fun n : ℕ ↦ (genericSubrank3 K n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.sqrt (n : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨Real.sqrt 3, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc (genericSubrank3 K n : ℝ)
      ≤ Real.sqrt (3 * (n : ℝ) - 2) := genericSubrank3_le_sqrt_real hn
    _ ≤ Real.sqrt (3 * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt 3 * Real.sqrt (n : ℝ) := Real.sqrt_mul (by norm_num) (n : ℝ)

/-- Lower asymptotic bound `√n = O(genericSubrank3 K n)`. -/
theorem sqrt_isBigO_genericSubrank3 (K : Type*) [Field K] [Infinite K] :
    (fun n : ℕ ↦ Real.sqrt (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (genericSubrank3 K n : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨4 / Real.sqrt 3, eventually_atTop.mpr ⟨12, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hn_real : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_div : (2 : ℝ) ≤ Real.sqrt ((n : ℝ) / 3) := by
    calc (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = Real.sqrt 4 := by norm_num
      _ ≤ Real.sqrt ((n : ℝ) / 3) := Real.sqrt_le_sqrt (by linarith)
  have hlower := three_mul_natFloor_le_genericSubrank3 (K := K) n
  have hlower_real :
      (3 : ℝ) * (Nat.floor (Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2) : ℝ) ≤
        (genericSubrank3 K n : ℝ) := by
    exact_mod_cast hlower
  have hsub_lt : Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 3 / 2 <
      (Nat.floor (Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2) : ℝ) := by
    have := Nat.lt_floor_add_one (Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2)
    linarith
  have hsqrt_le : Real.sqrt ((n : ℝ) / 3) ≤ Real.sqrt ((n : ℝ) / 3 + 1 / 4) :=
    Real.sqrt_le_sqrt (by linarith)
  have hquarter : (1 / 4 : ℝ) * Real.sqrt ((n : ℝ) / 3) ≤
      (Nat.floor (Real.sqrt ((n : ℝ) / 3 + 1 / 4) - 1 / 2) : ℝ) := by
    linarith
  have h3q : (3 / 4 : ℝ) * Real.sqrt ((n : ℝ) / 3) ≤ (genericSubrank3 K n : ℝ) := by
    linarith
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_eq : Real.sqrt ((n : ℝ) / 3) = Real.sqrt (n : ℝ) / Real.sqrt 3 :=
    Real.sqrt_div (Nat.cast_nonneg n) 3
  rw [hsqrt_eq] at h3q
  have hmul : (3 / 4 : ℝ) * Real.sqrt (n : ℝ) ≤ Real.sqrt 3 * (genericSubrank3 K n : ℝ) := by
    have := mul_le_mul_of_nonneg_left h3q hsqrt3_pos.le
    field_simp [hsqrt3_pos.ne'] at this ⊢
    linarith
  have hdiv : Real.sqrt (n : ℝ) ≤ (4 / 3 * Real.sqrt 3) * (genericSubrank3 K n : ℝ) := by
    linarith
  have hconst : (4 / 3 : ℝ) * Real.sqrt 3 = 4 / Real.sqrt 3 := by
    field_simp [hsqrt3_pos.ne']
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  rwa [hconst] at hdiv

/-- **Theorem 1.1** (`\label{thm:main-3-tensor}`): over any infinite field `K`, the generic
subrank of `n × n × n` tensors satisfies `genericSubrank3 K n = Θ(√n)`. -/
theorem genericSubrank3_isTheta_sqrt (K : Type*) [Field K] [Infinite K] :
    (fun n : ℕ ↦ (genericSubrank3 K n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ Real.sqrt (n : ℝ)) :=
  ⟨genericSubrank3_isBigO_sqrt K, sqrt_isBigO_genericSubrank3 K⟩

/-! ### Higher-order lower bound (Theorem 1.6) and asymptotic theorem (Theorem 1.4) -/

/-- Higher-order intermediate lower bound (Section 3.3, lines 880–881): for any infinite field `K`,
order `k ≥ 3`, and scale `d ≥ 1`, if `k * d + k ^ (k - 2) * d ^ (k - 1) ≤ n`, then
`k * d ≤ genericSubrankK K k n`. -/
theorem mul_le_genericSubrankK_of_le {K : Type*} [Field K] [Infinite K] {k n d : ℕ}
    (hk : 3 ≤ k) (hd : 1 ≤ d) (hnd : k * d + k ^ (k - 2) * d ^ (k - 1) ≤ n) :
    k * d ≤ genericSubrankK K k n := by
  set m := k * d + k ^ (k - 2) * d ^ (k - 1)
  have hmr : ∀ _ : Fin k, k * d ≤ m := fun _ ↦ by omega
  have hsub : (fun _ : Fin k ↦ m - k * d) = (fun _ : Fin k ↦ k ^ (k - 2) * d ^ (k - 1)) :=
    funext fun _ ↦ by omega
  have hmem : decompMat (fun _ : Fin k ↦ k * d) (fun _ : Fin k ↦ m - k * d) ∈ decompSet K k := by
    rw [hsub]; exact mem_decompSet_higher_order_blowup hk hd
  have hm : k * d ≤ genericSubrankK K k m := by
    rw [genericSubrankK_def]
    exact le_genericSubrank_of_mem_decompSet (by omega : 2 ≤ k) hmr hmem
  exact hm.trans (genericSubrankK_mono (by omega : 2 ≤ k) hnd)

/-- Explicit higher-order generic subrank lower bound for every `k ≥ 3` and `n : ℕ`:
`k * ⌊(n / (2 * k ^ (k - 2))) ^ (1 / (k - 1))⌋ ≤ genericSubrankK K k n`. -/
theorem mul_natFloor_le_genericSubrankK {K : Type*} [Field K] [Infinite K] {k : ℕ} (hk : 3 ≤ k)
    (n : ℕ) :
    k * Nat.floor (((n : ℝ) / (2 * (k : ℝ) ^ (k - 2))) ^ (1 / ((k : ℝ) - 1))) ≤
      genericSubrankK K k n := by
  set d := Nat.floor (((n : ℝ) / (2 * (k : ℝ) ^ (k - 2))) ^ (1 / ((k : ℝ) - 1)))
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · simp [hd0]
  · have hbase_nn : (0 : ℝ) ≤ (n : ℝ) / (2 * (k : ℝ) ^ (k - 2)) := by positivity
    have hd_le : (d : ℝ) ≤ ((n : ℝ) / (2 * (k : ℝ) ^ (k - 2))) ^ (1 / ((k : ℝ) - 1)) :=
      Nat.floor_le (Real.rpow_nonneg hbase_nn _)
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hpow_le : (d : ℝ) ^ (k - 1) ≤ (n : ℝ) / (2 * (k : ℝ) ^ (k - 2)) := by
      calc (d : ℝ) ^ (k - 1)
          ≤ (((n : ℝ) / (2 * (k : ℝ) ^ (k - 2))) ^ (1 / ((k : ℝ) - 1))) ^ (k - 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg d) hd_le (k - 1)
        _ = ((n : ℝ) / (2 * (k : ℝ) ^ (k - 2))) ^ ((1 / ((k : ℝ) - 1)) * ((k - 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
        _ = (n : ℝ) / (2 * (k : ℝ) ^ (k - 2)) := by
            rw [hk1_cast, one_div_mul_cancel hk1_pos.ne', Real.rpow_one]
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) ^ (k - 2) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    have hprod_real : ((2 * k ^ (k - 2) * d ^ (k - 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
      have := (le_div_iff₀' h2k_pos).mp hpow_le
      push_cast; linarith
    have hprod_nat : 2 * k ^ (k - 2) * d ^ (k - 1) ≤ n := by exact_mod_cast hprod_real
    have hkd_le : k * d ≤ k ^ (k - 2) * d ^ (k - 1) := by
      have hk1 : k ≤ k ^ (k - 2) := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < k) (by omega : 1 ≤ k - 2)
      have hd1 : d ≤ d ^ (k - 1) := by
        simpa using Nat.pow_le_pow_right hd_pos (by omega : 1 ≤ k - 1)
      exact Nat.mul_le_mul hk1 hd1
    have hsum_le : k * d + k ^ (k - 2) * d ^ (k - 1) ≤ n := by
      calc k * d + k ^ (k - 2) * d ^ (k - 1)
          ≤ k ^ (k - 2) * d ^ (k - 1) + k ^ (k - 2) * d ^ (k - 1) :=
            Nat.add_le_add_right hkd_le _
        _ = 2 * k ^ (k - 2) * d ^ (k - 1) := by ring
        _ ≤ n := hprod_nat
    exact mul_le_genericSubrankK_of_le hk hd_pos hsum_le

/-- Explicit positive-constant form of **Theorem 1.6** (`\label{thm:subrank-lower-k-tensor}`):
for every infinite field `K` and `k ≥ 3`, there exists `c > 0` such that eventually
`c * n ^ (1 / (k - 1)) ≤ genericSubrankK K k n`. -/
theorem exists_pos_const_rpow_le_genericSubrankK (K : Type*) [Field K] [Infinite K] {k : ℕ}
    (hk : 3 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (1 / ((k : ℝ) - 1)) ≤ (genericSubrankK K k n : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  set B : ℝ := 2 * (k : ℝ) ^ (k - 2)
  have hB_pos : 0 < B := by positivity
  set c : ℝ := ((k : ℝ) / 2) / B ^ (1 / ((k : ℝ) - 1))
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, eventually_atTop.mpr ⟨2 ^ k * k ^ (k - 2), fun n hn ↦ ?_⟩⟩
  have hn_ge : (2 : ℝ) ^ (k - 1) * B ≤ (n : ℝ) := by
    have hn_real : ((2 ^ k * k ^ (k - 2) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow2 : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    push_cast at hn_real
    rw [hpow2] at hn_real
    dsimp only [B]; linarith
  have hdiv_ge : (2 : ℝ) ^ (k - 1) ≤ (n : ℝ) / B := (le_div_iff₀ hB_pos).mpr hn_ge
  have hx_ge_two : (2 : ℝ) ≤ ((n : ℝ) / B) ^ (1 / ((k : ℝ) - 1)) := by
    have h2eq : (2 : ℝ) = ((2 : ℝ) ^ (k - 1)) ^ (1 / ((k : ℝ) - 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hk1_cast,
        mul_one_div_cancel hk1_pos.ne', Real.rpow_one]
    rw [h2eq]
    exact Real.rpow_le_rpow (by positivity) hdiv_ge (div_nonneg zero_le_one hk1_pos.le)
  have hfloor_ge : (1 / 2 : ℝ) * ((n : ℝ) / B) ^ (1 / ((k : ℝ) - 1)) ≤
      (Nat.floor (((n : ℝ) / B) ^ (1 / ((k : ℝ) - 1))) : ℝ) := by
    have := Nat.lt_floor_add_one (((n : ℝ) / B) ^ (1 / ((k : ℝ) - 1)))
    linarith
  have hlower_real :
      (k : ℝ) * (Nat.floor (((n : ℝ) / B) ^ (1 / ((k : ℝ) - 1))) : ℝ) ≤
        (genericSubrankK K k n : ℝ) := by
    dsimp only [B]
    exact_mod_cast mul_natFloor_le_genericSubrankK (K := K) hk n
  have hrpow_div : ((n : ℝ) / B) ^ (1 / ((k : ℝ) - 1)) =
      (n : ℝ) ^ (1 / ((k : ℝ) - 1)) / B ^ (1 / ((k : ℝ) - 1)) :=
    Real.div_rpow (Nat.cast_nonneg n) hB_pos.le _
  calc c * (n : ℝ) ^ (1 / ((k : ℝ) - 1))
      = (k : ℝ) * ((1 / 2 : ℝ) * ((n : ℝ) / B) ^ (1 / ((k : ℝ) - 1))) := by
        rw [hrpow_div]; dsimp only [c]; ring
    _ ≤ (k : ℝ) * (Nat.floor (((n : ℝ) / B) ^ (1 / ((k : ℝ) - 1))) : ℝ) :=
        mul_le_mul_of_nonneg_left hfloor_ge hk_pos.le
    _ ≤ (genericSubrankK K k n : ℝ) := hlower_real

/-- **Theorem 1.6** (`\label{thm:subrank-lower-k-tensor}`): over any infinite field `K` and for
every `k ≥ 3`, `genericSubrankK K k n = Ω(n ^ (1 / (k - 1)))`, expressed as
`(fun n ↦ n ^ (1 / (k - 1))) =O[atTop] (fun n ↦ genericSubrankK K k n)`. -/
theorem rpow_isBigO_genericSubrankK (K : Type*) [Field K] [Infinite K] {k : ℕ} (hk : 3 ≤ k) :
    (fun n : ℕ ↦ (n : ℝ) ^ (1 / ((k : ℝ) - 1))) =O[atTop]
      (fun n : ℕ ↦ (genericSubrankK K k n : ℝ)) := by
  obtain ⟨c, hc_pos, hEv⟩ := exists_pos_const_rpow_le_genericSubrankK K hk
  rw [isBigO_iff]
  refine ⟨c⁻¹, hEv.mono fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc (n : ℝ) ^ (1 / ((k : ℝ) - 1))
      = c⁻¹ * (c * (n : ℝ) ^ (1 / ((k : ℝ) - 1))) := by field_simp [hc_pos.ne']
    _ ≤ c⁻¹ * (genericSubrankK K k n : ℝ) := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hc_pos.le)

/-- Higher-order upper asymptotic bound `genericSubrankK K k n = O(n ^ (1 / (k - 1)))` for all
`k ≥ 2`. -/
theorem genericSubrankK_isBigO_rpow (K : Type*) [Field K] [Infinite K] {k : ℕ} (hk : 2 ≤ k) :
    (fun n : ℕ ↦ (genericSubrankK K k n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / ((k : ℝ) - 1))) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [isBigO_iff]
  refine ⟨(k : ℝ) ^ (1 / ((k : ℝ) - 1)), eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  have hsub_nn : (0 : ℝ) ≤ (k : ℝ) * (n : ℝ) - ((k : ℝ) - 1) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  calc (genericSubrankK K k n : ℝ)
      ≤ ((k : ℝ) * (n : ℝ) - ((k : ℝ) - 1)) ^ (1 / ((k : ℝ) - 1)) :=
        genericSubrankK_le_rpow hk hn
    _ ≤ ((k : ℝ) * (n : ℝ)) ^ (1 / ((k : ℝ) - 1)) :=
        Real.rpow_le_rpow hsub_nn (by linarith) (div_nonneg zero_le_one hk1_pos.le)
    _ = (k : ℝ) ^ (1 / ((k : ℝ) - 1)) * (n : ℝ) ^ (1 / ((k : ℝ) - 1)) :=
        Real.mul_rpow (Nat.cast_nonneg k) (Nat.cast_nonneg n)

/-- **Theorem 1.4** (`\label{thm:main-k-tensor}`): over any infinite field `K` and for every
`k ≥ 3`, the generic subrank of `n × ⋯ × n` `k`-tensors satisfies
`genericSubrankK K k n = Θ(n ^ (1 / (k - 1)))`. -/
theorem genericSubrankK_isTheta_rpow (K : Type*) [Field K] [Infinite K] {k : ℕ} (hk : 3 ≤ k) :
    (fun n : ℕ ↦ (genericSubrankK K k n : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 / ((k : ℝ) - 1))) :=
  ⟨genericSubrankK_isBigO_rpow K (by omega), rpow_isBigO_genericSubrankK K hk⟩

/-! ### Asymptotic non-additivity (Section 1.2, lines 238–239) -/

/-- **Section 1.2 (lines 238–239)**: over any algebraically closed field `K`, there exist families
of bilinear maps `S n, T n : K^n × K^n → K^n` such that
`bilinSubrank K (T n) + bilinSubrank K (S n) = Θ(√n)` while
`n ≤ bilinSubrank K (bilinDirectSum (T n) (S n))` for every `n`. -/
theorem exists_bilin_nonAdditivity_isTheta_sqrt (K : Type*) [Field K] [IsAlgClosed K] :
    ∃ S T : ∀ n : ℕ, (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K),
      (fun n : ℕ ↦ ((bilinSubrank K (T n) + bilinSubrank K (S n) : ℕ) : ℝ)) =Θ[atTop]
        (fun n : ℕ ↦ Real.sqrt (n : ℝ)) ∧
      ∀ n : ℕ, n ≤ bilinSubrank K (bilinDirectSum (T n) (S n)) := by
  have hchoice : ∀ n : ℕ, ∃ p : ((Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)) ×
      ((Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)),
      bilinSubrank K p.2 = genericSubrank3 K n ∧
        bilinSubrank K p.1 = genericSubrank3 K n ∧
        n ≤ bilinSubrank K (bilinDirectSum p.2 p.1) := fun n ↦ by
    obtain ⟨S, T, hT, hS, hsum⟩ :=
      exists_bilinSubrank_eq_genericSubrank3_and_le_directSum (K := K) n
    exact ⟨(S, T), hT, hS, hsum⟩
  let P := fun n ↦ Classical.choose (hchoice n)
  have hP := fun n ↦ Classical.choose_spec (hchoice n)
  refine ⟨fun n ↦ (P n).1, fun n ↦ (P n).2, ?_, fun n ↦ (hP n).2.2⟩
  have hfun : (fun n : ℕ ↦ ((bilinSubrank K (P n).2 + bilinSubrank K (P n).1 : ℕ) : ℝ)) =
      (fun n : ℕ ↦ (2 : ℝ) * (genericSubrank3 K n : ℝ)) := funext fun n ↦ by
    rw [(hP n).1, (hP n).2.1]; push_cast; ring
  rw [hfun]
  exact ((isTheta_const_mul_left (by norm_num : (2 : ℝ) ≠ 0)).mpr isTheta_rfl).trans
    (genericSubrank3_isTheta_sqrt K)

/-- Higher-order asymptotic direct-sum non-additivity: over any algebraically closed field `K` and
order `k ≥ 3`, there exist families of `k`-tensors `S n, T n : (Fin k → Fin n) → K` such that
`coordSubrank K (T n) + coordSubrank K (S n) = Θ(n ^ (1 / (k - 1)))` while
`n ≤ coordSubrank K (coordDirectSum (T n) (S n))`. -/
theorem exists_coord_higher_nonAdditivity_isTheta_rpow (K : Type*) [Field K] [IsAlgClosed K]
    {k : ℕ} (hk : 3 ≤ k) :
    ∃ S T : ∀ n : ℕ, (Fin k → Fin n) → K,
      (fun n : ℕ ↦ ((coordSubrank K (T n) + coordSubrank K (S n) : ℕ) : ℝ)) =Θ[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (1 / ((k : ℝ) - 1))) ∧
      ∀ n : ℕ, n ≤ coordSubrank K (coordDirectSum (T n) (S n)) := by
  have hchoice : ∀ n : ℕ, ∃ p : ((Fin k → Fin n) → K) × ((Fin k → Fin n) → K),
      coordSubrank K p.2 = genericSubrankK K k n ∧
        coordSubrank K p.1 = genericSubrankK K k n ∧
        n ≤ coordSubrank K (coordDirectSum p.2 p.1) := fun n ↦ by
    obtain ⟨S, T, hT, hS, hsum⟩ :=
      exists_coordSubrank_eq_genericSubrankK_and_le_directSum (K := K) (k := k) (by omega) n
    exact ⟨(S, T), hT, hS, hsum⟩
  let P := fun n ↦ Classical.choose (hchoice n)
  have hP := fun n ↦ Classical.choose_spec (hchoice n)
  refine ⟨fun n ↦ (P n).1, fun n ↦ (P n).2, ?_, fun n ↦ (hP n).2.2⟩
  have hfun : (fun n : ℕ ↦ ((coordSubrank K (P n).2 + coordSubrank K (P n).1 : ℕ) : ℝ)) =
      (fun n : ℕ ↦ (2 : ℝ) * (genericSubrankK K k n : ℝ)) := funext fun n ↦ by
    rw [(hP n).1, (hP n).2.1]; push_cast; ring
  rw [hfun]
  exact ((isTheta_const_mul_left (by norm_num : (2 : ℝ) ≠ 0)).mpr isTheta_rfl).trans
    (genericSubrankK_isTheta_rpow K hk)

/-! ### Theorem 3.9 prose erratum: counterexample to "smallest" and sharp "largest" repair -/

/-- For `r = 2`, no triple `(i, j, k) ∈ (Fin 2)^3` has all three entries pairwise distinct, so
`distinctCoordTensorSubmodule K 2 = ⊤`. -/
theorem distinctCoordTensorSubmodule_two_eq_top (K : Type*) [CommSemiring K] :
    distinctCoordTensorSubmodule K 2 = ⊤ := by
  rw [eq_top_iff]
  intro T _
  rw [mem_distinctCoordTensorSubmodule_iff_injective]
  intro x hx
  exfalso
  have hcard := Fintype.card_le_of_injective x hx
  simp at hcard

/-- Parameter set of integers `r` satisfying the hypotheses and generic spanning condition of
Theorem 3.9 (`\label{thm:technical-lower-bound-strong}`). -/
def strongCharacterizationSet (K : Type*) [Field K] (n : Fin 3 → ℕ) : Set ℕ :=
  {r : ℕ | (∀ i : Fin 3, r ≤ n i) ∧ (∀ i : Fin 3, n i - r ≤ r ^ 2) ∧
    ∃ 𝒢 : Set (∀ i : Fin 3, Grassmannian K (n i - r) (Matrix (Fin r) (Fin r) K)),
      @IsOpen _
        (grassmannianTupleZariskiTopology K (fun i ↦ n i - r)
          (fun _ ↦ Matrix (Fin r) (Fin r) K)) 𝒢 ∧
      𝒢.Nonempty ∧
      ∀ X ∈ 𝒢,
        (matSlotSubmodule1 (fun _ ↦ r) (X 0).submodule ⊔
          matSlotSubmodule2 (fun _ ↦ r) (X 1).submodule ⊔
          matSlotSubmodule3 (fun _ ↦ r) (X 2).submodule) ⊔
          distinctCoordTensorSubmodule K r = ⊤}

theorem mem_strongCharacterizationSet_def {K : Type*} [Field K] {n : Fin 3 → ℕ} {r : ℕ} :
    r ∈ strongCharacterizationSet K n ↔
      (∀ i : Fin 3, r ≤ n i) ∧ (∀ i : Fin 3, n i - r ≤ r ^ 2) ∧
      ∃ 𝒢 : Set (∀ i : Fin 3, Grassmannian K (n i - r) (Matrix (Fin r) (Fin r) K)),
        @IsOpen _
          (grassmannianTupleZariskiTopology K (fun i ↦ n i - r)
            (fun _ ↦ Matrix (Fin r) (Fin r) K)) 𝒢 ∧
        𝒢.Nonempty ∧
        ∀ X ∈ 𝒢,
          (matSlotSubmodule1 (fun _ ↦ r) (X 0).submodule ⊔
            matSlotSubmodule2 (fun _ ↦ r) (X 1).submodule ⊔
            matSlotSubmodule3 (fun _ ↦ r) (X 2).submodule) ⊔
            distinctCoordTensorSubmodule K r = ⊤ := Iff.rfl

/-- Counterexample to the prose remark after Theorem 3.9 (`main-arxiv.tex:397, 817`) asserting
that `genericSubrank(n₁, n₂, n₃)` is the *smallest* `r` satisfying
`X₁[1] + X₂[2] + X₃[3] + W_r = K^{r,r,r}`: for `n = (6, 6, 6)` over any characteristic-zero field
`K`, `2 ∈ strongCharacterizationSet K (fun _ ↦ 6)` while `3 ≤ genericSubrank3 K 6`, so
`genericSubrank3 K 6` is not the least element of `strongCharacterizationSet K (fun _ ↦ 6)`. -/
theorem not_isLeast_technical_lower_bound_strong_set_six (K : Type*) [Field K] [CharZero K] :
    2 ∈ strongCharacterizationSet K (fun _ : Fin 3 ↦ 6) ∧
      3 ≤ genericSubrank3 K 6 ∧
      ¬ IsLeast (strongCharacterizationSet K (fun _ : Fin 3 ↦ 6)) (genericSubrank3 K 6) := by
  have h2_mem : 2 ∈ strongCharacterizationSet K (fun _ : Fin 3 ↦ 6) := by
    rw [mem_strongCharacterizationSet_def]
    refine ⟨fun _ ↦ by decide, fun _ ↦ by decide, Set.univ,
      @isOpen_univ _ (grassmannianTupleZariskiTopology K (fun _ : Fin 3 ↦ 6 - 2)
        (fun _ ↦ Matrix (Fin 2) (Fin 2) K)), ?_, fun X _ ↦ by
      rw [distinctCoordTensorSubmodule_two_eq_top, sup_top_eq]⟩
    have hfin : Module.finrank K (Matrix (Fin 2) (Fin 2) K) = 6 - 2 := by
      simp [Module.finrank_matrix]
    exact ⟨fun _ ↦ Grassmannian.ofFinrankEq hfin, trivial⟩
  have h3_le : 3 ≤ genericSubrank3 K 6 :=
    three_mul_le_genericSubrank3 (d := 1) (by decide)
  refine ⟨h2_mem, h3_le, fun hleast ↦ ?_⟩
  have hle2 := hleast.2 h2_mem
  omega

/-- Upper-bound half of the sharp repair of `main-arxiv.tex:397, 817`: every element of
`strongCharacterizationSet K n` is at most `genericSubrank K n`. -/
theorem le_genericSubrank_of_mem_strongCharacterizationSet {K : Type*} [Field K] [Infinite K]
    {n : Fin 3 → ℕ} {r : ℕ} (hr : r ∈ strongCharacterizationSet K n) :
    r ≤ genericSubrank K n := by
  rw [mem_strongCharacterizationSet_def] at hr
  rcases hr with ⟨hle, _, 𝒢, h𝒢, hne, hspan⟩
  exact technical_lower_bound_strong hle h𝒢 hne hspan

/-- Sharp repair of the prose remark after Theorem 3.9 (`main-arxiv.tex:397, 817`): over any
characteristic-zero field `K`, whenever `genericSubrank K n` lies in the admissible dimension
regime `n i - genericSubrank K n ≤ (genericSubrank K n) ^ 2` for all `i : Fin 3`,
`genericSubrank K n` is the **greatest** (maximum) element of `strongCharacterizationSet K n`. -/
theorem isGreatest_strongCharacterizationSet {K : Type*} [Field K] [CharZero K] {n : Fin 3 → ℕ}
    (hdim : ∀ i : Fin 3, n i - genericSubrank K n ≤ (genericSubrank K n) ^ 2) :
    IsGreatest (strongCharacterizationSet K n) (genericSubrank K n) := by
  refine ⟨?_, fun r hr ↦ le_genericSubrank_of_mem_strongCharacterizationSet hr⟩
  rw [mem_strongCharacterizationSet_def]
  have hle : ∀ i : Fin 3, genericSubrank K n ≤ n i :=
    fun i ↦ genericSubrank_le_dim (by decide : 2 ≤ Fintype.card (Fin 3)) n i
  exact ⟨hle, hdim, (technical_lower_bound_strong_iff (genericSubrank K n) hle hdim).mp le_rfl⟩

/-! ### Concrete intended-domain witnesses -/

/-- Intended-domain witness over `ℚ`: `3 ≤ genericSubrank3 ℚ 6 ≤ 4`. -/
theorem witness_genericSubrank3_rat_six :
    3 ≤ genericSubrank3 ℚ 6 ∧ genericSubrank3 ℚ 6 ≤ 4 := by
  refine ⟨three_mul_le_genericSubrank3 (d := 1) (by decide), ?_⟩
  have hsq := genericSubrank3_sq_add_two_le (K := ℚ) (n := 6) (by decide)
  nlinarith

/-- Intended-domain witness over `ℂ`: `6 ≤ genericSubrank3 ℂ 18 ≤ 7`. -/
theorem witness_genericSubrank3_complex_eighteen :
    6 ≤ genericSubrank3 ℂ 18 ∧ genericSubrank3 ℂ 18 ≤ 7 := by
  refine ⟨three_mul_le_genericSubrank3 (d := 2) (by decide), ?_⟩
  have hsq := genericSubrank3_sq_add_two_le (K := ℂ) (n := 18) (by decide)
  nlinarith

/-- Exact higher-order intended-domain value over every infinite field `K`:
`genericSubrankK K 4 20 = 4` (from Theorem 1.5 upper bound `t ^ 3 + 3 ≤ 80` and Theorem 1.6
blow-up lower bound at `k = 4, d = 1`). -/
theorem genericSubrankK_four_twenty_eq_four (K : Type*) [Field K] [Infinite K] :
    genericSubrankK K 4 20 = 4 := by
  have hge : 4 ≤ genericSubrankK K 4 20 :=
    mul_le_genericSubrankK_of_le (k := 4) (d := 1) (by decide) (by decide) (by decide)
  have hpow : genericSubrankK K 4 20 ^ 3 + 3 ≤ 80 := by
    have h := genericSubrank_pow_add_le_sum (K := K) (k := 4) (by decide)
      (n := fun _ : Fin 4 ↦ 20) (by rw [← genericSubrankK_def]; omega)
    simpa [genericSubrankK_def, Finset.sum_const] using h
  have hle : genericSubrankK K 4 20 ≤ 4 := by
    by_contra hlt
    push Not at hlt
    have : 5 ^ 3 ≤ genericSubrankK K 4 20 ^ 3 := Nat.pow_le_pow_left hlt 3
    omega
  omega

end Papers.arxiv_2205_15168
