module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. K. Sharma, Ritumoni Sarma, Neha Arora,
   Vidya Sagar, "Multisecret-sharing scheme with two-level security and its applications in
   Blockchain", arXiv:2209.03670, https://arxiv.org/abs/2209.03670. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03670.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Section 3.2: Multi-Secret Two-Level Scheme and Worked Examples (`arXiv:2209.03670`)

This module proves threshold correctness and cheating detection for the Section 3.2 multi-secret
two-level secret-sharing scheme (`main.tex:362-418`), and formally verifies both worked examples
from the paper:

- Example 3.1 (`main.tex:439-505`): `p = 199`, `(5, 11)` threshold, `H(n) = 3^n mod 199`,
  including formal verification of the single table discrepancy `f(12) = 166 ≠ 116` at
  `main.tex:467`.
- Example 3.2 (`main.tex:507-566`): `p = 113`, `(9, 17)` threshold, `k = 6` message entries,
  `H(n) = n^2 mod 113`, where every table entry and recovery step matches verbatim.

## Main results

- `multiSecret_level1_recover_poly`, `multiSecret_level1_verify`,
  `multiSecret_level1_rejects_cheater`: level-1 Lagrange recovery and honesty verification
  (`main.tex:413-415`).
- `multiSecret_level2_recover_poly`, `multiSecret_recover_coords`,
  `multiSecret_recover_message`, `multiSecret_twoLevel_correct`: level-2 polynomial and
  message recovery (`main.tex:415-418`).
- `ex1Setup`, `ex1_publicSum`, `ex1_alpha`, `ex1_hashAlpha`, `ex1_f_evals`,
  `ex1_f_eval_last_ne_paper`, `ex1_h_evals`, `ex1_recover_first_five`: Example 3.1.
- `ex2Setup`, `ex2_publicSum`, `ex2_alpha`, `ex2_hashAlpha`, `ex2_f_evals`, `ex2_h_evals`,
  `ex2_recover_first_nine`: Example 3.2.
-/

public section

namespace Papers.arxiv_2209_03670

open Polynomial

/-! ### Threshold Correctness and Cheating Detection (Section 3.2.3, `main.tex:412-418`) -/

section Correctness

variable {p t m k : ℕ}

/-- Any coalition of at least `t` honest participants recovers the level-1 verification
polynomial `h(x)` identically by Lagrange interpolation (`main.tex:413`). -/
theorem multiSecret_level1_recover_poly (setup : TwoLevelSetup p t m)
    (H : ZMod p → ZMod p) (s : Fin m → ZMod p)
    {S : Finset (Fin m)} (hS : t ≤ S.card) :
    recoverPoly setup S (fun i : S => multiSecretLevel1Share setup H s i) =
      multiSecretHashPoly t setup.t_le_m H s := by
  have hdeg : (multiSecretHashPoly t setup.t_le_m H s).degree < S.card :=
    lt_of_lt_of_le (degree_multiSecretHashPoly_lt t setup.t_le_m H s) (by exact_mod_cast hS)
  simpa only [multiSecretLevel1Share_eq_eval] using recoverPoly_eq_of_degree_lt setup S hdeg

/-- Any coalition of at least `t` honest participants passes level-1 verification
(`main.tex:415`). -/
theorem multiSecret_level1_verify (setup : TwoLevelSetup p t m)
    (H : ZMod p → ZMod p) (s : Fin m → ZMod p)
    {S : Finset (Fin m)} (hS : t ≤ S.card) :
    verifyLevel1Poly setup (multiSecretHashPoly t setup.t_le_m H s) S
      (fun i : S => multiSecretLevel1Share setup H s i) :=
  (verifyLevel1Poly_iff _ _ _ _).mpr (multiSecret_level1_recover_poly setup H s hS)

/-- If any participant submits an altered level-1 share, level-1 verification rejects
(`main.tex:415`). -/
theorem multiSecret_level1_rejects_cheater (setup : TwoLevelSetup p t m)
    (H : ZMod p → ZMod p) (s : Fin m → ZMod p)
    (S : Finset (Fin m)) (submitted : S → ZMod p)
    (hcheat : ∃ i : S, submitted i ≠ multiSecretLevel1Share setup H s i) :
    ¬ verifyLevel1Poly setup (multiSecretHashPoly t setup.t_le_m H s) S submitted := by
  intro hver
  rcases hcheat with ⟨i, hi⟩
  have hpoly : recoverPoly setup S submitted = multiSecretHashPoly t setup.t_le_m H s :=
    (verifyLevel1Poly_iff _ _ _ _).mp hver
  have heval := congrArg (fun q : Polynomial (ZMod p) => q.eval (setup.a i)) hpoly
  rw [eval_recoverPoly_at_node, ← multiSecretLevel1Share_eq_eval] at heval
  exact hi heval

/-- Any coalition of at least `t` verified participants recovers the level-2 polynomial `f(x)`
identically by Lagrange interpolation (`main.tex:415`). -/
theorem multiSecret_level2_recover_poly (setup : TwoLevelSetup p t m)
    (s : Fin m → ZMod p) {S : Finset (Fin m)} (hS : t ≤ S.card) :
    recoverPoly setup S (fun i : S => multiSecretLevel2Share setup s i) =
      multiSecretPoly t setup.t_le_m s := by
  have hdeg : (multiSecretPoly t setup.t_le_m s).degree < S.card :=
    lt_of_lt_of_le (degree_multiSecretPoly_lt t setup.t_le_m s) (by exact_mod_cast hS)
  simpa only [multiSecretLevel2Share_eq_eval] using recoverPoly_eq_of_degree_lt setup S hdeg

/-- Any coalition of at least `t` verified participants recovers `s_j = s̃ - α_j` for every
`j : Fin t` (`main.tex:417`). -/
theorem multiSecret_recover_coords (setup : TwoLevelSetup p t m)
    (s : Fin m → ZMod p) {S : Finset (Fin m)} (hS : t ≤ S.card) (j : Fin t) :
    multiSecretRecoverCoords setup (publicSum s) S
        (fun i : S => multiSecretLevel2Share setup s i) j =
      s ⟨j.1, lt_of_lt_of_le j.isLt setup.t_le_m⟩ := by
  rw [multiSecretRecoverCoords_eq, multiSecret_level2_recover_poly setup s hS,
    coeff_multiSecretPoly, publicSum_sub_alphaCoeff]

/-- Any coalition of at least `t` verified participants recovers the entire `k`-element secret
message `(s_1, ..., s_k)` for `k ≤ t` (`main.tex:366, 417`). -/
theorem multiSecret_recover_message (setup : TwoLevelSetup p t m) (hk : k ≤ t)
    (s : Fin m → ZMod p) {S : Finset (Fin m)} (hS : t ≤ S.card) (j : Fin k) :
    multiSecretRecoverMessage setup hk (publicSum s) S
        (fun i : S => multiSecretLevel2Share setup s i) j =
      s ⟨j.1, lt_of_lt_of_le j.isLt (le_trans hk setup.t_le_m)⟩ := by
  rw [multiSecretRecoverMessage_eq, multiSecret_recover_coords setup s hS]

/-- Recovery theorem specialized to `combineMessageParity` and a `MultiSecretSetup`: any
coalition of size at least `t` passes level-1 verification and recovers `msg` identically
(`main.tex:365-418`). -/
theorem multiSecret_twoLevel_correct (setup : MultiSecretSetup p t m k)
    (H : ZMod p → ZMod p) (msg : Fin k → ZMod p) (par : Fin (m - k) → ZMod p)
    {S : Finset (Fin m)} (hS : t ≤ S.card) :
    let s := combineMessageParity setup.k_le_m msg par
    verifyLevel1Poly setup.toTwoLevelSetup (multiSecretHashPoly t setup.t_le_m H s) S
        (fun i : S => multiSecretLevel1Share setup.toTwoLevelSetup H s i) ∧
      multiSecretRecoverMessage setup.toTwoLevelSetup setup.k_le_t (publicSum s) S
        (fun i : S => multiSecretLevel2Share setup.toTwoLevelSetup s i) = msg := by
  intro s
  refine ⟨multiSecret_level1_verify setup.toTwoLevelSetup H s hS, ?_⟩
  funext j
  rw [multiSecret_recover_message setup.toTwoLevelSetup setup.k_le_t s hS j]
  exact combineMessageParity_lt setup.k_le_m msg par j

end Correctness

/-! ### Example 3.1 (`main.tex:439-505`, `p = 199`, `(5, 11)`, `H(n) = 3^n mod 199`) -/

section Example1

/-- Public keys `(a_1, ..., a_{11}) = (7, 5, 4, 3, 2, 9, 6, 8, 11, 10, 12)` in `ZMod 199`
(`main.tex:440`). -/
def ex1Keys : Fin 11 → ZMod 199 := ![7, 5, 4, 3, 2, 9, 6, 8, 11, 10, 12]

/-- Multi-secret setup for Example 3.1 (`p = 199`, `t = 5`, `m = 11`, `k = 5`,
`main.tex:440-442`). Also serves as an unconditional non-degenerate witness for
`MultiSecretSetup`. -/
def ex1Setup : MultiSecretSetup 199 5 11 5 where
  prime_p := by norm_num
  one_lt_t := by decide
  t_le_m := by decide
  a := ex1Keys
  a_injective := by
    have h : ∀ i j : Fin 11, ex1Keys i = ex1Keys j → i = j := by decide
    exact fun _ _ hij => h _ _ hij
  a_nonzero := by
    have h : ∀ i : Fin 11, ex1Keys i ≠ 0 := by decide
    exact h
  one_lt_k := by decide
  k_le_t := by decide
  t_lt_m := by decide

/-- Secret vector `s = (7, 9, 2, 3, 7, 5, 4, 9, 3, 21, 27)` in `ZMod 199` (`main.tex:442`). -/
def ex1Secret : Fin 11 → ZMod 199 := ![7, 9, 2, 3, 7, 5, 4, 9, 3, 21, 27]

/-- One-way function `H(n) = 3^n mod 199` on standard representatives `n.val` (`main.tex:444`). -/
def ex1Hash (n : ZMod 199) : ZMod 199 := (3 : ZMod 199) ^ n.val

/-- `ex1Hash` is non-constant (`ex1Hash 0 = 1 ≠ 3 = ex1Hash 1`). -/
theorem ex1Hash_zero_ne_one : ex1Hash 0 ≠ ex1Hash 1 := by
  decide

/-- In Example 3.1, the public sum is `s̃ = 97` (`main.tex:446`). -/
theorem ex1_publicSum : publicSum ex1Secret = 97 := by
  rw [publicSum_eq_sum]
  decide

/-- In Example 3.1, `(α_1, ..., α_5) = (90, 88, 95, 94, 90)` (`main.tex:448`). -/
theorem ex1_alpha :
    (fun j : Fin 5 => alphaCoeff ex1Secret ⟨j.1, by omega⟩) = ![90, 88, 95, 94, 90] := by
  funext j
  rw [alphaCoeff_eq_publicSum_sub, ex1_publicSum]
  revert j
  decide

/-- In Example 3.1, `(H(α_1), ..., H(α_5)) = (188, 43, 113, 104, 188)` (`main.tex:448`). -/
theorem ex1_hashAlpha :
    (fun j : Fin 5 => ex1Hash (alphaCoeff ex1Secret ⟨j.1, by omega⟩)) =
      ![188, 43, 113, 104, 188] := by
  funext j
  have hα := congrFun ex1_alpha j
  rw [hα]
  clear hα
  revert j
  decide

/-- Exact level-2 shares `f(a_i) mod 199` for all 11 participants in Example 3.1
(`main.tex:467`); note the 11th entry is `f(12) = 166`, correcting the typo `116` in
`main.tex:467`. -/
theorem ex1_f_evals :
    (fun i : Fin 11 => multiSecretLevel2Share ex1Setup.toTwoLevelSetup ex1Secret i) =
      ![167, 61, 173, 92, 52, 147, 90, 170, 70, 117, 166] := by
  funext i
  rw [multiSecretLevel2Share_eq_eval, eval_multiSecretPoly]
  have hsum :
      (∑ j : Fin 5, alphaCoeff ex1Secret ⟨j.1, by omega⟩ * ex1Setup.a i ^ (j : ℕ)) =
        ∑ j : Fin 5, (![90, 88, 95, 94, 90] : Fin 5 → ZMod 199) j * ex1Keys i ^ (j : ℕ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hα := congrFun ex1_alpha j
    rw [hα]
    rfl
  rw [hsum]
  have hdec :
      ∀ idx : Fin 11,
        (∑ j : Fin 5, (![90, 88, 95, 94, 90] : Fin 5 → ZMod 199) j * ex1Keys idx ^ (j : ℕ)) =
          (![167, 61, 173, 92, 52, 147, 90, 170, 70, 117, 166] : Fin 11 → ZMod 199) idx := by
    decide
  exact hdec i

/-- Witness of the single table entry discrepancy at `main.tex:467`: `f(a_{11}) = f(12) = 166`
in `ZMod 199`, whereas `main.tex:467` prints `116`. -/
theorem ex1_f_eval_last_ne_paper :
    multiSecretLevel2Share ex1Setup.toTwoLevelSetup ex1Secret ⟨10, by decide⟩ = 166 ∧
      multiSecretLevel2Share ex1Setup.toTwoLevelSetup ex1Secret ⟨10, by decide⟩ ≠ 116 := by
  have h := congrFun ex1_f_evals ⟨10, by decide⟩
  refine ⟨h, ?_⟩
  rw [h]
  decide

/-- Exact level-1 shares `h(a_i) mod 199` for all 11 participants in Example 3.1
(`main.tex:468`). -/
theorem ex1_h_evals :
    (fun i : Fin 11 => multiSecretLevel1Share ex1Setup.toTwoLevelSetup ex1Hash ex1Secret i) =
      ![163, 0, 38, 67, 188, 40, 185, 36, 65, 147, 34] := by
  funext i
  rw [multiSecretLevel1Share_eq_eval, eval_multiSecretHashPoly]
  have hsum :
      (∑ j : Fin 5, ex1Hash (alphaCoeff ex1Secret ⟨j.1, by omega⟩) * ex1Setup.a i ^ (j : ℕ)) =
        ∑ j : Fin 5, (![188, 43, 113, 104, 188] : Fin 5 → ZMod 199) j * ex1Keys i ^ (j : ℕ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hα := congrFun ex1_hashAlpha j
    rw [hα]
    rfl
  rw [hsum]
  have hdec :
      ∀ idx : Fin 11,
        (∑ j : Fin 5, (![188, 43, 113, 104, 188] : Fin 5 → ZMod 199) j * ex1Keys idx ^ (j : ℕ)) =
          (![163, 0, 38, 67, 188, 40, 185, 36, 65, 147, 34] : Fin 11 → ZMod 199) idx := by
    decide
  exact hdec i

/-- The first 5 participants `{P_1, ..., P_5}` in Example 3.1 (`main.tex:472-503`). -/
def ex1Coalition : Finset (Fin 11) := {0, 1, 2, 3, 4}

/-- Coalition `{P_1, ..., P_5}` passes level-1 verification and recovers the 5-element message
`(7, 9, 2, 3, 7)` in Example 3.1 (`main.tex:472-503`). -/
theorem ex1_recover_first_five :
    verifyLevel1Poly ex1Setup.toTwoLevelSetup
        (multiSecretHashPoly 5 ex1Setup.t_le_m ex1Hash ex1Secret) ex1Coalition
        (fun i : ex1Coalition =>
          multiSecretLevel1Share ex1Setup.toTwoLevelSetup ex1Hash ex1Secret i) ∧
      multiSecretRecoverMessage ex1Setup.toTwoLevelSetup ex1Setup.k_le_t 97 ex1Coalition
        (fun i : ex1Coalition =>
          multiSecretLevel2Share ex1Setup.toTwoLevelSetup ex1Secret i) = ![7, 9, 2, 3, 7] := by
  have hcard : 5 ≤ ex1Coalition.card := by decide
  refine ⟨multiSecret_level1_verify ex1Setup.toTwoLevelSetup ex1Hash ex1Secret hcard, ?_⟩
  funext j
  rw [← ex1_publicSum,
    multiSecret_recover_message ex1Setup.toTwoLevelSetup ex1Setup.k_le_t ex1Secret hcard j]
  fin_cases j <;> decide

end Example1

/-! ### Example 3.2 (`main.tex:507-566`, `p = 113`, `(9, 17)`, `k = 6`, `H(n) = n^2 mod 113`) -/

section Example2

/-- Public keys `a_i = i` (`1 ≤ i ≤ 17`) in `ZMod 113` (`main.tex:509`). -/
def ex2Keys (i : Fin 17) : ZMod 113 := ((i : ℕ) + 1 : ZMod 113)

/-- Multi-secret setup for Example 3.2 (`p = 113`, `t = 9`, `m = 17`, `k = 6`,
`main.tex:509-513`). -/
def ex2Setup : MultiSecretSetup 113 9 17 6 where
  prime_p := by norm_num
  one_lt_t := by decide
  t_le_m := by decide
  a := ex2Keys
  a_injective := by
    have h : ∀ i j : Fin 17, ex2Keys i = ex2Keys j → i = j := by decide
    exact fun _ _ hij => h _ _ hij
  a_nonzero := by
    have h : ∀ i : Fin 17, ex2Keys i ≠ 0 := by decide
    exact h
  one_lt_k := by decide
  k_le_t := by decide
  t_lt_m := by decide

/-- Secret vector `s = (3, 5, 7, 9, 11, 3, 5, 6, 2, 1, 7, 8, 6, 2, 5, 1, 4)` in `ZMod 113`
(`main.tex:511`). -/
def ex2Secret : Fin 17 → ZMod 113 :=
  ![3, 5, 7, 9, 11, 3, 5, 6, 2, 1, 7, 8, 6, 2, 5, 1, 4]

/-- One-way function `H(n) = n^2 mod 113` (`main.tex:515`). -/
def ex2Hash (n : ZMod 113) : ZMod 113 := n ^ 2

/-- In Example 3.2, the public sum is `s̃ = 85` (`main.tex:518`). -/
theorem ex2_publicSum : publicSum ex2Secret = 85 := by
  rw [publicSum_eq_sum]
  decide

/-- In Example 3.2, `(α_1, ..., α_9) = (82, 80, 78, 76, 74, 82, 80, 79, 83)`
(`main.tex:520`). -/
theorem ex2_alpha :
    (fun j : Fin 9 => alphaCoeff ex2Secret ⟨j.1, by omega⟩) =
      ![82, 80, 78, 76, 74, 82, 80, 79, 83] := by
  funext j
  rw [alphaCoeff_eq_publicSum_sub, ex2_publicSum]
  revert j
  decide

/-- In Example 3.2, `(H(α_1), ..., H(α_9)) = (57, 72, 95, 13, 52, 57, 72, 26, 109)`
(`main.tex:520`). -/
theorem ex2_hashAlpha :
    (fun j : Fin 9 => ex2Hash (alphaCoeff ex2Secret ⟨j.1, by omega⟩)) =
      ![57, 72, 95, 13, 52, 57, 72, 26, 109] := by
  funext j
  have hα := congrFun ex2_alpha j
  rw [hα]
  clear hα
  revert j
  decide

/-- Exact level-2 shares `f(a_i) mod 113` for all 17 participants in Example 3.2
(`main.tex:534`). -/
theorem ex2_f_evals :
    (fun i : Fin 17 => multiSecretLevel2Share ex2Setup.toTwoLevelSetup ex2Secret i) =
      ![36, 92, 92, 63, 16, 9, 28, 96, 68, 104, 52, 106, 84, 47, 73, 3, 41] := by
  funext i
  rw [multiSecretLevel2Share_eq_eval, eval_multiSecretPoly]
  have hsum :
      (∑ j : Fin 9, alphaCoeff ex2Secret ⟨j.1, by omega⟩ * ex2Setup.a i ^ (j : ℕ)) =
        ∑ j : Fin 9,
          (![82, 80, 78, 76, 74, 82, 80, 79, 83] : Fin 9 → ZMod 113) j * ex2Keys i ^ (j : ℕ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hα := congrFun ex2_alpha j
    rw [hα]
    rfl
  rw [hsum]
  have hdec :
      ∀ idx : Fin 17,
        (∑ j : Fin 9,
            (![82, 80, 78, 76, 74, 82, 80, 79, 83] : Fin 9 → ZMod 113) j *
              ex2Keys idx ^ (j : ℕ)) =
          (![36, 92, 92, 63, 16, 9, 28, 96, 68, 104, 52, 106, 84, 47, 73, 3, 41] :
            Fin 17 → ZMod 113) idx := by
    decide
  exact hdec i

/-- Exact level-1 shares `h(a_i) mod 113` for all 17 participants in Example 3.2
(`main.tex:535`). -/
theorem ex2_h_evals :
    (fun i : Fin 17 => multiSecretLevel1Share ex2Setup.toTwoLevelSetup ex2Hash ex2Secret i) =
      ![101, 83, 44, 108, 1, 65, 66, 89, 100, 37, 3, 105, 19, 27, 45, 25, 0] := by
  funext i
  rw [multiSecretLevel1Share_eq_eval, eval_multiSecretHashPoly]
  have hsum :
      (∑ j : Fin 9,
          ex2Hash (alphaCoeff ex2Secret ⟨j.1, by omega⟩) * ex2Setup.a i ^ (j : ℕ)) =
        ∑ j : Fin 9,
          (![57, 72, 95, 13, 52, 57, 72, 26, 109] : Fin 9 → ZMod 113) j *
            ex2Keys i ^ (j : ℕ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hα := congrFun ex2_hashAlpha j
    rw [hα]
    rfl
  rw [hsum]
  have hdec :
      ∀ idx : Fin 17,
        (∑ j : Fin 9,
            (![57, 72, 95, 13, 52, 57, 72, 26, 109] : Fin 9 → ZMod 113) j *
              ex2Keys idx ^ (j : ℕ)) =
          (![101, 83, 44, 108, 1, 65, 66, 89, 100, 37, 3, 105, 19, 27, 45, 25, 0] :
            Fin 17 → ZMod 113) idx := by
    decide
  exact hdec i

/-- The first 9 participants `{P_1, ..., P_9}` in Example 3.2 (`main.tex:538-565`). -/
def ex2Coalition : Finset (Fin 17) := {0, 1, 2, 3, 4, 5, 6, 7, 8}

/-- Coalition `{P_1, ..., P_9}` passes level-1 verification, recovers all 9 coordinates
`(3, 5, 7, 9, 11, 3, 5, 6, 2)`, and extracts the 6-element message `(3, 5, 7, 9, 11, 3)`
in Example 3.2 (`main.tex:538-565`). -/
theorem ex2_recover_first_nine :
    verifyLevel1Poly ex2Setup.toTwoLevelSetup
        (multiSecretHashPoly 9 ex2Setup.t_le_m ex2Hash ex2Secret) ex2Coalition
        (fun i : ex2Coalition =>
          multiSecretLevel1Share ex2Setup.toTwoLevelSetup ex2Hash ex2Secret i) ∧
      multiSecretRecoverCoords ex2Setup.toTwoLevelSetup 85 ex2Coalition
        (fun i : ex2Coalition =>
          multiSecretLevel2Share ex2Setup.toTwoLevelSetup ex2Secret i) =
        ![3, 5, 7, 9, 11, 3, 5, 6, 2] ∧
      multiSecretRecoverMessage ex2Setup.toTwoLevelSetup ex2Setup.k_le_t 85 ex2Coalition
        (fun i : ex2Coalition =>
          multiSecretLevel2Share ex2Setup.toTwoLevelSetup ex2Secret i) =
        ![3, 5, 7, 9, 11, 3] := by
  have hcard : 9 ≤ ex2Coalition.card := by decide
  refine ⟨multiSecret_level1_verify ex2Setup.toTwoLevelSetup ex2Hash ex2Secret hcard, ?_, ?_⟩
  · funext j
    rw [← ex2_publicSum,
      multiSecret_recover_coords ex2Setup.toTwoLevelSetup ex2Secret hcard j]
    fin_cases j <;> decide
  · funext j
    rw [← ex2_publicSum,
      multiSecret_recover_message ex2Setup.toTwoLevelSetup ex2Setup.k_le_t ex2Secret hcard j]
    fin_cases j <;> decide

end Example2

end Papers.arxiv_2209_03670
