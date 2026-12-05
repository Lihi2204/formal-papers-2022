module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "Unique Optima of the Delsarte
   Linear Program", arXiv:2204.06090, https://arxiv.org/abs/2204.06090, DOI:
   https://doi.org/10.1007/s10623-023-01191-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06090.KrawtchoukDecomp
public import TauCeti.InformationTheory.Coding.ParityExtension
public import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Extending and Puncturing Quasicodes, Parity, and Symmetry

This module formalizes Section 5 of Rupert Li, *Unique Optima of the Delsarte Linear Program*,
along with the parity and symmetry theorems stated in Section 4 (`\label{theorem: parity}` and
`\label{theorem: symmetry}`):

1. **Evenness and Krawtchouk symmetry**: equivalence between evenness (`A_i = 0` for odd `i`) and
   symmetry of the Krawtchouk decomposition (`b_j = b_{n - j}`).
2. **Quasicode and binary-code parity extension**: `extendQuasicode` preserves feasibility while
   rounding minimum distance up to `2 * ((d + 1) / 2)`, preserves the objective value, produces
   even quasicodes, and matches both `extendParityCode` and `TauCeti.parityExtend` /
   `TauCeti.parityExtension` on binary codes over `ZMod 2`, including `Set.hammingMinDist` and
   `TauCeti.BinaryCode.IsEven` bridges.
3. **Quasicode puncturing**: `punctureQuasicode` truncates `b` to `(b_0, ..., b_{n-1})`, maps
   `(n, d)`-quasicodes (`2 ≤ d`) to `(n - 1, d - 1)`-quasicodes with support inside
   `(S ∪ (S - 1)) \ {n}`, preserves the objective value, and yields `optimalValue n (2e) =
   optimalValue (n - 1) (2e - 1)` for `1 ≤ e`.
4. **Parity, symmetry, and uniqueness implications**: existence of symmetric optimal quasicodes for
   even `d`, parity-matched optima `A^E` and `A^O` for `(n, 2e)` and `(n - 1, 2e - 1)` with
   `A_i^E = A_{i - 1}^O + A_i^O`, binomial ratio identity, and uniqueness transfer `(n - 1, 2e - 1)
   → (n, 2e)`.

The symmetry-constrained LP equivalence (`\label{proposition: symmetry implies parity}`) is
formalized in `Papers/arxiv-2204.06090/SymmetryConstrainedLP.lean`.

## Main declarations

- `Papers.«arxiv-2204.06090».krawtchoukDecomp_symm_iff_odd_eq_zero`,
  `Papers.«arxiv-2204.06090».isEvenQuasicode_iff_krawtchoukDecomp_symm`,
  `Papers.«arxiv-2204.06090».IsQuasicode.isEvenQuasicode_iff_krawtchoukDecomp_symm`.
- `Papers.«arxiv-2204.06090».extendQuasicode`,
  `Papers.«arxiv-2204.06090».extendQuasicode_def`,
  `Papers.«arxiv-2204.06090».extendQuasicode_apply`,
  `Papers.«arxiv-2204.06090».extendQuasicode_zero`,
  `Papers.«arxiv-2204.06090».extendQuasicode_of_odd`,
  `Papers.«arxiv-2204.06090».extendQuasicode_of_even_pos`,
  `Papers.«arxiv-2204.06090».sum_extendQuasicode_mul`,
  `Papers.«arxiv-2204.06090».primalObj_extendQuasicode`,
  `Papers.«arxiv-2204.06090».isEvenQuasicode_extendQuasicode`,
  `Papers.«arxiv-2204.06090».extension_krawtchouk_lemma`,
  `Papers.«arxiv-2204.06090».extendQuasicode_isQuasicode`,
  `Papers.«arxiv-2204.06090».optimalValue_le_optimalValue_extend`.
- `Papers.«arxiv-2204.06090».extendParityCode`,
  `Papers.«arxiv-2204.06090».extendParityCode_def`,
  `Papers.«arxiv-2204.06090».mem_extendParityCode`,
  `Papers.«arxiv-2204.06090».card_extendParityCode`,
  `Papers.«arxiv-2204.06090».extendParityCode_nonempty`,
  `Papers.«arxiv-2204.06090».hammingDist_extendParityCodeWord`,
  `Papers.«arxiv-2204.06090».minDist_extendParityCode`,
  `Papers.«arxiv-2204.06090».codeDistDist_extendParityCode`,
  `Papers.«arxiv-2204.06090».parityExtend_comp_finSuccEquivLast`,
  `Papers.«arxiv-2204.06090».mem_extendParityCode_iff_parityExtend`,
  `Papers.«arxiv-2204.06090».extendParityCode_eq_image_parityExtend`,
  `Papers.«arxiv-2204.06090».hammingDist_parityExtend`,
  `Papers.«arxiv-2204.06090».hammingMinDist_image_parityExtend`,
  `Papers.«arxiv-2204.06090».hammingMinDist_parityExtension`,
  `Papers.«arxiv-2204.06090».isEven_parityExtension`,
  `Papers.«arxiv-2204.06090».isEvenQuasicode_codeDistDist_of_isEven`,
  `Papers.«arxiv-2204.06090».codeDistDist_image_parityExtend`,
  `Papers.«arxiv-2204.06090».hammingMinDist_extendParityCode`.
- `Papers.«arxiv-2204.06090».punctureQuasicode`,
  `Papers.«arxiv-2204.06090».punctureQuasicode_def`,
  `Papers.«arxiv-2204.06090».krawtchoukDecomp_punctureQuasicode`,
  `Papers.«arxiv-2204.06090».primalObj_punctureQuasicode`,
  `Papers.«arxiv-2204.06090».punctureQuasicode_isQuasicode`,
  `Papers.«arxiv-2204.06090».optimalValue_le_optimalValue_puncture`,
  `Papers.«arxiv-2204.06090».optimalValue_even_eq_pred_odd`.
- `Papers.«arxiv-2204.06090».exists_symm_primalOptimal_even`,
  `Papers.«arxiv-2204.06090».exists_primalOptimal_parity_agree`,
  `Papers.«arxiv-2204.06090».exists_primalOptimal_parity_implications`,
  `Papers.«arxiv-2204.06090».hasUniquePrimalOptimum_even_of_pred_odd`.

## Source correspondence

Formalizes Section 5 (up to `\label{theorem: uniqueness implications}`) and the deferred
parity/symmetry theorems of Section 4 of Rupert Li, *Unique Optima of the Delsarte Linear Program*,
`arXiv:2204.06090` (`unique_optimum_LP.tex`, lines 669–856):

- Lines 686–692 (evenness vs Krawtchouk symmetry):
  `Papers.«arxiv-2204.06090».krawtchoukDecomp_symm_iff_odd_eq_zero`,
  `Papers.«arxiv-2204.06090».isEvenQuasicode_iff_krawtchoukDecomp_symm`,
  `Papers.«arxiv-2204.06090».IsQuasicode.isEvenQuasicode_iff_krawtchoukDecomp_symm`.
- `\label{lemma: extension lemma}`: `Papers.«arxiv-2204.06090».extension_krawtchouk_lemma`.
- `\label{proposition: extension quasicode}`:
  `Papers.«arxiv-2204.06090».extendQuasicode`,
  `Papers.«arxiv-2204.06090».extendQuasicode_isQuasicode`,
  `Papers.«arxiv-2204.06090».optimalValue_le_optimalValue_extend`.
- Lines 700–705 (parity-check extension of binary codes):
  `Papers.«arxiv-2204.06090».extendParityCode`,
  `Papers.«arxiv-2204.06090».minDist_extendParityCode`,
  `Papers.«arxiv-2204.06090».codeDistDist_extendParityCode`,
  `Papers.«arxiv-2204.06090».parityExtend_comp_finSuccEquivLast`,
  `Papers.«arxiv-2204.06090».mem_extendParityCode_iff_parityExtend`,
  `Papers.«arxiv-2204.06090».extendParityCode_eq_image_parityExtend`,
  `Papers.«arxiv-2204.06090».hammingDist_parityExtend`,
  `Papers.«arxiv-2204.06090».hammingMinDist_image_parityExtend`,
  `Papers.«arxiv-2204.06090».hammingMinDist_parityExtension`,
  `Papers.«arxiv-2204.06090».isEven_parityExtension`,
  `Papers.«arxiv-2204.06090».isEvenQuasicode_codeDistDist_of_isEven`,
  `Papers.«arxiv-2204.06090».codeDistDist_image_parityExtend`,
  `Papers.«arxiv-2204.06090».hammingMinDist_extendParityCode`.
- `\label{proposition: puncture quasicode}`:
  `Papers.«arxiv-2204.06090».punctureQuasicode`,
  `Papers.«arxiv-2204.06090».punctureQuasicode_isQuasicode`,
  `Papers.«arxiv-2204.06090».optimalValue_le_optimalValue_puncture`,
  `Papers.«arxiv-2204.06090».optimalValue_even_eq_pred_odd`.
- `\label{theorem: symmetry}`: `Papers.«arxiv-2204.06090».exists_symm_primalOptimal_even`.
- `\label{theorem: parity}`: `Papers.«arxiv-2204.06090».exists_primalOptimal_parity_agree`.
- `\label{theorem: uniqueness implications}`:
  `Papers.«arxiv-2204.06090».exists_primalOptimal_parity_implications`,
  `Papers.«arxiv-2204.06090».hasUniquePrimalOptimum_even_of_pred_odd`.
-/

public section

namespace Papers.arxiv_2204_06090

open Finset

/-! ### Evenness and Krawtchouk Decomposition Symmetry -/

section EvennessSymmetry

private lemma fin_rev_val {n : ℕ} (j : Fin (n + 1)) : (j.rev : ℕ) = n - (j : ℕ) := by
  rw [Fin.val_rev]; omega

private lemma sum_fin_rev {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ j : Fin (n + 1), f j.rev = ∑ j : Fin (n + 1), f j :=
  Finset.sum_bij (fun j _ ↦ j.rev) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.rev_inj.mp h) (fun j _ ↦ ⟨j.rev, Finset.mem_univ _, Fin.rev_rev j⟩)
    (fun _ _ ↦ rfl)

private lemma sum_symm_mul_krawtchouk_odd_eq_zero {n : ℕ} {b : Fin (n + 1) → ℝ}
    (hsymm : ∀ j : Fin (n + 1), b j = b j.rev) {i : Fin (n + 1)} (hodd : Odd (i : ℕ)) :
    ∑ j : Fin (n + 1), b j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) = 0 := by
  have hin : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hS :
      ∑ j : Fin (n + 1), b j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) =
        -(∑ j : Fin (n + 1), b j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) := by
    conv_lhs => rw [← sum_fin_rev (fun j ↦ b j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
    have hsub := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_sub_left hjn hin)
    push_cast at hsub
    rw [fin_rev_val, hsub, hodd.neg_one_pow, ← hsymm j]; ring
  linarith

/-- A vector `A : Fin (n + 1) → ℝ` has symmetric Krawtchouk decomposition (`b_j = b_{n - j}`)
if and only if every odd-weight coordinate `A_i` vanishes. -/
theorem krawtchoukDecomp_symm_iff_odd_eq_zero (n : ℕ) (A : Fin (n + 1) → ℝ) :
    (∀ j : Fin (n + 1), krawtchoukDecomp n A j = krawtchoukDecomp n A j.rev) ↔
      ∀ i : Fin (n + 1), Odd (i : ℕ) → A i = 0 := by
  constructor
  · intro hsymm i hodd
    have hinv := congrFun (invKrawtchoukDecomp_krawtchoukDecomp n A) i
    rw [← hinv, invKrawtchoukDecomp_apply,
      sum_symm_mul_krawtchouk_odd_eq_zero hsymm hodd, mul_zero, zero_div]
  · intro hodd j
    have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
    rw [krawtchoukDecomp_apply, krawtchoukDecomp_apply, fin_rev_val, Nat.choose_symm hjn]
    refine congrArg (· / (n.choose (j : ℕ) : ℝ)) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hin : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
    rcases Nat.even_or_odd (i : ℕ) with hev | hod
    · have hsub := congrArg (Int.cast (R := ℝ)) (Krawtchouk.tauCeti_two_sub_left hjn hin)
      push_cast at hsub; rw [hsub, hev.neg_one_pow, one_mul]
    · rw [hodd i hod, zero_mul, zero_mul]

/-- For any nonnegative vector `A : Fin (n + 1) → ℝ`, `IsEvenQuasicode A` holds if and only if
its Krawtchouk decomposition is symmetric (`b_j = b_{n - j}`). -/
theorem isEvenQuasicode_iff_krawtchoukDecomp_symm {n : ℕ} {A : Fin (n + 1) → ℝ}
    (hnonneg : ∀ i : Fin (n + 1), 0 ≤ A i) :
    IsEvenQuasicode A ↔
      ∀ j : Fin (n + 1), krawtchoukDecomp n A j = krawtchoukDecomp n A j.rev :=
  (isEvenQuasicode_iff_odd_eq_zero hnonneg).trans (krawtchoukDecomp_symm_iff_odd_eq_zero n A).symm

/-- For any primal quasicode `A`, `IsEvenQuasicode A` holds if and only if its Krawtchouk
decomposition is symmetric (`b_j = b_{n - j}`). -/
theorem IsQuasicode.isEvenQuasicode_iff_krawtchoukDecomp_symm {n d : ℕ} {A : Fin (n + 1) → ℝ}
    (hA : IsQuasicode n d A) :
    IsEvenQuasicode A ↔
      ∀ j : Fin (n + 1), krawtchoukDecomp n A j = krawtchoukDecomp n A j.rev :=
  Papers.arxiv_2204_06090.isEvenQuasicode_iff_krawtchoukDecomp_symm hA.nonneg

end EvennessSymmetry

/-! ### Quasicode and Binary-Code Parity Extension -/

section Extension

/-- Parity-check extension of a vector `A : Fin (n + 1) → ℝ` to `Fin (n + 2) → ℝ`:
`A'_i = 0` for odd `i`, and `A'_i = A_i + A_{i - 1}` for even `i` (treating out-of-range
indices as `0`). -/
def extendQuasicode (n : ℕ) (A : Fin (n + 1) → ℝ) (i : Fin (n + 2)) : ℝ :=
  if Odd (i : ℕ) then 0
  else
    (if hi : (i : ℕ) ≤ n then A ⟨(i : ℕ), Nat.lt_succ_of_le hi⟩ else 0) +
      (if hi0 : 1 ≤ (i : ℕ) then A ⟨(i : ℕ) - 1, by omega⟩ else 0)

/-- Definitional expansion of `extendQuasicode`. -/
lemma extendQuasicode_def (n : ℕ) (A : Fin (n + 1) → ℝ) :
    extendQuasicode n A = fun i : Fin (n + 2) ↦
      if Odd (i : ℕ) then 0
      else
        (if hi : (i : ℕ) ≤ n then A ⟨(i : ℕ), Nat.lt_succ_of_le hi⟩ else 0) +
          (if hi0 : 1 ≤ (i : ℕ) then A ⟨(i : ℕ) - 1, by omega⟩ else 0) := by rfl

/-- Pointwise evaluation of `extendQuasicode`. -/
@[grind =]
lemma extendQuasicode_apply (n : ℕ) (A : Fin (n + 1) → ℝ) (i : Fin (n + 2)) :
    extendQuasicode n A i =
      if Odd (i : ℕ) then 0
      else
        (if hi : (i : ℕ) ≤ n then A ⟨(i : ℕ), Nat.lt_succ_of_le hi⟩ else 0) +
          (if hi0 : 1 ≤ (i : ℕ) then A ⟨(i : ℕ) - 1, by omega⟩ else 0) := by rfl

/-- The `0`-th entry of `extendQuasicode n A` equals `A 0`. -/
@[simp]
theorem extendQuasicode_zero (n : ℕ) (A : Fin (n + 1) → ℝ) :
    extendQuasicode n A 0 = A 0 := by
  rw [extendQuasicode_apply]; simp

/-- Every odd coordinate of `extendQuasicode n A` vanishes. -/
theorem extendQuasicode_of_odd {n : ℕ} (A : Fin (n + 1) → ℝ) {i : Fin (n + 2)}
    (hodd : Odd (i : ℕ)) : extendQuasicode n A i = 0 := by
  rw [extendQuasicode_apply]; simp [hodd]

/-- Evaluation of `extendQuasicode n A` at a positive even index `i`. -/
theorem extendQuasicode_of_even_pos {n : ℕ} (A : Fin (n + 1) → ℝ) {i : Fin (n + 2)}
    (hev : Even (i : ℕ)) (hi0 : 1 ≤ (i : ℕ)) :
    extendQuasicode n A i =
      (if hi : (i : ℕ) ≤ n then A ⟨(i : ℕ), Nat.lt_succ_of_le hi⟩ else 0) +
        A ⟨(i : ℕ) - 1, by omega⟩ := by
  rw [extendQuasicode_apply]
  simp only [Nat.not_odd_iff_even.mpr hev, ↓reduceIte, hi0, ↓reduceDIte]

/-- Weighted sum identity for `extendQuasicode`:
`∑_{i=0}^{n+1} A'_i f(i) = ∑_{i=0}^n A_i f(2 ⌈i / 2⌉)`. -/
theorem sum_extendQuasicode_mul (n : ℕ) (A : Fin (n + 1) → ℝ) (f : ℕ → ℝ) :
    ∑ i : Fin (n + 2), extendQuasicode n A i * f (i : ℕ) =
      ∑ i : Fin (n + 1), A i * f (2 * (((i : ℕ) + 1) / 2)) := by
  have hsplit :
      ∑ i : Fin (n + 2), extendQuasicode n A i * f (i : ℕ) =
        (∑ i : Fin (n + 2),
          if Even (i : ℕ) then
            (if hi : (i : ℕ) ≤ n then A ⟨(i : ℕ), Nat.lt_succ_of_le hi⟩ * f (i : ℕ) else 0)
          else 0) +
        ∑ i : Fin (n + 2),
          if Even (i : ℕ) then
            (if hi0 : 1 ≤ (i : ℕ) then A ⟨(i : ℕ) - 1, by omega⟩ * f (i : ℕ) else 0)
          else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [extendQuasicode_apply]
    rcases Nat.even_or_odd (i : ℕ) with hev | hodd
    · simp only [Nat.not_odd_iff_even.mpr hev, ↓reduceIte, hev, add_mul]
      congr 1 <;> split_ifs <;> ring
    · simp only [hodd, ↓reduceIte, zero_mul, Nat.not_even_iff_odd.mpr hodd, add_zero]
  have hsum1 :
      (∑ i : Fin (n + 2),
        if Even (i : ℕ) then
          (if hi : (i : ℕ) ≤ n then A ⟨(i : ℕ), Nat.lt_succ_of_le hi⟩ * f (i : ℕ) else 0)
        else 0) =
        ∑ i : Fin (n + 1), if Even (i : ℕ) then A i * f (i : ℕ) else 0 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) ≤ n) := by simp
    simp only [hlast, ↓reduceDIte, ite_self, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
    simp only [Fin.val_castSucc, hi, ↓reduceDIte, Fin.eta]
  have hsum2 :
      (∑ i : Fin (n + 2),
        if Even (i : ℕ) then
          (if hi0 : 1 ≤ (i : ℕ) then A ⟨(i : ℕ) - 1, by omega⟩ * f (i : ℕ) else 0)
        else 0) =
        ∑ i : Fin (n + 1), if Odd (i : ℕ) then A i * f ((i : ℕ) + 1) else 0 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.not_le.mpr zero_lt_one, ↓reduceDIte, ite_self, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_succ, Nat.le_add_left, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
    rcases Nat.even_or_odd (i : ℕ) with hev | hodd
    · have hnot : ¬ Even ((i : ℕ) + 1) :=
        Nat.not_even_iff_odd.mpr (by rcases hev with ⟨m, hm⟩; exact ⟨m, by omega⟩)
      simp [hnot, Nat.not_odd_iff_even.mpr hev]
    · simp [hodd, hodd.add_one]
  rw [hsplit, hsum1, hsum2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Nat.even_or_odd (i : ℕ) with hev | hodd
  · have hceil : 2 * (((i : ℕ) + 1) / 2) = (i : ℕ) := by rcases hev with ⟨m, hm⟩; omega
    simp [hev, Nat.not_odd_iff_even.mpr hev, hceil]
  · have hceil : 2 * (((i : ℕ) + 1) / 2) = (i : ℕ) + 1 := by rcases hodd with ⟨m, hm⟩; omega
    simp [hodd, Nat.not_even_iff_odd.mpr hodd, hceil]

/-- `extendQuasicode` preserves the primal objective value. -/
@[simp]
theorem primalObj_extendQuasicode (n : ℕ) (A : Fin (n + 1) → ℝ) :
    primalObj (extendQuasicode n A) = primalObj A := by
  rw [primalObj_def, primalObj_def]
  simpa using sum_extendQuasicode_mul n A (fun _ ↦ 1)

/-- For any nonnegative vector `A`, `extendQuasicode n A` is an even quasicode candidate. -/
theorem isEvenQuasicode_extendQuasicode {n : ℕ} {A : Fin (n + 1) → ℝ}
    (hA : ∀ i : Fin (n + 1), 0 ≤ A i) :
    IsEvenQuasicode (extendQuasicode n A) := by
  refine (isEvenQuasicode_iff_odd_eq_zero fun i ↦ ?_).mpr
    fun i hodd ↦ extendQuasicode_of_odd A hodd
  rw [extendQuasicode_apply]; split_ifs <;> simp_all [add_nonneg]

/-- Binary Krawtchouk extension identity: for `1 ≤ j ≤ n + 1` and `0 ≤ i ≤ n`,
`K_j(2 ⌈i / 2⌉; n + 1) = K_j(i; n) + K_{n + 1 - j}(i; n)`. -/
theorem extension_krawtchouk_lemma {n j i : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ n + 1) (hi : i ≤ n) :
    TauCeti.krawtchouk 2 (n + 1) j (2 * ((i + 1) / 2)) =
      TauCeti.krawtchouk 2 n j i + TauCeti.krawtchouk 2 n (n + 1 - j) i :=
  Krawtchouk.tauCeti_two_extension hj1 hj hi

/-- Parity extension preserves quasicode feasibility while rounding minimum distance up to
`2 ⌈d / 2⌉`. -/
theorem extendQuasicode_isQuasicode {n d : ℕ} {A : Fin (n + 1) → ℝ} (hA : IsQuasicode n d A) :
    IsQuasicode (n + 1) (2 * ((d + 1) / 2)) (extendQuasicode n A) := by
  rw [isQuasicode_iff]
  refine ⟨by rw [extendQuasicode_zero, hA.zero_eq], fun i ↦ ?_, fun i hi1 hid ↦ ?_, fun j hj1 ↦ ?_⟩
  · rw [extendQuasicode_apply]; split_ifs <;> simp_all [add_nonneg, hA.nonneg]
  · rcases Nat.even_or_odd (i : ℕ) with hev | hodd
    · rw [extendQuasicode_of_even_pos A hev hi1]
      have hid_le : (i : ℕ) < d := by rcases hev with ⟨m, hm⟩; omega
      have hid_pred : 1 ≤ (i : ℕ) - 1 ∧ (i : ℕ) - 1 < d := by rcases hev with ⟨m, hm⟩; omega
      have h2 : A ⟨(i : ℕ) - 1, by omega⟩ = 0 := hA.eq_zero_of_lt hid_pred.1 hid_pred.2
      by_cases hin : (i : ℕ) ≤ n
      · have h1 := hA.eq_zero_of_lt (i := ⟨(i : ℕ), Nat.lt_succ_of_le hin⟩)
          (by dsimp; omega) (by dsimp; omega)
        simp [hin, h1, h2]
      · simp [hin, h2]
    · exact extendQuasicode_of_odd A hodd
  · rw [sum_extendQuasicode_mul n A (fun k ↦ (TauCeti.krawtchouk 2 (n + 1) (j : ℕ) k : ℝ))]
    have hjle : (j : ℕ) ≤ n + 1 := Nat.lt_succ_iff.mp j.isLt
    have hsplit :
        ∑ i : Fin (n + 1),
            A i * (TauCeti.krawtchouk 2 (n + 1) (j : ℕ) (2 * (((i : ℕ) + 1) / 2)) : ℝ) =
          (∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) +
            ∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (n + 1 - (j : ℕ)) (i : ℕ) : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hext := congrArg (Int.cast (R := ℝ))
        (extension_krawtchouk_lemma hj1 hjle (Nat.lt_succ_iff.mp i.isLt))
      push_cast at hext; rw [hext]; ring
    rw [hsplit]
    have hterm2 := hA.krawtchouk_sum_nonneg ⟨n + 1 - (j : ℕ), by omega⟩
    by_cases hjn : (j : ℕ) ≤ n
    · exact add_nonneg (hA.krawtchouk_sum_nonneg ⟨(j : ℕ), Nat.lt_succ_of_le hjn⟩) hterm2
    · have hgt : n < (j : ℕ) := lt_of_not_ge hjn
      have hterm1 : ∑ i : Fin (n + 1), A i * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [Krawtchouk.tauCeti_two_gt (Nat.lt_succ_iff.mp i.isLt) hgt, Int.cast_zero, mul_zero]
      rw [hterm1, zero_add]; exact hterm2

/-- Extending feasible quasicodes yields
`optimalValue n d ≤ optimalValue (n + 1) (2 * ((d + 1) / 2))`. -/
theorem optimalValue_le_optimalValue_extend (n d : ℕ) :
    optimalValue n d ≤ optimalValue (n + 1) (2 * ((d + 1) / 2)) := by
  rw [optimalValue_def]
  refine csSup_le ⟨1, ⟨fun i ↦ if i = 0 then 1 else 0, primal_feasible_zero n d,
    by simp [primalObj_def]⟩⟩ ?_
  rintro _ ⟨A, hA, rfl⟩
  rw [← primalObj_extendQuasicode n A]
  exact (extendQuasicode_isQuasicode hA).primalObj_le_optimalValue

/-- Parity-check extension of a binary code `B ⊆ Fin n → ZMod 2` appending the mod-2 sum bit. -/
def extendParityCode {n : ℕ} (B : Finset (Fin n → ZMod 2)) : Finset (Fin (n + 1) → ZMod 2) :=
  B.image fun x ↦ Fin.snoc (α := fun _ ↦ ZMod 2) x (∑ i : Fin n, x i)

/-- Definitional expansion of `extendParityCode`. -/
lemma extendParityCode_def {n : ℕ} (B : Finset (Fin n → ZMod 2)) :
    extendParityCode B =
      B.image fun x ↦ Fin.snoc (α := fun _ ↦ ZMod 2) x (∑ i : Fin n, x i) := by rfl

/-- Membership characterization for `extendParityCode`. -/
@[simp, grind =]
theorem mem_extendParityCode {n : ℕ} {B : Finset (Fin n → ZMod 2)}
    {y : Fin (n + 1) → ZMod 2} :
    y ∈ extendParityCode B ↔
      ∃ x ∈ B, Fin.snoc (α := fun _ ↦ ZMod 2) x (∑ i : Fin n, x i) = y :=
  Finset.mem_image

private lemma parityWord_inj {n : ℕ} :
    Function.Injective
      (fun x : Fin n → ZMod 2 ↦ Fin.snoc (α := fun _ ↦ ZMod 2) x (∑ i : Fin n, x i)) := by
  intro x y hxy; ext i
  have h := congrFun hxy i.castSucc
  simpa [Fin.snoc_castSucc] using h

/-- Parity extension preserves the cardinality of any binary code. -/
@[simp]
theorem card_extendParityCode {n : ℕ} (B : Finset (Fin n → ZMod 2)) :
    (extendParityCode B).card = B.card :=
  Finset.card_image_of_injective B parityWord_inj

/-- Parity extension preserves nonemptiness. -/
theorem extendParityCode_nonempty {n : ℕ} {B : Finset (Fin n → ZMod 2)} (hB : B.Nonempty) :
    (extendParityCode B).Nonempty :=
  hB.image _

/-- Hamming distance between parity-extended binary words equals `2 ⌈dist(x, y) / 2⌉`. -/
theorem hammingDist_extendParityCodeWord {n : ℕ} (x y : Fin n → ZMod 2) :
    hammingDist (Fin.snoc (α := fun _ ↦ ZMod 2) x (∑ i : Fin n, x i))
        (Fin.snoc (α := fun _ ↦ ZMod 2) y (∑ i : Fin n, y i)) =
      2 * ((hammingDist x y + 1) / 2) := by
  have hsplit :
      hammingDist (Fin.snoc (α := fun _ ↦ ZMod 2) x (∑ i : Fin n, x i))
          (Fin.snoc (α := fun _ ↦ ZMod 2) y (∑ i : Fin n, y i)) =
        hammingDist x y + if (∑ i : Fin n, x i) ≠ (∑ i : Fin n, y i) then 1 else 0 := by
    rw [hammingDist, Finset.card_filter, Fin.sum_univ_castSucc]
    have hhead :
        ∑ i : Fin n,
          (if Fin.snoc (α := fun _ ↦ ZMod 2) x (∑ k : Fin n, x k) i.castSucc ≠
              Fin.snoc (α := fun _ ↦ ZMod 2) y (∑ k : Fin n, y k) i.castSucc then 1 else 0) =
          hammingDist x y := by
      rw [hammingDist, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fin.snoc_castSucc]
    simp only [Fin.snoc_last]; rw [hhead]
  have hdiff_zmod (a b : ZMod 2) : (if a ≠ b then (1 : ZMod 2) else 0) = a - b := by
    fin_cases a <;> fin_cases b <;> decide
  have hpar : (hammingDist x y : ZMod 2) = (∑ i : Fin n, x i) - (∑ i : Fin n, y i) := by
    rw [hammingDist, Finset.card_filter, Nat.cast_sum]
    simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hdiff_zmod, Finset.sum_sub_distrib]
  rw [hsplit]
  rcases Nat.even_or_odd (hammingDist x y) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hz : (hammingDist x y : ZMod 2) = 0 := by
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [hm, Nat.cast_add, ← two_mul, h2, zero_mul]
    have heq : (∑ i : Fin n, x i) = (∑ i : Fin n, y i) := sub_eq_zero.mp (hpar.symm.trans hz)
    simp only [ne_eq, heq, not_true_eq_false, ↓reduceIte]; omega
  · have hne0 : (hammingDist x y : ZMod 2) ≠ 0 := by
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [hm, Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add]; exact one_ne_zero
    have hne : (∑ i : Fin n, x i) ≠ (∑ i : Fin n, y i) := fun heq ↦
      hne0 (by rw [hpar, heq, sub_self])
    simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]; omega

/-- Parity extension of a binary code with minimum distance at least `d` has minimum distance
at least `2 ⌈d / 2⌉`. -/
theorem minDist_extendParityCode {n d : ℕ} {B : Finset (Fin n → ZMod 2)}
    (hd : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → d ≤ hammingDist x y) :
    ∀ x' ∈ extendParityCode B, ∀ y' ∈ extendParityCode B,
      x' ≠ y' → 2 * ((d + 1) / 2) ≤ hammingDist x' y' := by
  rintro x' hx' y' hy' hxy'
  rcases mem_extendParityCode.mp hx' with ⟨x, hx, rfl⟩
  rcases mem_extendParityCode.mp hy' with ⟨y, hy, rfl⟩
  have hle := hd x hx y hy fun h ↦ hxy' (by rw [h])
  rw [hammingDist_extendParityCodeWord]; omega

private lemma codeDistCount_extendParityCode_odd {n : ℕ} (B : Finset (Fin n → ZMod 2))
    {k : ℕ} (hodd : Odd k) :
    TauCeti.codeDistCount (extendParityCode B) k = 0 := by
  rw [TauCeti.codeDistCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x', y'⟩ hxy' hdist
  rcases Finset.mem_product.mp hxy' with ⟨hx', hy'⟩
  rcases mem_extendParityCode.mp hx' with ⟨x, -, rfl⟩
  rcases mem_extendParityCode.mp hy' with ⟨y, -, rfl⟩
  rw [hammingDist_extendParityCodeWord] at hdist
  rcases hodd with ⟨m, hm⟩; omega

private lemma codeDistCount_extendParityCode_even_pos {n : ℕ} (B : Finset (Fin n → ZMod 2))
    {k : ℕ} (hev : Even k) (hk1 : 1 ≤ k) :
    TauCeti.codeDistCount (extendParityCode B) k =
      TauCeti.codeDistCount B k + TauCeti.codeDistCount B (k - 1) := by
  let extW : (Fin n → ZMod 2) → (Fin (n + 1) → ZMod 2) :=
    fun x ↦ Fin.snoc (α := fun _ ↦ ZMod 2) x (∑ i : Fin n, x i)
  have hcard :
      TauCeti.codeDistCount (extendParityCode B) k =
        ((B ×ˢ B).filter fun p ↦ hammingDist p.1 p.2 = k ∨ hammingDist p.1 p.2 = k - 1).card := by
    symm
    rw [TauCeti.codeDistCount_def]
    refine Finset.card_bij (fun p _ ↦ (extW p.1, extW p.2)) (fun p hp ↦ ?_)
      (fun _ _ _ _ heq ↦ Prod.ext (parityWord_inj (congrArg Prod.fst heq))
        (parityWord_inj (congrArg Prod.snd heq)))
      (fun q hq ↦ ?_)
    · rcases Finset.mem_filter.mp hp with ⟨hprod, hdist⟩
      rcases Finset.mem_product.mp hprod with ⟨hx, hy⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem extW hx, Finset.mem_image_of_mem extW hy⟩, ?_⟩
      dsimp only [extW]; rw [hammingDist_extendParityCodeWord]
      rcases hev with ⟨m, hm⟩; rcases hdist with h1 | h2 <;> omega
    · rcases Finset.mem_filter.mp hq with ⟨hprod, hdist⟩
      rcases Finset.mem_product.mp hprod with ⟨hx', hy'⟩
      rcases mem_extendParityCode.mp hx' with ⟨x, hx, hx_eq⟩
      rcases mem_extendParityCode.mp hy' with ⟨y, hy, hy_eq⟩
      refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩,
        Prod.ext hx_eq hy_eq⟩
      dsimp only
      rw [← hx_eq, ← hy_eq, hammingDist_extendParityCodeWord] at hdist
      rcases hev with ⟨m, hm⟩; omega
  have hdisj :
      Disjoint ((B ×ˢ B).filter fun p ↦ hammingDist p.1 p.2 = k)
        ((B ×ˢ B).filter fun p ↦ hammingDist p.1 p.2 = k - 1) := by
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2; omega
  have hunion :
      ((B ×ˢ B).filter fun p ↦ hammingDist p.1 p.2 = k ∨ hammingDist p.1 p.2 = k - 1) =
        ((B ×ˢ B).filter fun p ↦ hammingDist p.1 p.2 = k) ∪
          ((B ×ˢ B).filter fun p ↦ hammingDist p.1 p.2 = k - 1) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  rw [hcard, hunion, Finset.card_union_of_disjoint hdisj, TauCeti.codeDistCount_def,
    TauCeti.codeDistCount_def]

/-- The distance distribution of `extendParityCode B` equals
`extendQuasicode n (codeDistDist B)`. -/
theorem codeDistDist_extendParityCode {n : ℕ} (B : Finset (Fin n → ZMod 2)) :
    codeDistDist (extendParityCode B) ∘ Fin.cast (by simp) =
      extendQuasicode n (codeDistDist B ∘ Fin.cast (by simp)) := by
  ext i
  simp only [Function.comp_apply]
  rw [codeDistDist_apply, extendQuasicode_apply, card_extendParityCode]
  simp only [Fin.val_cast]
  rcases Nat.even_or_odd (i : ℕ) with hev | hodd
  · simp only [Nat.not_odd_iff_even.mpr hev, ↓reduceIte]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · have hi_eq : i = 0 := Fin.ext hi0
      subst hi_eq
      simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte, Nat.not_le.mpr zero_lt_one, add_zero,
        Function.comp_apply]
      rw [codeDistDist_apply (B := B)]
      change (TauCeti.codeDistCount (extendParityCode B) 0 : ℝ) / (B.card : ℝ) =
        (TauCeti.codeDistCount B 0 : ℝ) / (B.card : ℝ)
      rw [TauCeti.codeDistCount_zero, TauCeti.codeDistCount_zero, card_extendParityCode]
    · have hi1 : 1 ≤ (i : ℕ) := hipos
      simp only [hi1, ↓reduceDIte]
      rw [codeDistCount_extendParityCode_even_pos B hev hi1, Nat.cast_add, add_div]
      by_cases hin : (i : ℕ) ≤ n
      · simp [hin, codeDistDist_apply]
      · have hzero : TauCeti.codeDistCount B (i : ℕ) = 0 := by
          rw [TauCeti.codeDistCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro ⟨x, y⟩ _ hdist
          dsimp only at hdist
          have hle := hammingDist_le_card_fintype (x := x) (y := y)
          rw [Fintype.card_fin] at hle; omega
        simp [hin, hzero, codeDistDist_apply]
  · simp [hodd, codeDistCount_extendParityCode_odd B hodd]

/-- Relates the `Fin.snoc` parity-extended binary word to `TauCeti.parityExtend` via
`finSuccEquivLast`, identifying `i.castSucc` with `some i` and `Fin.last n` with `none`. -/
theorem parityExtend_comp_finSuccEquivLast {n : ℕ} (x : Fin n → ZMod 2) :
    TauCeti.parityExtend (F := ZMod 2) x ∘ finSuccEquivLast =
      Fin.snoc (α := fun _ ↦ ZMod 2) x (∑ i : Fin n, x i) := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp only [Function.comp_apply, finSuccEquivLast_last, TauCeti.parityExtend_none,
      Fin.snoc_last]
    have hneg : ∀ a : ZMod 2, -a = a := by decide
    exact hneg _
  · simp only [Function.comp_apply, finSuccEquivLast_castSucc, TauCeti.parityExtend_some,
      Fin.snoc_castSucc]

/-- Membership in `extendParityCode B` is equivalent to membership of the reindexed word
`y ∘ finSuccEquivLast.symm` in `B.image (TauCeti.parityExtend (F := ZMod 2))`. -/
theorem mem_extendParityCode_iff_parityExtend {n : ℕ} {B : Finset (Fin n → ZMod 2)}
    {y : Fin (n + 1) → ZMod 2} :
    y ∈ extendParityCode B ↔
      y ∘ finSuccEquivLast.symm ∈
        B.image (TauCeti.parityExtend (ι := Fin n) (F := ZMod 2)) := by
  rw [mem_extendParityCode, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    ext j
    cases j with
    | none =>
      simp only [Function.comp_apply, finSuccEquivLast_symm_none, Fin.snoc_last,
        TauCeti.parityExtend_none]
      have hneg : ∀ a : ZMod 2, -a = a := by decide
      exact hneg _
    | some i =>
      simp only [Function.comp_apply, finSuccEquivLast_symm_some, Fin.snoc_castSucc,
        TauCeti.parityExtend_some]
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, hx, ?_⟩
    rw [← parityExtend_comp_finSuccEquivLast x, hxy]
    ext j
    simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- `extendParityCode B` equals the `finSuccEquivLast`-reindexing of
`B.image (TauCeti.parityExtend (F := ZMod 2))`. -/
theorem extendParityCode_eq_image_parityExtend {n : ℕ} (B : Finset (Fin n → ZMod 2)) :
    extendParityCode B =
      (B.image (TauCeti.parityExtend (ι := Fin n) (F := ZMod 2))).image
        (· ∘ finSuccEquivLast) := by
  ext y
  rw [mem_extendParityCode_iff_parityExtend]
  conv_rhs => rw [Finset.mem_image]
  constructor
  · intro hy
    refine ⟨y ∘ finSuccEquivLast.symm, hy, ?_⟩
    ext j
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  · rintro ⟨w, hw, rfl⟩
    have hcomp : (w ∘ finSuccEquivLast) ∘ finSuccEquivLast.symm = w := by
      ext j
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rwa [hcomp]

private lemma hammingDist_add_sum_ne {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingDist x y + (if (∑ i : ι, x i) ≠ (∑ i : ι, y i) then 1 else 0) =
      2 * ((hammingDist x y + 1) / 2) := by
  have hdiff_zmod (a b : ZMod 2) : (if a ≠ b then (1 : ZMod 2) else 0) = a - b := by
    fin_cases a <;> fin_cases b <;> decide
  have hpar : (hammingDist x y : ZMod 2) = (∑ i : ι, x i) - (∑ i : ι, y i) := by
    rw [hammingDist, Finset.card_filter, Nat.cast_sum]
    simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hdiff_zmod, Finset.sum_sub_distrib]
  rcases Nat.even_or_odd (hammingDist x y) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hz : (hammingDist x y : ZMod 2) = 0 := by
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [hm, Nat.cast_add, ← two_mul, h2, zero_mul]
    have heq : (∑ i : ι, x i) = (∑ i : ι, y i) := sub_eq_zero.mp (hpar.symm.trans hz)
    simp only [ne_eq, heq, not_true_eq_false, ↓reduceIte]
    omega
  · have hne0 : (hammingDist x y : ZMod 2) ≠ 0 := by
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [hm, Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add]
      exact one_ne_zero
    have hne : (∑ i : ι, x i) ≠ (∑ i : ι, y i) := fun heq ↦
      hne0 (by rw [hpar, heq, sub_self])
    simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
    omega

/-- Hamming distance between parity-extended binary words `TauCeti.parityExtend x` and
`TauCeti.parityExtend y` equals `2 ⌈dist(x, y) / 2⌉`. -/
theorem hammingDist_parityExtend {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingDist (TauCeti.parityExtend (F := ZMod 2) x)
        (TauCeti.parityExtend (F := ZMod 2) y) =
      2 * ((hammingDist x y + 1) / 2) := by
  have hsplit :
      hammingDist (TauCeti.parityExtend (F := ZMod 2) x)
          (TauCeti.parityExtend (F := ZMod 2) y) =
        hammingDist x y + if (∑ i : ι, x i) ≠ (∑ i : ι, y i) then 1 else 0 := by
    rw [hammingDist, Finset.card_filter, Fintype.sum_option]
    simp only [TauCeti.parityExtend_none, TauCeti.parityExtend_some, neg_inj.ne]
    rw [← Finset.card_filter, ← hammingDist, add_comm]
  rw [hsplit]
  exact hammingDist_add_sum_ne x y

/-- Parity extension of a binary code `C : Set (ι → ZMod 2)` via `TauCeti.parityExtend` has
minimum distance `2 ⌈d / 2⌉` where `d = C.hammingMinDist`. -/
theorem hammingMinDist_image_parityExtend {ι : Type*} [Fintype ι] (C : Set (ι → ZMod 2)) :
    ((TauCeti.parityExtend (ι := ι) (F := ZMod 2)) '' C).hammingMinDist =
      2 * ((C.hammingMinDist + 1) / 2) := by
  rcases C.subsingleton_or_nontrivial with hC | hC
  · have hImg : ((TauCeti.parityExtend (ι := ι) (F := ZMod 2)) '' C).Subsingleton :=
      hC.image _
    rw [Set.hammingMinDist_eq_zero_of_subsingleton hImg,
      Set.hammingMinDist_eq_zero_of_subsingleton hC]
  · have hImg : ((TauCeti.parityExtend (ι := ι) (F := ZMod 2)) '' C).Nontrivial :=
      hC.image TauCeti.parityExtend_injective
    refine le_antisymm ?_ ?_
    · obtain ⟨x, hx, y, hy, hxy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hC
      have hle := Set.hammingMinDist_le (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)
        (TauCeti.parityExtend_injective.ne hxy)
      rwa [hammingDist_parityExtend, hdist] at hle
    · refine (Set.le_hammingMinDist_iff hImg).mpr ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      have hne : x ≠ y := fun h ↦ hxy (by rw [h])
      have hle := Set.hammingMinDist_le hx hy hne
      rw [hammingDist_parityExtend]
      omega

/-- Parity extension of a binary linear code `C : TauCeti.LinearCode (ZMod 2) ι` has minimum
distance `2 ⌈d / 2⌉` where `d = (C : Set (ι → ZMod 2)).hammingMinDist`. -/
theorem hammingMinDist_parityExtension {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) :
    (TauCeti.parityExtension C : Set (Option ι → ZMod 2)).hammingMinDist =
      2 * (((C : Set (ι → ZMod 2)).hammingMinDist + 1) / 2) := by
  rw [TauCeti.parityExtension_def, Submodule.map_coe]
  exact hammingMinDist_image_parityExtend (C : Set (ι → ZMod 2))

/-- The parity extension of any binary linear code is an even binary code. -/
theorem isEven_parityExtension {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι) :
    TauCeti.BinaryCode.IsEven (TauCeti.parityExtension C) :=
  TauCeti.BinaryCode.isEven_iff_le_singleParityCheckCode.mpr
    (TauCeti.parityExtension_le_singleParityCheckCode C)

/-- For any finite enumeration `B` of an even binary linear code `C`, the normalized distance
distribution `codeDistDist B` satisfies `IsEvenQuasicode`. -/
theorem isEvenQuasicode_codeDistDist_of_isEven {ι : Type*} [Fintype ι]
    {C : TauCeti.LinearCode (ZMod 2) ι} (hC : TauCeti.BinaryCode.IsEven C)
    {B : Finset (ι → ZMod 2)} (hBC : ∀ x, x ∈ B ↔ x ∈ C) :
    IsEvenQuasicode (codeDistDist B) := by
  refine (isEvenQuasicode_iff_odd_eq_zero fun i ↦
    by rw [codeDistDist_apply]; positivity).mpr fun i hodd ↦ ?_
  rw [codeDistDist_apply]
  have hzero : TauCeti.codeDistCount B (i : ℕ) = 0 := by
    rw [TauCeti.codeDistCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hxy hdist
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    have hmem : -x + y ∈ C := C.add_mem (C.neg_mem ((hBC x).mp hx)) ((hBC y).mp hy)
    have hev : Even (hammingNorm (-x + y)) := TauCeti.BinaryCode.isEven_iff.mp hC (-x + y) hmem
    rw [← hammingDist_eq_hammingNorm x y] at hev
    dsimp only at hdist
    rw [hdist] at hev
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  simp [hzero]

private lemma codeDistCount_image_parityExtend_odd {ι : Type*} [Fintype ι]
    (B : Finset (ι → ZMod 2)) {k : ℕ} (hodd : Odd k) :
    TauCeti.codeDistCount (B.image (TauCeti.parityExtend (ι := ι) (F := ZMod 2))) k = 0 := by
  rw [TauCeti.codeDistCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨x', y'⟩ hxy' hdist
  rcases Finset.mem_product.mp hxy' with ⟨hx', hy'⟩
  rcases Finset.mem_image.mp hx' with ⟨x, -, rfl⟩
  rcases Finset.mem_image.mp hy' with ⟨y, -, rfl⟩
  rw [hammingDist_parityExtend] at hdist
  rcases hodd with ⟨m, hm⟩
  omega

private lemma codeDistCount_image_parityExtend_even_pos {ι : Type*} [Fintype ι]
    (B : Finset (ι → ZMod 2)) {k : ℕ} (hev : Even k) (hk1 : 1 ≤ k) :
    TauCeti.codeDistCount (B.image (TauCeti.parityExtend (ι := ι) (F := ZMod 2))) k =
      TauCeti.codeDistCount B k + TauCeti.codeDistCount B (k - 1) := by
  let extW : (ι → ZMod 2) → (Option ι → ZMod 2) := TauCeti.parityExtend (ι := ι) (F := ZMod 2)
  have hcard :
      TauCeti.codeDistCount (B.image extW) k =
        ((B ×ˢ B).filter fun p ↦ hammingDist p.1 p.2 = k ∨ hammingDist p.1 p.2 = k - 1).card := by
    symm
    rw [TauCeti.codeDistCount_def]
    refine Finset.card_bij (fun p _ ↦ (extW p.1, extW p.2)) (fun p hp ↦ ?_)
      (fun _ _ _ _ heq ↦ Prod.ext (TauCeti.parityExtend_injective (congrArg Prod.fst heq))
        (TauCeti.parityExtend_injective (congrArg Prod.snd heq)))
      (fun q hq ↦ ?_)
    · rcases Finset.mem_filter.mp hp with ⟨hprod, hdist⟩
      rcases Finset.mem_product.mp hprod with ⟨hx, hy⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem extW hx, Finset.mem_image_of_mem extW hy⟩, ?_⟩
      dsimp only [extW]
      rw [hammingDist_parityExtend]
      rcases hev with ⟨m, hm⟩
      rcases hdist with h1 | h2 <;> omega
    · rcases Finset.mem_filter.mp hq with ⟨hprod, hdist⟩
      rcases Finset.mem_product.mp hprod with ⟨hx', hy'⟩
      rcases Finset.mem_image.mp hx' with ⟨x, hx, hx_eq⟩
      rcases Finset.mem_image.mp hy' with ⟨y, hy, hy_eq⟩
      refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩,
        Prod.ext hx_eq hy_eq⟩
      dsimp only
      rw [← hx_eq, ← hy_eq, hammingDist_parityExtend] at hdist
      rcases hev with ⟨m, hm⟩
      omega
  have hdisj :
      Disjoint ((B ×ˢ B).filter fun p ↦ hammingDist p.1 p.2 = k)
        ((B ×ˢ B).filter fun p ↦ hammingDist p.1 p.2 = k - 1) := by
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    omega
  have hunion :
      ((B ×ˢ B).filter fun p ↦ hammingDist p.1 p.2 = k ∨ hammingDist p.1 p.2 = k - 1) =
        ((B ×ˢ B).filter fun p ↦ hammingDist p.1 p.2 = k) ∪
          ((B ×ˢ B).filter fun p ↦ hammingDist p.1 p.2 = k - 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  rw [hcard, hunion, Finset.card_union_of_disjoint hdisj, TauCeti.codeDistCount_def,
    TauCeti.codeDistCount_def]

/-- The distance distribution of `B.image (TauCeti.parityExtend (F := ZMod 2))` equals
`extendQuasicode (Fintype.card ι) (codeDistDist B)`. -/
theorem codeDistDist_image_parityExtend {ι : Type*} [Fintype ι] (B : Finset (ι → ZMod 2)) :
    codeDistDist (B.image (TauCeti.parityExtend (ι := ι) (F := ZMod 2))) ∘
        Fin.cast (by rw [Fintype.card_option]) =
      extendQuasicode (Fintype.card ι) (codeDistDist B) := by
  have hcard :
      (B.image (TauCeti.parityExtend (ι := ι) (F := ZMod 2))).card = B.card :=
    Finset.card_image_of_injective B TauCeti.parityExtend_injective
  ext i
  simp only [Function.comp_apply]
  rw [codeDistDist_apply, extendQuasicode_apply, hcard]
  simp only [Fin.val_cast]
  rcases Nat.even_or_odd (i : ℕ) with hev | hodd
  · simp only [Nat.not_odd_iff_even.mpr hev, ↓reduceIte]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · have hi_eq : i = 0 := Fin.ext hi0
      subst hi_eq
      simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte, Nat.not_le.mpr zero_lt_one, add_zero]
      rw [codeDistDist_apply (B := B)]
      change (TauCeti.codeDistCount
          (B.image (TauCeti.parityExtend (ι := ι) (F := ZMod 2))) 0 : ℝ) / (B.card : ℝ) =
        (TauCeti.codeDistCount B 0 : ℝ) / (B.card : ℝ)
      rw [TauCeti.codeDistCount_zero, TauCeti.codeDistCount_zero, hcard]
    · have hi1 : 1 ≤ (i : ℕ) := hipos
      simp only [hi1, ↓reduceDIte]
      rw [codeDistCount_image_parityExtend_even_pos B hev hi1, Nat.cast_add, add_div]
      by_cases hin : (i : ℕ) ≤ Fintype.card ι
      · simp [hin, codeDistDist_apply]
      · have hzero : TauCeti.codeDistCount B (i : ℕ) = 0 := by
          rw [TauCeti.codeDistCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro ⟨x, y⟩ _ hdist
          dsimp only at hdist
          have hle := hammingDist_le_card_fintype (x := x) (y := y)
          omega
        simp [hin, hzero, codeDistDist_apply]
  · simp [hodd, codeDistCount_image_parityExtend_odd B hodd]

private lemma hammingDist_comp_equiv {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq α]
    (e : κ ≃ ι) (w₁ w₂ : ι → α) :
    hammingDist (w₁ ∘ e) (w₂ ∘ e) = hammingDist w₁ w₂ := by
  simp only [hammingDist, Finset.card_filter]
  exact Equiv.sum_comp e (fun j ↦ if w₁ j ≠ w₂ j then 1 else 0)

/-- Exact `Set.hammingMinDist` equality for `extendParityCode`: parity-check extension rounds
the minimum distance of `B` up to `2 * ((d + 1) / 2)`. -/
theorem hammingMinDist_extendParityCode {n : ℕ} (B : Finset (Fin n → ZMod 2)) :
    ((extendParityCode B : Set (Fin (n + 1) → ZMod 2))).hammingMinDist =
      2 * ((((B : Set (Fin n → ZMod 2))).hammingMinDist + 1) / 2) := by
  rw [extendParityCode_eq_image_parityExtend, Finset.coe_image, Finset.coe_image]
  rw [Set.hammingMinDist_image (· ∘ finSuccEquivLast)
    (fun w₁ _ w₂ _ _ ↦ hammingDist_comp_equiv finSuccEquivLast w₁ w₂)]
  exact hammingMinDist_image_parityExtend (B : Set (Fin n → ZMod 2))

end Extension

/-! ### Quasicode Puncturing and Objective Equality `(n, 2e) = (n - 1, 2e - 1)` -/

section Puncturing

/-- Puncturing a quasicode candidate `A : Fin (n + 1) → ℝ` by truncating its Krawtchouk
decomposition to `(b_0, ..., b_{n - 1})`. -/
noncomputable def punctureQuasicode (n : ℕ) (A : Fin (n + 1) → ℝ) : Fin ((n - 1) + 1) → ℝ :=
  invKrawtchoukDecomp (n - 1) fun j ↦
    krawtchoukDecomp n A
      ⟨(j : ℕ), Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ (Nat.sub_le n 1))⟩

/-- Definitional expansion of `punctureQuasicode`. -/
lemma punctureQuasicode_def (n : ℕ) (A : Fin (n + 1) → ℝ) :
    punctureQuasicode n A = invKrawtchoukDecomp (n - 1) fun j ↦
      krawtchoukDecomp n A
        ⟨(j : ℕ), Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ (Nat.sub_le n 1))⟩ := by rfl

/-- The Krawtchouk decomposition of `punctureQuasicode n A` is the prefix `(b_0, ..., b_{n-1})`. -/
@[simp, grind =]
theorem krawtchoukDecomp_punctureQuasicode (n : ℕ) (A : Fin (n + 1) → ℝ) :
    krawtchoukDecomp (n - 1) (punctureQuasicode n A) = fun j : Fin ((n - 1) + 1) ↦
      krawtchoukDecomp n A
        ⟨(j : ℕ), Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ (Nat.sub_le n 1))⟩ := by
  rw [punctureQuasicode_def, krawtchoukDecomp_invKrawtchoukDecomp]

/-- `punctureQuasicode` preserves the primal objective value. -/
@[simp]
theorem primalObj_punctureQuasicode (n : ℕ) (A : Fin (n + 1) → ℝ) :
    primalObj (punctureQuasicode n A) = primalObj A := by
  rw [← krawtchoukDecomp_zero (n - 1) (punctureQuasicode n A),
    krawtchoukDecomp_punctureQuasicode]
  dsimp only
  rw [show (⟨((0 : Fin ((n - 1) + 1)) : ℕ),
      Nat.lt_of_lt_of_le (0 : Fin ((n - 1) + 1)).isLt (Nat.succ_le_succ (Nat.sub_le n 1))⟩ :
      Fin (n + 1)) = 0 from Fin.ext rfl,
    krawtchoukDecomp_zero]

private lemma sum_krawtchoukDecomp_mul_krawtchouk_eq {n : ℕ} (A : Fin (n + 1) → ℝ)
    (k : Fin (n + 1)) :
    ∑ j : Fin (n + 1), krawtchoukDecomp n A j * (TauCeti.krawtchouk 2 n (j : ℕ) (k : ℕ) : ℝ) =
      (2 : ℝ) ^ n * A k / (n.choose (k : ℕ) : ℝ) := by
  have hinv := congrFun (invKrawtchoukDecomp_krawtchoukDecomp n A) k
  rw [invKrawtchoukDecomp_apply] at hinv
  have hch_ne : (n.choose (k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt)).ne'
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [eq_div_iff hch_ne]
  linarith [(eq_div_iff h2n).mp hinv.symm]

private lemma sum_krawtchoukDecomp_trunc_mul_krawtchouk {n : ℕ} (hn : 1 ≤ n)
    (A : Fin (n + 1) → ℝ) (i : Fin ((n - 1) + 1)) :
    ∑ j : Fin ((n - 1) + 1),
        krawtchoukDecomp n A
          ⟨(j : ℕ), Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ (Nat.sub_le n 1))⟩ *
          (TauCeti.krawtchouk 2 (n - 1) (j : ℕ) (i : ℕ) : ℝ) =
      ((∑ j : Fin (n + 1),
          krawtchoukDecomp n A j * (TauCeti.krawtchouk 2 n (j : ℕ) (i : ℕ) : ℝ)) +
        (∑ j : Fin (n + 1),
          krawtchoukDecomp n A j * (TauCeti.krawtchouk 2 n (j : ℕ) ((i : ℕ) + 1) : ℝ))) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have him : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.isLt
  have hsum2 :
      2 * ∑ j : Fin (m + 1),
          krawtchoukDecomp m.succ A ⟨(j : ℕ), Nat.lt_succ_of_lt j.isLt⟩ *
            (TauCeti.krawtchouk 2 m (j : ℕ) (i : ℕ) : ℝ) =
        (∑ j : Fin (m + 1),
          krawtchoukDecomp m.succ A ⟨(j : ℕ), Nat.lt_succ_of_lt j.isLt⟩ *
            (TauCeti.krawtchouk 2 m.succ (j : ℕ) (i : ℕ) : ℝ)) +
          ∑ j : Fin (m + 1),
            krawtchoukDecomp m.succ A ⟨(j : ℕ), Nat.lt_succ_of_lt j.isLt⟩ *
              (TauCeti.krawtchouk 2 m.succ (j : ℕ) ((i : ℕ) + 1) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd := congrArg (Int.cast (R := ℝ)) (Krawtchouk.two_mul_tauCeti_two_eq_add (n := m)
      (j := (j : ℕ)) him)
    push_cast at hd
    rw [mul_left_comm, hd]; ring
  have hfull1 :
      ∑ j : Fin (m.succ + 1),
          krawtchoukDecomp m.succ A j * (TauCeti.krawtchouk 2 m.succ (j : ℕ) (i : ℕ) : ℝ) =
        (∑ j : Fin (m + 1),
          krawtchoukDecomp m.succ A ⟨(j : ℕ), Nat.lt_succ_of_lt j.isLt⟩ *
            (TauCeti.krawtchouk 2 m.succ (j : ℕ) (i : ℕ) : ℝ)) +
          krawtchoukDecomp m.succ A (Fin.last m.succ) *
            (TauCeti.krawtchouk 2 m.succ m.succ (i : ℕ) : ℝ) := Fin.sum_univ_castSucc _
  have hfull2 :
      ∑ j : Fin (m.succ + 1),
          krawtchoukDecomp m.succ A j *
            (TauCeti.krawtchouk 2 m.succ (j : ℕ) ((i : ℕ) + 1) : ℝ) =
        (∑ j : Fin (m + 1),
          krawtchoukDecomp m.succ A ⟨(j : ℕ), Nat.lt_succ_of_lt j.isLt⟩ *
            (TauCeti.krawtchouk 2 m.succ (j : ℕ) ((i : ℕ) + 1) : ℝ)) +
          krawtchoukDecomp m.succ A (Fin.last m.succ) *
            (TauCeti.krawtchouk 2 m.succ m.succ ((i : ℕ) + 1) : ℝ) := Fin.sum_univ_castSucc _
  have htop :
      (TauCeti.krawtchouk 2 m.succ m.succ (i : ℕ) : ℝ) +
        (TauCeti.krawtchouk 2 m.succ m.succ ((i : ℕ) + 1) : ℝ) = 0 := by
    rw [Krawtchouk.tauCeti_two_self_top (by omega),
      Krawtchouk.tauCeti_two_self_top (by omega)]
    push_cast; rw [pow_succ]; ring
  have hlast0 :
      krawtchoukDecomp m.succ A (Fin.last m.succ) *
          (TauCeti.krawtchouk 2 m.succ m.succ (i : ℕ) : ℝ) +
        krawtchoukDecomp m.succ A (Fin.last m.succ) *
          (TauCeti.krawtchouk 2 m.succ m.succ ((i : ℕ) + 1) : ℝ) = 0 := by
    rw [← mul_add, htop, mul_zero]
  have hgoal_eq :
      ∑ j : Fin (m.succ - 1 + 1),
          krawtchoukDecomp m.succ A
            ⟨(j : ℕ), Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ (Nat.sub_le m.succ 1))⟩ *
            (TauCeti.krawtchouk 2 (m.succ - 1) (j : ℕ) (i : ℕ) : ℝ) =
        ∑ j : Fin (m + 1),
          krawtchoukDecomp m.succ A ⟨(j : ℕ), Nat.lt_succ_of_lt j.isLt⟩ *
            (TauCeti.krawtchouk 2 m (j : ℕ) (i : ℕ) : ℝ) := rfl
  rw [hgoal_eq]
  linarith

private lemma punctureQuasicode_apply_of_pos {n : ℕ} (hn : 1 ≤ n) (A : Fin (n + 1) → ℝ)
    (i : Fin ((n - 1) + 1)) :
    punctureQuasicode n A i =
      ((n - 1).choose (i : ℕ) : ℝ) *
        (A ⟨(i : ℕ), by omega⟩ / (n.choose (i : ℕ) : ℝ) +
          A ⟨(i : ℕ) + 1, by omega⟩ / (n.choose ((i : ℕ) + 1) : ℝ)) := by
  rw [punctureQuasicode_def, invKrawtchoukDecomp_apply,
    sum_krawtchoukDecomp_trunc_mul_krawtchouk hn A i,
    sum_krawtchoukDecomp_mul_krawtchouk_eq A ⟨(i : ℕ), by omega⟩,
    sum_krawtchoukDecomp_mul_krawtchouk_eq A ⟨(i : ℕ) + 1, by omega⟩]
  have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have h2pos : (2 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) (by norm_num)
  rw [h2pow]; field_simp [h2pos]

/-- Puncturing a feasible `(n, d)`-quasicode (`2 ≤ d`) yields a feasible `(n - 1, d - 1)`-quasicode
with support contained in `(S ∪ (S - 1)) \ {n}`. -/
theorem punctureQuasicode_isQuasicode {n d : ℕ} (hd2 : 2 ≤ d) {A : Fin (n + 1) → ℝ}
    (hA : IsQuasicode n d A) :
    IsQuasicode (n - 1) (d - 1) (punctureQuasicode n A) ∧
      quasicodeSupport (punctureQuasicode n A) ⊆
        (quasicodeSupport A ∪ (fun x ↦ x - 1) '' quasicodeSupport A) \ {n} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have heq : punctureQuasicode 0 A = A := by
      rw [punctureQuasicode_def]
      have hfun : (fun j : Fin 1 ↦ krawtchoukDecomp 0 A
          ⟨(j : ℕ), Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ (Nat.sub_le 0 1))⟩) =
          krawtchoukDecomp 0 A := funext fun j ↦ congrArg _ (Fin.ext rfl)
      rw [hfun, invKrawtchoukDecomp_krawtchoukDecomp]
    rw [heq]; refine ⟨hA.mono_dist (Nat.sub_le d 1), fun i hi ↦ ?_⟩
    rcases mem_quasicodeSupport.mp hi with ⟨hi0, hile, -⟩; omega
  · have hP : IsQuasicode (n - 1) (d - 1) (punctureQuasicode n A) := by
      rw [isQuasicode_iff_isDecompFeasible, krawtchoukDecomp_punctureQuasicode,
        isDecompFeasible_iff]
      have hA_decomp := (isDecompFeasible_iff n d _).mp ((isQuasicode_iff_isDecompFeasible A).mp hA)
      refine ⟨?_, fun i hi1 ↦ ?_, fun i hi1 hid ↦ ?_, fun j hj1 ↦ hA_decomp.2.2.2 _ hj1⟩
      · have h0 := sum_krawtchoukDecomp_trunc_mul_krawtchouk hn A 0
        have hch : ∀ j : Fin ((n - 1) + 1), ((n - 1).choose (j : ℕ) : ℝ) =
            (TauCeti.krawtchouk 2 (n - 1) (j : ℕ) 0 : ℝ) := fun j ↦ by
          rw [Krawtchouk.tauCeti_two_eval_zero, Int.cast_natCast]
        have hmatch :
            ∑ j : Fin ((n - 1) + 1),
                ((n - 1).choose (j : ℕ) : ℝ) * krawtchoukDecomp n A
                  ⟨(j : ℕ), Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ (Nat.sub_le n 1))⟩ =
              ∑ j : Fin ((n - 1) + 1), krawtchoukDecomp n A
                ⟨(j : ℕ), Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ (Nat.sub_le n 1))⟩ *
                (TauCeti.krawtchouk 2 (n - 1) (j : ℕ) 0 : ℝ) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hch j, mul_comm]
        have hs0 := sum_krawtchoukDecomp_mul_krawtchouk_eq A 0
        have hs1 := sum_krawtchoukDecomp_mul_krawtchouk_eq A ⟨1, by omega⟩
        simp only [Fin.val_zero] at h0 hs0
        rw [hmatch, h0, hs0, hs1]
        simp only [Nat.choose_zero_right, Nat.cast_one, div_one, Nat.choose_one_right,
          hA.zero_eq, hA.eq_zero_of_lt (i := ⟨1, by omega⟩) le_rfl hd2, mul_zero, zero_div,
          add_zero]
        have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
        rw [h2pow]; simp
      · rw [sum_krawtchoukDecomp_trunc_mul_krawtchouk hn A i,
          sum_krawtchoukDecomp_mul_krawtchouk_eq A ⟨(i : ℕ), by omega⟩,
          sum_krawtchoukDecomp_mul_krawtchouk_eq A ⟨(i : ℕ) + 1, by omega⟩]
        exact div_nonneg (add_nonneg
          (div_nonneg (mul_nonneg (by positivity) (hA.nonneg _)) (Nat.cast_nonneg _))
          (div_nonneg (mul_nonneg (by positivity) (hA.nonneg _)) (Nat.cast_nonneg _)))
          (by norm_num)
      · rw [sum_krawtchoukDecomp_trunc_mul_krawtchouk hn A i,
          sum_krawtchoukDecomp_mul_krawtchouk_eq A ⟨(i : ℕ), by omega⟩,
          sum_krawtchoukDecomp_mul_krawtchouk_eq A ⟨(i : ℕ) + 1, by omega⟩,
          hA.eq_zero_of_lt (i := ⟨(i : ℕ), by omega⟩) hi1 (by dsimp; omega),
          hA.eq_zero_of_lt (i := ⟨(i : ℕ) + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega)]
        simp
    refine ⟨hP, fun i hi ↦ ?_⟩
    rcases mem_quasicodeSupport.mp hi with ⟨hi0, hile, hpos⟩
    refine ⟨?_, by simp [show i ≠ n by omega]⟩
    rw [punctureQuasicode_apply_of_pos hn A ⟨i, Nat.lt_succ_of_le hile⟩] at hpos
    have hch_pos : (0 : ℝ) < ((n - 1).choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hile)
    have hsum_pos := pos_of_mul_pos_right hpos hch_pos.le
    rcases lt_or_ge 0 (A ⟨i, by omega⟩ / (n.choose i : ℝ)) with h1 | h1
    · left
      have hAi : 0 < A ⟨i, by omega⟩ :=
        (div_pos_iff_of_pos_right (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).mp h1
      exact mem_quasicodeSupport.mpr ⟨hi0, by omega, hAi⟩
    · right
      have h2 : 0 < A ⟨i + 1, by omega⟩ / (n.choose (i + 1) : ℝ) := by linarith
      have hAi1 : 0 < A ⟨i + 1, by omega⟩ :=
        (div_pos_iff_of_pos_right (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).mp h2
      exact ⟨i + 1, mem_quasicodeSupport.mpr ⟨Nat.succ_pos i, by omega, hAi1⟩,
        Nat.add_sub_cancel i 1⟩

/-- Puncturing feasible quasicodes yields `optimalValue n d ≤ optimalValue (n - 1) (d - 1)`
whenever `2 ≤ d`. -/
theorem optimalValue_le_optimalValue_puncture {n d : ℕ} (hd2 : 2 ≤ d) :
    optimalValue n d ≤ optimalValue (n - 1) (d - 1) := by
  rw [optimalValue_def]
  refine csSup_le ⟨1, ⟨fun i ↦ if i = 0 then 1 else 0, primal_feasible_zero n d,
    by simp [primalObj_def]⟩⟩ ?_
  rintro _ ⟨A, hA, rfl⟩
  rw [← primalObj_punctureQuasicode n A]
  exact (punctureQuasicode_isQuasicode hd2 hA).1.primalObj_le_optimalValue

private lemma optimalValue_zero_eq_one (d : ℕ) : optimalValue 0 d = 1 := by
  have hle : optimalValue 0 d ≤ 1 := by
    rw [optimalValue_def]
    refine csSup_le ⟨1, ⟨fun i ↦ if i = 0 then 1 else 0, primal_feasible_zero 0 d,
      by simp [primalObj_def]⟩⟩ ?_
    rintro _ ⟨A, hA, rfl⟩
    rw [primalObj_def, Fin.sum_univ_one, hA.zero_eq]
  exact le_antisymm hle (one_le_optimalValue 0 d)

/-- **Optimal objective value parity equality**: for all `n : ℕ` and `1 ≤ e`,
`optimalValue n (2 * e) = optimalValue (n - 1) (2 * e - 1)`. -/
theorem optimalValue_even_eq_pred_odd {n e : ℕ} (he1 : 1 ≤ e) :
    optimalValue n (2 * e) = optimalValue (n - 1) (2 * e - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [optimalValue_zero_eq_one]
  · refine le_antisymm (optimalValue_le_optimalValue_puncture (by omega)) ?_
    have hext := optimalValue_le_optimalValue_extend (n - 1) (2 * e - 1)
    rwa [Nat.sub_add_cancel hn, show 2 * (((2 * e - 1) + 1) / 2) = 2 * e by omega] at hext

end Puncturing

/-! ### Parity, Symmetry, and Uniqueness Implications -/

section ParityAndSymmetry

private lemma isPrimalOptimal_puncture_of_even {n e : ℕ} (he1 : 1 ≤ e)
    {AE : Fin (n + 1) → ℝ} (hopt : IsPrimalOptimal n (2 * e) AE) :
    IsPrimalOptimal (n - 1) (2 * e - 1) (punctureQuasicode n AE) := by
  refine isPrimalOptimal_iff.mpr
    ⟨(punctureQuasicode_isQuasicode (by omega : 2 ≤ 2 * e) hopt.isQuasicode).1, fun A' hA' ↦ ?_⟩
  rw [primalObj_punctureQuasicode, hopt.primalObj_eq_optimalValue,
    optimalValue_even_eq_pred_odd (n := n) he1]
  exact hA'.primalObj_le_optimalValue

private lemma puncture_evenQuasicode_relations {m : ℕ} {AE : Fin ((m + 1) + 1) → ℝ}
    (hAE_odd : ∀ i : Fin ((m + 1) + 1), Odd (i : ℕ) → AE i = 0)
    (i : ℕ) (hi_ev : Even i) (hi1 : 1 ≤ i) (hi_le : i ≤ m + 1) :
    let AO := punctureQuasicode (m + 1) AE
    AE ⟨i, by omega⟩ =
        AO ⟨i - 1, by omega⟩ + (if hi : i ≤ m then AO ⟨i, by omega⟩ else 0) ∧
      AO ⟨i - 1, by omega⟩ * (m.choose i : ℝ) =
        (if hi : i ≤ m then AO ⟨i, by omega⟩ else 0) * (m.choose (i - 1) : ℝ) := by
  intro AO
  have hodd1 : Odd (i - 1) := by rcases hi_ev with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  have hAE_prev : AE ⟨i - 1, by omega⟩ = 0 := hAE_odd ⟨i - 1, by omega⟩ hodd1
  have hAO_prev :
      AO ⟨i - 1, by omega⟩ =
        (m.choose (i - 1) : ℝ) * AE ⟨i, by omega⟩ / ((m + 1).choose i : ℝ) := by
    dsimp [AO]
    rw [punctureQuasicode_apply_of_pos (Nat.succ_pos m) AE ⟨i - 1, by omega⟩]
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, Nat.sub_add_cancel hi1,
      hAE_prev, zero_div, zero_add]
    ring
  have hch_pos : (0 : ℝ) < ((m + 1).choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi_le)
  by_cases him : i ≤ m
  · have hAE_next : AE ⟨i + 1, by omega⟩ = 0 := hAE_odd ⟨i + 1, by omega⟩ hi_ev.add_one
    have hAO_cur :
        AO ⟨i, by omega⟩ = (m.choose i : ℝ) * AE ⟨i, by omega⟩ / ((m + 1).choose i : ℝ) := by
      dsimp [AO]
      rw [punctureQuasicode_apply_of_pos (Nat.succ_pos m) AE ⟨i, by omega⟩]
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, hAE_next, zero_div, add_zero]
      ring
    have hpas : ((m + 1).choose i : ℝ) = (m.choose (i - 1) : ℝ) + (m.choose i : ℝ) := by
      have hc := Nat.choose_succ_succ m (i - 1)
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel hi1] at hc
      exact_mod_cast hc
    simp only [him, ↓reduceDIte, hAO_prev, hAO_cur]
    refine ⟨?_, by ring⟩
    field_simp [hch_pos.ne']; rw [hpas]
  · have hin : i = m + 1 := by omega
    have hch_m : m.choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hch_top : ((m + 1).choose i : ℝ) = 1 := by simp [hin]
    have hch_prev : (m.choose (i - 1) : ℝ) = 1 := by simp [hin]
    simp only [him, ↓reduceDIte, hch_m, Nat.cast_zero, mul_zero, zero_mul, add_zero, and_true]
    rw [hAO_prev, hch_top, hch_prev]; ring

/-- **Existence of symmetric optima for even distance**: for all `1 ≤ d ≤ n` with `Even d`, the
`(n, d)` Delsarte LP has an optimum `A` that is even and has symmetric Krawtchouk decomposition. -/
theorem exists_symm_primalOptimal_even {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (hde : Even d) :
    ∃ A : Fin (n + 1) → ℝ,
      IsPrimalOptimal n d A ∧
        IsEvenQuasicode A ∧
        ∀ j : Fin (n + 1), krawtchoukDecomp n A j = krawtchoukDecomp n A j.rev := by
  have hn1 : 1 ≤ n := hd1.trans hdn
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn1).symm⟩
  subst hm
  have hd2 : 2 ≤ d := by rcases hde with ⟨k, hk⟩; omega
  obtain ⟨Astar, hopt⟩ := exists_primalOptimal (n := m) (d := d - 1) (by omega) (by omega)
  let AE := extendQuasicode m Astar
  have hAE_opt : IsPrimalOptimal (m + 1) d AE := by
    rcases hde with ⟨e, rfl⟩
    have he1 : 1 ≤ e := by omega
    have hd_eq : 2 * (((e + e - 1) + 1) / 2) = e + e := by omega
    have hfeas : IsQuasicode (m + 1) (e + e) AE := by
      simpa only [hd_eq] using extendQuasicode_isQuasicode hopt.isQuasicode
    refine isPrimalOptimal_iff.mpr ⟨hfeas, fun A' hA' ↦ ?_⟩
    dsimp [AE]
    rw [primalObj_extendQuasicode, hopt.primalObj_eq_optimalValue]
    have heq : optimalValue (m + 1) (e + e) = optimalValue m (e + e - 1) := by
      simpa [two_mul] using optimalValue_even_eq_pred_odd (n := m + 1) he1
    rw [← heq]; exact hA'.primalObj_le_optimalValue
  have hAE_even : IsEvenQuasicode AE := isEvenQuasicode_extendQuasicode hopt.isQuasicode.nonneg
  exact ⟨AE, hAE_opt, hAE_even,
    (hAE_opt.isQuasicode.isEvenQuasicode_iff_krawtchoukDecomp_symm).mp hAE_even⟩

/-- **Parity, symmetry, ratio, and uniqueness transfer theorem**: for `1 ≤ e` and `2 * e ≤ n`,
there exist optima `A^E` of `(n, 2e)` and `A^O` of `(n - 1, 2e - 1)` satisfying symmetry of
`b^E`, prefix agreement `b^O = (b_0^E, ..., b_{n-1}^E)`, the extension/ratio equations
`A_i^E = A_{i-1}^O + A_i^O` and `A_{i-1}^O \binom{n-1}{i} = A_i^O \binom{n-1}{i-1}`, uniqueness
transfer `(∀ A', IsPrimalOptimal (n - 1) (2e - 1) A' → A' = A^O) →
∀ A', IsPrimalOptimal n (2e) A' → A' = A^E`, and mutual puncturing/extension correspondence. -/
theorem exists_primalOptimal_parity_implications {n e : ℕ} (he1 : 1 ≤ e) (h2e : 2 * e ≤ n) :
    ∃ (AE : Fin (n + 1) → ℝ) (AO : Fin ((n - 1) + 1) → ℝ),
      IsPrimalOptimal n (2 * e) AE ∧
        IsPrimalOptimal (n - 1) (2 * e - 1) AO ∧
        (∀ j : Fin (n + 1), krawtchoukDecomp n AE j = krawtchoukDecomp n AE j.rev) ∧
        (∀ j : Fin ((n - 1) + 1),
          krawtchoukDecomp (n - 1) AO j = krawtchoukDecomp n AE ⟨(j : ℕ), by omega⟩) ∧
        (∀ i : ℕ, Even i → ∀ (hi1 : 1 ≤ i) (hin : i ≤ n),
          AE ⟨i, by omega⟩ =
            AO ⟨i - 1, by omega⟩ + (if hi : i ≤ n - 1 then AO ⟨i, by omega⟩ else 0) ∧
          AO ⟨i - 1, by omega⟩ * ((n - 1).choose i : ℝ) =
            (if hi : i ≤ n - 1 then AO ⟨i, by omega⟩ else 0) * ((n - 1).choose (i - 1) : ℝ)) ∧
        ((∀ A' : Fin ((n - 1) + 1) → ℝ, IsPrimalOptimal (n - 1) (2 * e - 1) A' → A' = AO) →
          ∀ A' : Fin (n + 1) → ℝ, IsPrimalOptimal n (2 * e) A' → A' = AE) ∧
        (AO = punctureQuasicode n AE ∧
          ∀ i : Fin (n + 1), AE i = extendQuasicode (n - 1) AO (i.cast (by omega))) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn1).symm⟩
  subst hm
  obtain ⟨AE, hAE_opt, -, hAE_symm⟩ :=
    exists_symm_primalOptimal_even (n := m + 1) (d := 2 * e) (by omega) h2e ⟨e, by omega⟩
  let AO := punctureQuasicode (m + 1) AE
  have hAO_opt : IsPrimalOptimal m (2 * e - 1) AO := isPrimalOptimal_puncture_of_even he1 hAE_opt
  have hAO_decomp :
      ∀ j : Fin (m + 1),
        krawtchoukDecomp m AO j =
          krawtchoukDecomp (m + 1) AE ⟨(j : ℕ), Nat.lt_succ_of_lt j.isLt⟩ := fun j ↦ by
    dsimp [AO]; simpa using congrFun (krawtchoukDecomp_punctureQuasicode (m + 1) AE) j
  have hAE_odd : ∀ i : Fin ((m + 1) + 1), Odd (i : ℕ) → AE i = 0 :=
    (krawtchoukDecomp_symm_iff_odd_eq_zero (m + 1) AE).mp hAE_symm
  have huniq :
      (∀ A' : Fin (m + 1) → ℝ, IsPrimalOptimal m (2 * e - 1) A' → A' = AO) →
        ∀ A' : Fin ((m + 1) + 1) → ℝ, IsPrimalOptimal (m + 1) (2 * e) A' → A' = AE := by
    intro hAO_uniq A' hA'_opt
    let A'P := punctureQuasicode (m + 1) A'
    have hA'P_opt : IsPrimalOptimal m (2 * e - 1) A'P :=
      isPrimalOptimal_puncture_of_even he1 hA'_opt
    have hA'P_eq_AO : A'P = AO := hAO_uniq A'P hA'P_opt
    have hdecomp_init :
        ∀ j : Fin (m + 1),
          krawtchoukDecomp (m + 1) A' j.castSucc =
            krawtchoukDecomp (m + 1) AE j.castSucc := fun j ↦ by
      have h1 : krawtchoukDecomp (m + 1) A' j.castSucc = krawtchoukDecomp m A'P j := by
        dsimp [A'P]; simpa [Fin.castSucc] using
          (congrFun (krawtchoukDecomp_punctureQuasicode (m + 1) A') j).symm
      rw [h1, hA'P_eq_AO, hAO_decomp j]; rfl
    have hsum1 := sum_choose_mul_krawtchoukDecomp (m + 1) A'
    have hsum2 := sum_choose_mul_krawtchoukDecomp (m + 1) AE
    rw [hA'_opt.isQuasicode.zero_eq] at hsum1
    rw [hAE_opt.isQuasicode.zero_eq] at hsum2
    rw [Fin.sum_univ_castSucc] at hsum1 hsum2
    have hinit_sum :
        (∑ j : Fin (m + 1), ((m + 1).choose (j.castSucc : ℕ) : ℝ) *
            krawtchoukDecomp (m + 1) A' j.castSucc) =
          ∑ j : Fin (m + 1), ((m + 1).choose (j.castSucc : ℕ) : ℝ) *
            krawtchoukDecomp (m + 1) AE j.castSucc :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hdecomp_init j]
    have hlast :
        krawtchoukDecomp (m + 1) A' (Fin.last (m + 1)) =
          krawtchoukDecomp (m + 1) AE (Fin.last (m + 1)) := by
      simp only [Fin.val_last, Nat.choose_self, Nat.cast_one, one_mul] at hsum1 hsum2
      linarith
    have hdecomp_eq : krawtchoukDecomp (m + 1) A' = krawtchoukDecomp (m + 1) AE := by
      ext j; exact Fin.lastCases hlast (fun j' ↦ hdecomp_init j') j
    simpa only [invKrawtchoukDecomp_krawtchoukDecomp] using
      congrArg (invKrawtchoukDecomp (m + 1)) hdecomp_eq
  have hext_eq : ∀ i : Fin ((m + 1) + 1),
      AE i = extendQuasicode ((m + 1) - 1) AO (i.cast (by omega)) := fun i ↦ by
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hi1
    · have hi_eq : i = 0 := Fin.ext hi0
      rw [hi_eq]
      change AE 0 = extendQuasicode m AO 0
      rw [extendQuasicode_zero, hAE_opt.isQuasicode.zero_eq, hAO_opt.isQuasicode.zero_eq]
    · rcases Nat.even_or_odd (i : ℕ) with hev | hodd
      · have hrel := (puncture_evenQuasicode_relations hAE_odd (i : ℕ) hev hi1
          (Nat.lt_succ_iff.mp i.isLt)).1
        have hext := extendQuasicode_of_even_pos AO (i := i.cast (by omega)) hev hi1
        rw [hrel, hext]
        dsimp only [AO]
        simp only [Nat.add_sub_cancel, Fin.val_cast]
        exact add_comm _ _
      · rw [hAE_odd i hodd]
        change (0 : ℝ) = extendQuasicode m AO (i.cast rfl)
        exact (extendQuasicode_of_odd AO hodd).symm
  refine ⟨AE, AO, hAE_opt, by simpa using hAO_opt, hAE_symm, ?_, ?_, ?_, rfl, hext_eq⟩
  · intro j; simpa using hAO_decomp (j.cast (by omega))
  · intro i hi_ev hi1 hi_le
    simpa only [AO, Nat.add_sub_cancel] using
      puncture_evenQuasicode_relations hAE_odd i hi_ev hi1 hi_le
  · intro hAO_uniq A' hA'_opt
    exact huniq (fun U hU ↦ hAO_uniq U (by simpa using hU)) A' hA'_opt

/-- **Parity theorem**: for all positive integers `n` and `e` with `2 * e ≤ n`, there exist optima
`A^E` of `(n, 2e)` and `A^O` of `(n - 1, 2e - 1)` whose Krawtchouk decompositions agree on indices
`0` through `n - 1`. -/
theorem exists_primalOptimal_parity_agree {n e : ℕ} (he1 : 1 ≤ e) (h2e : 2 * e ≤ n) :
    ∃ (AE : Fin (n + 1) → ℝ) (AO : Fin ((n - 1) + 1) → ℝ),
      IsPrimalOptimal n (2 * e) AE ∧
        IsPrimalOptimal (n - 1) (2 * e - 1) AO ∧
        ∀ j : Fin ((n - 1) + 1),
          krawtchoukDecomp (n - 1) AO j =
            krawtchoukDecomp n AE ⟨(j : ℕ), by omega⟩ := by
  obtain ⟨AE, AO, hAE, hAO, -, hagree, -, -, -⟩ := exists_primalOptimal_parity_implications he1 h2e
  exact ⟨AE, AO, hAE, hAO, hagree⟩

/-- Uniqueness of the primal optimum for `(n - 1, 2e - 1)` implies uniqueness for `(n, 2e)`. -/
theorem hasUniquePrimalOptimum_even_of_pred_odd {n e : ℕ} (he1 : 1 ≤ e) (h2e : 2 * e ≤ n) :
    HasUniquePrimalOptimum (n - 1) (2 * e - 1) → HasUniquePrimalOptimum n (2 * e) := by
  intro hm
  obtain ⟨AE, AO, hAE, hAO, -, -, -, huniq, -⟩ := exists_primalOptimal_parity_implications he1 h2e
  rw [hasUniquePrimalOptimum_def] at hm ⊢
  rcases hm with ⟨U, -, hUu⟩
  exact ⟨AE, hAE, huniq fun A' hA' ↦ (hUu A' hA').trans (hUu AO hAO).symm⟩

end ParityAndSymmetry

end Papers.arxiv_2204_06090
