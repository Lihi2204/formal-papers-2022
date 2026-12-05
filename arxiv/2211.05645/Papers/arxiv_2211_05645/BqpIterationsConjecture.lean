module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julia Lindberg and Jose Israel Rodriguez, "Invariants of SDP exactness in quadratic programming",
arXiv:2211.05645 (v1), https://arxiv.org/abs/2211.05645. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05645.BipartiteDescent

import Mathlib.Tactic.FinCases

/-!
# Dimensional Classification of the $2n$-Iteration Cone-Search Conjecture

This module establishes the sharp dimensional classification of the $2n$-iteration cone-search
conjecture (`\label{conj:1}`, Section 4.2, lines 908–910) from Julia Lindberg and Jose Israel
Rodriguez, "Invariants of SDP exactness in quadratic programming" (`arXiv:2211.05645v1`), under
standard Lean axioms:

1. **Positive regime (`n ≤ 3`)**:
   - In dimensions `n ≤ 2`, the universal upper bound $2^n - 1 \le 2n$ gives the conjecture
     immediately.
   - In dimension `n = 3`, every quadratic objective `qcqpObj C c` on $\{-1, +1\}^3$ is orthogonal
     to the cubic parity character $x \mapsto x_0 x_1 x_2$, ruling out any $7$-step strictly
     descending path on the $8$-vertex cube (`bqpAlgSteps_finThree_le_six`), so `bqpAlgSteps ≤ 6`
     for all `(C, c)` and all initial `x₀ ∈ realVariety (bqpSystem 3)`.
2. **Negative regime (`n ≥ 4`)**:
   - An explicit symmetric integer $4 \times 4$ gadget (`bqpGadget4CInt`, `bqpGadget4cInt`) whose
     linear forms are everywhere odd integers executes $12$ greedy coordinate-flip iterations from
     $(1, 1, 1, 1)$.
   - Assembling $\lfloor n/4 \rfloor$ disjoint diagonal copies on blocks $\{4b, 4b+1, 4b+2, 4b+3\}$,
     setting $c_i = 1$ on trailing coordinates, and adding the dyadic perturbation $2^i / 2^{n+3}$
     yields a generic objective `(bqpIterCounterexampleC n, bqpIterCounterexamplec n)` executing
     exactly $12 \lfloor n/4 \rfloor + (n \bmod 4) > 2n$ iterations from $(1, \dots, 1)$ for every
     `n ≥ 4`.
3. **Sharp characterization**:
   - `bqpMaxIterationsConjecture_iff` and `bqpMaxIterationsFromOnesConjecture_iff` show that both
     the arbitrary-start and all-ones-start versions of the conjecture hold if and only if `n ≤ 3`.

## Main declarations

- `Papers.«arxiv-2211.05645».BqpMaxIterationsConjecture`,
  `Papers.«arxiv-2211.05645».BqpMaxIterationsFromOnesConjecture`.
- `Papers.«arxiv-2211.05645».bqpAlgSteps_finThree_le_six`,
  `Papers.«arxiv-2211.05645».bqpMaxIterationsConjecture_of_le_three`,
  `Papers.«arxiv-2211.05645».bqpMaxIterationsFromOnesConjecture_of_le_three`.
- `Papers.«arxiv-2211.05645».bqpIterCounterexampleC`,
  `Papers.«arxiv-2211.05645».bqpIterCounterexamplec`,
  `Papers.«arxiv-2211.05645».isBqpGeneric_bqpIterCounterexample`,
  `Papers.«arxiv-2211.05645».bqpAlgSteps_bqpIterCounterexample`,
  `Papers.«arxiv-2211.05645».not_bqpMaxIterationsFromOnesConjecture`,
  `Papers.«arxiv-2211.05645».not_bqpMaxIterationsConjecture`,
  `Papers.«arxiv-2211.05645».bqpMaxIterationsConjecture_iff`,
  `Papers.«arxiv-2211.05645».bqpMaxIterationsFromOnesConjecture_iff`.

## Source correspondence

Compiled source: `arXiv:2211.05645v1` (`revision1-arxiv.tex`):
- `\label{conj:1}` (Section 4.2, lines 908–910): `BqpMaxIterationsConjecture`,
  `BqpMaxIterationsFromOnesConjecture`, `bqpAlgSteps_finThree_le_six`,
  `bqpMaxIterationsConjecture_of_le_three`, `bqpMaxIterationsFromOnesConjecture_of_le_three`,
  `bqpIterCounterexampleC`, `bqpIterCounterexamplec`, `isBqpGeneric_bqpIterCounterexample`,
  `bqpAlgSteps_bqpIterCounterexample`, `not_bqpMaxIterationsFromOnesConjecture`,
  `not_bqpMaxIterationsConjecture`, `bqpMaxIterationsConjecture_iff`,
  `bqpMaxIterationsFromOnesConjecture_iff`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_05645

/-! ### 1. Statements and proof in dimensions `n ≤ 3` -/

section LowDimensionBound

/-- Conjecture that for every generic BQP objective `(C, c)` and every initial point
`x₀ ∈ realVariety (bqpSystem n)`, the cone-search procedure terminates in at most `2 * n` steps.
-/
def BqpMaxIterationsConjecture (n : ℕ) : Prop :=
  ∀ (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ), IsBqpGeneric C c →
    ∀ x₀ ∈ realVariety (bqpSystem n), bqpAlgSteps C c x₀ ≤ 2 * n

/-- Variant of `BqpMaxIterationsConjecture` initialized at the all-ones vector `(1, ..., 1)`. -/
def BqpMaxIterationsFromOnesConjecture (n : ℕ) : Prop :=
  ∀ (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ), IsBqpGeneric C c →
    bqpAlgSteps C c (fun _ ↦ 1) ≤ 2 * n

private lemma finThree_parity_flipCoord {x : Fin 3 → ℝ} (i : Fin 3) :
    flipCoord x i 0 * flipCoord x i 1 * flipCoord x i 2 = -(x 0 * x 1 * x 2) := by
  fin_cases i <;> simp

private def finThreeOfBool (b : Bool × Bool × Bool) : realVariety (bqpSystem 3) :=
  ⟨fun i ↦ if (![b.1, b.2.1, b.2.2] i) then 1 else -1,
    mem_realVariety_bqpSystem_iff.mpr fun i ↦ by cases ![b.1, b.2.1, b.2.2] i <;> simp⟩

private noncomputable def finThreeBoolEquiv :
    Bool × Bool × Bool ≃ realVariety (bqpSystem 3) where
  toFun := finThreeOfBool
  invFun w := (decide (w.1 0 = 1), decide (w.1 1 = 1), decide (w.1 2 = 1))
  left_inv b := by
    rcases b with ⟨b0, b1, b2⟩
    cases b0 <;> cases b1 <;> cases b2 <;> norm_num [finThreeOfBool]
  right_inv w := Subtype.ext <| funext fun i ↦ by
    fin_cases i
    · rcases mem_realVariety_bqpSystem_iff.mp w.2 0 with h | h <;> norm_num [finThreeOfBool, h]
    · rcases mem_realVariety_bqpSystem_iff.mp w.2 1 with h | h <;> norm_num [finThreeOfBool, h]
    · rcases mem_realVariety_bqpSystem_iff.mp w.2 2 with h | h <;> norm_num [finThreeOfBool, h]

private lemma finThreeBoolEquiv_apply (b : Bool × Bool × Bool) :
    finThreeBoolEquiv b = finThreeOfBool b := rfl

private lemma finThree_cubic_parity_sum_qcqpObj_eq_zero (C : Matrix.SymmFrobenius (Fin 3))
    (c : Fin 3 → ℝ) :
    (∑ w : realVariety (bqpSystem 3), (w.1 0 * w.1 1 * w.1 2) * qcqpObj C c w.1) = 0 := by
  rw [← Equiv.sum_comp finThreeBoolEquiv]
  simp only [finThreeBoolEquiv_apply, Fintype.sum_prod_type, Fintype.sum_bool, finThreeOfBool,
    qcqpObj_def, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, ↓reduceIte, Bool.false_eq_true]
  ring

/-- In dimension `n = 3`, no trajectory of `bqpAlgIter` executes `7` steps: `bqpAlgSteps` is at
most `6` for every `(C, c)` and every initial `x₀ ∈ realVariety (bqpSystem 3)`. -/
theorem bqpAlgSteps_finThree_le_six (C : Matrix.SymmFrobenius (Fin 3)) (c : Fin 3 → ℝ)
    {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ realVariety (bqpSystem 3)) :
    bqpAlgSteps C c x₀ ≤ 6 := by
  by_contra hgt; rw [not_le] at hgt
  have hle7 : bqpAlgSteps C c x₀ ≤ 7 := bqpAlgSteps_le_two_pow_sub_one C c hx₀
  have hsteps7 : bqpAlgSteps C c x₀ = 7 := by omega
  have hact : ∀ k < 7, (bqpFirstNegIndex C c (bqpAlgIter C c x₀ k)).isSome := by
    rw [← hsteps7]; exact (bqpAlgSteps_spec hx₀).1
  let v : Fin 8 → realVariety (bqpSystem 3) := fun k ↦
    ⟨bqpAlgIter C c x₀ k.1, bqpAlgIter_mem_realVariety hx₀ k.1⟩
  have hv_inj : Function.Injective v := fun a b hab ↦
    Fin.ext ((bqpAlgIter_injective_before_termination hx₀ hact).2
      (by omega) (by omega) (congrArg Subtype.val hab))
  have hcard : Fintype.card (Fin 8) = Fintype.card (realVariety (bqpSystem 3)) := by
    rw [Fintype.card_fin, card_realVariety_bqpSystem]; norm_num
  let e : Fin 8 ≃ realVariety (bqpSystem 3) :=
    Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hv_inj, hcard⟩)
  have hdec : ∀ k : ℕ, (hk : k < 7) →
      qcqpObj C c (v ⟨k + 1, by omega⟩).1 < qcqpObj C c (v ⟨k, by omega⟩).1 := fun k hk ↦
    qcqpObj_lt_of_bqpDigraph_adj (bqpDigraph_adj_bqpAlgIter_succ hx₀ (hact k hk))
  have hpar : ∀ k : Fin 8,
      (v k).1 0 * (v k).1 1 * (v k).1 2 = (-1 : ℝ) ^ (k : ℕ) * (x₀ 0 * x₀ 1 * x₀ 2) := by
    intro ⟨k, hk⟩
    induction k with
    | zero => simp [v]
    | succ t ih =>
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (hact t (by omega))
      have hsucc : (v ⟨t + 1, hk⟩).1 = flipCoord (v ⟨t, by omega⟩).1 i :=
        bqpAlgIter_succ_of_eq_some hi
      rw [hsucc, finThree_parity_flipCoord, ih (by omega), pow_succ]; ring
  have hsum : (∑ k : Fin 8, ((v k).1 0 * (v k).1 1 * (v k).1 2) * qcqpObj C c (v k).1) = 0 :=
    (Equiv.sum_comp e (fun w : realVariety (bqpSystem 3) ↦
      (w.1 0 * w.1 1 * w.1 2) * qcqpObj C c w.1)).trans
      (finThree_cubic_parity_sum_qcqpObj_eq_zero C c)
  simp_rw [hpar] at hsum
  have hfactor :
      (x₀ 0 * x₀ 1 * x₀ 2) * ∑ k : Fin 8, (-1 : ℝ) ^ (k : ℕ) * qcqpObj C c (v k).1 = 0 := by
    rw [Finset.mul_sum]; simpa [mul_assoc, mul_left_comm, mul_comm] using hsum
  have hx0_ne : x₀ 0 * x₀ 1 * x₀ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (realVariety_bqpSystem_ne_zero hx₀ 0)
      (realVariety_bqpSystem_ne_zero hx₀ 1)) (realVariety_bqpSystem_ne_zero hx₀ 2)
  have halt_zero : (∑ k : Fin 8, (-1 : ℝ) ^ (k : ℕ) * qcqpObj C c (v k).1) = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left hx0_ne
  rw [Fin.sum_univ_eight] at halt_zero
  have hd0 : qcqpObj C c (v 1).1 < qcqpObj C c (v 0).1 := hdec 0 (by decide)
  have hd2 : qcqpObj C c (v 3).1 < qcqpObj C c (v 2).1 := hdec 2 (by decide)
  have hd4 : qcqpObj C c (v 5).1 < qcqpObj C c (v 4).1 := hdec 4 (by decide)
  have hd6 : qcqpObj C c (v 7).1 < qcqpObj C c (v 6).1 := hdec 6 (by decide)
  norm_num at halt_zero
  linarith

/-- `BqpMaxIterationsConjecture n` holds for all `n ≤ 3`. -/
theorem bqpMaxIterationsConjecture_of_le_three {n : ℕ} (hn : n ≤ 3) :
    BqpMaxIterationsConjecture n := by
  intro C c _ x₀ hx₀
  have hle := bqpAlgSteps_le_two_pow_sub_one C c hx₀
  match n with
  | 0 | 1 | 2 => norm_num at hle ⊢; omega
  | 3 => exact bqpAlgSteps_finThree_le_six C c hx₀

/-- `BqpMaxIterationsFromOnesConjecture n` holds for all `n ≤ 3`. -/
theorem bqpMaxIterationsFromOnesConjecture_of_le_three {n : ℕ} (hn : n ≤ 3) :
    BqpMaxIterationsFromOnesConjecture n :=
  fun C c hg ↦
    bqpMaxIterationsConjecture_of_le_three hn C c hg _ (bqpOnesVertex_val n ▸ (bqpOnesVertex n).2)

end LowDimensionBound

/-! ### 2. Explicit generic counterexample for every `n ≥ 4` -/

section HighDimensionRefutation

private def bqpGadget4CInt (u v : Fin 4) : ℤ :=
  match u.1, v.1 with
  | 0, 1 | 1, 0 => 4
  | 0, 2 | 2, 0 => 26
  | 0, 3 | 3, 0 => 28
  | 1, 2 | 2, 1 => 72
  | 1, 3 | 3, 1 => 44
  | 2, 3 | 3, 2 => 130
  | _, _ => 0

private def bqpGadget4cInt (u : Fin 4) : ℤ :=
  match u.1 with
  | 0 => 1
  | 1 => 5
  | 2 => -31
  | _ => 507

private def bqpGadget4FormInt (s : Fin 4 → ℤ) (j : Fin 4) : ℤ :=
  -s j * (bqpGadget4cInt j + ∑ i ∈ Finset.univ.filter (· ≠ j), bqpGadget4CInt i j * s i)

private def bqpGadget4State : ℕ → Fin 4 → ℤ
  | 0 => ![1, 1, 1, 1]
  | 1 => ![-1, 1, 1, 1]
  | 2 => ![-1, -1, 1, 1]
  | 3 => ![-1, -1, -1, 1]
  | 4 => ![1, -1, -1, 1]
  | 5 => ![1, 1, -1, 1]
  | 6 => ![-1, 1, -1, 1]
  | 7 => ![-1, 1, -1, -1]
  | 8 => ![1, 1, -1, -1]
  | 9 => ![1, 1, 1, -1]
  | 10 => ![-1, 1, 1, -1]
  | 11 => ![-1, -1, 1, -1]
  | _ => ![1, -1, 1, -1]

private def bqpGadget4Move : Fin 12 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => 3
  | ⟨7, _⟩ => 0
  | ⟨8, _⟩ => 2
  | ⟨9, _⟩ => 0
  | ⟨10, _⟩ => 1
  | ⟨11, _⟩ => 0

private lemma bqpGadget4_step_spec (t : Fin 12) :
    bqpGadget4FormInt (bqpGadget4State t.1) (bqpGadget4Move t) ≤ -1 ∧
      (∀ u < bqpGadget4Move t, 1 ≤ bqpGadget4FormInt (bqpGadget4State t.1) u) ∧
      (∀ u : Fin 4, bqpGadget4State (t.1 + 1) u =
        if u = bqpGadget4Move t then -bqpGadget4State t.1 u else bqpGadget4State t.1 u) := by
  fin_cases t <;> decide

private lemma bqpGadget4_terminal (u : Fin 4) :
    1 ≤ bqpGadget4FormInt (bqpGadget4State 12) u := by
  fin_cases u <;> decide

private def bqpIterCInt (n : ℕ) (i j : Fin n) : ℤ :=
  if (i : ℕ) / 4 = (j : ℕ) / 4 ∧ (i : ℕ) / 4 < n / 4 then
    bqpGadget4CInt ⟨(i : ℕ) % 4, Nat.mod_lt _ (by decide)⟩
      ⟨(j : ℕ) % 4, Nat.mod_lt _ (by decide)⟩
  else 0

private def bqpIterc0Int (n : ℕ) (i : Fin n) : ℤ :=
  if (i : ℕ) / 4 < n / 4 then
    bqpGadget4cInt ⟨(i : ℕ) % 4, Nat.mod_lt _ (by decide)⟩
  else 1

private lemma bqpIterCInt_symm (n : ℕ) (i j : Fin n) : bqpIterCInt n i j = bqpIterCInt n j i := by
  dsimp [bqpIterCInt]
  have h4 : ∀ u v : Fin 4, bqpGadget4CInt u v = bqpGadget4CInt v u := by decide
  by_cases h1 : (i : ℕ) / 4 = (j : ℕ) / 4 ∧ (i : ℕ) / 4 < n / 4
  · have h2 : (j : ℕ) / 4 = (i : ℕ) / 4 ∧ (j : ℕ) / 4 < n / 4 := ⟨h1.1.symm, h1.1 ▸ h1.2⟩
    rw [ite_eq_left h1, ite_eq_left h2, h4]
  · have h2 : ¬ ((j : ℕ) / 4 = (i : ℕ) / 4 ∧ (j : ℕ) / 4 < n / 4) := fun ⟨heq, hlt⟩ ↦
      h1 ⟨heq.symm, heq ▸ hlt⟩
    rw [ite_eq_right h1, ite_eq_right h2]

private def bqpIterCounterexampleCMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (bqpIterCInt n i j : ℝ)

private lemma isSymm_bqpIterCounterexampleCMat (n : ℕ) :
    (bqpIterCounterexampleCMat n).IsSymm := by
  ext i j; simp [bqpIterCounterexampleCMat, bqpIterCInt_symm n j i]

/-- Block-diagonal symmetric matrix with `n / 4` disjoint copies of the $4 \times 4$ gadget matrix
on blocks `{4b, 4b+1, 4b+2, 4b+3}` (`b < n / 4`) and zero elsewhere. -/
noncomputable def bqpIterCounterexampleC (n : ℕ) : Matrix.SymmFrobenius (Fin n) :=
  Matrix.SymmFrobenius.ofIsSymm (bqpIterCounterexampleCMat n) (isSymm_bqpIterCounterexampleCMat n)

private lemma bqpIterCounterexampleC_apply (n : ℕ) (i j : Fin n) :
    (bqpIterCounterexampleC n).toMatrix i j = (bqpIterCInt n i j : ℝ) := by
  simp [bqpIterCounterexampleC, bqpIterCounterexampleCMat]

/-- Perturbed linear objective vector placing the $4$-block linear weights on each full block, `1`
on trailing coordinates, and adding the generic dyadic perturbation `2 ^ (i : ℕ) / 2 ^ (n + 3)`. -/
noncomputable def bqpIterCounterexamplec (n : ℕ) : Fin n → ℝ :=
  fun i ↦ (bqpIterc0Int n i : ℝ) + (2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)

private lemma nat_geom_sum_lt_local (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma dyadic_signed_sum_ne_zero_local {n : ℕ} (δ : Fin n → ℤ)
    (hbd : ∀ i, δ i = 0 ∨ δ i = 1 ∨ δ i = -1) (hne : ∃ i, δ i ≠ 0) :
    (∑ i : Fin n, (2 : ℤ) ^ (i : ℕ) * δ i) ≠ 0 := by
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ δ i ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ : Fin n := S.min' hSne
  have hi₀S : i₀ ∈ S := S.min'_mem hSne
  have hi₀_ne : δ i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  have hsumS : (∑ i : Fin n, (2 : ℤ) ^ (i : ℕ) * δ i) = ∑ i ∈ S, (2 : ℤ) ^ (i : ℕ) * δ i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ δ i ≠ 0)]
    have hz : (∑ i ∈ Finset.univ.filter (fun i ↦ ¬ δ i ≠ 0), (2 : ℤ) ^ (i : ℕ) * δ i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [not_not.mp (Finset.mem_filter.mp hi).2]
    rw [hz, add_zero]
  rw [hsumS, ← Finset.add_sum_erase S _ hi₀S]
  have hfactor : ∑ i ∈ S.erase i₀, (2 : ℤ) ^ (i : ℕ) * δ i =
      (2 : ℤ) ^ (i₀ : ℕ) * (2 * ∑ i ∈ S.erase i₀, (2 : ℤ) ^ ((i : ℕ) - (i₀ : ℕ) - 1) * δ i) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt_fin : i₀ < i :=
      lt_of_le_of_ne (S.min'_le i (Finset.mem_erase.mp hi).2) (Finset.mem_erase.mp hi).1.symm
    have hlt : (i₀ : ℕ) < (i : ℕ) := hlt_fin
    have hexp : (i₀ : ℕ) + (1 + ((i : ℕ) - (i₀ : ℕ) - 1)) = (i : ℕ) := by omega
    calc (2 : ℤ) ^ (i : ℕ) * δ i
      _ = (2 : ℤ) ^ ((i₀ : ℕ) + (1 + ((i : ℕ) - (i₀ : ℕ) - 1))) * δ i := by rw [hexp]
      _ = (2 : ℤ) ^ (i₀ : ℕ) * (2 * ((2 : ℤ) ^ ((i : ℕ) - (i₀ : ℕ) - 1) * δ i)) := by
          rw [pow_add, pow_add, pow_one]; ring
  rw [hfactor, ← mul_add]; intro hzero
  have heven : δ i₀ + 2 * ∑ i ∈ S.erase i₀, (2 : ℤ) ^ ((i : ℕ) - (i₀ : ℕ) - 1) * δ i = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ (by decide))
  rcases hbd i₀ with h0 | h1 | hm1
  · exact hi₀_ne h0
  · omega
  · omega

/-- The iteration-count counterexample `(bqpIterCounterexampleC n, bqpIterCounterexamplec n)` is
generic (`IsBqpGeneric`) for every `n : ℕ`. -/
theorem isBqpGeneric_bqpIterCounterexample (n : ℕ) :
    IsBqpGeneric (bqpIterCounterexampleC n) (bqpIterCounterexamplec n) := by
  rw [isBqpGeneric_def]
  intro x hx y hy hxy heq
  let sx : Fin n → ℤ := fun i ↦ if x i = 1 then 1 else -1
  let sy : Fin n → ℤ := fun i ↦ if y i = 1 then 1 else -1
  have hsx : ∀ i, (sx i : ℝ) = x i := fun i ↦ by
    rcases mem_realVariety_bqpSystem_iff.mp hx i with h | h <;> norm_num [sx, h]
  have hsy : ∀ i, (sy i : ℝ) = y i := fun i ↦ by
    rcases mem_realVariety_bqpSystem_iff.mp hy i with h | h <;> norm_num [sy, h]
  let intPart : (Fin n → ℤ) → ℤ := fun s ↦
    (∑ i : Fin n, ∑ j : Fin n, s i * (bqpIterCInt n i j * s j)) +
      2 * ∑ i : Fin n, bqpIterc0Int n i * s i
  have hobj : ∀ (v : Fin n → ℝ) (s : Fin n → ℤ), (∀ i, (s i : ℝ) = v i) →
      qcqpObj (bqpIterCounterexampleC n) (bqpIterCounterexamplec n) v =
        (intPart s : ℝ) + 2 * ∑ i : Fin n, ((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * v i := by
    intro v s hsv
    rw [qcqpObj_def]
    simp only [dotProduct, Matrix.mulVec, bqpIterCounterexamplec, add_mul,
      Finset.sum_add_distrib, mul_add]
    have hq : (∑ i : Fin n, v i * ∑ j : Fin n, (bqpIterCounterexampleC n).toMatrix i j * v j) =
        ((∑ i : Fin n, ∑ j : Fin n, s i * (bqpIterCInt n i j * s j) : ℤ) : ℝ) := by
      push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← hsv i]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [bqpIterCounterexampleC_apply, ← hsv j]
    have hl0 : 2 * ∑ i : Fin n, (bqpIterc0Int n i : ℝ) * v i =
        ((2 * ∑ i : Fin n, bqpIterc0Int n i * s i : ℤ) : ℝ) := by
      push_cast; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [← hsv i]
    rw [hq, hl0]; dsimp [intPart]; push_cast; ring
  let δ : Fin n → ℤ := fun i ↦ if x i = y i then 0 else if x i = 1 then 1 else -1
  have hxy_d : ∀ i, x i - y i = 2 * (δ i : ℝ) := fun i ↦ by
    rcases mem_realVariety_bqpSystem_iff.mp hx i with hxi | hxi <;>
      rcases mem_realVariety_bqpSystem_iff.mp hy i with hyi | hyi <;>
      simp [δ, hxi, hyi] <;> norm_num
  let pert : ℝ := 2 * ∑ i : Fin n, ((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * (x i - y i)
  have hdiff : ((intPart sx - intPart sy : ℤ) : ℝ) + pert = 0 := by
    rw [hobj x sx hsx, hobj y sy hsy] at heq
    have hsum : (∑ i : Fin n, ((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * x i) -
        (∑ i : Fin n, ((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * y i) =
        ∑ i : Fin n, ((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * (x i - y i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    dsimp [pert]; push_cast; linarith [hsum]
  have hpert_eq :
      pert = (4 / (2 : ℝ) ^ (n + 3)) * ((∑ i : Fin n, (2 : ℤ) ^ (i : ℕ) * δ i : ℤ) : ℝ) := by
    dsimp [pert]; simp_rw [hxy_d]; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hpert_lt : |pert| < 1 / 2 := by
    have htri : |pert| ≤
        2 * ∑ i : Fin n, |((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * (x i - y i)| := by
      dsimp [pert]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    have hterm : ∀ i : Fin n,
        |((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * (x i - y i)| ≤
          ((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * 2 := fun i ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases mem_realVariety_bqpSystem_iff.mp hx i with hxi | hxi <;>
        rcases mem_realVariety_bqpSystem_iff.mp hy i with hyi | hyi <;>
        simp [hxi, hyi] <;> norm_num
    have hsum_le :
        (2 : ℝ) * ∑ i : Fin n, |((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * (x i - y i)| ≤
          (4 / (2 : ℝ) ^ (n + 3)) * ∑ i : Fin n, (2 : ℝ) ^ (i : ℕ) := by
      calc (2 : ℝ) * ∑ i : Fin n, |((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * (x i - y i)|
        _ ≤ 2 * ∑ i : Fin n, ((2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ (n + 3)) * 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by norm_num)
        _ = (4 / (2 : ℝ) ^ (n + 3)) * ∑ i : Fin n, (2 : ℝ) ^ (i : ℕ) := by
            rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hgeom : (∑ i : Fin n, (2 : ℝ) ^ (i : ℕ)) < (2 : ℝ) ^ n := by
      have hnat : ((∑ i ∈ Finset.range n, 2 ^ i : ℕ) : ℝ) < ((2 ^ n : ℕ) : ℝ) :=
        Nat.cast_lt.mpr (nat_geom_sum_lt_local n)
      push_cast at hnat; rwa [Fin.sum_univ_eq_sum_range (f := fun i : ℕ ↦ (2 : ℝ) ^ i)]
    calc |pert|
      _ ≤ (4 / (2 : ℝ) ^ (n + 3)) * ∑ i : Fin n, (2 : ℝ) ^ (i : ℕ) := htri.trans hsum_le
      _ < (4 / (2 : ℝ) ^ (n + 3)) * (2 : ℝ) ^ n := mul_lt_mul_of_pos_left hgeom (by positivity)
      _ = 1 / 2 := by rw [pow_add, show (2 : ℝ) ^ 3 = 8 by norm_num]; field_simp; ring
  have hM_abs : ((|intPart sx - intPart sy| : ℤ) : ℝ) < 1 := by
    rw [Int.cast_abs, show ((intPart sx - intPart sy : ℤ) : ℝ) = -pert by linarith, abs_neg]
    linarith [hpert_lt]
  have hM_zero : intPart sx - intPart sy = 0 := by
    have hlt1 : |intPart sx - intPart sy| < 1 := by exact_mod_cast hM_abs
    rw [abs_lt] at hlt1; omega
  have hpert_zero : pert = 0 := by rw [hM_zero, Int.cast_zero, zero_add] at hdiff; exact hdiff
  rw [hpert_eq] at hpert_zero
  have hsum_int : (∑ i : Fin n, (2 : ℤ) ^ (i : ℕ) * δ i) = 0 := by
    have h := (mul_eq_zero.mp hpert_zero).resolve_left (by positivity); exact_mod_cast h
  have hne_d : ∃ i : Fin n, δ i ≠ 0 := by
    have hi : ∃ i : Fin n, x i ≠ y i := by by_contra h; push Not at h; exact hxy (funext h)
    obtain ⟨i, hi⟩ := hi; exact ⟨i, by dsimp [δ]; split_ifs <;> simp_all⟩
  exact dyadic_signed_sum_ne_zero_local δ (fun i ↦ by dsimp [δ]; split_ifs <;> simp) hne_d hsum_int

private lemma dyadic_pert_le {n : ℕ} (j : Fin n) :
    (2 : ℝ) ^ (j : ℕ) / (2 : ℝ) ^ (n + 3) ≤ 1 / 16 := by
  have hj_lt : (j : ℕ) < n := j.2
  have hle : (2 : ℝ) ^ (j : ℕ) ≤ (2 : ℝ) ^ (n - 1) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  calc (2 : ℝ) ^ (j : ℕ) / (2 : ℝ) ^ (n + 3)
    _ ≤ (2 : ℝ) ^ (n - 1) / (2 : ℝ) ^ (n + 3) := div_le_div_of_nonneg_right hle (by positivity)
    _ = 1 / 16 := by
        have hexp : n + 3 = (n - 1) + 4 := by omega
        rw [hexp, pow_add, show (2 : ℝ) ^ 4 = 16 by norm_num]; field_simp

private lemma bqpIter_linearForm_block {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ realVariety (bqpSystem n))
    (j : Fin n) (b : ℕ) (hb : b < n / 4) (hjb : (j : ℕ) / 4 = b) (s : Fin 4 → ℤ)
    (hs : ∀ u : Fin 4, (s u : ℝ) = x ⟨4 * b + u.1, by omega⟩) :
    |bqpLinearForm (bqpIterCounterexampleC n) (bqpIterCounterexamplec n) x j -
      (bqpGadget4FormInt s ⟨(j : ℕ) % 4, Nat.mod_lt _ (by decide)⟩ : ℝ)| ≤ 1 / 16 := by
  let r : Fin 4 := ⟨(j : ℕ) % 4, Nat.mod_lt _ (by decide)⟩
  have hj_eq : j = ⟨4 * b + r.1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
  have hxj : x j = (s r : ℝ) := by rw [hj_eq, hs r]
  have hsum :
      (∑ i ∈ Finset.univ.filter (· ≠ j), (bqpIterCounterexampleC n).toMatrix i j * x i) =
        ((∑ u ∈ Finset.univ.filter (· ≠ r), bqpGadget4CInt u r * s u : ℤ) : ℝ) := by
    let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) / 4 = b ∧ i ≠ j
    have hsub : B ⊆ Finset.univ.filter (· ≠ j) := fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.2⟩
    have hreduce :
        (∑ i ∈ Finset.univ.filter (· ≠ j), (bqpIterCounterexampleC n).toMatrix i j * x i) =
          ∑ i ∈ B, (bqpIterCounterexampleC n).toMatrix i j * x i := by
      rw [← Finset.sum_subset hsub]
      intro i hi hiB
      have hne : i ≠ j := (Finset.mem_filter.mp hi).2
      have hdiv : (i : ℕ) / 4 ≠ b := fun hd ↦
        hiB (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hd, hne⟩)
      rw [bqpIterCounterexampleC_apply]
      dsimp [bqpIterCInt]
      rw [ite_eq_right (fun h ↦ hdiv (h.1.trans hjb)), Int.cast_zero, zero_mul]
    rw [hreduce]; push_cast
    refine Finset.sum_bij (fun (i : Fin n) _ ↦ (⟨(i : ℕ) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4))
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun u hu ↦ ?_) (fun i hi ↦ ?_)
    · have hi' := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ hi'.2 ?_⟩
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp [r] at this; omega)
    · have h1 := (Finset.mem_filter.mp hi₁).2.1
      have h2 := (Finset.mem_filter.mp hi₂).2.1
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
    · have hur : u ≠ r := (Finset.mem_filter.mp hu).2
      refine ⟨⟨4 * b + u.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · change (4 * b + u.1) / 4 = b; omega
      · intro heq; apply hur; apply Fin.ext
        have hval : 4 * b + u.1 = (j : ℕ) := congrArg Fin.val heq
        dsimp [r]; omega
      · exact Fin.ext (by change (4 * b + u.1) % 4 = u.1; omega)
    · have hi' : (i : ℕ) / 4 = b := (Finset.mem_filter.mp hi).2.1
      have hcond : (i : ℕ) / 4 = (j : ℕ) / 4 ∧ (i : ℕ) / 4 < n / 4 :=
        ⟨hi'.trans hjb.symm, hi'.symm ▸ hb⟩
      let ui : Fin 4 := ⟨(i : ℕ) % 4, Nat.mod_lt _ (by decide)⟩
      have hi_eq : i = ⟨4 * b + ui.1, by omega⟩ :=
        Fin.ext (by change (i : ℕ) = 4 * b + (i : ℕ) % 4; omega)
      rw [bqpIterCounterexampleC_apply]
      dsimp only [bqpIterCInt]
      rw [ite_eq_left hcond]
      have hxi : x i = (s ui : ℝ) := by rw [hi_eq, hs ui]
      rw [hxi]
  rw [bqpLinearForm_apply, realVariety_bqpSystem_one_div hx j, bqpIterCounterexamplec,
    show bqpIterc0Int n j = bqpGadget4cInt r by simp [bqpIterc0Int, r, hjb, hb], hsum]
  dsimp only [bqpGadget4FormInt]
  rw [hxj]; push_cast
  have hdiff_eq :
      -(s r : ℝ) * ((bqpGadget4cInt r : ℝ) + (2 : ℝ) ^ (j : ℕ) / (2 : ℝ) ^ (n + 3) +
          ∑ u ∈ Finset.univ.filter (· ≠ r), (bqpGadget4CInt u r : ℝ) * (s u : ℝ)) -
        (-(s r : ℝ) * ((bqpGadget4cInt r : ℝ) +
          ∑ u ∈ Finset.univ.filter (· ≠ r), (bqpGadget4CInt u r : ℝ) * (s u : ℝ))) =
        -(x j) * ((2 : ℝ) ^ (j : ℕ) / (2 : ℝ) ^ (n + 3)) := by
    rw [hxj]; ring
  rw [hdiff_eq, abs_mul, abs_neg,
    show |x j| = 1 by rcases mem_realVariety_bqpSystem_iff.mp hx j with h | h <;> norm_num [h],
    one_mul, abs_of_nonneg (by positivity)]
  exact dyadic_pert_le j

private lemma bqpIter_linearForm_tail {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ realVariety (bqpSystem n))
    (j : Fin n) (hj : ¬ (j : ℕ) / 4 < n / 4) :
    |bqpLinearForm (bqpIterCounterexampleC n) (bqpIterCounterexamplec n) x j - (-x j)| ≤
      1 / 16 := by
  rw [bqpLinearForm_apply, realVariety_bqpSystem_one_div hx j, bqpIterCounterexamplec,
    show bqpIterc0Int n j = 1 by simp [bqpIterc0Int, hj]]
  have hsum :
      (∑ i ∈ Finset.univ.filter (· ≠ j), (bqpIterCounterexampleC n).toMatrix i j * x i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [bqpIterCounterexampleC_apply]; dsimp [bqpIterCInt]
      have hnot : ¬ ((i : ℕ) / 4 = (j : ℕ) / 4 ∧ (i : ℕ) / 4 < n / 4) := fun ⟨h1, h2⟩ ↦
        hj (h1 ▸ h2)
      rw [ite_eq_right hnot]; simp
  rw [hsum, add_zero]
  have hdiff : -x j * ((1 : ℤ) + (2 : ℝ) ^ (j : ℕ) / (2 : ℝ) ^ (n + 3)) - (-x j) =
      -x j * ((2 : ℝ) ^ (j : ℕ) / (2 : ℝ) ^ (n + 3)) := by push_cast; ring
  rw [hdiff, abs_mul, abs_neg,
    show |x j| = 1 by rcases mem_realVariety_bqpSystem_iff.mp hx j with h | h <;> norm_num [h],
    one_mul, abs_of_nonneg (by positivity)]
  exact dyadic_pert_le j

private def bqpIterExpectedState (n : ℕ) (k : ℕ) (i : Fin n) : ℝ :=
  if (i : ℕ) / 4 < n / 4 then
    let b := (i : ℕ) / 4
    let r : Fin 4 := ⟨(i : ℕ) % 4, Nat.mod_lt _ (by decide)⟩
    if 12 * (b + 1) ≤ k then (bqpGadget4State 12 r : ℝ)
    else if k < 12 * b then (bqpGadget4State 0 r : ℝ)
    else (bqpGadget4State (k - 12 * b) r : ℝ)
  else
    if 12 * (n / 4) + ((i : ℕ) - 4 * (n / 4)) < k then -1 else 1

private lemma bqpIterExpectedState_mem (n k : ℕ) :
    bqpIterExpectedState n k ∈ realVariety (bqpSystem n) := by
  rw [mem_realVariety_bqpSystem_iff]; intro i
  dsimp [bqpIterExpectedState]
  have hg : ∀ m : ℕ, ∀ u : Fin 4,
      (bqpGadget4State m u : ℝ) = 1 ∨ (bqpGadget4State m u : ℝ) = -1 := by
    intro m u
    have h12 : ∀ a : Fin 13, ∀ v : Fin 4,
        bqpGadget4State a.1 v = 1 ∨ bqpGadget4State a.1 v = -1 := by decide
    by_cases hm : m < 13
    · rcases h12 ⟨m, hm⟩ u with h | h <;> [left; right] <;> exact_mod_cast h
    · have hst : bqpGadget4State m u = bqpGadget4State 12 u := by
        cases m with
        | zero => omega
        | succ m =>
          match m with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => omega
          | _ + 12 => rfl
      rw [hst]; rcases h12 ⟨12, by decide⟩ u with h | h <;> [left; right] <;> exact_mod_cast h
  split_ifs <;> first | exact hg _ _ | simp

private lemma bqpIterExpectedState_zero (n : ℕ) : bqpIterExpectedState n 0 = fun _ ↦ 1 := by
  have h0 : ∀ u : Fin 4, (bqpGadget4State 0 u : ℝ) = 1 := fun u ↦ by
    have : ∀ v : Fin 4, bqpGadget4State 0 v = 1 := by decide
    exact_mod_cast this u
  ext i; dsimp only [bqpIterExpectedState]
  by_cases h1 : (i : ℕ) / 4 < n / 4
  · rw [ite_eq_left h1]
    have hnot : ¬ 12 * ((i : ℕ) / 4 + 1) ≤ 0 := by omega
    rw [ite_eq_right hnot]
    by_cases h2 : 0 < 12 * ((i : ℕ) / 4)
    · rw [ite_eq_left h2, h0]
    · rw [ite_eq_right h2, Nat.zero_sub, h0]
  · rw [ite_eq_right h1, ite_eq_right (by omega)]

private lemma bqpIterExpectedState_block_eq (n k b : ℕ) (hb : b < n / 4) (u : Fin 4) :
    bqpIterExpectedState n k ⟨4 * b + u.1, by omega⟩ =
      if 12 * (b + 1) ≤ k then (bqpGadget4State 12 u : ℝ)
      else if k < 12 * b then (bqpGadget4State 0 u : ℝ)
      else (bqpGadget4State (k - 12 * b) u : ℝ) := by
  dsimp [bqpIterExpectedState]
  have hdiv : (4 * b + u.1) / 4 = b := by omega
  have hmod : (⟨(4 * b + u.1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = u :=
    Fin.ext (by change (4 * b + u.1) % 4 = u.1; omega)
  simp only [hdiv, hb, ↓reduceIte, hmod]

private lemma bqpIterExpectedState_firstNeg_block (n k : ℕ) (hk : k < 12 * (n / 4)) :
    let b := k / 12
    let t : Fin 12 := ⟨k % 12, Nat.mod_lt _ (by decide)⟩
    let j : Fin n := ⟨4 * b + (bqpGadget4Move t).1, by omega⟩
    bqpFirstNegIndex (bqpIterCounterexampleC n) (bqpIterCounterexamplec n)
      (bqpIterExpectedState n k) = some j ∧
      flipCoord (bqpIterExpectedState n k) j = bqpIterExpectedState n (k + 1) := by
  intro b t j
  have hb : b < n / 4 := by dsimp [b]; omega
  have hkm : k - 12 * b = t.1 := by dsimp [b, t]; omega
  have hstep := bqpGadget4_step_spec t
  have hxmem := bqpIterExpectedState_mem n k
  have hneg_j : bqpLinearForm (bqpIterCounterexampleC n) (bqpIterCounterexamplec n)
      (bqpIterExpectedState n k) j < 0 := by
    have hj_div : (j : ℕ) / 4 = b := by dsimp [j]; omega
    have hj_mod : (⟨(j : ℕ) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = bqpGadget4Move t :=
      Fin.ext (by change (4 * b + (bqpGadget4Move t).1) % 4 = (bqpGadget4Move t).1; omega)
    have hbd := bqpIter_linearForm_block hxmem j b hb hj_div (bqpGadget4State t.1) (fun u ↦ by
      rw [bqpIterExpectedState_block_eq n k b hb u,
        ite_eq_right (by dsimp [b]; omega), ite_eq_right (by dsimp [b]; omega), hkm])
    rw [hj_mod] at hbd
    have hle : (bqpGadget4FormInt (bqpGadget4State t.1) (bqpGadget4Move t) : ℝ) ≤ -1 := by
      exact_mod_cast hstep.1
    rw [abs_le] at hbd; linarith
  have hpos_lt : ∀ i < j,
      ¬ bqpLinearForm (bqpIterCounterexampleC n) (bqpIterCounterexamplec n)
        (bqpIterExpectedState n k) i < 0 := by
    intro i hij
    have hi_div_le : (i : ℕ) / 4 ≤ b := by
      have : (i : ℕ) < 4 * b + (bqpGadget4Move t).1 := hij; omega
    have hi_blk : (i : ℕ) / 4 < n / 4 := by omega
    by_cases hbi : (i : ℕ) / 4 < b
    · have hbd := bqpIter_linearForm_block hxmem i ((i : ℕ) / 4) hi_blk rfl
        (bqpGadget4State 12) (fun u ↦ by
          rw [bqpIterExpectedState_block_eq n k ((i : ℕ) / 4) hi_blk u,
            ite_eq_left (by dsimp [b] at hbi; omega)])
      have hge : (1 : ℝ) ≤ (bqpGadget4FormInt (bqpGadget4State 12)
          ⟨(i : ℕ) % 4, Nat.mod_lt _ (by decide)⟩ : ℝ) := by
        exact_mod_cast bqpGadget4_terminal ⟨(i : ℕ) % 4, Nat.mod_lt _ (by decide)⟩
      rw [abs_le] at hbd; linarith
    · have hbi_eq : (i : ℕ) / 4 = b := by omega
      have hmod_lt : (⟨(i : ℕ) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) < bqpGadget4Move t := by
        have : (i : ℕ) < 4 * b + (bqpGadget4Move t).1 := hij
        exact Fin.lt_def.mpr (by dsimp; omega)
      have hbd := bqpIter_linearForm_block hxmem i b hb hbi_eq (bqpGadget4State t.1) (fun u ↦ by
        rw [bqpIterExpectedState_block_eq n k b hb u,
          ite_eq_right (by dsimp [b]; omega), ite_eq_right (by dsimp [b]; omega), hkm])
      have hge : (1 : ℝ) ≤ (bqpGadget4FormInt (bqpGadget4State t.1)
          ⟨(i : ℕ) % 4, Nat.mod_lt _ (by decide)⟩ : ℝ) := by
        exact_mod_cast hstep.2.1 _ hmod_lt
      rw [abs_le] at hbd; linarith
  refine ⟨bqpFirstNegIndex_eq_some_iff.mpr ⟨hneg_j, hpos_lt⟩, ?_⟩
  ext i
  by_cases hi_blk : (i : ℕ) / 4 < n / 4
  · let bi := (i : ℕ) / 4
    let ui : Fin 4 := ⟨(i : ℕ) % 4, Nat.mod_lt _ (by decide)⟩
    have hi_eq : i = ⟨4 * bi + ui.1, by omega⟩ := Fin.ext (by dsimp [bi, ui]; omega)
    by_cases hbib : bi = b
    · have hnext := hstep.2.2 ui
      have hk1 : k + 1 - 12 * b = t.1 + 1 := by dsimp [b, t]; omega
      by_cases hiu : ui = bqpGadget4Move t
      · have hij_eq : i = j := Fin.ext (by
          change (i : ℕ) = 4 * b + (bqpGadget4Move t).1
          have hmv : ui.1 = (bqpGadget4Move t).1 := congrArg Fin.val hiu
          dsimp [bi, ui] at hbib hmv; omega)
        rw [hij_eq, flipCoord_apply_same, ← hij_eq, hi_eq,
          bqpIterExpectedState_block_eq n k bi hi_blk ui,
          bqpIterExpectedState_block_eq n (k + 1) bi hi_blk ui, hbib,
          ite_eq_right (by dsimp [b]; omega), ite_eq_right (by dsimp [b]; omega), hkm]
        by_cases ht11 : t.1 = 11
        · rw [ite_eq_left (by dsimp [b, t] at ht11 ⊢; omega)]
          have h12 : bqpGadget4State 12 ui = -bqpGadget4State t.1 ui := by
            have ht12 : 12 = t.1 + 1 := by omega
            rw [congrArg (fun m ↦ bqpGadget4State m ui) ht12, hnext, ite_eq_left hiu]
          exact_mod_cast h12.symm
        · rw [ite_eq_right (by dsimp [b, t] at ht11 ⊢; omega),
            ite_eq_right (by dsimp [b]; omega), hk1]
          have hst : bqpGadget4State (t.1 + 1) ui = -bqpGadget4State t.1 ui := by
            rw [hnext, ite_eq_left hiu]
          exact_mod_cast hst.symm
      · have hij_ne : i ≠ j := fun heq ↦ hiu (Fin.ext (by
          have hval : (i : ℕ) = 4 * b + (bqpGadget4Move t).1 := congrArg Fin.val heq
          dsimp [bi, ui] at hbib ⊢; omega))
        rw [flipCoord_apply_ne _ hij_ne, hi_eq, bqpIterExpectedState_block_eq n k bi hi_blk ui,
          bqpIterExpectedState_block_eq n (k + 1) bi hi_blk ui, hbib,
          ite_eq_right (by dsimp [b]; omega), ite_eq_right (by dsimp [b]; omega), hkm]
        by_cases ht11 : t.1 = 11
        · rw [ite_eq_left (by dsimp [b, t] at ht11 ⊢; omega)]
          have h12 : bqpGadget4State 12 ui = bqpGadget4State t.1 ui := by
            have ht12 : 12 = t.1 + 1 := by omega
            rw [congrArg (fun m ↦ bqpGadget4State m ui) ht12, hnext, ite_eq_right hiu]
          exact_mod_cast h12.symm
        · rw [ite_eq_right (by dsimp [b, t] at ht11 ⊢; omega),
            ite_eq_right (by dsimp [b]; omega), hk1]
          have hst : bqpGadget4State (t.1 + 1) ui = bqpGadget4State t.1 ui := by
            rw [hnext, ite_eq_right hiu]
          exact_mod_cast hst.symm
    · have hij_ne : i ≠ j := fun heq ↦ hbib (by
        have hval : (i : ℕ) = 4 * b + (bqpGadget4Move t).1 := congrArg Fin.val heq
        dsimp [bi]; omega)
      rw [flipCoord_apply_ne _ hij_ne, hi_eq, bqpIterExpectedState_block_eq n k bi hi_blk ui,
        bqpIterExpectedState_block_eq n (k + 1) bi hi_blk ui]
      rcases lt_or_gt_of_ne hbib with hlt | hgt
      · rw [ite_eq_left (by dsimp [b] at hlt ⊢; omega),
          ite_eq_left (by dsimp [b] at hlt ⊢; omega)]
      · have hnot1 : ¬ 12 * (bi + 1) ≤ k := by dsimp [b] at hgt ⊢; omega
        have hlt1 : k < 12 * bi := by dsimp [b] at hgt ⊢; omega
        have hnot2 : ¬ 12 * (bi + 1) ≤ k + 1 := by dsimp [b] at hgt ⊢; omega
        by_cases hlt2 : k + 1 < 12 * bi
        · rw [ite_eq_right hnot1, ite_eq_left hlt1, ite_eq_right hnot2, ite_eq_left hlt2]
        · have heq2 : k + 1 - 12 * bi = 0 := by omega
          rw [ite_eq_right hnot1, ite_eq_left hlt1, ite_eq_right hnot2, ite_eq_right hlt2, heq2]
  · have hij_ne : i ≠ j := fun heq ↦ hi_blk (by
      have hval : (i : ℕ) = 4 * b + (bqpGadget4Move t).1 := congrArg Fin.val heq
      omega)
    rw [flipCoord_apply_ne _ hij_ne]
    dsimp [bqpIterExpectedState]
    rw [ite_eq_right hi_blk, ite_eq_right hi_blk, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma bqpIterExpectedState_firstNeg_tail (n k : ℕ)
    (hk1 : 12 * (n / 4) ≤ k) (hk2 : k < 12 * (n / 4) + n % 4) :
    let j : Fin n := ⟨4 * (n / 4) + (k - 12 * (n / 4)), by omega⟩
    bqpFirstNegIndex (bqpIterCounterexampleC n) (bqpIterCounterexamplec n)
      (bqpIterExpectedState n k) = some j ∧
      flipCoord (bqpIterExpectedState n k) j = bqpIterExpectedState n (k + 1) := by
  intro j
  have hxmem := bqpIterExpectedState_mem n k
  have hj_not : ¬ (j : ℕ) / 4 < n / 4 := by dsimp [j]; omega
  have hneg_j : bqpLinearForm (bqpIterCounterexampleC n) (bqpIterCounterexamplec n)
      (bqpIterExpectedState n k) j < 0 := by
    have hbd := bqpIter_linearForm_tail hxmem j hj_not
    have hxj : bqpIterExpectedState n k j = 1 := by
      dsimp [bqpIterExpectedState, j]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hxj, abs_le] at hbd; linarith
  have hpos_lt : ∀ i < j,
      ¬ bqpLinearForm (bqpIterCounterexampleC n) (bqpIterCounterexamplec n)
        (bqpIterExpectedState n k) i < 0 := by
    intro i hij
    by_cases hi_blk : (i : ℕ) / 4 < n / 4
    · have hbd := bqpIter_linearForm_block hxmem i ((i : ℕ) / 4) hi_blk rfl
        (bqpGadget4State 12) (fun u ↦ by
          rw [bqpIterExpectedState_block_eq n k ((i : ℕ) / 4) hi_blk u, ite_eq_left (by omega)])
      have hge : (1 : ℝ) ≤ (bqpGadget4FormInt (bqpGadget4State 12)
          ⟨(i : ℕ) % 4, Nat.mod_lt _ (by decide)⟩ : ℝ) := by
        exact_mod_cast bqpGadget4_terminal ⟨(i : ℕ) % 4, Nat.mod_lt _ (by decide)⟩
      rw [abs_le] at hbd; linarith
    · have hbd := bqpIter_linearForm_tail hxmem i hi_blk
      have hxi : bqpIterExpectedState n k i = -1 := by
        dsimp [bqpIterExpectedState]
        have : (i : ℕ) < 4 * (n / 4) + (k - 12 * (n / 4)) := hij
        rw [ite_eq_right hi_blk, ite_eq_left (by omega)]
      rw [hxi, abs_le] at hbd; linarith
  refine ⟨bqpFirstNegIndex_eq_some_iff.mpr ⟨hneg_j, hpos_lt⟩, ?_⟩
  ext i
  by_cases hij : i = j
  · subst hij; rw [flipCoord_apply_same]; dsimp only [bqpIterExpectedState]
    have hlt_k : ¬ 12 * (n / 4) + ((j : ℕ) - 4 * (n / 4)) < k := by dsimp [j]; omega
    have hlt_k1 : 12 * (n / 4) + ((j : ℕ) - 4 * (n / 4)) < k + 1 := by dsimp [j]; omega
    rw [ite_eq_right hj_not, ite_eq_right hlt_k, ite_eq_right hj_not, ite_eq_left hlt_k1]
  · rw [flipCoord_apply_ne _ hij]
    by_cases hi_blk : (i : ℕ) / 4 < n / 4
    · dsimp [bqpIterExpectedState]
      rw [ite_eq_left hi_blk, ite_eq_left hi_blk, ite_eq_left (by omega), ite_eq_left (by omega)]
    · dsimp [bqpIterExpectedState]
      rw [ite_eq_right hi_blk, ite_eq_right hi_blk]
      have hne_val : (i : ℕ) ≠ 4 * (n / 4) + (k - 12 * (n / 4)) := fun h ↦ hij (Fin.ext h)
      by_cases hlt : 12 * (n / 4) + ((i : ℕ) - 4 * (n / 4)) < k
      · rw [ite_eq_left hlt, ite_eq_left (by omega)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega)]

private lemma bqpIterExpectedState_firstNeg_terminal (n : ℕ) :
    bqpFirstNegIndex (bqpIterCounterexampleC n) (bqpIterCounterexamplec n)
      (bqpIterExpectedState n (12 * (n / 4) + n % 4)) = none := by
  rw [bqpFirstNegIndex_eq_none_iff_nonneg]
  intro j
  have hxmem := bqpIterExpectedState_mem n (12 * (n / 4) + n % 4)
  by_cases hj_blk : (j : ℕ) / 4 < n / 4
  · have hbd := bqpIter_linearForm_block hxmem j ((j : ℕ) / 4) hj_blk rfl
      (bqpGadget4State 12) (fun u ↦ by
        rw [bqpIterExpectedState_block_eq n (12 * (n / 4) + n % 4) ((j : ℕ) / 4) hj_blk u,
          ite_eq_left (by omega)])
    have hge : (1 : ℝ) ≤ (bqpGadget4FormInt (bqpGadget4State 12)
        ⟨(j : ℕ) % 4, Nat.mod_lt _ (by decide)⟩ : ℝ) := by
      exact_mod_cast bqpGadget4_terminal ⟨(j : ℕ) % 4, Nat.mod_lt _ (by decide)⟩
    rw [abs_le] at hbd; linarith
  · have hbd := bqpIter_linearForm_tail hxmem j hj_blk
    have hxj : bqpIterExpectedState n (12 * (n / 4) + n % 4) j = -1 := by
      dsimp [bqpIterExpectedState]; rw [ite_eq_right hj_blk, ite_eq_left (by have := j.2; omega)]
    rw [hxj, abs_le] at hbd; linarith

/-- Starting from `(1, ..., 1)`, the greedy cone-search procedure on
`(bqpIterCounterexampleC n, bqpIterCounterexamplec n)` executes exactly `12 * (n / 4) + n % 4`
coordinate-flip iterations. -/
theorem bqpAlgSteps_bqpIterCounterexample (n : ℕ) :
    bqpAlgSteps (bqpIterCounterexampleC n) (bqpIterCounterexamplec n) (fun _ ↦ 1) =
      12 * (n / 4) + n % 4 := by
  have htraj : ∀ k ≤ 12 * (n / 4) + n % 4,
      bqpAlgIter (bqpIterCounterexampleC n) (bqpIterCounterexamplec n) (fun _ ↦ 1) k =
        bqpIterExpectedState n k := by
    intro k hk
    induction k with
    | zero => rw [bqpAlgIter_zero]; exact (bqpIterExpectedState_zero n).symm
    | succ t ih =>
      have ht := ih (by omega)
      by_cases hlt : t < 12 * (n / 4)
      · obtain ⟨hidx, hfl⟩ := bqpIterExpectedState_firstNeg_block n t hlt
        rw [bqpAlgIter_succ_of_eq_some (ht ▸ hidx), ht, hfl]
      · obtain ⟨hidx, hfl⟩ := bqpIterExpectedState_firstNeg_tail n t (by omega) (by omega)
        rw [bqpAlgIter_succ_of_eq_some (ht ▸ hidx), ht, hfl]
  rw [bqpAlgSteps_eq_iff (bqpOnesVertex_val n ▸ (bqpOnesVertex n).2)]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [htraj k (by omega)]
    by_cases hlt : k < 12 * (n / 4)
    · rw [(bqpIterExpectedState_firstNeg_block n k hlt).1]; rfl
    · rw [(bqpIterExpectedState_firstNeg_tail n k (by omega) hk).1]; rfl
  · rw [htraj _ le_rfl]; exact bqpIterExpectedState_firstNeg_terminal n

/-- Refutation of `BqpMaxIterationsFromOnesConjecture` for every `n ≥ 4`:
`12 * (n / 4) + n % 4 > 2 * n`. -/
theorem not_bqpMaxIterationsFromOnesConjecture {n : ℕ} (hn : 4 ≤ n) :
    ¬ BqpMaxIterationsFromOnesConjecture n := by
  intro hconj
  have hle := hconj (bqpIterCounterexampleC n) (bqpIterCounterexamplec n)
    (isBqpGeneric_bqpIterCounterexample n)
  rw [bqpAlgSteps_bqpIterCounterexample n] at hle
  omega

/-- Refutation of `BqpMaxIterationsConjecture` for every `n ≥ 4`. -/
theorem not_bqpMaxIterationsConjecture {n : ℕ} (hn : 4 ≤ n) :
    ¬ BqpMaxIterationsConjecture n := fun hconj ↦
  not_bqpMaxIterationsFromOnesConjecture hn fun C c hg ↦
    hconj C c hg _ (bqpOnesVertex_val n ▸ (bqpOnesVertex n).2)

/-- Sharp dimensional characterization of `BqpMaxIterationsConjecture n`: it holds if and only if
`n ≤ 3`. -/
theorem bqpMaxIterationsConjecture_iff {n : ℕ} :
    BqpMaxIterationsConjecture n ↔ n ≤ 3 :=
  ⟨fun h ↦ by by_contra hgt; exact not_bqpMaxIterationsConjecture (by omega) h,
    bqpMaxIterationsConjecture_of_le_three⟩

/-- Sharp dimensional characterization of `BqpMaxIterationsFromOnesConjecture n`: it holds if and
only if `n ≤ 3`. -/
theorem bqpMaxIterationsFromOnesConjecture_iff {n : ℕ} :
    BqpMaxIterationsFromOnesConjecture n ↔ n ≤ 3 :=
  ⟨fun h ↦ by by_contra hgt; exact not_bqpMaxIterationsFromOnesConjecture (by omega) h,
    bqpMaxIterationsFromOnesConjecture_of_le_three⟩

end HighDimensionRefutation

end Papers.arxiv_2211_05645
