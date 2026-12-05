module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassil Yorgov, "Derivatives of Complete
   Weight Enumerators and New Balance Principle of Binary Self-Dual Codes", arXiv:2207.00886
   (v1), https://arxiv.org/abs/2207.00886. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00886.CompleteWeightEnumerator
public import Papers.arxiv_2207_00886.KrawtchoukSystems

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Derivatives of Complete Weight Enumerators and the Balance Principle for Self-Dual Codes

This module formalizes Section 2 (*Derivatives of the Complete Weight Enumerator*) and Section 3
(*A Balance Principle for Self-Dual Codes*) of Vassil Yorgov, *Derivatives of Complete Weight
Enumerators and New Balance Principle of Binary Self-Dual Codes* (`arXiv:2207.00886v1`):

1. **Word concatenation and complementation**:
   `wordConcat` ($uv \in F^n$ for $u \in F^t$ and $v \in F^{n-t}$), the concrete length-$6$
   concatenation example $(1, 1, 0, 1)(1, 0) = (1, 1, 0, 1, 1, 0)$, and the complementary vector
   `wordCompl` ($\overline{v} = v + \mathbf{1}$) with its Hamming weight identity
   $\mathrm{wt}(\overline{v}) = m - \mathrm{wt}(v)$.
2. **$t$-th derivative $W_{<t>}$ of the complete weight enumerator**:
   `cweDerivative` ($W_{<t>}[v] = \sum_{u \in F^t} \rho^{\mathrm{wt}(u)} W[uv]$) and its real
   realization `cweDerivativeReal`, the bridge to `suffixWeightCount`, nonnegativity of entries of
   $W_{<t>}$ in $\mathbb{R}$, the base case $W_{<0>} = W$ (`cweDerivative_zero`,
   `cweDerivative_zero_injective`), and the top derivative identity
   $W_{<n>} = \sum_{u \in F^n} \rho^{\mathrm{wt}(u)} W[u] = \sum_{k=0}^n A_k \rho^k$
   (`cweDerivativeTop`, `cweDerivative_self_apply`, `cweDerivativeTop_eq_sum_weightDistribution`).
3. **Recurrence and second-half Galois symmetry**:
   the one-step derivative recurrence $W_{<t+1>}[v] = W_{<t>}[(0)v] + \rho W_{<t>}[(1)v]$
   (`cweDerivative_succ_apply`, `cweDerivative_succ_eq_firstHalf_add_rho_smul_secondHalf`) and the
   Galois symmetry $W_{<t>}[(1)\overline{v}] = (-1)^{\mathrm{wt}(v)} \rho^t \Phi(W_{<t>}[(0)v])$
   (`cweDerivative_prependBit_one_wordCompl`, `cweDerivativeSecondHalf_wordCompl`) for binary
   self-dual codes.
4. **Eigenspace invariance of $W_{<t>}$**:
   the recursive Kronecker-power eigenspace step and the theorem that $W_{<t>}$ belongs to the
   $+1$ eigenspace of $K^{[n-t]}$ for every $0 \le t \le n$
   (`cweDerivative_vecMul_kroneckerPow_matrixK`, `cweDerivative_mem_eigenspaceOneK`, and their
   real counterparts).
5. **Coordinate weight distribution $A_{k, \delta}$ and the Balance Principle**:
   `coordWeightDistribution` ($A_{k, \delta} = \#\{v \in C \mid \mathrm{wt}(v) = k,\; v[t] =
   \delta\}$), partition and complementation identities, and the balance principle for any binary
   self-dual code $C$ and any coordinate position $t$:
   $$\sum_{k=0}^n A_{k, 1} \rho^{k-1} = \sum_{k=0}^n A_{k, 0} \rho^{k+1}
     = \frac{1 + \rho}{4} W_{<n>},$$
   together with independence of $\sum_{k=0}^n A_{k, 1} \rho^{k-1}$ from the choice of $t$.

## Main declarations

* `Papers.arxiv_2207_00886.wordConcat`, `Papers.arxiv_2207_00886.wordConcat_example`,
  `Papers.arxiv_2207_00886.wordCompl`, `Papers.arxiv_2207_00886.hammingNorm_wordCompl`.
* `Papers.arxiv_2207_00886.cweDerivative`, `Papers.arxiv_2207_00886.cweDerivativeReal`,
  `Papers.arxiv_2207_00886.cweDerivative_eq_sum_suffixWeightCount`,
  `Papers.arxiv_2207_00886.cweDerivativeReal_nonneg`,
  `Papers.arxiv_2207_00886.cweDerivative_zero`,
  `Papers.arxiv_2207_00886.cweDerivative_zero_injective`.
* `Papers.arxiv_2207_00886.cweDerivativeTop`,
  `Papers.arxiv_2207_00886.cweDerivative_self_apply`,
  `Papers.arxiv_2207_00886.cweDerivativeTop_eq_sum_univ`,
  `Papers.arxiv_2207_00886.cweDerivativeTop_eq_sum_weightDistribution`,
  `Papers.arxiv_2207_00886.cweDerivative_self_eq_sum_weightDistribution`.
* `Papers.arxiv_2207_00886.prependBit`,
  `Papers.arxiv_2207_00886.cweDerivativeFirstHalf`,
  `Papers.arxiv_2207_00886.cweDerivativeSecondHalf`,
  `Papers.arxiv_2207_00886.cweDerivative_succ_apply`,
  `Papers.arxiv_2207_00886.cweDerivative_succ_eq_firstHalf_add_rho_smul_secondHalf`.
* `Papers.arxiv_2207_00886.cweDerivative_prependBit_one_wordCompl`,
  `Papers.arxiv_2207_00886.cweDerivativeSecondHalf_wordCompl`.
* `Papers.arxiv_2207_00886.cweDerivative_vecMul_kroneckerPow_matrixK`,
  `Papers.arxiv_2207_00886.cweDerivative_mem_eigenspaceOneK`,
  `Papers.arxiv_2207_00886.cweDerivativeReal_vecMul_kroneckerPow_matrixKReal`,
  `Papers.arxiv_2207_00886.cweDerivativeReal_mem_eigenspaceOneKReal`.
* `Papers.arxiv_2207_00886.coordWeightDistribution`,
  `Papers.arxiv_2207_00886.coordWeightDistribution_zero_add_one`,
  `Papers.arxiv_2207_00886.coordWeightDistribution_sub_one_eq_zero`,
  `Papers.arxiv_2207_00886.coordWeightDistribution_sub_zero_eq_one`,
  `Papers.arxiv_2207_00886.balance_principle_one_eq_zero`,
  `Papers.arxiv_2207_00886.balance_principle_one_eq_cweDerivativeTop`,
  `Papers.arxiv_2207_00886.balance_principle_one_eq_sum_weightDistribution`,
  `Papers.arxiv_2207_00886.balance_principle_independent_of_coord`.

## Source correspondence

* Section 2, Definition 3 (`\label{defDer}`, lines 199–214):
  `wordConcat`, `wordConcat_example`, `cweDerivative`, `cweDerivativeReal`,
  `cweDerivative_eq_sum_suffixWeightCount`, `cweDerivativeReal_nonneg`.
* Section 2, Lemma 4 and lines 215–225:
  `cweDerivativeTop`, `cweDerivative_self_apply`, `cweDerivativeTop_eq_sum_univ`,
  `cweDerivativeTop_eq_sum_weightDistribution`, `cweDerivative_self_eq_sum_weightDistribution`,
  `cweDerivative_zero`, `cweDerivative_zero_injective`.
* Section 2, Lemma 5 (`\label{nextD}`, lines 227–246):
  `prependBit`, `cweDerivativeFirstHalf`, `cweDerivativeSecondHalf`,
  `cweDerivative_succ_apply`, `cweDerivative_succ_eq_firstHalf_add_rho_smul_secondHalf`.
* Section 2, Lemma 6 (`\label{2half}`, lines 251–280):
  `wordCompl`, `hammingNorm_wordCompl`, `cweDerivative_prependBit_one_wordCompl`,
  `cweDerivativeSecondHalf_wordCompl`.
* Section 2, Theorem 7 (`\label{ThEigen}`, lines 282–321):
  `firstHalf_vecMul_kroneckerPow_matrixK`, `secondHalf_vecMul_kroneckerPow_matrixK`,
  `firstHalf_add_rho_smul_secondHalf_vecMul_kroneckerPow_matrixK`,
  `cweDerivative_vecMul_kroneckerPow_matrixK`, `cweDerivative_mem_eigenspaceOneK`,
  `cweDerivativeReal_vecMul_kroneckerPow_matrixKReal`,
  `cweDerivativeReal_mem_eigenspaceOneKReal`.
* Section 3, Theorem 8 (lines 325–356):
  `coordWeightDistribution`, `coordWeightDistribution_zero_add_one`,
  `coordWeightDistribution_sub_one_eq_zero`, `coordWeightDistribution_sub_zero_eq_one`,
  `balance_principle_one_eq_zero`, `balance_principle_one_eq_cweDerivativeTop`,
  `balance_principle_one_eq_sum_weightDistribution`, `balance_principle_independent_of_coord`.
-/

@[expose] public section

namespace Papers.arxiv_2207_00886

open Finset Function Matrix Module TauCeti
open scoped QuadraticAlgebra

/-! ### 1. Word concatenation and complementation -/

private lemma sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    (∑ x : ZMod 2, f x) = f 0 + f 1 := by
  change (∑ x : Fin 2, f x) = f 0 + f 1
  exact Fin.sum_univ_two f

private lemma zmod_two_ne_zero_iff_eq_one (a : ZMod 2) : ¬ a = 0 ↔ a = 1 := by
  revert a; decide

private lemma zmod_two_add_one_eq_zero_iff (a : ZMod 2) : a + 1 = 0 ↔ a = 1 := by
  revert a; decide

/-- Concatenation $uv \in F^n$ of a prefix word $u \in F^t$ and a suffix word $v \in F^{n-t}$
for $t \le n$. -/
def wordConcat {n t : ℕ} (ht : t ≤ n) (u : Fin t → ZMod 2) (v : Fin (n - t) → ZMod 2) :
    Fin n → ZMod 2 :=
  Fin.append u v ∘ Fin.cast (Nat.add_sub_of_le ht).symm

/-- Definitional expansion of `wordConcat`. -/
theorem wordConcat_def {n t : ℕ} (ht : t ≤ n) (u : Fin t → ZMod 2) (v : Fin (n - t) → ZMod 2) :
    wordConcat ht u v = Fin.append u v ∘ Fin.cast (Nat.add_sub_of_le ht).symm := rfl

@[simp]
theorem wordConcat_apply_lt {n t : ℕ} (ht : t ≤ n) (u : Fin t → ZMod 2)
    (v : Fin (n - t) → ZMod 2) (i : Fin n) (hi : i.1 < t) :
    wordConcat ht u v i = u ⟨i.1, hi⟩ := by
  have hcast : Fin.cast (Nat.add_sub_of_le ht).symm i = Fin.castAdd (n - t) ⟨i.1, hi⟩ := by
    ext; rfl
  rw [wordConcat, Function.comp_apply, hcast, Fin.append_left]

@[simp]
theorem wordConcat_apply_ge {n t : ℕ} (ht : t ≤ n) (u : Fin t → ZMod 2)
    (v : Fin (n - t) → ZMod 2) (i : Fin n) (hi : t ≤ i.1) :
    wordConcat ht u v i = v ⟨i.1 - t, Nat.sub_lt_sub_right hi i.2⟩ := by
  have hcast :
      Fin.cast (Nat.add_sub_of_le ht).symm i =
        Fin.natAdd t ⟨i.1 - t, Nat.sub_lt_sub_right hi i.2⟩ := by
    ext; dsimp; omega
  rw [wordConcat, Function.comp_apply, hcast, Fin.append_right]

/-- The Hamming weight of a concatenated word $uv$ is the sum of the Hamming weights of $u$ and
$v$. -/
@[simp]
theorem hammingNorm_wordConcat {n t : ℕ} (ht : t ≤ n) (u : Fin t → ZMod 2)
    (v : Fin (n - t) → ZMod 2) :
    hammingNorm (wordConcat ht u v) = hammingNorm u + hammingNorm v := by
  rw [← TauCeti.sum_val_eq_hammingNorm, ← TauCeti.sum_val_eq_hammingNorm,
    ← TauCeti.sum_val_eq_hammingNorm]
  simp only [wordConcat, Function.comp_apply]
  rw [← (Fin.castOrderIso (Nat.add_sub_of_le ht)).toEquiv.sum_comp, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> simp

@[simp]
theorem wordConcat_zero {n : ℕ} (u : Fin 0 → ZMod 2) (v : Fin (n - 0) → ZMod 2) :
    wordConcat (Nat.zero_le n) u v = v := by
  ext i
  rw [wordConcat_apply_ge (Nat.zero_le n) u v i (Nat.zero_le i.1)]
  rfl

@[simp]
theorem wordConcat_self {n : ℕ} (u : Fin n → ZMod 2) (v : Fin (n - n) → ZMod 2) :
    wordConcat le_rfl u v = u := by
  ext i
  exact wordConcat_apply_lt le_rfl u v i i.2

/-- Concrete concatenation example: for $u = (1, 1, 0, 1) \in F^4$ and $v = (1, 0) \in F^2$,
$uv = (1, 1, 0, 1, 1, 0) \in F^6$. -/
theorem wordConcat_example :
    wordConcat (by decide : 4 ≤ 6) ![1, 1, 0, 1] ![1, 0] = ![1, 1, 0, 1, 1, 0] := by
  decide

/-- The complementary binary vector $\overline{v} = v + \mathbf{1}$ obtained by flipping every
coordinate of $v \in F^m$. -/
def wordCompl {m : ℕ} (v : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  v + 1

/-- Definitional expansion of `wordCompl`. -/
theorem wordCompl_def {m : ℕ} (v : Fin m → ZMod 2) : wordCompl v = v + 1 := rfl

@[simp, grind =]
theorem wordCompl_apply {m : ℕ} (v : Fin m → ZMod 2) (i : Fin m) :
    wordCompl v i = v i + 1 := rfl

@[simp]
theorem wordCompl_wordCompl {m : ℕ} (v : Fin m → ZMod 2) :
    wordCompl (wordCompl v) = v := by
  ext i
  change v i + 1 + 1 = v i
  rw [add_assoc, show (1 + 1 : ZMod 2) = 0 from rfl, add_zero]

theorem wordCompl_involutive {m : ℕ} : Function.Involutive (wordCompl (m := m)) :=
  wordCompl_wordCompl

/-- Equivalence $F^m \simeq F^m$ induced by the involution `wordCompl`. -/
def wordComplEquiv (m : ℕ) : (Fin m → ZMod 2) ≃ (Fin m → ZMod 2) where
  toFun := wordCompl
  invFun := wordCompl
  left_inv := wordCompl_wordCompl
  right_inv := wordCompl_wordCompl

@[simp]
theorem wordComplEquiv_apply {m : ℕ} (v : Fin m → ZMod 2) :
    wordComplEquiv m v = wordCompl v := rfl

private lemma val_add_val_add_one_zmod_two (x : ZMod 2) : x.val + (x + 1).val = 1 := by
  fin_cases x <;> rfl

/-- The Hamming weights of $v \in F^m$ and its complement $\overline{v}$ sum to $m$. -/
theorem hammingNorm_add_hammingNorm_wordCompl {m : ℕ} (v : Fin m → ZMod 2) :
    hammingNorm v + hammingNorm (wordCompl v) = m := by
  rw [← TauCeti.sum_val_eq_hammingNorm, ← TauCeti.sum_val_eq_hammingNorm, ← Finset.sum_add_distrib]
  have h : ∀ i ∈ (Finset.univ : Finset (Fin m)), (v i).val + (wordCompl v i).val = 1 :=
    fun i _ ↦ val_add_val_add_one_zmod_two (v i)
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]

/-- The Hamming weight of the complementary vector $\overline{v}$ is $m - \mathrm{wt}(v)$. -/
@[simp]
theorem hammingNorm_wordCompl {m : ℕ} (v : Fin m → ZMod 2) :
    hammingNorm (wordCompl v) = m - hammingNorm v := by
  have h := hammingNorm_add_hammingNorm_wordCompl v
  omega

/-- Complementation distributes over word concatenation: $\overline{uv} = \overline{u}\overline{v}$.
-/
theorem wordCompl_wordConcat {n t : ℕ} (ht : t ≤ n) (u : Fin t → ZMod 2)
    (v : Fin (n - t) → ZMod 2) :
    wordCompl (wordConcat ht u v) = wordConcat ht (wordCompl u) (wordCompl v) := by
  ext i
  by_cases hi : i.1 < t
  · simp [hi]
  · simp [Nat.not_lt.mp hi]

/-- Complementation commutes with `Fin.cons`: $\overline{(a)v} = (a + 1)\overline{v}$. -/
theorem wordCompl_cons {m : ℕ} (a : ZMod 2) (v : Fin m → ZMod 2) :
    wordCompl (Fin.cons a v) = Fin.cons (a + 1) (wordCompl v) := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp

/-! ### 2. The $t$-th derivative $W_{<t>}$ of the complete weight enumerator -/

/-- The $t$-th derivative $W_{<t>}$ of the complete weight enumerator $W$ of a binary code
$C \subseteq F^n$ ($0 \le t \le n$): the row vector of length $2^{n-t}$ with entry at
$v \in F^{n-t}$ given by $W_{<t>}[v] = \sum_{u \in F^t} \rho^{\mathrm{wt}(u)} W[uv]$. -/
noncomputable def cweDerivative {n : ℕ} (C : Set (Fin n → ZMod 2)) (t : ℕ) (ht : t ≤ n) :
    (Fin (n - t) → ZMod 2) → QSqrt2 :=
  fun v ↦ ∑ u : Fin t → ZMod 2,
    rho ^ hammingNorm u * completeWeightEnumerator QSqrt2 C (wordConcat ht u v)

/-- Definitional expansion of `cweDerivative`. -/
theorem cweDerivative_def {n : ℕ} (C : Set (Fin n → ZMod 2)) (t : ℕ) (ht : t ≤ n) :
    cweDerivative C t ht =
      fun v ↦ ∑ u : Fin t → ZMod 2,
        rho ^ hammingNorm u * completeWeightEnumerator QSqrt2 C (wordConcat ht u v) := rfl

@[simp, grind =]
theorem cweDerivative_apply {n : ℕ} (C : Set (Fin n → ZMod 2)) (t : ℕ) (ht : t ≤ n)
    (v : Fin (n - t) → ZMod 2) :
    cweDerivative C t ht v =
      ∑ u : Fin t → ZMod 2,
        rho ^ hammingNorm u * completeWeightEnumerator QSqrt2 C (wordConcat ht u v) := rfl

/-- Real counterpart of `cweDerivative` obtained by embedding $\mathbb{Q}(\rho) \hookrightarrow
\mathbb{R}$ via `toReal`. -/
noncomputable def cweDerivativeReal {n : ℕ} (C : Set (Fin n → ZMod 2)) (t : ℕ) (ht : t ≤ n) :
    (Fin (n - t) → ZMod 2) → ℝ :=
  fun v ↦ toReal (cweDerivative C t ht v)

/-- Definitional expansion of `cweDerivativeReal`. -/
theorem cweDerivativeReal_def {n : ℕ} (C : Set (Fin n → ZMod 2)) (t : ℕ) (ht : t ≤ n) :
    cweDerivativeReal C t ht = fun v ↦ toReal (cweDerivative C t ht v) := rfl

@[simp, grind =]
theorem cweDerivativeReal_apply {n : ℕ} (C : Set (Fin n → ZMod 2)) (t : ℕ) (ht : t ≤ n)
    (v : Fin (n - t) → ZMod 2) :
    cweDerivativeReal C t ht v = toReal (cweDerivative C t ht v) := rfl

/-- Grouping the sum in $W_{<t>}[v]$ by the Hamming weight $b = \mathrm{wt}(u)$ expresses
$W_{<t>}[v]$ in terms of `suffixWeightCount`:
$W_{<t>}[v] = \sum_{b=0}^t \mathrm{suffixWeightCount}(C, v, b)\, \rho^b$. -/
theorem cweDerivative_eq_sum_suffixWeightCount {n t : ℕ} (C : Set (Fin n → ZMod 2))
    (ht : t ≤ n) (v : Fin (n - t) → ZMod 2) :
    cweDerivative C t ht v =
      ∑ b ∈ Finset.range (t + 1), (suffixWeightCount C ht v b : QSqrt2) * rho ^ b := by
  classical
  rw [cweDerivative_apply]
  simp only [completeWeightEnumerator_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : Fin t → ZMod 2 ↦ hammingNorm u)
    (t := Finset.range (t + 1)) (fun u _ ↦ by
      simp only [Finset.mem_range, Nat.lt_succ_iff, hammingNorm]
      exact (Finset.card_le_univ _).trans (by simp))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2],
    Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard :
      ((Finset.univ.filter fun u : Fin t → ZMod 2 ↦ wordConcat ht u v ∈ C).filter
        (fun u : Fin t → ZMod 2 ↦ hammingNorm u = b)).card =
      suffixWeightCount C ht v b := by
    rw [Finset.filter_filter, suffixWeightCount_def, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    rfl
  exact congrArg Nat.cast hcard

/-- Every entry of the $t$-th derivative $W_{<t>}$ is nonnegative under the canonical real
embedding $\mathbb{Q}(\rho) \hookrightarrow \mathbb{R}$. -/
theorem cweDerivativeReal_nonneg {n t : ℕ} (C : Set (Fin n → ZMod 2)) (ht : t ≤ n)
    (v : Fin (n - t) → ZMod 2) :
    0 ≤ cweDerivativeReal C t ht v := by
  classical
  rw [cweDerivativeReal_apply, cweDerivative_apply, map_sum]
  refine Finset.sum_nonneg fun u _ ↦ ?_
  rw [map_mul, map_pow, completeWeightEnumerator_apply]
  split_ifs
  · simp only [map_one, mul_one]
    exact pow_nonneg toReal_rho_nonneg _
  · simp

/-- The $0$-th derivative $W_{<0>}$ coincides with the complete weight enumerator $W$. -/
theorem cweDerivative_zero {n : ℕ} (C : Set (Fin n → ZMod 2)) (v : Fin (n - 0) → ZMod 2) :
    cweDerivative C 0 (Nat.zero_le n) v = completeWeightEnumerator QSqrt2 C v := by
  rw [cweDerivative_apply, Finset.sum_eq_single (0 : Fin 0 → ZMod 2)]
  · rw [hammingNorm_zero, pow_zero, one_mul, wordConcat_zero]
  · intro u _ hu
    exact absurd (Subsingleton.elim u 0) hu
  · intro h0
    exact absurd (Finset.mem_univ _) h0

/-- Since $W_{<0>} = W$, the $0$-th derivative determines the code $C$ completely. -/
theorem cweDerivative_zero_injective {n : ℕ} :
    Function.Injective (fun C : Set (Fin n → ZMod 2) ↦ cweDerivative C 0 (Nat.zero_le n)) := by
  intro C₁ C₂ h
  apply completeWeightEnumerator_injective QSqrt2
  funext v
  have hv := congrFun h v
  simpa only [cweDerivative_zero] using hv

/-- The scalar $n$-th derivative $W_{<n>} \in \mathbb{Q}(\rho)$ of the complete weight enumerator of
$C \subseteq F^n$, obtained by evaluating `cweDerivative C n le_rfl` at the unique empty word
`0 : Fin (n - n) → ZMod 2`. -/
noncomputable def cweDerivativeTop {n : ℕ} (C : Set (Fin n → ZMod 2)) : QSqrt2 :=
  cweDerivative C n le_rfl 0

/-- Definitional expansion of `cweDerivativeTop`. -/
theorem cweDerivativeTop_def {n : ℕ} (C : Set (Fin n → ZMod 2)) :
    cweDerivativeTop C = cweDerivative C n le_rfl 0 := rfl

/-- Evaluation of the $n$-th derivative $W_{<n>}$ at any $v \in F^{n-n}$ gives
$\sum_{u \in F^n} \rho^{\mathrm{wt}(u)} W[u]$. -/
theorem cweDerivative_self_apply {n : ℕ} (C : Set (Fin n → ZMod 2))
    (v : Fin (n - n) → ZMod 2) :
    cweDerivative C n le_rfl v =
      ∑ u : Fin n → ZMod 2, rho ^ hammingNorm u * completeWeightEnumerator QSqrt2 C u := by
  rw [cweDerivative_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [wordConcat_self]

/-- The top derivative $W_{<n>}$ equals $\sum_{u \in F^n} \rho^{\mathrm{wt}(u)} W[u]$. -/
theorem cweDerivativeTop_eq_sum_univ {n : ℕ} (C : Set (Fin n → ZMod 2)) :
    cweDerivativeTop C =
      ∑ u : Fin n → ZMod 2, rho ^ hammingNorm u * completeWeightEnumerator QSqrt2 C u :=
  cweDerivative_self_apply C 0

/-- Expressing $W_{<n>}$ at any $v \in F^{n-n}$ in terms of the weight distribution $A_k$ of $C$:
$W_{<n>}[v] = \sum_{k=0}^n A_k \rho^k$. -/
theorem cweDerivative_self_eq_sum_weightDistribution {n : ℕ} (C : Set (Fin n → ZMod 2))
    (v : Fin (n - n) → ZMod 2) :
    cweDerivative C n le_rfl v =
      ∑ k ∈ Finset.range (n + 1), (C.weightDistribution k : QSqrt2) * rho ^ k := by
  rw [cweDerivative_eq_sum_suffixWeightCount]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsuff : suffixWeightCount C le_rfl v k = C.weightDistribution k := by
    rw [suffixWeightCount_def, Set.weightDistribution_def]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun u ↦ ?_)
    change wordConcat le_rfl u v ∈ C ∧ hammingNorm u = k ↔ u ∈ C ∧ hammingNorm u = k
    rw [wordConcat_self]
  rw [hsuff]

/-- The top derivative $W_{<n>}$ is determined by the weight distribution $A_k$ of $C$:
$W_{<n>} = \sum_{k=0}^n A_k \rho^k$. -/
theorem cweDerivativeTop_eq_sum_weightDistribution {n : ℕ} (C : Set (Fin n → ZMod 2)) :
    cweDerivativeTop C =
      ∑ k ∈ Finset.range (n + 1), (C.weightDistribution k : QSqrt2) * rho ^ k :=
  cweDerivative_self_eq_sum_weightDistribution C 0

/-! ### 3. Recurrence $W_{<t+1>}[v] = W_{<t>}[(0)v] + \rho W_{<t>}[(1)v]$ -/

/-- Prepending a bit $a \in F$ to a suffix word $v \in F^{n-(t+1)}$ to form $(a)v \in F^{n-t}$
(when $t + 1 \le n$). -/
def prependBit {n t : ℕ} (ht : t + 1 ≤ n) (a : ZMod 2) (v : Fin (n - (t + 1)) → ZMod 2) :
    Fin (n - t) → ZMod 2 :=
  Fin.cons a v ∘ Fin.cast (by omega : n - t = (n - (t + 1)) + 1)

/-- Definitional expansion of `prependBit`. -/
theorem prependBit_def {n t : ℕ} (ht : t + 1 ≤ n) (a : ZMod 2)
    (v : Fin (n - (t + 1)) → ZMod 2) :
    prependBit ht a v = Fin.cons a v ∘ Fin.cast (by omega : n - t = (n - (t + 1)) + 1) := rfl

@[simp]
theorem prependBit_apply_zero {n t : ℕ} (ht : t + 1 ≤ n) (a : ZMod 2)
    (v : Fin (n - (t + 1)) → ZMod 2) (i : Fin (n - t)) (hi : i.1 = 0) :
    prependBit ht a v i = a := by
  have hcast : Fin.cast (by omega : n - t = (n - (t + 1)) + 1) i = 0 := by ext; exact hi
  rw [prependBit, Function.comp_apply, hcast, Fin.cons_zero]

@[simp]
theorem prependBit_apply_pos {n t : ℕ} (ht : t + 1 ≤ n) (a : ZMod 2)
    (v : Fin (n - (t + 1)) → ZMod 2) (i : Fin (n - t)) (hi : 0 < i.1) :
    prependBit ht a v i = v ⟨i.1 - 1, by omega⟩ := by
  have hcast :
      Fin.cast (by omega : n - t = (n - (t + 1)) + 1) i =
        Fin.succ ⟨i.1 - 1, by omega⟩ := by
    ext; dsimp; omega
  rw [prependBit, Function.comp_apply, hcast, Fin.cons_succ]

@[simp]
theorem hammingNorm_prependBit {n t : ℕ} (ht : t + 1 ≤ n) (a : ZMod 2)
    (v : Fin (n - (t + 1)) → ZMod 2) :
    hammingNorm (prependBit ht a v) = a.val + hammingNorm v := by
  rw [← TauCeti.sum_val_eq_hammingNorm, ← TauCeti.sum_val_eq_hammingNorm]
  simp only [prependBit, Function.comp_apply]
  rw [← (Fin.castOrderIso (by omega : (n - (t + 1)) + 1 = n - t)).toEquiv.sum_comp,
    Fin.sum_univ_succ]
  rfl

@[simp]
theorem wordCompl_prependBit {n t : ℕ} (ht : t + 1 ≤ n) (a : ZMod 2)
    (v : Fin (n - (t + 1)) → ZMod 2) :
    wordCompl (prependBit ht a v) = prependBit ht (a + 1) (wordCompl v) := by
  ext i
  by_cases hi : i.1 = 0
  · simp [hi]
  · simp [Nat.pos_of_ne_zero hi]

private lemma wordConcat_snoc {n t : ℕ} (ht : t + 1 ≤ n) (u : Fin t → ZMod 2) (a : ZMod 2)
    (v : Fin (n - (t + 1)) → ZMod 2) :
    wordConcat ht (Fin.snoc (α := fun _ ↦ ZMod 2) u a) v =
      wordConcat (by omega : t ≤ n) u (prependBit ht a v) := by
  ext i
  by_cases hit : i.1 < t
  · rw [wordConcat_apply_lt ht _ _ i (by omega), wordConcat_apply_lt (by omega) _ _ i hit]
    have hcast : (⟨i.1, by omega⟩ : Fin (t + 1)) = Fin.castSucc ⟨i.1, hit⟩ := by ext; rfl
    rw [hcast, Fin.snoc_castSucc]
  · rw [wordConcat_apply_ge (by omega) _ _ i (Nat.not_lt.mp hit)]
    by_cases heq : i.1 = t
    · rw [wordConcat_apply_lt ht _ _ i (by omega)]
      have hlast : (⟨i.1, by omega⟩ : Fin (t + 1)) = Fin.last t := by ext; exact heq
      rw [hlast, Fin.snoc_last, prependBit_apply_zero ht a v _ (by dsimp; omega)]
    · have hgt : t + 1 ≤ i.1 := by omega
      rw [wordConcat_apply_ge ht _ _ i hgt, prependBit_apply_pos ht a v _ (by dsimp; omega)]
      congr 1

private lemma hammingNorm_snoc {t : ℕ} (u : Fin t → ZMod 2) (a : ZMod 2) :
    hammingNorm (Fin.snoc (α := fun _ ↦ ZMod 2) u a) = hammingNorm u + a.val := by
  rw [← TauCeti.sum_val_eq_hammingNorm, ← TauCeti.sum_val_eq_hammingNorm, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- The first half $W_{<t>}[0]$ of the $t$-th derivative $W_{<t>}$, indexed by
$v \in F^{n-(t+1)}$ and given by $v \mapsto W_{<t>}[(0)v]$. -/
noncomputable def cweDerivativeFirstHalf {n t : ℕ} (C : Set (Fin n → ZMod 2))
    (ht : t + 1 ≤ n) : (Fin (n - (t + 1)) → ZMod 2) → QSqrt2 :=
  fun v ↦ cweDerivative C t (by omega) (prependBit ht 0 v)

/-- Definitional expansion of `cweDerivativeFirstHalf`. -/
theorem cweDerivativeFirstHalf_def {n t : ℕ} (C : Set (Fin n → ZMod 2)) (ht : t + 1 ≤ n) :
    cweDerivativeFirstHalf C ht =
      fun v ↦ cweDerivative C t (by omega) (prependBit ht 0 v) := rfl

@[simp, grind =]
theorem cweDerivativeFirstHalf_apply {n t : ℕ} (C : Set (Fin n → ZMod 2)) (ht : t + 1 ≤ n)
    (v : Fin (n - (t + 1)) → ZMod 2) :
    cweDerivativeFirstHalf C ht v = cweDerivative C t (by omega) (prependBit ht 0 v) := rfl

/-- The second half $W_{<t>}[1]$ of the $t$-th derivative $W_{<t>}$, indexed by
$v \in F^{n-(t+1)}$ and given by $v \mapsto W_{<t>}[(1)v]$. -/
noncomputable def cweDerivativeSecondHalf {n t : ℕ} (C : Set (Fin n → ZMod 2))
    (ht : t + 1 ≤ n) : (Fin (n - (t + 1)) → ZMod 2) → QSqrt2 :=
  fun v ↦ cweDerivative C t (by omega) (prependBit ht 1 v)

/-- Definitional expansion of `cweDerivativeSecondHalf`. -/
theorem cweDerivativeSecondHalf_def {n t : ℕ} (C : Set (Fin n → ZMod 2)) (ht : t + 1 ≤ n) :
    cweDerivativeSecondHalf C ht =
      fun v ↦ cweDerivative C t (by omega) (prependBit ht 1 v) := rfl

@[simp, grind =]
theorem cweDerivativeSecondHalf_apply {n t : ℕ} (C : Set (Fin n → ZMod 2)) (ht : t + 1 ≤ n)
    (v : Fin (n - (t + 1)) → ZMod 2) :
    cweDerivativeSecondHalf C ht v = cweDerivative C t (by omega) (prependBit ht 1 v) := rfl

/-- Recurrence relation for consecutive derivatives of the complete weight enumerator:
for every $0 \le t \le n - 1$ and $v \in F^{n-t-1}$,
$W_{<t+1>}[v] = W_{<t>}[(0)v] + \rho W_{<t>}[(1)v]$. -/
theorem cweDerivative_succ_apply {n t : ℕ} (C : Set (Fin n → ZMod 2)) (ht : t + 1 ≤ n)
    (v : Fin (n - (t + 1)) → ZMod 2) :
    cweDerivative C (t + 1) ht v =
      cweDerivative C t (by omega) (prependBit ht 0 v) +
        rho * cweDerivative C t (by omega) (prependBit ht 1 v) := by
  rw [cweDerivative_apply]
  rw [← (Fin.snocEquiv (fun _ : Fin (t + 1) ↦ ZMod 2)).sum_comp, Fintype.sum_prod_type]
  rw [sum_zmod_two]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, hammingNorm_snoc, wordConcat_snoc, ZMod.val_zero,
    add_zero, show (1 : ZMod 2).val = 1 from rfl, pow_add, pow_one]
  rw [cweDerivative_apply, cweDerivative_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

/-- Vector form of the derivative recurrence:
$W_{<t+1>} = W_{<t>}[0] + \rho W_{<t>}[1]$. -/
theorem cweDerivative_succ_eq_firstHalf_add_rho_smul_secondHalf {n t : ℕ}
    (C : Set (Fin n → ZMod 2)) (ht : t + 1 ≤ n) :
    cweDerivative C (t + 1) ht =
      cweDerivativeFirstHalf C ht + rho • cweDerivativeSecondHalf C ht := by
  funext v
  exact cweDerivative_succ_apply C ht v

/-! ### 4. Second-half Galois symmetry -/

private lemma rho_pow_sub_eq_rho_pow_mul_neg_mu_pow {t k : ℕ} (hk : k ≤ t) :
    rho ^ (t - k) = rho ^ t * (-mu) ^ k := by
  have h1 : rho ^ t = rho ^ (t - k) * rho ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [h1, mul_assoc, ← mul_pow, rho_mul_neg_mu, one_pow, mul_one]

/-- Second-half symmetry for the $t$-th derivative of a binary self-dual code $C$:
for every $0 \le t \le n - 1$ and $v \in F^{n-t-1}$,
$W_{<t>}[(1)\overline{v}] = (-1)^{\mathrm{wt}(v)} \rho^t \Phi(W_{<t>}[(0)v])$. -/
theorem cweDerivative_prependBit_one_wordCompl {n t : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) (ht : t + 1 ≤ n)
    (v : Fin (n - (t + 1)) → ZMod 2) :
    cweDerivative (C : Set (Fin n → ZMod 2)) t (by omega) (prependBit ht 1 (wordCompl v)) =
      (-1 : QSqrt2) ^ hammingNorm v * rho ^ t *
        phi (cweDerivative (C : Set (Fin n → ZMod 2)) t (by omega) (prependBit ht 0 v)) := by
  classical
  have hone : (1 : Fin n → ZMod 2) ∈ C := TauCeti.BinaryCode.one_mem_of_isSelfDual hC
  have heven : TauCeti.BinaryCode.IsEven C :=
    TauCeti.BinaryCode.isEven_of_isSelfOrthogonal hC.isSelfOrthogonal
  rw [cweDerivative_apply, cweDerivative_apply, map_sum, Finset.mul_sum]
  rw [← (wordComplEquiv t).sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [wordComplEquiv_apply]
  have hconcat_compl :
      wordConcat (by omega : t ≤ n) (wordCompl u) (prependBit ht 1 (wordCompl v)) =
        wordCompl (wordConcat (by omega : t ≤ n) u (prependBit ht 0 v)) := by
    rw [wordCompl_wordConcat, wordCompl_prependBit, zero_add]
  have hcwe_compl :
      completeWeightEnumerator QSqrt2 (C : Set (Fin n → ZMod 2))
          (wordConcat (by omega : t ≤ n) (wordCompl u) (prependBit ht 1 (wordCompl v))) =
        completeWeightEnumerator QSqrt2 (C : Set (Fin n → ZMod 2))
          (wordConcat (by omega : t ≤ n) u (prependBit ht 0 v)) := by
    rw [hconcat_compl, completeWeightEnumerator_apply, completeWeightEnumerator_apply,
      wordCompl_def]
    have hmem :
        wordConcat (by omega : t ≤ n) u (prependBit ht 0 v) + 1 ∈ C ↔
          wordConcat (by omega : t ≤ n) u (prependBit ht 0 v) ∈ C :=
      Submodule.add_mem_iff_left C hone
    simp [hmem]
  have hle : hammingNorm u ≤ t := (Finset.card_le_univ _).trans (by simp)
  rw [hcwe_compl, hammingNorm_wordCompl, rho_pow_sub_eq_rho_pow_mul_neg_mu_pow hle]
  rw [map_mul, map_pow, phi_rho]
  set w := wordConcat (by omega : t ≤ n) u (prependBit ht 0 v)
  rw [completeWeightEnumerator_apply]
  split_ifs with hw
  · simp only [map_one, mul_one]
    have hw_even : Even (hammingNorm w) := TauCeti.BinaryCode.isEven_iff.mp heven w hw
    have hw_norm : hammingNorm w = hammingNorm u + hammingNorm v := by
      simp [w]
    rw [hw_norm] at hw_even
    have hpar : (-1 : QSqrt2) ^ hammingNorm u = (-1 : QSqrt2) ^ hammingNorm v := by
      calc
        (-1 : QSqrt2) ^ hammingNorm u =
            (-1 : QSqrt2) ^ hammingNorm u * (-1 : QSqrt2) ^ (hammingNorm u + hammingNorm v) := by
          rw [hw_even.neg_one_pow, mul_one]
        _ = (-1 : QSqrt2) ^ (2 * hammingNorm u) * (-1 : QSqrt2) ^ hammingNorm v := by
          rw [pow_add, ← mul_assoc, ← pow_add, two_mul]
        _ = (-1 : QSqrt2) ^ hammingNorm v := by
          rw [pow_mul, neg_one_sq, one_pow, one_mul]
    have hneg_mu : (-mu) ^ hammingNorm u = (-1 : QSqrt2) ^ hammingNorm u * mu ^ hammingNorm u :=
      neg_pow mu (hammingNorm u)
    rw [hneg_mu, hpar]
    ring
  · simp

/-- Second-half Galois symmetry phrased in terms of `cweDerivativeSecondHalf` and
`cweDerivativeFirstHalf`. -/
theorem cweDerivativeSecondHalf_wordCompl {n t : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) (ht : t + 1 ≤ n)
    (v : Fin (n - (t + 1)) → ZMod 2) :
    cweDerivativeSecondHalf (C : Set (Fin n → ZMod 2)) ht (wordCompl v) =
      (-1 : QSqrt2) ^ hammingNorm v * rho ^ t *
        phi (cweDerivativeFirstHalf (C : Set (Fin n → ZMod 2)) ht v) :=
  cweDerivative_prependBit_one_wordCompl hC ht v

/-! ### 5. $W_{<t>}$ belongs to the $+1$ eigenspace of $K^{[n-t]}$ -/

private lemma vecMul_kroneckerPow_matrixK_succ_cons {m : ℕ}
    (W : (Fin (m + 1) → ZMod 2) → QSqrt2) (b : ZMod 2) (v : Fin m → ZMod 2) :
    (W ᵥ* kroneckerPow matrixK (m + 1)) (Fin.cons b v) =
      sqrtTwo⁻¹ *
        (((fun u ↦ W (Fin.cons 0 u)) ᵥ* kroneckerPow matrixK m) v +
          (if b = 1 then -1 else 1) *
            ((fun u ↦ W (Fin.cons 1 u)) ᵥ* kroneckerPow matrixK m) v) := by
  rw [vecMul, dotProduct, ← (Fin.consEquiv (fun _ : Fin (m + 1) ↦ ZMod 2)).sum_comp,
    Fintype.sum_prod_type]
  rw [sum_zmod_two]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, kroneckerPow_succ_apply, Fin.cons_zero, Fin.tail_cons,
    matrixK_apply, vecMul, dotProduct]
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  rcases hb with rfl | rfl <;>
    simp only [↓reduceIte, zero_ne_one, and_false, and_true, Finset.mul_sum,
      ← Finset.sum_add_distrib] <;>
    (refine Finset.sum_congr rfl fun u _ ↦ ?_; ring)

/-- If $W \in F^{m+1} \to \mathbb{Q}(\rho)$ satisfies $W K^{[m+1]} = W$, then its first half
$W[0] = (v \mapsto W((0)v))$ satisfies $W[0] K^{[m]} = \frac{1}{\sqrt{2}} (W[0] + W[1])$. -/
theorem firstHalf_vecMul_kroneckerPow_matrixK {m : ℕ}
    {W : (Fin (m + 1) → ZMod 2) → QSqrt2} (hW : W ᵥ* kroneckerPow matrixK (m + 1) = W) :
    (fun v : Fin m → ZMod 2 ↦ W (Fin.cons 0 v)) ᵥ* kroneckerPow matrixK m =
      sqrtTwo⁻¹ •
        ((fun v : Fin m → ZMod 2 ↦ W (Fin.cons 0 v)) +
          (fun v : Fin m → ZMod 2 ↦ W (Fin.cons 1 v))) := by
  set W0 : (Fin m → ZMod 2) → QSqrt2 := fun v ↦ W (Fin.cons 0 v)
  set W1 : (Fin m → ZMod 2) → QSqrt2 := fun v ↦ W (Fin.cons 1 v)
  have h0 : sqrtTwo⁻¹ • ((W0 + W1) ᵥ* kroneckerPow matrixK m) = W0 := by
    funext v
    have hv := congrFun hW (Fin.cons 0 v)
    rw [vecMul_kroneckerPow_matrixK_succ_cons] at hv
    simp only [W0, W1, Pi.smul_apply, add_vecMul, Pi.add_apply, smul_eq_mul]
    rw [← hv]
    simp only [zero_ne_one, ↓reduceIte, one_mul]
  have hmul := congrArg (· ᵥ* kroneckerPow matrixK m) h0
  simpa [smul_vecMul, vecMul_vecMul, kroneckerPow_matrixK_mul_self] using hmul.symm

/-- If $W \in F^{m+1} \to \mathbb{Q}(\rho)$ satisfies $W K^{[m+1]} = W$, then its second half
$W[1] = (v \mapsto W((1)v))$ satisfies $W[1] K^{[m]} = \frac{1}{\sqrt{2}} (W[0] - W[1])$. -/
theorem secondHalf_vecMul_kroneckerPow_matrixK {m : ℕ}
    {W : (Fin (m + 1) → ZMod 2) → QSqrt2} (hW : W ᵥ* kroneckerPow matrixK (m + 1) = W) :
    (fun v : Fin m → ZMod 2 ↦ W (Fin.cons 1 v)) ᵥ* kroneckerPow matrixK m =
      sqrtTwo⁻¹ •
        ((fun v : Fin m → ZMod 2 ↦ W (Fin.cons 0 v)) -
          (fun v : Fin m → ZMod 2 ↦ W (Fin.cons 1 v))) := by
  set W0 : (Fin m → ZMod 2) → QSqrt2 := fun v ↦ W (Fin.cons 0 v)
  set W1 : (Fin m → ZMod 2) → QSqrt2 := fun v ↦ W (Fin.cons 1 v)
  have h1 : sqrtTwo⁻¹ • ((W0 - W1) ᵥ* kroneckerPow matrixK m) = W1 := by
    funext v
    have hv := congrFun hW (Fin.cons 1 v)
    rw [vecMul_kroneckerPow_matrixK_succ_cons] at hv
    simp only [W0, W1, Pi.smul_apply, sub_vecMul, Pi.sub_apply, smul_eq_mul]
    rw [← hv]
    simp only [↓reduceIte]
    ring
  have hmul := congrArg (· ᵥ* kroneckerPow matrixK m) h1
  simpa [smul_vecMul, vecMul_vecMul, kroneckerPow_matrixK_mul_self] using hmul.symm

/-- Inductive eigenspace step: if $W K^{[m+1]} = W$, then $(W[0] + \rho W[1]) K^{[m]} =
W[0] + \rho W[1]$. -/
theorem firstHalf_add_rho_smul_secondHalf_vecMul_kroneckerPow_matrixK {m : ℕ}
    {W : (Fin (m + 1) → ZMod 2) → QSqrt2} (hW : W ᵥ* kroneckerPow matrixK (m + 1) = W) :
    ((fun v : Fin m → ZMod 2 ↦ W (Fin.cons 0 v)) +
        rho • (fun v : Fin m → ZMod 2 ↦ W (Fin.cons 1 v))) ᵥ*
      kroneckerPow matrixK m =
      (fun v : Fin m → ZMod 2 ↦ W (Fin.cons 0 v)) +
        rho • (fun v : Fin m → ZMod 2 ↦ W (Fin.cons 1 v)) := by
  rw [add_vecMul, smul_vecMul, firstHalf_vecMul_kroneckerPow_matrixK hW,
    secondHalf_vecMul_kroneckerPow_matrixK hW]
  have hcoeff0 : sqrtTwo⁻¹ + rho * sqrtTwo⁻¹ = 1 := by
    calc
      sqrtTwo⁻¹ + rho * sqrtTwo⁻¹ = (1 + rho) * sqrtTwo⁻¹ := by ring
      _ = sqrtTwo * sqrtTwo⁻¹ := by rw [one_add_rho]
      _ = 1 := mul_inv_cancel₀ sqrtTwo_ne_zero
  have h1_sub_rho : 1 - rho = rho * sqrtTwo := by
    ext <;> simp; norm_num
  have hcoeff1 : sqrtTwo⁻¹ - rho * sqrtTwo⁻¹ = rho := by
    calc
      sqrtTwo⁻¹ - rho * sqrtTwo⁻¹ = (1 - rho) * sqrtTwo⁻¹ := by ring
      _ = rho * (sqrtTwo * sqrtTwo⁻¹) := by rw [h1_sub_rho, mul_assoc]
      _ = rho := by rw [mul_inv_cancel₀ sqrtTwo_ne_zero, mul_one]
  funext v
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  calc
    sqrtTwo⁻¹ * (W (Fin.cons 0 v) + W (Fin.cons 1 v)) +
        rho * (sqrtTwo⁻¹ * (W (Fin.cons 0 v) - W (Fin.cons 1 v))) =
      (sqrtTwo⁻¹ + rho * sqrtTwo⁻¹) * W (Fin.cons 0 v) +
        (sqrtTwo⁻¹ - rho * sqrtTwo⁻¹) * W (Fin.cons 1 v) := by ring
    _ = W (Fin.cons 0 v) + rho * W (Fin.cons 1 v) := by rw [hcoeff0, hcoeff1, one_mul]

private lemma vecMul_kroneckerPow_cast {m₁ m₂ : ℕ} (h : m₂ = m₁)
    (W : (Fin m₂ → ZMod 2) → QSqrt2) :
    (fun u : Fin m₁ → ZMod 2 ↦ W (u ∘ Fin.cast h)) ᵥ* kroneckerPow matrixK m₁ =
      fun u : Fin m₁ → ZMod 2 ↦ (W ᵥ* kroneckerPow matrixK m₂) (u ∘ Fin.cast h) := by
  subst h
  rfl

/-- For any binary self-dual code $C$ of length $n$ and every $0 \le t \le n$, the $t$-th
derivative $W_{<t>}$ is a left eigenvector of $K^{[n-t]}$ with eigenvalue $1$:
$W_{<t>} K^{[n-t]} = W_{<t>}$. -/
theorem cweDerivative_vecMul_kroneckerPow_matrixK {n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) (t : ℕ) (ht : t ≤ n) :
    cweDerivative (C : Set (Fin n → ZMod 2)) t ht ᵥ* kroneckerPow matrixK (n - t) =
      cweDerivative (C : Set (Fin n → ZMod 2)) t ht := by
  induction t with
  | zero =>
    have h0 : cweDerivative (C : Set (Fin n → ZMod 2)) 0 (Nat.zero_le n) =
        completeWeightEnumerator QSqrt2 (C : Set (Fin n → ZMod 2)) :=
      funext (cweDerivative_zero (C : Set (Fin n → ZMod 2)))
    rw [h0]
    exact completeWeightEnumerator_vecMul_kroneckerPow_matrixK hC
  | succ t ih =>
    have ht_le : t ≤ n := by omega
    have hcast : n - t = (n - (t + 1)) + 1 := by omega
    let W : (Fin ((n - (t + 1)) + 1) → ZMod 2) → QSqrt2 :=
      fun u ↦ cweDerivative (C : Set (Fin n → ZMod 2)) t ht_le (u ∘ Fin.cast hcast)
    have hW : W ᵥ* kroneckerPow matrixK ((n - (t + 1)) + 1) = W := by
      dsimp only [W]
      rw [vecMul_kroneckerPow_cast hcast, ih ht_le]
    have h0 : (fun v ↦ W (Fin.cons 0 v)) =
        cweDerivativeFirstHalf (C : Set (Fin n → ZMod 2)) ht := rfl
    have h1 : (fun v ↦ W (Fin.cons 1 v)) =
        cweDerivativeSecondHalf (C : Set (Fin n → ZMod 2)) ht := rfl
    have hstep := firstHalf_add_rho_smul_secondHalf_vecMul_kroneckerPow_matrixK hW
    rw [h0, h1, ← cweDerivative_succ_eq_firstHalf_add_rho_smul_secondHalf] at hstep
    exact hstep

/-- For any binary self-dual code $C$ of length $n$ and every $0 \le t \le n$, the $t$-th
derivative $W_{<t>}$ belongs to the $+1$ eigenspace `eigenspaceOneK (n - t)` of $K^{[n-t]}$. -/
theorem cweDerivative_mem_eigenspaceOneK {n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) (t : ℕ) (ht : t ≤ n) :
    cweDerivative (C : Set (Fin n → ZMod 2)) t ht ∈ eigenspaceOneK (n - t) :=
  cweDerivative_vecMul_kroneckerPow_matrixK hC t ht

/-- Over $\mathbb{R}$, for any binary self-dual code $C$ of length $n$ and every $0 \le t \le n$,
$W_{<t>} K^{[n-t]} = W_{<t>}$. -/
theorem cweDerivativeReal_vecMul_kroneckerPow_matrixKReal {n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) (t : ℕ) (ht : t ≤ n) :
    cweDerivativeReal (C : Set (Fin n → ZMod 2)) t ht ᵥ* kroneckerPow matrixKReal (n - t) =
      cweDerivativeReal (C : Set (Fin n → ZMod 2)) t ht := by
  funext v
  have h := congrArg toReal
    (congrFun (cweDerivative_vecMul_kroneckerPow_matrixK hC t ht) v)
  rw [cweDerivativeReal_apply, ← h]
  simp only [vecMul, dotProduct, cweDerivativeReal_apply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hK := congrFun (congrFun (kroneckerPow_map matrixK toReal.toRingHom (n - t)) u) v
  rw [Matrix.map_apply] at hK
  exact congrArg (toReal (cweDerivative (C : Set (Fin n → ZMod 2)) t ht u) * ·) hK.symm

/-- Over $\mathbb{R}$, for any binary self-dual code $C$ of length $n$ and every $0 \le t \le n$,
`cweDerivativeReal` belongs to `eigenspaceOneKReal (n - t)`. -/
theorem cweDerivativeReal_mem_eigenspaceOneKReal {n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) (t : ℕ) (ht : t ≤ n) :
    cweDerivativeReal (C : Set (Fin n → ZMod 2)) t ht ∈ eigenspaceOneKReal (n - t) :=
  cweDerivativeReal_vecMul_kroneckerPow_matrixKReal hC t ht

/-! ### 6. Coordinate weight distribution $A_{k, \delta}$ and the Balance Principle -/

/-- The coordinate-refined weight count $A_{k, \delta}$ of a binary code $C \subseteq F^n$ at a
selected coordinate position $t \in \{0, \ldots, n - 1\}$, weight $k \in \mathbb{N}$, and value
$\delta \in F = \{0, 1\}$: the cardinality of $\{v \in C \mid \mathrm{wt}(v) = k \text{ and }
v[t] = \delta\}$. -/
noncomputable def coordWeightDistribution {n : ℕ} (C : Set (Fin n → ZMod 2))
    (t : Fin n) (k : ℕ) (δ : ZMod 2) : ℕ :=
  Nat.card {v : Fin n → ZMod 2 // v ∈ C ∧ hammingNorm v = k ∧ v t = δ}

/-- Definitional expansion of `coordWeightDistribution`. -/
theorem coordWeightDistribution_def {n : ℕ} (C : Set (Fin n → ZMod 2))
    (t : Fin n) (k : ℕ) (δ : ZMod 2) :
    coordWeightDistribution C t k δ =
      Nat.card {v : Fin n → ZMod 2 // v ∈ C ∧ hammingNorm v = k ∧ v t = δ} := rfl

/-- Finset filter expression for `coordWeightDistribution`. -/
theorem coordWeightDistribution_eq_card_filter {n : ℕ} (C : Set (Fin n → ZMod 2))
    [DecidablePred (· ∈ C)] (t : Fin n) (k : ℕ) (δ : ZMod 2) :
    coordWeightDistribution C t k δ =
      (Finset.univ.filter fun v : Fin n → ZMod 2 ↦ v ∈ C ∧ hammingNorm v = k ∧ v t = δ).card := by
  rw [coordWeightDistribution_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- If $0 \in C$, then $A_{0, 0} = 1$. -/
@[simp]
theorem coordWeightDistribution_zero_zero {n : ℕ} {C : Set (Fin n → ZMod 2)} (h0 : 0 ∈ C)
    (t : Fin n) :
    coordWeightDistribution C t 0 0 = 1 := by
  rw [coordWeightDistribution_def, Nat.card_eq_one_iff_exists]
  refine ⟨⟨0, h0, hammingNorm_zero, rfl⟩, fun v ↦ Subtype.ext ?_⟩
  exact hammingNorm_eq_zero.mp v.2.2.1

/-- For any code $C \subseteq F^n$ and coordinate $t$, $A_{0, 1} = 0$ because a vector of weight $0$
cannot have $1$ at coordinate $t$. -/
@[simp]
theorem coordWeightDistribution_zero_one {n : ℕ} (C : Set (Fin n → ZMod 2)) (t : Fin n) :
    coordWeightDistribution C t 0 1 = 0 := by
  rw [coordWeightDistribution_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨v, _, hwt, hvt⟩ ↦ ?_⟩
  have hv0 : v = 0 := hammingNorm_eq_zero.mp hwt
  subst hv0
  exact zero_ne_one hvt

/-- For $k > n$, $A_{k, \delta} = 0$. -/
theorem coordWeightDistribution_gt_eq_zero {n : ℕ} (C : Set (Fin n → ZMod 2)) (t : Fin n)
    {k : ℕ} (hk : n < k) (δ : ZMod 2) :
    coordWeightDistribution C t k δ = 0 := by
  rw [coordWeightDistribution_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨v, _, hwt, _⟩ ↦ ?_⟩
  have hle : hammingNorm v ≤ n := (Finset.card_le_univ _).trans (by simp)
  omega

/-- Partition identity $A_{k, 0} + A_{k, 1} = A_k$ at every coordinate $t$ and weight $k$. -/
theorem coordWeightDistribution_zero_add_one {n : ℕ} (C : Set (Fin n → ZMod 2))
    (t : Fin n) (k : ℕ) :
    coordWeightDistribution C t k 0 + coordWeightDistribution C t k 1 =
      C.weightDistribution k := by
  classical
  rw [coordWeightDistribution_eq_card_filter, coordWeightDistribution_eq_card_filter,
    Set.weightDistribution_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun v : Fin n → ZMod 2 ↦ v ∈ C ∧ hammingNorm v = k)
    (p := fun v : Fin n → ZMod 2 ↦ v t = 0)
  rw [← hpart, Finset.filter_filter, Finset.filter_filter]
  congr 2
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, zmod_two_ne_zero_iff_eq_one,
      and_assoc]

/-- For a binary self-dual code $C$ of length $n$ and $k \le n$, complementation $v \mapsto
\overline{v}$ yields $A_{n-k, 1} = A_{k, 0}$. -/
theorem coordWeightDistribution_sub_one_eq_zero {n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) (t : Fin n) {k : ℕ} (hk : k ≤ n) :
    coordWeightDistribution (C : Set (Fin n → ZMod 2)) t (n - k) 1 =
      coordWeightDistribution (C : Set (Fin n → ZMod 2)) t k 0 := by
  have hone : (1 : Fin n → ZMod 2) ∈ C := TauCeti.BinaryCode.one_mem_of_isSelfDual hC
  rw [coordWeightDistribution_def, coordWeightDistribution_def]
  apply Nat.card_congr
  refine (wordComplEquiv n).subtypeEquiv fun v ↦ ?_
  rw [wordComplEquiv_apply]
  have hmem : wordCompl v ∈ C ↔ v ∈ C := Submodule.add_mem_iff_left C hone
  have hwt : hammingNorm (wordCompl v) = k ↔ hammingNorm v = n - k := by
    rw [hammingNorm_wordCompl]
    have hle : hammingNorm v ≤ n := (Finset.card_le_univ _).trans (by simp)
    omega
  have hcoord : wordCompl v t = 0 ↔ v t = 1 := zmod_two_add_one_eq_zero_iff (v t)
  exact and_congr hmem.symm (and_congr hwt.symm hcoord.symm)

/-- For a binary self-dual code $C$ of length $n$ and $k \le n$, complementation $v \mapsto
\overline{v}$ yields $A_{n-k, 0} = A_{k, 1}$. -/
theorem coordWeightDistribution_sub_zero_eq_one {n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) (t : Fin n) {k : ℕ} (hk : k ≤ n) :
    coordWeightDistribution (C : Set (Fin n → ZMod 2)) t (n - k) 0 =
      coordWeightDistribution (C : Set (Fin n → ZMod 2)) t k 1 := by
  have h := coordWeightDistribution_sub_one_eq_zero hC t (Nat.sub_le n k)
  rw [Nat.sub_sub_self hk] at h
  exact h.symm

private lemma cweDerivative_sub_one_one_eq_rho_mul_zero {n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) (hn : 1 ≤ n) :
    cweDerivative (C : Set (Fin n → ZMod 2)) (n - 1) (Nat.sub_le n 1) (fun _ ↦ 1) =
      rho * cweDerivative (C : Set (Fin n → ZMod 2)) (n - 1) (Nat.sub_le n 1) (fun _ ↦ 0) := by
  have hcast : n - (n - 1) = 0 + 1 := by omega
  let W : (Fin (0 + 1) → ZMod 2) → QSqrt2 :=
    fun u ↦ cweDerivative (C : Set (Fin n → ZMod 2)) (n - 1) (Nat.sub_le n 1) (u ∘ Fin.cast hcast)
  have hW : W ᵥ* kroneckerPow matrixK (0 + 1) = W := by
    dsimp only [W]
    rw [vecMul_kroneckerPow_cast hcast,
      cweDerivative_vecMul_kroneckerPow_matrixK hC (n - 1) (Nat.sub_le n 1)]
  have hfirst := congrFun (firstHalf_vecMul_kroneckerPow_matrixK hW) 0
  rw [kroneckerPow_zero, vecMul_one] at hfirst
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hfirst
  have hW0 : W (Fin.cons 0 0) =
      cweDerivative (C : Set (Fin n → ZMod 2)) (n - 1) (Nat.sub_le n 1) (fun _ ↦ 0) := by
    dsimp only [W]
    refine congrArg (cweDerivative (C : Set (Fin n → ZMod 2)) (n - 1) (Nat.sub_le n 1)) ?_
    ext i
    dsimp only [Function.comp_apply]
    generalize Fin.cast hcast i = j
    fin_cases j
    rfl
  have hW1 : W (Fin.cons 1 0) =
      cweDerivative (C : Set (Fin n → ZMod 2)) (n - 1) (Nat.sub_le n 1) (fun _ ↦ 1) := by
    dsimp only [W]
    refine congrArg (cweDerivative (C : Set (Fin n → ZMod 2)) (n - 1) (Nat.sub_le n 1)) ?_
    ext i
    dsimp only [Function.comp_apply]
    generalize Fin.cast hcast i = j
    fin_cases j
    rfl
  rw [hW0, hW1] at hfirst
  calc
    cweDerivative (C : Set (Fin n → ZMod 2)) (n - 1) (Nat.sub_le n 1) (fun _ ↦ 1) =
        sqrtTwo * (sqrtTwo⁻¹ *
          (cweDerivative (C : Set (Fin n → ZMod 2)) (n - 1) (Nat.sub_le n 1) (fun _ ↦ 0) +
            cweDerivative (C : Set (Fin n → ZMod 2)) (n - 1) (Nat.sub_le n 1) (fun _ ↦ 1))) -
          cweDerivative (C : Set (Fin n → ZMod 2)) (n - 1) (Nat.sub_le n 1) (fun _ ↦ 0) := by
      rw [← mul_assoc, mul_inv_cancel₀ sqrtTwo_ne_zero, one_mul, add_sub_cancel_left]
    _ = sqrtTwo * cweDerivative (C : Set (Fin n → ZMod 2)) (n - 1) (Nat.sub_le n 1) (fun _ ↦ 0) -
          cweDerivative (C : Set (Fin n → ZMod 2)) (n - 1) (Nat.sub_le n 1) (fun _ ↦ 0) := by
      rw [← hfirst]
    _ = rho * cweDerivative (C : Set (Fin n → ZMod 2)) (n - 1) (Nat.sub_le n 1) (fun _ ↦ 0) := by
      rw [rho_eq_sqrtTwo_sub_one]; ring

private lemma suffixWeightCount_sub_one_zero_eq_coordWeightDistribution {n : ℕ}
    (C : Set (Fin n → ZMod 2)) (hn : 1 ≤ n) (k : ℕ) :
    suffixWeightCount C (Nat.sub_le n 1) (fun _ ↦ 0) k =
      coordWeightDistribution C ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ k 0 := by
  have hnorm0 : hammingNorm (fun _ : Fin (n - (n - 1)) ↦ (0 : ZMod 2)) = 0 := hammingNorm_zero
  let t_last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hconcat_id (v : Fin n → ZMod 2) (hvt : v t_last = 0) :
      wordConcat (Nat.sub_le n 1) (fun i : Fin (n - 1) ↦ v ⟨i.1, by omega⟩) (fun _ ↦ 0) = v := by
    ext j
    by_cases hj : j.1 < n - 1
    · rw [wordConcat_apply_lt (Nat.sub_le n 1) _ _ j hj]
    · have hjeq : j = t_last := by ext; dsimp [t_last]; omega
      rw [hjeq, wordConcat_apply_ge (Nat.sub_le n 1) _ _ t_last le_rfl, hvt]
  rw [suffixWeightCount_def, coordWeightDistribution_def]
  apply Nat.card_congr
  refine
    { toFun := fun u ↦ ⟨wordConcat (Nat.sub_le n 1) u.1 (fun _ ↦ 0), ?_⟩
      invFun := fun v ↦ ⟨fun i : Fin (n - 1) ↦ v.1 ⟨i.1, by omega⟩, ?_⟩
      left_inv := fun u ↦ ?_
      right_inv := fun v ↦ ?_ }
  · refine ⟨u.2.1, ?_, ?_⟩
    · rw [hammingNorm_wordConcat, u.2.2, hnorm0, add_zero]
    · rw [wordConcat_apply_ge (Nat.sub_le n 1) u.1 (fun _ ↦ 0) t_last le_rfl]
  · have hconcat := hconcat_id v.1 v.2.2.2
    refine ⟨?_, ?_⟩
    · change wordConcat (Nat.sub_le n 1) _ (fun _ ↦ 0) ∈ C
      rw [hconcat]
      exact v.2.1
    · have hnorm := hammingNorm_wordConcat (Nat.sub_le n 1)
        (fun i : Fin (n - 1) ↦ v.1 ⟨i.1, by omega⟩) (fun _ ↦ 0)
      rw [hconcat, hnorm0, add_zero] at hnorm
      exact hnorm.symm.trans v.2.2.1
  · apply Subtype.ext
    funext i
    exact wordConcat_apply_lt (Nat.sub_le n 1) u.1 (fun _ ↦ 0) ⟨i.1, by omega⟩ i.2
  · apply Subtype.ext
    exact hconcat_id v.1 v.2.2.2

private lemma suffixWeightCount_sub_one_one_eq_coordWeightDistribution {n : ℕ}
    (C : Set (Fin n → ZMod 2)) (hn : 1 ≤ n) (b : ℕ) :
    suffixWeightCount C (Nat.sub_le n 1) (fun _ ↦ 1) b =
      coordWeightDistribution C ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (b + 1) 1 := by
  have hnorm1 : hammingNorm (fun _ : Fin (n - (n - 1)) ↦ (1 : ZMod 2)) = 1 := by
    rw [← TauCeti.sum_val_eq_hammingNorm]
    simp only [show (1 : ZMod 2).val = 1 from rfl, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  let t_last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hconcat_id (v : Fin n → ZMod 2) (hvt : v t_last = 1) :
      wordConcat (Nat.sub_le n 1) (fun i : Fin (n - 1) ↦ v ⟨i.1, by omega⟩) (fun _ ↦ 1) = v := by
    ext j
    by_cases hj : j.1 < n - 1
    · rw [wordConcat_apply_lt (Nat.sub_le n 1) _ _ j hj]
    · have hjeq : j = t_last := by ext; dsimp [t_last]; omega
      rw [hjeq, wordConcat_apply_ge (Nat.sub_le n 1) _ _ t_last le_rfl, hvt]
  rw [suffixWeightCount_def, coordWeightDistribution_def]
  apply Nat.card_congr
  refine
    { toFun := fun u ↦ ⟨wordConcat (Nat.sub_le n 1) u.1 (fun _ ↦ 1), ?_⟩
      invFun := fun v ↦ ⟨fun i : Fin (n - 1) ↦ v.1 ⟨i.1, by omega⟩, ?_⟩
      left_inv := fun u ↦ ?_
      right_inv := fun v ↦ ?_ }
  · refine ⟨u.2.1, ?_, ?_⟩
    · rw [hammingNorm_wordConcat, u.2.2, hnorm1]
    · rw [wordConcat_apply_ge (Nat.sub_le n 1) u.1 (fun _ ↦ 1) t_last le_rfl]
  · have hconcat := hconcat_id v.1 v.2.2.2
    refine ⟨?_, ?_⟩
    · change wordConcat (Nat.sub_le n 1) _ (fun _ ↦ 1) ∈ C
      rw [hconcat]
      exact v.2.1
    · have hnorm := hammingNorm_wordConcat (Nat.sub_le n 1)
        (fun i : Fin (n - 1) ↦ v.1 ⟨i.1, by omega⟩) (fun _ ↦ 1)
      rw [hconcat, hnorm1, v.2.2.1] at hnorm
      omega
  · apply Subtype.ext
    funext i
    exact wordConcat_apply_lt (Nat.sub_le n 1) u.1 (fun _ ↦ 1) ⟨i.1, by omega⟩ i.2
  · apply Subtype.ext
    exact hconcat_id v.1 v.2.2.2

private lemma cweDerivative_sub_one_zero_eq_sum_coordWeightDistribution {n : ℕ}
    (C : Set (Fin n → ZMod 2)) (hn : 1 ≤ n) :
    cweDerivative C (n - 1) (Nat.sub_le n 1) (fun _ ↦ 0) =
      ∑ k ∈ Finset.range (n + 1),
        (coordWeightDistribution C ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ k 0 : QSqrt2) * rho ^ k := by
  let t_last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  rw [cweDerivative_eq_sum_suffixWeightCount]
  have hlen : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hlen, Finset.sum_range_succ]
  have hlast : coordWeightDistribution C t_last n 0 = 0 := by
    rw [coordWeightDistribution_def, Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨v, _, hwt, hvt⟩ ↦ ?_⟩
    have hsum := TauCeti.sum_val_eq_hammingNorm v
    rw [hwt] at hsum
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), (v i).val ≤ 1 := by
      intro i _; generalize v i = a; fin_cases a <;> decide
    have hsum1 : ∑ i : Fin n, (1 : ℕ) = n := by simp
    have hall := (Finset.sum_eq_sum_iff_of_le hle).mp (hsum.trans hsum1.symm) t_last
      (Finset.mem_univ _)
    rw [hvt] at hall
    exact Nat.zero_ne_one hall
  rw [hlast, Nat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [suffixWeightCount_sub_one_zero_eq_coordWeightDistribution C hn k]

private lemma cweDerivative_sub_one_one_eq_sum_coordWeightDistribution {n : ℕ}
    (C : Set (Fin n → ZMod 2)) (hn : 1 ≤ n) :
    cweDerivative C (n - 1) (Nat.sub_le n 1) (fun _ ↦ 1) =
      ∑ k ∈ Finset.range (n + 1),
        (coordWeightDistribution C ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ k 1 : QSqrt2) *
          rho ^ ((k : ℤ) - 1) := by
  let t_last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  rw [cweDerivative_eq_sum_suffixWeightCount]
  have hlen : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hlen, Finset.sum_range_succ' _ n]
  simp only [coordWeightDistribution_zero_one, Nat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [suffixWeightCount_sub_one_one_eq_coordWeightDistribution C hn b]
  congr 1
  push_cast
  rw [add_sub_cancel_right, zpow_natCast]

private lemma cweDerivative_congr_zero {n t₁ t₂ : ℕ} (C : Set (Fin n → ZMod 2))
    (ht₁ : t₁ ≤ n) (ht₂ : t₂ ≤ n) (h : t₁ = t₂) :
    cweDerivative C t₁ ht₁ 0 = cweDerivative C t₂ ht₂ 0 := by
  subst h
  rfl

private lemma cweDerivativeTop_eq_one_add_rho_sq_mul_sub_one_zero {n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) (hn : 1 ≤ n) :
    cweDerivativeTop (C : Set (Fin n → ZMod 2)) =
      (1 + rho ^ 2) *
        cweDerivative (C : Set (Fin n → ZMod 2)) (n - 1) (Nat.sub_le n 1) (fun _ ↦ 0) := by
  have htop :
      cweDerivativeTop (C : Set (Fin n → ZMod 2)) =
        cweDerivative (C : Set (Fin n → ZMod 2)) ((n - 1) + 1) (by omega) 0 :=
    cweDerivative_congr_zero (C : Set (Fin n → ZMod 2)) le_rfl (by omega)
      (Nat.sub_add_cancel hn).symm
  rw [htop, cweDerivative_succ_apply]
  have hp0 : prependBit (by omega : (n - 1) + 1 ≤ n) 0 0 = (fun _ ↦ 0) := by
    ext i
    have hi : i.1 = 0 := by omega
    exact prependBit_apply_zero _ 0 0 i hi
  have hp1 : prependBit (by omega : (n - 1) + 1 ≤ n) 1 0 = (fun _ ↦ 1) := by
    ext i
    have hi : i.1 = 0 := by omega
    exact prependBit_apply_zero _ 1 0 i hi
  rw [hp0, hp1, cweDerivative_sub_one_one_eq_rho_mul_zero hC hn]
  ring

private def permuteWordEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) where
  toFun v := v ∘ σ.symm
  invFun v := v ∘ σ
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp

@[simp]
private lemma permuteWordEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → ZMod 2) :
    permuteWordEquiv σ v = v ∘ σ.symm := rfl

private def permuteCode {n : ℕ} (σ : Equiv.Perm (Fin n))
    (C : LinearCode (ZMod 2) (Fin n)) : LinearCode (ZMod 2) (Fin n) :=
  C.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))

private lemma mem_permuteCode_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (C : LinearCode (ZMod 2) (Fin n)) (v : Fin n → ZMod 2) :
    v ∈ permuteCode σ C ↔ (v ∘ σ.symm) ∈ C := by
  rw [permuteCode, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hcomp : ((LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ :
        (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) x) ∘ σ.symm = x := by
      ext i
      simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    rwa [hcomp]
  · intro hv
    refine ⟨v ∘ σ.symm, hv, ?_⟩
    ext i
    simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]

private lemma isSelfDual_permuteCode {n : ℕ} (σ : Equiv.Perm (Fin n))
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) :
    (permuteCode σ C).IsSelfDual := by
  have horth : (permuteCode σ C).IsSelfOrthogonal := by
    rw [Submodule.isSelfOrthogonal_iff]
    intro x hx y hy
    rw [mem_permuteCode_iff] at hx hy
    have hdot : (x ∘ σ.symm) ⬝ᵥ (y ∘ σ.symm) = x ⬝ᵥ y := by
      simp only [dotProduct, Function.comp_apply]
      exact σ.symm.sum_comp (fun i ↦ x i * y i)
    rw [← hdot]
    exact Submodule.isSelfOrthogonal_iff.mp hC.isSelfOrthogonal _ hx _ hy
  have hdim : 2 * finrank (ZMod 2) (permuteCode σ C) = Fintype.card (Fin n) := by
    rw [permuteCode,
      LinearEquiv.finrank_map_eq (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ) C]
    exact hC.two_mul_finrank_eq_card
  exact Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq.mpr ⟨horth, hdim⟩

private lemma coordWeightDistribution_permuteCode {n : ℕ} (σ : Equiv.Perm (Fin n))
    (C : LinearCode (ZMod 2) (Fin n)) (t : Fin n) (k : ℕ) (δ : ZMod 2) :
    coordWeightDistribution (permuteCode σ C : Set (Fin n → ZMod 2)) t k δ =
      coordWeightDistribution (C : Set (Fin n → ZMod 2)) (σ t) k δ := by
  rw [coordWeightDistribution_def, coordWeightDistribution_def]
  apply Nat.card_congr
  refine (permuteWordEquiv σ).subtypeEquiv fun v ↦ ?_
  rw [permuteWordEquiv_apply]
  have hmem : v ∈ (permuteCode σ C : Set (Fin n → ZMod 2)) ↔ (v ∘ σ.symm) ∈ C :=
    mem_permuteCode_iff σ C v
  have hwt : hammingNorm (v ∘ σ.symm) = hammingNorm v := by
    rw [← TauCeti.sum_val_eq_hammingNorm, ← TauCeti.sum_val_eq_hammingNorm]
    exact σ.symm.sum_comp (fun i ↦ (v i).val)
  have hcoord : (v ∘ σ.symm) (σ t) = v t := by simp
  exact and_congr hmem (and_congr (by rw [hwt]) (by rw [hcoord]))

private lemma weightDistribution_permuteCode {n : ℕ} (σ : Equiv.Perm (Fin n))
    (C : LinearCode (ZMod 2) (Fin n)) (k : ℕ) :
    (permuteCode σ C : Set (Fin n → ZMod 2)).weightDistribution k =
      (C : Set (Fin n → ZMod 2)).weightDistribution k := by
  rw [Set.weightDistribution_def, Set.weightDistribution_def]
  apply Nat.card_congr
  refine (permuteWordEquiv σ).subtypeEquiv fun v ↦ ?_
  rw [permuteWordEquiv_apply]
  have hmem : v ∈ (permuteCode σ C : Set (Fin n → ZMod 2)) ↔ (v ∘ σ.symm) ∈ C :=
    mem_permuteCode_iff σ C v
  have hwt : hammingNorm (v ∘ σ.symm) = hammingNorm v := by
    rw [← TauCeti.sum_val_eq_hammingNorm, ← TauCeti.sum_val_eq_hammingNorm]
    exact σ.symm.sum_comp (fun i ↦ (v i).val)
  exact and_congr hmem (by rw [hwt])

private lemma cweDerivativeTop_permuteCode {n : ℕ} (σ : Equiv.Perm (Fin n))
    (C : LinearCode (ZMod 2) (Fin n)) :
    cweDerivativeTop (permuteCode σ C : Set (Fin n → ZMod 2)) =
      cweDerivativeTop (C : Set (Fin n → ZMod 2)) := by
  rw [cweDerivativeTop_eq_sum_weightDistribution, cweDerivativeTop_eq_sum_weightDistribution]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [weightDistribution_permuteCode]

/-- **First equality of the Balance Principle**:
for any binary self-dual code $C$ of length $n$ and any coordinate position $t$,
$\sum_{k=0}^n A_{k, 1} \rho^{k-1} = \sum_{k=0}^n A_{k, 0} \rho^{k+1}$. -/
theorem balance_principle_one_eq_zero {n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) (t : Fin n) :
    ∑ k ∈ Finset.range (n + 1),
        (coordWeightDistribution (C : Set (Fin n → ZMod 2)) t k 1 : QSqrt2) *
          rho ^ ((k : ℤ) - 1) =
      ∑ k ∈ Finset.range (n + 1),
        (coordWeightDistribution (C : Set (Fin n → ZMod 2)) t k 0 : QSqrt2) *
          rho ^ (k + 1) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos t)
  let t_last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap t t_last
  let C' := permuteCode σ C
  have hC' : C'.IsSelfDual := isSelfDual_permuteCode σ hC
  have h1 := cweDerivative_sub_one_one_eq_rho_mul_zero hC' hn
  rw [cweDerivative_sub_one_one_eq_sum_coordWeightDistribution (C' : Set _) hn,
    cweDerivative_sub_one_zero_eq_sum_coordWeightDistribution (C' : Set _) hn,
    Finset.mul_sum] at h1
  have hswap : σ t_last = t := Equiv.swap_apply_right t t_last
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (h1.trans (Finset.sum_congr rfl fun k _ ↦ ?_))
  · dsimp only [C']
    rw [coordWeightDistribution_permuteCode σ C t_last k 1, hswap]
  · dsimp only [C']
    rw [coordWeightDistribution_permuteCode σ C t_last k 0, hswap, pow_succ]
    ring

/-- **Second equality of the Balance Principle**:
for any binary self-dual code $C$ of length $n$ and any coordinate position $t$,
$\sum_{k=0}^n A_{k, 1} \rho^{k-1} = \frac{1 + \rho}{4} W_{<n>}$. -/
theorem balance_principle_one_eq_cweDerivativeTop {n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) (t : Fin n) :
    ∑ k ∈ Finset.range (n + 1),
        (coordWeightDistribution (C : Set (Fin n → ZMod 2)) t k 1 : QSqrt2) *
          rho ^ ((k : ℤ) - 1) =
      ((1 + rho) / 4) * cweDerivativeTop (C : Set (Fin n → ZMod 2)) := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos t)
  let t_last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap t t_last
  let C' := permuteCode σ C
  have hC' : C'.IsSelfDual := isSelfDual_permuteCode σ hC
  have hswap : σ t_last = t := Equiv.swap_apply_right t t_last
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          (coordWeightDistribution (C : Set (Fin n → ZMod 2)) t k 1 : QSqrt2) *
            rho ^ ((k : ℤ) - 1) =
        cweDerivative (C' : Set (Fin n → ZMod 2)) (n - 1) (Nat.sub_le n 1) (fun _ ↦ 1) := by
    rw [cweDerivative_sub_one_one_eq_sum_coordWeightDistribution (C' : Set _) hn]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [C']
    rw [coordWeightDistribution_permuteCode σ C t_last k 1, hswap]
  rw [hsum, cweDerivative_sub_one_one_eq_rho_mul_zero hC' hn, ← cweDerivativeTop_permuteCode σ C,
    cweDerivativeTop_eq_one_add_rho_sq_mul_sub_one_zero hC' hn, ← mul_assoc,
    ← rho_div_one_add_rho_sq, div_mul_cancel₀ _ one_add_rho_sq_ne_zero]

/-- Expanded weight-distribution form of the second equality of the Balance Principle:
$\sum_{k=0}^n A_{k, 1} \rho^{k-1} = \frac{1 + \rho}{4} \sum_{k=0}^n A_k \rho^k$. -/
theorem balance_principle_one_eq_sum_weightDistribution {n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) (t : Fin n) :
    ∑ k ∈ Finset.range (n + 1),
        (coordWeightDistribution (C : Set (Fin n → ZMod 2)) t k 1 : QSqrt2) *
          rho ^ ((k : ℤ) - 1) =
      ((1 + rho) / 4) *
        ∑ k ∈ Finset.range (n + 1),
          ((C : Set (Fin n → ZMod 2)).weightDistribution k : QSqrt2) * rho ^ k := by
  rw [balance_principle_one_eq_cweDerivativeTop hC t,
    cweDerivativeTop_eq_sum_weightDistribution]

/-- **Coordinate independence of the Balance Principle**:
for any binary self-dual code $C$ of length $n$, the quantity
$\sum_{k=0}^n A_{k, 1} \rho^{k-1}$ does not depend on the choice of coordinate position
$t \in \{0, \ldots, n - 1\}$. -/
theorem balance_principle_independent_of_coord {n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C.IsSelfDual) (t₁ t₂ : Fin n) :
    ∑ k ∈ Finset.range (n + 1),
        (coordWeightDistribution (C : Set (Fin n → ZMod 2)) t₁ k 1 : QSqrt2) *
          rho ^ ((k : ℤ) - 1) =
      ∑ k ∈ Finset.range (n + 1),
        (coordWeightDistribution (C : Set (Fin n → ZMod 2)) t₂ k 1 : QSqrt2) *
          rho ^ ((k : ℤ) - 1) := by
  rw [balance_principle_one_eq_cweDerivativeTop hC t₁,
    balance_principle_one_eq_cweDerivativeTop hC t₂]

end Papers.arxiv_2207_00886
