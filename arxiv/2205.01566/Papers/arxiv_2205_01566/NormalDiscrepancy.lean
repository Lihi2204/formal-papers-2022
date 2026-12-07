module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Hofer, Gerhard Larcher, "The exact
   order of discrepancy for Levin's normal number in base 2", arXiv:2205.01566v3,
   https://arxiv.org/abs/2205.01566v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.RadixExpansion
public import PaperLib.NumberTheory.Discrepancy.Sequence
public import PaperLib.NumberTheory.NormalNumber.Basic

import PaperLib.NumberTheory.Equidistribution.Discrepancy

/-!
# Normality in Base 2, Sequence Discrepancy, and Elementary Lower Bounds

This module formalizes Section 1 of Hofer and Larcher (`arXiv:2205.01566`), establishing the
foundational theory of normality in base $2$, dyadic block evaluations, $0$-indexed half-open
interval discrepancy $D_N$ on $[0, 1)$, quantitative equivalences between block-interval frequency
errors and discrepancy, bridges to multidimensional geometric discrepancy and equidistribution
modulo $1$, and the direct elementary $\Omega((\log N) / N)$ discrepancy lower bound for every
orbit $(\{2^n \alpha\})_{n \ge 0}$.

## Main declarations

* `Papers.«arxiv-2205.01566».blockNat`, `Papers.«arxiv-2205.01566».blockNatEquiv`,
  `Papers.«arxiv-2205.01566».blockValue`, `Papers.«arxiv-2205.01566».BlockLt`,
  `Papers.«arxiv-2205.01566».BlockLe`, `Papers.«arxiv-2205.01566».digitBlock`:
  big-endian integer and dyadic evaluations of binary blocks in $\{0, 1\}^k$, lexicographic-dyadic
  block orderings, and length-$k$ greedy base-$2$ digit blocks.
* `Papers.«arxiv-2205.01566».ofDigits_mem_dyadic_iff`,
  `Papers.«arxiv-2205.01566».ofDigits_lt_dyadic_iff`,
  `Papers.«arxiv-2205.01566».digitBlock_eq_iff_fract_mem_Ico`,
  `Papers.«arxiv-2205.01566».blockLe_and_blockLt_digitBlock_iff`:
  dyadic cell characterizations of proper binary expansions and fractional parts $\{2^n \alpha\}$.
* `Papers.«arxiv-2205.01566».IsNormalBase2`,
  `Papers.«arxiv-2205.01566».IsUniformlyDistributedIco`,
  `Papers.«arxiv-2205.01566».seqDiscrepancy`:
  base-$2$ normality on $[0, 1)$, uniform distribution on $[0, 1)$, and $0$-indexed discrepancy
  $D_N$, together with canonical bridges `isNormalInBase_two_imp_isNormalBase2`,
  `seqDiscrepancy_eq_linfExtremeDiscrepancy_div`,
  `seqDiscrepancy_shift_succ_eq_seqExtremeDiscrepancy`,
  `seqDiscrepancy_le_two_mul_seqStarDiscrepancy`, and `isUniformlyDistributedIco_fract_iff`.
* `Papers.«arxiv-2205.01566».isNormalBase2_iff_block_interval`,
  `Papers.«arxiv-2205.01566».isUniformlyDistributedIco_iff_tendsto_seqDiscrepancy`,
  `Papers.«arxiv-2205.01566».isNormalBase2_iff_isUniformlyDistributedIco`,
  `Papers.«arxiv-2205.01566».isNormalBase2_iff_tendsto_seqDiscrepancy`,
  `Papers.«arxiv-2205.01566».abs_block_freq_sub_le_seqDiscrepancy`,
  `Papers.«arxiv-2205.01566».abs_Ico_freq_sub_le_of_block_bound`,
  `Papers.«arxiv-2205.01566».seqDiscrepancy_le_of_block_bound`:
  qualitative and quantitative equivalences between base-$2$ normality and discrepancy of
  $(\{2^n \alpha\})_{n \ge 0}$.
* `Papers.«arxiv-2205.01566».frequently_log_div_le_seqDiscrepancy_fract_two_pow`,
  `Papers.«arxiv-2205.01566».exists_pos_forall_frequently_log_div_le_seqDiscrepancy_fract_two_pow`:
  direct elementary lower bound $D_N(\{2^n \alpha\}) \ge (16 \log 2)^{-1} (\log N) / N$ for
  infinitely many $N$.

## Source correspondence

* Hofer and Larcher (`arXiv:2205.01566`), Section 1 (`\label{sect_a}`, lines 69–150):
  - Binary block evaluations, orderings, and dyadic interval conjugacy (lines 71–79, 89):
    `blockNat`, `blockNatEquiv`, `blockValue`, `BlockLt`, `BlockLe`, `digitBlock`,
    `ofDigits_mem_dyadic_iff`, `ofDigits_lt_dyadic_iff`, `digitBlock_eq_iff_fract_mem_Ico`,
    `blockLe_and_blockLt_digitBlock_iff`.
  - Block-interval characterization of base-$2$ normality (`\label{equ_a}`, lines 71–79):
    `IsNormalBase2`, `isNormalInBase_two_imp_isNormalBase2`, `isNormalBase2_iff_block_interval`.
  - Uniform distribution in $[0, 1)$ and discrepancy $D_N$ (lines 80–96):
    `IsUniformlyDistributedIco`, `seqDiscrepancy`,
    `isUniformlyDistributedIco_iff_tendsto_seqDiscrepancy`,
    `isNormalBase2_iff_isUniformlyDistributedIco`, `isNormalBase2_iff_tendsto_seqDiscrepancy`,
    `abs_block_freq_sub_le_seqDiscrepancy`.
  - Converse bound from dyadic block-interval errors (`\label{equ_b}`, lines 97–122):
    `abs_Ico_freq_sub_le_of_block_bound`, `seqDiscrepancy_le_of_block_bound`.
  - Direct elementary logarithmic lower bound (lines 124–143):
    `frequently_log_div_le_seqDiscrepancy_fract_two_pow`,
    `exists_pos_forall_frequently_log_div_le_seqDiscrepancy_fract_two_pow`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_01566

/-! ### 1. Binary blocks, dyadic evaluation, and proper-digit cell bridges -/

/-- Big-endian natural-number value $\sum_{j=0}^{k-1} a_j 2^{k - 1 - j}$ of a binary block
$a : \mathrm{Fin}\,k \to \mathrm{Fin}\,2$, abbreviating `Fin.radixBlockToNat`. -/
abbrev blockNat {k : ℕ} (a : Fin k → Fin 2) : ℕ :=
  Fin.radixBlockToNat a

/-- Definitional expansion of `blockNat`. -/
theorem blockNat_def {k : ℕ} (a : Fin k → Fin 2) :
    blockNat a = ∑ j : Fin k, (a j : ℕ) * 2 ^ (k - 1 - j.val) :=
  Fin.radixBlockToNat_def a

theorem blockNat_zero (a : Fin 0 → Fin 2) : blockNat a = 0 :=
  Fin.radixBlockToNat_zero a

/-- The big-endian integer value of any binary block of length $k$ is strictly less than $2^k$. -/
theorem blockNat_lt {k : ℕ} (a : Fin k → Fin 2) : blockNat a < 2 ^ k :=
  Fin.radixBlockToNat_lt a

/-- Canonical equivalence between binary blocks of length $k$ and $\mathrm{Fin}\,(2^k)$ given by
big-endian binary evaluation, abbreviating `Fin.radixBlockEquiv 2 k`. -/
abbrev blockNatEquiv (k : ℕ) : (Fin k → Fin 2) ≃ Fin (2 ^ k) :=
  Fin.radixBlockEquiv 2 k

@[simp, grind =]
theorem blockNatEquiv_apply (k : ℕ) (a : Fin k → Fin 2) :
    blockNatEquiv k a = ⟨blockNat a, blockNat_lt a⟩ :=
  Fin.radixBlockEquiv_apply 2 k a

@[simp, grind =]
theorem blockNatEquiv_symm_apply (k : ℕ) (m : Fin (2 ^ k)) (j : Fin k) :
    (blockNatEquiv k).symm m j =
      ⟨(m.val / 2 ^ (k - 1 - j.val)) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ :=
  rfl

@[simp, grind =]
theorem blockNat_blockNatEquiv_symm (k : ℕ) (m : Fin (2 ^ k)) :
    blockNat ((blockNatEquiv k).symm m) = m.val :=
  congrArg Fin.val ((Fin.radixBlockEquiv 2 k).apply_symm_apply m)

/-- Dyadic rational value $0.a_1 \dots a_k = \sum_{j=0}^{k-1} a_j / 2^{j+1}$ of a binary block
$a : \mathrm{Fin}\,k \to \mathrm{Fin}\,2$. -/
noncomputable def blockValue {k : ℕ} (a : Fin k → Fin 2) : ℝ :=
  ∑ j : Fin k, ((a j : ℕ) : ℝ) / (2 : ℝ) ^ (j.val + 1)

/-- Definitional expansion of `blockValue`. -/
theorem blockValue_def {k : ℕ} (a : Fin k → Fin 2) :
    blockValue a = ∑ j : Fin k, ((a j : ℕ) : ℝ) / (2 : ℝ) ^ (j.val + 1) :=
  rfl

/-- Expresses `blockValue a` as the dyadic fraction `blockNat a / 2 ^ k`. -/
theorem blockValue_eq_blockNat_div {k : ℕ} (a : Fin k → Fin 2) :
    blockValue a = (blockNat a : ℝ) / (2 : ℝ) ^ k := by
  rw [blockValue_def, blockNat_def, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow_eq : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1 - j.val) * (2 : ℝ) ^ (j.val + 1) := by
    rw [← pow_add]; congr 1; omega
  have hpow_ne : (2 : ℝ) ^ (k - 1 - j.val) ≠ 0 := by positivity
  rw [hpow_eq]
  push_cast
  rw [mul_comm ((2 : ℝ) ^ (k - 1 - j.val)), mul_div_mul_right _ _ hpow_ne]

/-- The dyadic value `blockValue a` is nonnegative. -/
theorem blockValue_nonneg {k : ℕ} (a : Fin k → Fin 2) : 0 ≤ blockValue a := by
  rw [blockValue_eq_blockNat_div]; positivity

/-- The dyadic value `blockValue a` is strictly less than $1$. -/
theorem blockValue_lt_one {k : ℕ} (a : Fin k → Fin 2) : blockValue a < 1 := by
  rw [blockValue_eq_blockNat_div, div_lt_one (by positivity)]
  exact_mod_cast blockNat_lt a

/-- Strict ordering $a \prec b$ on binary blocks of length $k$, defined by
`blockValue a < blockValue b`. -/
def BlockLt {k : ℕ} (a b : Fin k → Fin 2) : Prop :=
  blockValue a < blockValue b

/-- Definitional expansion of `BlockLt`. -/
theorem blockLt_def {k : ℕ} (a b : Fin k → Fin 2) :
    BlockLt a b = (blockValue a < blockValue b) :=
  rfl

@[simp, grind =]
theorem blockLt_iff {k : ℕ} {a b : Fin k → Fin 2} :
    BlockLt a b ↔ blockValue a < blockValue b :=
  Iff.rfl

/-- Weak ordering $a \preceq b$ on binary blocks of length $k$, defined by
`blockValue a ≤ blockValue b`. -/
def BlockLe {k : ℕ} (a b : Fin k → Fin 2) : Prop :=
  blockValue a ≤ blockValue b

/-- Definitional expansion of `BlockLe`. -/
theorem blockLe_def {k : ℕ} (a b : Fin k → Fin 2) :
    BlockLe a b = (blockValue a ≤ blockValue b) :=
  rfl

@[simp, grind =]
theorem blockLe_iff {k : ℕ} {a b : Fin k → Fin 2} :
    BlockLe a b ↔ blockValue a ≤ blockValue b :=
  Iff.rfl

/-- `BlockLt a b` holds if and only if `blockNat a < blockNat b`. -/
theorem blockLt_iff_blockNat_lt {k : ℕ} {a b : Fin k → Fin 2} :
    BlockLt a b ↔ blockNat a < blockNat b := by
  rw [blockLt_iff, blockValue_eq_blockNat_div, blockValue_eq_blockNat_div,
    div_lt_div_iff_of_pos_right (by positivity)]
  exact Nat.cast_lt

/-- `BlockLe a b` holds if and only if `blockNat a ≤ blockNat b`. -/
theorem blockLe_iff_blockNat_le {k : ℕ} {a b : Fin k → Fin 2} :
    BlockLe a b ↔ blockNat a ≤ blockNat b := by
  rw [blockLe_iff, blockValue_eq_blockNat_div, blockValue_eq_blockNat_div,
    div_le_div_iff_of_pos_right (by positivity)]
  exact Nat.cast_le

/-- Computable decidability of `BlockLt`. -/
scoped instance instDecidableBlockLt {k : ℕ} (a b : Fin k → Fin 2) :
    Decidable (BlockLt a b) :=
  decidable_of_iff (blockNat a < blockNat b) blockLt_iff_blockNat_lt.symm

/-- Computable decidability of `BlockLe`. -/
scoped instance instDecidableBlockLe {k : ℕ} (a b : Fin k → Fin 2) :
    Decidable (BlockLe a b) :=
  decidable_of_iff (blockNat a ≤ blockNat b) blockLe_iff_blockNat_le.symm

/-- Length-$k$ block $(\alpha_{n+1}, \dots, \alpha_{n+k})$ of greedy base-$2$ digits of $\alpha$
starting at offset $n$. -/
noncomputable def digitBlock (α : ℝ) (n k : ℕ) : Fin k → Fin 2 :=
  fun j ↦ Real.digits α 2 (n + j.val)

/-- Definitional expansion of `digitBlock`. -/
theorem digitBlock_def (α : ℝ) (n k : ℕ) :
    digitBlock α n k = fun j ↦ Real.digits α 2 (n + j.val) :=
  rfl

@[simp, grind =]
theorem digitBlock_apply (α : ℝ) (n k : ℕ) (j : Fin k) :
    digitBlock α n k j = Real.digits α 2 (n + j.val) :=
  rfl

private lemma ofDigits_mem_prefix_dyadic {a : ℕ → Fin 2} (ha : Real.IsProperDigits a) (i : ℕ) :
    let S : ℕ := ∑ j ∈ Finset.range i, (a j : ℕ) * 2 ^ (i - 1 - j)
    Real.ofDigits a ∈ Set.Ico ((S : ℝ) / (2 : ℝ) ^ i) (((S : ℝ) + 1) / (2 : ℝ) ^ i) := by
  intro S
  have hshift : Real.ofDigits (fun j ↦ a (j + i)) ∈ Set.Ico (0 : ℝ) 1 :=
    (Real.isProperDigits_shift_iff.mpr ha).ofDigits_mem_Ico (by omega)
  have hmul := Real.mul_pow_ofDigits_eq a i
  push_cast at hmul
  have hS : (S : ℝ) = ∑ j ∈ Finset.range i, ((a j : ℕ) : ℝ) * (2 : ℝ) ^ (i - 1 - j) := by
    dsimp [S]; push_cast; rfl
  rw [← hS] at hmul
  have hpow : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  refine ⟨(div_le_iff₀ hpow).mpr ?_, (lt_div_iff₀ hpow).mpr ?_⟩ <;> linarith [hshift.1, hshift.2]

/-- For a proper binary digit sequence $a : \mathbb{N} \to \mathrm{Fin}\,2$, `Real.ofDigits a` lies
in the dyadic cell $[c / 2^i, (c + 1) / 2^i)$ if and only if the big-endian integer value of its
first $i$ digits equals $c$. -/
theorem ofDigits_mem_dyadic_iff {a : ℕ → Fin 2} (ha : Real.IsProperDigits a) (i c : ℕ) :
    Real.ofDigits a ∈ Set.Ico ((c : ℝ) / (2 : ℝ) ^ i) (((c : ℝ) + 1) / (2 : ℝ) ^ i) ↔
      ∑ j ∈ Finset.range i, (a j : ℕ) * 2 ^ (i - 1 - j) = c := by
  have hmem := ofDigits_mem_prefix_dyadic ha i
  set S : ℕ := ∑ j ∈ Finset.range i, (a j : ℕ) * 2 ^ (i - 1 - j)
  refine ⟨fun hc ↦ ?_, fun hSc ↦ hSc ▸ hmem⟩
  have hpow : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have h1 : (S : ℝ) < (c : ℝ) + 1 :=
    (div_lt_div_iff_of_pos_right hpow).mp (hmem.1.trans_lt hc.2)
  have h2 : (c : ℝ) < (S : ℝ) + 1 :=
    (div_lt_div_iff_of_pos_right hpow).mp (hc.1.trans_lt hmem.2)
  have h1' : S < c + 1 := by exact_mod_cast h1
  have h2' : c < S + 1 := by exact_mod_cast h2
  omega

/-- For a proper binary digit sequence $a : \mathbb{N} \to \mathrm{Fin}\,2$,
`Real.ofDigits a < C / 2 ^ i` holds if and only if the big-endian integer value of its first $i$
digits is strictly less than $C$. -/
theorem ofDigits_lt_dyadic_iff {a : ℕ → Fin 2} (ha : Real.IsProperDigits a) (i C : ℕ) :
    Real.ofDigits a < (C : ℝ) / (2 : ℝ) ^ i ↔
      ∑ j ∈ Finset.range i, (a j : ℕ) * 2 ^ (i - 1 - j) < C := by
  have hmem := ofDigits_mem_prefix_dyadic ha i
  set S : ℕ := ∑ j ∈ Finset.range i, (a j : ℕ) * 2 ^ (i - 1 - j)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  refine ⟨fun hlt ↦ ?_, fun hSC ↦ hmem.2.trans_le ?_⟩
  · exact_mod_cast (div_lt_div_iff_of_pos_right hpow).mp (hmem.1.trans_lt hlt)
  · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hSC) hpow.le

private lemma sum_digits_fract_eq_blockNat {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (n k : ℕ) :
    (∑ j ∈ Finset.range k,
        (Real.digits (Int.fract ((2 : ℝ) ^ n * α)) 2 j : ℕ) * 2 ^ (k - 1 - j)) =
      blockNat (digitBlock α n k) := by
  rw [blockNat_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd := Real.digits_add (b := 2) (by omega) hα j.val n
  push_cast at hd
  rw [digitBlock_apply, Nat.add_comm n j.val, hd]

/-- For $\alpha \in [0, 1)$, the $k$-digit block starting at offset $n$ equals $a$ if and only if
$\{2^n \alpha\}$ lies in $[\mathrm{blockValue}(a), \mathrm{blockValue}(a) + 2^{-k})$. -/
theorem digitBlock_eq_iff_fract_mem_Ico {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (n k : ℕ)
    (a : Fin k → Fin 2) :
    digitBlock α n k = a ↔
      Int.fract ((2 : ℝ) ^ n * α) ∈ Set.Ico (blockValue a) (blockValue a + 1 / (2 : ℝ) ^ k) := by
  set x : ℝ := Int.fract ((2 : ℝ) ^ n * α)
  have hx : x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hprop : Real.IsProperDigits (Real.digits x 2) := Real.isProperDigits_digits (by omega) hx
  have hof : Real.ofDigits (Real.digits x 2) = x := Real.ofDigits_digits (by omega) hx
  have hcell := ofDigits_mem_dyadic_iff hprop k (blockNat a)
  have hhi : ((blockNat a : ℝ) + 1) / (2 : ℝ) ^ k = blockValue a + 1 / (2 : ℝ) ^ k := by
    rw [blockValue_eq_blockNat_div, add_div]
  rw [hof, sum_digits_fract_eq_blockNat hα n k, hhi, ← blockValue_eq_blockNat_div] at hcell
  exact ⟨fun h ↦ hcell.mpr (congrArg blockNat h),
    fun h ↦ (blockNatEquiv k).injective (Fin.ext (hcell.mp h))⟩

/-- For $\alpha \in [0, 1)$, the block inequality
$a \preceq (\alpha_{n+1}, \dots, \alpha_{n+k}) \prec b$ holds if and only if
$\{2^n \alpha\} \in [\mathrm{blockValue}(a), \mathrm{blockValue}(b))$. -/
theorem blockLe_and_blockLt_digitBlock_iff {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (n k : ℕ)
    (a b : Fin k → Fin 2) :
    (BlockLe a (digitBlock α n k) ∧ BlockLt (digitBlock α n k) b) ↔
      Int.fract ((2 : ℝ) ^ n * α) ∈ Set.Ico (blockValue a) (blockValue b) := by
  set x : ℝ := Int.fract ((2 : ℝ) ^ n * α)
  have hx : x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hprop : Real.IsProperDigits (Real.digits x 2) := Real.isProperDigits_digits (by omega) hx
  have hof : Real.ofDigits (Real.digits x 2) = x := Real.ofDigits_digits (by omega) hx
  have hlt (c : Fin k → Fin 2) : x < blockValue c ↔ blockNat (digitBlock α n k) < blockNat c := by
    have h := ofDigits_lt_dyadic_iff hprop k (blockNat c)
    rwa [hof, sum_digits_fract_eq_blockNat hα n k, ← blockValue_eq_blockNat_div] at h
  rw [Set.mem_Ico, blockLe_iff_blockNat_le, blockLt_iff_blockNat_lt, ← not_lt (a := x), hlt a,
    hlt b, not_lt]

/-! ### 2. Normality in base 2, uniform distribution in `[0, 1)`, and discrepancy `D_N` -/

/-- A real number $\alpha$ is normal in base $2$ if $\alpha \in [0, 1)$ and every binary block of
length $k \ge 1$ occurs in the greedy base-$2$ expansion of $\alpha$ with asymptotic frequency
$2^{-k}$. -/
def IsNormalBase2 (α : ℝ) : Prop :=
  α ∈ Set.Ico (0 : ℝ) 1 ∧
    ∀ k : ℕ, 1 ≤ k → ∀ a : Fin k → Fin 2,
      Filter.Tendsto
        (fun N : ℕ ↦
          (((Finset.range N).filter fun n ↦ digitBlock α n k = a).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds (1 / (2 : ℝ) ^ k))

/-- Definitional expansion of `IsNormalBase2`. -/
theorem isNormalBase2_def (α : ℝ) :
    IsNormalBase2 α =
      (α ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ k : ℕ, 1 ≤ k → ∀ a : Fin k → Fin 2,
          Filter.Tendsto
            (fun N : ℕ ↦
              (((Finset.range N).filter fun n ↦ digitBlock α n k = a).card : ℝ) / (N : ℝ))
            Filter.atTop (nhds (1 / (2 : ℝ) ^ k))) :=
  rfl

@[simp, grind =]
theorem isNormalBase2_iff {α : ℝ} :
    IsNormalBase2 α ↔
      α ∈ Set.Ico (0 : ℝ) 1 ∧
        ∀ k : ℕ, 1 ≤ k → ∀ a : Fin k → Fin 2,
          Filter.Tendsto
            (fun N : ℕ ↦
              (((Finset.range N).filter fun n ↦ digitBlock α n k = a).card : ℝ) / (N : ℝ))
            Filter.atTop (nhds (1 / (2 : ℝ) ^ k)) :=
  Iff.rfl

/-- Bridge from general base-$2$ normality `Real.IsNormalInBase 2 α` to `IsNormalBase2 α` on
$[0, 1)$. -/
theorem isNormalInBase_two_imp_isNormalBase2 {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    (h : Real.IsNormalInBase 2 α) : IsNormalBase2 α := by
  rw [isNormalBase2_iff]
  refine ⟨hα, fun k _ a ↦ ?_⟩
  have hwc := h.tendsto_wordCount_div a
  have hcongr :
      (fun N : ℕ ↦ (Real.wordCount 2 α a N : ℝ) / (N : ℝ)) =
        fun N : ℕ ↦
          (((Finset.range N).filter fun n ↦ digitBlock α n k = a).card : ℝ) / (N : ℝ) := by
    ext N
    rw [Real.wordCount_eq_card_digits, Int.fract_eq_self.mpr hα]
    congr 3
    refine Finset.filter_congr fun n _ ↦ ?_
    simp only [funext_iff, digitBlock_apply]
  rwa [hcongr] at hwc

/-- A $0$-indexed real sequence $x : \mathbb{N} \to \mathbb{R}$ is uniformly distributed in
$[0, 1)$ if for every $0 \le a < b \le 1$, the proportion of $n \in \{0, \dots, N - 1\}$ with
$a \le x_n < b$ tends to $b - a$. -/
def IsUniformlyDistributedIco (x : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
    Filter.Tendsto
      (fun N : ℕ ↦ (((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (b - a))

/-- Definitional expansion of `IsUniformlyDistributedIco`. -/
theorem isUniformlyDistributedIco_def (x : ℕ → ℝ) :
    IsUniformlyDistributedIco x =
      (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        Filter.Tendsto
          (fun N : ℕ ↦
            (((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds (b - a))) :=
  rfl

@[simp, grind =]
theorem isUniformlyDistributedIco_iff {x : ℕ → ℝ} :
    IsUniformlyDistributedIco x ↔
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        Filter.Tendsto
          (fun N : ℕ ↦
            (((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds (b - a)) :=
  Iff.rfl

/-- Normalized $0$-indexed extreme discrepancy
$D_N(x) = \sup_{0 \le a < b \le 1} |N^{-1} \#\{0 \le n < N : a \le x_n < b\} - (b - a)|$. -/
noncomputable def seqDiscrepancy (x : ℕ → ℝ) (N : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
    r = |(((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ) - (b - a)|}

/-- Definitional expansion of `seqDiscrepancy`. -/
theorem seqDiscrepancy_def (x : ℕ → ℝ) (N : ℕ) :
    seqDiscrepancy x N =
      sSup {r : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
        r = |(((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ) -
          (b - a)|} :=
  rfl

private lemma abs_div_card_filter_range_Ico_sub_le_one (x : ℕ → ℝ) (N : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    |(((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ) - (b - a)| ≤ 1 := by
  have hq0 : 0 ≤ (((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hq1 : (((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ) ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [div_le_one (Nat.cast_pos.mpr hN)]
      exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (by simp))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The set of interval frequency errors defining `seqDiscrepancy x N` is bounded above by $1$. -/
theorem bddAbove_seqDiscrepancy_set (x : ℕ → ℝ) (N : ℕ) :
    BddAbove {r : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      r = |(((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ) -
        (b - a)|} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨a, b, ha, hab, hb, rfl⟩
  exact abs_div_card_filter_range_Ico_sub_le_one x N ha hab hb

/-- Every half-open interval $[a, b) \subseteq [0, 1)$ with $a < b$ has empirical frequency error at
most `seqDiscrepancy x N`. -/
theorem abs_div_card_filter_Ico_sub_le_seqDiscrepancy (x : ℕ → ℝ) (N : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    |(((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ) - (b - a)| ≤
      seqDiscrepancy x N :=
  le_csSup (bddAbove_seqDiscrepancy_set x N) ⟨a, b, ha, hab, hb, rfl⟩

/-- Lower-bound introduction rule for `seqDiscrepancy`: any lower bound on the frequency error of a
nontrivial subinterval $[a, b) \subseteq [0, 1)$ is a lower bound on `seqDiscrepancy x N`. -/
theorem le_seqDiscrepancy_of_Ico {x : ℕ → ℝ} {N : ℕ} {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hc : c ≤ |(((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ) -
      (b - a)|) :
    c ≤ seqDiscrepancy x N :=
  hc.trans (abs_div_card_filter_Ico_sub_le_seqDiscrepancy x N a b ha hab hb)

/-- Nonnegativity of `seqDiscrepancy`. -/
theorem seqDiscrepancy_nonneg (x : ℕ → ℝ) (N : ℕ) : 0 ≤ seqDiscrepancy x N :=
  le_seqDiscrepancy_of_Ico (a := 0) (b := 1) le_rfl zero_lt_one le_rfl (abs_nonneg _)

/-- Unit upper bound `seqDiscrepancy x N ≤ 1`. -/
theorem seqDiscrepancy_le_one (x : ℕ → ℝ) (N : ℕ) : seqDiscrepancy x N ≤ 1 := by
  rw [seqDiscrepancy_def]
  refine csSup_le ⟨_, 0, 1, le_rfl, zero_lt_one, le_rfl, rfl⟩ ?_
  rintro _ ⟨a, b, ha, hab, hb, rfl⟩
  exact abs_div_card_filter_range_Ico_sub_le_one x N ha hab hb

/-- For $F \ge 0$, `seqDiscrepancy x N ≤ F` holds if and only if every half-open interval
$[a, b) \subseteq [0, 1)$ with $a < b$ has frequency error at most $F$. -/
theorem seqDiscrepancy_le_iff {x : ℕ → ℝ} {N : ℕ} {F : ℝ} (hF : 0 ≤ F) :
    seqDiscrepancy x N ≤ F ↔
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
        |(((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ) -
          (b - a)| ≤ F := by
  refine ⟨fun h a b ha hab hb ↦
    (abs_div_card_filter_Ico_sub_le_seqDiscrepancy x N a b ha hab hb).trans h, fun h ↦ ?_⟩
  rw [seqDiscrepancy_def]
  refine Real.sSup_le ?_ hF
  rintro _ ⟨a, b, ha, hab, hb, rfl⟩
  exact h a b ha hab hb

/-! ### 3. Bridges to multidimensional discrepancy and equidistribution modulo 1 -/

private lemma card_filter_fin_eq_range (x : ℕ → ℝ) (N : ℕ) (a b : ℝ)
    [DecidablePred fun k : Fin N ↦
      (fun (n : Fin N) (_ : Fin 1) ↦ x n.val) k ∈
        NumberTheory.Discrepancy.axisBox (fun _ ↦ a) (fun _ ↦ b)] :
    (Finset.univ.filter fun k : Fin N ↦
        (fun (n : Fin N) (_ : Fin 1) ↦ x n.val) k ∈
          NumberTheory.Discrepancy.axisBox (fun _ ↦ a) (fun _ ↦ b)).card =
      ((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card := by
  refine Finset.card_bij (fun (k : Fin N) _ ↦ k.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      NumberTheory.Discrepancy.mem_axisBox, Fin.forall_fin_one, Set.mem_Ico] at hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt, hk⟩
  · intro n hn
    obtain ⟨hnN, hab⟩ := Finset.mem_filter.mp hn
    refine ⟨⟨n, Finset.mem_range.mp hnN⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      NumberTheory.Discrepancy.mem_axisBox, Fin.forall_fin_one, Set.mem_Ico]
    exact hab

/-- For $N \ge 1$, `seqDiscrepancy x N` coincides with the $1$-dimensional unnormalized extreme
discrepancy `linfExtremeDiscrepancy` of $(x_0, \dots, x_{N-1})$ divided by $N$. -/
theorem seqDiscrepancy_eq_linfExtremeDiscrepancy_div (x : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    seqDiscrepancy x N =
      NumberTheory.Discrepancy.linfExtremeDiscrepancy (d := 1) (N := N)
        (fun n _ ↦ x n.val) / (N : ℝ) := by
  classical
  let P : Fin N → Fin 1 → ℝ := fun n _ ↦ x n.val
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine le_antisymm ?_ ?_
  · rw [seqDiscrepancy_le_iff
      (div_nonneg (NumberTheory.Discrepancy.linfExtremeDiscrepancy_nonneg P) hNpos.le)]
    intro a b ha hab hb
    let u : Fin 1 → ℝ := fun _ ↦ a
    let v : Fin 1 → ℝ := fun _ ↦ b
    have hloc : NumberTheory.Discrepancy.localDiscrepancy P
          (NumberTheory.Discrepancy.axisBox u v) / (N : ℝ) =
        (((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ) - (b - a) := by
      rw [NumberTheory.Discrepancy.localDiscrepancy_def,
        NumberTheory.Discrepancy.pointCount_eq_card_filter, card_filter_fin_eq_range,
        NumberTheory.Discrepancy.volume_real_axisBox (fun _ ↦ hab.le)]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton]
      field_simp [hNpos.ne']
    rw [← hloc, abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right
      (NumberTheory.Discrepancy.abs_localDiscrepancy_le_linfExtremeDiscrepancy P
        ⟨fun _ ↦ ha, fun _ ↦ hab.le.trans hb⟩ ⟨fun _ ↦ ha.trans hab.le, fun _ ↦ hb⟩
        (fun _ ↦ hab.le)) hNpos.le
  · rw [div_le_iff₀ hNpos, NumberTheory.Discrepancy.linfExtremeDiscrepancy_def]
    refine Real.sSup_le ?_ (mul_nonneg (seqDiscrepancy_nonneg x N) hNpos.le)
    rintro _ ⟨u, hu, v, hv, huv, rfl⟩
    have hu_eq : u = fun _ ↦ u 0 := funext fun i ↦ congrArg u (Subsingleton.elim i 0)
    have hv_eq : v = fun _ ↦ v 0 := funext fun i ↦ congrArg v (Subsingleton.elim i 0)
    rcases eq_or_lt_of_le (huv 0) with heq | hlt
    · have hempty : NumberTheory.Discrepancy.axisBox u v = ∅ := by
        ext z; simp [NumberTheory.Discrepancy.mem_axisBox, Fin.forall_fin_one, heq]
      rw [hempty, NumberTheory.Discrepancy.localDiscrepancy_empty, abs_zero]
      exact mul_nonneg (seqDiscrepancy_nonneg x N) hNpos.le
    · have hloc : NumberTheory.Discrepancy.localDiscrepancy P
            (NumberTheory.Discrepancy.axisBox u v) =
          (((Finset.range N).filter fun n ↦ u 0 ≤ x n ∧ x n < v 0).card : ℝ) -
            (N : ℝ) * (v 0 - u 0) := by
        rw [hu_eq, hv_eq, NumberTheory.Discrepancy.localDiscrepancy_def,
          NumberTheory.Discrepancy.pointCount_eq_card_filter, card_filter_fin_eq_range,
          NumberTheory.Discrepancy.volume_real_axisBox (fun _ ↦ hlt.le)]
        simp
      have hfac : (((Finset.range N).filter fun n ↦ u 0 ≤ x n ∧ x n < v 0).card : ℝ) -
            (N : ℝ) * (v 0 - u 0) =
          ((((Finset.range N).filter fun n ↦ u 0 ≤ x n ∧ x n < v 0).card : ℝ) / (N : ℝ) -
            (v 0 - u 0)) * (N : ℝ) := by
        field_simp [hNpos.ne']
      rw [hloc, hfac, abs_mul, abs_of_pos hNpos]
      exact mul_le_mul_of_nonneg_right
        (abs_div_card_filter_Ico_sub_le_seqDiscrepancy x N (u 0) (v 0) (hu.1 0) hlt (hv.2 0))
        hNpos.le

/-- For $N \ge 1$, `seqDiscrepancy x N` equals the $1$-indexed normalized extreme sequence
discrepancy `seqExtremeDiscrepancy` of the shifted sequence $j \mapsto x(j - 1)$. -/
theorem seqDiscrepancy_shift_succ_eq_seqExtremeDiscrepancy (x : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    seqDiscrepancy x N =
      NumberTheory.Discrepancy.seqExtremeDiscrepancy (d := 1) (fun j _ ↦ x (j - 1)) N := by
  rw [seqDiscrepancy_eq_linfExtremeDiscrepancy_div x hN,
    NumberTheory.Discrepancy.seqExtremeDiscrepancy_def]
  congr 2

/-- For $N \ge 1$, `seqDiscrepancy x N` is at most twice the $1$-indexed normalized star sequence
discrepancy `seqStarDiscrepancy` of $j \mapsto x(j - 1)$. -/
theorem seqDiscrepancy_le_two_mul_seqStarDiscrepancy (x : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    seqDiscrepancy x N ≤
      2 * NumberTheory.Discrepancy.seqStarDiscrepancy (d := 1) (fun j _ ↦ x (j - 1)) N := by
  rw [seqDiscrepancy_shift_succ_eq_seqExtremeDiscrepancy x hN]
  simpa only [pow_one] using
    NumberTheory.Discrepancy.seqExtremeDiscrepancy_le_two_pow_mul_star
      (d := 1) (fun j _ ↦ x (j - 1)) N

private lemma abs_div_card_filter_range_sub_Icc_le (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    |(((Finset.range N).filter P).card : ℝ) / (N : ℝ) -
      (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set c := ((Finset.Icc 1 (N - 1)).filter P).card
  have hc_range : c ≤ ((Finset.range N).filter P).card := Finset.card_le_card fun n hn ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn.2⟩
  have hrange_c : ((Finset.range N).filter P).card ≤ c + 1 := by
    refine (Finset.card_le_card
      (t := insert 0 ((Finset.Icc 1 (N - 1)).filter P)) fun n hn ↦ ?_).trans
      (Finset.card_insert_le _ _)
    rw [Finset.mem_filter, Finset.mem_range] at hn
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨by omega, by omega⟩, hn.2⟩
  have hc_Icc : c ≤ ((Finset.Icc 1 N).filter P).card := Finset.card_le_card fun n hn ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨hn.1.1, by omega⟩, hn.2⟩
  have hIcc_c : ((Finset.Icc 1 N).filter P).card ≤ c + 1 := by
    refine (Finset.card_le_card
      (t := insert N ((Finset.Icc 1 (N - 1)).filter P)) fun n hn ↦ ?_).trans
      (Finset.card_insert_le _ _)
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    rcases eq_or_ne n N with rfl | hnN
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨hn.1.1, by omega⟩, hn.2⟩
  rw [← sub_div, abs_div, abs_of_pos hNpos]
  refine div_le_div_of_nonneg_right (abs_le.mpr ?_) hNpos.le
  have h1 : (c : ℝ) ≤ (((Finset.range N).filter P).card : ℝ) := by exact_mod_cast hc_range
  have h2 : (((Finset.range N).filter P).card : ℝ) ≤ (c : ℝ) + 1 := by exact_mod_cast hrange_c
  have h3 : (c : ℝ) ≤ (((Finset.Icc 1 N).filter P).card : ℝ) := by exact_mod_cast hc_Icc
  have h4 : (((Finset.Icc 1 N).filter P).card : ℝ) ≤ (c : ℝ) + 1 := by exact_mod_cast hIcc_c
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_of_abs_sub_le_one_div {f g : ℕ → ℝ} {L : ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds L))
    (hdiff : ∀ N : ℕ, |g N - f N| ≤ 1 / (N : ℝ)) :
    Filter.Tendsto g Filter.atTop (nhds L) := by
  have h1N : Filter.Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  rw [Metric.tendsto_atTop] at hf h1N ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := h1N (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have h1 := hN₁ N ((le_max_left _ _).trans hN)
  have h2 := hN₂ N ((le_max_right _ _).trans hN)
  rw [Real.dist_eq] at h1 h2 ⊢
  rw [sub_zero, abs_of_nonneg (by positivity)] at h2
  linarith [abs_sub_le (g N) (f N) L, hdiff N]

/-- Uniform distribution in $[0, 1)$ of $n \mapsto \{s_n\}$ is equivalent to equidistribution of
$s$ modulo $1$ (`Real.IsEquidistributedModOne s`). -/
theorem isUniformlyDistributedIco_fract_iff (s : ℕ → ℝ) :
    IsUniformlyDistributedIco (fun n ↦ Int.fract (s n)) ↔ Real.IsEquidistributedModOne s := by
  rw [isUniformlyDistributedIco_iff, Real.isEquidistributedModOne_iff_Ico]
  refine forall₅_congr fun a b _ _ _ ↦ ?_
  let P : ℕ → Prop := fun n ↦ a ≤ Int.fract (s n) ∧ Int.fract (s n) < b
  refine ⟨fun h ↦ tendsto_of_abs_sub_le_one_div h fun N ↦ ?_,
    fun h ↦ tendsto_of_abs_sub_le_one_div h (abs_div_card_filter_range_sub_Icc_le P)⟩
  rw [abs_sub_comm]
  exact abs_div_card_filter_range_sub_Icc_le P N

/-! ### 4. Block-interval equivalences and quantitative discrepancy bounds -/

private lemma card_block_interval_set {k : ℕ} (a b : Fin k → Fin 2) :
    (Finset.univ.filter fun c : Fin k → Fin 2 ↦ BlockLe a c ∧ BlockLt c b).card =
      blockNat b - blockNat a := by
  have hb_lt : blockNat b < 2 ^ k := blockNat_lt b
  have hbij : (Finset.univ.filter fun c : Fin k → Fin 2 ↦ BlockLe a c ∧ BlockLt c b).card =
      (Finset.Ico (blockNat a) (blockNat b)).card := by
    refine Finset.card_bij (fun c _ ↦ blockNat c) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockLe_iff_blockNat_le,
        blockLt_iff_blockNat_lt] at hc
      exact Finset.mem_Ico.mpr hc
    · intro c₁ _ c₂ _ heq
      exact (blockNatEquiv k).injective (Fin.ext heq)
    · intro m hm
      rw [Finset.mem_Ico] at hm
      let m' : Fin (2 ^ k) := ⟨m, hm.2.trans hb_lt⟩
      refine ⟨(blockNatEquiv k).symm m', ?_, blockNat_blockNatEquiv_symm k m'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockLe_iff_blockNat_le,
        blockLt_iff_blockNat_lt, blockNat_blockNatEquiv_symm, m']
      exact hm
  rw [hbij, Nat.card_Ico]

private lemma tendsto_finset_sum_real {ι : Type*} (S : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ c ∈ S, Filter.Tendsto (f c) Filter.atTop (nhds (g c))) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ c ∈ S, f c N) Filter.atTop (nhds (∑ c ∈ S, g c)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma freq_Ico_one_sub {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Set.Ico (0 : ℝ) 1) {N : ℕ}
    (hN : 1 ≤ N) (a : ℝ) :
    (((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < 1).card : ℝ) / (N : ℝ) - (1 - a) =
      -((((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < a).card : ℝ) / (N : ℝ) - a) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set c₁ : ℝ := (((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < a).card : ℝ)
  set c₂ : ℝ := (((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < 1).card : ℝ)
  have hsum : c₁ + c₂ = (N : ℝ) := by
    have hnot (n : ℕ) : (0 ≤ x n ∧ x n < a) ↔ ¬ (a ≤ x n ∧ x n < 1) := by
      have hxn := hx n
      exact ⟨fun ⟨_, hlt⟩ ⟨hge, _⟩ ↦ not_le_of_gt hlt hge,
        fun h ↦ ⟨hxn.1, lt_of_not_ge fun hge ↦ h ⟨hge, hxn.2⟩⟩⟩
    dsimp only [c₁, c₂]
    simp_rw [hnot]
    rw [add_comm]
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Finset.range N)
      (p := fun n ↦ a ≤ x n ∧ x n < 1)).trans (Finset.card_range N)
  field_simp [hNpos.ne']
  linarith

/-- Block-interval characterization of base-$2$ normality: $\alpha \in [0, 1)$ is normal in base $2$
if and only if for every $k \ge 1$ and every pair of blocks $a \preceq b$ in $\{0, 1\}^k$, the
frequency of $n < N$ with $a \preceq (\alpha_{n+1}, \dots, \alpha_{n+k}) \prec b$ tends to
$\mathrm{blockValue}(b) - \mathrm{blockValue}(a)$. -/
theorem isNormalBase2_iff_block_interval {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    IsNormalBase2 α ↔
      ∀ k : ℕ, 1 ≤ k → ∀ a b : Fin k → Fin 2, BlockLe a b →
        Filter.Tendsto
          (fun N : ℕ ↦
            (((Finset.range N).filter fun n ↦
              BlockLe a (digitBlock α n k) ∧ BlockLt (digitBlock α n k) b).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds (blockValue b - blockValue a)) := by
  rw [isNormalBase2_iff]
  constructor
  · rintro ⟨_, hnorm⟩ k hk a b hab
    let S : Finset (Fin k → Fin 2) := Finset.univ.filter fun c ↦ BlockLe a c ∧ BlockLt c b
    have hsum_eq (N : ℕ) :
        (((Finset.range N).filter fun n ↦
            BlockLe a (digitBlock α n k) ∧ BlockLt (digitBlock α n k) b).card : ℝ) / (N : ℝ) =
          ∑ c ∈ S,
            (((Finset.range N).filter fun n ↦ digitBlock α n k = c).card : ℝ) / (N : ℝ) := by
      rw [← Finset.sum_div, ← Nat.cast_sum]
      congr 2
      have hbiUnion :
          ((Finset.range N).filter fun n ↦
              BlockLe a (digitBlock α n k) ∧ BlockLt (digitBlock α n k) b) =
            S.biUnion fun c ↦ (Finset.range N).filter fun n ↦ digitBlock α n k = c := by
        ext n
        simp only [S, Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨hn, hblk⟩ ↦ ⟨digitBlock α n k, ⟨Finset.mem_univ _, hblk⟩, hn, rfl⟩,
          fun ⟨c, ⟨_, hc⟩, hn, hnc⟩ ↦ ⟨hn, hnc.symm ▸ hc⟩⟩
      rw [hbiUnion, Finset.card_biUnion]
      intro c₁ _ c₂ _ hne
      exact Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    have hval : (S.card : ℝ) * (1 / (2 : ℝ) ^ k) = blockValue b - blockValue a := by
      rw [card_block_interval_set a b, Nat.cast_sub (blockLe_iff_blockNat_le.mp hab),
        blockValue_eq_blockNat_div, blockValue_eq_blockNat_div]
      ring
    simp_rw [hsum_eq]
    rw [← hval, ← nsmul_eq_mul, ← Finset.sum_const]
    exact tendsto_finset_sum_real S fun c _ ↦ hnorm k hk c
  · intro hblk
    refine ⟨hα, fun k hk a ↦ ?_⟩
    have ha_lt : blockNat a < 2 ^ k := blockNat_lt a
    by_cases hsucc : blockNat a + 1 < 2 ^ k
    · let b : Fin k → Fin 2 := (blockNatEquiv k).symm ⟨blockNat a + 1, hsucc⟩
      have hb_nat : blockNat b = blockNat a + 1 :=
        blockNat_blockNatEquiv_symm k ⟨blockNat a + 1, hsucc⟩
      have hab : BlockLe a b := blockLe_iff_blockNat_le.mpr (by omega)
      have hfilt (N : ℕ) :
          ((Finset.range N).filter fun n ↦
              BlockLe a (digitBlock α n k) ∧ BlockLt (digitBlock α n k) b) =
            (Finset.range N).filter fun n ↦ digitBlock α n k = a := by
        refine Finset.filter_congr fun n _ ↦ ?_
        rw [blockLe_iff_blockNat_le, blockLt_iff_blockNat_lt, hb_nat]
        refine ⟨fun ⟨h1, h2⟩ ↦ (blockNatEquiv k).injective (Fin.ext ?_), fun h ↦ by rw [h]; omega⟩
        simp only [blockNatEquiv_apply]; omega
      have hval : blockValue b - blockValue a = 1 / (2 : ℝ) ^ k := by
        rw [blockValue_eq_blockNat_div, blockValue_eq_blockNat_div, hb_nat]; push_cast; ring
      simpa only [hfilt, hval] using hblk k hk a b hab
    · have hmax : blockNat a + 1 = 2 ^ k := by omega
      let z : Fin k → Fin 2 := fun _ ↦ 0
      have hz_nat : blockNat z = 0 := by simp [z, blockNat_def]
      have hza : BlockLe z a := blockLe_iff_blockNat_le.mpr (by omega)
      have hval : 1 - (blockValue a - blockValue z) = 1 / (2 : ℝ) ^ k := by
        have hpow_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
        rw [blockValue_eq_blockNat_div, blockValue_eq_blockNat_div, hz_nat]
        have ha_cast : (blockNat a : ℝ) = (2 : ℝ) ^ k - 1 := by
          have : (blockNat a : ℝ) + 1 = (2 : ℝ) ^ k := by exact_mod_cast hmax
          linarith
        rw [ha_cast, Nat.cast_zero]; field_simp [hpow_ne]; ring
      have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (hblk k hk z a hza)
      rw [hval] at hlim
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      set c₁ : ℝ := (((Finset.range N).filter fun n ↦
        BlockLe z (digitBlock α n k) ∧ BlockLt (digitBlock α n k) a).card : ℝ)
      set c₂ : ℝ := (((Finset.range N).filter fun n ↦ digitBlock α n k = a).card : ℝ)
      have hpartR : c₁ + c₂ = (N : ℝ) := by
        have hnot (n : ℕ) :
            (BlockLe z (digitBlock α n k) ∧ BlockLt (digitBlock α n k) a) ↔
              digitBlock α n k ≠ a := by
          rw [blockLe_iff_blockNat_le, blockLt_iff_blockNat_lt, hz_nat]
          have hdn : blockNat (digitBlock α n k) < 2 ^ k := blockNat_lt _
          refine ⟨fun ⟨_, hlt⟩ hEq ↦ by rw [hEq] at hlt; omega, fun hne ↦ ⟨Nat.zero_le _, ?_⟩⟩
          have hne_nat : blockNat (digitBlock α n k) ≠ blockNat a := fun h ↦
            hne ((blockNatEquiv k).injective (Fin.ext (by simp [h])))
          omega
        dsimp only [c₁, c₂]; simp_rw [hnot]; rw [add_comm]
        exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Finset.range N)
          (p := fun n ↦ digitBlock α n k = a)).trans (Finset.card_range N)
      field_simp [hNpos.ne']; linarith

/-- Uniform distribution of a sequence $x : \mathbb{N} \to [0, 1)$ is equivalent to vanishing of its
discrepancy `seqDiscrepancy x N` as $N \to \infty$. -/
theorem isUniformlyDistributedIco_iff_tendsto_seqDiscrepancy {x : ℕ → ℝ}
    (hx : ∀ n, x n ∈ Set.Ico (0 : ℝ) 1) :
    IsUniformlyDistributedIco x ↔ Filter.Tendsto (seqDiscrepancy x) Filter.atTop (nhds 0) := by
  constructor
  · intro hud
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (4 / ε)
    have hM1 : 1 ≤ M := by
      by_contra h; obtain rfl : M = 0 := by omega
      linarith [show (0 : ℝ) < 4 / ε by positivity]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have h1M : 1 / (M : ℝ) < ε / 4 := (div_lt_div_iff₀ hMpos (by positivity)).mpr (by
      have := mul_lt_mul_of_pos_right hM hε; rw [div_mul_cancel₀ _ hε.ne'] at this; linarith)
    let g (j : Fin (M + 1)) : ℝ := (j.val : ℝ) / (M : ℝ)
    have hg_tend (j : Fin (M + 1)) :
        Filter.Tendsto
          (fun N : ℕ ↦
            (((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < g j).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds (g j)) := by
      rcases eq_or_ne j.val 0 with hj0 | hj0
      · have hg0 : g j = 0 := by simp [g, hj0]
        rw [hg0]
        have hempty (N : ℕ) : ((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro _ _ h; linarith
        simp [hempty]
      · have hjpos : (0 : ℝ) < g j := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)) hMpos
        have hjle : g j ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
        simpa only [sub_zero] using hud 0 (g j) le_rfl hjpos hjle
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop 1).and
      (Filter.eventually_all.mpr fun j : Fin (M + 1) ↦
        Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp (hg_tend j) (ε / 4) (by positivity))))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨hN1, hgrid⟩ := hN₀ N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hstar (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
        |(((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < t).card : ℝ) / (N : ℝ) - t| ≤
          ε / 4 + 1 / (M : ℝ) := by
      let k₁ : ℕ := ⌊t * (M : ℝ)⌋₊
      let k₂ : ℕ := min (k₁ + 1) M
      have hk₁_le : k₁ ≤ M := by
        have hfl : ⌊(M : ℝ)⌋₊ = M := Nat.floor_natCast M
        rw [← hfl]; exact Nat.floor_mono (by nlinarith)
      let j₁ : Fin (M + 1) := ⟨k₁, Nat.lt_succ_of_le hk₁_le⟩
      let j₂ : Fin (M + 1) := ⟨k₂, Nat.lt_succ_of_le (min_le_right _ _)⟩
      have hgj₁_le : g j₁ ≤ t :=
        (div_le_iff₀ hMpos).mpr (Nat.floor_le (mul_nonneg ht0 hMpos.le))
      have ht_le_gj₂ : t ≤ g j₂ := by
        rw [le_div_iff₀ hMpos]; dsimp only [j₂, k₂, k₁]
        by_cases hlt : ⌊t * (M : ℝ)⌋₊ < M
        · rw [min_eq_left hlt, Nat.cast_add, Nat.cast_one]; exact (Nat.lt_floor_add_one _).le
        · rw [min_eq_right (by omega)]; nlinarith
      have hgj_diff : g j₂ - g j₁ ≤ 1 / (M : ℝ) := by
        dsimp only [g, j₁, j₂]; rw [← sub_div]
        refine div_le_div_of_nonneg_right ?_ hMpos.le
        have : (k₂ : ℝ) ≤ (k₁ : ℝ) + 1 := by exact_mod_cast min_le_left (k₁ + 1) M
        linarith
      have hcnt₁ : (((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < g j₁).card : ℝ) / (N : ℝ) ≤
          (((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < t).card : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦ by
          rw [Finset.mem_filter] at hn ⊢
          exact ⟨hn.1, hn.2.1, hn.2.2.trans_le hgj₁_le⟩)) hNpos.le
      have hcnt₂ : (((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < t).card : ℝ) / (N : ℝ) ≤
          (((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < g j₂).card : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦ by
          rw [Finset.mem_filter] at hn ⊢
          exact ⟨hn.1, hn.2.1, hn.2.2.trans_le ht_le_gj₂⟩)) hNpos.le
      have hb₁ := hgrid j₁; have hb₂ := hgrid j₂
      rw [Real.dist_eq] at hb₁ hb₂
      exact abs_le.mpr ⟨by linarith [(abs_lt.mp hb₁).1], by linarith [(abs_lt.mp hb₂).2]⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqDiscrepancy_nonneg x N)]
    refine (seqDiscrepancy_le_iff (show 0 ≤ 2 * (ε / 4 + 1 / (M : ℝ)) by positivity)).mpr
      (fun a b ha hab hb ↦ ?_) |>.trans_lt (by linarith)
    have hsplit : (((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ) =
        (((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ) -
          (((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < a).card : ℝ) / (N : ℝ) := by
      have hunion : ((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < a) ∪
            ((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b) =
          (Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < b := by
        ext n; simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim (fun ⟨hn, h0, hlt⟩ ↦ ⟨hn, h0, hlt.trans hab⟩)
            (fun ⟨hn, _, hlt⟩ ↦ ⟨hn, (hx n).1, hlt⟩),
          fun ⟨hn, h0, hlt⟩ ↦ (lt_or_ge (x n) a).imp (⟨hn, h0, ·⟩) (⟨hn, ·, hlt⟩)⟩
      have hdisj : Disjoint ((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < a)
          ((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le_of_gt h1.2 h2.1
      have hcard : (((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < a).card : ℝ) +
            (((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) =
          (((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < b).card : ℝ) := by
        have hu := (Finset.card_union_of_disjoint hdisj).symm.trans (congrArg Finset.card hunion)
        exact_mod_cast hu
      have hdiv := congrArg (· / (N : ℝ)) hcard
      rw [add_div] at hdiv
      linarith
    rw [hsplit, show (((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ) -
          (((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < a).card : ℝ) / (N : ℝ) - (b - a) =
        ((((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ) - b) -
          ((((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < a).card : ℝ) / (N : ℝ) - a) by ring,
      two_mul]
    exact (abs_sub _ _).trans (add_le_add (hstar b (ha.trans hab.le) hb)
      (hstar a ha (hab.le.trans hb)))
  · intro hdisc a b ha hab hb
    rw [Metric.tendsto_atTop] at hdisc ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hdisc ε hε
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqDiscrepancy_nonneg x N)] at hlt
    rw [Real.dist_eq]
    exact (abs_div_card_filter_Ico_sub_le_seqDiscrepancy x N a b ha hab hb).trans_lt hlt

/-- For $\alpha \in [0, 1)$, $N \ge 1$, and any blocks $a \preceq b$ of length $k$, the block
frequency error is bounded above by `seqDiscrepancy` of $(\{2^n \alpha\})_{n \ge 0}$. -/
theorem abs_block_freq_sub_le_seqDiscrepancy {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {N : ℕ}
    (hN : 1 ≤ N) (k : ℕ) {a b : Fin k → Fin 2} (hab : BlockLe a b) :
    |(((Finset.range N).filter fun n ↦
        BlockLe a (digitBlock α n k) ∧ BlockLt (digitBlock α n k) b).card : ℝ) / (N : ℝ) -
      (blockValue b - blockValue a)| ≤
      seqDiscrepancy (fun n ↦ Int.fract ((2 : ℝ) ^ n * α)) N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  simp_rw [blockLe_and_blockLt_digitBlock_iff hα _ k a b, Set.mem_Ico]
  rcases eq_or_lt_of_le (blockLe_iff.mp hab) with heq | hlt
  · have hempty : ((Finset.range N).filter fun n ↦
        blockValue a ≤ Int.fract ((2 : ℝ) ^ n * α) ∧
          Int.fract ((2 : ℝ) ^ n * α) < blockValue b) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro _ _ h; linarith
    rw [hempty, Finset.card_empty, Nat.cast_zero, div_eq_zero_iff.mpr (Or.inl rfl), ← heq,
      sub_self, sub_zero, abs_zero]
    exact div_nonneg (mul_nonneg hNpos.le (seqDiscrepancy_nonneg _ N)) hNpos.le |>.trans_eq
      (mul_div_cancel_left₀ _ hNpos.ne')
  · exact abs_div_card_filter_Ico_sub_le_seqDiscrepancy
      (fun n ↦ Int.fract ((2 : ℝ) ^ n * α)) N (blockValue a) (blockValue b)
      (blockValue_nonneg a) hlt (blockValue_lt_one b).le

private lemma exists_dyadic_sandwich_blocks {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {k : ℕ} (h1b : 1 / (2 : ℝ) ^ k < 1 - b) (hba : 1 / (2 : ℝ) ^ k < b - a) :
    ∃ a_lo b_hi a_hi b_lo : Fin k → Fin 2,
      BlockLe a_lo b_hi ∧ BlockLe a_hi b_lo ∧
      blockValue a_lo ≤ a ∧ a < blockValue a_hi ∧
      blockValue b_lo ≤ b ∧ b < blockValue b_hi ∧
      (blockValue b_hi - blockValue a_lo) - (b - a) ≤ 2 / (2 : ℝ) ^ k ∧
      (b - a) - (blockValue b_lo - blockValue a_hi) ≤ 2 / (2 : ℝ) ^ k := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hb0 : 0 ≤ b := ha.trans hab.le
  let A : ℕ := ⌊(2 : ℝ) ^ k * a⌋₊
  let B : ℕ := ⌊(2 : ℝ) ^ k * b⌋₊
  have hA_le : (A : ℝ) ≤ (2 : ℝ) ^ k * a := Nat.floor_le (by positivity)
  have ha_lt_A1 : (2 : ℝ) ^ k * a < (A : ℝ) + 1 := Nat.lt_floor_add_one _
  have hB_le : (B : ℝ) ≤ (2 : ℝ) ^ k * b := Nat.floor_le (by positivity)
  have hb_lt_B1 : (2 : ℝ) ^ k * b < (B : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1b' : (2 : ℝ) ^ k * b + 1 < (2 : ℝ) ^ k := by
    have := mul_lt_mul_of_pos_left h1b hpow
    rw [mul_one_div_cancel hpow.ne', mul_sub, mul_one] at this; linarith
  have hB1_lt : B + 1 < 2 ^ k := by
    have hltR : ((B + 1 : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hltR
  have hba' : (2 : ℝ) ^ k * a + 1 < (2 : ℝ) ^ k * b := by
    have := mul_lt_mul_of_pos_left hba hpow
    rw [mul_one_div_cancel hpow.ne', mul_sub] at this; linarith
  have hA1_le_B : A + 1 ≤ B := by
    have hltR : ((A + 1 : ℕ) : ℝ) < ((B + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hltN : A + 1 < B + 1 := by exact_mod_cast hltR
    omega
  let a_lo : Fin k → Fin 2 := (blockNatEquiv k).symm ⟨A, by omega⟩
  let a_hi : Fin k → Fin 2 := (blockNatEquiv k).symm ⟨A + 1, by omega⟩
  let b_lo : Fin k → Fin 2 := (blockNatEquiv k).symm ⟨B, by omega⟩
  let b_hi : Fin k → Fin 2 := (blockNatEquiv k).symm ⟨B + 1, hB1_lt⟩
  have hv_alo : blockValue a_lo = (A : ℝ) / (2 : ℝ) ^ k := by
    rw [blockValue_eq_blockNat_div, blockNat_blockNatEquiv_symm]
  have hv_ahi : blockValue a_hi = ((A : ℝ) + 1) / (2 : ℝ) ^ k := by
    rw [blockValue_eq_blockNat_div, blockNat_blockNatEquiv_symm]; push_cast; rfl
  have hv_blo : blockValue b_lo = (B : ℝ) / (2 : ℝ) ^ k := by
    rw [blockValue_eq_blockNat_div, blockNat_blockNatEquiv_symm]
  have hv_bhi : blockValue b_hi = ((B : ℝ) + 1) / (2 : ℝ) ^ k := by
    rw [blockValue_eq_blockNat_div, blockNat_blockNatEquiv_symm]; push_cast; rfl
  refine ⟨a_lo, b_hi, a_hi, b_lo,
    blockLe_iff_blockNat_le.mpr (by simp [a_lo, b_hi]; omega),
    blockLe_iff_blockNat_le.mpr (by simp [a_hi, b_lo]; omega),
    hv_alo ▸ (div_le_iff₀ hpow).mpr (by linarith),
    hv_ahi ▸ (lt_div_iff₀ hpow).mpr (by linarith),
    hv_blo ▸ (div_le_iff₀ hpow).mpr (by linarith),
    hv_bhi ▸ (lt_div_iff₀ hpow).mpr (by linarith), ?_, ?_⟩
  · rw [hv_bhi, hv_alo]
    have hdiff : ((B : ℝ) + 1 - (A : ℝ)) - (2 : ℝ) ^ k * (b - a) ≤ 2 := by linarith
    have := div_le_div_of_nonneg_right hdiff hpow.le
    rwa [sub_div, mul_div_cancel_left₀ _ hpow.ne', sub_div] at this
  · rw [hv_blo, hv_ahi]
    have hdiff : (2 : ℝ) ^ k * (b - a) - ((B : ℝ) - ((A : ℝ) + 1)) ≤ 2 := by linarith
    have := div_le_div_of_nonneg_right hdiff hpow.le
    rwa [sub_div, mul_div_cancel_left₀ _ hpow.ne', sub_div] at this

private lemma exists_pow_two_inv_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, 1 ≤ k ∧ 2 / (2 : ℝ) ^ k < δ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  refine ⟨m + 1, by omega, ?_⟩
  have hpow : (m : ℝ) < (2 : ℝ) ^ (m + 1) := by
    exact_mod_cast lt_trans (Nat.lt_succ_self m) Nat.lt_two_pow_self
  rw [div_lt_iff₀ (by positivity)]
  have hm' := mul_lt_mul_of_pos_right hm hδ
  rw [div_mul_cancel₀ _ hδ.ne'] at hm'
  nlinarith

/-- Quantitative approximation of half-open interval frequencies from dyadic block-interval error
bounds: if all length-$k$ block-interval frequency errors at $N \ge 1$ are at most $F$, then every
subinterval $[a, b) \subset [0, 1)$ with $a < b < 1$ has frequency error at most $F + \varepsilon$
for every $\varepsilon > 0$. -/
theorem abs_Ico_freq_sub_le_of_block_bound {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {N : ℕ}
    (hN : 1 ≤ N) {F : ℝ}
    (hF : ∀ k : ℕ, 1 ≤ k → ∀ a b : Fin k → Fin 2, BlockLe a b →
      |(((Finset.range N).filter fun n ↦
          BlockLe a (digitBlock α n k) ∧ BlockLt (digitBlock α n k) b).card : ℝ) / (N : ℝ) -
        (blockValue b - blockValue a)| ≤ F)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) {ε : ℝ} (hε : 0 < ε) :
    |(((Finset.range N).filter fun n ↦
        a ≤ Int.fract ((2 : ℝ) ^ n * α) ∧ Int.fract ((2 : ℝ) ^ n * α) < b).card : ℝ) /
      (N : ℝ) - (b - a)| ≤ F + ε := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let δ : ℝ := min ε (min (1 - b) (b - a))
  have hδ : 0 < δ := lt_min hε (lt_min (sub_pos.mpr hb) (sub_pos.mpr hab))
  obtain ⟨k, hk1, hkδ⟩ := exists_pow_two_inv_lt hδ
  have h1k_lt_2k : 1 / (2 : ℝ) ^ k < 2 / (2 : ℝ) ^ k :=
    div_lt_div_of_pos_right one_lt_two (by positivity)
  obtain ⟨a_lo, b_hi, a_hi, b_lo, hle_out, hle_in, halo, hahi, hblo, hbhi, hout_len, hin_len⟩ :=
    exists_dyadic_sandwich_blocks ha hab
      (h1k_lt_2k.trans (hkδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
      (h1k_lt_2k.trans (hkδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have h2k_ε : 2 / (2 : ℝ) ^ k < ε := hkδ.trans_le (min_le_left _ _)
  let x (n : ℕ) : ℝ := Int.fract ((2 : ℝ) ^ n * α)
  have hfreq_out :
      (((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ) ≤
        (((Finset.range N).filter fun n ↦
            BlockLe a_lo (digitBlock α n k) ∧ BlockLt (digitBlock α n k) b_hi).card : ℝ) /
          (N : ℝ) := by
    rw [div_le_div_iff_of_pos_right hNpos]
    refine Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦ ?_)
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, (blockLe_and_blockLt_digitBlock_iff hα n k a_lo b_hi).mpr
      ⟨halo.trans hn.2.1, hn.2.2.trans hbhi⟩⟩
  have hfreq_in :
      (((Finset.range N).filter fun n ↦
          BlockLe a_hi (digitBlock α n k) ∧ BlockLt (digitBlock α n k) b_lo).card : ℝ) /
        (N : ℝ) ≤
      (((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ) := by
    rw [div_le_div_iff_of_pos_right hNpos]
    refine Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦ ?_)
    rw [Finset.mem_filter] at hn ⊢
    have hmem := (blockLe_and_blockLt_digitBlock_iff hα n k a_hi b_lo).mp hn.2
    exact ⟨hn.1, hahi.le.trans hmem.1, hmem.2.trans_le hblo⟩
  have hout_F := (abs_le.mp (hF k hk1 a_lo b_hi hle_out)).2
  have hin_F := (abs_le.mp (hF k hk1 a_hi b_lo hle_in)).1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform bound on `seqDiscrepancy` from dyadic block-interval frequency error bounds: if every
length-$k$ block-interval frequency error ($k \ge 1$, $a \preceq b$) at $N \ge 1$ is at most $F$,
then `seqDiscrepancy (fun n ↦ Int.fract ((2 : ℝ) ^ n * α)) N ≤ F`. -/
theorem seqDiscrepancy_le_of_block_bound {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {N : ℕ}
    (hN : 1 ≤ N) {F : ℝ}
    (hF : ∀ k : ℕ, 1 ≤ k → ∀ a b : Fin k → Fin 2, BlockLe a b →
      |(((Finset.range N).filter fun n ↦
          BlockLe a (digitBlock α n k) ∧ BlockLt (digitBlock α n k) b).card : ℝ) / (N : ℝ) -
        (blockValue b - blockValue a)| ≤ F) :
    seqDiscrepancy (fun n ↦ Int.fract ((2 : ℝ) ^ n * α)) N ≤ F := by
  let x (n : ℕ) : ℝ := Int.fract ((2 : ℝ) ^ n * α)
  have hx (n : ℕ) : x n ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hF0 : 0 ≤ F := by
    let z : Fin 1 → Fin 2 := fun _ ↦ 0
    exact (abs_nonneg _).trans (hF 1 le_rfl z z (blockLe_iff.mpr le_rfl))
  rw [seqDiscrepancy_le_iff hF0]
  intro a b ha hab hb
  have hlt1 {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v < 1) :
      |(((Finset.range N).filter fun n ↦ u ≤ x n ∧ x n < v).card : ℝ) / (N : ℝ) - (v - u)| ≤ F :=
    le_of_forall_pos_le_add fun ε hε ↦ abs_Ico_freq_sub_le_of_block_bound hα hN hF u v hu huv hv hε
  rcases lt_or_eq_of_le hb with hb_lt | rfl
  · exact hlt1 ha hab hb_lt
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hfull : ((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < 1) = Finset.range N :=
        Finset.filter_eq_self.mpr fun n _ ↦ hx n
      rw [hfull, Finset.card_range, div_self hNpos.ne', sub_zero, sub_self, abs_zero]
      exact hF0
    · rw [freq_Ico_one_sub hx hN a, abs_neg]
      simpa only [sub_zero] using hlt1 le_rfl ha_pos hab

/-- A real number $\alpha \in [0, 1)$ is normal in base $2$ if and only if the sequence
$(\{2^n \alpha\})_{n \ge 0}$ is uniformly distributed in $[0, 1)$. -/
theorem isNormalBase2_iff_isUniformlyDistributedIco {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    IsNormalBase2 α ↔ IsUniformlyDistributedIco (fun n ↦ Int.fract ((2 : ℝ) ^ n * α)) := by
  let x (n : ℕ) : ℝ := Int.fract ((2 : ℝ) ^ n * α)
  have hx (n : ℕ) : x n ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  constructor
  · intro hnorm
    have hblk := (isNormalBase2_iff_block_interval hα).mp hnorm
    rw [isUniformlyDistributedIco_iff]
    have hlt1 {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
        Filter.Tendsto
          (fun N : ℕ ↦ (((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds (b - a)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ : ℝ := min (ε / 2) (min (1 - b) (b - a))
      have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (sub_pos.mpr hb) (sub_pos.mpr hab))
      obtain ⟨k, hk1, hkδ⟩ := exists_pow_two_inv_lt hδ
      have h1k_lt_2k : 1 / (2 : ℝ) ^ k < 2 / (2 : ℝ) ^ k :=
        div_lt_div_of_pos_right one_lt_two (by positivity)
      obtain ⟨a_lo, b_hi, a_hi, b_lo, hle_out, hle_in, halo, hahi, hblo, hbhi, hout_len,
          hin_len⟩ :=
        exists_dyadic_sandwich_blocks ha hab
          (h1k_lt_2k.trans (hkδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
          (h1k_lt_2k.trans (hkδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
      have h2k_ε : 2 / (2 : ℝ) ^ k < ε / 2 := hkδ.trans_le (min_le_left _ _)
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hblk k hk1 a_lo b_hi hle_out)
        (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hblk k hk1 a_hi b_lo hle_in)
        (ε / 2) (half_pos hε)
      refine ⟨max 1 (max N₁ N₂), fun N hN ↦ ?_⟩
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr ((le_max_left _ _).trans hN)
      have hb₁ := hN₁ N (((le_max_left _ _).trans (le_max_right _ _)).trans hN)
      have hb₂ := hN₂ N (((le_max_right _ _).trans (le_max_right _ _)).trans hN)
      rw [Real.dist_eq] at hb₁ hb₂ ⊢
      have hfreq_out :
          (((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ) ≤
            (((Finset.range N).filter fun n ↦
              BlockLe a_lo (digitBlock α n k) ∧ BlockLt (digitBlock α n k) b_hi).card : ℝ) /
            (N : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦ by
          rw [Finset.mem_filter] at hn ⊢
          exact ⟨hn.1, (blockLe_and_blockLt_digitBlock_iff hα n k a_lo b_hi).mpr
            ⟨halo.trans hn.2.1, hn.2.2.trans hbhi⟩⟩)) hNpos.le
      have hfreq_in :
          (((Finset.range N).filter fun n ↦
              BlockLe a_hi (digitBlock α n k) ∧ BlockLt (digitBlock α n k) b_lo).card : ℝ) /
            (N : ℝ) ≤
          (((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn ↦ by
          rw [Finset.mem_filter] at hn ⊢
          have hmem := (blockLe_and_blockLt_digitBlock_iff hα n k a_hi b_lo).mp hn.2
          exact ⟨hn.1, hahi.le.trans hmem.1, hmem.2.trans_le hblo⟩)) hNpos.le
      exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hb₂).1], by linarith [(abs_lt.mp hb₁).2]⟩
    intro a b ha hab hb
    rcases lt_or_eq_of_le hb with hb_lt | rfl
    · exact hlt1 ha hab hb_lt
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
        have hfull : ((Finset.range N).filter fun n ↦ 0 ≤ x n ∧ x n < 1) = Finset.range N :=
          Finset.filter_eq_self.mpr fun n _ ↦ hx n
        rw [hfull, Finset.card_range, div_self hNpos.ne', sub_zero]
      · have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub (hlt1 le_rfl ha_pos hab)
        rw [sub_zero] at hlim
        refine hlim.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
        have hrel := freq_Ico_one_sub hx hN1 a
        linarith
  · intro hud
    have hdisc := (isUniformlyDistributedIco_iff_tendsto_seqDiscrepancy hx).mp hud
    rw [isNormalBase2_iff_block_interval hα]
    intro k hk a b hab
    rw [Metric.tendsto_atTop] at hdisc ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hdisc ε hε
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hlt := hN₀ N ((le_max_left _ _).trans hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqDiscrepancy_nonneg x N)] at hlt
    rw [Real.dist_eq]
    exact (abs_block_freq_sub_le_seqDiscrepancy hα ((le_max_right _ _).trans hN) k hab).trans_lt hlt

/-- A real number $\alpha \in [0, 1)$ is normal in base $2$ if and only if the discrepancy
`seqDiscrepancy` of $(\{2^n \alpha\})_{n \ge 0}$ tends to $0$ as $N \to \infty$. -/
theorem isNormalBase2_iff_tendsto_seqDiscrepancy {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    IsNormalBase2 α ↔
      Filter.Tendsto (seqDiscrepancy (fun n ↦ Int.fract ((2 : ℝ) ^ n * α)))
        Filter.atTop (nhds 0) :=
  (isNormalBase2_iff_isUniformlyDistributedIco hα).trans
    (isUniformlyDistributedIco_iff_tendsto_seqDiscrepancy fun _ ↦
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)

/-! ### 5. Direct elementary logarithmic discrepancy lower bound -/

private lemma fract_two_pow_add_mul (α : ℝ) (m j : ℕ) :
    Int.fract ((2 : ℝ) ^ (m + j) * α) =
      Int.fract ((2 : ℝ) ^ j * Int.fract ((2 : ℝ) ^ m * α)) := by
  have hexp : (2 : ℝ) ^ (m + j) * α =
      (2 : ℝ) ^ j * Int.fract ((2 : ℝ) ^ m * α) +
        (((2 : ℤ) ^ j * ⌊(2 : ℝ) ^ m * α⌋ : ℤ) : ℝ) := by
    have hdecomp := Int.floor_add_fract ((2 : ℝ) ^ m * α)
    calc (2 : ℝ) ^ (m + j) * α
        = (2 : ℝ) ^ j * ((2 : ℝ) ^ m * α) := by rw [pow_add]; ring
      _ = (2 : ℝ) ^ j * ((⌊(2 : ℝ) ^ m * α⌋ : ℝ) + Int.fract ((2 : ℝ) ^ m * α)) := by rw [hdecomp]
      _ = (2 : ℝ) ^ j * Int.fract ((2 : ℝ) ^ m * α) +
            (((2 : ℤ) ^ j * ⌊(2 : ℝ) ^ m * α⌋ : ℤ) : ℝ) := by push_cast; ring
  rw [hexp, Int.fract_add_intCast]

/-- Direct elementary discrepancy lower bound for binary Bernoulli orbits: for every
$\alpha \in \mathbb{R}$, the discrepancy $D_N$ of $(\{2^n \alpha\})_{n \ge 0}$ satisfies
$D_N \ge (16 \log 2)^{-1} (\log N) / N$ for infinitely many $N$. -/
theorem frequently_log_div_le_seqDiscrepancy_fract_two_pow (α : ℝ) :
    ∃ᶠ N : ℕ in Filter.atTop,
      (1 / (16 * Real.log 2)) * Real.log (N : ℝ) / (N : ℝ) ≤
        seqDiscrepancy (fun n ↦ Int.fract ((2 : ℝ) ^ n * α)) N := by
  rw [Filter.frequently_atTop]
  intro N₀
  let x (n : ℕ) : ℝ := Int.fract ((2 : ℝ) ^ n * α)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c : ℝ := 1 / (16 * Real.log 2)
  have hc_pos : 0 < c := by positivity
  let N₁ : ℕ := max N₀ 2
  let L : ℕ := N₁ + 2
  let M : ℕ := 2 ^ (2 * L)
  have hL_lt_pow : L < 2 ^ L := Nat.lt_two_pow_self
  have hpowL_le_M : 2 ^ L ≤ M := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hN₀_le_M : N₀ ≤ M := by have : N₀ ≤ N₁ := le_max_left _ _; omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hc_logM : c * Real.log (M : ℝ) = (L : ℝ) / 8 := by
    have hMcast : (M : ℝ) = (2 : ℝ) ^ (2 * L) := by dsimp [M]; push_cast; rfl
    rw [hMcast, Real.log_pow]; dsimp [c]; push_cast; field_simp [hlog2.ne']; ring
  by_cases hM_big : c * Real.log (M : ℝ) ≤ (M : ℝ) * seqDiscrepancy x M
  · exact ⟨M, hN₀_le_M, (div_le_iff₀ hM_pos).mpr (by linarith)⟩
  · push Not at hM_big
    rw [hc_logM] at hM_big
    let S : Finset ℕ := (Finset.range M).filter fun n ↦ 0 ≤ x n ∧ x n < 1 / (2 : ℝ) ^ L
    have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have h1_2L_le : 1 / (2 : ℝ) ^ L ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) h2L_pos.le
    have hdisc_M := abs_div_card_filter_Ico_sub_le_seqDiscrepancy x M
      0 (1 / (2 : ℝ) ^ L) le_rfl (by positivity) h1_2L_le
    have hM_div : (M : ℝ) * (1 / (2 : ℝ) ^ L - 0) = (2 : ℝ) ^ L := by
      have hM_sq : (M : ℝ) = (2 : ℝ) ^ L * (2 : ℝ) ^ L := by
        dsimp [M]; rw [two_mul, pow_add]; push_cast; rfl
      rw [sub_zero, hM_sq]; field_simp [h2L_pos.ne']
    have hcard_gt : N₁ < S.card := by
      have hlow : (S.card : ℝ) / (M : ℝ) - (1 / (2 : ℝ) ^ L - 0) ≥ -seqDiscrepancy x M :=
        (abs_le.mp hdisc_M).1
      have hmul := mul_le_mul_of_nonneg_left hlow hM_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hM_pos.ne', hM_div, mul_neg] at hmul
      have hpow_ge : 2 * N₁ + 4 ≤ 2 ^ L := by
        have hstep : N₁ + 2 ≤ 2 ^ (N₁ + 1) := Nat.succ_le_of_lt Nat.lt_two_pow_self
        have h2L : 2 ^ L = 2 * 2 ^ (N₁ + 1) := by
          dsimp [L]; rw [show N₁ + 2 = (N₁ + 1) + 1 by omega, pow_succ, mul_comm]
        omega
      have hpow_ge_R : 2 * (N₁ : ℝ) + 4 ≤ (2 : ℝ) ^ L := by exact_mod_cast hpow_ge
      have hLR : (L : ℝ) = (N₁ : ℝ) + 2 := by dsimp [L]; push_cast; rfl
      have hgtR : (N₁ : ℝ) < (S.card : ℝ) := by linarith
      exact_mod_cast hgtR
    have hex_m : ∃ m ∈ S, N₁ ≤ m := by
      by_contra hno; push Not at hno
      have hsub : S ⊆ Finset.range N₁ := fun m hm ↦ Finset.mem_range.mpr (hno m hm)
      have hle : S.card ≤ N₁ := (Finset.card_le_card hsub).trans_eq (Finset.card_range N₁)
      omega
    obtain ⟨m, hmS, hN₁_le_m⟩ := hex_m
    obtain ⟨hm_range, _, hxm_lt⟩ := Finset.mem_filter.mp hmS
    have hm_lt_M : m < M := Finset.mem_range.mp hm_range
    have hhalf_run (j : ℕ) (hj : j < L) : 0 ≤ x (m + j) ∧ x (m + j) < 1 / 2 := by
      have hxm0 : 0 ≤ x m := Int.fract_nonneg _
      have hprod_nonneg : 0 ≤ (2 : ℝ) ^ j * x m := by positivity
      have hprod_lt_half : (2 : ℝ) ^ j * x m < 1 / 2 := by
        have hj_pow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (L - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hpow_split : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by
          conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ, mul_comm]
        calc (2 : ℝ) ^ j * x m
            < (2 : ℝ) ^ j * (1 / (2 : ℝ) ^ L) := mul_lt_mul_of_pos_left hxm_lt (by positivity)
          _ ≤ (2 : ℝ) ^ (L - 1) * (1 / (2 : ℝ) ^ L) :=
              mul_le_mul_of_nonneg_right hj_pow (by positivity)
          _ = 1 / 2 := by rw [hpow_split]; field_simp [show (2 : ℝ) ^ (L - 1) ≠ 0 by positivity]
      have hfract : x (m + j) = (2 : ℝ) ^ j * x m := by
        dsimp [x]; rw [fract_two_pow_add_mul, Int.fract_eq_self.mpr ⟨hprod_nonneg, by linarith⟩]
      exact ⟨Int.fract_nonneg _, by linarith⟩
    let H (K : ℕ) : ℕ := ((Finset.range K).filter fun n ↦ 0 ≤ x n ∧ x n < 1 / 2).card
    have hH_add : H (m + L) = H m + L := by
      have hunion : Finset.range (m + L) = Finset.range m ∪ Finset.Ico m (m + L) := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range m) (Finset.Ico m (m + L)) :=
        Finset.disjoint_left.mpr fun n h1 h2 ↦ by
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      have hIco_all : ((Finset.Ico m (m + L)).filter fun n ↦ 0 ≤ x n ∧ x n < 1 / 2) =
          Finset.Ico m (m + L) :=
        Finset.filter_eq_self.mpr fun n hn ↦ by
          rw [Finset.mem_Ico] at hn
          simpa only [show m + (n - m) = n by omega] using hhalf_run (n - m) (by omega)
      dsimp only [H]
      rw [hunion, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), hIco_all,
        Nat.card_Ico, Nat.add_sub_cancel_left]
    let Δ (K : ℕ) : ℝ := (H K : ℝ) - (K : ℝ) / 2
    have hΔ_diff : Δ (m + L) - Δ m = (L : ℝ) / 2 := by
      dsimp only [Δ]; rw [hH_add]; push_cast; ring
    have hmax_Δ : (L : ℝ) / 4 ≤ |Δ m| ∨ (L : ℝ) / 4 ≤ |Δ (m + L)| := by
      by_contra hboth; push Not at hboth
      have htri := abs_sub_le (Δ (m + L)) 0 (Δ m)
      rw [sub_zero, zero_sub, abs_neg, hΔ_diff, abs_of_nonneg (by positivity)] at htri
      linarith [hboth.1, hboth.2]
    have hfinish (K : ℕ) (hN₀K : N₀ ≤ K) (h1K : 1 ≤ K) (hKU : K ≤ M + L)
        (hΔK : (L : ℝ) / 4 ≤ |Δ K|) :
        ∃ N : ℕ, N ≥ N₀ ∧ c * Real.log (N : ℝ) / (N : ℝ) ≤ seqDiscrepancy x N := by
      have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr h1K
      have hKU_pow : K ≤ 2 ^ (4 * L) := by
        have hML : M + L ≤ 2 ^ (2 * L + 1) := by rw [pow_succ]; dsimp [M]; omega
        have hexp_le : 2 ^ (2 * L + 1) ≤ 2 ^ (4 * L) :=
          Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
        omega
      have hlogK : c * Real.log (K : ℝ) ≤ (L : ℝ) / 4 := by
        have hK_le_R : (K : ℝ) ≤ (2 : ℝ) ^ (4 * L) := by exact_mod_cast hKU_pow
        have hlog_le : Real.log (K : ℝ) ≤ (4 * L : ℕ) * Real.log 2 := by
          simpa only [Real.log_pow] using Real.log_le_log hKpos hK_le_R
        refine (mul_le_mul_of_nonneg_left hlog_le hc_pos.le).trans_eq ?_
        dsimp [c]; push_cast; field_simp [hlog2.ne']; ring
      have hΔ_disc : |Δ K| ≤ (K : ℝ) * seqDiscrepancy x K := by
        have hhalf := abs_div_card_filter_Ico_sub_le_seqDiscrepancy x K
          0 (1 / 2) le_rfl (by norm_num) (by norm_num)
        set hK : ℝ := (H K : ℝ)
        have hrew : hK / (K : ℝ) - (1 / 2 - 0) = Δ K / (K : ℝ) := by
          dsimp [Δ, hK]; field_simp [hKpos.ne']; ring
        rw [hrew, abs_div, abs_of_pos hKpos, div_le_iff₀ hKpos] at hhalf
        linarith
      exact ⟨K, hN₀K, (div_le_iff₀ hKpos).mpr (by linarith)⟩
    have hN₀_m : N₀ ≤ m := (le_max_left N₀ 2).trans hN₁_le_m
    have h1_m : 1 ≤ m := by have := le_max_right N₀ 2; omega
    rcases hmax_Δ with hΔm | hΔmL
    · exact hfinish m hN₀_m h1_m (by omega) hΔm
    · exact hfinish (m + L) (by omega) (by omega) (by omega) hΔmL

/-- Existence of an absolute constant $c > 0$ such that for every $\alpha \in \mathbb{R}$,
$D_N(\{2^n \alpha\}) \ge c (\log N) / N$ holds for infinitely many $N$. -/
theorem exists_pos_forall_frequently_log_div_le_seqDiscrepancy_fract_two_pow :
    ∃ c > 0, ∀ α : ℝ, ∃ᶠ N : ℕ in Filter.atTop,
      c * Real.log (N : ℝ) / (N : ℝ) ≤
        seqDiscrepancy (fun n ↦ Int.fract ((2 : ℝ) ^ n * α)) N :=
  ⟨1 / (16 * Real.log 2), div_pos one_pos (mul_pos (by norm_num) (Real.log_pos one_lt_two)),
    frequently_log_div_le_seqDiscrepancy_fract_two_pow⟩

end Papers.arxiv_2205_01566
