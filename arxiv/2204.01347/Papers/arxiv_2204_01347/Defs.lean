module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Zhenlu Wang, "Integrality and
   some evaluations of odd multiple harmonic sums", arXiv:2204.01347v1,
   https://arxiv.org/abs/2204.01347v1. Original paper copyright (c) 2022 Zhonghua Li, Zhenlu Wang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Basic.Real.Basic
public import PaperLib.NumberTheory.Harmonic.Defs
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for `arXiv:2204.01347v1`

Shared definitions and basic API for Zhonghua Li and Zhenlu Wang,
*Integrality and some evaluations of odd multiple harmonic sums* (`arXiv:2204.01347v1`).

## Main definitions

- `Papers.arxiv_2204_01347.mhs`: multiple harmonic sum $H_n(s_1, \dots, s_r)$.
- `Papers.arxiv_2204_01347.mshs`: multiple harmonic star sum $H_n^\star(s_1, \dots, s_r)$.
- `Papers.arxiv_2204_01347.oddMHS`: odd multiple harmonic sum
  $\overline{H}_n(s_1, \dots, s_r)$.
- `Papers.arxiv_2204_01347.oddMsHS`: odd multiple harmonic star sum
  $\overline{H}_n^\star(s_1, \dots, s_r)$.
- `Papers.arxiv_2204_01347.weight`: weight $\mathrm{wt}(\mathbf{s}) = \sum_j s_j$.
- `Papers.arxiv_2204_01347.oddAltMHS`: odd alternating multiple harmonic sum on
  `MultipleZeta.SignedIndex`.
- `Papers.arxiv_2204_01347.TupleGE`: the partial-order comparison $\mathbf{s} \ge \mathbf{t}$
  (Section 2, Definition 2.1).
- `Papers.arxiv_2204_01347.setB`, `Papers.arxiv_2204_01347.setA`,
  `Papers.arxiv_2204_01347.nTable`: prime-interval sets $B_r, A_r$ and table of $n_r$.
- `Papers.arxiv_2204_01347.oddRisingSum`, `Papers.arxiv_2204_01347.altHarmonic`:
  auxiliary sums $G_{m,n}$ and $H_n(\overline{s})$ from Section 3.
-/

public section

namespace Papers.arxiv_2204_01347

open Finset BigOperators

/-! ### 1. Multiple Harmonic Sums and Odd Variants -/

/-- Multiple harmonic sum $H_n(s_1, \dots, s_r) = \sum_{1 \le k_1 < \dots < k_r \le n}
\prod_{j=1}^r k_j^{-s_j}$. -/
def mhs (n : ℕ) {r : ℕ} (s : Fin r → ℕ) : ℚ :=
  ∑ k : {k : Fin r → Fin n // StrictMono k},
    ∏ j : Fin r, (1 : ℚ) / (((k.1 j : ℕ) + 1 : ℚ) ^ (s j))

theorem mhs_def (n : ℕ) {r : ℕ} (s : Fin r → ℕ) :
    mhs n s = ∑ k : {k : Fin r → Fin n // StrictMono k},
      ∏ j : Fin r, (1 : ℚ) / (((k.1 j : ℕ) + 1 : ℚ) ^ (s j)) := by rfl

/-- Multiple harmonic star sum $H_n^\star(s_1, \dots, s_r) =
\sum_{1 \le k_1 \le \dots \le k_r \le n} \prod_{j=1}^r k_j^{-s_j}$. -/
def mshs (n : ℕ) {r : ℕ} (s : Fin r → ℕ) : ℚ :=
  ∑ k : {k : Fin r → Fin n // Monotone k},
    ∏ j : Fin r, (1 : ℚ) / (((k.1 j : ℕ) + 1 : ℚ) ^ (s j))

theorem mshs_def (n : ℕ) {r : ℕ} (s : Fin r → ℕ) :
    mshs n s = ∑ k : {k : Fin r → Fin n // Monotone k},
      ∏ j : Fin r, (1 : ℚ) / (((k.1 j : ℕ) + 1 : ℚ) ^ (s j)) := by rfl

/-- Odd multiple harmonic sum $\overline{H}_n(s_1, \dots, s_r) =
\sum_{0 \le k_1 < \dots < k_r \le n-1} \prod_{j=1}^r (2 k_j + 1)^{-s_j}$. -/
def oddMHS (n : ℕ) {r : ℕ} (s : Fin r → ℕ) : ℚ :=
  ∑ k : {k : Fin r → Fin n // StrictMono k},
    ∏ j : Fin r, (1 : ℚ) / ((2 * (k.1 j : ℕ) + 1 : ℚ) ^ (s j))

theorem oddMHS_def (n : ℕ) {r : ℕ} (s : Fin r → ℕ) :
    oddMHS n s = ∑ k : {k : Fin r → Fin n // StrictMono k},
      ∏ j : Fin r, (1 : ℚ) / ((2 * (k.1 j : ℕ) + 1 : ℚ) ^ (s j)) := by rfl

/-- Odd multiple harmonic star sum $\overline{H}_n^\star(s_1, \dots, s_r) =
\sum_{0 \le k_1 \le \dots \le k_r \le n-1} \prod_{j=1}^r (2 k_j + 1)^{-s_j}$. -/
def oddMsHS (n : ℕ) {r : ℕ} (s : Fin r → ℕ) : ℚ :=
  ∑ k : {k : Fin r → Fin n // Monotone k},
    ∏ j : Fin r, (1 : ℚ) / ((2 * (k.1 j : ℕ) + 1 : ℚ) ^ (s j))

theorem oddMsHS_def (n : ℕ) {r : ℕ} (s : Fin r → ℕ) :
    oddMsHS n s = ∑ k : {k : Fin r → Fin n // Monotone k},
      ∏ j : Fin r, (1 : ℚ) / ((2 * (k.1 j : ℕ) + 1 : ℚ) ^ (s j)) := by rfl

/-- Weight $\mathrm{wt}(\mathbf{s}) = \sum_{j=1}^r s_j$. -/
def weight {r : ℕ} (s : Fin r → ℕ) : ℕ :=
  ∑ j : Fin r, s j

theorem weight_def {r : ℕ} (s : Fin r → ℕ) :
    weight s = ∑ j : Fin r, s j := by rfl

/-- Rational sign of a `MultipleZeta.SignedIndex` (`1` for `pos`, `-1` for `neg`). -/
def signedIndexSgnQ : MultipleZeta.SignedIndex → ℚ
  | .pos _ => 1
  | .neg _ => -1

@[simp]
theorem signedIndexSgnQ_pos (s : ℕ+) :
    signedIndexSgnQ (.pos s) = 1 := by rfl

@[simp]
theorem signedIndexSgnQ_neg (s : ℕ+) :
    signedIndexSgnQ (.neg s) = -1 := by rfl

@[simp]
theorem cast_signedIndexSgnQ (x : MultipleZeta.SignedIndex) :
    (signedIndexSgnQ x : ℝ) = x.sgn := by
  cases x <;> simp

/-- Odd alternating multiple harmonic sum
$\overline{H}_n(s_1, \dots, s_r) = \sum_{0 \le k_1 < \dots < k_r \le n-1}
\prod_{j=1}^r \mathrm{sgn}(s_j)^{k_j} / (2 k_j + 1)^{|s_j|}$. -/
def oddAltMHS (n : ℕ) {r : ℕ} (s : Fin r → MultipleZeta.SignedIndex) : ℚ :=
  ∑ k : {k : Fin r → Fin n // StrictMono k},
    ∏ j : Fin r, (signedIndexSgnQ (s j)) ^ (k.1 j : ℕ) /
      ((2 * (k.1 j : ℕ) + 1 : ℚ) ^ (s j).abs)

theorem oddAltMHS_def (n : ℕ) {r : ℕ} (s : Fin r → MultipleZeta.SignedIndex) :
    oddAltMHS n s = ∑ k : {k : Fin r → Fin n // StrictMono k},
      ∏ j : Fin r, (signedIndexSgnQ (s j)) ^ (k.1 j : ℕ) /
        ((2 * (k.1 j : ℕ) + 1 : ℚ) ^ (s j).abs) := by rfl

theorem oddAltMHS_cast_real (n : ℕ) {r : ℕ} (s : Fin r → MultipleZeta.SignedIndex) :
    (oddAltMHS n s : ℝ) = ∑ k : {k : Fin r → Fin n // StrictMono k},
      ∏ j : Fin r, (s j).sgn ^ (k.1 j : ℕ) /
        ((2 * (k.1 j : ℕ) + 1 : ℝ) ^ (s j).abs) := by
  rw [oddAltMHS_def]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [cast_signedIndexSgnQ]

/-! ### 2. Tuple Comparison, Prime-Interval Sets, and Section 3 Sums -/

/-- Comparison $\mathbf{s} \ge \mathbf{t}$ of $r$-tuples:
$\mathrm{wt}(\mathbf{s}) \ge \mathrm{wt}(\mathbf{t})$ and there exists
$0 \le l \le r - 1$ with $s_j \le t_j$ for $j < l$ and $s_j \ge t_j$ for $j \ge l$. -/
def TupleGE {r : ℕ} (s t : Fin r → ℕ) : Prop :=
  weight t ≤ weight s ∧
    ∃ l : ℕ, l < r ∧
      (∀ j : Fin r, (j : ℕ) < l → s j ≤ t j) ∧
      (∀ j : Fin r, l ≤ (j : ℕ) → t j ≤ s j)

theorem tupleGE_iff {r : ℕ} (s t : Fin r → ℕ) :
    TupleGE s t ↔ weight t ≤ weight s ∧
      ∃ l : ℕ, l < r ∧
        (∀ j : Fin r, (j : ℕ) < l → s j ≤ t j) ∧
        (∀ j : Fin r, l ≤ (j : ℕ) → t j ≤ s j) := by rfl

/-- The prime-interval set $B_r = \bigcup_{p \in \mathbb{P}} (r p, (r + 1) p]$. -/
def setB (r : ℕ) : Set ℕ :=
  {m : ℕ | ∃ p : ℕ, p.Prime ∧ r * p < m ∧ m ≤ (r + 1) * p}

theorem mem_setB_iff {r m : ℕ} :
    m ∈ setB r ↔ ∃ p : ℕ, p.Prime ∧ r * p < m ∧ m ≤ (r + 1) * p := by rfl

/-- The prime-interval set $A_r = \bigcup_{p \in \mathbb{P}} [r p, (r + 1) p)$. -/
def setA (r : ℕ) : Set ℕ :=
  {m : ℕ | ∃ p : ℕ, p.Prime ∧ r * p ≤ m ∧ m < (r + 1) * p}

theorem mem_setA_iff {r m : ℕ} :
    m ∈ setA r ↔ ∃ p : ℕ, p.Prime ∧ r * p ≤ m ∧ m < (r + 1) * p := by rfl

/-- Shift identity between $B_r$ and $A_r$: $m + 1 \in B_r \iff m \in A_r$. -/
theorem succ_mem_setB_iff (r m : ℕ) : m + 1 ∈ setB r ↔ m ∈ setA r := by
  simp only [mem_setB_iff, mem_setA_iff]
  constructor <;> rintro ⟨p, hp, h1, h2⟩ <;> exact ⟨p, hp, by omega, by omega⟩

/-- Tabulated thresholds $n_r = \lfloor \max(\mathbb{N} \setminus B_r) / 2 \rfloor + 1$
for $1 \le r \le 20$. -/
@[expose] def nTable : ℕ → ℕ
  | 1 => 2
  | 2 => 12
  | 3 => 17
  | 4 => 59
  | 5 => 73
  | 6 => 112
  | 7 => 130
  | 8 => 213
  | 9 => 572
  | 10 => 636
  | 11 => 699
  | 12 => 763
  | 13 => 826
  | 14 => 1044
  | 15 => 1118
  | 16 => 1193
  | 17 => 1794
  | 18 => 2008
  | 19 => 2119
  | 20 => 2231
  | _ => 0

/-- Variant odd-rising-factorial sum
$G_{m,n} = \sum_{k=0}^{n-1} \frac{1}{(2k+1)(2k+2)\cdots(2k+m)}$. -/
def oddRisingSum (m n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, (1 : ℚ) / (∏ j ∈ Finset.range m, ((2 * k + j + 1 : ℕ) : ℚ))

theorem oddRisingSum_def (m n : ℕ) :
    oddRisingSum m n =
      ∑ k ∈ Finset.range n, (1 : ℚ) / (∏ j ∈ Finset.range m, ((2 * k + j + 1 : ℕ) : ℚ)) := by rfl

/-- Depth-one alternating harmonic sum $H_n(\overline{s}) = \sum_{k=1}^n (-1)^{k-1} / k^s$. -/
def altHarmonic (n s : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, (-1 : ℚ) ^ k / ((k + 1 : ℚ) ^ s)

theorem altHarmonic_def (n s : ℕ) :
    altHarmonic n s = ∑ k ∈ Finset.range n, (-1 : ℚ) ^ k / ((k + 1 : ℚ) ^ s) := by rfl

/-! ### 3. Basic Positivity, Depth-One, and Compatibility Lemmas -/

/-- The unique strictly monotone map `Fin 1 → Fin n` at a given index `k : Fin n`. -/
private def strictMonoFinOneEquiv (n : ℕ) :
    {k : Fin 1 → Fin n // StrictMono k} ≃ Fin n where
  toFun k := k.1 0
  invFun i := ⟨fun _ ↦ i, fun a b hab ↦ by omega⟩
  left_inv k := by
    ext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    rfl
  right_inv _ := rfl

private def monotoneFinOneEquiv (n : ℕ) :
    {k : Fin 1 → Fin n // Monotone k} ≃ Fin n where
  toFun k := k.1 0
  invFun i := ⟨fun _ ↦ i, fun _ _ _ ↦ le_rfl⟩
  left_inv k := by
    ext j
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    rfl
  right_inv _ := rfl

/-- Depth-one `oddMHS` agrees with `∑ k ∈ range n, 1 / (2k + 1)^s`. -/
theorem oddMHS_singleton (n s : ℕ) :
    oddMHS n ![s] = ∑ k ∈ Finset.range n, (1 : ℚ) / ((2 * k + 1 : ℚ) ^ s) := by
  rw [oddMHS_def]
  rw [Fintype.sum_equiv (strictMonoFinOneEquiv n) _
    (fun i : Fin n ↦ (1 : ℚ) / ((2 * (i : ℕ) + 1 : ℚ) ^ s))]
  · exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (1 : ℚ) / ((2 * k + 1 : ℚ) ^ s)) n
  · intro k
    simp [strictMonoFinOneEquiv]

/-- Depth-one `oddMsHS` agrees with depth-one `oddMHS`. -/
theorem oddMsHS_singleton (n s : ℕ) :
    oddMsHS n ![s] = oddMHS n ![s] := by
  rw [oddMsHS_def, oddMHS_singleton]
  rw [Fintype.sum_equiv (monotoneFinOneEquiv n) _
    (fun i : Fin n ↦ (1 : ℚ) / ((2 * (i : ℕ) + 1 : ℚ) ^ s))]
  · exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (1 : ℚ) / ((2 * k + 1 : ℚ) ^ s)) n
  · intro k
    simp [monotoneFinOneEquiv]

/-- Real cast of depth-one `oddMHS` agrees with `Harmonic.oddHarmonic`. -/
theorem oddMHS_singleton_cast_real (n s : ℕ) :
    (oddMHS n ![s] : ℝ) = Harmonic.oddHarmonic n (s : ℝ) := by
  rw [oddMHS_singleton, Harmonic.oddHarmonic_natCast_eq_sum_range]
  push_cast
  rfl

/-- Depth-one `mhs` agrees with `∑ k ∈ range n, 1 / (k + 1)^s`. -/
theorem mhs_singleton (n s : ℕ) :
    mhs n ![s] = ∑ k ∈ Finset.range n, (1 : ℚ) / ((k + 1 : ℚ) ^ s) := by
  rw [mhs_def]
  rw [Fintype.sum_equiv (strictMonoFinOneEquiv n) _
    (fun i : Fin n ↦ (1 : ℚ) / (((i : ℕ) + 1 : ℚ) ^ s))]
  · exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (1 : ℚ) / ((k + 1 : ℚ) ^ s)) n
  · intro k
    simp [strictMonoFinOneEquiv]

/-- Depth-one `oddAltMHS` on a positive index agrees with `oddMHS`. -/
theorem oddAltMHS_singleton_pos (n : ℕ) (s : ℕ+) :
    oddAltMHS n ![MultipleZeta.SignedIndex.pos s] = oddMHS n ![(s : ℕ)] := by
  rw [oddAltMHS_def, oddMHS_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  have hj : j = 0 := Fin.eq_zero j
  subst hj
  simp

/-- Depth-one `oddAltMHS` on a negative index equals
`∑ k ∈ range n, (-1)^k / (2k + 1)^s`. -/
theorem oddAltMHS_singleton_neg (n : ℕ) (s : ℕ+) :
    oddAltMHS n ![MultipleZeta.SignedIndex.neg s] =
      ∑ k ∈ Finset.range n, (-1 : ℚ) ^ k / ((2 * k + 1 : ℚ) ^ (s : ℕ)) := by
  rw [oddAltMHS_def]
  rw [Fintype.sum_equiv (strictMonoFinOneEquiv n) _
    (fun i : Fin n ↦ (-1 : ℚ) ^ (i : ℕ) / ((2 * (i : ℕ) + 1 : ℚ) ^ (s : ℕ)))]
  · exact Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ (-1 : ℚ) ^ k / ((2 * k + 1 : ℚ) ^ (s : ℕ))) n
  · intro k
    simp [strictMonoFinOneEquiv]

/-- Every summand of `oddMHS` is strictly positive. -/
private lemma oddMHS_term_pos {n r : ℕ} (s : Fin r → ℕ)
    (k : {k : Fin r → Fin n // StrictMono k}) :
    0 < ∏ j : Fin r, (1 : ℚ) / ((2 * (k.1 j : ℕ) + 1 : ℚ) ^ (s j)) :=
  Finset.prod_pos fun j _ ↦ by positivity

/-- For `r ≤ n`, `oddMHS n s` is strictly positive. -/
theorem oddMHS_pos {n r : ℕ} (hrn : r ≤ n) (s : Fin r → ℕ) :
    0 < oddMHS n s := by
  rw [oddMHS_def]
  let k0 : {k : Fin r → Fin n // StrictMono k} :=
    ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hrn⟩, fun a b hab ↦ hab⟩
  exact Finset.sum_pos' (fun k _ ↦ le_of_lt (oddMHS_term_pos s k))
    ⟨k0, Finset.mem_univ _, oddMHS_term_pos s k0⟩

/-- Monotonicity of `oddMHS` in the upper limit `n`. -/
theorem oddMHS_mono_n {n₁ n₂ r : ℕ} (h : n₁ ≤ n₂) (s : Fin r → ℕ) :
    oddMHS n₁ s ≤ oddMHS n₂ s := by
  rw [oddMHS_def, oddMHS_def]
  let f : {k : Fin r → Fin n₁ // StrictMono k} → {k : Fin r → Fin n₂ // StrictMono k} :=
    fun k ↦ ⟨fun j ↦ Fin.castLE h (k.1 j), fun a b hab ↦ k.2 hab⟩
  have hf : Function.Injective f := by
    intro k₁ k₂ hk
    ext j
    have hval := congr_arg (fun x : {k : Fin r → Fin n₂ // StrictMono k} ↦ (x.1 j : ℕ)) hk
    simpa [f] using hval
  calc
    ∑ k : {k : Fin r → Fin n₁ // StrictMono k},
        ∏ j : Fin r, (1 : ℚ) / ((2 * (k.1 j : ℕ) + 1 : ℚ) ^ (s j))
      = ∑ k ∈ Finset.univ.image f,
          ∏ j : Fin r, (1 : ℚ) / ((2 * (k.1 j : ℕ) + 1 : ℚ) ^ (s j)) := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ hf hab)]
            rfl
    _ ≤ ∑ k : {k : Fin r → Fin n₂ // StrictMono k},
          ∏ j : Fin r, (1 : ℚ) / ((2 * (k.1 j : ℕ) + 1 : ℚ) ^ (s j)) :=
        Finset.sum_le_univ_sum_of_nonneg fun k ↦ le_of_lt (oddMHS_term_pos s k)

/-- If `0 < q < 1` as a rational number, then `q` is not an integer. -/
theorem not_isInt_of_pos_lt_one {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ ∃ m : ℤ, (m : ℚ) = q := by
  rintro ⟨m, rfl⟩
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hq0
  have hm1 : m < (1 : ℤ) := by exact_mod_cast hq1
  omega

/-- Cast characterization of integrality from `ℚ` to `ℝ`. -/
theorem isInt_rat_iff_real (q : ℚ) :
    (∃ m : ℤ, (m : ℚ) = q) ↔ (∃ m : ℤ, (m : ℝ) = (q : ℝ)) := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m, by norm_cast⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by exact_mod_cast hm⟩

end Papers.arxiv_2204_01347
