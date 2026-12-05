module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentina N. Aleeva, Rifkhat Zh. Aleev,
   "Parallelism Resource of Numerical Algorithms. Version 1", arXiv:2207.11915 (v1),
   https://arxiv.org/abs/2207.11915. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Papers.arxiv_2207_11915.JacobiGridWidth
import Mathlib.Tactic

/-!
# Exact Width, Mixed-Radix Representation, and Increment Laws of the Jacobi Grid Method

This module formalizes Subsection 3.3.4 (from the canonical width definition through Lemma 7,
Table 1, Lemma 8, Proposition 3, and Corollary 1) of Valentina N. Aleeva and Rifkhat Zh. Aleev,
*"Parallelism Resource of Numerical Algorithms. Version 1"* (`arXiv:2207.11915v1`), under standard
Lean axioms: the idealized canonical width recurrence $P_{\mathcal{J}}(KJ)$ of the five-point
Jacobi grid algorithm $\mathcal{J}$ defined via stage-and-level maximization over
`jacobiStageTotalOps`, its closed-form floor-sum identity, exact recurrence formulas for stages
$p \in \{2, 3\}$ ($KJ \le 255$) and stages $p \ge 4$ ($KJ \ge 256$), the mixed-radix
representation of $KJ$, the four-case unit-increment formula for $P_{\mathcal{J}}(KJ + 1)$, and
global strict monotonicity of $P_{\mathcal{J}}$. See `JacobiGridWidth` for the exact syntactic
operation-deduplicated width `algOpWidthWN` of `jacobiGridQDetRep` and the non-power-of-two /
boundary-collapse counterexamples to the idealized recurrence.

## Main declarations

- `Papers.«arxiv-2207.11915».jacobiWidth`, `Papers.«arxiv-2207.11915».jacobiWidth_def`,
  `Papers.«arxiv-2207.11915».jacobiStageTotalOps_le_jacobiWidth`,
  `Papers.«arxiv-2207.11915».jacobiWidth_eq_sup_of_ge`,
  `Papers.«arxiv-2207.11915».jacobiWidth_eq_of_lt`: idealized canonical width
  $P_{\mathcal{J}}(KJ)$ defined as the supremum of `jacobiStageTotalOps` over active stages and
  levels, its floor-sum evaluation $5KJ + \sum_{i=0}^{KJ-1} \lfloor KJ / (8 \times 32^i) \rfloor$,
  global stage bound, and stabilization formula.
- `Papers.«arxiv-2207.11915».stop_stage_two_iff`,
  `Papers.«arxiv-2207.11915».jacobiWidth_of_le_seven`,
  `Papers.«arxiv-2207.11915».stop_stage_three_iff`,
  `Papers.«arxiv-2207.11915».jacobiWidth_of_le_twoFiftyFive`,
  `Papers.«arxiv-2207.11915».jacobiWidth_table_one`,
  `Papers.«arxiv-2207.11915».jacobiWidth_strictMonoOn_twoFiftyFive`: Lemma 7 and Table 1 for
  $p \in \{2, 3\}$ and $KJ \in \{1, \dots, 255\}$.
- `Papers.«arxiv-2207.11915».jacobiOpsVEarlier_v1_eq_one_iff`,
  `Papers.«arxiv-2207.11915».stop_stage_ge_four_iff`,
  `Papers.«arxiv-2207.11915».div_eight_mul_pow_thirtyTwo_eq_iff`,
  `Papers.«arxiv-2207.11915».jacobiWidth_stage_ge_four`: Lemma 8 for stopping stage $p \ge 4$.
- `Papers.«arxiv-2207.11915».jacobiRadixSum`, `Papers.«arxiv-2207.11915».IsJacobiRadixRepr`,
  `Papers.«arxiv-2207.11915».jacobiC`, `Papers.«arxiv-2207.11915».jacobiC_top`,
  `Papers.«arxiv-2207.11915».jacobiC_pred`,
  `Papers.«arxiv-2207.11915».jacobiWidth_eq_add_sum_jacobiC`,
  `Papers.«arxiv-2207.11915».exists_jacobiRadixSum_of_ge_twoFiftySix`: Proposition 3 mixed-radix
  representation of $KJ \ge 256$ and closed-form width $P_{\mathcal{J}}(KJ) = 5KJ + \sum c_i$.
- `Papers.«arxiv-2207.11915».jacobiWidth_succ_case1`,
  `Papers.«arxiv-2207.11915».jacobiWidth_succ_case2`,
  `Papers.«arxiv-2207.11915».jacobiWidth_succ_case3`,
  `Papers.«arxiv-2207.11915».jacobiWidth_succ_case4`,
  `Papers.«arxiv-2207.11915».jacobiWidth_add_five_le_succ`,
  `Papers.«arxiv-2207.11915».jacobiWidth_strictMono`: Corollary 1 four-case unit-increment formula
  for $P_{\mathcal{J}}(KJ + 1)$ and global strict monotonicity of $P_{\mathcal{J}}$.

## Source correspondence

- Subsection 3.3.4, Lemma 7 (`\label{l:p23}`) and Table 1 (`\label{t:p23}`, lines 1319–1414 of
  `AleevaAleevV1.tex`): `jacobiWidth`, `jacobiWidth_def`,
  `jacobiStageTotalOps_le_jacobiWidth`, `div_two_eq_one_iff`, `div_four_eq_one_iff`,
  `stop_stage_two_iff`, `jacobiWidth_of_le_seven`, `div_eight_eq_one_iff`,
  `div_sixteen_eq_one_iff`, `div_thirtyTwo_eq_one_iff`, `div_sixtyFour_eq_one_iff`,
  `div_oneTwentyEight_eq_one_iff`, `stop_stage_three_iff`, `div_eight_eq_iff`,
  `jacobiWidth_of_le_twoFiftyFive`, `jacobiWidth_table_one`,
  `jacobiWidth_strictMonoOn_twoFiftyFive`.
- Subsection 3.3.4, Lemma 8 (`\label{l:p4}`, lines 1415–1460): `jacobiOpsVEarlier_v1_eq_one_iff`,
  `stop_stage_ge_four_iff`, `div_eight_mul_pow_thirtyTwo_eq_iff`, `jacobiWidth_stage_ge_four`.
- Subsection 3.3.4, Proposition 3 (`\label{p:wJg}`, equation `\label{wJg}`, lines 1462–1521):
  `jacobiRadixSum`, `IsJacobiRadixRepr`, `jacobiC`, `jacobiC_top`, `jacobiC_pred`,
  `jacobiRadixSum_bounds`, `jacobiRadixSum_div`, `jacobiWidth_eq_add_sum_jacobiC`,
  `exists_jacobiRadixSum_of_ge_twoFiftySix`.
- Subsection 3.3.4, Corollary 1 (`\label{c:inc}`, lines 1523–1662): `jacobiWidth_succ_case1`,
  `jacobiWidth_succ_case2`, `jacobiWidth_succ_case3`, `jacobiWidth_succ_case4`,
  `jacobiWidth_add_five_le_succ`, `jacobiWidth_strictMono`.
-/

@[expose] public section

namespace Papers.arxiv_2207_11915

open scoped BigOperators

/-! ### Stage-and-Level Maximization Definition of $P_{\mathcal{J}}(KJ)$ -/

/-- Idealized canonical width recurrence $P_{\mathcal{J}}(m)$ of the Jacobi grid algorithm
$\mathcal{J}$ as a function of grid size $m = KJ$, defined as the maximum of the idealized
§3.3.4 stage count `jacobiStageTotalOps m p l` across active stages $p \in \{2, \dots, m + 2\}$
and stage nesting levels $l \in \{1, 2, 3, 4, 5\}$ (neglecting boundary-zero collapse and floor
vs. ceiling rounding in `doublingChain`; see `JacobiGridWidth`). -/
def jacobiWidth (m : ℕ) : ℕ :=
  Finset.sup (Finset.Icc 2 (m + 2) ×ˢ Finset.Icc 1 5)
    (fun pl ↦ jacobiStageTotalOps m pl.1 pl.2)

private theorem lt_eight_mul_pow_thirtyTwo_self (i : ℕ) : i < 8 * 32 ^ i := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    have hpos : 1 ≤ 32 ^ i := Nat.one_le_pow i 32 (by norm_num)
    rw [pow_succ]; omega

/-- Closed-form floor-sum evaluation of `jacobiWidth`: maximizing `jacobiStageTotalOps m p l` over
$p \in \{2, \dots, m + 2\}$ and $l \in \{1, \dots, 5\}$ attains its maximum at $(p, l) =
(m + 2, 1)$, yielding $P_{\mathcal{J}}(m) = 5m + \sum_{i=0}^{m-1} \lfloor m / (8 \times 32^i)
\rfloor$. -/
theorem jacobiWidth_def (m : ℕ) :
    jacobiWidth m = 5 * m + ∑ i ∈ Finset.range m, m / (8 * 32 ^ i) := by
  apply le_antisymm
  · rw [jacobiWidth, Finset.sup_le_iff]
    rintro ⟨p, l⟩ hpl
    rw [Finset.mem_product] at hpl
    have hp : 2 ≤ p ∧ p ≤ m + 2 := Finset.mem_Icc.mp hpl.1
    calc
      jacobiStageTotalOps m p l ≤ jacobiStageTotalOps m p 1 :=
        jacobiStageTotalOps_le_one m p l hpl.2
      _ = 5 * m + ∑ i ∈ Finset.range (p - 2), m / (8 * 32 ^ i) := by
        rw [jacobiStageTotalOps_one, jacobiStageWidth_def]
      _ ≤ 5 * m + ∑ i ∈ Finset.range m, m / (8 * 32 ^ i) :=
        Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) _
  · have hmem : (m + 2, 1) ∈ Finset.Icc 2 (m + 2) ×ˢ Finset.Icc 1 5 := by simp
    have hle : jacobiStageTotalOps m (m + 2) 1 ≤ jacobiWidth m :=
      Finset.le_sup (f := fun pl : ℕ × ℕ ↦ jacobiStageTotalOps m pl.1 pl.2) hmem
    rw [jacobiStageTotalOps_one, jacobiStageWidth_def, Nat.add_sub_cancel] at hle
    exact hle

/-- Fundamental stabilization formula for `jacobiWidth`: for any $N$ such that
$m < 8 \times 32^N$, all terms with $i \ge N$ vanish and
$P_{\mathcal{J}}(m) = 5m + \sum_{i=0}^{N-1} \lfloor m / (8 \times 32^i) \rfloor$. -/
theorem jacobiWidth_eq_of_lt (m N : ℕ) (hN : m < 8 * 32 ^ N) :
    jacobiWidth m = 5 * m + ∑ i ∈ Finset.range N, m / (8 * 32 ^ i) := by
  rw [jacobiWidth_def]; congr 1
  rcases le_total N m with hNm | hmN
  · symm
    refine Finset.sum_subset (Finset.range_mono hNm) fun i hi hni => ?_
    rw [Finset.mem_range] at hi hni; push Not at hni
    exact Nat.div_eq_of_lt (lt_of_lt_of_le hN
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by norm_num) hni)))
  · refine Finset.sum_subset (Finset.range_mono hmN) fun i hi hmi => ?_
    rw [Finset.mem_range] at hi hmi; push Not at hmi
    exact Nat.div_eq_of_lt (lt_of_le_of_lt hmi (lt_eight_mul_pow_thirtyTwo_self i))

/-- Every stage $p$ and stage nesting level $l \in \{1, 2, 3, 4, 5\}$ executes at most
`jacobiWidth m` parallel operations, confirming that stages $p > m + 2$ never exceed
`jacobiWidth m`. -/
theorem jacobiStageTotalOps_le_jacobiWidth (m p l : ℕ) (hl : l ∈ Finset.Icc 1 5) :
    jacobiStageTotalOps m p l ≤ jacobiWidth m := by
  calc
    jacobiStageTotalOps m p l ≤ jacobiStageTotalOps m p 1 :=
      jacobiStageTotalOps_le_one m p l hl
    _ = 5 * m + ∑ i ∈ Finset.range (p - 2), m / (8 * 32 ^ i) := by
      rw [jacobiStageTotalOps_one, jacobiStageWidth_def]
    _ ≤ jacobiWidth m := by
      rcases le_or_gt (p - 2) m with hle | hgt
      · rw [jacobiWidth_def]
        exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.range_mono hle)) _
      · have hlt : m < 8 * 32 ^ (p - 2) :=
          lt_trans hgt (lt_eight_mul_pow_thirtyTwo_self (p - 2))
        rw [jacobiWidth_eq_of_lt m (p - 2) hlt]

/-- Stage-horizon invariance: maximizing `jacobiStageTotalOps m p l` up to any stage bound
$P \ge m + 2$ yields `jacobiWidth m`. -/
theorem jacobiWidth_eq_sup_of_ge (m P : ℕ) (hP : m + 2 ≤ P) :
    Finset.sup (Finset.Icc 2 P ×ˢ Finset.Icc 1 5)
      (fun pl ↦ jacobiStageTotalOps m pl.1 pl.2) = jacobiWidth m := by
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    rintro ⟨p, l⟩ hpl
    rw [Finset.mem_product] at hpl
    exact jacobiStageTotalOps_le_jacobiWidth m p l hpl.2
  · exact Finset.sup_mono (Finset.product_subset_product_left (Finset.Icc_subset_Icc_right hP))

@[simp, grind =]
theorem jacobiWidth_zero : jacobiWidth 0 = 0 := by simp [jacobiWidth_def]

/-! ### Lemma 7 and Table 1: Width of the Jacobi method for $p \in \{2, 3\}$ and $KJ \le 255$ -/

theorem div_two_eq_one_iff (m : ℕ) : m / 2 = 1 ↔ 2 ≤ m ∧ m ≤ 3 := by omega
theorem div_four_eq_one_iff (m : ℕ) : m / 4 = 1 ↔ 4 ≤ m ∧ m ≤ 7 := by omega

/-- The computation of $v^1$ stops in stage $p = 2$ (meaning $m = 1$, $\lfloor m / 2 \rfloor = 1$,
or $\lfloor m / 4 \rfloor = 1$) if and only if $m \in \{1, 2, \dots, 7\}$. -/
theorem stop_stage_two_iff (m : ℕ) :
    (m = 1 ∨ m / 2 = 1 ∨ m / 4 = 1) ↔ 1 ≤ m ∧ m ≤ 7 := by omega

@[simp, grind =]
theorem jacobiStageWidth_two (m : ℕ) : jacobiStageWidth m 2 = 5 * m := by
  rw [jacobiStageWidth_def]; simp

/-- For $m \in \{1, \dots, 7\}$ (stopping in stage $p = 2$), the width of the Jacobi algorithm
$\mathcal{J}$ is $P_{\mathcal{J}}(m) = 5m$. -/
theorem jacobiWidth_of_le_seven (m : ℕ) (hm : m ≤ 7) : jacobiWidth m = 5 * m := by
  rw [jacobiWidth_eq_of_lt m 0 (by simp; omega)]; simp

theorem div_eight_eq_one_iff (m : ℕ) : m / 8 = 1 ↔ 8 ≤ m ∧ m ≤ 15 := by omega
theorem div_sixteen_eq_one_iff (m : ℕ) : m / 16 = 1 ↔ 16 ≤ m ∧ m ≤ 31 := by omega
theorem div_thirtyTwo_eq_one_iff (m : ℕ) : m / 32 = 1 ↔ 32 ≤ m ∧ m ≤ 63 := by omega
theorem div_sixtyFour_eq_one_iff (m : ℕ) : m / 64 = 1 ↔ 64 ≤ m ∧ m ≤ 127 := by omega
theorem div_oneTwentyEight_eq_one_iff (m : ℕ) : m / 128 = 1 ↔ 128 ≤ m ∧ m ≤ 255 := by omega

/-- The computation of $v^1$ stops in stage $p = 3$ (meaning $\lfloor m / 2^{2+l} \rfloor = 1$ for
some nesting level $l \in \{1, 2, 3, 4, 5\}$) if and only if $m \in \{8, 9, \dots, 255\}$. -/
theorem stop_stage_three_iff (m : ℕ) :
    (∃ l ∈ Finset.Icc 1 5, jacobiOpsVEarlier m 2 l = 1) ↔ 8 ≤ m ∧ m ≤ 255 := by
  constructor
  · rintro ⟨l, hl, hEq⟩
    fin_cases hl <;> simp [jacobiOpsVEarlier_two] at hEq <;> omega
  · rintro ⟨hm1, hm2⟩
    by_cases h1 : m ≤ 15
    · exact ⟨1, by decide, by simp [jacobiOpsVEarlier_two]; omega⟩
    · by_cases h2 : m ≤ 31
      · exact ⟨2, by decide, by simp [jacobiOpsVEarlier_two]; omega⟩
      · by_cases h3 : m ≤ 63
        · exact ⟨3, by decide, by simp [jacobiOpsVEarlier_two]; omega⟩
        · by_cases h4 : m ≤ 127
          · exact ⟨4, by decide, by simp [jacobiOpsVEarlier_two]; omega⟩
          · exact ⟨5, by decide, by simp [jacobiOpsVEarlier_two]; omega⟩

theorem div_eight_eq_iff (m t : ℕ) : m / 8 = t ↔ 8 * t ≤ m ∧ m ≤ 8 * t + 7 := by omega

@[simp, grind =]
theorem jacobiStageWidth_three (m : ℕ) : jacobiStageWidth m 3 = 5 * m + m / 8 := by
  rw [jacobiStageWidth_def]; simp

/-- For $m \le 255$ (stopping in stage $p \in \{2, 3\}$), the width of the Jacobi algorithm
$\mathcal{J}$ is $P_{\mathcal{J}}(m) = 5m + \lfloor m / 8 \rfloor$. -/
theorem jacobiWidth_of_le_twoFiftyFive (m : ℕ) (hm : m ≤ 255) :
    jacobiWidth m = 5 * m + m / 8 := by
  rw [jacobiWidth_eq_of_lt m 1 (by norm_num; omega)]; simp

/-- Closed-form width formula for $m \in \{8t, 8t + 1, \dots, 8t + 7\}$ with
$t \in \{1, \dots, 31\}$: $P_{\mathcal{J}}(m) = 5m + t$. -/
theorem jacobiWidth_table_one (m t : ℕ) (ht31 : t ≤ 31)
    (hm1 : 8 * t ≤ m) (hm2 : m ≤ 8 * t + 7) :
    jacobiWidth m = 5 * m + t := by
  rw [jacobiWidth_of_le_twoFiftyFive m (by omega), (div_eight_eq_iff m t).mpr ⟨hm1, hm2⟩]

/-- On $\{1, \dots, 255\}$, the width $P_{\mathcal{J}}(m)$ is a strictly increasing function of
$m = KJ$. -/
theorem jacobiWidth_strictMonoOn_twoFiftyFive (m1 m2 : ℕ)
    (h12 : m1 < m2) (hm2 : m2 ≤ 255) :
    jacobiWidth m1 < jacobiWidth m2 := by
  rw [jacobiWidth_of_le_twoFiftyFive m1 (by omega), jacobiWidth_of_le_twoFiftyFive m2 hm2]; omega

/-! ### Lemma 8: Width of the Jacobi method when $v^1$ stops in stage $p \ge 4$ -/

private theorem nat_div_eq_iff (m d t : ℕ) (hd : 0 < d) :
    m / d = t ↔ d * t ≤ m ∧ m ≤ d * (t + 1) - 1 := by
  constructor
  · rintro rfl
    have h1 : d * (m / d) ≤ m := Nat.mul_div_le m d
    have h2 : m < d * (m / d + 1) := Nat.lt_mul_div_succ m hd
    omega
  · rintro ⟨h1, h2⟩
    have hpos : 1 ≤ d * (t + 1) := Nat.mul_pos hd (Nat.succ_pos t)
    have hlt : m < d * (t + 1) := by omega
    have hle1 : t ≤ m / d := (Nat.le_div_iff_mul_le hd).mpr (by linarith)
    have hlt2 : m / d < t + 1 := (Nat.div_lt_iff_lt_mul hd).mpr (by linarith)
    omega

/-- Stopping criterion at nesting level $l$ in stage $p \ge 3$ for $v^1$:
$\lfloor m / (2^{2+l} \times 32^{p-3}) \rfloor = 1$ if and only if
$2^{2+l} \times 32^{p-3} \le m \le 2^{3+l} \times 32^{p-3} - 1$. -/
theorem jacobiOpsVEarlier_v1_eq_one_iff (m p l : ℕ) (hp : 3 ≤ p) :
    jacobiOpsVEarlier m (p - 1) l = 1 ↔
      2 ^ (2 + l) * 32 ^ (p - 3) ≤ m ∧ m ≤ 2 ^ (3 + l) * 32 ^ (p - 3) - 1 := by
  rw [jacobiOpsVEarlier_v1 m p l hp,
    nat_div_eq_iff m (2 ^ (2 + l) * 32 ^ (p - 3)) 1 (by positivity)]
  have hpow : (2 : ℕ) ^ (3 + l) = 2 ^ (2 + l) * 2 := by rw [← pow_succ]; congr 1; omega
  have hmul : (2 ^ (2 + l) * 32 ^ (p - 3)) * (1 + 1) = 2 ^ (3 + l) * 32 ^ (p - 3) := by
    rw [hpow]; ring
  rw [mul_one, hmul]

/-- The computation of $v^1$ stops in stage $p \ge 3$ (some nesting level
$l \in \{1, 2, 3, 4, 5\}$ executes exactly $1$ operation) if and only if
$8 \times 32^{p-3} \le m \le 256 \times 32^{p-3} - 1$. -/
theorem stop_stage_ge_four_iff (m p : ℕ) (hp : 3 ≤ p) :
    (∃ l ∈ Finset.Icc 1 5, jacobiOpsVEarlier m (p - 1) l = 1) ↔
      8 * 32 ^ (p - 3) ≤ m ∧ m ≤ 256 * 32 ^ (p - 3) - 1 := by
  set D := 32 ^ (p - 3)
  have hD : 0 < D := by positivity
  constructor
  · rintro ⟨l, hl, hEq⟩
    rw [jacobiOpsVEarlier_v1_eq_one_iff m p l hp] at hEq
    fin_cases hl <;> norm_num at hEq <;> omega
  · rintro ⟨hm1, hm2⟩
    by_cases h1 : m ≤ 16 * D - 1
    · exact ⟨1, by decide, by
        rw [jacobiOpsVEarlier_v1_eq_one_iff m p 1 hp]; norm_num; exact ⟨hm1, h1⟩⟩
    · by_cases h2 : m ≤ 32 * D - 1
      · exact ⟨2, by decide, by
          rw [jacobiOpsVEarlier_v1_eq_one_iff m p 2 hp]; norm_num; omega⟩
      · by_cases h3 : m ≤ 64 * D - 1
        · exact ⟨3, by decide, by
          rw [jacobiOpsVEarlier_v1_eq_one_iff m p 3 hp]; norm_num; omega⟩
        · by_cases h4 : m ≤ 128 * D - 1
          · exact ⟨4, by decide, by
              rw [jacobiOpsVEarlier_v1_eq_one_iff m p 4 hp]; norm_num; omega⟩
          · exact ⟨5, by decide, by
              rw [jacobiOpsVEarlier_v1_eq_one_iff m p 5 hp]; norm_num; omega⟩

/-- Quotient range characterization at stage $p$:
$$\left\lfloor \frac{m}{8 \times 32^{p-3}} \right\rfloor = t \iff
  (8 \times 32^{p-3}) t \le m \le (8 \times 32^{p-3})(t + 1) - 1.$$ -/
theorem div_eight_mul_pow_thirtyTwo_eq_iff (m p t : ℕ) :
    m / (8 * 32 ^ (p - 3)) = t ↔
      (8 * 32 ^ (p - 3)) * t ≤ m ∧ m ≤ (8 * 32 ^ (p - 3)) * (t + 1) - 1 :=
  nat_div_eq_iff m (8 * 32 ^ (p - 3)) t (by positivity)

/-- If the computation of $v^1$ stops in stage $p \ge 4$ (so
$m \le 256 \times 32^{p-3} - 1$), then the width of the Jacobi algorithm $\mathcal{J}$ is
$P_{\mathcal{J}}(m) = 5m + \sum_{i=0}^{p-3} \lfloor m / (8 \times 32^i) \rfloor$. -/
theorem jacobiWidth_stage_ge_four (m p : ℕ) (hp : 4 ≤ p)
    (hm : m ≤ 256 * 32 ^ (p - 3) - 1) :
    jacobiWidth m = 5 * m + ∑ i ∈ Finset.range (p - 2), m / (8 * 32 ^ i) := by
  have hpow : 8 * 32 ^ (p - 2) = 256 * 32 ^ (p - 3) := by
    have hp2 : p - 2 = (p - 3) + 1 := by omega
    rw [hp2, pow_succ]; ring
  have hpos : 0 < 256 * 32 ^ (p - 3) := by positivity
  exact jacobiWidth_eq_of_lt m (p - 2) (by omega)

theorem jacobiWidth_eq_jacobiStageWidth (m p : ℕ) (hp : 4 ≤ p)
    (hm : m ≤ 256 * 32 ^ (p - 3) - 1) :
    jacobiWidth m = jacobiStageWidth m p := by
  rw [jacobiStageWidth_def]
  exact jacobiWidth_stage_ge_four m p hp hm

/-! ### Proposition 3: Mixed-radix representation and closed-form width for $KJ \ge 256$ -/

/-- Mixed-radix expansion of the grid size $m = KJ$ at stage $p \ge 4$:
$$m = a + \sum_{i=0}^{p-3} (8 \times 32^i) b_i.$$ -/
def jacobiRadixSum (p a : ℕ) (b : ℕ → ℕ) : ℕ :=
  a + ∑ i ∈ Finset.range (p - 2), (8 * 32 ^ i) * b i

theorem jacobiRadixSum_def (p a : ℕ) (b : ℕ → ℕ) :
    jacobiRadixSum p a b = a + ∑ i ∈ Finset.range (p - 2), (8 * 32 ^ i) * b i := rfl

/-- Validity predicate for the mixed-radix digits $(p, a, b)$ of $m = KJ \ge 256$:
$p \ge 4$, $a \in \{0, \dots, 7\}$, $b_i \in \{0, \dots, 31\}$ for $i \in \{0, \dots, p - 4\}$,
and $b_{p-3} \in \{1, \dots, 31\}$. -/
def IsJacobiRadixRepr (p a : ℕ) (b : ℕ → ℕ) : Prop :=
  4 ≤ p ∧ a ≤ 7 ∧ (∀ i ≤ p - 3, b i ≤ 31) ∧ 1 ≤ b (p - 3)

theorem isJacobiRadixRepr_def (p a : ℕ) (b : ℕ → ℕ) :
    IsJacobiRadixRepr p a b ↔
      4 ≤ p ∧ a ≤ 7 ∧ (∀ i ≤ p - 3, b i ≤ 31) ∧ 1 ≤ b (p - 3) := Iff.rfl

/-- Auxiliary digit sum $c_i$ for $i \in \{0, 1, \dots, p - 3\}$:
$$c_i = b_i + 32 b_{i+1} + \dots + 32^{p-3-i} b_{p-3} = \sum_{k=i}^{p-3} 32^{k-i} b_k.$$ -/
def jacobiC (p : ℕ) (b : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc i (p - 3), 32 ^ (k - i) * b k

theorem jacobiC_def (p : ℕ) (b : ℕ → ℕ) (i : ℕ) :
    jacobiC p b i = ∑ k ∈ Finset.Icc i (p - 3), 32 ^ (k - i) * b k := rfl

/-- Base of the recurrence for $c_i$: $c_{p-3} = b_{p-3}$. -/
@[simp, grind =]
theorem jacobiC_top (p : ℕ) (b : ℕ → ℕ) : jacobiC p b (p - 3) = b (p - 3) := by
  simp [jacobiC]

/-- Backward recurrence formula for $c_i$: for every $i \in \{1, \dots, p - 3\}$,
$c_{i-1} = b_{i-1} + 32 c_i$. -/
theorem jacobiC_pred (p : ℕ) (b : ℕ → ℕ) (i : ℕ) (hi1 : 1 ≤ i) (hip : i ≤ p - 3) :
    jacobiC p b (i - 1) = b (i - 1) + 32 * jacobiC p b i := by
  rw [jacobiC, jacobiC]
  have hIcc : Finset.Icc (i - 1) (p - 3) = insert (i - 1) (Finset.Icc i (p - 3)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot_mem : i - 1 ∉ Finset.Icc i (p - 3) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.sum_insert hnot_mem]
  simp only [Nat.sub_self, pow_zero, one_mul]; congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hik : i ≤ k := (Finset.mem_Icc.mp hk).1
  have hsub : k - (i - 1) = (k - i) + 1 := by omega
  rw [hsub, pow_succ']; ring

private theorem radix_lower_lt (a : ℕ) (b : ℕ → ℕ) (n : ℕ)
    (ha : a ≤ 7) (hb : ∀ k < n, b k ≤ 31) :
    a + ∑ k ∈ Finset.range n, (8 * 32 ^ k) * b k < 8 * 32 ^ n := by
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    have hlt := ih (fun k hk => hb k (Nat.lt_succ_of_lt hk))
    have hbn := Nat.mul_le_mul_left (8 * 32 ^ n) (hb n (Nat.lt_succ_self n))
    rw [pow_succ]; linarith

private theorem radix_all_max (n : ℕ) :
    7 + ∑ k ∈ Finset.range n, (8 * 32 ^ k) * 31 + 1 = 8 * 32 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith

private theorem radix_lower_succ_lt_of_exists_lt (b : ℕ → ℕ) (n : ℕ)
    (hb : ∀ k < n, b k ≤ 31) (hex : ∃ k < n, b k ≤ 30) :
    7 + ∑ k ∈ Finset.range n, (8 * 32 ^ k) * b k + 1 < 8 * 32 ^ n := by
  induction n with
  | zero => rcases hex with ⟨k, hk, _⟩; omega
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    by_cases hbn : b n ≤ 30
    · have hlt := radix_lower_lt 7 b n le_rfl (fun k hk => hb k (Nat.lt_succ_of_lt hk))
      have hmul : (8 * 32 ^ n) * b n ≤ (8 * 32 ^ n) * 30 := Nat.mul_le_mul_left _ hbn
      have hpos : 0 < 8 * 32 ^ n := by positivity
      omega
    · have hex' : ∃ k < n, b k ≤ 30 := by
        rcases hex with ⟨k, hk, hbk⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact ⟨k, hlt, hbk⟩
        · omega
      have hlt := ih (fun k hk => hb k (Nat.lt_succ_of_lt hk)) hex'
      have hmul := Nat.mul_le_mul_left (8 * 32 ^ n) (hb n (Nat.lt_succ_self n))
      omega

/-- Any mixed-radix expansion $m = a + \sum_{i=0}^{p-3} (8 \times 32^i) b_i$ with $p \ge 4$,
$a \le 7$, $b_i \le 31$, and $1 \le b_{p-3}$ satisfies
$8 \times 32^{p-3} \le m \le 256 \times 32^{p-3} - 1$. -/
theorem jacobiRadixSum_bounds (p a : ℕ) (b : ℕ → ℕ)
    (hp : 4 ≤ p) (ha : a ≤ 7) (hb : ∀ i ≤ p - 3, b i ≤ 31) (hbp : 1 ≤ b (p - 3)) :
    8 * 32 ^ (p - 3) ≤ jacobiRadixSum p a b ∧
      jacobiRadixSum p a b ≤ 256 * 32 ^ (p - 3) - 1 := by
  have hp2 : p - 2 = (p - 3) + 1 := by omega
  constructor
  · rw [jacobiRadixSum, hp2, Finset.sum_range_succ]
    have hterm := Nat.le_mul_of_pos_right (8 * 32 ^ (p - 3)) hbp
    omega
  · have hlt : jacobiRadixSum p a b < 8 * 32 ^ (p - 2) :=
      radix_lower_lt a b (p - 2) ha (fun k hk => hb k (by omega))
    have hpow : 8 * 32 ^ (p - 2) = 256 * 32 ^ (p - 3) := by rw [hp2, pow_succ]; ring
    rw [hpow] at hlt; omega

private theorem jacobiRadixSum_split (p a : ℕ) (b : ℕ → ℕ) (hp : 4 ≤ p)
    (i : ℕ) (hi : i ≤ p - 3) :
    jacobiRadixSum p a b =
      (a + ∑ k ∈ Finset.range i, (8 * 32 ^ k) * b k) +
        (8 * 32 ^ i) * jacobiC p b i := by
  rw [jacobiRadixSum, jacobiC]
  have hip2 : i ≤ p - 2 := by omega
  rw [← Finset.sum_range_add_sum_Ico (fun k => (8 * 32 ^ k) * b k) hip2, ← add_assoc]
  congr 1
  have hIco : Finset.Ico i (p - 2) = Finset.Icc i (p - 3) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hik : i ≤ k := (Finset.mem_Icc.mp hk).1
  calc
    (8 * 32 ^ k) * b k = 8 * (32 ^ i * 32 ^ (k - i)) * b k := by
      rw [← pow_add, Nat.add_sub_of_le hik]
    _ = (8 * 32 ^ i) * (32 ^ (k - i) * b k) := by ring

/-- For every $i \in \{0, 1, \dots, p - 3\}$, the floor quotient of the mixed-radix expansion
$m = a + \sum_{k=0}^{p-3} (8 \times 32^k) b_k$ by $8 \times 32^i$ equals $c_i$:
$$\left\lfloor \frac{m}{8 \times 32^i} \right\rfloor = c_i.$$ -/
theorem jacobiRadixSum_div (p a : ℕ) (b : ℕ → ℕ)
    (hp : 4 ≤ p) (ha : a ≤ 7) (hb : ∀ k ≤ p - 3, b k ≤ 31)
    (i : ℕ) (hi : i ≤ p - 3) :
    jacobiRadixSum p a b / (8 * 32 ^ i) = jacobiC p b i := by
  rw [jacobiRadixSum_split p a b hp i hi]
  set R := a + ∑ k ∈ Finset.range i, (8 * 32 ^ k) * b k
  set D := 8 * 32 ^ i
  have hD : 0 < D := by positivity
  have hR : R < D := radix_lower_lt a b i ha (fun k hk => hb k (by omega))
  rw [Nat.add_mul_div_left R (jacobiC p b i) hD, Nat.div_eq_of_lt hR, zero_add]

/-- Closed-form width formula for $m = KJ \ge 256$ expressed in mixed-radix form
$m = a + \sum_{i=0}^{p-3} (8 \times 32^i) b_i$:
$$P_{\mathcal{J}}(m) = 5m + c_0 + c_1 + \dots + c_{p-3}.$$ -/
theorem jacobiWidth_eq_add_sum_jacobiC (p a : ℕ) (b : ℕ → ℕ)
    (hp : 4 ≤ p) (ha : a ≤ 7) (hb : ∀ i ≤ p - 3, b i ≤ 31) (hbp : 1 ≤ b (p - 3)) :
    jacobiWidth (jacobiRadixSum p a b) =
      5 * jacobiRadixSum p a b + ∑ i ∈ Finset.range (p - 2), jacobiC p b i := by
  have hbounds := jacobiRadixSum_bounds p a b hp ha hb hbp
  rw [jacobiWidth_stage_ge_four (jacobiRadixSum p a b) p hp hbounds.2]; congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  exact jacobiRadixSum_div p a b hp ha hb i (by omega)

private theorem base32_decomp (n k : ℕ) :
    n = ∑ i ∈ Finset.range k, 32 ^ i * ((n / 32 ^ i) % 32) + 32 ^ k * (n / 32 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hdiv : (n / 32 ^ k) % 32 + 32 * (n / (32 ^ k * 32)) = n / 32 ^ k := by
      rw [← Nat.div_div_eq_div_mul n (32 ^ k) 32]
      exact Nat.mod_add_div (n / 32 ^ k) 32
    calc
      n = ∑ i ∈ Finset.range k, 32 ^ i * ((n / 32 ^ i) % 32) + 32 ^ k * (n / 32 ^ k) := ih
      _ = ∑ i ∈ Finset.range k, 32 ^ i * ((n / 32 ^ i) % 32) +
            32 ^ k * ((n / 32 ^ k) % 32 + 32 * (n / (32 ^ k * 32))) := by rw [hdiv]
      _ = (∑ i ∈ Finset.range k, 32 ^ i * ((n / 32 ^ i) % 32) +
            32 ^ k * ((n / 32 ^ k) % 32)) + (32 ^ k * 32) * (n / (32 ^ k * 32)) := by ring

/-- Every grid size $m = KJ \ge 256$ admits a valid mixed-radix representation
$m = a + \sum_{i=0}^{p-3} (8 \times 32^i) b_i$ with $p \ge 4$, $a \in \{0, \dots, 7\}$,
$b_i \in \{0, \dots, 31\}$ for $i \le p - 4$, and $b_{p-3} \in \{1, \dots, 31\}$. -/
theorem exists_jacobiRadixSum_of_ge_twoFiftySix (m : ℕ) (hm : 256 ≤ m) :
    ∃ p a b, IsJacobiRadixRepr p a b ∧ m = jacobiRadixSum p a b := by
  let n := m / 8
  have hn32 : 32 ≤ n := by omega
  let L := Nat.log 32 n
  have hL1 : 1 ≤ L := by
    have := Nat.log_mono_right (b := 32) hn32
    have h32 : Nat.log 32 32 = 1 := by decide
    omega
  refine ⟨L + 3, m % 8, fun i => (n / 32 ^ i) % 32, ?_, ?_⟩
  · refine ⟨by omega, by omega, fun i _ => ?_, ?_⟩
    · dsimp only
      exact Nat.le_of_lt_succ (Nat.mod_lt (n / 32 ^ i) (by norm_num : 0 < 32))
    · simp only [Nat.add_sub_cancel]
      have hle : 32 ^ L ≤ n := Nat.pow_log_le_self 32 (by omega)
      have hlt : n < 32 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have hq1 : 1 ≤ n / 32 ^ L := (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
      have hq32 : n / 32 ^ L < 32 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ']; exact hlt
      rw [Nat.mod_eq_of_lt hq32]; exact hq1
  · simp only [jacobiRadixSum]
    have hsub : L + 3 - 2 = L + 1 := by omega
    rw [hsub]
    have hzero : n / 32 ^ (L + 1) = 0 :=
      Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by norm_num) n)
    have hn_eq := base32_decomp n (L + 1)
    rw [hzero, mul_zero, add_zero] at hn_eq
    have hsum_eq : ∑ i ∈ Finset.range (L + 1), (8 * 32 ^ i) * (n / 32 ^ i % 32) =
        8 * ∑ i ∈ Finset.range (L + 1), 32 ^ i * (n / 32 ^ i % 32) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_eq, ← hn_eq]; dsimp [n]
    exact (Nat.mod_add_div m 8).symm

/-! ### Corollary 1: Four-case unit-increment formula for $P_{\mathcal{J}}(KJ + 1)$ -/

private theorem jacobiRadixSum_succ_div_of_all_max (p : ℕ) (b : ℕ → ℕ)
    (hp : 4 ≤ p) (i : ℕ) (hi : i ≤ p - 3) (hall : ∀ k < i, b k = 31) :
    (jacobiRadixSum p 7 b + 1) / (8 * 32 ^ i) = jacobiC p b i + 1 := by
  have hsplit := jacobiRadixSum_split p 7 b hp i hi
  have hlow : 7 + ∑ k ∈ Finset.range i, (8 * 32 ^ k) * b k + 1 = 8 * 32 ^ i := by
    have hcongr : ∑ k ∈ Finset.range i, (8 * 32 ^ k) * b k =
        ∑ k ∈ Finset.range i, (8 * 32 ^ k) * 31 :=
      Finset.sum_congr rfl fun k hk => by rw [hall k (Finset.mem_range.mp hk)]
    rw [hcongr]; exact radix_all_max i
  have hm1 : jacobiRadixSum p 7 b + 1 = (8 * 32 ^ i) * (jacobiC p b i + 1) := by
    calc
      jacobiRadixSum p 7 b + 1 =
          (7 + ∑ k ∈ Finset.range i, (8 * 32 ^ k) * b k + 1) +
            (8 * 32 ^ i) * jacobiC p b i := by rw [hsplit]; ring
      _ = (8 * 32 ^ i) * (jacobiC p b i + 1) := by rw [hlow]; ring
  rw [hm1, Nat.mul_div_right _ (by positivity)]

private theorem jacobiRadixSum_succ_div_of_exists_lt (p : ℕ) (b : ℕ → ℕ)
    (hp : 4 ≤ p) (hb : ∀ k ≤ p - 3, b k ≤ 31)
    (i : ℕ) (hi : i ≤ p - 3) (hex : ∃ k < i, b k ≤ 30) :
    (jacobiRadixSum p 7 b + 1) / (8 * 32 ^ i) = jacobiC p b i := by
  have hsplit := jacobiRadixSum_split p 7 b hp i hi
  set R := 7 + ∑ k ∈ Finset.range i, (8 * 32 ^ k) * b k + 1
  set D := 8 * 32 ^ i
  have hD : 0 < D := by positivity
  have hR : R < D := radix_lower_succ_lt_of_exists_lt b i (fun k hk => hb k (by omega)) hex
  have hm1 : jacobiRadixSum p 7 b + 1 = R + D * jacobiC p b i := by
    dsimp [R, D]; rw [hsplit]; ring
  rw [hm1, Nat.add_mul_div_left R (jacobiC p b i) hD, Nat.div_eq_of_lt hR, zero_add]

/-- Case 1 of the unit-increment formula: when $a \in \{0, 1, \dots, 6\}$,
$P_{\mathcal{J}}(m + 1) = P_{\mathcal{J}}(m) + 5$. -/
theorem jacobiWidth_succ_case1 (p a : ℕ) (b : ℕ → ℕ)
    (hp : 4 ≤ p) (ha : a ≤ 6) (hb : ∀ i ≤ p - 3, b i ≤ 31) (hbp : 1 ≤ b (p - 3)) :
    jacobiWidth (jacobiRadixSum p a b + 1) =
      jacobiWidth (jacobiRadixSum p a b) + 5 := by
  have hsum : jacobiRadixSum p a b + 1 = jacobiRadixSum p (a + 1) b := by
    simp [jacobiRadixSum]; ring
  rw [hsum, jacobiWidth_eq_add_sum_jacobiC p (a + 1) b hp (by omega) hb hbp,
    jacobiWidth_eq_add_sum_jacobiC p a b hp (by omega) hb hbp, ← hsum]; ring

/-- Case 2 of the unit-increment formula: when $a = 7$ and $b_0 \in \{0, 1, \dots, 30\}$,
$P_{\mathcal{J}}(m + 1) = P_{\mathcal{J}}(m) + 6$. -/
theorem jacobiWidth_succ_case2 (p a : ℕ) (b : ℕ → ℕ)
    (hp : 4 ≤ p) (ha : a = 7) (hb0 : b 0 ≤ 30)
    (hb : ∀ i ≤ p - 3, b i ≤ 31) (hbp : 1 ≤ b (p - 3)) :
    jacobiWidth (jacobiRadixSum p a b + 1) =
      jacobiWidth (jacobiRadixSum p a b) + 6 := by
  subst ha
  set m := jacobiRadixSum p 7 b
  have hm1_le : m + 1 ≤ 256 * 32 ^ (p - 3) - 1 := by
    have hlt := radix_lower_succ_lt_of_exists_lt b (p - 2)
      (fun k hk => hb k (by omega)) ⟨0, by omega, hb0⟩
    have hpow : 8 * 32 ^ (p - 2) = 256 * 32 ^ (p - 3) := by
      have hp2 : p - 2 = (p - 3) + 1 := by omega
      rw [hp2, pow_succ]; ring
    rw [hpow] at hlt; dsimp [m, jacobiRadixSum]; omega
  rw [jacobiWidth_stage_ge_four (m + 1) p hp hm1_le,
    jacobiWidth_eq_add_sum_jacobiC p 7 b hp (by omega) hb hbp]
  have h1 : 1 ≤ p - 2 := by omega
  rw [← Finset.sum_range_add_sum_Ico (fun i => (m + 1) / (8 * 32 ^ i)) h1,
    ← Finset.sum_range_add_sum_Ico (jacobiC p b) h1]
  have h0 : ∑ i ∈ Finset.range 1, (m + 1) / (8 * 32 ^ i) =
      (∑ i ∈ Finset.range 1, jacobiC p b i) + 1 := by
    simp only [Finset.sum_range_one]
    exact jacobiRadixSum_succ_div_of_all_max p b hp 0 (by omega) (by intro k hk; omega)
  have hrest : ∑ i ∈ Finset.Ico 1 (p - 2), (m + 1) / (8 * 32 ^ i) =
      ∑ i ∈ Finset.Ico 1 (p - 2), jacobiC p b i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    exact jacobiRadixSum_succ_div_of_exists_lt p b hp hb i (by omega) ⟨0, by omega, hb0⟩
  rw [h0, hrest]; ring

/-- Case 3 of the unit-increment formula: when $a = 7$, $b_0 = \dots = b_{l-1} = 31$, and
$b_l \in \{0, 1, \dots, 30\}$ for some $l \in \{1, \dots, p - 3\}$,
$P_{\mathcal{J}}(m + 1) = P_{\mathcal{J}}(m) + (l + 6)$. -/
theorem jacobiWidth_succ_case3 (p a l : ℕ) (b : ℕ → ℕ)
    (hp : 4 ≤ p) (ha : a = 7) (hl1 : 1 ≤ l) (hlp : l ≤ p - 3)
    (hbl_prev : ∀ i < l, b i = 31) (hbl : b l ≤ 30)
    (hb : ∀ i ≤ p - 3, b i ≤ 31) (hbp : 1 ≤ b (p - 3)) :
    jacobiWidth (jacobiRadixSum p a b + 1) =
      jacobiWidth (jacobiRadixSum p a b) + (l + 6) := by
  subst ha
  set m := jacobiRadixSum p 7 b
  have hl_pos : 0 < l := hl1
  have hm1_le : m + 1 ≤ 256 * 32 ^ (p - 3) - 1 := by
    have hlt := radix_lower_succ_lt_of_exists_lt b (p - 2)
      (fun k hk => hb k (by omega)) ⟨l, by omega, hbl⟩
    have hpow : 8 * 32 ^ (p - 2) = 256 * 32 ^ (p - 3) := by
      have hp2 : p - 2 = (p - 3) + 1 := by omega
      rw [hp2, pow_succ]; ring
    rw [hpow] at hlt; dsimp [m, jacobiRadixSum]; omega
  rw [jacobiWidth_stage_ge_four (m + 1) p hp hm1_le,
    jacobiWidth_eq_add_sum_jacobiC p 7 b hp (by omega) hb hbp]
  have hlp2 : l + 1 ≤ p - 2 := by have := hl_pos; omega
  rw [← Finset.sum_range_add_sum_Ico (fun i => (m + 1) / (8 * 32 ^ i)) hlp2,
    ← Finset.sum_range_add_sum_Ico (jacobiC p b) hlp2]
  have hlow : ∑ i ∈ Finset.range (l + 1), (m + 1) / (8 * 32 ^ i) =
      (∑ i ∈ Finset.range (l + 1), jacobiC p b i) + (l + 1) := by
    have hcongr : ∑ i ∈ Finset.range (l + 1), (m + 1) / (8 * 32 ^ i) =
        ∑ i ∈ Finset.range (l + 1), (jacobiC p b i + 1) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact jacobiRadixSum_succ_div_of_all_max p b hp i (by omega)
        (fun k hk => hbl_prev k (by omega))
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  have hrest : ∑ i ∈ Finset.Ico (l + 1) (p - 2), (m + 1) / (8 * 32 ^ i) =
      ∑ i ∈ Finset.Ico (l + 1) (p - 2), jacobiC p b i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Ico] at hi
    exact jacobiRadixSum_succ_div_of_exists_lt p b hp hb i (by omega) ⟨l, by omega, hbl⟩
  rw [hlow, hrest]; ring

/-- When $a = 7$ and $b_0 = \dots = b_{p-3} = 31$, the mixed-radix expansion evaluates to
$m = 8 \times 32^{p-2} - 1$ (so $m + 1 = 8 \times 32^{p-2}$). -/
theorem jacobiRadixSum_all_max (p a : ℕ) (b : ℕ → ℕ)
    (ha : a = 7) (hb : ∀ i ≤ p - 3, b i = 31) :
    jacobiRadixSum p a b + 1 = 8 * 32 ^ (p - 2) := by
  subst ha; rw [jacobiRadixSum]
  have hcongr : ∑ i ∈ Finset.range (p - 2), (8 * 32 ^ i) * b i =
       ∑ i ∈ Finset.range (p - 2), (8 * 32 ^ i) * 31 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi; rw [hb i (by omega)]
  rw [hcongr]; exact radix_all_max (p - 2)

/-- Case 4 of the unit-increment formula: when $a = 7$ and $b_0 = \dots = b_{p-3} = 31$,
$P_{\mathcal{J}}(m + 1) = P_{\mathcal{J}}(m) + (p + 4)$. -/
theorem jacobiWidth_succ_case4 (p a : ℕ) (b : ℕ → ℕ)
    (hp : 4 ≤ p) (ha : a = 7) (hb : ∀ i ≤ p - 3, b i = 31) :
    jacobiWidth (jacobiRadixSum p a b + 1) =
      jacobiWidth (jacobiRadixSum p a b) + (p + 4) := by
  set m := jacobiRadixSum p a b
  have hm1 : m + 1 = 8 * 32 ^ (p - 2) := jacobiRadixSum_all_max p a b ha hb
  have hlt1 : m + 1 < 8 * 32 ^ (p - 1) := by
    rw [hm1]; exact Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_right (by norm_num) (by omega)) (by norm_num)
  have hlt0 : m < 8 * 32 ^ (p - 1) := Nat.lt_of_succ_lt hlt1
  rw [jacobiWidth_eq_of_lt (m + 1) (p - 1) hlt1, jacobiWidth_eq_of_lt m (p - 1) hlt0]
  have hterm : ∀ i ∈ Finset.range (p - 1),
      (m + 1) / (8 * 32 ^ i) = m / (8 * 32 ^ i) + 1 := by
    intro i hi; rw [Finset.mem_range] at hi
    have hip2 : i ≤ p - 2 := by omega
    have hpow : 8 * 32 ^ (p - 2) = (8 * 32 ^ i) * 32 ^ (p - 2 - i) := by
      calc
        8 * 32 ^ (p - 2) = 8 * (32 ^ i * 32 ^ (p - 2 - i)) := by
          rw [← pow_add, Nat.add_sub_of_le hip2]
        _ = (8 * 32 ^ i) * 32 ^ (p - 2 - i) := by ring
    set D := 8 * 32 ^ i
    set Q := 32 ^ (p - 2 - i)
    have hD : 0 < D := by positivity
    have hQ : 1 ≤ Q := Nat.one_le_pow _ 32 (by norm_num)
    have hm_eq : m = (D - 1) + D * (Q - 1) := by
      have h1 : D * Q = D + D * (Q - 1) := by
        cases hQ_eq : Q with
        | zero => omega
        | succ q => simp [Nat.mul_succ]; ring
      omega
    have hdiv1 : (m + 1) / D = Q := by rw [hm1, hpow, Nat.mul_div_right Q hD]
    have hdiv2 : m / D = Q - 1 := by
      rw [hm_eq, Nat.add_mul_div_left _ _ hD,
        Nat.div_eq_of_lt (Nat.sub_lt hD zero_lt_one), zero_add]
    omega
  have hsum : ∑ i ∈ Finset.range (p - 1), (m + 1) / (8 * 32 ^ i) =
      (∑ i ∈ Finset.range (p - 1), m / (8 * 32 ^ i)) + (p - 1) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, smul_eq_mul, mul_one]
  rw [hsum]; omega

/-- Every unit step $m \mapsto m + 1$ increases the width $P_{\mathcal{J}}(m)$ by at least $5$. -/
theorem jacobiWidth_add_five_le_succ (m : ℕ) :
    jacobiWidth m + 5 ≤ jacobiWidth (m + 1) := by
  have hlt0 : m < 8 * 32 ^ (m + 1) :=
    lt_trans (Nat.lt_succ_self m) (lt_eight_mul_pow_thirtyTwo_self (m + 1))
  have hlt1 : m + 1 < 8 * 32 ^ (m + 1) := lt_eight_mul_pow_thirtyTwo_self (m + 1)
  rw [jacobiWidth_eq_of_lt m (m + 1) hlt0, jacobiWidth_eq_of_lt (m + 1) (m + 1) hlt1]
  have hsum : ∑ i ∈ Finset.range (m + 1), m / (8 * 32 ^ i) ≤
      ∑ i ∈ Finset.range (m + 1), (m + 1) / (8 * 32 ^ i) :=
    Finset.sum_le_sum fun i _ => Nat.div_le_div_right (Nat.le_succ m)
  omega

/-- The width $P_{\mathcal{J}}(KJ)$ of the Jacobi grid algorithm $\mathcal{J}$ is a strictly
increasing function of the grid size $KJ$. -/
theorem jacobiWidth_strictMono : StrictMono jacobiWidth := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  have h := jacobiWidth_add_five_le_succ m; omega

end Papers.arxiv_2207_11915

end
