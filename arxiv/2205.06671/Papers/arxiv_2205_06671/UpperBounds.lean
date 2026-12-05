module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debabani Chowdhury, Debesh K. Das, Bhargab
   B. Bhattacharya, "Improved Upper Bound on Independent Domination Number for Hypercubes",
   arXiv:2205.06671 (v1), https://arxiv.org/abs/2205.06671. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Independent
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
import Papers.arxiv_2205_06671.IterativeConstruction
import Papers.arxiv_2205_06671.OddDimensionConstruction

/-!
# Improved Upper Bounds on the Independent Domination Number of Hypercubes

This module formalizes Sections 5 and 6 of Debabani Chowdhury, Debesh K. Das, and Bhargab B.
Bhattacharya, *"Improved Upper Bound on Independent Domination Number for Hypercubes"*
(`arXiv:2205.06671v1`), under standard Lean axioms:

1. **Base Case $Q_6$ — Stanton–Kalbfleisch 12-Element Independent Dominating Set**:
   We exhibit the explicit 12-element independent dominating set `stantonKalbfleischSet6` of the
   6-dimensional hypercube $Q_6$, establishing $\alpha_6 \le 12 = 3 \times 2^2$
   (`indepDominationNumber_hypercubeGraph_six_le`).
2. **Dimension Recurrence $n_k = 7 \times 2^{k-2} - 1$ and Improved Odd-Dimension Series**:
   Starting from $n_2 = 6$ ($\alpha_6 \le 12$) and iterating Procedure 2 ($n_{k+1} = 2 n_k + 1$,
   `|procedure2 S| = 2^p |S|`), we construct an independent dominating set of $Q_n$ for
   $n = 7 \times 2^{k-2} - 1$ ($k > 1$) of cardinality $3 \times 2^{n - k - 2}$, proving
   $\alpha_n \le 3 \times 2^{n - k - 2}$ (`indepDominationNumber_le_of_eq_seven_mul_pow_sub_one`).
3. **Improved Dyadic-Subinterval Upper Bound**:
   Combining the odd-dimension base $n_k = 7 \times 2^{k-2} - 1$ with iterated Procedure 1 doubling
   ($|S_{m+1}| = 2 |S_m|$), we construct an independent dominating set of cardinality
   $3 \times 2^{n - k - 2}$ for every $n \ge 7 \times 2^{k-2} - 1$ ($k > 1$), proving
   $\alpha_n \le 3 \times 2^{n - k - 2}$ (`indepDominationNumber_le_three_mul_pow_of_le`), which
   generalizes the bound on $7 \times 2^{k-2} - 1 \le n < 2^{k+1} - 1$. Since
   $3 \times 2^{n - k - 2} = \frac{3}{4} \cdot 2^{n - k} < 2^{n - k}$, this strictly improves the
   $2^{n - k}$ upper bound across the upper quarter of every dyadic interval
   $[2^k - 1, 2^{k+1} - 1)$ for $k > 1$.
4. **Complementary Subinterval Bound and Full Dyadic Partition**:
   Iterating Procedure 1 from the exact Hamming-code dimension $n = 2^k - 1$ ($k > 0$, where
   $\alpha_{2^k - 1} = 2^{2^k - 1 - k}$) establishes $\alpha_n \le 2^{n - k}$ for all
   $n \ge 2^k - 1$ (`indepDominationNumber_le_pow_sub_of_le`), generalizing the bound on
   $2^k - 1 \le n < 7 \times 2^{k-2} - 1$ (avoiding any natural-number subtraction truncation at
   $k = 1$, where $7 \times 2^{k-2} - 1 = 5/2$ corresponds to $4(n + 1) < 7 \cdot 2^k$), together
   with the two-regime dyadic partition (`indepDominationNumber_dyadic_interval_cases`,
   `indepDominationNumber_le_of_pos`) and the concrete numerical evaluations for $n \le 62$.

## Main declarations

* **Base case $Q_6$**:
  * `Papers.arxiv_2205_06671.stantonKalbfleischSet6`,
    `Papers.arxiv_2205_06671.card_stantonKalbfleischSet6`,
    `Papers.arxiv_2205_06671.isIndepSet_stantonKalbfleischSet6`,
    `Papers.arxiv_2205_06671.isDominatingSet_stantonKalbfleischSet6`,
    `Papers.arxiv_2205_06671.isIndepDominatingSet_stantonKalbfleischSet6`,
    `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_six_le`.
* **Dimension sequence $n_k = 7 \times 2^{k-2} - 1$**:
  * `Papers.arxiv_2205_06671.sevenMulPowSubOne`,
    `Papers.arxiv_2205_06671.sevenMulPowSubOne_def`,
    `Papers.arxiv_2205_06671.two_mul_sevenMulPowSubOne_add_one`,
    `Papers.arxiv_2205_06671.add_two_le_sevenMulPowSubOne`,
    `Papers.arxiv_2205_06671.sevenMulPowSubOne_lt_two_pow_succ_sub_one`,
    `Papers.arxiv_2205_06671.two_pow_sub_one_lt_sevenMulPowSubOne`.
* **Improved upper bounds**:
  * `Papers.arxiv_2205_06671.exists_isIndepDominatingSet_sevenMulPowSubOne`,
    `Papers.arxiv_2205_06671.indepDominationNumber_seven_mul_pow_sub_one_le`,
    `Papers.arxiv_2205_06671.indepDominationNumber_le_of_eq_seven_mul_pow_sub_one`,
    `Papers.arxiv_2205_06671.three_mul_pow_series_values`.
  * `Papers.arxiv_2205_06671.exists_isIndepDominatingSet_card_eq_three_mul_pow`,
    `Papers.arxiv_2205_06671.indepDominationNumber_le_three_mul_pow_of_le`,
    `Papers.arxiv_2205_06671.four_mul_three_mul_pow_sub_two_eq_three_mul_pow`,
    `Papers.arxiv_2205_06671.three_mul_pow_sub_two_lt_pow`.
  * `Papers.arxiv_2205_06671.exists_isIndepDominatingSet_card_eq_pow_sub`,
    `Papers.arxiv_2205_06671.indepDominationNumber_le_pow_sub_of_le`,
    `Papers.arxiv_2205_06671.nat_log_succ_eq_iff`,
    `Papers.arxiv_2205_06671.four_mul_succ_lt_seven_mul_pow_iff`,
    `Papers.arxiv_2205_06671.rat_lt_seven_mul_zpow_sub_one_iff`,
    `Papers.arxiv_2205_06671.indepDominationNumber_dyadic_interval_cases`,
    `Papers.arxiv_2205_06671.indepDominationNumber_le_of_pos`.
* **Concrete dimension benchmarks ($n \le 62$)**:
  * `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_two_le`,
    `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_five_le`,
    `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_six_le_three_mul_two_sq`,
    `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_eight_to_twelve`,
    `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_thirteen_le`,
    `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_fourteen_le`,
    `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_fifteen`,
    `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_twenty_seven_to_thirty`,
    `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_thirty_one`,
    `Papers.arxiv_2205_06671.indepDominationNumber_hypercubeGraph_fifty_five_to_sixty_two`.

## Source correspondence

Corresponds to Sections 5–6 of `main.tex` (`arXiv:2205.06671v1`,
lines 738–938):
* Section 1 (line 179), Section 5 (line 743), and Table 3 (line 860, $\alpha_6 \le 12$):
  `stantonKalbfleischSet6`, `card_stantonKalbfleischSet6`,
  `isIndepSet_stantonKalbfleischSet6`, `isDominatingSet_stantonKalbfleischSet6`,
  `isIndepDominatingSet_stantonKalbfleischSet6`,
  `indepDominationNumber_hypercubeGraph_six_le`.
* Section 5, Theorem 2 (`\label{alpha_value22}`, lines 739–744):
  `sevenMulPowSubOne`, `two_mul_sevenMulPowSubOne_add_one`,
  `exists_isIndepDominatingSet_sevenMulPowSubOne`,
  `indepDominationNumber_seven_mul_pow_sub_one_le`,
  `indepDominationNumber_le_of_eq_seven_mul_pow_sub_one`,
  `three_mul_pow_series_values`.
* Section 5, Theorem 3 (`\label{alpha_value2}`, lines 745–752) and Section 6.2 (line 786):
  `exists_isIndepDominatingSet_card_eq_three_mul_pow`,
  `indepDominationNumber_le_three_mul_pow_of_le`,
  `four_mul_three_mul_pow_sub_two_eq_three_mul_pow`,
  `three_mul_pow_sub_two_lt_pow`.
* Section 5, Theorem 4 (`\label{alpha_value3}`, lines 768–773) and Section 6.2 (line 787):
  `exists_isIndepDominatingSet_card_eq_pow_sub`,
  `indepDominationNumber_le_pow_sub_of_le`,
  `rat_lt_seven_mul_zpow_sub_one_iff`.
* Section 6.1–6.2 and Table 2 (lines 776–815):
  `nat_log_succ_eq_iff`, `four_mul_succ_lt_seven_mul_pow_iff`,
  `indepDominationNumber_dyadic_interval_cases`, `indepDominationNumber_le_of_pos`.
* Section 6.3 and Table 3 (`\label{table1to31}`, lines 841–918; note Table 3 line 908 prints
  $3 \times 2^{57}$ at $n = 60$, whereas Theorem 3 yields the sharper $3 \times 2^{53}$ proved
  here):
  `indepDominationNumber_hypercubeGraph_two_le`,
  `indepDominationNumber_hypercubeGraph_five_le`,
  `indepDominationNumber_hypercubeGraph_six_le_three_mul_two_sq`,
  `indepDominationNumber_hypercubeGraph_eight_to_twelve`,
  `indepDominationNumber_hypercubeGraph_thirteen_le`,
  `indepDominationNumber_hypercubeGraph_fourteen_le`,
  `indepDominationNumber_hypercubeGraph_fifteen`,
  `indepDominationNumber_hypercubeGraph_twenty_seven_to_thirty`,
  `indepDominationNumber_hypercubeGraph_thirty_one`,
  `indepDominationNumber_hypercubeGraph_fifty_five_to_sixty_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_06671

/-! ### 1. Base Case $Q_6$: Stanton–Kalbfleisch 12-Element Independent Dominating Set -/

section BaseCaseQ6

/-- Explicit 12-element Stanton–Kalbfleisch independent dominating set of the 6-dimensional
hypercube $Q_6$, formed by four 3-element blocks of 6-bit words under cyclic 3-coordinate shifts. -/
def stantonKalbfleischSet6 : Finset (Fin 6 → Bool) :=
  {![false, false, false, false, false, true],
   ![false, false, false, false, true, false],
   ![false, false, false, true, false, false],
   ![false, false, true, true, true, true],
   ![false, true, false, true, true, true],
   ![true, false, false, true, true, true],
   ![false, true, true, false, false, false],
   ![true, false, true, false, false, false],
   ![true, true, false, false, false, false],
   ![true, true, true, false, true, true],
   ![true, true, true, true, false, true],
   ![true, true, true, true, true, false]}

/-- `stantonKalbfleischSet6` has cardinality $12$. -/
@[simp]
theorem card_stantonKalbfleischSet6 : stantonKalbfleischSet6.card = 12 := by
  decide

/-- `stantonKalbfleischSet6` is an independent set of the 6-dimensional hypercube $Q_6$. -/
theorem isIndepSet_stantonKalbfleischSet6 :
    (SimpleGraph.hypercubeGraph 6).IsIndepSet
      (stantonKalbfleischSet6 : Set (Fin 6 → Bool)) := by
  decide

/-- `stantonKalbfleischSet6` is a dominating set of the 6-dimensional hypercube $Q_6$. -/
theorem isDominatingSet_stantonKalbfleischSet6 :
    (SimpleGraph.hypercubeGraph 6).IsDominatingSet
      (stantonKalbfleischSet6 : Set (Fin 6 → Bool)) := by
  decide

/-- `stantonKalbfleischSet6` is an independent dominating set of the 6-dimensional hypercube
$Q_6$. -/
theorem isIndepDominatingSet_stantonKalbfleischSet6 :
    (SimpleGraph.hypercubeGraph 6).IsIndepDominatingSet
      (stantonKalbfleischSet6 : Set (Fin 6 → Bool)) :=
  ⟨isIndepSet_stantonKalbfleischSet6, isDominatingSet_stantonKalbfleischSet6⟩

/-- The independent domination number of the 6-dimensional hypercube $Q_6$ is at most $12$:
$\alpha_6 \le 12$. -/
theorem indepDominationNumber_hypercubeGraph_six_le :
    (SimpleGraph.hypercubeGraph 6).indepDominationNumber ≤ 12 :=
  ((SimpleGraph.hypercubeGraph 6).indepDominationNumber_le_of_isIndepDominatingSet
    isIndepDominatingSet_stantonKalbfleischSet6).trans_eq card_stantonKalbfleischSet6

end BaseCaseQ6

/-! ### 2. Dimension Sequence $n_k = 7 \times 2^{k-2} - 1$ and Arithmetic Bounds -/

section SevenMulPowSubOne

/-- The odd-dimension sequence $n_k = 7 \times 2^{k-2} - 1$ generated by iterating
$p \mapsto 2p + 1$ starting from $n_2 = 6$ ($6, 13, 27, 55, 111, 223, \dots$). -/
def sevenMulPowSubOne (k : ℕ) : ℕ :=
  7 * 2 ^ (k - 2) - 1

/-- Definitional unfolding of `sevenMulPowSubOne`. -/
lemma sevenMulPowSubOne_def (k : ℕ) :
    sevenMulPowSubOne k = 7 * 2 ^ (k - 2) - 1 := rfl

/-- At $k = 2$, $7 \times 2^{2-2} - 1 = 6$. -/
theorem sevenMulPowSubOne_two : sevenMulPowSubOne 2 = 6 := rfl

/-- At $k = 3$, $7 \times 2^{3-2} - 1 = 13$. -/
theorem sevenMulPowSubOne_three : sevenMulPowSubOne 3 = 13 := rfl

/-- At $k = 4$, $7 \times 2^{4-2} - 1 = 27$. -/
theorem sevenMulPowSubOne_four : sevenMulPowSubOne 4 = 27 := rfl

/-- At $k = 5$, $7 \times 2^{5-2} - 1 = 55$. -/
theorem sevenMulPowSubOne_five : sevenMulPowSubOne 5 = 55 := rfl

/-- At $k = 6$, $7 \times 2^{6-2} - 1 = 111$. -/
theorem sevenMulPowSubOne_six : sevenMulPowSubOne 6 = 111 := rfl

/-- At $k = 7$, $7 \times 2^{7-2} - 1 = 223$. -/
theorem sevenMulPowSubOne_seven : sevenMulPowSubOne 7 = 223 := rfl

/-- For every $k > 1$, the odd-dimension step $p \mapsto 2p + 1$ maps `sevenMulPowSubOne k` to
`sevenMulPowSubOne (k + 1)`. -/
theorem two_mul_sevenMulPowSubOne_add_one {k : ℕ} (hk : 1 < k) :
    2 * sevenMulPowSubOne k + 1 = sevenMulPowSubOne (k + 1) := by
  simp only [sevenMulPowSubOne_def]
  have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
  have h1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
  rw [hsub, pow_succ]
  omega

/-- For every $k > 1$, $k + 2 \le 7 \times 2^{k-2} - 1$, ensuring that the exponent $n - k - 2$ is
non-negative whenever $n \ge 7 \times 2^{k-2} - 1$. -/
theorem add_two_le_sevenMulPowSubOne {k : ℕ} (hk : 1 < k) :
    k + 2 ≤ sevenMulPowSubOne k := by
  simp only [sevenMulPowSubOne_def]
  have hle : k - 2 ≤ 2 ^ (k - 2) - 1 := le_two_pow_sub_one (k - 2)
  have h1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
  omega

/-- For every $k > 1$, $7 \times 2^{k-2} - 1 < 2^{k+1} - 1$, so the upper subinterval
$[7 \times 2^{k-2} - 1, 2^{k+1} - 1)$ is non-empty for every $k > 1$. -/
theorem sevenMulPowSubOne_lt_two_pow_succ_sub_one {k : ℕ} (hk : 1 < k) :
    sevenMulPowSubOne k < 2 ^ (k + 1) - 1 := by
  simp only [sevenMulPowSubOne_def]
  have hk_eq : k + 1 = (k - 2) + 3 := by omega
  have hpow : 2 ^ (k + 1) = 8 * 2 ^ (k - 2) := by
    rw [hk_eq, pow_add]
    ring
  have h1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
  omega

/-- For every $k > 1$, $2^k - 1 < 7 \times 2^{k-2} - 1$, so the lower subinterval
$[2^k - 1, 7 \times 2^{k-2} - 1)$ is non-empty for every $k > 1$. -/
theorem two_pow_sub_one_lt_sevenMulPowSubOne {k : ℕ} (hk : 1 < k) :
    2 ^ k - 1 < sevenMulPowSubOne k := by
  simp only [sevenMulPowSubOne_def]
  have hk_eq : k = (k - 2) + 2 := by omega
  have hpow : 2 ^ k = 4 * 2 ^ (k - 2) := by
    nth_rw 1 [hk_eq]
    rw [pow_add]
    ring
  have h1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
  omega

end SevenMulPowSubOne

/-! ### 3. Section 5: Improved Upper Bound on the Sequence $n = 7 \times 2^{k-2} - 1$ -/

section OddSeriesUpperBound

/-- Constructive existence of an independent dominating set of cardinality
$3 \times 2^{(7 \times 2^{k-2} - 1) - k - 2}$ in the hypercube $Q_{7 \times 2^{k-2} - 1}$ for every
$k > 1$, obtained by iterating `procedure2` from `stantonKalbfleischSet6` in $Q_6$. -/
theorem exists_isIndepDominatingSet_sevenMulPowSubOne {k : ℕ} (hk : 1 < k) :
    ∃ S : Finset (Fin (7 * 2 ^ (k - 2) - 1) → Bool),
      (SimpleGraph.hypercubeGraph (7 * 2 ^ (k - 2) - 1)).IsIndepDominatingSet
        (S : Set (Fin (7 * 2 ^ (k - 2) - 1) → Bool)) ∧
      S.card = 3 * 2 ^ ((7 * 2 ^ (k - 2) - 1) - k - 2) := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨stantonKalbfleischSet6, isIndepDominatingSet_stantonKalbfleischSet6,
      card_stantonKalbfleischSet6⟩
  | succ m hm ih =>
    obtain ⟨S, hS, hcard⟩ := ih
    let p : ℕ := 7 * 2 ^ (m - 2) - 1
    let S' : Finset (Fin (2 * p + 1) → Bool) := procedure2 S
    have hS' :
        (SimpleGraph.hypercubeGraph (2 * p + 1)).IsIndepDominatingSet
          (S' : Set (Fin (2 * p + 1) → Bool)) :=
      isIndepDominatingSet_procedure2 hS
    have hle : m + 2 ≤ p := add_two_le_sevenMulPowSubOne hm
    have hcard' : S'.card = 3 * 2 ^ ((2 * p + 1) - (m + 1) - 2) := by
      dsimp [S']
      rw [card_procedure2, hcard]
      calc
        2 ^ p * (3 * 2 ^ (p - m - 2)) = 3 * (2 ^ p * 2 ^ (p - m - 2)) := by ring
        _ = 3 * 2 ^ (p + (p - m - 2)) := by rw [← pow_add]
        _ = 3 * 2 ^ ((2 * p + 1) - (m + 1) - 2) := by
          congr 2
          omega
    have hdim : 2 * p + 1 = 7 * 2 ^ (m + 1 - 2) - 1 :=
      two_mul_sevenMulPowSubOne_add_one hm
    exact hdim ▸ ⟨S', hS', hcard'⟩

/-- For every $k > 1$, the independent domination number of $Q_{7 \times 2^{k-2} - 1}$ is at most
$3 \times 2^{(7 \times 2^{k-2} - 1) - k - 2}$. -/
theorem indepDominationNumber_seven_mul_pow_sub_one_le {k : ℕ} (hk : 1 < k) :
    (SimpleGraph.hypercubeGraph (7 * 2 ^ (k - 2) - 1)).indepDominationNumber ≤
      3 * 2 ^ ((7 * 2 ^ (k - 2) - 1) - k - 2) := by
  obtain ⟨S, hS, hcard⟩ := exists_isIndepDominatingSet_sevenMulPowSubOne hk
  exact ((SimpleGraph.hypercubeGraph
    (7 * 2 ^ (k - 2) - 1)).indepDominationNumber_le_of_isIndepDominatingSet hS).trans_eq hcard

/-- For $n = 7 \times 2^{k-2} - 1$, where $k > 1$, the independent domination number of the
$n$-dimensional hypercube $Q_n$ satisfies $\alpha_n \le 3 \times 2^{n - k - 2}$. -/
theorem indepDominationNumber_le_of_eq_seven_mul_pow_sub_one {n k : ℕ}
    (hk : 1 < k) (hn : n = 7 * 2 ^ (k - 2) - 1) :
    (SimpleGraph.hypercubeGraph n).indepDominationNumber ≤ 3 * 2 ^ (n - k - 2) := by
  subst hn
  exact indepDominationNumber_seven_mul_pow_sub_one_le hk

/-- Explicit cardinalities $|S_n| = 12 \times 2^6$, $12 \times 2^{19}$, and $12 \times 2^{46}$ for
$n = 13, 27, 55$ ($k = 3, 4, 5$) in the iterated `procedure2` series starting from $|S_6| = 12$. -/
theorem three_mul_pow_series_values :
    3 * 2 ^ (13 - 3 - 2) = 12 * 2 ^ 6 ∧
    3 * 2 ^ (27 - 4 - 2) = 12 * 2 ^ 19 ∧
    3 * 2 ^ (55 - 5 - 2) = 12 * 2 ^ 46 := by
  decide

end OddSeriesUpperBound

/-! ### 4. Section 5 & 6.2: Improved Bound on $7 \times 2^{k-2} - 1 \le n < 2^{k+1} - 1$ -/

section ImprovedRangeUpperBound

/-- Constructive existence of an independent dominating set of cardinality $3 \times 2^{n - k - 2}$
in $Q_n$ for every $k > 1$ and $n \ge 7 \times 2^{k-2} - 1$, obtained by iterating `procedure1`
from $Q_{7 \times 2^{k-2} - 1}$. -/
theorem exists_isIndepDominatingSet_card_eq_three_mul_pow {n k : ℕ}
    (hk : 1 < k) (hlo : 7 * 2 ^ (k - 2) - 1 ≤ n) :
    ∃ S : Finset (Fin n → Bool),
      (SimpleGraph.hypercubeGraph n).IsIndepDominatingSet (S : Set (Fin n → Bool)) ∧
      S.card = 3 * 2 ^ (n - k - 2) := by
  let m : ℕ := 7 * 2 ^ (k - 2) - 1
  have hm_ge : k + 2 ≤ m := add_two_le_sevenMulPowSubOne hk
  have hm_pos : 0 < m := by omega
  obtain ⟨S₀, hS₀, hcard₀⟩ := exists_isIndepDominatingSet_sevenMulPowSubOne hk
  obtain ⟨S, hS, hcard⟩ := exists_isIndepDominatingSet_card_eq_pow_sub_mul hm_pos hlo hS₀
  refine ⟨S, hS, ?_⟩
  rw [hcard, hcard₀]
  calc
    2 ^ (n - m) * (3 * 2 ^ (m - k - 2)) = 3 * (2 ^ (n - m) * 2 ^ (m - k - 2)) := by ring
    _ = 3 * 2 ^ ((n - m) + (m - k - 2)) := by rw [← pow_add]
    _ = 3 * 2 ^ (n - k - 2) := by
      congr 2
      omega

/-- For every $k > 1$ and $n \ge 7 \times 2^{k-2} - 1$, the independent domination number of $Q_n$
satisfies $\alpha_n \le 3 \times 2^{n - k - 2}$. -/
theorem indepDominationNumber_le_three_mul_pow_of_le {n k : ℕ}
    (hk : 1 < k) (hlo : 7 * 2 ^ (k - 2) - 1 ≤ n) :
    (SimpleGraph.hypercubeGraph n).indepDominationNumber ≤ 3 * 2 ^ (n - k - 2) := by
  obtain ⟨S, hS, hcard⟩ := exists_isIndepDominatingSet_card_eq_three_mul_pow hk hlo
  exact ((SimpleGraph.hypercubeGraph n).indepDominationNumber_le_of_isIndepDominatingSet
    hS).trans_eq hcard

/-- For $k > 1$ and $n \ge 7 \times 2^{k-2} - 1$,
$4 \times (3 \times 2^{n - k - 2}) = 3 \times 2^{n - k}$, expressing the improved bound
$3 \times 2^{n - k - 2}$ as $\frac{3}{4} \cdot 2^{n - k}$. -/
theorem four_mul_three_mul_pow_sub_two_eq_three_mul_pow {n k : ℕ}
    (hk : 1 < k) (hlo : 7 * 2 ^ (k - 2) - 1 ≤ n) :
    4 * (3 * 2 ^ (n - k - 2)) = 3 * 2 ^ (n - k) := by
  have hm_ge : k + 2 ≤ 7 * 2 ^ (k - 2) - 1 := add_two_le_sevenMulPowSubOne hk
  calc
    4 * (3 * 2 ^ (n - k - 2)) = 3 * (2 ^ (n - k - 2) * 2 ^ 2) := by ring
    _ = 3 * 2 ^ ((n - k - 2) + 2) := by rw [← pow_add]
    _ = 3 * 2 ^ (n - k) := by
      congr 2
      omega

/-- For $k > 1$ and $n \ge 7 \times 2^{k-2} - 1$, the bound $3 \times 2^{n - k - 2}$ is strictly
smaller than the Mane–Waphare bound $2^{n - k}$: $3 \times 2^{n - k - 2} < 2^{n - k}$. -/
theorem three_mul_pow_sub_two_lt_pow {n k : ℕ}
    (hk : 1 < k) (hlo : 7 * 2 ^ (k - 2) - 1 ≤ n) :
    3 * 2 ^ (n - k - 2) < 2 ^ (n - k) := by
  have hmul := four_mul_three_mul_pow_sub_two_eq_three_mul_pow hk hlo
  have hpos : 0 < 2 ^ (n - k - 2) := by positivity
  omega

end ImprovedRangeUpperBound

/-! ### 5. Section 5 & 6.2: Complementary Bound and Dyadic Partition -/

section ComplementaryRangeUpperBound

/-- Constructive existence of an independent dominating set of cardinality $2^{n - k}$ in $Q_n$ for
every $k > 0$ and $n \ge 2^k - 1$, obtained by iterating `procedure1` from $Q_{2^k - 1}$. -/
theorem exists_isIndepDominatingSet_card_eq_pow_sub {n k : ℕ}
    (hk : 0 < k) (hlo : 2 ^ k - 1 ≤ n) :
    ∃ S : Finset (Fin n → Bool),
      (SimpleGraph.hypercubeGraph n).IsIndepDominatingSet (S : Set (Fin n → Bool)) ∧
      S.card = 2 ^ (n - k) := by
  let m : ℕ := 2 ^ k - 1
  have hm_ge : k ≤ m := le_two_pow_sub_one k
  have hm_pos : 0 < m := by omega
  obtain ⟨S₀, hS₀, hcard₀⟩ := exists_isIndepDominatingSet_pow_two_sub_one hk
  obtain ⟨S, hS, hcard⟩ := exists_isIndepDominatingSet_card_eq_pow_sub_mul hm_pos hlo hS₀
  refine ⟨S, hS, ?_⟩
  rw [hcard, hcard₀, ← pow_add]
  congr 1
  omega

/-- For every $k > 0$ and $n \ge 2^k - 1$, the independent domination number of $Q_n$ satisfies
$\alpha_n \le 2^{n - k}$. -/
theorem indepDominationNumber_le_pow_sub_of_le {n k : ℕ}
    (hk : 0 < k) (hlo : 2 ^ k - 1 ≤ n) :
    (SimpleGraph.hypercubeGraph n).indepDominationNumber ≤ 2 ^ (n - k) := by
  obtain ⟨S, hS, hcard⟩ := exists_isIndepDominatingSet_card_eq_pow_sub hk hlo
  exact ((SimpleGraph.hypercubeGraph n).indepDominationNumber_le_of_isIndepDominatingSet
    hS).trans_eq hcard

/-- For every $n, k \in \mathbb{N}$, the dyadic index $k = \lfloor \log_2(n + 1) \rfloor$ is
characterized by the half-open interval $2^k - 1 \le n < 2^{k + 1} - 1$. -/
theorem nat_log_succ_eq_iff (n k : ℕ) :
    Nat.log 2 (n + 1) = k ↔ 2 ^ k - 1 ≤ n ∧ n < 2 ^ (k + 1) - 1 := by
  have hpos : n + 1 ≠ 0 := Nat.succ_ne_zero n
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have hlo : 2 ^ k ≤ n + 1 ↔ 2 ^ k - 1 ≤ n := by omega
  have hhi : n + 1 < 2 ^ (k + 1) ↔ n < 2 ^ (k + 1) - 1 := by omega
  rw [← hlo, ← hhi]
  constructor
  · rintro rfl
    exact ⟨Nat.pow_log_le_self 2 hpos, Nat.lt_pow_succ_log_self (by decide) (n + 1)⟩
  · rintro ⟨hle, hlt⟩
    exact le_antisymm
      (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) hpos).mpr hlt))
      ((Nat.le_log_iff_pow_le (by decide) hpos).mpr hle)

/-- For every $k > 1$, the division-free threshold $4(n + 1) < 7 \cdot 2^k$ is equivalent to the
integer split $n < 7 \times 2^{k - 2} - 1$. -/
theorem four_mul_succ_lt_seven_mul_pow_iff {n k : ℕ} (hk : 1 < k) :
    4 * (n + 1) < 7 * 2 ^ k ↔ n < 7 * 2 ^ (k - 2) - 1 := by
  have hk_eq : k = (k - 2) + 2 := by omega
  have hpow : 2 ^ k = 4 * 2 ^ (k - 2) := by
    nth_rw 1 [hk_eq]
    rw [pow_add]
    ring
  have h1 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
  rw [hpow]
  omega

/-- Over $\mathbb{Q}$, for every $n, k \in \mathbb{N}$ (including $k = 1$, where
$7 \cdot 2^{-1} - 1 = 5/2$), the rational inequality $n < 7 \times 2^{k - 2} - 1$ is equivalent to
$4(n + 1) < 7 \cdot 2^k$. -/
theorem rat_lt_seven_mul_zpow_sub_one_iff (n k : ℕ) :
    (n : ℚ) < 7 * (2 : ℚ) ^ ((k : ℤ) - 2) - 1 ↔ 4 * (n + 1) < 7 * 2 ^ k := by
  have hz : (2 : ℚ) ^ ((k : ℤ) - 2) * (4 : ℚ) = (2 : ℚ) ^ k := by
    have h4 : (4 : ℚ) = (2 : ℚ) ^ (2 : ℤ) := by norm_num
    rw [h4, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), sub_add_cancel, zpow_natCast]
  have hEq : (7 * (2 : ℚ) ^ ((k : ℤ) - 2)) * 4 = (7 * 2 ^ k : ℚ) := by
    calc
      (7 * (2 : ℚ) ^ ((k : ℤ) - 2)) * 4 = 7 * ((2 : ℚ) ^ ((k : ℤ) - 2) * 4) := by ring
      _ = 7 * (2 : ℚ) ^ k := by rw [hz]
  constructor
  · intro h
    have hq : (4 * (n + 1) : ℚ) < (7 * 2 ^ k : ℚ) := by linarith
    exact_mod_cast hq
  · intro h
    have hq : (4 * (n + 1) : ℚ) < (7 * 2 ^ k : ℚ) := by exact_mod_cast h
    linarith

/-- Partition of the dyadic dimension interval $2^k - 1 \le n < 2^{k+1} - 1$ ($k > 1$):
identifies $k = \lfloor \log_2(n + 1) \rfloor$ and splits into two upper-bound regimes:
- on the lower subinterval $2^k - 1 \le n < 7 \times 2^{k-2} - 1$, $\alpha_n \le 2^{n - k}$;
- on the upper subinterval $7 \times 2^{k-2} - 1 \le n < 2^{k+1} - 1$,
  $\alpha_n \le 3 \times 2^{n - k - 2}$. -/
theorem indepDominationNumber_dyadic_interval_cases {n k : ℕ}
    (hk : 1 < k) (hlo : 2 ^ k - 1 ≤ n) (hhi : n < 2 ^ (k + 1) - 1) :
    Nat.log 2 (n + 1) = k ∧
    ((n < 7 * 2 ^ (k - 2) - 1 ∧
      (SimpleGraph.hypercubeGraph n).indepDominationNumber ≤ 2 ^ (n - k)) ∨
    (7 * 2 ^ (k - 2) - 1 ≤ n ∧
      (SimpleGraph.hypercubeGraph n).indepDominationNumber ≤ 3 * 2 ^ (n - k - 2))) := by
  refine ⟨(nat_log_succ_eq_iff n k).mpr ⟨hlo, hhi⟩, ?_⟩
  by_cases hsplit : n < 7 * 2 ^ (k - 2) - 1
  · exact Or.inl ⟨hsplit, indepDominationNumber_le_pow_sub_of_le (Nat.zero_lt_of_lt hk) hlo⟩
  · have hge : 7 * 2 ^ (k - 2) - 1 ≤ n := Nat.le_of_not_lt hsplit
    exact Or.inr ⟨hge, indepDominationNumber_le_three_mul_pow_of_le hk hge⟩

/-- Global upper bound for every positive dimension $n \ge 1$ with
$k = \lfloor \log_2(n + 1) \rfloor$:
- when $4(n + 1) < 7 \cdot 2^k$ (the lower three-quarters of $[2^k - 1, 2^{k+1} - 1)$, including
  $n \in \{1, 2\}$ for $k = 1$), $\alpha_n \le 2^{n - k}$;
- when $7 \cdot 2^k \le 4(n + 1)$ (which automatically implies $k > 1$ and
  $7 \times 2^{k-2} - 1 \le n < 2^{k+1} - 1$), $\alpha_n \le 3 \times 2^{n - k - 2} < 2^{n - k}$. -/
theorem indepDominationNumber_le_of_pos {n : ℕ} (hn : 1 ≤ n) :
    let k := Nat.log 2 (n + 1)
    (4 * (n + 1) < 7 * 2 ^ k ∧
      (SimpleGraph.hypercubeGraph n).indepDominationNumber ≤ 2 ^ (n - k)) ∨
    (7 * 2 ^ k ≤ 4 * (n + 1) ∧ 1 < k ∧
      (SimpleGraph.hypercubeGraph n).indepDominationNumber ≤ 3 * 2 ^ (n - k - 2) ∧
      3 * 2 ^ (n - k - 2) < 2 ^ (n - k)) := by
  intro k
  have hk_pos : 0 < k :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have hbounds : 2 ^ k - 1 ≤ n ∧ n < 2 ^ (k + 1) - 1 := (nat_log_succ_eq_iff n k).mp rfl
  obtain ⟨hlo, hhi⟩ := hbounds
  by_cases hsplit : 4 * (n + 1) < 7 * 2 ^ k
  · exact Or.inl ⟨hsplit, indepDominationNumber_le_pow_sub_of_le hk_pos hlo⟩
  · have hge4 : 7 * 2 ^ k ≤ 4 * (n + 1) := Nat.le_of_not_lt hsplit
    have hk_gt1 : 1 < k := by
      by_contra hle
      have hk1 : k = 1 := by omega
      rw [hk1] at hhi hge4
      omega
    have hge : 7 * 2 ^ (k - 2) - 1 ≤ n :=
      Nat.le_of_not_lt (mt (four_mul_succ_lt_seven_mul_pow_iff hk_gt1).mpr hsplit)
    exact Or.inr ⟨hge4, hk_gt1, indepDominationNumber_le_three_mul_pow_of_le hk_gt1 hge,
      three_mul_pow_sub_two_lt_pow hk_gt1 hge⟩

end ComplementaryRangeUpperBound

/-! ### 6. Section 6.3 & Table 3: Concrete Dimension Bounds and Exact Values ($n \le 62$) -/

section Table3Benchmarks

/-- For $k = 1$, $n = 2$: $\alpha_2 \le 2$. -/
theorem indepDominationNumber_hypercubeGraph_two_le :
    (SimpleGraph.hypercubeGraph 2).indepDominationNumber ≤ 2 :=
  indepDominationNumber_le_pow_sub_of_le (k := 1) (by decide) (by decide)

/-- For $k = 2$, $n = 5$: $\alpha_5 \le 2^3$. -/
theorem indepDominationNumber_hypercubeGraph_five_le :
    (SimpleGraph.hypercubeGraph 5).indepDominationNumber ≤ 2 ^ 3 :=
  indepDominationNumber_le_pow_sub_of_le (k := 2) (by decide) (by decide)

/-- For $k = 2$, $n = 6$: $\alpha_6 \le 3 \times 2^2$. -/
theorem indepDominationNumber_hypercubeGraph_six_le_three_mul_two_sq :
    (SimpleGraph.hypercubeGraph 6).indepDominationNumber ≤ 3 * 2 ^ 2 :=
  indepDominationNumber_le_three_mul_pow_of_le (k := 2) (by decide) (by decide)

/-- For $k = 3$ and $n \in \{8, 9, 10, 11, 12\}$:
$\alpha_8 \le 2^5$, $\alpha_9 \le 2^6$, $\alpha_{10} \le 2^7$, $\alpha_{11} \le 2^8$, and
$\alpha_{12} \le 2^9$. -/
theorem indepDominationNumber_hypercubeGraph_eight_to_twelve :
    (SimpleGraph.hypercubeGraph 8).indepDominationNumber ≤ 2 ^ 5 ∧
    (SimpleGraph.hypercubeGraph 9).indepDominationNumber ≤ 2 ^ 6 ∧
    (SimpleGraph.hypercubeGraph 10).indepDominationNumber ≤ 2 ^ 7 ∧
    (SimpleGraph.hypercubeGraph 11).indepDominationNumber ≤ 2 ^ 8 ∧
    (SimpleGraph.hypercubeGraph 12).indepDominationNumber ≤ 2 ^ 9 :=
  ⟨indepDominationNumber_le_pow_sub_of_le (k := 3) (by decide) (by decide),
   indepDominationNumber_le_pow_sub_of_le (k := 3) (by decide) (by decide),
   indepDominationNumber_le_pow_sub_of_le (k := 3) (by decide) (by decide),
   indepDominationNumber_le_pow_sub_of_le (k := 3) (by decide) (by decide),
   indepDominationNumber_le_pow_sub_of_le (k := 3) (by decide) (by decide)⟩

/-- For $k = 3$, $n = 13$: $\alpha_{13} \le 3 \times 2^8$. -/
theorem indepDominationNumber_hypercubeGraph_thirteen_le :
    (SimpleGraph.hypercubeGraph 13).indepDominationNumber ≤ 3 * 2 ^ 8 :=
  indepDominationNumber_le_three_mul_pow_of_le (k := 3) (by decide) (by decide)

/-- For $k = 3$, $n = 14$: $\alpha_{14} \le 3 \times 2^9$. -/
theorem indepDominationNumber_hypercubeGraph_fourteen_le :
    (SimpleGraph.hypercubeGraph 14).indepDominationNumber ≤ 3 * 2 ^ 9 :=
  indepDominationNumber_le_three_mul_pow_of_le (k := 3) (by decide) (by decide)

/-- For $k = 4$, $n = 15 = 2^4 - 1$: $\alpha_{15} = 2^{11}$. -/
theorem indepDominationNumber_hypercubeGraph_fifteen :
    (SimpleGraph.hypercubeGraph 15).indepDominationNumber = 2 ^ 11 :=
  indepDominationNumber_hypercubeGraph_eq_of_eq_pow_two_sub_one (k := 4) (by decide) rfl

/-- For $k = 4$ and $n \in \{27, 28, 29, 30\}$:
$\alpha_{27} \le 3 \times 2^{21}$, $\alpha_{28} \le 3 \times 2^{22}$,
$\alpha_{29} \le 3 \times 2^{23}$, and $\alpha_{30} \le 3 \times 2^{24}$. -/
theorem indepDominationNumber_hypercubeGraph_twenty_seven_to_thirty :
    (SimpleGraph.hypercubeGraph 27).indepDominationNumber ≤ 3 * 2 ^ 21 ∧
    (SimpleGraph.hypercubeGraph 28).indepDominationNumber ≤ 3 * 2 ^ 22 ∧
    (SimpleGraph.hypercubeGraph 29).indepDominationNumber ≤ 3 * 2 ^ 23 ∧
    (SimpleGraph.hypercubeGraph 30).indepDominationNumber ≤ 3 * 2 ^ 24 :=
  ⟨indepDominationNumber_le_three_mul_pow_of_le (k := 4) (by decide) (by decide),
   indepDominationNumber_le_three_mul_pow_of_le (k := 4) (by decide) (by decide),
   indepDominationNumber_le_three_mul_pow_of_le (k := 4) (by decide) (by decide),
   indepDominationNumber_le_three_mul_pow_of_le (k := 4) (by decide) (by decide)⟩

/-- For $k = 5$, $n = 31 = 2^5 - 1$: $\alpha_{31} = 2^{26}$. -/
theorem indepDominationNumber_hypercubeGraph_thirty_one :
    (SimpleGraph.hypercubeGraph 31).indepDominationNumber = 2 ^ 26 :=
  indepDominationNumber_hypercubeGraph_eq_of_eq_pow_two_sub_one (k := 5) (by decide) rfl

/-- For $k = 5$ and $n \in \{55, 56, 57, 58, 59, 60, 61, 62\}$:
$\alpha_n \le 3 \times 2^{n - 7}$, yielding $\alpha_{55} \le 3 \times 2^{48}$ through
$\alpha_{62} \le 3 \times 2^{55}$. -/
theorem indepDominationNumber_hypercubeGraph_fifty_five_to_sixty_two :
    (SimpleGraph.hypercubeGraph 55).indepDominationNumber ≤ 3 * 2 ^ 48 ∧
    (SimpleGraph.hypercubeGraph 56).indepDominationNumber ≤ 3 * 2 ^ 49 ∧
    (SimpleGraph.hypercubeGraph 57).indepDominationNumber ≤ 3 * 2 ^ 50 ∧
    (SimpleGraph.hypercubeGraph 58).indepDominationNumber ≤ 3 * 2 ^ 51 ∧
    (SimpleGraph.hypercubeGraph 59).indepDominationNumber ≤ 3 * 2 ^ 52 ∧
    (SimpleGraph.hypercubeGraph 60).indepDominationNumber ≤ 3 * 2 ^ 53 ∧
    (SimpleGraph.hypercubeGraph 61).indepDominationNumber ≤ 3 * 2 ^ 54 ∧
    (SimpleGraph.hypercubeGraph 62).indepDominationNumber ≤ 3 * 2 ^ 55 :=
  ⟨indepDominationNumber_le_three_mul_pow_of_le (k := 5) (by decide) (by decide),
   indepDominationNumber_le_three_mul_pow_of_le (k := 5) (by decide) (by decide),
   indepDominationNumber_le_three_mul_pow_of_le (k := 5) (by decide) (by decide),
   indepDominationNumber_le_three_mul_pow_of_le (k := 5) (by decide) (by decide),
   indepDominationNumber_le_three_mul_pow_of_le (k := 5) (by decide) (by decide),
   indepDominationNumber_le_three_mul_pow_of_le (k := 5) (by decide) (by decide),
   indepDominationNumber_le_three_mul_pow_of_le (k := 5) (by decide) (by decide),
   indepDominationNumber_le_three_mul_pow_of_le (k := 5) (by decide) (by decide)⟩

end Table3Benchmarks

end Papers.arxiv_2205_06671
