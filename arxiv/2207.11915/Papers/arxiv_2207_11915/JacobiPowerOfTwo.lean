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

public import Mathlib.Data.Int.ModEq
public import Papers.arxiv_2207_11915.GaussJordanQDet
public import Papers.arxiv_2207_11915.JacobiRadixWidth
public import Papers.arxiv_2207_11915.ScalarProduct
import Mathlib.Tactic

/-!
# Jacobi Method Width for Power-of-Two Grids and Final Parallelism Resource Theorem

This module formalizes Subsections 3.3.5, 3.3.6, and 3.4 of Valentina N. Aleeva and
Rifkhat Zh. Aleev, *"Parallelism Resource of Numerical Algorithms. Version 1"*
(`arXiv:2207.11915v1`), under standard Lean axioms:

1. **Subsection 3.3.5 — The Width of the Jacobi Method for $KJ = 2^s$**:
   Exact stage operation counts by nesting level when $KJ = 2^s$ together with syntactic
   `opsAtLevel` bridges for `jacobiVExpr`, dominance of the first nesting level, the closed-form
   stage-1 operation formula
   $P(2^s, p) = 5 \cdot 2^s + 2^{s+12-5p} \cdot \frac{2^{5p-10}-1}{31}$, the centered remainder
   $r \in \{-2, -1, 0, 1, 2\}$ with $s \equiv r \pmod{5}$ and stopping stage
   $p = 2 + \frac{s-r}{5}$, the exact power-of-two width formula
   $P_{\mathcal{J}}(2^s) = 5 \cdot 2^s + 2^{2+r} \cdot \frac{2^{s-r}-1}{31}$ for $2^s \ge 8$,
   the stage-$3$ case $s \in \{3, 4, 5, 6, 7\}$, the 5-adic doubling law
   $P_{\mathcal{J}}(2^{5q-2+t}) = 2^t P_{\mathcal{J}}(2^{5q-2})$ for $t \in \{0, 1, 2, 3, 4\}$,
   all $13$ values of $P_{\mathcal{J}}(2^s)$ for $s \in \{0, \dots, 12\}$, and two-sided bounds
   comparing $P_{\mathcal{J}}(2^s)$ with $d(s) = 41 \cdot 2^{s-3}$ and $6 \cdot 2^s$.
   In addition, exact power-of-two syntactic bridges relate `jacobiGridQDetRep`
   (`algOpWidthWN`, `jacobiExactStageTotalOps`, `jacobiExactOuterOpsVPrev`,
   `jacobiExactOuterOpsVEarlier`) to `jacobiStageTotalOps` and `jacobiWidth (2 ^ s)` minus the
   $2K + 2J$ boundary-zero collapse: `jacobiWidth` models the idealized §3.3.4–3.3.6 recurrence,
   while `algOpWidthWN` on `jacobiGridQDetRep` captures literal zero-boundary collapse and
   $(K, J)$ perimeter dependence.
2. **Subsection 3.3.6 — Width Estimations of the Jacobi Method for the General Case**:
   For $s \ge 9$ and $2^{s-1} < KJ < 2^s$, the stopping stage and exact width of $KJ = 2^{s-1}$,
   the exact difference $P_{\mathcal{J}}(2^s) - P_{\mathcal{J}}(2^{s-1})$ and its four
   specializations for $r \in \{-1, 0, 1, 2\}$ plus the $r = -2$ transition case, two-sided
   difference bounds relative to $d(s - 1) = 41 \cdot 2^{s-4}$, and the combined general-case
   width enclosure $P_{\mathcal{J}}(2^{s-1}) < P_{\mathcal{J}}(KJ) < P_{\mathcal{J}}(2^s)$.
3. **Subsection 3.4 — Final Theorem (`\label{th:T2}`)**:
   Unified theorem `final_theorem_parallelism_resource` summarizing syntactic well-typedness,
   realizability, semantic evaluation (including `A.det ≠ 0` unique-branch existence for
   Gauss--Jordan), algorithm height (for all nonempty grids $K, J \ge 1$ including $K = J = 1$
   and runtime-parameterized `jacobiGridParamQDet`), and algorithm width (list, expression- and
   operation-deduplicated widths, `algOpWidthWN` bounds/tightness, power-of-two bridges, and
   idealized `jacobiWidth` formulas, with zero dummy `Nbar` parameters) of `scalarProductQDetRep`
   ($\mathcal{S}$), `gaussJordanQDetRep` ($\mathcal{G}$), and `jacobiGridQDetRep` /
   `jacobiGridParamQDet` / `jacobiWidth` ($\mathcal{J}$).

## Main declarations

- `Papers.«arxiv-2207.11915».jacobiOpsVp_pow_two_one`, `jacobiOpsVp_pow_two_two`,
  `jacobiOpsVp_pow_two_three_four_five`, `jacobiOpsVPrev_pow_two_one_two_three`,
  `jacobiOpsVPrev_pow_two_four`, `jacobiOpsVPrev_pow_two_five`, `jacobiOpsVEarlier_pow_two`,
  `jacobiOpsVEarlier_pow_two_v1`, `opsAtLevel_jacobiVExpr_vPrev_one_two_three`,
  `opsAtLevel_jacobiVExpr_vPrev_four`, `opsAtLevel_jacobiVExpr_vPrev_five`,
  `opsAtLevel_jacobiVExpr_earlier`, `opsAtLevel_jacobiVExpr_earlier_v1`: stage operation counts
  and syntactic `jacobiVExpr` operation-count bridges for $KJ = 2^s$.
- `Papers.«arxiv-2207.11915».thirtyOne_dvd_pow_five_sub_one`, `jacobiPowTwoStageOps`,
  `jacobiStageTotalOps_pow_two_lt_one`, `jacobiStageWidth_pow_two_eq`: first-level operation
  dominance and closed-form stage width $P(2^s, p)$.
- `Papers.«arxiv-2207.11915».centeredMod5`, `jacobiPowTwoStopStage`,
  `jacobiStageWidth_pow_two_stopStage`, `jacobiWidth_pow_two`: centered remainder
  $r \in \{-2, -1, 0, 1, 2\}$, stopping stage $p = 2 + \frac{s-r}{5}$, and exact width
  $P_{\mathcal{J}}(2^s)$ for $s \ge 3$.
- `Papers.«arxiv-2207.11915».jacobiPowTwoStopStage_eq_three_iff`,
  `jacobiWidth_pow_two_of_stopStage_three`, `jacobiWidth_pow_five_mul_sub_two`,
  `jacobiWidth_pow_five_mul_sub_two_add`, `jacobiWidth_pow_two_table_two`, `jacobiLowerApprox`,
  `pow_five_sub_one_div_thirtyOne_bounds`, `jacobiPowTwo_frac_bounds`,
  `jacobiWidth_pow_two_estimates`: stage-$3$ characterization, 5-adic doubling law, table values,
  and two-sided bounds on $(2^{s-r} - 1) / 31$ and $P_{\mathcal{J}}(2^s)$ for $s \ge 8$.
- `Papers.«arxiv-2207.11915».jacobiExactOuterOpsVPrev_pow_two`,
  `jacobiExactOuterOpsVEarlier_pow_two`, `jacobiExactStageTotalOps_pow_two_stage_one`,
  `jacobiExactStageTotalOps_pow_two_ge_two`, `jacobiStageTotalOps_pow_two_le_jacobiWidth`,
  `algOpWidthWN_jacobiGridQDetRep_pow_two_le`, `algOpWidthWN_distinctGridCoeffs_pow_two`,
  `algOpWidthWN_jacobiGridQDetRep_pow_two_sub_le`, `algOpWidthWN_distinctGridCoeffs_pow_two_sub`,
  `algOpWidthWN_distinctGridCoeffs_four_eight`: exact power-of-two syntactic bridges between
  `jacobiGridQDetRep` (`algOpWidthWN`, `jacobiExactStageTotalOps`) and `jacobiWidth (2 ^ s)`
  minus the $2K + 2J$ boundary drop.
- `Papers.«arxiv-2207.11915».jacobiWidth_pow_two_pred_of_ne_neg_two`,
  `jacobiWidth_pow_two_pred_of_eq_neg_two`, `jacobiWidth_pow_two_sub_pred_of_ne_neg_two`,
  `jacobiWidth_pow_two_sub_pred_of_eq_neg_two`,
  `jacobiWidth_pow_two_sub_pred_bounds_of_ne_neg_two`,
  `jacobiWidth_pow_two_sub_pred_bounds_of_eq_neg_two`,
  `jacobiWidth_general_est_of_ne_neg_two`, `jacobiWidth_general_est_of_eq_neg_two`:
  width of $2^{s-1}$, exact differences, difference bounds, and general-case width estimations.
- `Papers.«arxiv-2207.11915».final_theorem_parallelism_resource`: Final Theorem 2 (`\label{th:T2}`)
  for $\mathcal{S}$, $\mathcal{G}$, and $\mathcal{J}$ (well-typedness, realizability, semantic
  evaluation with `A.det ≠ 0`, general $K, J \ge 1$ and parameterized heights, and list,
  deduplicated, `algOpWidthWN`, power-of-two exact, and idealized `jacobiWidth` widths).

## Source correspondence

- Subsection 3.3.5 (`\label{sss:w2}`, lines 1665–1947 of
  `AleevaAleevV1.tex`): Lemma 9 (`\label{l:nol}`, lines
  1671–1713, including syntactic `opsAtLevel_jacobiVExpr_*` bridges), Lemma 10 (`\label{l:1nl}`,
  `\label{no}`, lines 1715–1740), Lemma 11 (`\label{l:finp}`, lines 1742–1789), Proposition 4
  (`\label{p:wJ2}`, `\label{wJ2}`, lines 1792–1818), Remark 11 (`\label{r:p3}`, lines 1821–1844),
  Corollary 2 (lines 1847–1860), Table 2 (`\label{t:2}`, lines 1863–1879), and Corollary 3
  (`\label{c:est}`, `\label{e:estfrac}`, lines 1888–1946).
- Subsection 3.3.6 (`\label{sss:est}`, lines 1949–2160): Remark 12 (lines 1951–1968), Lemma 12
  (`\label{l:finp(s-1)}`, lines 1970–2034), Lemma 13 (`\label{l:dif}`, lines 2036–2080), Lemma 14
  (`\label{l:difner}`, lines 2082–2123), and Proposition 5 (`\label{p:gest}`, lines 2125–2159).
- Subsection 3.4 (`\label{th:T2}`, lines 2162–2219): Final Theorem 2 (`\label{th:T2}`,
  `final_theorem_parallelism_resource`).
-/

@[expose] public section

namespace Papers.arxiv_2207_11915

open scoped BigOperators

/-! ### Subsection 3.3.5: The Width of the Jacobi Method for $KJ = 2^s$ -/

/-- Exact power-of-two quotient identity $\lfloor 2^s / 2^q \rfloor = 2^{s-q}$ for $q \le s$. -/
theorem pow_two_div_pow_two {s q : ℕ} (hq : q ≤ s) : 2 ^ s / 2 ^ q = 2 ^ (s - q) := by
  have h : 2 ^ s = 2 ^ (s - q) * 2 ^ q := by rw [← pow_add, Nat.sub_add_cancel hq]
  rw [h, Nat.mul_div_cancel _ (by positivity)]

/-- At any stage $p \ge 1$ for $KJ = 2^s$, the first nesting level of $V_p$ executes
$4 \cdot 2^s = 2^{2+s}$ operations. -/
theorem jacobiOpsVp_pow_two_one (s : ℕ) : jacobiOpsVp (2 ^ s) 1 = 2 ^ (2 + s) := by
  rw [jacobiOpsVp_one, pow_add]; ring

/-- At any stage $p \ge 1$ for $KJ = 2^s$, the second nesting level of $V_p$ executes
$2 \cdot 2^s = 2^{1+s}$ operations. -/
theorem jacobiOpsVp_pow_two_two (s : ℕ) : jacobiOpsVp (2 ^ s) 2 = 2 ^ (1 + s) := by
  rw [jacobiOpsVp_two, pow_add]; ring

/-- At any stage $p \ge 1$ for $KJ = 2^s$, nesting levels $l \in \{3, 4, 5\}$ of $V_p$ execute
$2^s$ operations each. -/
theorem jacobiOpsVp_pow_two_three_four_five (s l : ℕ) (hl : l ∈ ({3, 4, 5} : Finset ℕ)) :
    jacobiOpsVp (2 ^ s) l = 2 ^ s :=
  jacobiOpsVp_of_mem_three_four_five (2 ^ s) l hl

/-- At any stage $p \ge 2$ for $KJ = 2^s$, nesting levels $l \in \{1, 2, 3\}$ of $v^{p-1}$ execute
$2^s$ operations each. -/
theorem jacobiOpsVPrev_pow_two_one_two_three (s l : ℕ) (hl : l ∈ ({1, 2, 3} : Finset ℕ)) :
    jacobiOpsVPrev (2 ^ s) l = 2 ^ s :=
  jacobiOpsVPrev_of_mem_one_two_three (2 ^ s) l hl

/-- At any stage $p \ge 2$ for $KJ = 2^s$ with $s \ge 1$, the fourth nesting level of $v^{p-1}$
executes $2^s / 2 = 2^{s-1}$ operations. -/
theorem jacobiOpsVPrev_pow_two_four {s : ℕ} (hs : 1 ≤ s) :
    jacobiOpsVPrev (2 ^ s) 4 = 2 ^ (s - 1) := by
  rw [jacobiOpsVPrev_four]; simpa using pow_two_div_pow_two (s := s) (q := 1) hs

/-- At any stage $p \ge 2$ for $KJ = 2^s$ with $s \ge 2$, the fifth nesting level of $v^{p-1}$
executes $2^s / 4 = 2^{s-2}$ operations. -/
theorem jacobiOpsVPrev_pow_two_five {s : ℕ} (hs : 2 ≤ s) :
    jacobiOpsVPrev (2 ^ s) 5 = 2 ^ (s - 2) := by
  rw [jacobiOpsVPrev_five, show (4 : ℕ) = 2 ^ 2 by norm_num, pow_two_div_pow_two hs]

/-- Denominator identity $2^{2+l} \times 32^{t-2} = 2^{5t+l-8}$ for $t \ge 2$. -/
private theorem pow_two_mul_pow_thirtyTwo (t l : ℕ) (ht : 2 ≤ t) :
    2 ^ (2 + l) * 32 ^ (t - 2) = 2 ^ (5 * t + l - 8) := by
  rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega

/-- At stage $p \ge 3$ with $s \ge 5p - 8$, the number of operations executed at nesting level
$l \in \{1, 2, 3, 4, 5\}$ to compute $v^{p-t}$ ($2 \le t \le p - 1$) is
$\frac{2^s}{2^{2+l} \times 32^{t-2}} = 2^{s+8-l-5t}$. -/
theorem jacobiOpsVEarlier_pow_two {s p t l : ℕ} (hp : 3 ≤ p) (hs : 5 * p - 8 ≤ s)
    (ht2 : 2 ≤ t) (htp : t ≤ p - 1) (hl : l ∈ Finset.Icc 1 5) :
    jacobiOpsVEarlier (2 ^ s) t l = 2 ^ (s + 8 - l - 5 * t) := by
  have hl5 : l ≤ 5 := (Finset.mem_Icc.mp hl).2
  rw [jacobiOpsVEarlier_def, pow_two_mul_pow_thirtyTwo t l ht2, pow_two_div_pow_two (by omega)]
  congr 1; omega

/-- At stage $p \ge 3$ with $s \ge 5p - 8$, the number of operations executed at nesting level
$l \in \{1, 2, 3, 4, 5\}$ to compute $v^1$ ($t = p - 1$) is
$\frac{2^s}{2^{2+l} \times 32^{p-3}} = 2^{s+13-l-5p}$. -/
theorem jacobiOpsVEarlier_pow_two_v1 {s p l : ℕ} (hp : 3 ≤ p) (hs : 5 * p - 8 ≤ s)
    (hl : l ∈ Finset.Icc 1 5) :
    jacobiOpsVEarlier (2 ^ s) (p - 1) l = 2 ^ (s + 13 - l - 5 * p) := by
  rw [jacobiOpsVEarlier_pow_two hp hs (by omega) le_rfl hl]; congr 1; omega

/-- Counterexample witness at $(p, t, s, l) = (4, 2, 12, 1)$ (satisfying $p \ge 3$,
$s \ge 5p - 8 = 12$, $2 \le t \le p - 1$, and $l \in \{1, \dots, 5\}$) showing that the two
right-hand side exponents $2^{s-l-5p+13}$ and $2^{s-l-5t+8}$ for $v^{p-t}$ and $v^1$ are
transposed when $t \ne p - 1$: `jacobiOpsVEarlier (2 ^ 12) 2 1 = 512` whereas
$2^{12 + 13 - 1 - 5 \cdot 4} = 16$, and `jacobiOpsVEarlier (2 ^ 12) (4 - 1) 1 = 16` whereas
$2^{12 + 8 - 1 - 5 \cdot 2} = 512$. -/
theorem lemma9_rhs_swap_counterexample :
    3 ≤ (4 : ℕ) ∧ 5 * 4 - 8 ≤ (12 : ℕ) ∧ 2 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ 4 - 1 ∧
      (1 : ℕ) ∈ Finset.Icc 1 5 ∧ jacobiOpsVEarlier (2 ^ 12) 2 1 = 512 ∧
      2 ^ (12 + 13 - 1 - 5 * 4) = 16 ∧
      jacobiOpsVEarlier (2 ^ 12) 2 1 ≠ 2 ^ (12 + 13 - 1 - 5 * 4) ∧
      jacobiOpsVEarlier (2 ^ 12) (4 - 1) 1 = 16 ∧ 2 ^ (12 + 8 - 1 - 5 * 2) = 512 ∧
      jacobiOpsVEarlier (2 ^ 12) (4 - 1) 1 ≠ 2 ^ (12 + 8 - 1 - 5 * 2) := by decide

private def jacobiVCellExpr (K J : ℕ) (P : FivePointGridCoeffs K J) (ε : ℝ) (n : ℕ)
    (p : Fin K × Fin J) : QExpr (Fin K × Fin J) :=
  let k : ℤ := (p.1.val : ℤ) + 1
  let j : ℤ := (p.2.val : ℤ) + 1
  .binary .lt
    (.unary .abs (.binary .sub (jacobiUExpr K J P n k j) (jacobiUExpr K J P (n - 1) k j)))
    (.const ε)

private theorem jacobiVExpr_eq_doublingChain_cell (K J : ℕ) (P : FivePointGridCoeffs K J)
    (ε : ℝ) (n : ℕ) :
    jacobiVExpr K J P ε n =
      doublingChain .and (.boolConst true)
        ((jacobiCellCells K J).map (jacobiVCellExpr K J P ε n)) := rfl

private theorem jacobiVCellExpr_list_ne_nil {K J s : ℕ} (P : FivePointGridCoeffs K J)
    (ε : ℝ) (n : ℕ) (hKJ : K * J = 2 ^ s) :
    ((jacobiCellCells K J).map (jacobiVCellExpr K J P ε n)) ≠ [] := by
  intro hnil
  have hlen := congrArg List.length hnil
  rw [List.length_map, length_jacobiCellCells, hKJ, List.length_nil] at hlen
  have hpos : 0 < 2 ^ s := by positivity
  omega

private theorem nestingLevel_jacobiVCellExpr {K J : ℕ} (P : FivePointGridCoeffs K J)
    (ε : ℝ) (hKJ : 2 ≤ K * J) {n : ℕ} (hn : 1 ≤ n) (p : Fin K × Fin J) :
    nestingLevel (jacobiVCellExpr K J P ε n p) = 5 * n + 3 := by
  have hp : 1 ≤ (p.1.val : ℤ) + 1 ∧ (p.1.val : ℤ) + 1 ≤ K ∧
      1 ≤ (p.2.val : ℤ) + 1 ∧ (p.2.val : ℤ) + 1 ≤ J := by omega
  have hu_curr := nestingLevel_jacobiUExpr_of_mem P hKJ hn hp
  have hu_prev :=
    nestingLevel_jacobiUExpr_le K J P (n - 1) ((p.1.val : ℤ) + 1) ((p.2.val : ℤ) + 1)
  rw [jacobiVCellExpr]
  simp only [nestingLevel_binary, nestingLevel_unary, nestingLevel_const, hu_curr]
  omega

private theorem opsAtLevel_jacobiVCellExpr_eq_one {K J : ℕ} (P : FivePointGridCoeffs K J)
    (ε : ℝ) (hKJ : 2 ≤ K * J) {n l : ℕ} (hn : 1 ≤ n)
    (hl : l ∈ ({1, 2, 3} : Finset ℕ)) (p : Fin K × Fin J) :
    opsAtLevel (5 * n + l) (jacobiVCellExpr K J P ε n p) = 1 := by
  have hp : 1 ≤ (p.1.val : ℤ) + 1 ∧ (p.1.val : ℤ) + 1 ≤ K ∧
      1 ≤ (p.2.val : ℤ) + 1 ∧ (p.2.val : ℤ) + 1 ≤ J := by omega
  have hu_curr := nestingLevel_jacobiUExpr_of_mem P hKJ hn hp
  have hu_prev :=
    nestingLevel_jacobiUExpr_le K J P (n - 1) ((p.1.val : ℤ) + 1) ((p.2.val : ℤ) + 1)
  have hl_bounds : 1 ≤ l ∧ l ≤ 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl; omega
  have ho_curr :
      opsAtLevel (5 * n + l)
        (jacobiUExpr K J P n ((p.1.val : ℤ) + 1) ((p.2.val : ℤ) + 1)) = 0 :=
    opsAtLevel_eq_zero_of_gt (by rw [hu_curr]; omega)
  have ho_prev :
      opsAtLevel (5 * n + l)
        (jacobiUExpr K J P (n - 1) ((p.1.val : ℤ) + 1) ((p.2.val : ℤ) + 1)) = 0 :=
    opsAtLevel_eq_zero_of_gt (lt_of_le_of_lt hu_prev (by omega))
  rw [jacobiVCellExpr]
  simp only [opsAtLevel_binary, opsAtLevel_unary, opsAtLevel_const, nestingLevel_binary,
    nestingLevel_unary, nestingLevel_const, hu_curr, ho_curr, ho_prev]
  have hmax :
      max (5 * n)
        (nestingLevel (jacobiUExpr K J P (n - 1) ((p.1.val : ℤ) + 1) ((p.2.val : ℤ) + 1))) =
        5 * n :=
    max_eq_left (le_trans hu_prev (by omega))
  rw [hmax]
  fin_cases hl <;> split_ifs <;> omega

/-- Syntactic operation-count bridge for $v^{p-1}$ at nesting levels $l \in \{1, 2, 3\}$ when
$KJ = 2^s$ ($s \ge 1, p \ge 2$): `jacobiVExpr K J P ε (p - 1)` executes `jacobiOpsVPrev (2 ^ s) l`
operations at global nesting level $5(p - 1) + l$. -/
theorem opsAtLevel_jacobiVExpr_vPrev_one_two_three {K J : ℕ} (P : FivePointGridCoeffs K J)
    (ε : ℝ) {s p l : ℕ} (hp : 2 ≤ p) (hs : 1 ≤ s) (hKJ : K * J = 2 ^ s)
    (hl : l ∈ ({1, 2, 3} : Finset ℕ)) :
    opsAtLevel (5 * (p - 1) + l) (jacobiVExpr K J P ε (p - 1)) = jacobiOpsVPrev (2 ^ s) l := by
  have hKJ2 : 2 ≤ K * J := by
    rw [hKJ]
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hs)
  have hne := jacobiVCellExpr_list_ne_nil P ε (p - 1) hKJ
  have hl_bounds : 1 ≤ l ∧ l ≤ 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl; omega
  have hge :
      ∀ z ∈ (jacobiCellCells K J).map (jacobiVCellExpr K J P ε (p - 1)),
        5 * (p - 1) + l ≤ nestingLevel z := by
    intro z hz
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
    rw [nestingLevel_jacobiVCellExpr P ε hKJ2 (by omega)]
    omega
  rw [jacobiVExpr_eq_doublingChain_cell,
    opsAtLevel_doublingChain_of_le_nestingLevel .and (.boolConst true) hne hge,
    List.map_map]
  have hconst :
      (jacobiCellCells K J).map
        (opsAtLevel (5 * (p - 1) + l) ∘ jacobiVCellExpr K J P ε (p - 1)) =
        List.replicate (2 ^ s) 1 := by
    rw [← hKJ, ← length_jacobiCellCells K J, List.map_eq_replicate_iff]
    intro q _
    exact opsAtLevel_jacobiVCellExpr_eq_one P ε hKJ2 (by omega) hl q
  rw [hconst, List.sum_replicate, smul_eq_mul, mul_one,
    jacobiOpsVPrev_pow_two_one_two_three s l hl]

/-- Syntactic operation-count bridge for $v^{p-1}$ at nesting level $l = 4$ when $KJ = 2^s$
($s \ge 1, p \ge 2$): `jacobiVExpr K J P ε (p - 1)` executes `jacobiOpsVPrev (2 ^ s) 4`
operations at global nesting level $5(p - 1) + 4$. -/
theorem opsAtLevel_jacobiVExpr_vPrev_four {K J : ℕ} (P : FivePointGridCoeffs K J) (ε : ℝ)
    {s p : ℕ} (hp : 2 ≤ p) (hs : 1 ≤ s) (hKJ : K * J = 2 ^ s) :
    opsAtLevel (5 * (p - 1) + 4) (jacobiVExpr K J P ε (p - 1)) = jacobiOpsVPrev (2 ^ s) 4 := by
  have hKJ2 : 2 ≤ K * J := by
    rw [hKJ]
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hs)
  have hne := jacobiVCellExpr_list_ne_nil P ε (p - 1) hKJ
  have hlen : ((jacobiCellCells K J).map (jacobiVCellExpr K J P ε (p - 1))).length = 2 ^ s := by
    rw [List.length_map, length_jacobiCellCells, hKJ]
  have hunif :
      ∀ z ∈ (jacobiCellCells K J).map (jacobiVCellExpr K J P ε (p - 1)),
        nestingLevel z = 5 * (p - 1) + 3 := by
    intro z hz
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
    exact nestingLevel_jacobiVCellExpr P ε hKJ2 (by omega) q
  rw [jacobiVExpr_eq_doublingChain_cell,
    show 5 * (p - 1) + 4 = (5 * (p - 1) + 3) + 1 by omega,
    opsAtLevel_doublingChain_of_uniform_pow_two .and (.boolConst true) hne hlen le_rfl hunif,
    jacobiOpsVPrev_pow_two_four hs]
  split_ifs; rfl

/-- Syntactic operation-count bridge for $v^{p-1}$ at nesting level $l = 5$ when $KJ = 2^s$
($s \ge 2, p \ge 2$): `jacobiVExpr K J P ε (p - 1)` executes `jacobiOpsVPrev (2 ^ s) 5`
operations at global nesting level $5(p - 1) + 5$. -/
theorem opsAtLevel_jacobiVExpr_vPrev_five {K J : ℕ} (P : FivePointGridCoeffs K J) (ε : ℝ)
    {s p : ℕ} (hp : 2 ≤ p) (hs : 2 ≤ s) (hKJ : K * J = 2 ^ s) :
    opsAtLevel (5 * (p - 1) + 5) (jacobiVExpr K J P ε (p - 1)) = jacobiOpsVPrev (2 ^ s) 5 := by
  have hKJ2 : 2 ≤ K * J := by
    rw [hKJ]
    exact le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hs)
  have hne := jacobiVCellExpr_list_ne_nil P ε (p - 1) hKJ
  have hlen : ((jacobiCellCells K J).map (jacobiVCellExpr K J P ε (p - 1))).length = 2 ^ s := by
    rw [List.length_map, length_jacobiCellCells, hKJ]
  have hunif :
      ∀ z ∈ (jacobiCellCells K J).map (jacobiVCellExpr K J P ε (p - 1)),
        nestingLevel z = 5 * (p - 1) + 3 := by
    intro z hz
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
    exact nestingLevel_jacobiVCellExpr P ε hKJ2 (by omega) q
  rw [jacobiVExpr_eq_doublingChain_cell,
    show 5 * (p - 1) + 5 = (5 * (p - 1) + 3) + 2 by omega,
    opsAtLevel_doublingChain_of_uniform_pow_two .and (.boolConst true) hne hlen (by omega) hunif,
    jacobiOpsVPrev_pow_two_five hs]
  split_ifs; rfl

/-- Syntactic operation-count bridge for earlier stopping expressions $v^{p-t}$
($2 \le t \le p - 1$) at stage $p \ge 3$ and nesting level $l \in \{1, 2, 3, 4, 5\}$ when
$KJ = 2^s$ with $s \ge 5p - 8$: `jacobiVExpr K J P ε (p - t)` executes
`jacobiOpsVEarlier (2 ^ s) t l` operations at global nesting level $5(p - 1) + l$. -/
theorem opsAtLevel_jacobiVExpr_earlier {K J : ℕ} (P : FivePointGridCoeffs K J) (ε : ℝ)
    {s p t l : ℕ} (hp : 3 ≤ p) (hs : 5 * p - 8 ≤ s) (hKJ : K * J = 2 ^ s)
    (ht2 : 2 ≤ t) (htp : t ≤ p - 1) (hl : l ∈ Finset.Icc 1 5) :
    opsAtLevel (5 * (p - 1) + l) (jacobiVExpr K J P ε (p - t)) =
      jacobiOpsVEarlier (2 ^ s) t l := by
  have hs1 : 1 ≤ s := by omega
  have hKJ2 : 2 ≤ K * J := by
    rw [hKJ]
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hs1)
  have hne := jacobiVCellExpr_list_ne_nil P ε (p - t) hKJ
  have hlen : ((jacobiCellCells K J).map (jacobiVCellExpr K J P ε (p - t))).length = 2 ^ s := by
    rw [List.length_map, length_jacobiCellCells, hKJ]
  have hunif :
      ∀ z ∈ (jacobiCellCells K J).map (jacobiVCellExpr K J P ε (p - t)),
        nestingLevel z = 5 * (p - t) + 3 := by
    intro z hz
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
    exact nestingLevel_jacobiVCellExpr P ε hKJ2 (by omega) q
  have hl_bounds : 1 ≤ l ∧ l ≤ 5 := Finset.mem_Icc.mp hl
  have hq : 1 ≤ 5 * t + l - 8 := by omega
  have hqs : 5 * t + l - 8 ≤ s := by omega
  have hadd : 5 * (p - 1) + l = (5 * (p - t) + 3) + (5 * t + l - 8) := by omega
  have hsub : s - (5 * t + l - 8) = s + 8 - l - 5 * t := by omega
  rw [jacobiVExpr_eq_doublingChain_cell, hadd,
    opsAtLevel_doublingChain_of_uniform_pow_two .and (.boolConst true) hne hlen hq hunif,
    hsub, jacobiOpsVEarlier_pow_two hp hs ht2 htp hl]
  split_ifs; rfl

/-- Specialization of `opsAtLevel_jacobiVExpr_earlier` to $v^1$ ($t = p - 1$). -/
theorem opsAtLevel_jacobiVExpr_earlier_v1 {K J : ℕ} (P : FivePointGridCoeffs K J) (ε : ℝ)
    {s p l : ℕ} (hp : 3 ≤ p) (hs : 5 * p - 8 ≤ s) (hKJ : K * J = 2 ^ s)
    (hl : l ∈ Finset.Icc 1 5) :
    opsAtLevel (5 * (p - 1) + l) (jacobiVExpr K J P ε 1) =
      jacobiOpsVEarlier (2 ^ s) (p - 1) l := by
  have h1 : p - (p - 1) = 1 := by omega
  have hres := opsAtLevel_jacobiVExpr_earlier P ε hp hs hKJ (by omega) le_rfl hl
  rwa [h1] at hres

/-! ### Lemma 10: First-Level Operation Dominance and Closed-Form Stage Width $P(2^s, p)$ -/

/-- Geometric series identity $31 \sum_{i=0}^{k-1} 2^{5i} = 2^{5k} - 1$. -/
theorem thirtyOne_mul_sum_pow_five (k : ℕ) :
    31 * (∑ i ∈ Finset.range k, 2 ^ (5 * i)) = 2 ^ (5 * k) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    have hpos : 1 ≤ 2 ^ (5 * k) := Nat.one_le_pow _ 2 (by norm_num)
    have hpow : 2 ^ (5 * (k + 1)) = 32 * 2 ^ (5 * k) := by
      rw [show 5 * (k + 1) = 5 * k + 5 by ring, pow_add]; ring
    omega

/-- For every $k \in \mathbb{N}$, $31$ divides $2^{5k} - 1$. -/
theorem thirtyOne_dvd_pow_five_sub_one (k : ℕ) : 31 ∣ (2 ^ (5 * k) - 1) :=
  ⟨∑ i ∈ Finset.range k, 2 ^ (5 * i), (thirtyOne_mul_sum_pow_five k).symm⟩

/-- Exact quotient identity $\sum_{i=0}^{k-1} 2^{5i} = (2^{5k} - 1) / 31$. -/
private theorem sum_pow_five_eq_div_thirtyOne (k : ℕ) :
    (∑ i ∈ Finset.range k, 2 ^ (5 * i)) = (2 ^ (5 * k) - 1) / 31 := by
  rw [← thirtyOne_mul_sum_pow_five k, Nat.mul_div_right _ (by norm_num)]

/-- Closed-form operation count $P(2^s, p)$ on the first nesting level of stage $p \ge 3$ for
$KJ = 2^s$: $P(2^s, p) = 5 \cdot 2^s + 2^{s+12-5p} \cdot \frac{2^{5p-10} - 1}{31}$. -/
def jacobiPowTwoStageOps (s p : ℕ) : ℕ :=
  5 * 2 ^ s + 2 ^ (s + 12 - 5 * p) * ((2 ^ (5 * p - 10) - 1) / 31)

theorem jacobiPowTwoStageOps_def (s p : ℕ) :
    jacobiPowTwoStageOps s p =
      5 * 2 ^ s + 2 ^ (s + 12 - 5 * p) * ((2 ^ (5 * p - 10) - 1) / 31) := rfl

/-- In every stage $p$ for $KJ = 2^s$, the first nesting level executes strictly more operations
than each of the other nesting levels $l \in \{2, 3, 4, 5\}$. -/
theorem jacobiStageTotalOps_pow_two_lt_one (s p l : ℕ)
    (hl : l ∈ ({2, 3, 4, 5} : Finset ℕ)) :
    jacobiStageTotalOps (2 ^ s) p l < jacobiStageTotalOps (2 ^ s) p 1 := by
  have hpos : 0 < 2 ^ s := by positivity
  have hvp : jacobiOpsVp (2 ^ s) l + jacobiOpsVPrev (2 ^ s) l <
      jacobiOpsVp (2 ^ s) 1 + jacobiOpsVPrev (2 ^ s) 1 := by
    fin_cases hl <;> simp [jacobiOpsVp_def, jacobiOpsVPrev_def] <;> omega
  have hsum :
      ∑ i ∈ Finset.range (p - 2), 2 ^ s / (2 ^ (2 + l) * 32 ^ i) ≤
        ∑ i ∈ Finset.range (p - 2), 2 ^ s / (2 ^ (2 + 1) * 32 ^ i) := by
    refine Finset.sum_le_sum fun i _ => Nat.div_le_div_left ?_ (by positivity)
    have hl1 : 1 ≤ l := by fin_cases hl <;> decide
    exact Nat.mul_le_mul_right (32 ^ i) (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact Nat.add_lt_add_of_lt_of_le hvp hsum

/-- Closed-form identity for the first-level operation count in stage $p \ge 3$ when $KJ = 2^s$
and $5p \le s + 12$:
$$P(2^s, p) = 5 \cdot 2^s + \sum_{i=0}^{p-3} \frac{2^s}{8 \times 32^i} =
  5 \cdot 2^s + 2^{s+12-5p} \cdot \frac{2^{5p-10} - 1}{31}.$$ -/
theorem jacobiStageWidth_pow_two_eq {s p : ℕ} (hp : 3 ≤ p) (hs : 5 * p ≤ s + 12) :
    jacobiStageWidth (2 ^ s) p = jacobiPowTwoStageOps s p := by
  rw [jacobiStageWidth_def, jacobiPowTwoStageOps]; congr 1
  have hterm : ∀ i ∈ Finset.range (p - 2),
      2 ^ s / (8 * 32 ^ i) = 2 ^ (s + 12 - 5 * p) * 2 ^ (5 * (p - 3 - i)) := by
    intro i hi; rw [Finset.mem_range] at hi
    have hdenom : 8 * 32 ^ i = 2 ^ (3 + 5 * i) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul, ← pow_add]
    rw [hdenom, pow_two_div_pow_two (by omega), ← pow_add]; congr 1; omega
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1
  have hrev :
      (∑ i ∈ Finset.range (p - 2), 2 ^ (5 * (p - 3 - i))) =
        ∑ l ∈ Finset.range (p - 2), 2 ^ (5 * l) := by
    rw [show p - 2 = (p - 3) + 1 by omega,
      ← Finset.sum_range_reflect (fun l => 2 ^ (5 * l)) (p - 3 + 1)]
    refine Finset.sum_congr rfl fun i hi => by congr 2
  rw [hrev, sum_pow_five_eq_div_thirtyOne (p - 2), show 5 * (p - 2) = 5 * p - 10 by omega]

/-- When $p \ge 3$ and $s \ge 5p - 8$, the first-level operation count of stage $p$ equals
`jacobiPowTwoStageOps s p`. -/
theorem jacobiStageWidth_pow_two_of_ge {s p : ℕ} (hp : 3 ≤ p) (hs : 5 * p - 8 ≤ s) :
    jacobiStageWidth (2 ^ s) p = jacobiPowTwoStageOps s p :=
  jacobiStageWidth_pow_two_eq hp (by omega)

/-! ### Centered Remainder Modulo 5, Lemma 11, and Proposition 4 -/

/-- Canonical centered remainder $r \in \{-2, -1, 0, 1, 2\}$ of $s \in \mathbb{N}$ modulo $5$,
satisfying $s \equiv r \pmod{5}$. -/
def centeredMod5 (s : ℕ) : ℤ := ((s + 2) % 5 : ℕ) - 2

theorem centeredMod5_def (s : ℕ) : centeredMod5 s = ((s + 2) % 5 : ℕ) - 2 := rfl

/-- Stage $p = 2 + \lfloor (s + 2) / 5 \rfloor = 2 + (s - r) / 5$ at which the computation of $v^1$
stops when $KJ = 2^s \ge 8$. -/
def jacobiPowTwoStopStage (s : ℕ) : ℕ := 2 + (s + 2) / 5

theorem jacobiPowTwoStopStage_def (s : ℕ) : jacobiPowTwoStopStage s = 2 + (s + 2) / 5 := rfl

/-- The centered remainder `centeredMod5 s` always lies in $[-2, 2]$. -/
theorem centeredMod5_bounds (s : ℕ) : -2 ≤ centeredMod5 s ∧ centeredMod5 s ≤ 2 := by
  unfold centeredMod5; omega

/-- For every $s \in \mathbb{N}$, `centeredMod5 s ∈ {-2, -1, 0, 1, 2}`. -/
theorem centeredMod5_mem (s : ℕ) : centeredMod5 s ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
  have h := centeredMod5_bounds s
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- Exact decomposition $s = 5(p - 2) + r$ connecting $s$, `jacobiPowTwoStopStage s`, and
`centeredMod5 s`. -/
theorem s_eq_five_mul_stopStage_add_centeredMod5 (s : ℕ) :
    (s : ℤ) = 5 * ((jacobiPowTwoStopStage s : ℤ) - 2) + centeredMod5 s := by
  unfold jacobiPowTwoStopStage centeredMod5; omega

/-- For every $s \in \mathbb{N}$, $s \equiv \mathrm{centeredMod5}(s) \pmod{5}$. -/
theorem centeredMod5_modEq (s : ℕ) : (s : ℤ) ≡ centeredMod5 s [ZMOD 5] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨-((jacobiPowTwoStopStage s : ℤ) - 2), ?_⟩
  have h := s_eq_five_mul_stopStage_add_centeredMod5 s; linarith

/-- Uniqueness of the centered remainder: any $r \in \{-2, -1, 0, 1, 2\}$ with
$s \equiv r \pmod{5}$ equals `centeredMod5 s`. -/
theorem eq_centeredMod5_of_mem_of_modEq {s : ℕ} {r : ℤ}
    (hr : r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) (hmod : (s : ℤ) ≡ r [ZMOD 5]) :
    r = centeredMod5 s := by
  have hmod' : r ≡ centeredMod5 s [ZMOD 5] := hmod.symm.trans (centeredMod5_modEq s)
  rw [Int.modEq_iff_dvd] at hmod'; rcases hmod' with ⟨k, hk⟩
  have hb := centeredMod5_bounds s
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega

/-- Whenever $s \equiv r \pmod{5}$, $5$ divides $s - r$. -/
private theorem five_dvd_sub_of_modEq {s : ℕ} {r : ℤ} (hmod : (s : ℤ) ≡ r [ZMOD 5]) :
    (5 : ℤ) ∣ ((s : ℤ) - r) := by
  rw [Int.modEq_iff_dvd] at hmod; rcases hmod with ⟨k, hk⟩; exact ⟨-k, by linarith⟩

/-- For any $r \in \{-2, -1, 0, 1, 2\}$ with $s \equiv r \pmod{5}$, the stopping stage satisfies
$p = 2 + (s - r) / 5$ and $s = 5(p - 2) + r$. -/
theorem jacobiPowTwoStopStage_eq_of_modEq {s : ℕ} {r : ℤ}
    (hr : r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) (hmod : (s : ℤ) ≡ r [ZMOD 5]) :
    (jacobiPowTwoStopStage s : ℤ) = 2 + ((s : ℤ) - r) / 5 ∧
      (s : ℤ) = 5 * ((jacobiPowTwoStopStage s : ℤ) - 2) + r := by
  have hr_eq := eq_centeredMod5_of_mem_of_modEq hr hmod; subst hr_eq
  have hs_eq := s_eq_five_mul_stopStage_add_centeredMod5 s; omega

/-- For $s \ge 3$ ($2^s \ge 8$), the stopping stage $p = \mathrm{jacobiPowTwoStopStage}(s)$
satisfies $p \ge 3$. -/
theorem jacobiPowTwoStopStage_ge_three {s : ℕ} (hs : 3 ≤ s) : 3 ≤ jacobiPowTwoStopStage s := by
  unfold jacobiPowTwoStopStage; omega

/-- At the stopping stage $p = \mathrm{jacobiPowTwoStopStage}(s)$ for $s \ge 3$, the grid size
$2^s$ lies in the stage-$p$ stopping range $8 \times 32^{p-3} \le 2^s \le 256 \times 32^{p-3} - 1$.
-/
theorem pow_two_stopStage_bounds {s : ℕ} (hs : 3 ≤ s) :
    8 * 32 ^ (jacobiPowTwoStopStage s - 3) ≤ 2 ^ s ∧
      2 ^ s ≤ 256 * 32 ^ (jacobiPowTwoStopStage s - 3) - 1 := by
  set p := jacobiPowTwoStopStage s
  have hp3 : 3 ≤ p := jacobiPowTwoStopStage_ge_three hs
  have hlow_eq : 8 * 32 ^ (p - 3) = 2 ^ (5 * p - 12) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul, ← pow_add]
    congr 1; omega
  have hhigh_eq : 256 * 32 ^ (p - 3) = 2 ^ (5 * p - 7) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul, ← pow_add]
    congr 1; omega
  have hs_low : 5 * p - 12 ≤ s := by dsimp [p, jacobiPowTwoStopStage]; omega
  have hs_high : s < 5 * p - 7 := by dsimp [p, jacobiPowTwoStopStage]; omega
  refine ⟨by rw [hlow_eq]; exact Nat.pow_le_pow_right (by norm_num) hs_low, ?_⟩
  have hlt : 2 ^ s < 256 * 32 ^ (p - 3) := by
    rw [hhigh_eq]; exact Nat.pow_lt_pow_right (by norm_num) hs_high
  omega

/-- For $s \ge 3$ ($2^s \ge 8$), the computation of $v^1$ reaches $1$ operation at nesting level
$l = 3 + r \in \{1, 2, 3, 4, 5\}$ in stage $p = \mathrm{jacobiPowTwoStopStage}(s)$. -/
theorem exists_level_v1_eq_one_at_stopStage {s : ℕ} (hs : 3 ≤ s) :
    ∃ l ∈ Finset.Icc 1 5, jacobiOpsVEarlier (2 ^ s) (jacobiPowTwoStopStage s - 1) l = 1 := by
  rw [stop_stage_ge_four_iff (2 ^ s) (jacobiPowTwoStopStage s) (jacobiPowTwoStopStage_ge_three hs)]
  exact pow_two_stopStage_bounds hs

/-- At the stopping stage $p = 2 + (s - r) / 5$ for $KJ = 2^s \ge 8$ with
$r \in \{-2, -1, 0, 1, 2\}$ and $s \equiv r \pmod{5}$, the number of operations on the first
nesting level is $P(2^s, p) = 5 \cdot 2^s + 2^{2+r} \cdot \frac{2^{s-r} - 1}{31}$. -/
theorem jacobiStageWidth_pow_two_stopStage {s : ℕ} {r : ℤ} (hs : 3 ≤ s)
    (hr : r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) (hmod : (s : ℤ) ≡ r [ZMOD 5]) :
    jacobiStageWidth (2 ^ s) (jacobiPowTwoStopStage s) =
      5 * 2 ^ s + 2 ^ (2 + r).toNat * ((2 ^ ((s : ℤ) - r).toNat - 1) / 31) := by
  have hr_eq := eq_centeredMod5_of_mem_of_modEq hr hmod; subst hr_eq
  set p := jacobiPowTwoStopStage s
  have hp3 : 3 ≤ p := jacobiPowTwoStopStage_ge_three hs
  have h5p : 5 * p ≤ s + 12 := by dsimp [p, jacobiPowTwoStopStage]; omega
  rw [jacobiStageWidth_pow_two_eq hp3 h5p, jacobiPowTwoStageOps]
  have hexp1 : s + 12 - 5 * p = (2 + centeredMod5 s).toNat := by
    dsimp [p, jacobiPowTwoStopStage, centeredMod5]; omega
  have hexp2 : 5 * p - 10 = ((s : ℤ) - centeredMod5 s).toNat := by
    dsimp [p, jacobiPowTwoStopStage, centeredMod5]; omega
  rw [hexp1, hexp2]

/-- Closed-form width of the Jacobi grid algorithm $\mathcal{J}$ for $KJ = 2^s \ge 8$:
for $r \in \{-2, -1, 0, 1, 2\}$ with $s \equiv r \pmod{5}$,
$P_{\mathcal{J}}(2^s) = 5 \cdot 2^s + 2^{2+r} \cdot \frac{2^{s-r} - 1}{31}$. -/
theorem jacobiWidth_pow_two {s : ℕ} {r : ℤ} (hs : 3 ≤ s)
    (hr : r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) (hmod : (s : ℤ) ≡ r [ZMOD 5]) :
    jacobiWidth (2 ^ s) =
      5 * 2 ^ s + 2 ^ (2 + r).toNat * ((2 ^ ((s : ℤ) - r).toNat - 1) / 31) := by
  have hp3 : 3 ≤ jacobiPowTwoStopStage s := jacobiPowTwoStopStage_ge_three hs
  have hbounds := pow_two_stopStage_bounds hs
  have hlt : 2 ^ s < 8 * 32 ^ (jacobiPowTwoStopStage s - 2) := by
    have hpow : 8 * 32 ^ (jacobiPowTwoStopStage s - 2) =
        256 * 32 ^ (jacobiPowTwoStopStage s - 3) := by
      rw [show jacobiPowTwoStopStage s - 2 = (jacobiPowTwoStopStage s - 3) + 1 by omega, pow_succ]
      ring
    have hpos : 0 < 256 * 32 ^ (jacobiPowTwoStopStage s - 3) := by positivity
    omega
  rw [jacobiWidth_eq_of_lt (2 ^ s) (jacobiPowTwoStopStage s - 2) hlt, ← jacobiStageWidth_def,
    jacobiStageWidth_pow_two_stopStage hs hr hmod]

/-- Width of the Jacobi grid algorithm $\mathcal{J}$ for $KJ = 2^s \ge 8$ expressed directly in
terms of `centeredMod5 s`. -/
theorem jacobiWidth_pow_two_centeredMod5 {s : ℕ} (hs : 3 ≤ s) :
    jacobiWidth (2 ^ s) =
      5 * 2 ^ s + 2 ^ (2 + centeredMod5 s).toNat *
        ((2 ^ ((s : ℤ) - centeredMod5 s).toNat - 1) / 31) :=
  jacobiWidth_pow_two hs (centeredMod5_mem s) (centeredMod5_modEq s)

/-- Unified closed-form evaluation of `jacobiWidth (2 ^ s)` for all $s \in \mathbb{N}$:
$5 \cdot 2^s$ for $s \le 2$, and $5 \cdot 2^s + 2^{2+r} \cdot \frac{2^{s-r}-1}{31}$ with
$r = \mathrm{centeredMod5}(s)$ for $s \ge 3$. -/
theorem jacobiWidth_pow_two_eq_ite (s : ℕ) :
    jacobiWidth (2 ^ s) =
      if s ≤ 2 then 5 * 2 ^ s
      else 5 * 2 ^ s + 2 ^ (2 + centeredMod5 s).toNat *
        ((2 ^ ((s : ℤ) - centeredMod5 s).toNat - 1) / 31) := by
  split_ifs with hs2
  · exact jacobiWidth_of_le_seven (2 ^ s)
      ((Nat.pow_le_pow_right (by norm_num) hs2).trans (by norm_num))
  · exact jacobiWidth_pow_two_centeredMod5 (by omega)

/-! ### Remark 11, Corollary 2, and Table 2 -/

/-- The stopping stage $p = \mathrm{jacobiPowTwoStopStage}(s)$ equals $3$ if and only if
$s \in \{3, 4, 5, 6, 7\}$. -/
theorem jacobiPowTwoStopStage_eq_three_iff (s : ℕ) :
    jacobiPowTwoStopStage s = 3 ↔ s ∈ ({3, 4, 5, 6, 7} : Finset ℕ) := by
  unfold jacobiPowTwoStopStage; simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- For $s \in \{3, 4, 5, 6, 7\}$ (stopping stage $p = 3$), $s - r = 5$ and
$P_{\mathcal{J}}(2^s) = 5 \cdot 2^s + 2^{2+r} = 5 \cdot 2^s + 2^{s-3}$. -/
theorem jacobiWidth_pow_two_of_stopStage_three {s : ℕ}
    (hs : s ∈ ({3, 4, 5, 6, 7} : Finset ℕ)) :
    jacobiWidth (2 ^ s) = 5 * 2 ^ s + 2 ^ (s - 3) := by
  rw [jacobiWidth_pow_two_eq_ite]; fin_cases hs <;> decide

/-- For every $q \ge 1$ (so $2^{5q-2} \ge 8$ and $5q - 2 \equiv -2 \pmod{5}$), the width of the
Jacobi algorithm $\mathcal{J}$ at $KJ = 2^{5q-2}$ is
$P_{\mathcal{J}}(2^{5q-2}) = 5 \cdot 2^{5q-2} + \frac{2^{5q} - 1}{31}$. -/
theorem jacobiWidth_pow_five_mul_sub_two {q : ℕ} (hq : 1 ≤ q) :
    jacobiWidth (2 ^ (5 * q - 2)) = 5 * 2 ^ (5 * q - 2) + (2 ^ (5 * q) - 1) / 31 := by
  have hs3 : 3 ≤ 5 * q - 2 := by omega
  have hmod : ((5 * q - 2 : ℕ) : ℤ) ≡ (-2 : ℤ) [ZMOD 5] := by
    rw [Int.modEq_iff_dvd]; refine ⟨-(q : ℤ), by omega⟩
  rw [jacobiWidth_pow_two hs3 (by decide) hmod,
    show (2 + (-2 : ℤ)).toNat = 0 by decide,
    show (((5 * q - 2 : ℕ) : ℤ) - (-2 : ℤ)).toNat = 5 * q by omega, pow_zero, one_mul]

/-- 5-adic doubling law for the width of the Jacobi algorithm $\mathcal{J}$ on powers of two:
for every $q \ge 1$ and $t \in \{0, 1, 2, 3, 4\}$,
$P_{\mathcal{J}}(2^{5q-2+t}) = 2^t \cdot P_{\mathcal{J}}(2^{5q-2})$. -/
theorem jacobiWidth_pow_five_mul_sub_two_add {q t : ℕ} (hq : 1 ≤ q)
    (ht : t ∈ ({0, 1, 2, 3, 4} : Finset ℕ)) :
    jacobiWidth (2 ^ (5 * q - 2 + t)) = 2 ^ t * jacobiWidth (2 ^ (5 * q - 2)) := by
  have hs3 : 3 ≤ 5 * q - 2 + t := by omega
  let r : ℤ := (t : ℤ) - 2
  have hr : r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by dsimp [r]; fin_cases ht <;> decide
  have hmod : ((5 * q - 2 + t : ℕ) : ℤ) ≡ r [ZMOD 5] := by
    rw [Int.modEq_iff_dvd]; refine ⟨-(q : ℤ), by dsimp [r]; omega⟩
  rw [jacobiWidth_pow_two hs3 hr hmod, jacobiWidth_pow_five_mul_sub_two hq,
    show (2 + r).toNat = t by dsimp [r]; omega,
    show (((5 * q - 2 + t : ℕ) : ℤ) - r).toNat = 5 * q by dsimp [r]; omega]
  have hpow : 2 ^ (5 * q - 2 + t) = 2 ^ t * 2 ^ (5 * q - 2) := by rw [← pow_add]; congr 1; omega
  rw [hpow]; ring

/-- Complete verification of all $13$ entries of $P_{\mathcal{J}}(2^s)$ for
$s \in \{0, \dots, 12\}$: $5, 10, 20$ for $s \in \{0, 1, 2\}$; $41, 82, 164, 328, 656$ for
$s \in \{3, 4, 5, 6, 7\}$; and $1313, 2626, 5252, 10504, 21008$ for $s \in \{8, 9, 10, 11, 12\}$. -/
theorem jacobiWidth_pow_two_table_two :
    jacobiWidth (2 ^ 0) = 5 ∧ jacobiWidth (2 ^ 1) = 10 ∧ jacobiWidth (2 ^ 2) = 20 ∧
      jacobiWidth (2 ^ 3) = 41 ∧ jacobiWidth (2 ^ 4) = 82 ∧ jacobiWidth (2 ^ 5) = 164 ∧
      jacobiWidth (2 ^ 6) = 328 ∧ jacobiWidth (2 ^ 7) = 656 ∧ jacobiWidth (2 ^ 8) = 1313 ∧
      jacobiWidth (2 ^ 9) = 2626 ∧ jacobiWidth (2 ^ 10) = 5252 ∧
      jacobiWidth (2 ^ 11) = 10504 ∧ jacobiWidth (2 ^ 12) = 21008 := by
  simp only [jacobiWidth_pow_two_eq_ite]; decide

/-! ### Corollary 3: Two-Sided Fraction and Width Estimations for $KJ = 2^s$ ($s \ge 8$) -/

/-- Lower approximation function $d(s) = 41 \cdot 2^{s-3}$ for $P_{\mathcal{J}}(2^s)$. -/
def jacobiLowerApprox (s : ℕ) : ℕ := 41 * 2 ^ (s - 3)

theorem jacobiLowerApprox_def (s : ℕ) : jacobiLowerApprox s = 41 * 2 ^ (s - 3) := rfl

/-- For every $q \ge 2$, the exact integer quotient $(2^{5q} - 1) / 31$ satisfies the strict
two-sided power-of-two bounds $2^{5(q-1)} < \frac{2^{5q} - 1}{31} < 2^{5q - 4} - 1$. -/
theorem pow_five_sub_one_div_thirtyOne_bounds {q : ℕ} (hq : 2 ≤ q) :
    2 ^ (5 * (q - 1)) < (2 ^ (5 * q) - 1) / 31 ∧
      (2 ^ (5 * q) - 1) / 31 < 2 ^ (5 * q - 4) - 1 := by
  obtain ⟨k, hk⟩ := thirtyOne_dvd_pow_five_sub_one q
  rw [hk, Nat.mul_div_cancel_left k (by norm_num)]
  have hpow5 : 2 ^ (5 * q) = 32 * 2 ^ (5 * (q - 1)) := by
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]; congr 1; omega
  have hpow4 : 2 ^ (5 * q) = 16 * 2 ^ (5 * q - 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
  have hge5 : 32 ≤ 2 ^ (5 * (q - 1)) := by
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hge4 : 64 ≤ 2 ^ (5 * q - 4) := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- For every $s \ge 8$ and $r \in \{-2, -1, 0, 1, 2\}$ with $s \equiv r \pmod{5}$,
$2^{s-r-5} < \frac{2^{s-r} - 1}{31} < 2^{s-r-4} - 1$. -/
theorem jacobiPowTwo_frac_bounds {s : ℕ} {r : ℤ} (hs : 8 ≤ s)
    (hr : r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) (hmod : (s : ℤ) ≡ r [ZMOD 5]) :
    2 ^ ((s : ℤ) - r - 5).toNat < (2 ^ ((s : ℤ) - r).toNat - 1) / 31 ∧
      (2 ^ ((s : ℤ) - r).toNat - 1) / 31 < 2 ^ ((s : ℤ) - r - 4).toNat - 1 := by
  have hr_eq := eq_centeredMod5_of_mem_of_modEq hr hmod; subst hr_eq
  set q := (s + 2) / 5
  have hq2 : 2 ≤ q := by dsimp [q]; omega
  have hsr : ((s : ℤ) - centeredMod5 s).toNat = 5 * q := by dsimp [q, centeredMod5]; omega
  have hsr5 : ((s : ℤ) - centeredMod5 s - 5).toNat = 5 * (q - 1) := by
    dsimp [q, centeredMod5]; omega
  have hsr4 : ((s : ℤ) - centeredMod5 s - 4).toNat = 5 * q - 4 := by
    dsimp [q, centeredMod5]; omega
  rw [hsr, hsr5, hsr4]; exact pow_five_sub_one_div_thirtyOne_bounds hq2

/-- Complete two-sided estimations for $P_{\mathcal{J}}(2^s)$ when $s \ge 8$, $r \in \{-2, -1, 0,
1, 2\}$, $s \equiv r \pmod{5}$, and $d(s) = 41 \cdot 2^{s-3}$:
$41 \cdot 2^{s-3} < P_{\mathcal{J}}(2^s) < 21 \cdot 2^{s-2} - 2^{2+r}
\le 21 \cdot 2^{s-2} - 1 < 6 \cdot 2^s$ and equivalently
$d(s) < P_{\mathcal{J}}(2^s) < d(s) + 2^{s-3} - 2^{2+r} \le d(s) + 2^{s-3} - 1 < 6 \cdot 2^s$. -/
theorem jacobiWidth_pow_two_estimates {s : ℕ} {r : ℤ} (hs : 8 ≤ s)
    (hr : r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ)) (hmod : (s : ℤ) ≡ r [ZMOD 5]) :
    41 * 2 ^ (s - 3) < jacobiWidth (2 ^ s) ∧
      jacobiWidth (2 ^ s) < 21 * 2 ^ (s - 2) - 2 ^ (2 + r).toNat ∧
      21 * 2 ^ (s - 2) - 2 ^ (2 + r).toNat ≤ 21 * 2 ^ (s - 2) - 1 ∧
      21 * 2 ^ (s - 2) - 1 < 6 * 2 ^ s ∧
      jacobiLowerApprox s < jacobiWidth (2 ^ s) ∧
      jacobiWidth (2 ^ s) < jacobiLowerApprox s + 2 ^ (s - 3) - 2 ^ (2 + r).toNat ∧
      jacobiLowerApprox s + 2 ^ (s - 3) - 2 ^ (2 + r).toNat ≤
        jacobiLowerApprox s + 2 ^ (s - 3) - 1 ∧
      jacobiLowerApprox s + 2 ^ (s - 3) - 1 < 6 * 2 ^ s := by
  have hfrac := jacobiPowTwo_frac_bounds hs hr hmod
  have hw := jacobiWidth_pow_two (by omega) hr hmod
  have hr_bounds : -2 ≤ r ∧ r ≤ 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega
  have hpow_low : 2 ^ (2 + r).toNat * 2 ^ ((s : ℤ) - r - 5).toNat = 2 ^ (s - 3) := by
    rw [← pow_add]; congr 1; omega
  have hpow_high : 2 ^ (2 + r).toNat * 2 ^ ((s : ℤ) - r - 4).toNat = 2 ^ (s - 2) := by
    rw [← pow_add]; congr 1; omega
  have hpos_r : 1 ≤ 2 ^ (2 + r).toNat := Nat.one_le_pow _ 2 (by norm_num)
  have hle_r : 2 ^ (2 + r).toNat ≤ 16 :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (by norm_num : 2 ^ 4 ≤ 16)
  have hs3 : 2 ^ s = 8 * 2 ^ (s - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  have hs2 : 2 ^ (s - 2) = 2 * 2 ^ (s - 3) := by rw [← pow_succ']; congr 1; omega
  have hge_s3 : 32 ≤ 2 ^ (s - 3) := by
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul_low :
      2 ^ (s - 3) < 2 ^ (2 + r).toNat * ((2 ^ ((s : ℤ) - r).toNat - 1) / 31) := by
    rw [← hpow_low]; exact Nat.mul_lt_mul_of_pos_left hfrac.1 hpos_r
  have hmul_high :
      2 ^ (2 + r).toNat * ((2 ^ ((s : ℤ) - r).toNat - 1) / 31) <
        2 ^ (s - 2) - 2 ^ (2 + r).toNat := by
    have h2 :
        2 ^ (2 + r).toNat * (2 ^ ((s : ℤ) - r - 4).toNat - 1) =
          2 ^ (s - 2) - 2 ^ (2 + r).toNat := by
      rw [Nat.mul_sub_left_distrib, hpow_high, mul_one]
    rw [← h2]; exact Nat.mul_lt_mul_of_pos_left hfrac.2 hpos_r
  unfold jacobiLowerApprox
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ### Exact Power-of-Two Syntactic Bridges for `jacobiGridQDetRep` -/

/-- When $m = 2^s$, the exact syntactic outer-operation count `jacobiExactOuterOpsVPrev (2 ^ s) l`
agrees with the idealized count `jacobiOpsVPrev (2 ^ s) l` for every $l \in \{1, \dots, 5\}$. -/
theorem jacobiExactOuterOpsVPrev_pow_two (s l : ℕ) (hl : l ∈ Finset.Icc 1 5) :
    jacobiExactOuterOpsVPrev (2 ^ s) l = jacobiOpsVPrev (2 ^ s) l := by
  obtain ⟨hl1, hl5⟩ := Finset.mem_Icc.mp hl
  rw [jacobiExactOuterOpsVPrev_def, jacobiOpsVPrev_def]
  interval_cases l <;> simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, or_true, true_or, ↓reduceIte]
  rcases s with _ | _ | s'
  · decide
  · decide
  · rw [show 2 ^ (s' + 2) = 4 * 2 ^ s' by rw [pow_add]; ring]; omega

/-- When $m = 2^s$, the exact syntactic outer-operation count
`jacobiExactOuterOpsVEarlier (2 ^ s) t l` agrees with the idealized count
`jacobiOpsVEarlier (2 ^ s) t l` for every $t \ge 2$ and $l \in \{1, \dots, 5\}$. -/
theorem jacobiExactOuterOpsVEarlier_pow_two (s t l : ℕ) (ht : 2 ≤ t)
    (hl : l ∈ Finset.Icc 1 5) :
    jacobiExactOuterOpsVEarlier (2 ^ s) t l = jacobiOpsVEarlier (2 ^ s) t l := by
  have hlb : 1 ≤ l ∧ l ≤ 5 := Finset.mem_Icc.mp hl
  rw [jacobiExactOuterOpsVEarlier_def, jacobiOpsVEarlier_def, pow_two_mul_pow_thirtyTwo t l ht]
  simp only [ht, hlb.1, hlb.2, and_self, ↓reduceIte]
  set q := 5 * t + l - 8
  have hq3 : 3 ≤ q := by omega
  have h2q : 2 ^ q = 2 * 2 ^ (q - 1) := by rw [← pow_succ']; congr 1; omega
  have hpos : 1 ≤ 2 ^ (q - 1) := Nat.one_le_pow _ 2 (by decide)
  rw [show 5 * t + l - 9 = q - 1 by omega]
  rcases le_or_gt q s with hqs | hsq
  · have hmul : 2 ^ s = 2 ^ q * 2 ^ (s - q) := by rw [← pow_add, Nat.add_sub_of_le hqs]
    rw [hmul, Nat.add_sub_assoc hpos, Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt (by omega : 2 ^ (q - 1) - 1 < 2 ^ q), add_zero,
      Nat.mul_div_right _ (by positivity)]
  · have hle : 2 ^ s ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (by omega : 2 ^ s + 2 ^ (q - 1) - 1 < 2 ^ q),
      Nat.div_eq_of_lt (by omega : 2 ^ s < 2 ^ q)]

/-- At stage $p = 1$, `jacobiExactStageTotalOps K J 1 1 = 4 * 2 ^ s` whenever $KJ = 2^s$. -/
theorem jacobiExactStageTotalOps_pow_two_stage_one {K J s : ℕ} (hKJ : K * J = 2 ^ s) :
    jacobiExactStageTotalOps K J 1 1 = 4 * 2 ^ s := by
  rw [jacobiExactStageTotalOps_def, jacobiExactOpsVp_def, hKJ]
  simp [jacobiOpsVp_one]

/-- For every nonempty power-of-two grid $K \times J$ ($1 \le K$, $1 \le J$, $KJ = 2^s$) and
stage $p \ge 2$, the exact stage-$p$ level-$1$ operation count equals the idealized count minus
the $2K + 2J$ zero-boundary drop, with $2K + 2J \le \mathrm{jacobiStageTotalOps}(2^s, p, 1)$. -/
theorem jacobiExactStageTotalOps_pow_two_ge_two {K J s p : ℕ} (hK : 1 ≤ K) (hJ : 1 ≤ J)
    (hKJ : K * J = 2 ^ s) (hp : 2 ≤ p) :
    jacobiExactStageTotalOps K J p 1 = jacobiStageTotalOps (2 ^ s) p 1 - (2 * K + 2 * J) ∧
      2 * K + 2 * J ≤ jacobiStageTotalOps (2 ^ s) p 1 := by
  have hperim : 2 * K + 2 * J ≤ 4 * 2 ^ s := by
    have h1 : K ≤ K * J := Nat.le_mul_of_pos_right K hJ
    have h2 : J ≤ K * J := Nat.le_mul_of_pos_left J hK
    omega
  have hvp : jacobiExactOpsVp K J p 1 = 4 * 2 ^ s - (2 * K + 2 * J) := by
    rw [jacobiExactOpsVp_def]
    have hp1 : p ≠ 1 := by omega
    simp only [hp1, hp, true_and, ↓reduceIte]
    split_ifs with hKJ2
    · rw [mul_assoc, hKJ]
    · have h1 : K * J = 1 := by have := Nat.mul_pos hK hJ; omega
      have hK1 : K = 1 := Nat.eq_one_of_mul_eq_one_right h1
      have hJ1 : J = 1 := Nat.eq_one_of_mul_eq_one_left h1
      omega
  have hprev : jacobiExactOuterOpsVPrev (K * J) 1 = 2 ^ s := by
    rw [hKJ, jacobiExactOuterOpsVPrev_pow_two s 1 (by decide), jacobiOpsVPrev_one]
  have hearl :
      (if 3 ≤ p then ∑ t ∈ Finset.Icc 2 (p - 1), jacobiExactOuterOpsVEarlier (K * J) t 1 else 0) =
        ∑ i ∈ Finset.range (p - 2), 2 ^ s / (8 * 32 ^ i) := by
    split_ifs with hp3
    · rw [hKJ]
      refine Finset.sum_bij (fun t _ ↦ t - 2) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
        (fun i hi ↦ ⟨i + 2, ?_, by omega⟩) (fun t ht ↦ ?_)
      · rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Icc] at ht₁ ht₂; omega
      · rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · rw [Finset.mem_Icc] at ht
        rw [jacobiExactOuterOpsVEarlier_pow_two s t 1 ht.1 (by decide), jacobiOpsVEarlier_def]
        norm_num
    · rw [show p - 2 = 0 by omega, Finset.range_zero, Finset.sum_empty]
  rw [jacobiExactStageTotalOps_def, hvp, hprev, hearl, jacobiStageTotalOps_one,
    jacobiStageWidth_def]
  split_ifs; omega

/-- Every stage-$p$ level-$1$ idealized operation count on $2^s$ is bounded by
`jacobiWidth (2 ^ s)`. -/
theorem jacobiStageTotalOps_pow_two_le_jacobiWidth (s p : ℕ) :
    jacobiStageTotalOps (2 ^ s) p 1 ≤ jacobiWidth (2 ^ s) :=
  jacobiStageTotalOps_le_jacobiWidth (2 ^ s) p 1 (by decide)

/-- Power-of-two upper bound on the operation-deduplicated width `algOpWidthWN` of
`jacobiGridQDetRep`: bounded by $\max(4 \cdot 2^s,\, P_{\mathcal{J}}(2^s) - (2K + 2J))$. -/
theorem algOpWidthWN_jacobiGridQDetRep_pow_two_le {K J s : ℕ}
    (P : FivePointGridCoeffs K J) (ε : ℝ) (hK : 1 ≤ K) (hJ : 1 ≤ J)
    (hs : 1 ≤ s) (hKJ : K * J = 2 ^ s) {n0 : ℕ} (hn0 : 1 ≤ n0) :
    algOpWidthWN (jacobiGridQDetRep K J P ε) ParamTuple.empty (fun _ ↦ n0 - 1) ≤
      max (4 * 2 ^ s) (jacobiWidth (2 ^ s) - (2 * K + 2 * J)) := by
  have hKJ2 : 2 ≤ K * J := by
    rw [hKJ]; exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hs)
  refine le_trans (algOpWidthWN_jacobiGridQDetRep_le P ε hK hJ hKJ2 hn0) ?_
  rw [Finset.sup_le_iff]; rintro ⟨p, l⟩ hpl; rw [Finset.mem_product, Finset.mem_Icc] at hpl
  refine le_trans (jacobiExactStageTotalOps_le_one hK hJ hKJ2 p l hpl.2) ?_
  rcases eq_or_lt_of_le hpl.1.1 with rfl | hp2
  · rw [jacobiExactStageTotalOps_pow_two_stage_one hKJ]; exact le_max_left _ _
  · rw [(jacobiExactStageTotalOps_pow_two_ge_two hK hJ hKJ hp2).1]
    exact le_trans
      (Nat.sub_le_sub_right (jacobiStageTotalOps_pow_two_le_jacobiWidth s p) _) (le_max_right _ _)

/-- Exact power-of-two tightness of `algOpWidthWN` on `distinctGridCoeffs K J`: equals
$\max(4 \cdot 2^s,\, P_{\mathcal{J}}(2^s) - (2K + 2J))$. -/
theorem algOpWidthWN_distinctGridCoeffs_pow_two (K J s : ℕ) (ε : ℝ)
    (hK : 1 ≤ K) (hJ : 1 ≤ J) (hs : 1 ≤ s) (hKJ : K * J = 2 ^ s) {n0 : ℕ} (hn0 : 1 ≤ n0) :
    algOpWidthWN (jacobiGridQDetRep K J (distinctGridCoeffs K J) ε)
        ParamTuple.empty (fun _ ↦ n0 - 1) =
      max (4 * 2 ^ s) (jacobiWidth (2 ^ s) - (2 * K + 2 * J)) := by
  have hKJ2 : 2 ≤ K * J := by
    rw [hKJ]; exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hs)
  refine le_antisymm (algOpWidthWN_jacobiGridQDetRep_pow_two_le _ ε hK hJ hs hKJ hn0) ?_
  rw [algOpWidthWN_distinctGridCoeffs K J ε hK hJ hKJ2 hn0]
  have hclog : Nat.clog 2 (K * J) = s := by rw [hKJ, Nat.clog_pow 2 s (by decide)]
  refine max_le ?_ ?_
  · rw [← jacobiExactStageTotalOps_pow_two_stage_one hKJ]
    exact Finset.le_sup (b := (1, 1))
      (f := fun pl : ℕ × ℕ ↦ jacobiExactStageTotalOps K J pl.1 pl.2)
      (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by decide⟩)
  · rcases le_or_gt s 2 with hs2 | hs3
    · have hw : jacobiWidth (2 ^ s) = jacobiStageTotalOps (2 ^ s) 2 1 := by
        rw [jacobiWidth_of_le_seven (2 ^ s)
          ((Nat.pow_le_pow_right (by decide) hs2).trans (by decide)),
          jacobiStageTotalOps_one, jacobiStageWidth_def]; simp
      rw [hw, ← (jacobiExactStageTotalOps_pow_two_ge_two hK hJ hKJ le_rfl).1]
      exact Finset.le_sup (b := (2, 1))
        (f := fun pl : ℕ × ℕ ↦ jacobiExactStageTotalOps K J pl.1 pl.2)
        (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩)
    · have hp3 : 3 ≤ jacobiPowTwoStopStage s := jacobiPowTwoStopStage_ge_three hs3
      have hle : jacobiPowTwoStopStage s ≤ n0 + (Nat.clog 2 (K * J) + 2) / 5 + 1 := by
        rw [hclog, jacobiPowTwoStopStage_def]; omega
      have hbounds := pow_two_stopStage_bounds hs3
      have hlt : 2 ^ s < 8 * 32 ^ (jacobiPowTwoStopStage s - 2) := by
        have hpow : 8 * 32 ^ (jacobiPowTwoStopStage s - 2) =
            256 * 32 ^ (jacobiPowTwoStopStage s - 3) := by
          rw [show jacobiPowTwoStopStage s - 2 = (jacobiPowTwoStopStage s - 3) + 1 by omega,
            pow_succ]
          ring
        have hpos : 0 < 256 * 32 ^ (jacobiPowTwoStopStage s - 3) := by positivity
        omega
      have hw : jacobiWidth (2 ^ s) = jacobiStageTotalOps (2 ^ s) (jacobiPowTwoStopStage s) 1 := by
        rw [jacobiWidth_eq_of_lt (2 ^ s) (jacobiPowTwoStopStage s - 2) hlt,
          jacobiStageTotalOps_one, jacobiStageWidth_def]
      rw [hw, ← (jacobiExactStageTotalOps_pow_two_ge_two hK hJ hKJ (by omega)).1]
      exact Finset.le_sup (b := (jacobiPowTwoStopStage s, 1))
        (f := fun pl : ℕ × ℕ ↦ jacobiExactStageTotalOps K J pl.1 pl.2)
        (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩,
          Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩)

/-- Whenever the grid perimeter satisfies $2K + 2J \le P_{\mathcal{J}}(2^s) - 4 \cdot 2^s$
(for instance whenever $4 \le K$ and $4 \le J$), `algOpWidthWN` of `jacobiGridQDetRep` is bounded
by $P_{\mathcal{J}}(2^s) - (2K + 2J)$. -/
theorem algOpWidthWN_jacobiGridQDetRep_pow_two_sub_le {K J s : ℕ}
    (P : FivePointGridCoeffs K J) (ε : ℝ) (hK : 1 ≤ K) (hJ : 1 ≤ J)
    (hs : 1 ≤ s) (hKJ : K * J = 2 ^ s)
    (hPerim : 2 * K + 2 * J ≤ jacobiWidth (2 ^ s) - 4 * 2 ^ s) {n0 : ℕ} (hn0 : 1 ≤ n0) :
    algOpWidthWN (jacobiGridQDetRep K J P ε) ParamTuple.empty (fun _ ↦ n0 - 1) ≤
      jacobiWidth (2 ^ s) - (2 * K + 2 * J) := by
  have h5 : 5 * 2 ^ s ≤ jacobiWidth (2 ^ s) := by rw [jacobiWidth_def]; omega
  refine le_trans (algOpWidthWN_jacobiGridQDetRep_pow_two_le P ε hK hJ hs hKJ hn0) ?_
  exact max_le (by omega) le_rfl

/-- Whenever $2K + 2J \le P_{\mathcal{J}}(2^s) - 4 \cdot 2^s$, `algOpWidthWN` of
`jacobiGridQDetRep K J (distinctGridCoeffs K J) ε` equals $P_{\mathcal{J}}(2^s) - (2K + 2J)$. -/
theorem algOpWidthWN_distinctGridCoeffs_pow_two_sub (K J s : ℕ) (ε : ℝ)
    (hK : 1 ≤ K) (hJ : 1 ≤ J) (hs : 1 ≤ s) (hKJ : K * J = 2 ^ s)
    (hPerim : 2 * K + 2 * J ≤ jacobiWidth (2 ^ s) - 4 * 2 ^ s) {n0 : ℕ} (hn0 : 1 ≤ n0) :
    algOpWidthWN (jacobiGridQDetRep K J (distinctGridCoeffs K J) ε)
        ParamTuple.empty (fun _ ↦ n0 - 1) =
      jacobiWidth (2 ^ s) - (2 * K + 2 * J) := by
  have h5 : 5 * 2 ^ s ≤ jacobiWidth (2 ^ s) := by rw [jacobiWidth_def]; omega
  rw [algOpWidthWN_distinctGridCoeffs_pow_two K J s ε hK hJ hs hKJ hn0,
    max_eq_right (by omega)]

/-- Concrete power-of-two specialization on $4 \times 4$ ($66 = 82 - 16$) and $8 \times 8$
($296 = 328 - 32$) grids for every stopping step $n_0 \ge 1$. -/
theorem algOpWidthWN_distinctGridCoeffs_four_eight (ε : ℝ) {n0 : ℕ} (hn0 : 1 ≤ n0) :
    algOpWidthWN (jacobiGridQDetRep 4 4 (distinctGridCoeffs 4 4) ε)
        ParamTuple.empty (fun _ ↦ n0 - 1) = 66 ∧
      algOpWidthWN (jacobiGridQDetRep 8 8 (distinctGridCoeffs 8 8) ε)
        ParamTuple.empty (fun _ ↦ n0 - 1) = 296 := by
  have ht := jacobiWidth_pow_two_table_two
  refine ⟨?_, ?_⟩
  · rw [algOpWidthWN_distinctGridCoeffs_pow_two_sub 4 4 4 ε (by decide) (by decide) (by decide)
      (by decide) (by rw [ht.2.2.2.2.1]; decide) hn0, ht.2.2.2.2.1]
  · rw [algOpWidthWN_distinctGridCoeffs_pow_two_sub 8 8 6 ε (by decide) (by decide) (by decide)
      (by decide) (by rw [ht.2.2.2.2.2.2.1]; decide) hn0, ht.2.2.2.2.2.2.1]

/-! ### Subsection 3.3.6: Width Estimations of the Jacobi Method for the General Case -/

/-- Strict monotonicity enclosure for any general grid size $m = KJ$ strictly between consecutive
powers of two ($2^{s-1} < m < 2^s$):
$P_{\mathcal{J}}(2^{s-1}) < P_{\mathcal{J}}(m) < P_{\mathcal{J}}(2^s)$. -/
theorem jacobiWidth_strict_bounds_of_between_pow_two {s m : ℕ}
    (hm1 : 2 ^ (s - 1) < m) (hm2 : m < 2 ^ s) :
    jacobiWidth (2 ^ (s - 1)) < jacobiWidth m ∧ jacobiWidth m < jacobiWidth (2 ^ s) :=
  ⟨jacobiWidth_strictMono hm1, jacobiWidth_strictMono hm2⟩

/-- When $s \ge 1$, $r \in \{-1, 0, 1, 2\}$, and $s \equiv r \pmod{5}$, the stopping stage for
$2^{s-1}$ coincides with the stopping stage $p = \mathrm{jacobiPowTwoStopStage}(s)$ for $2^s$. -/
theorem jacobiPowTwoStopStage_pred_of_ne_neg_two {s : ℕ} {r : ℤ} (hs : 1 ≤ s)
    (hr : r ∈ ({-1, 0, 1, 2} : Finset ℤ)) (hmod : (s : ℤ) ≡ r [ZMOD 5]) :
    jacobiPowTwoStopStage (s - 1) = jacobiPowTwoStopStage s := by
  have hr' : r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢; omega
  have hr_eq := eq_centeredMod5_of_mem_of_modEq hr' hmod; subst hr_eq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  dsimp only [jacobiPowTwoStopStage, centeredMod5] at hr ⊢; omega

/-- When $s \ge 4$ ($2^{s-1} \ge 8$), $r \in \{-1, 0, 1, 2\}$, and $s \equiv r \pmod{5}$, the
first-level operation count for $2^{s-1}$ at its stopping stage $p$ is
$P(2^{s-1}, p) = 5 \cdot 2^{s-1} + 2^{1+r} \cdot \frac{2^{s-r} - 1}{31}$. -/
theorem jacobiStageWidth_pow_two_pred_of_ne_neg_two {s : ℕ} {r : ℤ} (hs : 4 ≤ s)
    (hr : r ∈ ({-1, 0, 1, 2} : Finset ℤ)) (hmod : (s : ℤ) ≡ r [ZMOD 5]) :
    jacobiStageWidth (2 ^ (s - 1)) (jacobiPowTwoStopStage s) =
      5 * 2 ^ (s - 1) + 2 ^ (1 + r).toNat * ((2 ^ ((s : ℤ) - r).toNat - 1) / 31) := by
  rw [← jacobiPowTwoStopStage_pred_of_ne_neg_two (by omega) hr hmod]
  have hr1 : r - 1 ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢; omega
  have hmod1 : ((s - 1 : ℕ) : ℤ) ≡ r - 1 [ZMOD 5] := by
    rw [show ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 by omega]; exact hmod.sub_right 1
  rw [jacobiStageWidth_pow_two_stopStage (by omega) hr1 hmod1,
    show (2 + (r - 1)).toNat = (1 + r).toNat by omega,
    show (((s - 1 : ℕ) : ℤ) - (r - 1)).toNat = ((s : ℤ) - r).toNat by omega]

/-- When $s \ge 4$ ($2^{s-1} \ge 8$), $r \in \{-1, 0, 1, 2\}$, and $s \equiv r \pmod{5}$, the
width of the Jacobi algorithm $\mathcal{J}$ at $KJ = 2^{s-1}$ is
$P_{\mathcal{J}}(2^{s-1}) = 5 \cdot 2^{s-1} + 2^{1+r} \cdot \frac{2^{s-r} - 1}{31}$. -/
theorem jacobiWidth_pow_two_pred_of_ne_neg_two {s : ℕ} {r : ℤ} (hs : 4 ≤ s)
    (hr : r ∈ ({-1, 0, 1, 2} : Finset ℤ)) (hmod : (s : ℤ) ≡ r [ZMOD 5]) :
    jacobiWidth (2 ^ (s - 1)) =
      5 * 2 ^ (s - 1) + 2 ^ (1 + r).toNat * ((2 ^ ((s : ℤ) - r).toNat - 1) / 31) := by
  have hr1 : r - 1 ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢; omega
  have hmod1 : ((s - 1 : ℕ) : ℤ) ≡ r - 1 [ZMOD 5] := by
    rw [show ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 by omega]; exact hmod.sub_right 1
  rw [jacobiWidth_pow_two (by omega) hr1 hmod1,
    show (2 + (r - 1)).toNat = (1 + r).toNat by omega,
    show (((s - 1 : ℕ) : ℤ) - (r - 1)).toNat = ((s : ℤ) - r).toNat by omega]

/-- When $s \ge 3$ and $s \equiv -2 \pmod{5}$, the stopping stage for $2^{s-1}$ is
$p - 1 = \mathrm{jacobiPowTwoStopStage}(s) - 1$. -/
theorem jacobiPowTwoStopStage_pred_of_eq_neg_two {s : ℕ} (hs : 3 ≤ s)
    (hmod : (s : ℤ) ≡ -2 [ZMOD 5]) :
    jacobiPowTwoStopStage (s - 1) = jacobiPowTwoStopStage s - 1 := by
  have hr_eq := eq_centeredMod5_of_mem_of_modEq (by decide) hmod
  dsimp only [jacobiPowTwoStopStage, centeredMod5] at hr_eq ⊢; omega

/-- When $s \ge 4$ ($2^{s-1} \ge 8$) and $s \equiv -2 \pmod{5}$, the first-level operation count
for $2^{s-1}$ at its stopping stage $p - 1$ is
$P(2^{s-1}, p - 1) = 5 \cdot 2^{s-1} + 2^4 \cdot \frac{2^{s-3} - 1}{31}$. -/
theorem jacobiStageWidth_pow_two_pred_of_eq_neg_two {s : ℕ} (hs : 4 ≤ s)
    (hmod : (s : ℤ) ≡ -2 [ZMOD 5]) :
    jacobiStageWidth (2 ^ (s - 1)) (jacobiPowTwoStopStage s - 1) =
      5 * 2 ^ (s - 1) + 2 ^ 4 * ((2 ^ (s - 3) - 1) / 31) := by
  rw [← jacobiPowTwoStopStage_pred_of_eq_neg_two (by omega) hmod]
  have hmod1 : ((s - 1 : ℕ) : ℤ) ≡ (2 : ℤ) [ZMOD 5] := by
    rw [show ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 by omega]
    exact (hmod.sub_right 1).trans (by decide)
  rw [jacobiStageWidth_pow_two_stopStage (by omega) (by decide) hmod1,
    show (2 + (2 : ℤ)).toNat = 4 by decide, show (((s - 1 : ℕ) : ℤ) - 2).toNat = s - 3 by omega]

/-- When $s \ge 4$ ($2^{s-1} \ge 8$) and $s \equiv -2 \pmod{5}$, the width of the Jacobi algorithm
$\mathcal{J}$ at $KJ = 2^{s-1}$ is
$P_{\mathcal{J}}(2^{s-1}) = 5 \cdot 2^{s-1} + 2^4 \cdot \frac{2^{s-3} - 1}{31}$. -/
theorem jacobiWidth_pow_two_pred_of_eq_neg_two {s : ℕ} (hs : 4 ≤ s)
    (hmod : (s : ℤ) ≡ -2 [ZMOD 5]) :
    jacobiWidth (2 ^ (s - 1)) = 5 * 2 ^ (s - 1) + 2 ^ 4 * ((2 ^ (s - 3) - 1) / 31) := by
  have hmod1 : ((s - 1 : ℕ) : ℤ) ≡ (2 : ℤ) [ZMOD 5] := by
    rw [show ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 by omega]
    exact (hmod.sub_right 1).trans (by decide)
  rw [jacobiWidth_pow_two (by omega) (by decide) hmod1,
    show (2 + (2 : ℤ)).toNat = 4 by decide, show (((s - 1 : ℕ) : ℤ) - 2).toNat = s - 3 by omega]

/-! ### Lemma 13: Exact Width Differences $P_{\mathcal{J}}(2^s) - P_{\mathcal{J}}(2^{s-1})$ -/

/-- For $s \ge 4$, $r \in \{-1, 0, 1, 2\}$, and $s \equiv r \pmod{5}$, the width difference
between consecutive powers of two $2^s$ and $2^{s-1}$ is
$P_{\mathcal{J}}(2^s) - P_{\mathcal{J}}(2^{s-1}) =
5 \cdot 2^{s-1} + 2^{1+r} \cdot \frac{2^{s-r} - 1}{31}$. -/
theorem jacobiWidth_pow_two_sub_pred_of_ne_neg_two {s : ℕ} {r : ℤ} (hs : 4 ≤ s)
    (hr : r ∈ ({-1, 0, 1, 2} : Finset ℤ)) (hmod : (s : ℤ) ≡ r [ZMOD 5]) :
    jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) =
      5 * 2 ^ (s - 1) + 2 ^ (1 + r).toNat * ((2 ^ ((s : ℤ) - r).toNat - 1) / 31) := by
  have hr' : r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢; omega
  rw [jacobiWidth_pow_two (by omega) hr' hmod, jacobiWidth_pow_two_pred_of_ne_neg_two hs hr hmod]
  have hs1 : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  have hr1 : 2 ^ (2 + r).toNat = 2 * 2 ^ (1 + r).toNat := by
    rw [← pow_succ']; congr 1; simp only [Finset.mem_insert, Finset.mem_singleton] at hr; omega
  rw [hs1, hr1, mul_assoc]; omega

/-- Specialization of `jacobiWidth_pow_two_sub_pred_of_ne_neg_two` to $r = 2$:
$P_{\mathcal{J}}(2^s) - P_{\mathcal{J}}(2^{s-1}) = 5 \cdot 2^{s-1} + 8 \cdot \frac{2^{s-2}-1}{31}$.
-/
theorem jacobiWidth_pow_two_sub_pred_of_mod_two {s : ℕ} (hs : 4 ≤ s)
    (hmod : (s : ℤ) ≡ 2 [ZMOD 5]) :
    jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) =
      5 * 2 ^ (s - 1) + 8 * ((2 ^ (s - 2) - 1) / 31) := by
  rw [jacobiWidth_pow_two_sub_pred_of_ne_neg_two hs (by decide) hmod,
    show (1 + (2 : ℤ)).toNat = 3 by decide, show ((s : ℤ) - 2).toNat = s - 2 by omega]; ring

/-- Specialization of `jacobiWidth_pow_two_sub_pred_of_ne_neg_two` to $r = 1$:
$P_{\mathcal{J}}(2^s) - P_{\mathcal{J}}(2^{s-1}) = 5 \cdot 2^{s-1} + 4 \cdot \frac{2^{s-1}-1}{31}$.
-/
theorem jacobiWidth_pow_two_sub_pred_of_mod_one {s : ℕ} (hs : 4 ≤ s)
    (hmod : (s : ℤ) ≡ 1 [ZMOD 5]) :
    jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) =
      5 * 2 ^ (s - 1) + 4 * ((2 ^ (s - 1) - 1) / 31) := by
  rw [jacobiWidth_pow_two_sub_pred_of_ne_neg_two hs (by decide) hmod,
    show (1 + (1 : ℤ)).toNat = 2 by decide, show ((s : ℤ) - 1).toNat = s - 1 by omega]; ring

/-- Specialization of `jacobiWidth_pow_two_sub_pred_of_ne_neg_two` to $r = 0$:
$P_{\mathcal{J}}(2^s) - P_{\mathcal{J}}(2^{s-1}) = 5 \cdot 2^{s-1} + 2 \cdot \frac{2^s-1}{31}$. -/
theorem jacobiWidth_pow_two_sub_pred_of_mod_zero {s : ℕ} (hs : 4 ≤ s)
    (hmod : (s : ℤ) ≡ 0 [ZMOD 5]) :
    jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) =
      5 * 2 ^ (s - 1) + 2 * ((2 ^ s - 1) / 31) := by
  rw [jacobiWidth_pow_two_sub_pred_of_ne_neg_two hs (by decide) hmod,
    show (1 + (0 : ℤ)).toNat = 1 by decide, show ((s : ℤ) - 0).toNat = s by omega]; ring

/-- Specialization of `jacobiWidth_pow_two_sub_pred_of_ne_neg_two` to $r = -1$:
$P_{\mathcal{J}}(2^s) - P_{\mathcal{J}}(2^{s-1}) = 5 \cdot 2^{s-1} + \frac{2^{s+1}-1}{31}$. -/
theorem jacobiWidth_pow_two_sub_pred_of_mod_neg_one {s : ℕ} (hs : 4 ≤ s)
    (hmod : (s : ℤ) ≡ -1 [ZMOD 5]) :
    jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) =
      5 * 2 ^ (s - 1) + (2 ^ (s + 1) - 1) / 31 := by
  rw [jacobiWidth_pow_two_sub_pred_of_ne_neg_two hs (by decide) hmod,
    show (1 + (-1 : ℤ)).toNat = 0 by decide,
    show ((s : ℤ) - (-1 : ℤ)).toNat = s + 1 by omega, pow_zero, one_mul]

/-- Exact width difference for the stage-transition case $r = -2$ ($s \equiv -2 \pmod{5}$,
$s \ge 4$): $P_{\mathcal{J}}(2^s) - P_{\mathcal{J}}(2^{s-1}) =
5 \cdot 2^{s-1} + 1 + 2^4 \cdot \frac{2^{s-3} - 1}{31}$. -/
theorem jacobiWidth_pow_two_sub_pred_of_eq_neg_two {s : ℕ} (hs : 4 ≤ s)
    (hmod : (s : ℤ) ≡ -2 [ZMOD 5]) :
    jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) =
      5 * 2 ^ (s - 1) + 1 + 2 ^ 4 * ((2 ^ (s - 3) - 1) / 31) := by
  rw [jacobiWidth_pow_two (by omega) (by decide) hmod,
    jacobiWidth_pow_two_pred_of_eq_neg_two hs hmod, show (2 + (-2 : ℤ)).toNat = 0 by decide,
    show ((s : ℤ) - (-2 : ℤ)).toNat = s + 2 by omega, pow_zero, one_mul]
  have hr_eq := eq_centeredMod5_of_mem_of_modEq (by decide) hmod
  set q := (s - 3) / 5
  have hs3 : s - 3 = 5 * q := by dsimp [q]; unfold centeredMod5 at hr_eq; omega
  obtain ⟨k, hk⟩ := thirtyOne_dvd_pow_five_sub_one q; rw [← hs3] at hk
  have hdiv1 : (2 ^ (s - 3) - 1) / 31 = k := by rw [hk, Nat.mul_div_cancel_left k (by norm_num)]
  have hpow_s2 : 2 ^ (s + 2) - 1 = 31 * (32 * k + 1) := by
    have h1 : 2 ^ (s + 2) = 32 * 2 ^ (s - 3) := by
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]; congr 1; omega
    have hpos : 1 ≤ 2 ^ (s - 3) := Nat.one_le_pow _ 2 (by norm_num)
    omega
  have hdiv2 : (2 ^ (s + 2) - 1) / 31 = 32 * k + 1 := by
    rw [hpow_s2, Nat.mul_div_cancel_left _ (by norm_num)]
  have hs_pow : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
  rw [hdiv1, hdiv2, hs_pow]; omega

/-- Counterexample witness at $s = 13$ ($r = -2, p = 5$, satisfying $s \ge 9$ and
$2^{12} < 5000 < 2^{13}$) demonstrating that the $+ 1$ term derived in the proof of the $r = -2$
difference formula cannot be omitted: `jacobiWidth (2 ^ 13) - jacobiWidth (2 ^ 12) = 21009` whereas
`5 * 2 ^ 12 + 2 ^ 4 * ((2 ^ 10 - 1) / 31) = 21008`. -/
theorem lemma13_r_neg_two_missing_add_one_counterexample :
    9 ≤ (13 : ℕ) ∧ 2 ^ (13 - 1) < (5000 : ℕ) ∧ (5000 : ℕ) < 2 ^ 13 ∧
      centeredMod5 13 = -2 ∧ jacobiPowTwoStopStage 13 = 5 ∧
      jacobiWidth (2 ^ 13) - jacobiWidth (2 ^ 12) = 21009 ∧
      5 * 2 ^ 12 + 2 ^ 4 * ((2 ^ 10 - 1) / 31) = 21008 ∧
      jacobiWidth (2 ^ 13) - jacobiWidth (2 ^ 12) =
        5 * 2 ^ 12 + 1 + 2 ^ 4 * ((2 ^ 10 - 1) / 31) ∧
      jacobiWidth (2 ^ 13) - jacobiWidth (2 ^ 12) ≠
        5 * 2 ^ 12 + 2 ^ 4 * ((2 ^ 10 - 1) / 31) := by
  simp only [jacobiWidth_pow_two_eq_ite]; decide

/-! ### Lemma 14 and Proposition 5: Difference Bounds and General-Case Width Estimations -/

/-- Two-sided bounds on the width difference $P_{\mathcal{J}}(2^s) - P_{\mathcal{J}}(2^{s-1})$ for
$s \ge 9$, $r \in \{-1, 0, 1, 2\}$, $s \equiv r \pmod{5}$, and $d(s - 1) = 41 \cdot 2^{s-4}$:
$41 \cdot 2^{s-4} < P_{\mathcal{J}}(2^s) - P_{\mathcal{J}}(2^{s-1})
< 21 \cdot 2^{s-3} - 2^{1+r} \le 21 \cdot 2^{s-3} - 1 < 6 \cdot 2^{s-1}$. -/
theorem jacobiWidth_pow_two_sub_pred_bounds_of_ne_neg_two {s : ℕ} {r : ℤ} (hs : 9 ≤ s)
    (hr : r ∈ ({-1, 0, 1, 2} : Finset ℤ)) (hmod : (s : ℤ) ≡ r [ZMOD 5]) :
    41 * 2 ^ (s - 4) < jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) ∧
      jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) < 21 * 2 ^ (s - 3) - 2 ^ (1 + r).toNat ∧
      21 * 2 ^ (s - 3) - 2 ^ (1 + r).toNat ≤ 21 * 2 ^ (s - 3) - 1 ∧
      21 * 2 ^ (s - 3) - 1 < 6 * 2 ^ (s - 1) ∧
      jacobiLowerApprox (s - 1) < jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) ∧
      jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) <
        jacobiLowerApprox (s - 1) + 2 ^ (s - 4) - 2 ^ (1 + r).toNat := by
  rw [jacobiWidth_pow_two_sub_pred_of_ne_neg_two (by omega) hr hmod,
    ← jacobiWidth_pow_two_pred_of_ne_neg_two (by omega) hr hmod]
  have hr1 : r - 1 ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢; omega
  have hmod1 : ((s - 1 : ℕ) : ℤ) ≡ r - 1 [ZMOD 5] := by
    rw [show ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 by omega]; exact hmod.sub_right 1
  have hest := jacobiWidth_pow_two_estimates (s := s - 1) (r := r - 1) (by omega) hr1 hmod1
  rw [show s - 1 - 3 = s - 4 by omega, show s - 1 - 2 = s - 3 by omega,
    show (2 + (r - 1)).toNat = (1 + r).toNat by omega] at hest
  exact ⟨hest.1, hest.2.1, hest.2.2.1, hest.2.2.2.1, hest.2.2.2.2.1, hest.2.2.2.2.2.1⟩

/-- Two-sided bounds on the width difference $P_{\mathcal{J}}(2^s) - P_{\mathcal{J}}(2^{s-1})$ for
$s \ge 9$, $r = -2$ ($s \equiv -2 \pmod{5}$), and $d(s - 1) = 41 \cdot 2^{s-4}$:
$41 \cdot 2^{s-4} < P_{\mathcal{J}}(2^s) - P_{\mathcal{J}}(2^{s-1})
< 21 \cdot 2^{s-3} - 16 < 6 \cdot 2^{s-1}$. -/
theorem jacobiWidth_pow_two_sub_pred_bounds_of_eq_neg_two {s : ℕ} (hs : 9 ≤ s)
    (hmod : (s : ℤ) ≡ -2 [ZMOD 5]) :
    41 * 2 ^ (s - 4) < jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) ∧
      jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) < 21 * 2 ^ (s - 3) - 16 ∧
      21 * 2 ^ (s - 3) - 16 < 6 * 2 ^ (s - 1) ∧
      jacobiLowerApprox (s - 1) < jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) ∧
      jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) <
        jacobiLowerApprox (s - 1) + 2 ^ (s - 4) - 16 := by
  rw [jacobiWidth_pow_two_sub_pred_of_eq_neg_two (by omega) hmod]
  have hr_eq := eq_centeredMod5_of_mem_of_modEq (by decide) hmod
  have hs13 : 13 ≤ s := by unfold centeredMod5 at hr_eq; omega
  set q := (s - 3) / 5
  have hq2 : 2 ≤ q := by dsimp [q]; omega
  have hs3 : s - 3 = 5 * q := by dsimp [q]; unfold centeredMod5 at hr_eq; omega
  have hfrac := pow_five_sub_one_div_thirtyOne_bounds hq2; rw [← hs3] at hfrac
  have hpow_low : 16 * 2 ^ (5 * (q - 1)) = 2 ^ (s - 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
  have hpow_high : 16 * 2 ^ (s - 3 - 4) = 2 ^ (s - 3) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
  have hs_1 : 2 ^ (s - 1) = 8 * 2 ^ (s - 4) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  have hs_3 : 2 ^ (s - 3) = 2 * 2 ^ (s - 4) := by rw [← pow_succ']; congr 1; omega
  have hge_s4 : 512 ≤ 2 ^ (s - 4) := by
    rw [show (512 : ℕ) = 2 ^ 9 by norm_num]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlow : 2 ^ (s - 4) < 16 * ((2 ^ (s - 3) - 1) / 31) := by
    rw [← hpow_low]; exact Nat.mul_lt_mul_of_pos_left hfrac.1 (by norm_num)
  have hhigh : 1 + 16 * ((2 ^ (s - 3) - 1) / 31) < 2 ^ (s - 3) - 16 := by
    have hmul : 16 * ((2 ^ (s - 3) - 1) / 31 + 1) ≤ 16 * (2 ^ (s - 3 - 4) - 1) :=
      Nat.mul_le_mul_left 16 hfrac.2
    rw [Nat.mul_sub_left_distrib, hpow_high, mul_one] at hmul; omega
  unfold jacobiLowerApprox; rw [show s - 1 - 3 = s - 4 by omega]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Sharpness witness for the standing hypothesis $s \ge 9$ in the $r = -2$ difference upper bound:
at $s = 8$ ($r = -2$), $P_{\mathcal{J}}(2^8) - P_{\mathcal{J}}(2^7) = 1313 - 656 = 657 >
21 \cdot 2^{8-3} - 16 = 656$. -/
theorem lemma14_s_eq_eight_counterexample :
    centeredMod5 8 = -2 ∧ jacobiWidth (2 ^ 8) - jacobiWidth (2 ^ 7) = 657 ∧
      21 * 2 ^ (8 - 3) - 16 = 656 ∧
      ¬ (jacobiWidth (2 ^ 8) - jacobiWidth (2 ^ 7) < 21 * 2 ^ (8 - 3) - 16) := by
  simp only [jacobiWidth_pow_two_eq_ite]; decide

/-- Exact fraction identity $2^4 \cdot \frac{2^{s-3} - 1}{31} = \frac{2^{s+1} - 16}{31}$ for
$s \ge 3$ with $s \equiv -2 \pmod{5}$. -/
theorem sixteen_mul_pow_sub_one_div_thirtyOne {s : ℕ} (hs : 3 ≤ s)
    (hmod : (s : ℤ) ≡ -2 [ZMOD 5]) :
    2 ^ 4 * ((2 ^ (s - 3) - 1) / 31) = (2 ^ (s + 1) - 16) / 31 := by
  have hr_eq := eq_centeredMod5_of_mem_of_modEq (by decide) hmod
  set q := (s - 3) / 5
  have hs3 : s - 3 = 5 * q := by dsimp [q]; unfold centeredMod5 at hr_eq; omega
  obtain ⟨k, hk⟩ := thirtyOne_dvd_pow_five_sub_one q; rw [← hs3] at hk
  have hdiv1 : (2 ^ (s - 3) - 1) / 31 = k := by rw [hk, Nat.mul_div_cancel_left k (by norm_num)]
  have hpow : 2 ^ (s + 1) - 16 = 31 * (16 * k) := by
    have h1 : 2 ^ (s + 1) = 16 * 2 ^ (s - 3) := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
    have hpos : 1 ≤ 2 ^ (s - 3) := Nat.one_le_pow _ 2 (by norm_num)
    omega
  rw [hdiv1, hpow, Nat.mul_div_cancel_left _ (by norm_num)]; ring

/-- General-case width estimation for the Jacobi algorithm $\mathcal{J}$ when $s \ge 9$,
$2^{s-1} < m < 2^s$ ($m = KJ$), $r \in \{-1, 0, 1, 2\}$, and $s \equiv r \pmod{5}$:
combines the two-sided power-of-two width enclosure $P(2^{s-1}, p) < P_{\mathcal{J}}(m) < P(2^s, p)$
with the exact difference $P(2^s, p) - P(2^{s-1}, p)$ and its lower and upper bounds relative to
$d(s - 1) = 41 \cdot 2^{s-4}$. -/
theorem jacobiWidth_general_est_of_ne_neg_two {s m : ℕ} {r : ℤ} (hs : 9 ≤ s)
    (hm1 : 2 ^ (s - 1) < m) (hm2 : m < 2 ^ s)
    (hr : r ∈ ({-1, 0, 1, 2} : Finset ℤ)) (hmod : (s : ℤ) ≡ r [ZMOD 5]) :
    jacobiStageWidth (2 ^ (s - 1)) (jacobiPowTwoStopStage s) =
        5 * 2 ^ (s - 1) + 2 ^ (1 + r).toNat * ((2 ^ ((s : ℤ) - r).toNat - 1) / 31) ∧
      5 * 2 ^ (s - 1) + 2 ^ (1 + r).toNat * ((2 ^ ((s : ℤ) - r).toNat - 1) / 31) < jacobiWidth m ∧
      jacobiWidth m < 5 * 2 ^ s + 2 ^ (2 + r).toNat * ((2 ^ ((s : ℤ) - r).toNat - 1) / 31) ∧
      5 * 2 ^ s + 2 ^ (2 + r).toNat * ((2 ^ ((s : ℤ) - r).toNat - 1) / 31) =
        jacobiStageWidth (2 ^ s) (jacobiPowTwoStopStage s) ∧
      jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) =
        5 * 2 ^ (s - 1) + 2 ^ (1 + r).toNat * ((2 ^ ((s : ℤ) - r).toNat - 1) / 31) ∧
      41 * 2 ^ (s - 4) < jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) ∧
      jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) < 21 * 2 ^ (s - 3) - 2 ^ (1 + r).toNat ∧
      21 * 2 ^ (s - 3) - 2 ^ (1 + r).toNat ≤ 21 * 2 ^ (s - 3) - 1 ∧
      21 * 2 ^ (s - 3) - 1 < 6 * 2 ^ (s - 1) ∧
      jacobiLowerApprox (s - 1) < jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) ∧
      jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) <
        jacobiLowerApprox (s - 1) + 2 ^ (s - 4) - 2 ^ (1 + r).toNat := by
  have hr' : r ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢; omega
  have hmono := jacobiWidth_strict_bounds_of_between_pow_two hm1 hm2
  have hw_pred := jacobiWidth_pow_two_pred_of_ne_neg_two (by omega) hr hmod
  have hw_curr := jacobiWidth_pow_two (by omega) hr' hmod
  have hsw_pred := jacobiStageWidth_pow_two_pred_of_ne_neg_two (by omega) hr hmod
  have hsw_curr := jacobiStageWidth_pow_two_stopStage (by omega) hr' hmod
  have hdiff := jacobiWidth_pow_two_sub_pred_of_ne_neg_two (by omega) hr hmod
  have hbnds := jacobiWidth_pow_two_sub_pred_bounds_of_ne_neg_two hs hr hmod
  refine ⟨hsw_pred, by rw [← hw_pred]; exact hmono.1, by rw [← hw_curr]; exact hmono.2,
    hsw_curr.symm, hdiff, hbnds.1, hbnds.2.1, hbnds.2.2.1, hbnds.2.2.2.1, hbnds.2.2.2.2.1,
    hbnds.2.2.2.2.2⟩

/-- General-case width estimation for the Jacobi algorithm $\mathcal{J}$ when $s \ge 9$,
$2^{s-1} < m < 2^s$ ($m = KJ$), and $r = -2$ ($s \equiv -2 \pmod{5}$):
combines the two-sided power-of-two width enclosure
$P(2^{s-1}, p - 1) = 5 \cdot 2^{s-1} + \frac{2^{s+1}-16}{31} < P_{\mathcal{J}}(m) <
5 \cdot 2^s + \frac{2^{s+2}-1}{31} = P(2^s, p)$
with the exact difference $P_{\mathcal{J}}(2^s) - P_{\mathcal{J}}(2^{s-1}) =
5 \cdot 2^{s-1} + 1 + 2^4 \cdot \frac{2^{s-3}-1}{31}$ and its lower and upper bounds relative to
$d(s - 1) = 41 \cdot 2^{s-4}$. -/
theorem jacobiWidth_general_est_of_eq_neg_two {s m : ℕ} (hs : 9 ≤ s)
    (hm1 : 2 ^ (s - 1) < m) (hm2 : m < 2 ^ s) (hmod : (s : ℤ) ≡ -2 [ZMOD 5]) :
    jacobiStageWidth (2 ^ (s - 1)) (jacobiPowTwoStopStage s - 1) =
        5 * 2 ^ (s - 1) + (2 ^ (s + 1) - 16) / 31 ∧
      5 * 2 ^ (s - 1) + (2 ^ (s + 1) - 16) / 31 < jacobiWidth m ∧
      jacobiWidth m < 5 * 2 ^ s + (2 ^ (s + 2) - 1) / 31 ∧
      5 * 2 ^ s + (2 ^ (s + 2) - 1) / 31 = jacobiStageWidth (2 ^ s) (jacobiPowTwoStopStage s) ∧
      jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) =
        5 * 2 ^ (s - 1) + 1 + 2 ^ 4 * ((2 ^ (s - 3) - 1) / 31) ∧
      41 * 2 ^ (s - 4) < jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) ∧
      jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) < 21 * 2 ^ (s - 3) - 16 ∧
      21 * 2 ^ (s - 3) - 16 < 6 * 2 ^ (s - 1) ∧
      jacobiLowerApprox (s - 1) < jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) ∧
      jacobiWidth (2 ^ s) - jacobiWidth (2 ^ (s - 1)) <
        jacobiLowerApprox (s - 1) + 2 ^ (s - 4) - 16 := by
  have hmono := jacobiWidth_strict_bounds_of_between_pow_two hm1 hm2
  have h16 := sixteen_mul_pow_sub_one_div_thirtyOne (by omega) hmod
  have hw_pred := jacobiWidth_pow_two_pred_of_eq_neg_two (by omega) hmod; rw [h16] at hw_pred
  have hsw_pred := jacobiStageWidth_pow_two_pred_of_eq_neg_two (by omega) hmod; rw [h16] at hsw_pred
  have hw_curr := jacobiWidth_pow_two (s := s) (r := -2) (by omega) (by decide) hmod
  have hsw_curr := jacobiStageWidth_pow_two_stopStage (s := s) (r := -2) (by omega) (by decide) hmod
  rw [show (2 + (-2 : ℤ)).toNat = 0 by decide,
    show ((s : ℤ) - (-2 : ℤ)).toNat = s + 2 by omega, pow_zero, one_mul] at hw_curr hsw_curr
  have hdiff := jacobiWidth_pow_two_sub_pred_of_eq_neg_two (by omega) hmod
  have hbnds := jacobiWidth_pow_two_sub_pred_bounds_of_eq_neg_two hs hmod
  refine ⟨hsw_pred, by rw [← hw_pred]; exact hmono.1, by rw [← hw_curr]; exact hmono.2,
    hsw_curr.symm, hdiff, hbnds.1, hbnds.2.1, hbnds.2.2.1, hbnds.2.2.2.1, hbnds.2.2.2.2⟩

/-! ### Subsection 3.4: Final Theorem (`\label{th:T2}`) -/

/-- Final Theorem (`\label{th:T2}`) unifying syntactic well-typedness, realizability, semantic
correctness, and parallelism resource (height $D$ and width $P$, including list, deduplicated,
operation-deduplicated `algOpWidthWN`, exact power-of-two, and idealized `jacobiWidth` widths)
of all three algorithms:
1. Well-typedness and realizability of `scalarProductQDetRep`, `gaussJordanQDetRep`,
   `jacobiGridQDetRep`, and runtime-parameterized `jacobiGridParamQDet`;
2. Scalar product $\mathcal{S}$: $D_{\mathcal{S}} = \lceil \log_2 n \rceil + 1$,
   $P_{\mathcal{S}} = n$ across list, expression-deduplicated, op-deduplicated, and full
   $W(\bar{N})$ widths, and `evalReal` agreement with `scalarProduct`;
3. Gauss--Jordan $\mathcal{G}$ ($n \ge 2$, zero dummy parameters): $D_{\mathcal{G}} = 3n$,
   $P_{\mathcal{G}} \ge \frac{3}{2}(n + 1)!$ across list and expression-deduplicated widths,
   `evalReal` agreement under `gaussJordanBranchCondition`, unique-branch existence and linear
   system solution whenever $\det A \ne 0$, and exact `algOpWidthUC = 7` for $n = 2$;
4. Jacobi grid $\mathcal{J}$: general height ($8$ for $K = J = 1$ and
   $5n_0 + 3 + \lceil \log_2(KJ) \rceil$ for $KJ \ge 2$) on both `jacobiGridQDetRep` and
   `jacobiGridParamQDet`, stopping equivalence and first-stopping `evalReal` agreement,
   exact `algOpWidthWN` upper bound and tightness on `distinctGridCoeffs K J` (including the
   power-of-two exact bridge $\max(4 \cdot 2^s, P_{\mathcal{J}}(2^s) - (2K + 2J))$), and the
   idealized recurrence formulas `jacobiWidth` for $1 \le m \le 255$ and $m \ge 256$. -/
theorem final_theorem_parallelism_resource :
    scalarProductQDetRep.IsWellTyped ∧
      (∀ n : ℕ, (gaussJordanQDetRep n).IsWellTyped) ∧
      (∀ {K J : ℕ} (P : FivePointGridCoeffs K J) (ε : ℝ),
        (jacobiGridQDetRep K J P ε).IsWellTyped) ∧
      (∀ (P : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ε : ℝ),
        (jacobiGridParamQDet P ε).IsWellTyped) ∧
      IsRealizable scalarProductQDetRep ∧
      (∀ n : ℕ, IsRealizable (gaussJordanQDetRep n)) ∧
      (∀ {K J : ℕ} (P : FivePointGridCoeffs K J) (ε : ℝ),
        IsRealizable (jacobiGridQDetRep K J P ε)) ∧
      (∀ (P : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ε : ℝ),
        IsRealizable (jacobiGridParamQDet P ε)) ∧
      (∀ (Nbar : ParamTuple 1) (stopIdx : Fin 1 → ℕ),
        algHeight scalarProductQDetRep Nbar stopIdx = Nat.clog 2 (Nbar 0).val + 1 ∧
          algWidthUC scalarProductQDetRep Nbar = (Nbar 0).val ∧
          algWidthActive scalarProductQDetRep Nbar stopIdx = (Nbar 0).val ∧
          algWidthUCDedup scalarProductQDetRep Nbar = (Nbar 0).val ∧
          algWidthActiveDedup scalarProductQDetRep Nbar stopIdx = (Nbar 0).val ∧
          algOpWidthUC scalarProductQDetRep Nbar = (Nbar 0).val ∧
          algOpWidthActive scalarProductQDetRep Nbar stopIdx = (Nbar 0).val ∧
          algOpWidthWN scalarProductQDetRep Nbar stopIdx = (Nbar 0).val ∧
          ∀ σ : Interp (Fin 2 × ℕ),
            scalarProductQDetRep.evalReal Nbar σ 0 =
              some (scalarProduct (Nbar 0).val
                (fun i ↦ σ (0, i.val)) (fun i ↦ σ (1, i.val)))) ∧
      (∀ {n : ℕ}, 2 ≤ n → ∀ (stopIdx : Fin n → ℕ),
        algHeight (gaussJordanQDetRep n) ParamTuple.empty stopIdx = 3 * n ∧
          (3 / 2 : ℝ) * (Nat.factorial (n + 1) : ℝ) ≤
            (algWidthUC (gaussJordanQDetRep n) ParamTuple.empty : ℝ) ∧
          (3 / 2 : ℝ) * (Nat.factorial (n + 1) : ℝ) ≤
            (algWidthActive (gaussJordanQDetRep n) ParamTuple.empty stopIdx : ℝ) ∧
          (3 / 2 : ℝ) * (Nat.factorial (n + 1) : ℝ) ≤
            (algWidthUCDedup (gaussJordanQDetRep n) ParamTuple.empty : ℝ) ∧
          (3 / 2 : ℝ) * (Nat.factorial (n + 1) : ℝ) ≤
            (algWidthActiveDedup (gaussJordanQDetRep n) ParamTuple.empty stopIdx : ℝ) ∧
          (∀ (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
            gaussJordanBranchCondition (augMatrixOfSystem A b) σ → ∀ i : Fin n,
              (gaussJordanQDetRep n).evalReal ParamTuple.empty
                (augMatrixInterp (augMatrixOfSystem A b)) i =
                some (gaussJordanSolution A b σ i)) ∧
          (∀ (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ), A.det ≠ 0 →
            ∃! σ : Equiv.Perm (Fin n),
              gaussJordanBranchCondition (augMatrixOfSystem A b) σ ∧
              (∀ i : Fin n,
                (gaussJordanQDetRep n).evalReal ParamTuple.empty
                  (augMatrixInterp (augMatrixOfSystem A b)) i =
                  some (gaussJordanSolution A b σ i)) ∧
              Matrix.mulVec A (gaussJordanSolution A b σ) = b)) ∧
      algOpWidthUC (gaussJordanQDetRep 2) ParamTuple.empty = 7 ∧
      (∀ {K J : ℕ} (P : FivePointGridCoeffs K J) (ε : ℝ), 1 ≤ K → 1 ≤ J →
        ∀ {n0 : ℕ}, 1 ≤ n0 →
          algHeight (jacobiGridQDetRep K J P ε) ParamTuple.empty (fun _ ↦ n0 - 1) =
            if K * J = 1 then 8 else 5 * n0 + 3 + Nat.clog 2 (K * J)) ∧
      (∀ (P : ℤ → ℤ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) (ε : ℝ) (Nbar : ParamTuple 2) {n0 : ℕ}, 1 ≤ n0 →
        algHeight (jacobiGridParamQDet P ε) Nbar (fun _ ↦ n0 - 1) =
          if (Nbar 0).val * (Nbar 1).val = 1 then 8
          else 5 * n0 + 3 + Nat.clog 2 ((Nbar 0).val * (Nbar 1).val)) ∧
      (∀ {K J : ℕ} (P : FivePointGridCoeffs K J) (u0 : ℤ → ℤ → ℝ) (ε : ℝ),
        (∀ k ∈ Finset.Icc (1 : ℤ) K, ∀ j ∈ Finset.Icc (1 : ℤ) J, P.e k j ≠ 0) →
          ∀ n0 : ℕ,
            evalBool (gridInitInterp K J u0) (jacobiVExpr K J P ε n0) = some true ↔
              jacobiGridStop K J P u0 ε n0) ∧
      (∀ {K J : ℕ} (P : FivePointGridCoeffs K J) (u0 : ℤ → ℤ → ℝ) (ε : ℝ),
        (∀ k ∈ Finset.Icc (1 : ℤ) K, ∀ j ∈ Finset.Icc (1 : ℤ) J, P.e k j ≠ 0) →
          ∀ m₀ : ℕ, jacobiGridStop K J P u0 ε (m₀ + 1) →
            (∀ m < m₀, ¬ jacobiGridStop K J P u0 ε (m + 1)) → ∀ i : Fin (K * J),
              (jacobiGridQDetRep K J P ε).evalReal ParamTuple.empty (gridInitInterp K J u0) i =
                some (jacobiGridIter K J P u0 (m₀ + 1)
                  (((i.val / J : ℕ) : ℤ) + 1) (((i.val % J : ℕ) : ℤ) + 1))) ∧
      (∀ {K J : ℕ} (P : FivePointGridCoeffs K J) (ε : ℝ), 1 ≤ K → 1 ≤ J → 2 ≤ K * J →
        ∀ {n0 : ℕ}, 1 ≤ n0 →
          algOpWidthWN (jacobiGridQDetRep K J P ε) ParamTuple.empty (fun _ ↦ n0 - 1) ≤
            Finset.sup (Finset.Icc 1 (n0 + (Nat.clog 2 (K * J) + 2) / 5 + 1) ×ˢ Finset.Icc 1 5)
              (fun pl ↦ jacobiExactStageTotalOps K J pl.1 pl.2)) ∧
      (∀ (K J : ℕ) (ε : ℝ), 1 ≤ K → 1 ≤ J → 2 ≤ K * J → ∀ {n0 : ℕ}, 1 ≤ n0 →
        algOpWidthWN (jacobiGridQDetRep K J (distinctGridCoeffs K J) ε)
            ParamTuple.empty (fun _ ↦ n0 - 1) =
          Finset.sup (Finset.Icc 1 (n0 + (Nat.clog 2 (K * J) + 2) / 5 + 1) ×ˢ Finset.Icc 1 5)
            (fun pl ↦ jacobiExactStageTotalOps K J pl.1 pl.2)) ∧
      (∀ {K J s : ℕ} (P : FivePointGridCoeffs K J) (ε : ℝ), 1 ≤ K → 1 ≤ J → 1 ≤ s →
        K * J = 2 ^ s → ∀ {n0 : ℕ}, 1 ≤ n0 →
          algOpWidthWN (jacobiGridQDetRep K J P ε) ParamTuple.empty (fun _ ↦ n0 - 1) ≤
            max (4 * 2 ^ s) (jacobiWidth (2 ^ s) - (2 * K + 2 * J))) ∧
      (∀ (K J s : ℕ) (ε : ℝ), 1 ≤ K → 1 ≤ J → 1 ≤ s → K * J = 2 ^ s → ∀ {n0 : ℕ}, 1 ≤ n0 →
        algOpWidthWN (jacobiGridQDetRep K J (distinctGridCoeffs K J) ε)
            ParamTuple.empty (fun _ ↦ n0 - 1) =
          max (4 * 2 ^ s) (jacobiWidth (2 ^ s) - (2 * K + 2 * J))) ∧
      (∀ {m : ℕ}, 1 ≤ m → m ≤ 255 → jacobiWidth m = 5 * m + m / 8) ∧
      (∀ {m : ℕ}, 256 ≤ m →
        ∃ p a b, IsJacobiRadixRepr p a b ∧ m = jacobiRadixSum p a b ∧
          jacobiWidth m = 5 * m + ∑ i ∈ Finset.range (p - 2), jacobiC p b i ∧
          jacobiC p b (p - 3) = b (p - 3) ∧
          ∀ i, 1 ≤ i → i ≤ p - 3 → jacobiC p b (i - 1) = b (i - 1) + 32 * jacobiC p b i) := by
  rcases scalarProduct_parallelism_resource with ⟨hSWT, hSReal, hSProp⟩
  refine ⟨hSWT, isWellTyped_gaussJordanQDetRep,
    fun P ε ↦ isWellTyped_jacobiGridQDetRep _ _ P ε, isWellTyped_jacobiGridParamQDet,
    hSReal, isRealizable_gaussJordanQDetRep,
    fun P ε ↦ isRealizable_jacobiGridQDetRep _ _ P ε, isRealizable_jacobiGridParamQDet,
    hSProp, fun hn stopIdx ↦ ?_, algOpWidthUC_gaussJordanQDetRep_two,
    fun P ε hK hJ _ hn0 ↦ algHeight_jacobiGridQDetRep_general P ε hK hJ hn0,
    fun P ε Nbar _ hn0 ↦ algHeight_jacobiGridParamQDet P ε Nbar hn0,
    fun {K J} P u0 ε he n0 ↦ ?_,
    fun {K J} P u0 ε he m₀ hStop hPrev i ↦
      evalReal_jacobiGridQDetRep_of_first K J P u0 ε he m₀ hStop hPrev i,
    fun P ε hK hJ hKJ _ hn0 ↦ algOpWidthWN_jacobiGridQDetRep_le P ε hK hJ hKJ hn0,
    fun K J ε hK hJ hKJ _ hn0 ↦ algOpWidthWN_distinctGridCoeffs K J ε hK hJ hKJ hn0,
    fun P ε hK hJ hs hKJ _ hn0 ↦ algOpWidthWN_jacobiGridQDetRep_pow_two_le P ε hK hJ hs hKJ hn0,
    fun K J s ε hK hJ hs hKJ _ hn0 ↦
      algOpWidthWN_distinctGridCoeffs_pow_two K J s ε hK hJ hs hKJ hn0,
    fun _ hm2 ↦ jacobiWidth_of_le_twoFiftyFive _ hm2, fun hm ↦ ?_⟩
  · rcases gaussJordan_parallelism_resource hn stopIdx with
      ⟨_, hGH, hGWuc, hGWact, _, hGWucd, hGWactd, hGEval, hGDet⟩
    exact ⟨hGH, hGWuc, hGWact, hGWucd, hGWactd, hGEval, hGDet⟩
  · rw [evalBool_jacobiVExpr K J P u0 ε he n0, Option.some.injEq]
    exact @decide_eq_true_iff (jacobiGridStop K J P u0 ε n0) (Classical.propDecidable _)
  · obtain ⟨p, a, b, hrepr, rfl⟩ := exists_jacobiRadixSum_of_ge_twoFiftySix _ hm
    exact ⟨p, a, b, hrepr, rfl,
      jacobiWidth_eq_add_sum_jacobiC p a b hrepr.1 hrepr.2.1 hrepr.2.2.1 hrepr.2.2.2,
      jacobiC_top p b, fun i hi1 hip ↦ jacobiC_pred p b i hi1 hip⟩

end Papers.arxiv_2207_11915

end
