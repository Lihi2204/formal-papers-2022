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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2207_11915.JacobiGrid
import Mathlib.Tactic

/-!
# Stage Operation Counts and Exact Width Bounds of the Jacobi Grid Method

This module formalizes Subsection 3.3.4 (Lemma 6, `\label{l:nol+}`) of Valentina N. Aleeva and
Rifkhat Zh. Aleev, *"Parallelism Resource of Numerical Algorithms. Version 1"*
(`arXiv:2207.11915v1`), under standard Lean axioms, together with exact syntactic operation counts
of `jacobiGridQDetRep`, operation-deduplicated width bounds (`algOpWidthWN`), tight
distinct-coefficient lower bounds, and counterexamples to idealized Lemma 6/7 and Remark 10/11
bounds.

## Main declarations

- `Papers.«arxiv-2207.11915».jacobiOpsVp`, `Papers.«arxiv-2207.11915».jacobiOpsVPrev`,
  `Papers.«arxiv-2207.11915».jacobiOpsVEarlier`, `Papers.«arxiv-2207.11915».jacobiStageTotalOps`,
  `Papers.«arxiv-2207.11915».jacobiStageWidth`,
  `Papers.«arxiv-2207.11915».opsAtLevelSum_jacobiUExpr_one`:
  idealized stage counts and Stage-1 syntactic bridge.
- `Papers.«arxiv-2207.11915».jacobiStageVExprs`, `Papers.«arxiv-2207.11915».jacobiExactOpsVp`,
  `Papers.«arxiv-2207.11915».jacobiExactOuterOpsVPrev`,
  `Papers.«arxiv-2207.11915».jacobiExactOuterOpsVEarlier`,
  `Papers.«arxiv-2207.11915».jacobiExactStageTotalOps`,
  `Papers.«arxiv-2207.11915».opsAtLevelSum_jacobiStageVExprs`,
  `Papers.«arxiv-2207.11915».opsAtLevel_jacobiVExpr_vPrev_general`,
  `Papers.«arxiv-2207.11915».opsAtLevel_jacobiVExpr_earlier_general`: exact syntactic Stage-$p$
  operation counts on `jacobiGridQDetRep` for all $(K, J)$ with $KJ \ge 2$.
- `Papers.«arxiv-2207.11915».opSetAtLevel_jacobiGridQDetRep_iff_stage`,
  `Papers.«arxiv-2207.11915».ncard_opSetAtLevel_jacobiGridQDetRep_le`,
  `Papers.«arxiv-2207.11915».algOpWidthWN_jacobiGridQDetRep_le`,
  `Papers.«arxiv-2207.11915».PairwiseDistinctGridCoeffs`,
  `Papers.«arxiv-2207.11915».distinctGridCoeffs`,
  `Papers.«arxiv-2207.11915».algOpWidthWN_jacobiGridQDetRep_eq_of_distinct`: exact `algOpWidthWN`
  bounds and distinct-coefficient tightness.
- `Papers.«arxiv-2207.11915».lemma6_vp_boundary_collapse_counterexample`,
  `Papers.«arxiv-2207.11915».lemma6_7_nonpow2_doubling_counterexample`: boundary-collapse,
  perimeter-dependence, and non-power-of-two `doublingChain` rounding counterexamples.

## Source correspondence

- Subsection 3.3.4, Lemma 6 (`\label{l:nol+}`, lines 1192–1317 of
  `AleevaAleevV1.tex`): `jacobiOpsVp`, `jacobiOpsVPrev`,
  `jacobiOpsVEarlier`, `jacobiStageTotalOps`, `jacobiStageWidth`, `opsAtLevelSum_jacobiUExpr_one`,
  `jacobiStageTotalOps_one`, `jacobiStageTotalOps_le_one`, `opsAtLevelSum_jacobiStageVExprs`,
  `opsAtLevel_jacobiVExpr_vPrev_general`, `opsAtLevel_jacobiVExpr_earlier_general`,
  `algOpWidthWN_jacobiGridQDetRep_le`, `algOpWidthWN_jacobiGridQDetRep_eq_of_distinct`.
- Subsection 3.3.4, Lemma 7 (`\label{l:p23}`, lines 1321–1386) and Subsection 3.3.5, Remark 11
  (`\label{r:p3}`, lines 1821–1844): `lemma6_vp_boundary_collapse_counterexample`,
  `lemma6_7_nonpow2_doubling_counterexample`.
-/

public section

namespace Papers.arxiv_2207_11915

open scoped BigOperators

/-! ### Subsection 3.3.4 (Lemma 6): Idealized Stage Operation Counts -/

/-- Idealized number of operations executed at nesting level $l \in \{1, 2, 3, 4, 5\}$ within
stage $p \ge 1$ to compute $V_p = \{u_{kj}^p \mid k \in \{1,\dots,K\},\, j \in \{1,\dots,J\}\}$
where $m = KJ$ (neglecting boundary-zero level collapse for $p \ge 2$). -/
@[expose] def jacobiOpsVp (m l : ℕ) : ℕ :=
  if l = 1 then 4 * m
  else if l = 2 then 2 * m
  else if l ∈ ({3, 4, 5} : Finset ℕ) then m
  else 0

theorem jacobiOpsVp_def (m l : ℕ) :
    jacobiOpsVp m l =
      if l = 1 then 4 * m else if l = 2 then 2 * m
      else if l ∈ ({3, 4, 5} : Finset ℕ) then m else 0 := rfl

@[simp, grind =] theorem jacobiOpsVp_one (m : ℕ) : jacobiOpsVp m 1 = 4 * m := rfl
@[simp, grind =] theorem jacobiOpsVp_two (m : ℕ) : jacobiOpsVp m 2 = 2 * m := rfl
@[simp, grind =] theorem jacobiOpsVp_three (m : ℕ) : jacobiOpsVp m 3 = m := rfl
@[simp, grind =] theorem jacobiOpsVp_four (m : ℕ) : jacobiOpsVp m 4 = m := rfl
@[simp, grind =] theorem jacobiOpsVp_five (m : ℕ) : jacobiOpsVp m 5 = m := rfl

theorem jacobiOpsVp_of_mem_three_four_five (m l : ℕ)
    (hl : l ∈ ({3, 4, 5} : Finset ℕ)) : jacobiOpsVp m l = m := by
  fin_cases hl <;> rfl

@[simp]
theorem opsAtLevel_jacobiUExpr_zero (K J : ℕ) (P : FivePointGridCoeffs K J) (r : ℕ) (k j : ℤ) :
    opsAtLevel r (jacobiUExpr K J P 0 k j) = 0 := by
  by_cases h : 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J
  · rw [jacobiUExpr_zero_of_mem K J P h]; simp
  · rw [jacobiUExpr_of_not_mem K J P 0 k j h]; simp

private theorem opsAtLevelSum_eq {B : Type*} (r : ℕ) (exprs : List (QExpr B)) :
    opsAtLevelSum r exprs = (exprs.map (QExpr.opsAtLevel r)).sum := rfl

private theorem opsAtLevelSum_append {B : Type*} (r : ℕ) (xs ys : List (QExpr B)) :
    opsAtLevelSum r (xs ++ ys) = opsAtLevelSum r xs + opsAtLevelSum r ys := by
  change ((xs ++ ys).map (QExpr.opsAtLevel r)).sum = _
  rw [List.map_append, List.sum_append]; rfl

/-- Syntactic Stage-1 operation count bridge: summing `opsAtLevel l` over all $KJ$ Stage-1
expressions $u_{kj}^1 \in V_1$ yields `jacobiOpsVp (K * J) l` for every $l \in \{1, 2, 3, 4, 5\}$.
-/
theorem opsAtLevelSum_jacobiUExpr_one (K J : ℕ) (P : FivePointGridCoeffs K J)
    {l : ℕ} (hl : l ∈ Finset.Icc 1 5) :
    opsAtLevelSum l ((jacobiCellCells K J).map
      (fun p ↦ jacobiUExpr K J P 1 ((p.1.val : ℤ) + 1) ((p.2.val : ℤ) + 1))) =
      jacobiOpsVp (K * J) l := by
  have hconst : (jacobiCellCells K J).map (QExpr.opsAtLevel l ∘ fun p : Fin K × Fin J ↦
        jacobiUExpr K J P 1 ((p.1.val : ℤ) + 1) ((p.2.val : ℤ) + 1)) =
      List.replicate (K * J) (jacobiOpsVp 1 l) := by
    rw [← length_jacobiCellCells K J, List.map_eq_replicate_iff]; intro p _
    have hp : 1 ≤ (p.1.val : ℤ) + 1 ∧ (p.1.val : ℤ) + 1 ≤ K ∧
        1 ≤ (p.2.val : ℤ) + 1 ∧ (p.2.val : ℤ) + 1 ≤ J := by omega
    dsimp only [Function.comp_apply]
    rw [jacobiUExpr_succ_of_mem K J P 0 ((p.1.val : ℤ) + 1) ((p.2.val : ℤ) + 1) hp]
    fin_cases hl <;> simp [jacobiOpsVp]
  rw [opsAtLevelSum_eq, List.map_map, hconst, List.sum_replicate, smul_eq_mul]
  fin_cases hl <;> simp [jacobiOpsVp, mul_comm]

/-- Idealized number of operations at nesting level $l \in \{1, 2, 3, 4, 5\}$ within stage
$p \ge 2$ to begin computing $v^{p-1}$, where $m = KJ$ (exact for $4 \mid m$ and $2^s$,
undercounts carry-node rounding for odd $m$). -/
@[expose] def jacobiOpsVPrev (m l : ℕ) : ℕ :=
  if l ∈ ({1, 2, 3} : Finset ℕ) then m
  else if l = 4 then m / 2
  else if l = 5 then m / 4
  else 0

theorem jacobiOpsVPrev_def (m l : ℕ) :
    jacobiOpsVPrev m l =
      if l ∈ ({1, 2, 3} : Finset ℕ) then m
      else if l = 4 then m / 2 else if l = 5 then m / 4 else 0 := rfl

@[simp, grind =] theorem jacobiOpsVPrev_one (m : ℕ) : jacobiOpsVPrev m 1 = m := rfl
@[simp, grind =] theorem jacobiOpsVPrev_two (m : ℕ) : jacobiOpsVPrev m 2 = m := rfl
@[simp, grind =] theorem jacobiOpsVPrev_three (m : ℕ) : jacobiOpsVPrev m 3 = m := rfl
@[simp, grind =] theorem jacobiOpsVPrev_four (m : ℕ) : jacobiOpsVPrev m 4 = m / 2 := rfl
@[simp, grind =] theorem jacobiOpsVPrev_five (m : ℕ) : jacobiOpsVPrev m 5 = m / 4 := rfl

theorem jacobiOpsVPrev_of_mem_one_two_three (m l : ℕ)
    (hl : l ∈ ({1, 2, 3} : Finset ℕ)) : jacobiOpsVPrev m l = m := by
  fin_cases hl <;> rfl

theorem jacobiOpsVPrev_pos (m l : ℕ) (hm : 4 ≤ m) (hl : l ∈ Finset.Icc 1 5) :
    1 ≤ jacobiOpsVPrev m l := by
  fin_cases hl <;> simp [jacobiOpsVPrev] <;> omega

/-- Idealized number of operations at nesting level $l \in \{1, 2, 3, 4, 5\}$ within stage
$p \ge 3$ under the doubling scheme to continue computing $v^{p-t}$ for $t \ge 2$, where $m = KJ$:
$$\left\lfloor \frac{KJ}{2^{2+l} \times 32^{t-2}} \right\rfloor.$$ -/
@[expose] def jacobiOpsVEarlier (m t l : ℕ) : ℕ := m / (2 ^ (2 + l) * 32 ^ (t - 2))

theorem jacobiOpsVEarlier_def (m t l : ℕ) :
    jacobiOpsVEarlier m t l = m / (2 ^ (2 + l) * 32 ^ (t - 2)) := rfl

@[simp, grind =]
theorem jacobiOpsVEarlier_two (m l : ℕ) :
    jacobiOpsVEarlier m 2 l = m / 2 ^ (2 + l) := by simp [jacobiOpsVEarlier]

/-- In stage $p - t + 2 + q$, the idealized count at nesting level $l \in \{1, \dots, 5\}$ for
$v^{p-t}$ is $\lfloor m / (2^{2+l} \times 32^q) \rfloor$, and advancing to $q + 1$ divides by
$32 = 2^5$. -/
theorem jacobiOpsVEarlier_stage_offset (m q l : ℕ) :
    jacobiOpsVEarlier m (q + 2) l = m / (2 ^ (2 + l) * 32 ^ q) := by simp [jacobiOpsVEarlier]

theorem jacobiOpsVEarlier_step (m q l : ℕ) :
    jacobiOpsVEarlier m (q + 1 + 2) l = m / (2 ^ (2 + l) * 32 ^ q * 32) := by
  simp [jacobiOpsVEarlier, pow_succ, mul_assoc]

/-- Idealized operation count at nesting level $l \in \{1, 2, 3, 4, 5\}$ in stage $p \ge 3$ for
the first stopping expression $v^1$ ($t = p - 1$). -/
theorem jacobiOpsVEarlier_v1 (m p l : ℕ) (hp : 3 ≤ p) :
    jacobiOpsVEarlier m (p - 1) l = m / (2 ^ (2 + l) * 32 ^ (p - 3)) := by
  have hsub : p - 1 - 2 = p - 3 := by omega
  simp [jacobiOpsVEarlier, hsub]

/-- Identity $2^{2+5} \times 32^{p-3} = 2^{5p-8}$ for $p \ge 3$. -/
theorem pow_two_seven_mul_pow_thirtyTwo (p : ℕ) (hp : 3 ≤ p) :
    2 ^ (2 + 5) * 32 ^ (p - 3) = 2 ^ (5 * p - 8) := by
  have h32 : (32 : ℕ) = 2 ^ 5 := by norm_num
  rw [h32, ← pow_mul, ← pow_add]; congr 1; omega

theorem jacobiOpsVEarlier_v1_five (m p : ℕ) (hp : 3 ≤ p) :
    jacobiOpsVEarlier m (p - 1) 5 = m / 2 ^ (5 * p - 8) := by
  rw [jacobiOpsVEarlier_v1 m p 5 hp, pow_two_seven_mul_pow_thirtyTwo p hp]

/-- When $p \ge 3$ and $m \ge 2^{5p-8}$, every active earlier stopping term $v^{p-t}$
($2 \le t \le p - 1$) satisfies `1 ≤ jacobiOpsVEarlier m t l` for all $l \in \{1,\dots,5\}$. -/
theorem jacobiOpsVEarlier_pos (m p t l : ℕ) (hp : 3 ≤ p) (hm : 2 ^ (5 * p - 8) ≤ m)
    (ht2 : 2 ≤ t) (htp : t ≤ p - 1) (hl : l ∈ Finset.Icc 1 5) :
    1 ≤ jacobiOpsVEarlier m t l := by
  rw [jacobiOpsVEarlier, Nat.le_div_iff_mul_le (by positivity), one_mul]
  have hl5 : l ≤ 5 := (Finset.mem_Icc.mp hl).2
  calc 2 ^ (2 + l) * 32 ^ (t - 2) ≤ 2 ^ (2 + 5) * 32 ^ (p - 3) := Nat.mul_le_mul
        (Nat.pow_le_pow_right (by norm_num) (by omega))
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = 2 ^ (5 * p - 8) := pow_two_seven_mul_pow_thirtyTwo p hp
    _ ≤ m := hm

/-- Idealized total parallel operations at nesting level $l \in \{1, 2, 3, 4, 5\}$ in stage
$p \ge 2$ of $\mathcal{J}$ (combining $V_p$, $v^{p-1}$, and $v^{p-2}, \dots, v^1$). -/
@[expose] def jacobiStageTotalOps (m p l : ℕ) : ℕ :=
  jacobiOpsVp m l + jacobiOpsVPrev m l +
    ∑ i ∈ Finset.range (p - 2), m / (2 ^ (2 + l) * 32 ^ i)

theorem jacobiStageTotalOps_def (m p l : ℕ) :
    jacobiStageTotalOps m p l =
      jacobiOpsVp m l + jacobiOpsVPrev m l +
        ∑ i ∈ Finset.range (p - 2), m / (2 ^ (2 + l) * 32 ^ i) := rfl

/-- Idealized width of stage $p$ of the Jacobi grid algorithm $\mathcal{J}$ as a function of
$m = KJ$ and $p$: $5m + \sum_{i=0}^{p-3} \lfloor m / (8 \times 32^i) \rfloor$. -/
@[expose] def jacobiStageWidth (m p : ℕ) : ℕ :=
  5 * m + ∑ i ∈ Finset.range (p - 2), m / (8 * 32 ^ i)

theorem jacobiStageWidth_def (m p : ℕ) :
    jacobiStageWidth m p = 5 * m + ∑ i ∈ Finset.range (p - 2), m / (8 * 32 ^ i) := rfl

@[simp, grind =]
theorem jacobiStageTotalOps_one (m p : ℕ) :
    jacobiStageTotalOps m p 1 = jacobiStageWidth m p := by
  simp only [jacobiStageTotalOps, jacobiOpsVp_one, jacobiOpsVPrev_one, jacobiStageWidth]
  rw [show 4 * m + m = 5 * m by ring, show (2 : ℕ) ^ (2 + 1) = 8 by norm_num]

/-- Within any stage $p$, `jacobiStageTotalOps m p l` across $l \in \{1, 2, 3, 4, 5\}$ is
maximized at $l = 1$. -/
theorem jacobiStageTotalOps_le_one (m p l : ℕ) (hl : l ∈ Finset.Icc 1 5) :
    jacobiStageTotalOps m p l ≤ jacobiStageTotalOps m p 1 := by
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  refine Nat.add_le_add (by fin_cases hl <;> simp [jacobiOpsVp, jacobiOpsVPrev] <;> omega)
    (Finset.sum_le_sum fun i _ => Nat.div_le_div_left
      (Nat.mul_le_mul_right (32 ^ i) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      (by positivity))

/-! ### Exact Syntactic Stage-$p$ Operation Counts on `jacobiGridQDetRep` -/

/-- List of Stage-$p$ iterate expressions $\{u_{kj}^p \mid (k, j) \in [1..K] \times [1..J]\}$ in
row-major cell order. -/
def jacobiStageVExprs (K J : ℕ) (P : FivePointGridCoeffs K J) (p : ℕ) :
    List (QExpr (Fin K × Fin J)) :=
  (jacobiCellCells K J).map
    (fun q ↦ jacobiUExpr K J P p ((q.1.val : ℤ) + 1) ((q.2.val : ℤ) + 1))

theorem jacobiStageVExprs_def (K J : ℕ) (P : FivePointGridCoeffs K J) (p : ℕ) :
    jacobiStageVExprs K J P p = (jacobiCellCells K J).map
      (fun q ↦ jacobiUExpr K J P p ((q.1.val : ℤ) + 1) ((q.2.val : ℤ) + 1)) := by
  rw [jacobiStageVExprs]

/-- Exact syntactic operation count at stage nesting level $l \in \{1,\dots,5\}$ across $V_p$ on
a $K \times J$ grid: matches `jacobiOpsVp (K * J) l` at $p = 1$, collapses $2K + 2J$ boundary
multiplications ($l = 1$) and two corner additions ($l = 2$) for $p \ge 2, KJ \ge 2$, and vanishes
for $p \ge 2, KJ \le 1$. -/
def jacobiExactOpsVp (K J p l : ℕ) : ℕ :=
  if p = 1 then jacobiOpsVp (K * J) l
  else if 2 ≤ p ∧ 2 ≤ K * J then
    if l = 1 then 4 * K * J - (2 * K + 2 * J)
    else if l = 2 then 2 * K * J - 2
    else if l ∈ ({3, 4, 5} : Finset ℕ) then K * J else 0
  else 0

theorem jacobiExactOpsVp_def (K J p l : ℕ) :
    jacobiExactOpsVp K J p l =
      if p = 1 then jacobiOpsVp (K * J) l
      else if 2 ≤ p ∧ 2 ≤ K * J then
        if l = 1 then 4 * K * J - (2 * K + 2 * J) else if l = 2 then 2 * K * J - 2
        else if l ∈ ({3, 4, 5} : Finset ℕ) then K * J else 0
      else 0 := by rw [jacobiExactOpsVp]

/-- Exact syntactic operation count at stage nesting level $l \in \{1,\dots,5\}$ within stage
$p \ge 2$ for the newly started stopping expression $v^{p-1}$ on a grid of size $m = KJ$
($m, m, m, \lfloor m/2 \rfloor, \lfloor (m + 1)/4 \rfloor$). -/
def jacobiExactOuterOpsVPrev (m l : ℕ) : ℕ :=
  if l ∈ ({1, 2, 3} : Finset ℕ) then m
  else if l = 4 then m / 2 else if l = 5 then (m + 1) / 4 else 0

theorem jacobiExactOuterOpsVPrev_def (m l : ℕ) :
    jacobiExactOuterOpsVPrev m l =
      if l ∈ ({1, 2, 3} : Finset ℕ) then m
      else if l = 4 then m / 2 else if l = 5 then (m + 1) / 4 else 0 := by
  rw [jacobiExactOuterOpsVPrev]

/-- Exact syntactic operation count at stage nesting level $l \in \{1,\dots,5\}$ within stage
$p \ge 3$ for the earlier stopping expression $v^{p-t}$ ($2 \le t \le p - 1$) under balanced
`doublingChain`: $\lfloor (m + 2^{5t+l-9} - 1) / 2^{5t+l-8} \rfloor$. -/
def jacobiExactOuterOpsVEarlier (m t l : ℕ) : ℕ :=
  if 2 ≤ t ∧ 1 ≤ l ∧ l ≤ 5 then
    (m + 2 ^ (5 * t + l - 9) - 1) / 2 ^ (5 * t + l - 8)
  else 0

theorem jacobiExactOuterOpsVEarlier_def (m t l : ℕ) :
    jacobiExactOuterOpsVEarlier m t l =
      if 2 ≤ t ∧ 1 ≤ l ∧ l ≤ 5 then
        (m + 2 ^ (5 * t + l - 9) - 1) / 2 ^ (5 * t + l - 8) else 0 := by
  rw [jacobiExactOuterOpsVEarlier]

/-- Exact total parallel operation count at global level $5(p - 1) + l$ ($p \ge 1$,
$l \in \{1,\dots,5\}$) of `jacobiGridQDetRep K J P ε`. -/
def jacobiExactStageTotalOps (K J p l : ℕ) : ℕ :=
  jacobiExactOpsVp K J p l +
    (if 2 ≤ p then jacobiExactOuterOpsVPrev (K * J) l else 0) +
    (if 3 ≤ p then ∑ t ∈ Finset.Icc 2 (p - 1), jacobiExactOuterOpsVEarlier (K * J) t l else 0)

theorem jacobiExactStageTotalOps_def (K J p l : ℕ) :
    jacobiExactStageTotalOps K J p l =
      jacobiExactOpsVp K J p l + (if 2 ≤ p then jacobiExactOuterOpsVPrev (K * J) l else 0) +
        (if 3 ≤ p then ∑ t ∈ Finset.Icc 2 (p - 1),
          jacobiExactOuterOpsVEarlier (K * J) t l else 0) := by
  rw [jacobiExactStageTotalOps]

private theorem add_pow_div_pow_antitone (m q : ℕ) (hq : 1 ≤ q) :
    (m + 2 ^ q - 1) / 2 ^ (q + 1) ≤ (m + 2 ^ (q - 1) - 1) / 2 ^ q := by
  have hp : 1 ≤ 2 ^ (q - 1) := Nat.one_le_pow _ 2 (by decide)
  have h2q : 2 ^ q = 2 * 2 ^ (q - 1) := by rw [← pow_succ']; congr 1; omega
  rw [show 2 ^ (q + 1) = 2 * 2 ^ q from pow_succ' 2 q, ← Nat.div_div_eq_div_mul]
  exact Nat.div_le_div_right (by rw [h2q]; omega)

private theorem add_pow_div_pow_le_add (m q d : ℕ) (hq : 1 ≤ q) :
    (m + 2 ^ (q + d - 1) - 1) / 2 ^ (q + d) ≤ (m + 2 ^ (q - 1) - 1) / 2 ^ q := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [show q + (d + 1) - 1 = q + d by omega, show q + (d + 1) = (q + d) + 1 by omega]
      exact le_trans (add_pow_div_pow_antitone m (q + d) (by omega)) ih

/-- For every nonempty grid with $KJ \ge 2$ and every stage $p \ge 1$, the exact Stage-$p$
operation count at level $l \in \{1,\dots,5\}$ is maximized at $l = 1$. -/
theorem jacobiExactStageTotalOps_le_one {K J : ℕ} (hK : 1 ≤ K) (hJ : 1 ≤ J) (hKJ : 2 ≤ K * J)
    (p l : ℕ) (hl : l ∈ Finset.Icc 1 5) :
    jacobiExactStageTotalOps K J p l ≤ jacobiExactStageTotalOps K J p 1 := by
  have hl_b : 1 ≤ l ∧ l ≤ 5 := Finset.mem_Icc.mp hl
  rw [jacobiExactStageTotalOps_def, jacobiExactStageTotalOps_def]
  have hsum : (if 3 ≤ p then ∑ t ∈ Finset.Icc 2 (p - 1),
        jacobiExactOuterOpsVEarlier (K * J) t l else 0) ≤
      (if 3 ≤ p then ∑ t ∈ Finset.Icc 2 (p - 1),
        jacobiExactOuterOpsVEarlier (K * J) t 1 else 0) := by
    split_ifs
    · refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
      simp only [jacobiExactOuterOpsVEarlier_def, ht2, hl_b.1, hl_b.2, le_rfl,
        Nat.reduceLeDiff, and_self, ↓reduceIte]
      rw [show 5 * t + l - 9 = 5 * t - 7 + (l - 1) - 1 by omega,
        show 5 * t + l - 8 = 5 * t - 7 + (l - 1) by omega,
        show 5 * t + 1 - 9 = 5 * t - 7 - 1 by omega, show 5 * t + 1 - 8 = 5 * t - 7 by omega]
      exact add_pow_div_pow_le_add (K * J) (5 * t - 7) (l - 1) (by omega)
    · exact le_rfl
  have hhead : jacobiExactOpsVp K J p l +
        (if 2 ≤ p then jacobiExactOuterOpsVPrev (K * J) l else 0) ≤
      jacobiExactOpsVp K J p 1 +
        (if 2 ≤ p then jacobiExactOuterOpsVPrev (K * J) 1 else 0) := by
    have hKK : K + J ≤ K * J + 1 := by nlinarith
    rcases lt_trichotomy p 1 with hp0 | rfl | hp2
    · simp only [jacobiExactOpsVp_def, show p ≠ 1 by omega, ↓reduceIte,
        show ¬ 2 ≤ p by omega, false_and]; omega
    · simp only [jacobiExactOpsVp_def, ↓reduceIte, Nat.not_le.mpr (by decide : 1 < 2)]
      fin_cases hl <;> simp [jacobiOpsVp] <;> omega
    · simp only [jacobiExactOpsVp_def, jacobiExactOuterOpsVPrev_def, show p ≠ 1 by omega,
        ↓reduceIte, show 2 ≤ p by omega, hKJ, and_self]
      rw [show 4 * K * J = 4 * (K * J) by ring, show 2 * K * J = 2 * (K * J) by ring]
      set m := K * J; fin_cases hl <;> simp <;> omega
  exact Nat.add_le_add hhead hsum

/-! ### Exact Syntactic Stage-$p$ Operation-Count Bridges -/

private def inGrid (K J : ℕ) (k j : ℤ) : Prop := 1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J

private instance (K J : ℕ) (k j : ℤ) : Decidable (inGrid K J k j) :=
  inferInstanceAs (Decidable (1 ≤ k ∧ k ≤ K ∧ 1 ≤ j ∧ j ≤ J))

private theorem inGrid_cell {K J : ℕ} (q : Fin K × Fin J) :
    inGrid K J ((q.1.val : ℤ) + 1) ((q.2.val : ℤ) + 1) := by dsimp [inGrid]; omega

@[simp] private theorem opSubexprsAtLevel_jacobiUExpr_zero {K J : ℕ}
    (P : FivePointGridCoeffs K J) (r : ℕ) (k j : ℤ) :
    opSubexprsAtLevel r (jacobiUExpr K J P 0 k j) = [] := by
  by_cases h : inGrid K J k j
  · rw [jacobiUExpr_zero_of_mem K J P h]; rfl
  · rw [jacobiUExpr_of_not_mem K J P 0 k j h]; rfl

private theorem nestingLevel_jacobiMulTerm {K J : ℕ} (P : FivePointGridCoeffs K J)
    {m : ℕ} (hm : 1 ≤ m) (hKJ : 2 ≤ K * J) (c : ℝ) (x y : ℤ) :
    nestingLevel (.binary .mul (.const c) (jacobiUExpr K J P m x y)) =
      if inGrid K J x y then 5 * m + 1 else 1 := by
  by_cases h : inGrid K J x y
  · simp [h, nestingLevel_jacobiUExpr_of_mem P hKJ hm h]
  · simp [h, jacobiUExpr_of_not_mem K J P m x y h]

private theorem nestingLevel_jacobiPairTerm {K J : ℕ} (P : FivePointGridCoeffs K J)
    {m : ℕ} (hm : 1 ≤ m) (hKJ : 2 ≤ K * J) (c₁ c₂ : ℝ) (x₁ y₁ x₂ y₂ : ℤ) :
    nestingLevel (.binary .add (.binary .mul (.const c₁) (jacobiUExpr K J P m x₁ y₁))
        (.binary .mul (.const c₂) (jacobiUExpr K J P m x₂ y₂))) =
      if inGrid K J x₁ y₁ ∨ inGrid K J x₂ y₂ then 5 * m + 2 else 2 := by
  simp only [nestingLevel_binary, nestingLevel_jacobiMulTerm P hm hKJ]
  by_cases h1 : inGrid K J x₁ y₁ <;> by_cases h2 : inGrid K J x₂ y₂ <;>
    simp only [h1, h2, ↓reduceIte, or_self, or_true, true_or] <;> omega

private theorem opSubexprsAtLevel_mulTerm_of_ge {K J : ℕ} (P : FivePointGridCoeffs K J)
    {m l : ℕ} (hm : 1 ≤ m) (hl : l ∈ Finset.Icc 1 5) (hKJ : 2 ≤ K * J) (c : ℝ) (x y : ℤ) :
    opSubexprsAtLevel (5 * m + l) (.binary .mul (.const c) (jacobiUExpr K J P m x y)) =
      if l = 1 ∧ inGrid K J x y then
        [.binary .mul (.const c) (jacobiUExpr K J P m x y)]
      else [] := by
  have hl_b : 1 ≤ l ∧ l ≤ 5 := Finset.mem_Icc.mp hl
  by_cases hg : inGrid K J x y
  · have hnl := nestingLevel_jacobiUExpr_of_mem P hKJ hm hg
    have hu : opSubexprsAtLevel (5 * m + l) (jacobiUExpr K J P m x y) = [] :=
      opSubexprsAtLevel_eq_nil_of_gt (by omega)
    simp only [opSubexprsAtLevel_binary, opSubexprsAtLevel_const, List.nil_append, hu,
      nestingLevel_const, hnl, zero_max]
    by_cases hl1 : l = 1 <;> simp [hl1, hg]
  · rw [jacobiUExpr_of_not_mem K J P m x y hg]
    have hgt : nestingLevel (.binary .mul (.const c) (.const 0 : QExpr (Fin K × Fin J))) <
        5 * m + l := by simp; omega
    rw [opSubexprsAtLevel_eq_nil_of_gt hgt]; simp [hg]

private theorem opSubexprsAtLevel_pairTerm_of_ge {K J : ℕ} (P : FivePointGridCoeffs K J)
    {m l : ℕ} (hm : 1 ≤ m) (hl : l ∈ Finset.Icc 1 5) (hKJ : 2 ≤ K * J)
    (c₁ c₂ : ℝ) (x₁ y₁ x₂ y₂ : ℤ) :
    let t₁ := QExpr.binary .mul (.const c₁) (jacobiUExpr K J P m x₁ y₁)
    let t₂ := QExpr.binary .mul (.const c₂) (jacobiUExpr K J P m x₂ y₂)
    opSubexprsAtLevel (5 * m + l) (.binary .add t₁ t₂) =
      if l = 1 then opSubexprsAtLevel (5 * m + 1) t₁ ++ opSubexprsAtLevel (5 * m + 1) t₂
      else if l = 2 ∧ (inGrid K J x₁ y₁ ∨ inGrid K J x₂ y₂) then [.binary .add t₁ t₂]
      else [] := by
  intro t₁ t₂; have hl_b : 1 ≤ l ∧ l ≤ 5 := Finset.mem_Icc.mp hl
  have hnl := nestingLevel_jacobiPairTerm P hm hKJ c₁ c₂ x₁ y₁ x₂ y₂
  change nestingLevel (.binary .add t₁ t₂) = _ at hnl
  by_cases hor : inGrid K J x₁ y₁ ∨ inGrid K J x₂ y₂
  · have hmax : max (nestingLevel t₁) (nestingLevel t₂) + 1 = 5 * m + 2 := by
      simp only [nestingLevel_binary] at hnl; simp only [hor, ↓reduceIte] at hnl; exact hnl
    by_cases hl1 : l = 1
    · subst hl1; simp only [opSubexprsAtLevel_binary, hmax, ↓reduceIte,
        show 5 * m + 1 ≠ 5 * m + 2 by omega, List.append_nil]
    · by_cases hl2 : l = 2
      · subst hl2; have hmt := opSubexprsAtLevel_mulTerm_of_ge P hm hl hKJ
        rw [opSubexprsAtLevel_binary, hmax]; dsimp only [t₁, t₂]; simp [hmt, hor]
      · rw [opSubexprsAtLevel_eq_nil_of_gt (by simp only [nestingLevel_binary]; omega)]
        simp [hl1, hl2]
  · have hnot := not_or.mp hor
    have hgt : nestingLevel (.binary .add t₁ t₂) < 5 * m + l := by
      simp only [hor, ↓reduceIte] at hnl; omega
    rw [opSubexprsAtLevel_eq_nil_of_gt hgt]
    by_cases hl1 : l = 1
    · subst hl1; simp [t₁, t₂, opSubexprsAtLevel_mulTerm_of_ge P hm hl hKJ, hnot.1, hnot.2]
    · simp [hl1, hor]

private theorem opSubexprsAtLevel_jacobiUExpr_stage {K J : ℕ} (P : FivePointGridCoeffs K J)
    (hKJ : 2 ≤ K * J) {p l : ℕ} (hp : 1 ≤ p) (hl : l ∈ Finset.Icc 1 5) {k j : ℤ}
    (hg : inGrid K J k j) :
    let m := p - 1
    let t₁ := QExpr.binary .mul (.const (P.a k j)) (jacobiUExpr K J P m (k - 1) j)
    let t₂ := QExpr.binary .mul (.const (P.b k j)) (jacobiUExpr K J P m k (j - 1))
    let t₃ := QExpr.binary .mul (.const (P.c k j)) (jacobiUExpr K J P m (k + 1) j)
    let t₄ := QExpr.binary .mul (.const (P.d k j)) (jacobiUExpr K J P m k (j + 1))
    let s₁₂ := QExpr.binary .add t₁ t₂
    let s₃₄ := QExpr.binary .add t₃ t₄
    let sum4 := QExpr.binary .add s₁₂ s₃₄
    let num := QExpr.binary .add sum4 (.const (P.f k j))
    opSubexprsAtLevel (5 * (p - 1) + l) (jacobiUExpr K J P p k j) =
      if l = 1 then
        (if p = 1 ∨ inGrid K J (k - 1) j then [t₁] else []) ++
          (if p = 1 ∨ inGrid K J k (j - 1) then [t₂] else []) ++
          (if p = 1 ∨ inGrid K J (k + 1) j then [t₃] else []) ++
          (if p = 1 ∨ inGrid K J k (j + 1) then [t₄] else [])
      else if l = 2 then
        (if p = 1 ∨ inGrid K J (k - 1) j ∨ inGrid K J k (j - 1) then [s₁₂] else []) ++
          (if p = 1 ∨ inGrid K J (k + 1) j ∨ inGrid K J k (j + 1) then [s₃₄] else [])
      else if l = 3 then [sum4]
      else if l = 4 then [num]
      else [.binary .div num (.const (P.e k j))] := by
  intro m t₁ t₂ t₃ t₄ s₁₂ s₃₄ sum4 num
  have hl_b : 1 ≤ l ∧ l ≤ 5 := Finset.mem_Icc.mp hl
  rcases Nat.eq_or_lt_of_le hp with rfl | hp2
  · change opSubexprsAtLevel (5 * 0 + l) (jacobiUExpr K J P 1 k j) = _
    rw [jacobiUExpr_succ_of_mem K J P 0 k j hg, Nat.mul_zero, Nat.zero_add]
    dsimp only [t₁, t₂, t₃, t₄, s₁₂, s₃₄, sum4, num, m]; simp only [Nat.sub_self]
    fin_cases hl <;> simp [nestingLevel_jacobiUExpr_zero,
      opSubexprsAtLevel_binary, opSubexprsAtLevel_const]
  · have hm : 1 ≤ m := by omega
    rw [show p = m + 1 by omega, jacobiUExpr_succ_of_mem K J P m k j hg,
      show 5 * (m + 1 - 1) + l = 5 * m + l by omega]
    dsimp only
    have hmax4 : max (nestingLevel s₁₂) (nestingLevel s₃₄) + 1 = 5 * m + 3 := by
      have hnb := exists_interior_neighbor_of_two_le hKJ hg
      change (inGrid K J (k - 1) j ∨ inGrid K J k (j - 1) ∨
        inGrid K J (k + 1) j ∨ inGrid K J k (j + 1)) at hnb
      dsimp only [s₁₂, s₃₄, t₁, t₂, t₃, t₄]; simp only [nestingLevel_jacobiPairTerm P hm hKJ]
      rcases hnb with h | h | h | h <;> simp only [h, true_or, or_true, ↓reduceIte] <;>
        split_ifs <;> omega
    have hnlsum4 : nestingLevel sum4 = 5 * m + 3 := by simp [sum4, hmax4]
    have hnlnum : nestingLevel num = 5 * m + 4 := by simp [num, hnlsum4]
    have hm0 : m ≠ 0 := by omega
    have hdiv_eq : opSubexprsAtLevel (5 * m + l) (.binary .div num (.const (P.e k j))) =
        opSubexprsAtLevel (5 * m + l) num ++
          (if l = 5 then [.binary .div num (.const (P.e k j))] else []) := by
      simp only [opSubexprsAtLevel_binary, opSubexprsAtLevel_const, List.append_nil, hnlnum,
        nestingLevel_const, max_zero, show (5 * m + l = 5 * m + 4 + 1) ↔ l = 5 by omega]
    have hnum_eq : opSubexprsAtLevel (5 * m + l) num =
        opSubexprsAtLevel (5 * m + l) sum4 ++ (if l = 4 then [num] else []) := by
      dsimp only [num]; simp only [opSubexprsAtLevel_binary, opSubexprsAtLevel_const,
        List.append_nil, hnlsum4, nestingLevel_const, max_zero,
        show (5 * m + l = 5 * m + 3 + 1) ↔ l = 4 by omega]
    have hsum4_eq : opSubexprsAtLevel (5 * m + l) sum4 = opSubexprsAtLevel (5 * m + l) s₁₂ ++
        opSubexprsAtLevel (5 * m + l) s₃₄ ++ (if l = 3 then [sum4] else []) := by
      dsimp only [sum4]; simp only [opSubexprsAtLevel_binary, hmax4,
        show (5 * m + l = 5 * m + 3) ↔ l = 3 by omega]
    change opSubexprsAtLevel (5 * m + l) (.binary .div num (.const (P.e k j))) = _
    rw [hdiv_eq, hnum_eq, hsum4_eq]
    have hs_ge3 (l' : ℕ) (hl' : l' ∈ Finset.Icc 3 5) :
        opSubexprsAtLevel (5 * m + l') s₁₂ = [] ∧ opSubexprsAtLevel (5 * m + l') s₃₄ = [] := by
      have hlb := Finset.mem_Icc.mp hl'; dsimp only [s₁₂, s₃₄, t₁, t₂, t₃, t₄]
      constructor <;> rw [opSubexprsAtLevel_pairTerm_of_ge P hm
          (Finset.mem_Icc.mpr ⟨by omega, hlb.2⟩) hKJ] <;>
        simp [show l' ≠ 1 by omega, show l' ≠ 2 by omega]
    fin_cases hl
    · rw [opSubexprsAtLevel_pairTerm_of_ge P hm (l := 1) (by decide) hKJ,
        opSubexprsAtLevel_pairTerm_of_ge P hm (l := 1) (by decide) hKJ]
      simp [opSubexprsAtLevel_mulTerm_of_ge P hm (l := 1) (by decide) hKJ, hm0, t₁, t₂, t₃, t₄]
    · rw [opSubexprsAtLevel_pairTerm_of_ge P hm (l := 2) (by decide) hKJ,
        opSubexprsAtLevel_pairTerm_of_ge P hm (l := 2) (by decide) hKJ]
      simp [hm0, s₁₂, s₃₄, t₁, t₂, t₃, t₄]
    · obtain ⟨hs1, hs2⟩ := hs_ge3 3 (by decide); rw [hs1, hs2]; simp
    · obtain ⟨hs1, hs2⟩ := hs_ge3 4 (by decide); rw [hs1, hs2]; simp
    · obtain ⟨hs1, hs2⟩ := hs_ge3 5 (by decide); rw [hs1, hs2]; simp

private theorem sum_map_jacobiCellCells {K J : ℕ} (f : Fin K × Fin J → ℕ) :
    ((jacobiCellCells K J).map f).sum = ∑ k : Fin K, ∑ j : Fin J, f (k, j) := by
  have hu : (jacobiCellCells K J).toFinset = Finset.univ := by ext p; simp
  rw [← List.sum_toFinset _ (nodup_jacobiCellCells K J), hu, Fintype.sum_prod_type]

private theorem sum_fin_one_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ i : Fin N, (if 1 ≤ i.val then (1 : ℕ) else 0) = N - 1 :=
  by obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN; rw [Fin.sum_univ_succ]; simp

private theorem sum_fin_add_one_lt (N : ℕ) (hN : 1 ≤ N) :
    ∑ i : Fin N, (if i.val + 1 < N then (1 : ℕ) else 0) = N - 1 :=
  by obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hN; rw [Fin.sum_univ_castSucc]; simp

/-- Exact Stage-$p$ syntactic operation-count bridge for $V_p$: for all $1 \le K$, $1 \le J$,
$2 \le KJ$, $1 \le p$, and $l \in \{1,\dots,5\}$, summing `opsAtLevel (5 * (p - 1) + l)` over
`jacobiStageVExprs K J P p` equals `jacobiExactOpsVp K J p l`. -/
theorem opsAtLevelSum_jacobiStageVExprs {K J : ℕ} (P : FivePointGridCoeffs K J)
    (hK : 1 ≤ K) (hJ : 1 ≤ J) (hKJ : 2 ≤ K * J) {p l : ℕ} (hp : 1 ≤ p)
    (hl : l ∈ Finset.Icc 1 5) :
    opsAtLevelSum (5 * (p - 1) + l) (jacobiStageVExprs K J P p) = jacobiExactOpsVp K J p l := by
  rcases Nat.eq_or_lt_of_le hp with rfl | hp2
  · rw [jacobiStageVExprs, jacobiExactOpsVp, Nat.sub_self, mul_zero, zero_add]
    simpa using opsAtLevelSum_jacobiUExpr_one K J P hl
  · obtain ⟨hp1, hpeq⟩ : p ≠ 1 ∧ (2 ≤ p ∧ 2 ≤ K * J) := ⟨by omega, hp2, hKJ⟩
    rw [opsAtLevelSum_eq, jacobiStageVExprs, List.map_map]
    change ((jacobiCellCells K J).map (fun q ↦ opsAtLevel (5 * (p - 1) + l)
      (jacobiUExpr K J P p ((q.1.val : ℤ) + 1) ((q.2.val : ℤ) + 1)))).sum = _
    simp_rw [← length_opSubexprsAtLevel]
    have hcell : ∀ q : Fin K × Fin J,
        (opSubexprsAtLevel (5 * (p - 1) + l)
          (jacobiUExpr K J P p ((q.1.val : ℤ) + 1) ((q.2.val : ℤ) + 1))).length =
          if l = 1 then
            (if 1 ≤ q.1.val then 1 else 0) + (if 1 ≤ q.2.val then 1 else 0) +
              (if q.1.val + 1 < K then 1 else 0) + (if q.2.val + 1 < J then 1 else 0)
          else if l = 2 then
            (if q.1.val = 0 ∧ q.2.val = 0 then 0 else 1) +
              (if q.1.val + 1 = K ∧ q.2.val + 1 = J then 0 else 1)
          else 1 := fun q ↦ by
      rw [opSubexprsAtLevel_jacobiUExpr_stage P hKJ hp hl (inGrid_cell q)]
      have h1 : inGrid K J (q.1.val : ℤ) ((q.2.val : ℤ) + 1) ↔ 1 ≤ q.1.val := by
        dsimp [inGrid]; omega
      have h2 : inGrid K J ((q.1.val : ℤ) + 1) (q.2.val : ℤ) ↔ 1 ≤ q.2.val := by
        dsimp [inGrid]; omega
      have h3 : inGrid K J (((q.1.val : ℤ) + 1) + 1) ((q.2.val : ℤ) + 1) ↔ q.1.val + 1 < K := by
        dsimp [inGrid]; omega
      have h4 : inGrid K J ((q.1.val : ℤ) + 1) (((q.2.val : ℤ) + 1) + 1) ↔ q.2.val + 1 < J := by
        dsimp [inGrid]; omega
      have hlen1 : ∀ (c : Prop) [Decidable c] (x : QExpr (Fin K × Fin J)),
          (if c then [x] else []).length = if c then 1 else 0 := fun c _ _ ↦ by split_ifs <;> rfl
      have hlen2 : ∀ (c₁ c₂ : Prop) [Decidable c₁] [Decidable c₂] (x : QExpr (Fin K × Fin J)),
          (if c₁ ∨ c₂ then [x] else []).length = if ¬c₁ ∧ ¬c₂ then 0 else 1 :=
        fun c₁ c₂ _ _ _ ↦ by by_cases c₁ <;> by_cases c₂ <;> simp [*]
      fin_cases hl
      · simp only [↓reduceIte, hp1, false_or, add_sub_cancel_right, List.length_append, hlen1,
          h1, h2, h3, h4]
      · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, List.length_append,
          hp1, false_or, add_sub_cancel_right, hlen2, h1, h2, h3, h4]
        split_ifs <;> omega
      all_goals simp
    simp_rw [hcell, sum_map_jacobiCellCells]
    rw [jacobiExactOpsVp_def]; simp only [hp1, ↓reduceIte, hpeq, and_self]
    fin_cases hl
    · simp only [↓reduceIte]; simp_rw [Finset.sum_add_distrib]
      have hsk (Q : Fin K → Prop) [DecidablePred Q]
          (hQ : (∑ k : Fin K, if Q k then (1 : ℕ) else 0) = K - 1) :
          (∑ k : Fin K, ∑ _j : Fin J, if Q k then (1 : ℕ) else 0) = (K - 1) * J := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          ← Finset.mul_sum, hQ, mul_comm]
      have hsj (Q : Fin J → Prop) [DecidablePred Q]
          (hQ : (∑ j : Fin J, if Q j then (1 : ℕ) else 0) = J - 1) :
          (∑ _k : Fin K, ∑ j : Fin J, if Q j then (1 : ℕ) else 0) = K * (J - 1) := by
        simp only [hQ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [hsk _ (sum_fin_one_le K hK), hsj _ (sum_fin_one_le J hJ),
        hsk _ (sum_fin_add_one_lt K hK), hsj _ (sum_fin_add_one_lt J hJ)]
      obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le' hK
      obtain ⟨J', rfl⟩ := Nat.exists_eq_add_of_le' hJ; simp only [Nat.add_sub_cancel]
      rw [show 4 * (K' + 1) * (J' + 1) = 2 * (K' * (J' + 1)) +
        2 * ((K' + 1) * J') + (2 * (K' + 1) + 2 * (J' + 1)) by ring]; omega
    · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_add_distrib]
      have hdrop (k₀ : Fin K) (j₀ : Fin J) :
          (∑ k : Fin K, ∑ j : Fin J, if k = k₀ ∧ j = j₀ then (0 : ℕ) else 1) = K * J - 1 := by
        rw [← Fintype.sum_prod_type (f := fun q : Fin K × Fin J ↦
          if q.1 = k₀ ∧ q.2 = j₀ then (0 : ℕ) else 1)]
        simp_rw [show ∀ q : Fin K × Fin J, (q.1 = k₀ ∧ q.2 = j₀) ↔ q = (k₀, j₀) from
          fun ⟨_, _⟩ ↦ by simp]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
          mul_one, show (Finset.univ.filter fun q : Fin K × Fin J ↦ ¬ q = (k₀, j₀)) =
            Finset.univ.erase (k₀, j₀) by ext q; simp,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have he1 := hdrop ⟨0, hK⟩ ⟨0, hJ⟩; simp only [Fin.ext_iff] at he1
      have he2 := hdrop ⟨K - 1, by omega⟩ ⟨J - 1, by omega⟩
      simp only [Fin.ext_iff, show ∀ k : Fin K, k.val = K - 1 ↔ k.val + 1 = K by omega,
        show ∀ j : Fin J, j.val = J - 1 ↔ j.val + 1 = J by omega] at he2
      rw [he1, he2, show 2 * K * J = 2 * (K * J) by ring]; omega
    all_goals simp [Finset.sum_const, smul_eq_mul]

private def jacobiVCellExpr (K J : ℕ) (P : FivePointGridCoeffs K J) (ε : ℝ) (n : ℕ)
    (p : Fin K × Fin J) : QExpr (Fin K × Fin J) :=
  let k : ℤ := (p.1.val : ℤ) + 1; let j : ℤ := (p.2.val : ℤ) + 1
  .binary .lt (.unary .abs (.binary .sub (jacobiUExpr K J P n k j)
    (jacobiUExpr K J P (n - 1) k j))) (.const ε)

private theorem jacobiVExpr_eq_doublingChain_cell (K J : ℕ) (P : FivePointGridCoeffs K J)
    (ε : ℝ) (n : ℕ) :
    jacobiVExpr K J P ε n =
      doublingChain .and (.boolConst true)
        ((jacobiCellCells K J).map (jacobiVCellExpr K J P ε n)) := rfl

private theorem jacobiVCellExpr_list_ne_nil {K J : ℕ} (P : FivePointGridCoeffs K J)
    (ε : ℝ) (n : ℕ) (hKJ : 2 ≤ K * J) :
    ((jacobiCellCells K J).map (jacobiVCellExpr K J P ε n)) ≠ [] := by
  intro hnil; have hlen := congrArg List.length hnil
  rw [List.length_map, length_jacobiCellCells, List.length_nil] at hlen; omega

private theorem nestingLevel_jacobiVCellExpr {K J : ℕ} (P : FivePointGridCoeffs K J)
    (ε : ℝ) (hKJ : 2 ≤ K * J) {n : ℕ} (hn : 1 ≤ n) (p : Fin K × Fin J) :
    nestingLevel (jacobiVCellExpr K J P ε n p) = 5 * n + 3 := by
  have hu_curr := nestingLevel_jacobiUExpr_of_mem P hKJ hn (inGrid_cell p)
  have hu_prev :=
    nestingLevel_jacobiUExpr_le K J P (n - 1) ((p.1.val : ℤ) + 1) ((p.2.val : ℤ) + 1)
  rw [jacobiVCellExpr]; simp only [nestingLevel_binary, nestingLevel_unary, nestingLevel_const,
    hu_curr]; omega

private theorem opSubexprsAtLevel_jacobiVCellExpr_of_le {K J : ℕ} (P : FivePointGridCoeffs K J)
    (ε : ℝ) (hKJ : 2 ≤ K * J) {n l : ℕ} (hn : 1 ≤ n) (hl : l ∈ ({1, 2, 3} : Finset ℕ))
    (q : Fin K × Fin J) :
    let k : ℤ := (q.1.val : ℤ) + 1; let j : ℤ := (q.2.val : ℤ) + 1
    let subNode := QExpr.binary .sub (jacobiUExpr K J P n k j) (jacobiUExpr K J P (n - 1) k j)
    opSubexprsAtLevel (5 * n + l) (jacobiVCellExpr K J P ε n q) =
      if l = 1 then [subNode] else if l = 2 then [.unary .abs subNode]
      else [jacobiVCellExpr K J P ε n q] := by
  intro k j subNode
  have hl_b : 1 ≤ l ∧ l ≤ 3 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hl; omega
  have hu_curr := nestingLevel_jacobiUExpr_of_mem P hKJ hn (inGrid_cell q)
  have hu_prev := nestingLevel_jacobiUExpr_le K J P (n - 1) k j
  have ho_curr : opSubexprsAtLevel (5 * n + l) (jacobiUExpr K J P n k j) = [] :=
    opSubexprsAtLevel_eq_nil_of_gt (by rw [hu_curr]; omega)
  have ho_prev : opSubexprsAtLevel (5 * n + l) (jacobiUExpr K J P (n - 1) k j) = [] :=
    opSubexprsAtLevel_eq_nil_of_gt (lt_of_le_of_lt hu_prev (by omega))
  have hmax : max (nestingLevel (jacobiUExpr K J P n k j))
      (nestingLevel (jacobiUExpr K J P (n - 1) k j)) = 5 * n := by rw [hu_curr]; omega
  dsimp only [k, j, subNode] at ho_curr ho_prev hmax ⊢
  fin_cases hl <;> (simp only [jacobiVCellExpr, opSubexprsAtLevel_binary, opSubexprsAtLevel_unary,
    opSubexprsAtLevel_const, nestingLevel_binary, nestingLevel_unary, nestingLevel_const,
    ho_curr, ho_prev, hmax]; split_ifs <;> first | rfl | omega)

/-- Exact syntactic operation-count bridge for $v^{p-1}$ on ANY grid of size $KJ \ge 2$ and stage
$p \ge 2$: for every $l \in \{1,\dots,5\}$,
`opsAtLevel (5 * (p - 1) + l) (jacobiVExpr K J P ε (p - 1))` equals
`jacobiExactOuterOpsVPrev (K * J) l`. -/
theorem opsAtLevel_jacobiVExpr_vPrev_general {K J : ℕ} (P : FivePointGridCoeffs K J) (ε : ℝ)
    (hKJ : 2 ≤ K * J) {p l : ℕ} (hp : 2 ≤ p) (hl : l ∈ Finset.Icc 1 5) :
    opsAtLevel (5 * (p - 1) + l) (jacobiVExpr K J P ε (p - 1)) =
      jacobiExactOuterOpsVPrev (K * J) l := by
  have hp1 : 1 ≤ p - 1 := by omega
  have hne := jacobiVCellExpr_list_ne_nil P ε (p - 1) hKJ
  have hunif : ∀ z ∈ (jacobiCellCells K J).map (jacobiVCellExpr K J P ε (p - 1)),
      nestingLevel z = 5 * (p - 1) + 3 := fun z hz ↦ by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz; exact nestingLevel_jacobiVCellExpr P ε hKJ hp1 q
  by_cases hl3 : l ∈ ({1, 2, 3} : Finset ℕ)
  · have hge : ∀ z ∈ (jacobiCellCells K J).map (jacobiVCellExpr K J P ε (p - 1)),
        5 * (p - 1) + l ≤ nestingLevel z := fun z hz ↦ by
      rw [hunif z hz]; simp only [Finset.mem_insert, Finset.mem_singleton] at hl3; omega
    rw [jacobiVExpr_eq_doublingChain_cell,
      opsAtLevel_doublingChain_of_le_nestingLevel .and (.boolConst true) hne hge, List.map_map]
    have hconst : (jacobiCellCells K J).map
        (opsAtLevel (5 * (p - 1) + l) ∘ jacobiVCellExpr K J P ε (p - 1)) =
        List.replicate (K * J) 1 := by
      rw [← length_jacobiCellCells K J, List.map_eq_replicate_iff]; intro q _
      dsimp only [Function.comp_apply]
      rw [← length_opSubexprsAtLevel, opSubexprsAtLevel_jacobiVCellExpr_of_le P ε hKJ hp1 hl3 q]
      split_ifs <;> rfl
    rw [hconst, List.sum_replicate, smul_eq_mul, mul_one, jacobiExactOuterOpsVPrev_def]
    simp [hl3]
  · have hl_b := Finset.mem_Icc.mp hl
    have hl45 : l = 4 ∨ l = 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl3; omega
    rw [jacobiVExpr_eq_doublingChain_cell,
      show 5 * (p - 1) + l = (5 * (p - 1) + 3) + (l - 3) by omega,
      opsAtLevel_doublingChain_of_uniform_add .and (.boolConst true) hne (by omega) hunif,
      List.length_map, length_jacobiCellCells, jacobiExactOuterOpsVPrev_def]
    rcases hl45 with rfl | rfl <;> simp

/-- Exact syntactic operation-count bridge for earlier stopping expressions $v^{p-t}$
($2 \le t \le p - 1$) on ANY grid of size $KJ \ge 2$ at stage $p \ge 3$ and level
$l \in \{1,\dots,5\}$. -/
theorem opsAtLevel_jacobiVExpr_earlier_general {K J : ℕ} (P : FivePointGridCoeffs K J) (ε : ℝ)
    (hKJ : 2 ≤ K * J) {p t l : ℕ} (hp : 3 ≤ p) (ht2 : 2 ≤ t) (htp : t ≤ p - 1)
    (hl : l ∈ Finset.Icc 1 5) :
    opsAtLevel (5 * (p - 1) + l) (jacobiVExpr K J P ε (p - t)) =
      jacobiExactOuterOpsVEarlier (K * J) t l := by
  have hl_b := Finset.mem_Icc.mp hl
  have hne := jacobiVCellExpr_list_ne_nil P ε (p - t) hKJ
  have hunif : ∀ z ∈ (jacobiCellCells K J).map (jacobiVCellExpr K J P ε (p - t)),
      nestingLevel z = 5 * (p - t) + 3 := fun z hz ↦ by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
    exact nestingLevel_jacobiVCellExpr P ε hKJ (by omega) q
  rw [jacobiVExpr_eq_doublingChain_cell,
    show 5 * (p - 1) + l = (5 * (p - t) + 3) + (5 * t + l - 8) by omega,
    opsAtLevel_doublingChain_of_uniform_add .and (.boolConst true) hne (by omega) hunif,
    List.length_map, length_jacobiCellCells,
    show 5 * t + l - 8 - 1 = 5 * t + l - 9 by omega, jacobiExactOuterOpsVEarlier_def]
  simp [ht2, hl_b.1, hl_b.2]

/-! ### Full-$W(\bar{N})$ Operation-Set Reduction and `algOpWidthWN` Bounds -/

/-- Exact list of Stage-$p$ expressions contributing level-$(5(p - 1) + l)$ operations to
`opSetAtLevel (jacobiGridQDetRep K J P ε) ParamTuple.empty (5 * (p - 1) + l)`. -/
@[expose] noncomputable def jacobiStageAllExprs (K J : ℕ) (P : FivePointGridCoeffs K J)
    (ε : ℝ) (p : ℕ) : List (QExpr (Fin K × Fin J)) :=
  jacobiStageVExprs K J P p ++
    (if 2 ≤ p then [jacobiVExpr K J P ε (p - 1)] else []) ++
    ((Finset.Icc 2 (p - 1)).toList.map fun t ↦ jacobiVExpr K J P ε (p - t))

theorem jacobiStageAllExprs_def (K J : ℕ) (P : FivePointGridCoeffs K J) (ε : ℝ) (p : ℕ) :
    jacobiStageAllExprs K J P ε p =
      jacobiStageVExprs K J P p ++
        (if 2 ≤ p then [jacobiVExpr K J P ε (p - 1)] else []) ++
        ((Finset.Icc 2 (p - 1)).toList.map fun t ↦ jacobiVExpr K J P ε (p - t)) := rfl

private theorem mem_bin_left {B : Type*} {r : ℕ} {g : BinaryOp} {w v e : QExpr B}
    (he : e ∈ opSubexprsAtLevel r w) : e ∈ opSubexprsAtLevel r (.binary g w v) := by
  simp only [opSubexprsAtLevel_binary, List.mem_append]; exact Or.inl (Or.inl he)

private theorem mem_bin_right {B : Type*} {r : ℕ} {g : BinaryOp} {w v e : QExpr B}
    (he : e ∈ opSubexprsAtLevel r v) : e ∈ opSubexprsAtLevel r (.binary g w v) := by
  simp only [opSubexprsAtLevel_binary, List.mem_append]; exact Or.inl (Or.inr he)

private theorem mem_bin_elim {B : Type*} {r : ℕ} {g : BinaryOp} {w v e : QExpr B}
    (hne : r ≠ max (nestingLevel w) (nestingLevel v) + 1)
    (he : e ∈ opSubexprsAtLevel r (.binary g w v)) :
    e ∈ opSubexprsAtLevel r w ∨ e ∈ opSubexprsAtLevel r v := by
  simpa [opSubexprsAtLevel_binary, hne] using he

private theorem mem_unary_elim {B : Type*} {r : ℕ} {f : UnaryOp} {w e : QExpr B}
    (hne : r ≠ nestingLevel w + 1) (he : e ∈ opSubexprsAtLevel r (.unary f w)) :
    e ∈ opSubexprsAtLevel r w := by simpa [opSubexprsAtLevel_unary, hne] using he

private theorem exists_stageVExpr_of_mem_u {K J : ℕ} (P : FivePointGridCoeffs K J)
    {p r : ℕ} {k j : ℤ} (hg : inGrid K J k j) {e : QExpr (Fin K × Fin J)}
    (he : e ∈ opSubexprsAtLevel r (jacobiUExpr K J P p k j)) :
    ∃ w ∈ jacobiStageVExprs K J P p, e ∈ opSubexprsAtLevel r w := by
  let q : Fin K × Fin J := (⟨(k - 1).toNat, by dsimp [inGrid] at hg; omega⟩,
    ⟨(j - 1).toNat, by dsimp [inGrid] at hg; omega⟩)
  refine ⟨jacobiUExpr K J P p ((q.1.val : ℤ) + 1) ((q.2.val : ℤ) + 1),
    List.mem_map.mpr ⟨q, mem_jacobiCellCells K J q, rfl⟩, ?_⟩
  rwa [show ((q.1.val : ℤ) + 1) = k by dsimp [q, inGrid] at hg ⊢; omega,
    show ((q.2.val : ℤ) + 1) = j by dsimp [q, inGrid] at hg ⊢; omega]

private theorem mem_stageVExprs_of_mem_jacobiUExpr {K J : ℕ} (P : FivePointGridCoeffs K J)
    (hKJ : 2 ≤ K * J) {p l : ℕ} (hp : 1 ≤ p) (hl : l ∈ Finset.Icc 1 5) (n : ℕ) (k j : ℤ)
    {e : QExpr (Fin K × Fin J)}
    (he : e ∈ opSubexprsAtLevel (5 * (p - 1) + l) (jacobiUExpr K J P n k j)) :
    ∃ w ∈ jacobiStageVExprs K J P p, e ∈ opSubexprsAtLevel (5 * (p - 1) + l) w := by
  have hl_b : 1 ≤ l ∧ l ≤ 5 := Finset.mem_Icc.mp hl; set r := 5 * (p - 1) + l
  induction n generalizing k j with
  | zero => rw [opSubexprsAtLevel_jacobiUExpr_zero] at he; simp at he
  | succ n ih =>
    by_cases hg : inGrid K J k j
    · by_cases hnp : n + 1 < p
      · have hle := nestingLevel_jacobiUExpr_le K J P (n + 1) k j
        rw [opSubexprsAtLevel_eq_nil_of_gt (lt_of_le_of_lt hle (by omega))] at he; simp at he
      · by_cases hpeq : n + 1 = p
        · subst hpeq; exact exists_stageVExpr_of_mem_u P hg he
        · have hpn : p ≤ n := by omega
          have hn1 : 1 ≤ n := by omega
          have h1eq := jacobiUExpr_succ_of_mem K J P (p - 1) k j hg
          rw [Nat.sub_add_cancel hp] at h1eq; rw [jacobiUExpr_succ_of_mem K J P n k j hg] at he
          have hle_n := nestingLevel_jacobiUExpr_le K J P n
          have hmax4 : max (max (nestingLevel (jacobiUExpr K J P n (k - 1) j) + 1)
              (nestingLevel (jacobiUExpr K J P n k (j - 1)) + 1) + 1)
              (max (nestingLevel (jacobiUExpr K J P n (k + 1) j) + 1)
              (nestingLevel (jacobiUExpr K J P n k (j + 1)) + 1) + 1) = 5 * n + 2 := by
            have := hle_n (k - 1) j; have := hle_n k (j - 1)
            have := hle_n (k + 1) j; have := hle_n k (j + 1)
            rcases exists_interior_neighbor_of_two_le hKJ hg with h' | h' | h' | h' <;>
              · have := nestingLevel_jacobiUExpr_of_mem P hKJ hn1 h'; omega
          rcases mem_bin_elim (by simp only [nestingLevel_binary, nestingLevel_const]; omega) he
              with he_num | he_c
          · rcases mem_bin_elim (by simp only [nestingLevel_binary, nestingLevel_const]; omega)
                he_num with he_sum4 | he_cf
            · have hTerm (c : ℝ) (k' j' : ℤ) (hSub0 : ∀ {e'}, e' ∈ opSubexprsAtLevel r (.binary
                  .mul (.const c) (jacobiUExpr K J P (p - 1) k' j')) →
                  e' ∈ opSubexprsAtLevel r (jacobiUExpr K J P p k j))
                  (hmul : e ∈ opSubexprsAtLevel r
                    (.binary .mul (.const c) (jacobiUExpr K J P n k' j'))) :
                  ∃ w ∈ jacobiStageVExprs K J P p, e ∈ opSubexprsAtLevel r w := by
                by_cases h' : inGrid K J k' j'
                · have hlvl := nestingLevel_jacobiUExpr_of_mem P hKJ hn1 h'
                  rcases mem_bin_elim (by simp only [nestingLevel_const, hlvl]; omega) hmul with
                    h_c | h_u
                  · simp at h_c
                  · exact ih k' j' h_u
                · rw [jacobiUExpr_of_not_mem K J P n k' j' h',
                    ← jacobiUExpr_of_not_mem K J P (p - 1) k' j' h'] at hmul
                  exact exists_stageVExpr_of_mem_u P hg (hSub0 hmul)
              have hPair (c₁ c₂ : ℝ) (k₁ j₁ k₂ j₂ : ℤ) (hSub : ∀ {e'}, e' ∈ opSubexprsAtLevel r
                  (.binary .add (.binary .mul (.const c₁) (jacobiUExpr K J P (p - 1) k₁ j₁))
                    (.binary .mul (.const c₂) (jacobiUExpr K J P (p - 1) k₂ j₂))) →
                  e' ∈ opSubexprsAtLevel r (jacobiUExpr K J P p k j))
                  (hp' : e ∈ opSubexprsAtLevel r (.binary .add
                    (.binary .mul (.const c₁) (jacobiUExpr K J P n k₁ j₁))
                    (.binary .mul (.const c₂) (jacobiUExpr K J P n k₂ j₂)))) :
                  ∃ w ∈ jacobiStageVExprs K J P p, e ∈ opSubexprsAtLevel r w := by
                by_cases hm : inGrid K J k₁ j₁ ∨ inGrid K J k₂ j₂
                · have hp_ne : r ≠ max (max 0 (nestingLevel (jacobiUExpr K J P n k₁ j₁)) + 1)
                      (max 0 (nestingLevel (jacobiUExpr K J P n k₂ j₂)) + 1) + 1 := by
                    simp only [zero_max]; have := hle_n k₁ j₁; have := hle_n k₂ j₂
                    rcases hm with hm1 | hm2 <;>
                      · have := nestingLevel_jacobiUExpr_of_mem P hKJ hn1 (by assumption); omega
                  rcases mem_bin_elim hp_ne hp' with he₁ | he₂
                  · exact hTerm c₁ k₁ j₁ (fun h0 ↦ hSub (mem_bin_left h0)) he₁
                  · exact hTerm c₂ k₂ j₂ (fun h0 ↦ hSub (mem_bin_right h0)) he₂
                · rw [not_or] at hm
                  rw [jacobiUExpr_of_not_mem K J P n k₁ j₁ hm.1,
                    ← jacobiUExpr_of_not_mem K J P (p - 1) k₁ j₁ hm.1,
                    jacobiUExpr_of_not_mem K J P n k₂ j₂ hm.2,
                    ← jacobiUExpr_of_not_mem K J P (p - 1) k₂ j₂ hm.2] at hp'
                  exact exists_stageVExpr_of_mem_u P hg (hSub hp')
              rcases mem_bin_elim (by simp only [nestingLevel_binary, nestingLevel_const]; omega)
                  he_sum4 with he_12 | he_34
              · exact hPair _ _ _ _ _ _
                  (fun h0 ↦ h1eq ▸ mem_bin_left (mem_bin_left (mem_bin_left h0))) he_12
              · exact hPair _ _ _ _ _ _
                  (fun h0 ↦ h1eq ▸ mem_bin_left (mem_bin_left (mem_bin_right h0))) he_34
            · simp at he_cf
          · simp at he_c
    · rw [jacobiUExpr_of_not_mem K J P (n + 1) k j hg] at he; simp at he

/-- Exact reduction of `opSetAtLevel (jacobiGridQDetRep K J P ε) ParamTuple.empty` at level
$5(p - 1) + l$ to subexpressions of the finite list `jacobiStageAllExprs K J P ε p`. -/
theorem opSetAtLevel_jacobiGridQDetRep_iff_stage {K J : ℕ} (P : FivePointGridCoeffs K J) (ε : ℝ)
    (hKJ : 2 ≤ K * J) {p l : ℕ} (hp : 1 ≤ p) (hl : l ∈ Finset.Icc 1 5)
    (e : QExpr (Fin K × Fin J)) :
    e ∈ opSetAtLevel (jacobiGridQDetRep K J P ε) ParamTuple.empty (5 * (p - 1) + l) ↔
      ∃ w ∈ jacobiStageAllExprs K J P ε p, e ∈ opSubexprsAtLevel (5 * (p - 1) + l) w := by
  have hl_b := Finset.mem_Icc.mp hl; set r := 5 * (p - 1) + l
  rw [opSetAtLevel_jacobiGridQDetRep_iff]
  constructor
  · have memV {n k' j'} (h : e ∈ opSubexprsAtLevel r (jacobiUExpr K J P n k' j')) :
        ∃ w ∈ jacobiStageAllExprs K J P ε p, e ∈ opSubexprsAtLevel r w := by
      obtain ⟨w, hw, hew⟩ := mem_stageVExprs_of_mem_jacobiUExpr P hKJ hp hl n k' j' h
      exact ⟨w, by simp [jacobiStageAllExprs, hw], hew⟩
    rintro ⟨m, ⟨_, he⟩ | ⟨i, he⟩⟩
    · by_cases hmp : m + 1 < p
      · have hp2 : 2 ≤ p := by omega
        by_cases h1 : m + 1 = p - 1
        · exact ⟨jacobiVExpr K J P ε (p - 1), by simp [jacobiStageAllExprs, hp2], by rwa [← h1]⟩
        · refine ⟨jacobiVExpr K J P ε (p - (p - (m + 1))), ?_,
            by rwa [show p - (p - (m + 1)) = m + 1 by omega]⟩
          simp only [jacobiStageAllExprs, List.mem_append, List.mem_map, Finset.mem_toList]
          exact Or.inr ⟨p - (m + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
      · have hpm : p ≤ m + 1 := by omega
        have hge : ∀ z ∈ (jacobiCellCells K J).map (jacobiVCellExpr K J P ε (m + 1)),
            r ≤ nestingLevel z := fun z hz ↦ by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
          rw [nestingLevel_jacobiVCellExpr P ε hKJ (by omega) q]; omega
        obtain ⟨z, hz, hez⟩ := mem_opSubexprsAtLevel_doublingChain_of_le .and (.boolConst true)
          (jacobiVCellExpr_list_ne_nil P ε (m + 1) hKJ) hge he
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
        let k : ℤ := (q.1.val : ℤ) + 1; let j : ℤ := (q.2.val : ℤ) + 1
        have hu_curr : nestingLevel (jacobiUExpr K J P (m + 1) k j) = 5 * (m + 1) :=
          nestingLevel_jacobiUExpr_of_mem P hKJ (n := m + 1) (by omega) (inGrid_cell q)
        change e ∈ opSubexprsAtLevel r (.binary .lt (.unary .abs (.binary .sub
          (jacobiUExpr K J P (m + 1) k j) (jacobiUExpr K J P (m + 1 - 1) k j))) (.const ε)) at hez
        rw [show m + 1 - 1 = m by omega] at hez
        rcases mem_bin_elim (by simp only [nestingLevel_unary, nestingLevel_binary,
            nestingLevel_const, hu_curr]; omega) hez with he_abs | he_eps
        · rcases mem_bin_elim (by rw [hu_curr]; omega) (mem_unary_elim
              (by simp only [nestingLevel_binary, hu_curr]; omega) he_abs) with he_u1 | he_u0
          · exact memV he_u1
          · exact memV he_u0
        · simp at he_eps
    · exact memV he
  · rintro ⟨w, hw, hew⟩
    simp only [jacobiStageAllExprs, List.mem_append, jacobiStageVExprs, List.mem_map,
      Finset.mem_toList, Finset.mem_Icc] at hw
    rcases hw with (⟨q, _, rfl⟩ | hprev) | ⟨t, ht, rfl⟩
    · refine ⟨p - 1, Or.inr ⟨⟨q.1.val * J + q.2.val, by nlinarith [q.1.isLt, q.2.isLt]⟩, ?_⟩⟩
      have hJ : 0 < J := Nat.zero_lt_of_lt q.2.isLt
      have hdiv : (q.1.val * J + q.2.val) / J = q.1.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hJ,
          Nat.div_eq_of_lt q.2.isLt, zero_add]
      have hmod : (q.1.val * J + q.2.val) % J = q.2.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.2.isLt]
      simpa [hdiv, hmod, Nat.sub_add_cancel hp] using hew
    · split_ifs at hprev with hp2
      · simp only [List.mem_singleton] at hprev; subst hprev
        exact ⟨p - 2, Or.inl ⟨by omega, by rwa [show p - 2 + 1 = p - 1 by omega]⟩⟩
      · simp at hprev
    · exact ⟨p - t - 1, Or.inl ⟨by omega, by rwa [show p - t - 1 + 1 = p - t by omega]⟩⟩

private theorem opsAtLevelSum_jacobiStageAllExprs {K J : ℕ} (P : FivePointGridCoeffs K J) (ε : ℝ)
    (hK : 1 ≤ K) (hJ : 1 ≤ J) (hKJ : 2 ≤ K * J) {p l : ℕ} (hp : 1 ≤ p)
    (hl : l ∈ Finset.Icc 1 5) :
    opsAtLevelSum (5 * (p - 1) + l) (jacobiStageAllExprs K J P ε p) =
      jacobiExactStageTotalOps K J p l := by
  have h1 := opsAtLevelSum_jacobiStageVExprs P hK hJ hKJ hp hl
  have h2 : opsAtLevelSum (5 * (p - 1) + l)
      (if 2 ≤ p then [jacobiVExpr K J P ε (p - 1)] else []) =
      if 2 ≤ p then jacobiExactOuterOpsVPrev (K * J) l else 0 := by
    split_ifs <;> simp [*, opsAtLevel_jacobiVExpr_vPrev_general P ε hKJ _ hl]
  have h3 : opsAtLevelSum (5 * (p - 1) + l)
      ((Finset.Icc 2 (p - 1)).toList.map fun t ↦ jacobiVExpr K J P ε (p - t)) =
      if 3 ≤ p then ∑ t ∈ Finset.Icc 2 (p - 1), jacobiExactOuterOpsVEarlier (K * J) t l
      else 0 := by
    by_cases hp3 : 3 ≤ p
    · simp only [hp3, ↓reduceIte]; rw [opsAtLevelSum_eq, List.map_map,
        ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
      exact Finset.sum_congr rfl fun t ht ↦ opsAtLevel_jacobiVExpr_earlier_general P ε hKJ hp3
        (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2 hl
    · simp [hp3, show Finset.Icc 2 (p - 1) = ∅ by ext x; simp; omega]
  rw [jacobiStageAllExprs, opsAtLevelSum_append, opsAtLevelSum_append,
    jacobiExactStageTotalOps_def, ← h1, ← h2, ← h3]

private theorem opSetAtLevel_jacobiGridQDetRep_eq_toFinset {K J : ℕ}
    (P : FivePointGridCoeffs K J) (ε : ℝ) (hKJ : 2 ≤ K * J) {p l : ℕ} (hp : 1 ≤ p)
    (hl : l ∈ Finset.Icc 1 5) [DecidableEq (QExpr (Fin K × Fin J))] :
    (((jacobiStageAllExprs K J P ε p).flatMap
      (opSubexprsAtLevel (5 * (p - 1) + l))).toFinset : Set (QExpr (Fin K × Fin J))) =
      opSetAtLevel (jacobiGridQDetRep K J P ε) ParamTuple.empty (5 * (p - 1) + l) := by
  ext e; simp only [Finset.mem_coe, List.mem_toFinset, List.mem_flatMap,
    opSetAtLevel_jacobiGridQDetRep_iff_stage P ε hKJ hp hl]

private theorem length_flatMap_jacobiStageAllExprs {K J : ℕ} (P : FivePointGridCoeffs K J)
    (ε : ℝ) (hK : 1 ≤ K) (hJ : 1 ≤ J) (hKJ : 2 ≤ K * J) {p l : ℕ} (hp : 1 ≤ p)
    (hl : l ∈ Finset.Icc 1 5) :
    ((jacobiStageAllExprs K J P ε p).flatMap (opSubexprsAtLevel (5 * (p - 1) + l))).length =
      jacobiExactStageTotalOps K J p l := by
  rw [List.length_flatMap, ← opsAtLevelSum_jacobiStageAllExprs P ε hK hJ hKJ hp hl,
    opsAtLevelSum_eq]
  congr 1; exact List.map_congr_left fun w _ ↦ length_opSubexprsAtLevel _ w

/-- Upper bound on the number of distinct level-$(5(p - 1) + l)$ operations of
`jacobiGridQDetRep K J P ε`: never exceeds `jacobiExactStageTotalOps K J p l`. -/
theorem ncard_opSetAtLevel_jacobiGridQDetRep_le {K J : ℕ} (P : FivePointGridCoeffs K J) (ε : ℝ)
    (hK : 1 ≤ K) (hJ : 1 ≤ J) (hKJ : 2 ≤ K * J) {p l : ℕ} (hp : 1 ≤ p)
    (hl : l ∈ Finset.Icc 1 5) :
    (opSetAtLevel (jacobiGridQDetRep K J P ε) ParamTuple.empty (5 * (p - 1) + l)).ncard ≤
      jacobiExactStageTotalOps K J p l := by
  classical
  rw [← opSetAtLevel_jacobiGridQDetRep_eq_toFinset P ε hKJ hp hl, Set.ncard_coe_finset,
    ← length_flatMap_jacobiStageAllExprs P ε hK hJ hKJ hp hl]
  exact List.toFinset_card_le _

/-- Global upper bound on the operation-deduplicated width `algOpWidthWN` of `jacobiGridQDetRep`:
for all $1 \le K$, $1 \le J$, $2 \le KJ$, and $1 \le n_0$, `algOpWidthWN` is bounded by the
maximum of `jacobiExactStageTotalOps K J p l` over active stages and levels. -/
theorem algOpWidthWN_jacobiGridQDetRep_le {K J : ℕ} (P : FivePointGridCoeffs K J) (ε : ℝ)
    (hK : 1 ≤ K) (hJ : 1 ≤ J) (hKJ : 2 ≤ K * J) {n0 : ℕ} (hn0 : 1 ≤ n0) :
    algOpWidthWN (jacobiGridQDetRep K J P ε) ParamTuple.empty (fun _ ↦ n0 - 1) ≤
      Finset.sup (Finset.Icc 1 (n0 + (Nat.clog 2 (K * J) + 2) / 5 + 1) ×ˢ Finset.Icc 1 5)
        (fun pl ↦ jacobiExactStageTotalOps K J pl.1 pl.2) := by
  rw [algOpWidthWN_le_iff, algHeight_jacobiGridQDetRep P ε hKJ hn0]
  intro r hr1 hrD
  let p := (r - 1) / 5 + 1; let l := (r - 1) % 5 + 1
  have hp1 : 1 ≤ p := by omega
  have hl : l ∈ Finset.Icc 1 5 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hdiv : (r - 1) / 5 ≤ (5 * n0 + (Nat.clog 2 (K * J) + 2)) / 5 :=
    Nat.div_le_div_right (by omega)
  rw [Nat.mul_add_div (by decide : 0 < 5)] at hdiv
  have hp_le : p ≤ n0 + (Nat.clog 2 (K * J) + 2) / 5 + 1 := by dsimp [p]; omega
  rw [show r = 5 * (p - 1) + l by dsimp [p, l]; omega]
  exact le_trans (ncard_opSetAtLevel_jacobiGridQDetRep_le P ε hK hJ hKJ hp1 hl)
    (Finset.le_sup (b := (p, l)) (f := fun pl : ℕ × ℕ ↦ jacobiExactStageTotalOps K J pl.1 pl.2)
      (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, hp_le⟩, hl⟩))

/-! ### Distinct-Coefficient Tightness and Concrete Witness -/

/-- Directional stencil coefficient lookup for cell $q \in \mathrm{Fin}\;K \times \mathrm{Fin}\;J$
and direction $d \in \mathrm{Fin}\;4$. -/
def gridDirCoeff {K J : ℕ} (P : FivePointGridCoeffs K J) : (Fin K × Fin J) × Fin 4 → ℝ
  | (q, 0) => P.a ((q.1.val : ℤ) + 1) ((q.2.val : ℤ) + 1)
  | (q, 1) => P.b ((q.1.val : ℤ) + 1) ((q.2.val : ℤ) + 1)
  | (q, 2) => P.c ((q.1.val : ℤ) + 1) ((q.2.val : ℤ) + 1)
  | (q, 3) => P.d ((q.1.val : ℤ) + 1) ((q.2.val : ℤ) + 1)

/-- Pairwise distinctness of interior stencil coefficients $(a_{kj}, b_{kj}, c_{kj}, d_{kj})$,
diagonal divisors $e_{kj}$, and forcing terms $f_{kj}$ across all interior grid cells
$(k, j) \in \{1,\dots,K\} \times \{1,\dots,J\}$. -/
def PairwiseDistinctGridCoeffs {K J : ℕ} (P : FivePointGridCoeffs K J) : Prop :=
  Function.Injective (gridDirCoeff P) ∧
    Function.Injective (fun q : Fin K × Fin J ↦ P.e ((q.1.val : ℤ) + 1) ((q.2.val : ℤ) + 1)) ∧
    Function.Injective (fun q : Fin K × Fin J ↦ P.f ((q.1.val : ℤ) + 1) ((q.2.val : ℤ) + 1))

theorem pairwiseDistinctGridCoeffs_iff {K J : ℕ} (P : FivePointGridCoeffs K J) :
    PairwiseDistinctGridCoeffs P ↔ Function.Injective (gridDirCoeff P) ∧
      Function.Injective (fun q : Fin K × Fin J ↦ P.e ((q.1.val : ℤ) + 1) ((q.2.val : ℤ) + 1)) ∧
      Function.Injective (fun q : Fin K × Fin J ↦ P.f ((q.1.val : ℤ) + 1) ((q.2.val : ℤ) + 1)) :=
  Iff.rfl

/-- Concrete `FivePointGridCoeffs K J` instance with strictly increasing distinct interior
coefficients and nonzero diagonal divisors $e_{kj} \ge 1$. -/
def distinctGridCoeffs (K J : ℕ) : FivePointGridCoeffs K J where
  a k j := ((4 * ((k - 1) * (J : ℤ) + (j - 1)) : ℤ) : ℝ)
  b k j := ((4 * ((k - 1) * (J : ℤ) + (j - 1)) + 1 : ℤ) : ℝ)
  c k j := ((4 * ((k - 1) * (J : ℤ) + (j - 1)) + 2 : ℤ) : ℝ)
  d k j := ((4 * ((k - 1) * (J : ℤ) + (j - 1)) + 3 : ℤ) : ℝ)
  e k j := (((k - 1) * (J : ℤ) + (j - 1) + 1 : ℤ) : ℝ)
  f k j := (((k - 1) * (J : ℤ) + (j - 1) : ℤ) : ℝ)

private theorem prod_fin_eq_of_linear {K J : ℕ} {q₁ q₂ : Fin K × Fin J}
    (h : q₁.1.val * J + q₁.2.val = q₂.1.val * J + q₂.2.val) : q₁ = q₂ := by
  have h1 : q₁.1.val = q₂.1.val := by
    rcases lt_trichotomy q₁.1.val q₂.1.val with hlt | heq | hgt <;>
      first | exact heq | nlinarith [q₁.2.isLt, q₂.2.isLt]
  have h2 : q₁.2.val = q₂.2.val := by rw [h1] at h; omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

private theorem distinctGridCoeffs_dir {K J : ℕ} (q : Fin K × Fin J) (d : Fin 4) :
    gridDirCoeff (distinctGridCoeffs K J) (q, d) =
      ((4 * ((q.1.val : ℤ) * J + q.2.val) + d.val : ℤ) : ℝ) := by
  fin_cases d <;> simp [gridDirCoeff, distinctGridCoeffs]

/-- `distinctGridCoeffs K J` satisfies `PairwiseDistinctGridCoeffs` for all $K, J$. -/
theorem pairwiseDistinctGridCoeffs_distinctGridCoeffs (K J : ℕ) :
    PairwiseDistinctGridCoeffs (distinctGridCoeffs K J) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨q₁, d₁⟩ ⟨q₂, d₂⟩ h; rw [distinctGridCoeffs_dir, distinctGridCoeffs_dir] at h
    have hnat : 4 * (q₁.1.val * J + q₁.2.val) + d₁.val =
        4 * (q₂.1.val * J + q₂.2.val) + d₂.val := by exact_mod_cast Int.cast_injective (α := ℝ) h
    have hd1 := d₁.isLt; have hd2 := d₂.isLt
    have hlin : q₁.1.val * J + q₁.2.val = q₂.1.val * J + q₂.2.val := by omega
    have hd : d₁.val = d₂.val := by omega
    exact Prod.ext (prod_fin_eq_of_linear hlin) (Fin.ext hd)
  · intro q₁ q₂ h; simp only [distinctGridCoeffs, add_sub_cancel_right] at h
    exact prod_fin_eq_of_linear (Nat.add_right_cancel (m := 1) (by
      exact_mod_cast Int.cast_injective (α := ℝ) h))
  · intro q₁ q₂ h; simp only [distinctGridCoeffs, add_sub_cancel_right] at h
    exact prod_fin_eq_of_linear (by exact_mod_cast Int.cast_injective (α := ℝ) h)

private theorem doublingStep_mem_nestingLevel_ge {B : Type*} (g : BinaryOp) {r : ℕ} :
    ∀ {xs : List (QExpr B)}, (∀ z ∈ xs, r ≤ nestingLevel z) →
      ∀ w ∈ doublingStep g xs, r ≤ nestingLevel w
  | [], _, _, hw => by simp at hw
  | [_], hge, w, hw => by
      simp only [doublingStep_singleton, List.mem_singleton] at hw
      subst hw; exact hge w List.mem_cons_self
  | x :: y :: _, hge, w, hw => by
      simp only [doublingStep_pair_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · have hx := hge x List.mem_cons_self; simp only [nestingLevel_binary]; omega
      · exact doublingStep_mem_nestingLevel_ge g (fun z hz ↦ hge z (by simp [hz])) w hw'

private theorem doublingStep_opSubexprsAtLevel_of_ge {B : Type*} (g : BinaryOp) {r : ℕ} :
    ∀ {xs : List (QExpr B)}, (∀ z ∈ xs, r ≤ nestingLevel z) →
      (doublingStep g xs).flatMap (opSubexprsAtLevel r) = xs.flatMap (opSubexprsAtLevel r)
  | [], _ | [_], _ => rfl
  | x :: y :: tl, hge => by
      have hx : r ≤ nestingLevel x := hge x List.mem_cons_self
      have hne : r ≠ max (nestingLevel x) (nestingLevel y) + 1 := by omega
      have ih := doublingStep_opSubexprsAtLevel_of_ge g
        (fun z hz ↦ hge z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz)))
      simp only [doublingStep_pair_cons, List.flatMap_cons, opSubexprsAtLevel_binary, hne,
        ↓reduceIte, List.append_nil, List.append_assoc, ih]

private theorem doublingChain_opSubexprsAtLevel_of_le {B : Type*} (g : BinaryOp)
    (default : QExpr B) {r : ℕ} {xs : List (QExpr B)} (hne : xs ≠ [])
    (hge : ∀ z ∈ xs, r ≤ nestingLevel z) :
    opSubexprsAtLevel r (doublingChain g default xs) = xs.flatMap (opSubexprsAtLevel r) := by
  have haux : ∀ (fuel : ℕ) {ys : List (QExpr B)}, ys ≠ [] → ys.length ≤ fuel →
      (∀ z ∈ ys, r ≤ nestingLevel z) → opSubexprsAtLevel r (doublingChainAux g default fuel ys) =
        ys.flatMap (opSubexprsAtLevel r) := by
    intro fuel; induction fuel with
    | zero => intro ys hy hf _; cases ys <;> simp_all
    | succ fuel ih =>
      rintro (_ | ⟨x, _ | ⟨y, tl⟩⟩) hy hf hgy
      · exact (hy rfl).elim
      · simp [doublingChainAux_singleton]
      · change opSubexprsAtLevel r
          (doublingChainAux g default fuel (doublingStep g (x :: y :: tl))) = _
        have hlen : (doublingStep g (x :: y :: tl)).length ≤ fuel := by
          simp only [doublingStep_pair_cons, List.length_cons, doublingStep_length] at hf ⊢; omega
        rw [ih (by simp) hlen (doublingStep_mem_nestingLevel_ge g hgy),
          doublingStep_opSubexprsAtLevel_of_ge g hgy]
  exact haux xs.length hne le_rfl hge

private def vpExprOpCoeff {B : Type*} (l : ℕ) (e : QExpr B) : ℝ :=
  if l = 1 then match e with | .binary .mul (.const c) _ => c | _ => 0
  else if l = 2 then match e with | .binary .add (.binary .mul (.const c) _) _ => c | _ => 0
  else if l = 3 then
    match e with | .binary .add (.binary .add (.binary .mul (.const c) _) _) _ => c | _ => 0
  else if l = 4 then match e with | .binary .add _ (.const c) => c | _ => 0
  else match e with | .binary .div _ (.const c) => c | _ => 0

private def isVOpExpr {B : Type*} : QExpr B → Bool
  | .binary .mul _ _ | .binary .add _ _ | .binary .div _ _ => true | _ => false

private def vCellNodeCoeff {B : Type*} : QExpr B → ℝ
  | .binary .sub (.binary .div _ (.const c)) _ => c
  | .unary .abs (.binary .sub (.binary .div _ (.const c)) _) => c
  | .binary .lt (.unary .abs (.binary .sub (.binary .div _ (.const c)) _)) _ => c
  | _ => 0

private theorem vCellNodeCoeff_jacobiVCellExpr {K J : ℕ} (P : FivePointGridCoeffs K J) (ε : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (q : Fin K × Fin J) :
    vCellNodeCoeff (jacobiVCellExpr K J P ε n q) =
      P.e ((q.1.val : ℤ) + 1) ((q.2.val : ℤ) + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [jacobiVCellExpr, jacobiUExpr_succ_of_mem K J P m _ _ (inGrid_cell q)]; rfl

private theorem nodup_jacobiVCellExpr_map {K J : ℕ} {P : FivePointGridCoeffs K J}
    (hP : PairwiseDistinctGridCoeffs P) (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ((jacobiCellCells K J).map (jacobiVCellExpr K J P ε n)).Nodup := by
  refine (nodup_jacobiCellCells K J).map fun q₁ q₂ h ↦ ?_
  have hc := congrArg vCellNodeCoeff h
  rw [vCellNodeCoeff_jacobiVCellExpr P ε hn q₁, vCellNodeCoeff_jacobiVCellExpr P ε hn q₂] at hc
  exact hP.2.1 hc

private theorem nodup_jacobiVExpr_and_ops {K J : ℕ} {P : FivePointGridCoeffs K J}
    (hP : PairwiseDistinctGridCoeffs P) (ε : ℝ) (hKJ : 2 ≤ K * J)
    {r n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) (hrn : r = (5 * n + 3) + q) :
    (opSubexprsAtLevel r (jacobiVExpr K J P ε n)).Nodup ∧
      ∀ e ∈ opSubexprsAtLevel r (jacobiVExpr K J P ε n),
        (∃ l r', e = .binary .and l r') ∧ nestingLevel (leftmostOfBinary .and e) = 5 * n + 3 := by
  have hunif : ∀ z ∈ (jacobiCellCells K J).map (jacobiVCellExpr K J P ε n),
      nestingLevel z = 5 * n + 3 := fun z hz ↦ by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hz; exact nestingLevel_jacobiVCellExpr P ε hKJ hn c
  have hleft : ∀ z ∈ (jacobiCellCells K J).map (jacobiVCellExpr K J P ε n),
      leftmostOfBinary .and z = z := fun z hz ↦ by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hz; rfl
  have hnd_lm : (((jacobiCellCells K J).map (jacobiVCellExpr K J P ε n)).map
      (leftmostOfBinary .and)).Nodup := by
    rw [List.map_congr_left hleft, List.map_id']; exact nodup_jacobiVCellExpr_map hP ε hn
  refine ⟨?_, fun e he ↦ ?_⟩
  · rw [jacobiVExpr_eq_doublingChain_cell, hrn]
    exact nodup_opSubexprsAtLevel_doublingChain_of_uniform_add .and (.boolConst true)
      (jacobiVCellExpr_list_ne_nil P ε n hKJ) hq hunif hnd_lm
  · rw [jacobiVExpr_eq_doublingChain_cell, hrn] at he
    obtain ⟨hbin, hlm⟩ :=
      mem_opSubexprsAtLevel_doublingChain_of_uniform_add .and (.boolConst true)
        (jacobiVCellExpr_list_ne_nil P ε n hKJ) hq hunif he
    rw [List.mem_map] at hlm; obtain ⟨z, hz, heq⟩ := hlm
    rw [hleft z hz] at heq; exact ⟨hbin, heq ▸ hunif z hz⟩

private theorem nodup_stageAllExprs_ops {K J : ℕ} {P : FivePointGridCoeffs K J}
    (hP : PairwiseDistinctGridCoeffs P) (ε : ℝ) (hKJ : 2 ≤ K * J) {p l : ℕ} (hp : 1 ≤ p)
    (hl : l ∈ Finset.Icc 1 5) :
    ((jacobiStageAllExprs K J P ε p).flatMap (opSubexprsAtLevel (5 * (p - 1) + l))).Nodup := by
  classical
  set r := 5 * (p - 1) + l; have hDir : Function.Injective (gridDirCoeff P) := hP.1
  have hVp_cell_tag : ∀ (q : Fin K × Fin J) {e : QExpr (Fin K × Fin J)},
      e ∈ opSubexprsAtLevel r (jacobiUExpr K J P p ((q.1.val : ℤ) + 1) ((q.2.val : ℤ) + 1)) →
      isVOpExpr e = true ∧
        (if l = 1 then ∃ d : Fin 4, vpExprOpCoeff l e = gridDirCoeff P (q, d)
         else if l = 2 then
           vpExprOpCoeff l e = gridDirCoeff P (q, 0) ∨ vpExprOpCoeff l e = gridDirCoeff P (q, 2)
         else if l = 3 then vpExprOpCoeff l e = gridDirCoeff P (q, 0)
         else if l = 4 then vpExprOpCoeff l e = P.f ((q.1.val : ℤ) + 1) ((q.2.val : ℤ) + 1)
         else vpExprOpCoeff l e = P.e ((q.1.val : ℤ) + 1) ((q.2.val : ℤ) + 1)) := by
    intro q e he; rw [opSubexprsAtLevel_jacobiUExpr_stage P hKJ hp hl (inGrid_cell q)] at he
    fin_cases hl
    · simp only [↓reduceIte, List.mem_append] at he
      rcases he with ((h | h) | h) | h <;>
        (split_ifs at h <;> simp only [List.mem_singleton, List.not_mem_nil] at h)
      · subst h; exact ⟨rfl, 0, by simp [vpExprOpCoeff, gridDirCoeff]⟩
      · subst h; exact ⟨rfl, 1, by simp [vpExprOpCoeff, gridDirCoeff]⟩
      · subst h; exact ⟨rfl, 2, by simp [vpExprOpCoeff, gridDirCoeff]⟩
      · subst h; exact ⟨rfl, 3, by simp [vpExprOpCoeff, gridDirCoeff]⟩
    · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, List.mem_append] at he
      rcases he with h | h <;>
        (split_ifs at h <;> simp only [List.mem_singleton, List.not_mem_nil] at h)
      · subst h; exact ⟨rfl, Or.inl (by simp [vpExprOpCoeff, gridDirCoeff])⟩
      · subst h; exact ⟨rfl, Or.inr (by simp [vpExprOpCoeff, gridDirCoeff])⟩
    · simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte,
        List.mem_singleton] at he; subst he; exact ⟨rfl, by simp [vpExprOpCoeff, gridDirCoeff]⟩
    · simp only [show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, List.mem_singleton] at he
      subst he; exact ⟨rfl, by simp [vpExprOpCoeff]⟩
    · simp only [show (5 : ℕ) ≠ 1 by decide, show (5 : ℕ) ≠ 2 by decide,
        show (5 : ℕ) ≠ 3 by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceIte,
        List.mem_singleton] at he; subst he; exact ⟨rfl, by simp [vpExprOpCoeff]⟩
  have hVp_nodup : ((jacobiStageVExprs K J P p).flatMap (opSubexprsAtLevel r)).Nodup := by
    rw [jacobiStageVExprs, List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun q _ ↦ ?_, ?_⟩
    · rw [opSubexprsAtLevel_jacobiUExpr_stage P hKJ hp hl (inGrid_cell q)]; fin_cases hl
      · simp only [↓reduceIte]
        have hsub : ∀ {c : Prop} [Decidable c] (x : QExpr (Fin K × Fin J)),
            (if c then [x] else []).Sublist [x] := fun {c} _ x ↦ by by_cases hc : c <;> simp [hc]
        refine (((hsub _).append (hsub _)).append (hsub _)).append (hsub _) |>.nodup
          (List.Nodup.of_map (vpExprOpCoeff 1) ?_)
        have hnd : ((List.finRange 4).map fun d ↦ gridDirCoeff P (q, d)).Nodup :=
          (List.nodup_finRange 4).map fun _ _ hd ↦ congrArg Prod.snd (hDir hd)
        simpa [vpExprOpCoeff, gridDirCoeff, List.finRange_succ] using hnd
      · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
        have hne : gridDirCoeff P (q, 0) ≠ gridDirCoeff P (q, 2) :=
          fun h ↦ by cases congrArg Prod.snd (hDir h)
        split_ifs <;> simp [gridDirCoeff] at hne <;> simp [hne]
      all_goals simp
    · refine (nodup_jacobiCellCells K J).imp fun {q₁ q₂} hne e he₁ he₂ ↦ ?_
      have ht1 := (hVp_cell_tag q₁ he₁).2; have ht2 := (hVp_cell_tag q₂ he₂).2
      fin_cases hl
      · rcases ht1 with ⟨_, h1⟩; rcases ht2 with ⟨_, h2⟩
        exact hne (congrArg Prod.fst (hDir (h1.symm.trans h2)))
      · rcases ht1 with h1 | h1 <;> rcases ht2 with h2 | h2 <;>
          exact hne (congrArg Prod.fst (hDir (h1.symm.trans h2)))
      · exact hne (congrArg Prod.fst (hDir (ht1.symm.trans ht2)))
      · exact hne (hP.2.2 (ht1.symm.trans ht2))
      · exact hne (hP.2.1 (ht1.symm.trans ht2))
  have hVp_prop : ∀ e ∈ (jacobiStageVExprs K J P p).flatMap (opSubexprsAtLevel r),
      isVOpExpr e = true := fun e he ↦ by
    rw [jacobiStageVExprs, List.flatMap_map, List.mem_flatMap] at he
    obtain ⟨q, _, heq⟩ := he; exact (hVp_cell_tag q heq).1
  have hL2_nodup : ((if 2 ≤ p then [jacobiVExpr K J P ε (p - 1)] else []).flatMap
      (opSubexprsAtLevel r)).Nodup ∧
      ∀ e ∈ (if 2 ≤ p then [jacobiVExpr K J P ε (p - 1)] else []).flatMap (opSubexprsAtLevel r),
        isVOpExpr e = false ∧ (∀ l r', e = .binary .and l r' →
          nestingLevel (leftmostOfBinary .and e) = 5 * (p - 1) + 3) := by
    split_ifs with hp2
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hp1 : 1 ≤ p - 1 := by omega
      by_cases hl3 : l ∈ ({1, 2, 3} : Finset ℕ)
      · have hge : ∀ z ∈ (jacobiCellCells K J).map (jacobiVCellExpr K J P ε (p - 1)),
            r ≤ nestingLevel z := fun z hz ↦ by
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
          rw [nestingLevel_jacobiVCellExpr P ε hKJ hp1 q]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl3; omega
        rw [jacobiVExpr_eq_doublingChain_cell,
          doublingChain_opSubexprsAtLevel_of_le .and (.boolConst true)
            (jacobiVCellExpr_list_ne_nil P ε (p - 1) hKJ) hge, List.flatMap_map]
        have hnode (q : Fin K × Fin J) (e)
            (he : e ∈ opSubexprsAtLevel r (jacobiVCellExpr K J P ε (p - 1) q)) :
            vCellNodeCoeff e = P.e ((q.1.val : ℤ) + 1) ((q.2.val : ℤ) + 1) ∧
              isVOpExpr e = false ∧ (∀ l' r', e ≠ .binary .and l' r') := by
          rw [show r = 5 * (p - 1) + l from rfl,
            opSubexprsAtLevel_jacobiVCellExpr_of_le P ε hKJ hp1 hl3 q] at he
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hp1
          fin_cases hl3 <;>
            (simp only [show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 1 by decide,
              show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, List.mem_singleton] at he; subst he) <;>
            exact ⟨by (try rw [jacobiVCellExpr]); rw [hm, jacobiUExpr_succ_of_mem K J P m _ _
              (inGrid_cell q)]; rfl, rfl, fun _ _ h ↦ by cases h⟩
        refine ⟨List.nodup_flatMap.mpr ⟨fun q _ ↦ ?_, ?_⟩, fun e he ↦ ?_⟩
        · rw [show r = 5 * (p - 1) + l from rfl,
            opSubexprsAtLevel_jacobiVCellExpr_of_le P ε hKJ hp1 hl3 q]; split_ifs <;> simp
        · exact (nodup_jacobiCellCells K J).imp fun {q₁ q₂} hne e he₁ he₂ ↦
            hne (hP.2.1 ((hnode q₁ e he₁).1.symm.trans (hnode q₂ e he₂).1))
        · rw [List.mem_flatMap] at he; obtain ⟨q, _, heq⟩ := he
          obtain ⟨_, hnv, hna⟩ := hnode q e heq; exact ⟨hnv, fun l' r' h ↦ (hna l' r' h).elim⟩
      · have hl_b := Finset.mem_Icc.mp hl
        have hq : 1 ≤ l - 3 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl3; omega
        obtain ⟨hnd, hpr⟩ := nodup_jacobiVExpr_and_ops hP ε hKJ (r := r) (q := l - 3)
          hp1 hq (by dsimp [r]; omega)
        exact ⟨hnd, fun e he ↦
          by obtain ⟨⟨l', r', rfl⟩, hnl⟩ := hpr e he; exact ⟨rfl, fun _ _ _ ↦ hnl⟩⟩
    · simp
  have hL3_nodup : (((Finset.Icc 2 (p - 1)).toList.map fun t ↦
      jacobiVExpr K J P ε (p - t)).flatMap (opSubexprsAtLevel r)).Nodup ∧
      ∀ e ∈ ((Finset.Icc 2 (p - 1)).toList.map fun t ↦
          jacobiVExpr K J P ε (p - t)).flatMap (opSubexprsAtLevel r),
        isVOpExpr e = false ∧ (∃ l' r', e = .binary .and l' r') ∧
          nestingLevel (leftmostOfBinary .and e) < 5 * (p - 1) + 3 := by
    have ht_prop (t : ℕ) (ht : t ∈ Finset.Icc 2 (p - 1)) :
        (opSubexprsAtLevel r (jacobiVExpr K J P ε (p - t))).Nodup ∧
          ∀ e ∈ opSubexprsAtLevel r (jacobiVExpr K J P ε (p - t)),
            (∃ l' r', e = .binary .and l' r') ∧
              nestingLevel (leftmostOfBinary .and e) = 5 * (p - t) + 3 := by
      have := Finset.mem_Icc.mp ht; have := Finset.mem_Icc.mp hl
      exact nodup_jacobiVExpr_and_ops hP ε hKJ (n := p - t) (by omega)
        (q := 5 * t + l - 8) (by omega) (by dsimp [r]; omega)
    rw [List.flatMap_map]
    refine ⟨List.nodup_flatMap.mpr ⟨fun t ht ↦ (ht_prop t (Finset.mem_toList.mp ht)).1, ?_⟩, ?_⟩
    · refine (Finset.nodup_toList _).imp_of_mem fun {t₁ t₂} ht₁ ht₂ hne e he₁ he₂ ↦ ?_
      simp only [Finset.mem_toList, Finset.mem_Icc] at ht₁ ht₂
      have h1 := ((ht_prop t₁ (Finset.mem_Icc.mpr ht₁)).2 e he₁).2
      have h2 := ((ht_prop t₂ (Finset.mem_Icc.mpr ht₂)).2 e he₂).2; omega
    · intro e he; rw [List.mem_flatMap] at he; obtain ⟨t, ht, het⟩ := he
      simp only [Finset.mem_toList, Finset.mem_Icc] at ht
      obtain ⟨⟨l', r', rfl⟩, hnl⟩ := (ht_prop t (Finset.mem_Icc.mpr ht)).2 e het
      exact ⟨rfl, ⟨l', r', rfl⟩, by omega⟩
  rw [jacobiStageAllExprs_def, List.flatMap_append, List.flatMap_append]
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hVp_nodup, hL2_nodup.1,
    fun a ha b hb hab ↦ ?_⟩, hL3_nodup.1, fun a ha12 b hb3 hab ↦ ?_⟩
  · subst hab; have h1 := hVp_prop a ha; have h2 := (hL2_nodup.2 a hb).1; simp [h1] at h2
  · subst hab; rw [List.mem_append] at ha12; rcases ha12 with ha1 | ha2
    · have h1 := hVp_prop a ha1; have h3 := (hL3_nodup.2 a hb3).1; simp [h1] at h3
    · obtain ⟨_, hnl2⟩ := hL2_nodup.2 a ha2
      obtain ⟨_, ⟨l', r', hbin⟩, hnl3⟩ := hL3_nodup.2 a hb3; have := hnl2 l' r' hbin; omega

/-- Under `PairwiseDistinctGridCoeffs P`, the number of distinct level-$(5(p - 1) + l)$ operations
of `jacobiGridQDetRep K J P ε` equals `jacobiExactStageTotalOps K J p l` exactly. -/
theorem ncard_opSetAtLevel_jacobiGridQDetRep_eq_of_distinct {K J : ℕ}
    {P : FivePointGridCoeffs K J} (hP : PairwiseDistinctGridCoeffs P) (ε : ℝ)
    (hK : 1 ≤ K) (hJ : 1 ≤ J) (hKJ : 2 ≤ K * J) {p l : ℕ} (hp : 1 ≤ p)
    (hl : l ∈ Finset.Icc 1 5) :
    (opSetAtLevel (jacobiGridQDetRep K J P ε) ParamTuple.empty (5 * (p - 1) + l)).ncard =
      jacobiExactStageTotalOps K J p l := by
  classical
  rw [← opSetAtLevel_jacobiGridQDetRep_eq_toFinset P ε hKJ hp hl, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (nodup_stageAllExprs_ops hP ε hKJ hp hl),
    length_flatMap_jacobiStageAllExprs P ε hK hJ hKJ hp hl]

/-- Exact `algOpWidthWN` formula for `jacobiGridQDetRep K J P ε` under
`PairwiseDistinctGridCoeffs P`: equals the supremum of `jacobiExactStageTotalOps K J p l` over
active stages and levels. -/
theorem algOpWidthWN_jacobiGridQDetRep_eq_of_distinct {K J : ℕ}
    {P : FivePointGridCoeffs K J} (hP : PairwiseDistinctGridCoeffs P) (ε : ℝ)
    (hK : 1 ≤ K) (hJ : 1 ≤ J) (hKJ : 2 ≤ K * J) {n0 : ℕ} (hn0 : 1 ≤ n0) :
    algOpWidthWN (jacobiGridQDetRep K J P ε) ParamTuple.empty (fun _ ↦ n0 - 1) =
      Finset.sup
        (Finset.Icc 1 (n0 + (Nat.clog 2 (K * J) + 2) / 5 + 1) ×ˢ Finset.Icc 1 5)
        (fun pl ↦ jacobiExactStageTotalOps K J pl.1 pl.2) := by
  refine le_antisymm (algOpWidthWN_jacobiGridQDetRep_le P ε hK hJ hKJ hn0) ?_
  rw [Finset.sup_le_iff]; rintro ⟨p, l⟩ hpl; rw [Finset.mem_product, Finset.mem_Icc] at hpl
  have h5 : 5 * ((Nat.clog 2 (K * J) + 2) / 5) ≤ Nat.clog 2 (K * J) + 2 := Nat.mul_div_le _ 5
  calc
    jacobiExactStageTotalOps K J p l ≤ jacobiExactStageTotalOps K J p 1 :=
      jacobiExactStageTotalOps_le_one hK hJ hKJ p l hpl.2
    _ = (opSetAtLevel (jacobiGridQDetRep K J P ε) ParamTuple.empty (5 * (p - 1) + 1)).ncard :=
      (ncard_opSetAtLevel_jacobiGridQDetRep_eq_of_distinct
        hP ε hK hJ hKJ hpl.1.1 (by decide)).symm
    _ ≤ algOpWidthWN (jacobiGridQDetRep K J P ε) ParamTuple.empty (fun _ ↦ n0 - 1) := by
      refine ncard_opSetAtLevel_le_algOpWidthWN _ _ _ (by omega) ?_
      rw [algHeight_jacobiGridQDetRep P ε hKJ hn0]; omega

/-- Inhabited witness confirming tightness of `algOpWidthWN_jacobiGridQDetRep_le` on
`distinctGridCoeffs K J` for every grid with $1 \le K$, $1 \le J$, $2 \le KJ$, and $1 \le n_0$. -/
theorem algOpWidthWN_distinctGridCoeffs (K J : ℕ) (ε : ℝ)
    (hK : 1 ≤ K) (hJ : 1 ≤ J) (hKJ : 2 ≤ K * J) {n0 : ℕ} (hn0 : 1 ≤ n0) :
    algOpWidthWN (jacobiGridQDetRep K J (distinctGridCoeffs K J) ε)
        ParamTuple.empty (fun _ ↦ n0 - 1) =
      Finset.sup
        (Finset.Icc 1 (n0 + (Nat.clog 2 (K * J) + 2) / 5 + 1) ×ˢ Finset.Icc 1 5)
        (fun pl ↦ jacobiExactStageTotalOps K J pl.1 pl.2) :=
  algOpWidthWN_jacobiGridQDetRep_eq_of_distinct
    (pairwiseDistinctGridCoeffs_distinctGridCoeffs K J) ε hK hJ hKJ hn0

/-! ### Counterexamples to Idealized Lemma 6, Lemma 7, and Remarks 10–11 Formulas -/

/-- Counterexample witnessing boundary-zero collapse in Lemma 6 (`\label{l:nol+}`) and perimeter
dependence refuting Remark 10 (and affecting Remark 11, `\label{r:p3}`):
1. On $2 \times 2$ at stage $2$, $V_2$ has $8 \ne 16$ ops at level $6$ and $6 \ne 8$ at level $7$.
2. On $4 \times 4$ ($KJ = 16$), stage-$2$ $V_2$ has $48 < 64$ ops at level $6$, total level-$6$
   operations are $\le 64 < 80 = \mathrm{jacobiStageTotalOps}\;16\;2\;1$, and stage-$3$ level-$11$
   operations are $\le 66 < 82 = \mathrm{jacobiStageTotalOps}\;16\;3\;1$ (exact $66$ on
   `distinctGridCoeffs 4 4`).
3. On $8 \times 8$ ($KJ = 64$), stage-$3$ level-$11$ operations are
   $\le 296 < 328 = \mathrm{jacobiStageTotalOps}\;64\;3\;1$.
4. Perimeter refutation: $4 \cdot 4 = 8 \cdot 2$, yet $4 \times 4$ and $8 \times 2$ differ at
   stage $2$ level $6$ ($48 \ne 44$ for $V_2$; $64 \ne 60$ on `opSetAtLevel`). -/
theorem lemma6_vp_boundary_collapse_counterexample
    (P22 : FivePointGridCoeffs 2 2) (P44 : FivePointGridCoeffs 4 4)
    (P88 : FivePointGridCoeffs 8 8) (P82 : FivePointGridCoeffs 8 2) :
    (opsAtLevelSum 6 (jacobiStageVExprs 2 2 P22 2) = 8 ∧ jacobiOpsVp 4 1 = 16 ∧ (8 : ℕ) ≠ 16) ∧
      (opsAtLevelSum 7 (jacobiStageVExprs 2 2 P22 2) = 6 ∧ jacobiOpsVp 4 2 = 8 ∧ (6 : ℕ) ≠ 8) ∧
      (opsAtLevelSum 6 (jacobiStageVExprs 4 4 P44 2) = 48 ∧ (48 : ℕ) < 64) ∧
      ((opSetAtLevel (jacobiGridQDetRep 4 4 P44 1) ParamTuple.empty 6).ncard ≤ 64 ∧
        jacobiStageTotalOps 16 2 1 = 80 ∧ (64 : ℕ) < 80) ∧
      ((opSetAtLevel (jacobiGridQDetRep 4 4 P44 1) ParamTuple.empty 11).ncard ≤ 66 ∧
        jacobiStageTotalOps 16 3 1 = 82 ∧ (66 : ℕ) < 82 ∧
        (opSetAtLevel (jacobiGridQDetRep 4 4 (distinctGridCoeffs 4 4) 1)
          ParamTuple.empty 11).ncard = 66) ∧
      ((opSetAtLevel (jacobiGridQDetRep 8 8 P88 1) ParamTuple.empty 11).ncard ≤ 296 ∧
        jacobiStageTotalOps 64 3 1 = 328 ∧ (296 : ℕ) < 328) ∧
      (4 * 4 = 8 * 2 ∧ opsAtLevelSum 6 (jacobiStageVExprs 4 4 P44 2) = 48 ∧
        opsAtLevelSum 6 (jacobiStageVExprs 8 2 P82 2) = 44 ∧ (48 : ℕ) ≠ 44 ∧
        (opSetAtLevel (jacobiGridQDetRep 4 4 (distinctGridCoeffs 4 4) 1)
          ParamTuple.empty 6).ncard = 64 ∧
        (opSetAtLevel (jacobiGridQDetRep 8 2 (distinctGridCoeffs 8 2) 1)
          ParamTuple.empty 6).ncard = 60 ∧ (64 : ℕ) ≠ 60) := by
  have hv {K J : ℕ} (P : FivePointGridCoeffs K J) (l : ℕ) (hK : 1 ≤ K) (hJ : 1 ≤ J)
      (hKJ : 2 ≤ K * J) (hl : l ∈ Finset.Icc 1 5) :
      opsAtLevelSum (5 + l) (jacobiStageVExprs K J P 2) = jacobiExactOpsVp K J 2 l :=
    opsAtLevelSum_jacobiStageVExprs P hK hJ hKJ (p := 2) (by decide) hl
  have hle {K J : ℕ} (P : FivePointGridCoeffs K J) (p : ℕ) (hK : 1 ≤ K) (hJ : 1 ≤ J)
      (hKJ : 2 ≤ K * J) (hp : 1 ≤ p) :
      (opSetAtLevel (jacobiGridQDetRep K J P 1) ParamTuple.empty (5 * (p - 1) + 1)).ncard ≤
        jacobiExactStageTotalOps K J p 1 :=
    ncard_opSetAtLevel_jacobiGridQDetRep_le P 1 hK hJ hKJ (l := 1) hp (by decide)
  have heq {K J : ℕ} (hK : 1 ≤ K) (hJ : 1 ≤ J) (hKJ : 2 ≤ K * J) (p : ℕ) (hp : 1 ≤ p) :
      (opSetAtLevel (jacobiGridQDetRep K J (distinctGridCoeffs K J) 1)
        ParamTuple.empty (5 * (p - 1) + 1)).ncard = jacobiExactStageTotalOps K J p 1 :=
    ncard_opSetAtLevel_jacobiGridQDetRep_eq_of_distinct
      (pairwiseDistinctGridCoeffs_distinctGridCoeffs K J) 1 hK hJ hKJ (l := 1) hp (by decide)
  have hv22_1 : opsAtLevelSum 6 (jacobiStageVExprs 2 2 P22 2) = 8 := by
    simpa [jacobiExactOpsVp] using hv P22 1 (by decide) (by decide) (by decide) (by decide)
  have hv22_2 : opsAtLevelSum 7 (jacobiStageVExprs 2 2 P22 2) = 6 := by
    simpa [jacobiExactOpsVp] using hv P22 2 (by decide) (by decide) (by decide) (by decide)
  have hv44 : opsAtLevelSum 6 (jacobiStageVExprs 4 4 P44 2) = 48 := by
    simpa [jacobiExactOpsVp] using hv P44 1 (by decide) (by decide) (by decide) (by decide)
  have hv82 : opsAtLevelSum 6 (jacobiStageVExprs 8 2 P82 2) = 44 := by
    simpa [jacobiExactOpsVp] using hv P82 1 (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨hv22_1, by decide, by decide⟩, ⟨hv22_2, by decide, by decide⟩, ⟨hv44, by decide⟩,
    ⟨?_, by decide, by decide⟩, ⟨?_, by decide, by decide, ?_⟩, ⟨?_, by decide, by decide⟩,
    ⟨by decide, hv44, hv82, by decide, ?_, ?_, by decide⟩⟩
  · simpa [jacobiExactStageTotalOps, jacobiExactOpsVp, jacobiExactOuterOpsVPrev] using
      hle P44 2 (by decide) (by decide) (by decide) (by decide)
  · simpa [jacobiExactStageTotalOps, jacobiExactOpsVp, jacobiExactOuterOpsVPrev,
      jacobiExactOuterOpsVEarlier] using hle P44 3 (by decide) (by decide) (by decide) (by decide)
  · simpa [jacobiExactStageTotalOps, jacobiExactOpsVp, jacobiExactOuterOpsVPrev,
      jacobiExactOuterOpsVEarlier] using heq (K := 4) (J := 4)
        (by decide) (by decide) (by decide) 3 (by decide)
  · simpa [jacobiExactStageTotalOps, jacobiExactOpsVp, jacobiExactOuterOpsVPrev,
      jacobiExactOuterOpsVEarlier] using hle P88 3 (by decide) (by decide) (by decide) (by decide)
  · simpa [jacobiExactStageTotalOps, jacobiExactOpsVp, jacobiExactOuterOpsVPrev] using
      heq (K := 4) (J := 4) (by decide) (by decide) (by decide) 2 (by decide)
  · simpa [jacobiExactStageTotalOps, jacobiExactOpsVp, jacobiExactOuterOpsVPrev] using
      heq (K := 8) (J := 2) (by decide) (by decide) (by decide) 2 (by decide)

/-- Counterexample witnessing non-power-of-two `doublingChain` rounding discrepancies in Lemma 6
(`\label{l:nol+}`, Statements 2–3) and Lemma 7 (`\label{l:p23}`, stage bounds):
1. On $KJ = 7$, $v^1$ executes $2 \ne 1$ ops at level $10$ and $1 \ne 0$ ops at level $11$
   (stage $3$).
2. On $KJ = 13$, $v^1$ executes $2 \ne 1$ ops at level $11$.
3. On $KJ = 255$, $v^1$ executes $32 \ne 31$ ops at level $11$ and $1 \ne 0$ ops at level $16$
   (stage $4$). -/
theorem lemma6_7_nonpow2_doubling_counterexample
    (P7 : FivePointGridCoeffs 7 1) (P13 : FivePointGridCoeffs 13 1)
    (P255 : FivePointGridCoeffs 255 1) (ε : ℝ) :
    (opsAtLevel 10 (jacobiVExpr 7 1 P7 ε 1) = 2 ∧ jacobiOpsVPrev 7 5 = 1 ∧ (2 : ℕ) ≠ 1) ∧
      (opsAtLevel 11 (jacobiVExpr 7 1 P7 ε 1) = 1 ∧ jacobiOpsVEarlier 7 2 1 = 0 ∧ (1 : ℕ) ≠ 0) ∧
      (opsAtLevel 11 (jacobiVExpr 13 1 P13 ε 1) = 2 ∧
        jacobiOpsVEarlier 13 2 1 = 1 ∧ (2 : ℕ) ≠ 1) ∧
      (opsAtLevel 11 (jacobiVExpr 255 1 P255 ε 1) = 32 ∧
        jacobiOpsVEarlier 255 2 1 = 31 ∧ (32 : ℕ) ≠ 31) ∧
      (opsAtLevel 16 (jacobiVExpr 255 1 P255 ε 1) = 1 ∧
        jacobiOpsVEarlier 255 3 1 = 0 ∧ (1 : ℕ) ≠ 0) := by
  have hE {K J : ℕ} (P : FivePointGridCoeffs K J) (p t : ℕ) (hKJ : 2 ≤ K * J) (hp : 3 ≤ p)
      (ht2 : 2 ≤ t) (htp : t ≤ p - 1) :
      opsAtLevel (5 * (p - 1) + 1) (jacobiVExpr K J P ε (p - t)) =
        (K * J + 2 ^ (5 * t + 1 - 9) - 1) / 2 ^ (5 * t + 1 - 8) := by
    simpa [jacobiExactOuterOpsVEarlier, ht2] using
      opsAtLevel_jacobiVExpr_earlier_general P ε hKJ (l := 1) hp ht2 htp (by decide)
  refine ⟨⟨?_, by decide, by decide⟩,
    ⟨hE P7 3 2 (by decide) (by decide) (by decide) (by decide), by decide, by decide⟩,
    ⟨hE P13 3 2 (by decide) (by decide) (by decide) (by decide), by decide, by decide⟩,
    ⟨hE P255 3 2 (by decide) (by decide) (by decide) (by decide), by decide, by decide⟩,
    ⟨hE P255 4 3 (by decide) (by decide) (by decide) (by decide), by decide, by decide⟩⟩
  simpa [jacobiExactOuterOpsVPrev] using opsAtLevel_jacobiVExpr_vPrev_general P7 ε
    (by decide) (p := 2) (l := 5) (by decide) (by decide)

end Papers.arxiv_2207_11915

end
