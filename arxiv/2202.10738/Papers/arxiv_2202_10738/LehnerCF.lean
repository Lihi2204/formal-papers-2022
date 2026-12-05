module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Duverney, Iekata Shiokawa,
   "Irrationality exponents of semi-regular continued fractions", arXiv:2202.10738,
   https://arxiv.org/abs/2202.10738. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import Papers.arxiv_2202_10738.Convergence

import Mathlib.Algebra.ContinuedFractions.TerminatedStable
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Lehner Continued Fractions and Irrationality Exponents

Formalizes Section 4 (, `main.tex:696-1224`) of Daniel Duverney and Iekata
Shiokawa, *"Irrationality exponents of semi-regular continued fractions"* (`arXiv:2202.10738`):

1. **State transitions and block reductions** (`main.tex:700-897`): the four LCF pair transitions
   (`lcf_step_transition`), finite pair-list evaluation `srcfPairEval`, the step identity
   `lcf_step_reduce`, negative-two run reduction `lcf_negTwo_block_reduce`, and the full block
   transformation `(\ref{Transf2})` (`lcf_block_reduce`).
2. **Block-parametrized LCF and RCF conversion** (`main.tex:718-805`, `898-1158`): explicit block
   sequences `lehnerBlockA`, `lehnerBlockB`, their `IsLCF` admissibility, the RCF image sequence
   `lehnerToRcfSeq`, cumulative indices `lehnerT`, exact value agreement
   `lehnerBlockVal_eq_ofContFract`, and the irrationality exponent formula `(\ref{Yes1})`
   (`irrationalityExponent_lehnerBlock`).
3. **General `IsLCF` dichotomy** (`main.tex:715-718`): sharp classification `isLCF_dichotomy`
   separating eventually all-ones LCFs (which have `μ = 2`) from LCFs with infinitely many
   `(2, -1)` transitions (which admit `(l, m)` block decompositions and satisfy `(\ref{Yes1})`),
   together with the concrete all-ones counterexample `not_lcf_block_inf_neg_of_all_ones`.
4. **Example `(\ref{ExAlpha1})`, `(\ref{Mu1})`, and `Theorem \ref{ThSec4}`** (`main.tex:1159-1223`):
   the specialization `l = 0` (`exAlphaA`, `exAlphaB`), its irrationality exponent formula
   `(\ref{Mu1})`, and the realization of every exponent `s > 2`.

## Main declarations

- `Papers.arxiv_2202_10738.lcf_step_transition`: four transition laws for consecutive `(a_n, b_n)`
  pairs in `IsLCF`.
- `Papers.arxiv_2202_10738.srcfPairEval`, `Papers.arxiv_2202_10738.lcf_step_reduce`,
  `Papers.arxiv_2202_10738.lcf_negTwo_block_reduce`,
  `Papers.arxiv_2202_10738.lcf_block_reduce`: finite pair-list evaluation and `(\ref{Transf2})`.
- `Papers.arxiv_2202_10738.lehnerBlockA`, `Papers.arxiv_2202_10738.lehnerBlockB`,
  `Papers.arxiv_2202_10738.lehnerToRcfSeq`, `Papers.arxiv_2202_10738.lehnerT`,
  `Papers.arxiv_2202_10738.lehnerBlockVal_eq_ofContFract`,
  `Papers.arxiv_2202_10738.irrationalityExponent_lehnerBlock`: LCF-to-RCF conversion and
  `(\ref{Yes1})`.
- `Papers.arxiv_2202_10738.isLCF_dichotomy`,
  `Papers.arxiv_2202_10738.not_lcf_block_inf_neg_of_all_ones`: general `IsLCF` block
  decomposition dichotomy and all-ones counterexample.
- `Papers.arxiv_2202_10738.exAlphaA`, `Papers.arxiv_2202_10738.exAlphaB`,
  `Papers.arxiv_2202_10738.irrationalityExponent_exAlpha`,
  `Papers.arxiv_2202_10738.exists_exAlpha_irrationalityExponent_eq`: `(\ref{ExAlpha1})`,
  `(\ref{Mu1})`, and `Theorem \ref{ThSec4}`.

## Source correspondence

- `main.tex`, Section 4 (, lines 696–1224):
  transitions (`main.tex:701-714`), block form (`main.tex:715-805`), `(\ref{Transf2})`
  (`main.tex:807-897`), `(\ref{Yes1})` (`main.tex:898-1158`), `(\ref{ExAlpha1})` and `(\ref{Mu1})`
  (`main.tex:1159-1213`), and `Theorem \ref{ThSec4}` (`main.tex:1214-1223`).

## Formalization Notes

- In `main.tex:715-718`, the block decomposition `α = 1 + β` or `α = 2 - β` with infinitely many
  `(-1, 2)`/`(-1, 1)` blocks is deduced solely from having infinitely many `n` with `b_n = 1`.
  An LCF whose transitions are eventually all `(1, 1)`—for instance the golden-ratio LCF
  `(b₀, a, b) = (1, 1, 1)` (`not_lcf_block_inf_neg_of_all_ones`)—satisfies `IsLCF` while having
  finitely many `(2, -1)` steps and no block representation `1 + β` or `2 - β` (its irrationality
  exponent is `2`, handled in the first branch of `isLCF_dichotomy`).
-/

public section

namespace Papers.arxiv_2202_10738

open Filter
open scoped ENNReal Topology

/-! ### State transitions and algebraic block reductions (`main.tex:700-897`) -/

/-- The four state transitions for consecutive pairs `(a n, b n)` and `(a (n + 1), b (n + 1))`
in any Lehner continued fraction `IsLCF b₀ a b` (`main.tex:701-714`). -/
theorem lcf_step_transition {b₀ : ℤ} {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsLCF b₀ a b) (n : ℕ) :
    ((a n = 1 ∧ b n = 1) →
      (a (n + 1) = 1 ∧ b (n + 1) = 1) ∨ (a (n + 1) = 1 ∧ b (n + 1) = 2)) ∧
    ((a n = 1 ∧ b n = 2) →
      (a (n + 1) = -1 ∧ b (n + 1) = 1) ∨ (a (n + 1) = -1 ∧ b (n + 1) = 2)) ∧
    ((a n = -1 ∧ b n = 1) →
      (a (n + 1) = 1 ∧ b (n + 1) = 1) ∨ (a (n + 1) = 1 ∧ b (n + 1) = 2)) ∧
    ((a n = -1 ∧ b n = 2) →
      (a (n + 1) = -1 ∧ b (n + 1) = 1) ∨ (a (n + 1) = -1 ∧ b (n + 1) = 2)) := by
  have hstep : ∀ k, (b k = 1 ∧ a (k + 1) = 1) ∨ (b k = 2 ∧ a (k + 1) = -1) :=
    ((isLCF_def _ _ _).mp h).2.1
  refine ⟨fun ⟨_, hb⟩ ↦ ?_, fun ⟨_, hb⟩ ↦ ?_, fun ⟨_, hb⟩ ↦ ?_, fun ⟨_, hb⟩ ↦ ?_⟩
  · rcases hstep n with ⟨_, ha1⟩ | ⟨hb2, _⟩
    · rcases hstep (n + 1) with ⟨hb1, _⟩ | ⟨hb2, _⟩
      · exact Or.inl ⟨ha1, hb1⟩
      · exact Or.inr ⟨ha1, hb2⟩
    · omega
  · rcases hstep n with ⟨hb1, _⟩ | ⟨_, ha1⟩
    · omega
    · rcases hstep (n + 1) with ⟨hb1, _⟩ | ⟨hb2, _⟩
      · exact Or.inl ⟨ha1, hb1⟩
      · exact Or.inr ⟨ha1, hb2⟩
  · rcases hstep n with ⟨_, ha1⟩ | ⟨hb2, _⟩
    · rcases hstep (n + 1) with ⟨hb1, _⟩ | ⟨hb2, _⟩
      · exact Or.inl ⟨ha1, hb1⟩
      · exact Or.inr ⟨ha1, hb2⟩
    · omega
  · rcases hstep n with ⟨hb1, _⟩ | ⟨_, ha1⟩
    · omega
    · rcases hstep (n + 1) with ⟨hb1, _⟩ | ⟨hb2, _⟩
      · exact Or.inl ⟨ha1, hb1⟩
      · exact Or.inr ⟨ha1, hb2⟩

/-- Evaluation of a finite generalized continued fraction pair list `[(a₁, b₁), …, (aₖ, bₖ)]`
with real tail `t` (`a₁ / (b₁ + a₂ / (b₂ + … + t))`). -/
noncomputable def srcfPairEval : List (ℤ × ℝ) → ℝ → ℝ
  | [], t => t
  | (a, b) :: rest, t => (a : ℝ) / (b + srcfPairEval rest t)

/-- Definitional equation for `srcfPairEval`. -/
theorem srcfPairEval_def (l : List (ℤ × ℝ)) (t : ℝ) :
    srcfPairEval l t =
      match l with
      | [] => t
      | (a, b) :: rest => (a : ℝ) / (b + srcfPairEval rest t) := by
  cases l <;> rfl

/-- Base case `srcfPairEval [] t = t`. -/
@[simp, grind =]
theorem srcfPairEval_nil (t : ℝ) : srcfPairEval [] t = t := by
  rfl

/-- Step equation `srcfPairEval ((a, b) :: rest) t = a / (b + srcfPairEval rest t)`. -/
@[simp, grind =]
theorem srcfPairEval_cons (a : ℤ) (b : ℝ) (rest : List (ℤ × ℝ)) (t : ℝ) :
    srcfPairEval ((a, b) :: rest) t = (a : ℝ) / (b + srcfPairEval rest t) := by
  rfl

/-- Concatenation compatibility `srcfPairEval (u ++ v) t = srcfPairEval u (srcfPairEval v t)`. -/
theorem srcfPairEval_append (u v : List (ℤ × ℝ)) (t : ℝ) :
    srcfPairEval (u ++ v) t = srcfPairEval u (srcfPairEval v t) := by
  induction u with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp [ih]

/-- When all entries of `u : List ℕ` are nonnegative, `srcfPairEval` of `(1, (n : ℝ))` pairs with
tail `t ≥ 0` is nonnegative. -/
private lemma srcfPairEval_one_nat_nonneg (u : List ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ srcfPairEval (u.map fun n : ℕ ↦ ((1 : ℤ), (n : ℝ))) t := by
  induction u with
  | nil => simpa using ht
  | cons a rest ih =>
    simp only [List.map_cons, srcfPairEval_cons, Int.cast_one]
    positivity

/-- Identification of finite prefix evaluation `srcfPairEval` with `(srcfGCF 0 a b).convs' k`. -/
theorem srcfPairEval_range_eq_convs' (k : ℕ) (a : ℕ → ℤ) (b : ℕ → ℕ) :
    srcfPairEval ((List.range k).map fun i ↦ (a i, (b i : ℝ))) 0 =
      (srcfGCF 0 a b).convs' k := by
  induction k generalizing a b with
  | zero => simp [GenContFract.convs']
  | succ m ih =>
    have hrange : (List.range (m + 1)).map (fun i ↦ (a i, (b i : ℝ))) =
        (a 0, (b 0 : ℝ)) ::
          (List.range m).map (fun i ↦ (a (i + 1), (b (i + 1) : ℝ))) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    have hs : (srcfGCF 0 a b).s.head = some ⟨(a 0 : ℝ), (b 0 : ℝ)⟩ :=
      srcfGCF_s_get? 0 a b 0
    have hconvs'_succ :
        (srcfGCF 0 a b).convs' (m + 1) =
          (a 0 : ℝ) /
            ((b 0 : ℝ) +
              (srcfGCF 0 (fun i ↦ a (i + 1)) (fun i ↦ b (i + 1))).convs' m) := by
      rw [GenContFract.convs', GenContFract.convs'Aux_succ_some hs, srcfGCF_h, Int.cast_zero,
        zero_add, srcfGCF_s_tail 0 0 a b]
      dsimp only
      congr 2
      rw [GenContFract.convs', srcfGCF_h, Int.cast_zero, zero_add]
    rw [hrange, srcfPairEval_cons, ih (fun i ↦ a (i + 1)) (fun i ↦ b (i + 1)), hconvs'_succ]

/-- Elementary two-step reduction (`main.tex:807-824`):
`1 / (y + (-1) / (1 + 1 / x)) = 1 / ((y - 1) + 1 / (1 + x))` whenever `x ≠ 0` and `1 + x ≠ 0`. -/
theorem lcf_step_reduce {x : ℝ} (y : ℝ) (hx : x ≠ 0) (hx1 : 1 + x ≠ 0) :
    (1 : ℝ) / (y + (-1 : ℝ) / (1 + 1 / x)) = 1 / ((y - 1) + 1 / (1 + x)) := by
  have h1x_eq : (1 : ℝ) + 1 / x = (1 + x) / x := by
    field_simp [hx]
    ring
  have hneg : (-1 : ℝ) / ((1 + x) / x) = -1 + 1 / (1 + x) := by
    field_simp [hx, hx1]
    ring
  rw [h1x_eq, hneg]
  congr 1
  ring

private lemma srcfPairEval_negTwo_tail (m : ℕ) {x : ℝ} (hx : 0 < x) :
    srcfPairEval (List.replicate m (-1, 2) ++ [(-1, 1)]) (1 / x) =
      -1 + 1 / ((m : ℝ) + 1 + x) := by
  induction m with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, srcfPairEval_cons, srcfPairEval_nil,
      Int.cast_neg, Int.cast_one, Nat.cast_zero, zero_add]
    have hx1 : 1 + x ≠ 0 := by linarith
    have hx0 : x ≠ 0 := hx.ne'
    have h1x : 1 + 1 / x ≠ 0 := by positivity
    field_simp
    ring
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, srcfPairEval_cons, ih]
    have hkx : (k : ℝ) + 1 + x ≠ 0 := by positivity
    have hsum : (2 : ℝ) + (-1 + 1 / ((k : ℝ) + 1 + x)) = 1 + 1 / ((k : ℝ) + 1 + x) := by ring
    have hden : (1 : ℝ) + 1 / ((k : ℝ) + 1 + x) ≠ 0 := by positivity
    have hks : ((k + 1 : ℕ) : ℝ) + 1 + x ≠ 0 := by positivity
    rw [hsum, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- Negative-two block reduction (`main.tex:826-853`): for all `m : ℕ` and `0 < x`,
`1/2 + (-1/2)^m + (-1/1) + 1/x = 1 / (1 + 1 / (m + 1 + x))`. -/
theorem lcf_negTwo_block_reduce (m : ℕ) {x : ℝ} (hx : 0 < x) :
    srcfPairEval ((1, 2) :: List.replicate m (-1, 2) ++ [(-1, 1)]) (1 / x) =
      1 / (1 + 1 / ((m : ℝ) + 1 + x)) := by
  rw [List.cons_append, srcfPairEval_cons, srcfPairEval_negTwo_tail m hx]
  simp only [Int.cast_one]
  ring_nf

/-- Full LCF block reduction `(\ref{Transf2})` (`main.tex:855-897`): for all `l, m : ℕ` and `0 < x`,
`l` copies of `(1, 1)`, then `(1, 2)`, `m` copies of `(-1, 2)`, `(-1, 1)`, with tail `1 / x`
equals `l + 1` copies of `(1, 1)` with tail `1 / (m + 1 + x)`. -/
theorem lcf_block_reduce (l m : ℕ) {x : ℝ} (hx : 0 < x) :
    srcfPairEval
        (List.replicate l (1, 1) ++ (1, 2) :: List.replicate m (-1, 2) ++ [(-1, 1)])
        (1 / x) =
      srcfPairEval (List.replicate (l + 1) (1, 1)) (1 / ((m : ℝ) + 1 + x)) := by
  have h1 : List.replicate l (1, (1 : ℝ)) ++ (1, 2) :: List.replicate m (-1, 2) ++ [(-1, 1)] =
      List.replicate l (1, 1) ++ ((1, 2) :: List.replicate m (-1, 2) ++ [(-1, 1)]) := by
    simp [List.append_assoc]
  have h2 : List.replicate (l + 1) ((1 : ℤ), (1 : ℝ)) =
      List.replicate l (1, 1) ++ [(1, 1)] := by
    rw [List.replicate_succ']
  rw [h1, h2, srcfPairEval_append, lcf_negTwo_block_reduce m hx]
  conv_rhs => rw [srcfPairEval_append]
  simp

private lemma srcfPairEval_negTwo_tail_zero (m : ℕ) :
    srcfPairEval (List.replicate m (-1, 2) ++ [(-1, 1)]) 0 = -1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, srcfPairEval_cons, ih]
    norm_num

private lemma lcf_block_reduce_zero (l m : ℕ) :
    srcfPairEval
        (List.replicate l (1, 1) ++ (1, 2) :: List.replicate m (-1, 2) ++ [(-1, 1)]) 0 =
      srcfPairEval (List.replicate (l + 1) (1, 1)) 0 := by
  have h1 : List.replicate l (1, (1 : ℝ)) ++ (1, 2) :: List.replicate m (-1, 2) ++ [(-1, 1)] =
      List.replicate l (1, 1) ++ ((1, 2) :: List.replicate m (-1, 2) ++ [(-1, 1)]) := by
    simp [List.append_assoc]
  have h2 : List.replicate (l + 1) ((1 : ℤ), (1 : ℝ)) =
      List.replicate l (1, 1) ++ [(1, 1)] := by
    rw [List.replicate_succ']
  rw [h1, h2, srcfPairEval_append]
  conv_rhs => rw [srcfPairEval_append]
  rw [List.cons_append, srcfPairEval_cons, srcfPairEval_negTwo_tail_zero m]
  norm_num

/-! ### Block-parametrized LCF sequences and RCF transformation (`main.tex:718-805`, `898-1158`) -/

/-- Auxiliary block seeker for `(l, m)`: starting from block `k` at local offset `n`, returns the
`(a, b)` pair in block `k` (`l k` copies of `(1, 1)`, then `(1, 2)`, `m k` copies of `(-1, 2)`,
then `(-1, 1)`), advancing to block `k + 1` once `n ≥ l k + m k + 2`. -/
def lehnerBlockPairFrom (l m : ℕ → ℕ) (k n : ℕ) : ℤ × ℕ :=
  if n < l k + m k + 2 then
    if n < l k then (1, 1)
    else if n = l k then (1, 2)
    else if n ≤ l k + m k then (-1, 2)
    else (-1, 1)
  else lehnerBlockPairFrom l m (k + 1) (n - (l k + m k + 2))
termination_by n
decreasing_by
  have : 0 < l k + m k + 2 := by omega
  omega

/-- Definitional recurrence equation for `lehnerBlockPairFrom`. -/
theorem lehnerBlockPairFrom_def (l m : ℕ → ℕ) (k n : ℕ) :
    lehnerBlockPairFrom l m k n =
      if n < l k + m k + 2 then
        if n < l k then (1, 1)
        else if n = l k then (1, 2)
        else if n ≤ l k + m k then (-1, 2)
        else (-1, 1)
      else lehnerBlockPairFrom l m (k + 1) (n - (l k + m k + 2)) := by
  rw [lehnerBlockPairFrom]

/-- Partial-numerator sequence `lehnerBlockA l m` (`main.tex:718-805`), where block `k` consists of
`l k` copies of `(1, 1)`, `(1, 2)`, `m k` copies of `(-1, 2)`, and `(-1, 1)`. -/
def lehnerBlockA (l m : ℕ → ℕ) (n : ℕ) : ℤ :=
  (lehnerBlockPairFrom l m 0 n).1

/-- Definitional formula for `lehnerBlockA`. -/
theorem lehnerBlockA_def (l m : ℕ → ℕ) (n : ℕ) :
    lehnerBlockA l m n = (lehnerBlockPairFrom l m 0 n).1 := by
  rfl

/-- Partial-denominator sequence `lehnerBlockB l m` (`main.tex:718-805`), where block `k` consists
of `l k` copies of `(1, 1)`, `(1, 2)`, `m k` copies of `(-1, 2)`, and `(-1, 1)`. -/
def lehnerBlockB (l m : ℕ → ℕ) (n : ℕ) : ℕ :=
  (lehnerBlockPairFrom l m 0 n).2

/-- Definitional formula for `lehnerBlockB`. -/
theorem lehnerBlockB_def (l m : ℕ → ℕ) (n : ℕ) :
    lehnerBlockB l m n = (lehnerBlockPairFrom l m 0 n).2 := by
  rfl

/-- Cumulative LCF block end index `n_k = ∑_{i < k} (l i + m i + 2)` (`main.tex:898`). -/
def lehnerBlockEnd (l m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => lehnerBlockEnd l m k + (l k + m k + 2)

/-- Definitional recurrence for `lehnerBlockEnd`. -/
theorem lehnerBlockEnd_def (l m : ℕ → ℕ) (k : ℕ) :
    lehnerBlockEnd l m k =
      match k with
      | 0 => 0
      | j + 1 => lehnerBlockEnd l m j + (l j + m j + 2) := by
  cases k <;> rfl

@[simp, grind =]
theorem lehnerBlockEnd_zero (l m : ℕ → ℕ) : lehnerBlockEnd l m 0 = 0 := by
  rfl

@[simp, grind =]
theorem lehnerBlockEnd_succ (l m : ℕ → ℕ) (k : ℕ) :
    lehnerBlockEnd l m (k + 1) = lehnerBlockEnd l m k + (l k + m k + 2) := by
  rfl

private lemma two_mul_le_lehnerBlockEnd (l m : ℕ → ℕ) (k : ℕ) :
    2 * k ≤ lehnerBlockEnd l m k := by
  induction k with
  | zero => simp
  | succ k ih => rw [lehnerBlockEnd_succ]; omega

private lemma lehnerBlockPairFrom_add_block (l m : ℕ → ℕ) (k n : ℕ) :
    lehnerBlockPairFrom l m 0 (lehnerBlockEnd l m k + n) = lehnerBlockPairFrom l m k n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hstep : lehnerBlockEnd l m (k + 1) + n =
        lehnerBlockEnd l m k + (l k + m k + 2 + n) := by
      rw [lehnerBlockEnd_succ]; omega
    rw [hstep, ih (l k + m k + 2 + n), lehnerBlockPairFrom_def]
    have hnot : ¬ (l k + m k + 2 + n < l k + m k + 2) := by omega
    simp [hnot]

private lemma lehnerBlockPairFrom_zero (l m : ℕ → ℕ) (k : ℕ) :
    (lehnerBlockPairFrom l m k 0).1 = 1 := by
  rw [lehnerBlockPairFrom_def]
  simp only [show 0 < l k + m k + 2 by omega, ↓reduceIte]
  split_ifs <;> omega

private lemma lehnerBlockPairFrom_step_isLCF (l m : ℕ → ℕ) :
    ∀ n k : ℕ,
      let p := lehnerBlockPairFrom l m k n
      let q := lehnerBlockPairFrom l m k (n + 1)
      (p.2 = 1 ∧ q.1 = 1) ∨ (p.2 = 2 ∧ q.1 = -1)
  | n, k => by
    by_cases hn : n < l k + m k + 2
    · by_cases h1 : n < l k
      · have hp : lehnerBlockPairFrom l m k n = (1, 1) := by
          rw [lehnerBlockPairFrom_def]
          simp only [hn, h1, ↓reduceIte]
        have hq : (lehnerBlockPairFrom l m k (n + 1)).1 = 1 := by
          rw [lehnerBlockPairFrom_def]
          simp only [show n + 1 < l k + m k + 2 by omega, ↓reduceIte]
          split_ifs <;> omega
        exact Or.inl ⟨by rw [hp], hq⟩
      · by_cases h2 : n = l k
        · subst h2
          have hp : lehnerBlockPairFrom l m k (l k) = (1, 2) := by
            rw [lehnerBlockPairFrom_def]
            simp only [show l k < l k + m k + 2 by omega, lt_irrefl, ↓reduceIte]
          have hq : (lehnerBlockPairFrom l m k (l k + 1)).1 = -1 := by
            rw [lehnerBlockPairFrom_def]
            simp only [show l k + 1 < l k + m k + 2 by omega,
              show ¬ (l k + 1 < l k) by omega, show l k + 1 ≠ l k by omega, ↓reduceIte]
            split_ifs <;> simp
          exact Or.inr ⟨by rw [hp], hq⟩
        · by_cases h3 : n ≤ l k + m k
          · have hp : lehnerBlockPairFrom l m k n = (-1, 2) := by
              rw [lehnerBlockPairFrom_def]
              simp only [hn, h1, h2, h3, ↓reduceIte]
            have hq : (lehnerBlockPairFrom l m k (n + 1)).1 = -1 := by
              rw [lehnerBlockPairFrom_def]
              simp only [show n + 1 < l k + m k + 2 by omega,
                show ¬ (n + 1 < l k) by omega, show n + 1 ≠ l k by omega, ↓reduceIte]
              split_ifs <;> simp
            exact Or.inr ⟨by rw [hp], hq⟩
          · have hp : lehnerBlockPairFrom l m k n = (-1, 1) := by
              rw [lehnerBlockPairFrom_def]
              simp only [hn, h1, h2, h3, ↓reduceIte]
            have hq : lehnerBlockPairFrom l m k (n + 1) = lehnerBlockPairFrom l m (k + 1) 0 := by
              rw [lehnerBlockPairFrom_def]
              have hnot : ¬ (n + 1 < l k + m k + 2) := by omega
              simp only [hnot, ↓reduceIte, show n + 1 - (l k + m k + 2) = 0 by omega]
            exact Or.inl ⟨by rw [hp], by rw [hq]; exact lehnerBlockPairFrom_zero l m (k + 1)⟩
    · have hp : lehnerBlockPairFrom l m k n =
          lehnerBlockPairFrom l m (k + 1) (n - (l k + m k + 2)) := by
        rw [lehnerBlockPairFrom_def]
        simp only [hn, ↓reduceIte]
      have hq : lehnerBlockPairFrom l m k (n + 1) =
          lehnerBlockPairFrom l m (k + 1) (n - (l k + m k + 2) + 1) := by
        rw [lehnerBlockPairFrom_def]
        have hnot : ¬ (n + 1 < l k + m k + 2) := by omega
        have hsub : n + 1 - (l k + m k + 2) = n - (l k + m k + 2) + 1 := by omega
        simp only [hnot, ↓reduceIte, hsub]
      have hlt : n - (l k + m k + 2) < n := by omega
      dsimp only
      rw [hp, hq]
      exact lehnerBlockPairFrom_step_isLCF l m (n - (l k + m k + 2)) (k + 1)
termination_by n => n

/-- The block sequence `(lehnerBlockA l m, lehnerBlockB l m)` with `b₀ = 1` satisfies `IsLCF`. -/
theorem isLCF_lehnerBlock (l m : ℕ → ℕ) :
    IsLCF 1 (lehnerBlockA l m) (lehnerBlockB l m) := by
  refine (isLCF_def _ _ _).mpr ⟨Or.inl ⟨rfl, ?_⟩, fun k ↦ ?_, fun N ↦ ?_⟩
  · rw [lehnerBlockA_def]
    exact lehnerBlockPairFrom_zero l m 0
  · simpa only [lehnerBlockA_def, lehnerBlockB_def] using
      lehnerBlockPairFrom_step_isLCF l m k 0
  · refine ⟨lehnerBlockEnd l m N + (l N + m N + 1), ?_, ?_⟩
    · have := two_mul_le_lehnerBlockEnd l m N
      omega
    · rw [lehnerBlockB_def, lehnerBlockPairFrom_add_block, lehnerBlockPairFrom_def]
      simp only [show l N + m N + 1 < l N + m N + 2 by omega, ↓reduceIte,
        show ¬ (l N + m N + 1 < l N) by omega, show l N + m N + 1 ≠ l N by omega,
        show ¬ (l N + m N + 1 ≤ l N + m N) by omega]

/-- Changing `a 0` from `1` to `-1` and `b₀` from `1` to `2` preserves `IsLCF`. -/
theorem isLCF_lehnerBlock_two (l m : ℕ → ℕ) :
    IsLCF 2 (fun | 0 => -1 | i + 1 => lehnerBlockA l m (i + 1)) (lehnerBlockB l m) := by
  obtain ⟨_, hstep, h1⟩ := (isLCF_def _ _ _).mp (isLCF_lehnerBlock l m)
  exact (isLCF_def _ _ _).mpr ⟨Or.inr ⟨rfl, rfl⟩, hstep, h1⟩

/-- Auxiliary seeker for `lehnerToRcfSeq`: segment `k` has `(if k = 0 then l 0 + 1 else l k)`
ones followed by `m k + 2`. -/
def lehnerRcfFrom (l m : ℕ → ℕ) (k n : ℕ) : ℕ :=
  if n < (if k = 0 then l 0 + 1 else l k) + 1 then
    if n < (if k = 0 then l 0 + 1 else l k) then 1 else m k + 2
  else lehnerRcfFrom l m (k + 1) (n - ((if k = 0 then l 0 + 1 else l k) + 1))
termination_by n
decreasing_by omega

/-- Definitional recurrence equation for `lehnerRcfFrom`. -/
theorem lehnerRcfFrom_def (l m : ℕ → ℕ) (k n : ℕ) :
    lehnerRcfFrom l m k n =
      if n < (if k = 0 then l 0 + 1 else l k) + 1 then
        if n < (if k = 0 then l 0 + 1 else l k) then 1 else m k + 2
      else lehnerRcfFrom l m (k + 1) (n - ((if k = 0 then l 0 + 1 else l k) + 1)) := by
  rw [lehnerRcfFrom]

/-- The transformed regular continued fraction partial-quotient sequence
`[1^{l 0 + 1}, m 0 + 2, 1^{l 1}, m 1 + 2, …]` (`main.tex:1149-1152`). -/
def lehnerToRcfSeq (l m : ℕ → ℕ) (n : ℕ) : ℕ :=
  lehnerRcfFrom l m 0 n

/-- Definitional formula for `lehnerToRcfSeq`. -/
theorem lehnerToRcfSeq_def (l m : ℕ → ℕ) (n : ℕ) :
    lehnerToRcfSeq l m n = lehnerRcfFrom l m 0 n := by
  rfl

/-- Partial sums `t_k = l_0 + … + l_{k-1} + k` (`main.tex:1154`), giving the `0`-based index
`lehnerT l (k + 1)` of `m k + 2` in `lehnerToRcfSeq l m`. -/
def lehnerT (l : ℕ → ℕ) (k : ℕ) : ℕ :=
  (∑ i ∈ Finset.range k, l i) + k

/-- Definitional formula for `lehnerT`. -/
theorem lehnerT_def (l : ℕ → ℕ) (k : ℕ) :
    lehnerT l k = (∑ i ∈ Finset.range k, l i) + k := by
  rfl

@[simp, grind =]
theorem lehnerT_zero (l : ℕ → ℕ) : lehnerT l 0 = 0 := by
  simp [lehnerT_def]

@[simp, grind =]
theorem lehnerT_succ (l : ℕ → ℕ) (k : ℕ) :
    lehnerT l (k + 1) = lehnerT l k + l k + 1 := by
  simp [lehnerT_def, Finset.sum_range_succ]
  omega

private lemma strictMono_lehnerT_succ (l : ℕ → ℕ) :
    StrictMono (fun k ↦ lehnerT l (k + 1)) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    conv_rhs => rw [lehnerT_succ]
    omega

private def rcfSegStart (l : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => rcfSegStart l k + (if k = 0 then l 0 + 1 else l k) + 1

private lemma rcfSegStart_eq_lehnerT_succ (l : ℕ → ℕ) (k : ℕ) :
    rcfSegStart l (k + 1) = lehnerT l (k + 1) + 1 := by
  induction k with
  | zero => simp [rcfSegStart]
  | succ k ih =>
    rw [rcfSegStart, ih]
    conv_rhs => rw [lehnerT_succ]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    omega

private lemma lehnerRcfFrom_add_segStart (l m : ℕ → ℕ) (k n : ℕ) :
    lehnerRcfFrom l m 0 (rcfSegStart l k + n) = lehnerRcfFrom l m k n := by
  induction k generalizing n with
  | zero => simp [rcfSegStart]
  | succ k ih =>
    have hstep : rcfSegStart l (k + 1) + n =
        rcfSegStart l k + ((if k = 0 then l 0 + 1 else l k) + 1 + n) := by
      rw [rcfSegStart]; omega
    rw [hstep, ih ((if k = 0 then l 0 + 1 else l k) + 1 + n), lehnerRcfFrom_def]
    have hnot : ¬ ((if k = 0 then l 0 + 1 else l k) + 1 + n <
        (if k = 0 then l 0 + 1 else l k) + 1) := by omega
    simp [hnot]

/-- At index `lehnerT l (k + 1)`, `lehnerToRcfSeq l m` equals `m k + 2`. -/
@[grind =]
theorem lehnerToRcfSeq_lehnerT (l m : ℕ → ℕ) (k : ℕ) :
    lehnerToRcfSeq l m (lehnerT l (k + 1)) = m k + 2 := by
  have hpos : lehnerT l (k + 1) = rcfSegStart l k + (if k = 0 then l 0 + 1 else l k) := by
    cases k with
    | zero => simp [rcfSegStart]
    | succ j =>
      rw [rcfSegStart_eq_lehnerT_succ, lehnerT_succ]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      omega
  rw [lehnerToRcfSeq_def, hpos, lehnerRcfFrom_add_segStart, lehnerRcfFrom_def]
  simp

private lemma lehnerRcfFrom_spec (l m : ℕ → ℕ) :
    ∀ n k : ℕ,
      1 ≤ lehnerRcfFrom l m k n ∧
        (lehnerRcfFrom l m k n = 1 ∨ ∃ j ≥ k, rcfSegStart l k + n = lehnerT l (j + 1))
  | n, k => by
    have hidx : lehnerT l (k + 1) = rcfSegStart l k + (if k = 0 then l 0 + 1 else l k) := by
      cases k with
      | zero => simp [rcfSegStart]
      | succ j =>
        rw [rcfSegStart_eq_lehnerT_succ, lehnerT_succ]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        omega
    rw [lehnerRcfFrom_def]
    by_cases hn : n < (if k = 0 then l 0 + 1 else l k) + 1
    · simp only [hn, ↓reduceIte]
      by_cases h1 : n < if k = 0 then l 0 + 1 else l k
      · simp only [h1, ↓reduceIte]
        exact ⟨le_rfl, by simp⟩
      · have heq : n = if k = 0 then l 0 + 1 else l k := by omega
        simp only [h1, ↓reduceIte]
        exact ⟨by omega, Or.inr ⟨k, le_rfl, by rw [hidx, heq]⟩⟩
    · simp only [hn, ↓reduceIte]
      have hlt : n - ((if k = 0 then l 0 + 1 else l k) + 1) < n := by omega
      obtain ⟨h1, h2⟩ :=
        lehnerRcfFrom_spec l m (n - ((if k = 0 then l 0 + 1 else l k) + 1)) (k + 1)
      refine ⟨h1, h2.imp_right fun ⟨j, hj, hpos⟩ ↦ ⟨j, by omega, ?_⟩⟩
      rw [← hpos, rcfSegStart]
      omega
termination_by n => n

/-- Every partial quotient of `lehnerToRcfSeq l m` is at least `1`. -/
theorem one_le_lehnerToRcfSeq (l m : ℕ → ℕ) (n : ℕ) : 1 ≤ lehnerToRcfSeq l m n :=
  (lehnerRcfFrom_spec l m n 0).1

/-- Off the sequence `lehnerT l (k + 1)`, every partial quotient of `lehnerToRcfSeq l m` equals
`1`. -/
theorem lehnerToRcfSeq_eq_one_of_ne (l m : ℕ → ℕ) {n : ℕ}
    (hn : ∀ k : ℕ, n ≠ lehnerT l (k + 1)) :
    lehnerToRcfSeq l m n = 1 := by
  rcases (lehnerRcfFrom_spec l m n 0).2 with h1 | ⟨k, _, hk⟩
  · exact h1
  · exfalso
    simp only [rcfSegStart, zero_add] at hk
    exact hn k hk

private def lehnerBlockPairs (l m : ℕ → ℕ) (k : ℕ) : List (ℤ × ℝ) :=
  List.replicate (l k) (1, 1) ++ (1, 2) :: List.replicate (m k) (-1, 2) ++ [(-1, 1)]

private lemma map_range_lehnerBlockFrom (l m : ℕ → ℕ) (k : ℕ) :
    (List.range (l k + m k + 2)).map (fun i ↦
        ((lehnerBlockPairFrom l m k i).1, ((lehnerBlockPairFrom l m k i).2 : ℝ))) =
      lehnerBlockPairs l m k := by
  dsimp only [lehnerBlockPairs]
  have hlen : ((List.range (l k + m k + 2)).map (fun i ↦
        ((lehnerBlockPairFrom l m k i).1, ((lehnerBlockPairFrom l m k i).2 : ℝ)))).length =
      (List.replicate (l k) ((1 : ℤ), (1 : ℝ)) ++
        (1, 2) :: List.replicate (m k) (-1, 2) ++ [(-1, 1)]).length := by
    simp
    omega
  refine List.ext_getElem hlen fun i hi _ ↦ ?_
  have hik : i < l k + m k + 2 := by simpa using hi
  rw [List.getElem_map, List.getElem_range, lehnerBlockPairFrom_def]
  simp only [hik, ↓reduceIte]
  have h1 : (List.replicate (l k) ((1 : ℤ), (1 : ℝ))).length = l k := List.length_replicate
  have hpref :
      (List.replicate (l k) ((1 : ℤ), (1 : ℝ)) ++
        (1, 2) :: List.replicate (m k) (-1, 2)).length = l k + m k + 1 := by
    simp
    omega
  rcases Nat.lt_trichotomy i (l k) with hlt | rfl | hgt
  · have hi0 : i < (List.replicate (l k) ((1 : ℤ), (1 : ℝ)) ++
        (1, 2) :: List.replicate (m k) (-1, 2)).length := by omega
    have hi1 : i < (List.replicate (l k) ((1 : ℤ), (1 : ℝ))).length := by omega
    simp only [hlt, ↓reduceIte]
    rw [List.getElem_append_left hi0, List.getElem_append_left hi1, List.getElem_replicate]
    simp
  · have hi0 : l k < (List.replicate (l k) ((1 : ℤ), (1 : ℝ)) ++
        (1, 2) :: List.replicate (m k) (-1, 2)).length := by omega
    simp only [lt_irrefl, ↓reduceIte]
    rw [List.getElem_append_left hi0, List.getElem_append_right (by omega)]
    simp [h1]
  · by_cases hm : i ≤ l k + m k
    · have hi0 : i < (List.replicate (l k) ((1 : ℤ), (1 : ℝ)) ++
          (1, 2) :: List.replicate (m k) (-1, 2)).length := by omega
      have hi1 : ¬ (i < l k) := by omega
      have hi2 : i ≠ l k := by omega
      simp only [hi1, ↓reduceIte, hi2, hm]
      rcases Nat.exists_eq_add_of_le' (show 1 ≤ i - l k by omega) with ⟨r, hr⟩
      have hsub : i - (List.replicate (l k) ((1 : ℤ), (1 : ℝ))).length = r + 1 := by omega
      rw [List.getElem_append_left hi0, List.getElem_append_right (by omega)]
      simp only [hsub, List.getElem_cons_succ, List.getElem_replicate]
      norm_num
    · have hi1 : ¬ (i < l k) := by omega
      have hi2 : i ≠ l k := by omega
      simp only [hi1, ↓reduceIte, hi2, hm]
      rw [List.getElem_append_right (by omega)]
      simp [hpref, show i - (l k + m k + 1) = 0 by omega]

private def lehnerBlocksFrom (l m : ℕ → ℕ) (r : ℕ) : ℕ → List (ℤ × ℝ)
  | 0 => lehnerBlockPairs l m r
  | k + 1 => lehnerBlockPairs l m r ++ lehnerBlocksFrom l m (r + 1) k

private lemma lehnerBlocksFrom_succ_right (l m : ℕ → ℕ) (r k : ℕ) :
    lehnerBlocksFrom l m r (k + 1) =
      lehnerBlocksFrom l m r k ++ lehnerBlockPairs l m (r + k + 1) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [lehnerBlocksFrom, ih (r + 1), lehnerBlocksFrom, List.append_assoc,
      show r + 1 + k + 1 = r + (k + 1) + 1 by omega]

private lemma map_range_lehnerBlockEnd (l m : ℕ → ℕ) (k : ℕ) :
    (List.range (lehnerBlockEnd l m (k + 1))).map (fun i ↦
        (lehnerBlockA l m i, (lehnerBlockB l m i : ℝ))) =
      lehnerBlocksFrom l m 0 k := by
  induction k with
  | zero =>
    simpa [lehnerBlockEnd_succ, lehnerBlocksFrom, lehnerBlockA_def, lehnerBlockB_def] using
      map_range_lehnerBlockFrom l m 0
  | succ k ih =>
    rw [lehnerBlockEnd_succ, List.range_add, List.map_append, ih, lehnerBlocksFrom_succ_right]
    congr 1
    rw [List.map_map]
    have hcongr : ((List.range (l (k + 1) + m (k + 1) + 2)).map (fun i ↦
        (lehnerBlockA l m (lehnerBlockEnd l m (k + 1) + i),
          (lehnerBlockB l m (lehnerBlockEnd l m (k + 1) + i) : ℝ)))) =
        (List.range (l (k + 1) + m (k + 1) + 2)).map (fun i ↦
          ((lehnerBlockPairFrom l m (k + 1) i).1,
            ((lehnerBlockPairFrom l m (k + 1) i).2 : ℝ))) := by
      refine List.map_congr_left fun i _ ↦ ?_
      simp only [lehnerBlockA_def, lehnerBlockB_def, lehnerBlockPairFrom_add_block]
    simpa only [Function.comp_def, zero_add] using
      hcongr.trans (map_range_lehnerBlockFrom l m (k + 1))

private def rcfTailFrom (l m : ℕ → ℕ) (r : ℕ) : ℕ → List ℕ
  | 0 => List.replicate (l r) 1
  | k + 1 => List.replicate (l r) 1 ++ [m r + 2] ++ rcfTailFrom l m (r + 1) k

private lemma rcfTailFrom_succ_right (l m : ℕ → ℕ) (r k : ℕ) :
    rcfTailFrom l m r (k + 1) =
      rcfTailFrom l m r k ++ [m (r + k) + 2] ++ List.replicate (l (r + k + 1)) 1 := by
  induction k generalizing r with
  | zero => simp [rcfTailFrom]
  | succ k ih =>
    rw [rcfTailFrom, ih (r + 1), rcfTailFrom]
    simp only [List.append_assoc, show r + 1 + k = r + (k + 1) by omega]

private lemma srcfPairEval_lehnerBlocksFrom (l m : ℕ → ℕ) (k : ℕ) :
    ∀ r : ℕ,
      srcfPairEval (lehnerBlocksFrom l m r k) 0 =
        srcfPairEval ((1 :: rcfTailFrom l m r k).map fun n : ℕ ↦ ((1 : ℤ), (n : ℝ))) 0 := by
  induction k with
  | zero =>
    intro r
    rw [lehnerBlocksFrom, lehnerBlockPairs, lcf_block_reduce_zero, rcfTailFrom,
      List.map_cons, List.map_replicate, List.replicate_succ]
    simp
  | succ k ih =>
    intro r
    rw [lehnerBlocksFrom, srcfPairEval_append, ih (r + 1), List.map_cons, srcfPairEval_cons,
      Int.cast_one, Nat.cast_one]
    have hx : 0 < (1 : ℝ) + srcfPairEval
        ((rcfTailFrom l m (r + 1) k).map fun n : ℕ ↦ ((1 : ℤ), (n : ℝ))) 0 := by
      have hnn := srcfPairEval_one_nat_nonneg (rcfTailFrom l m (r + 1) k) le_rfl
      linarith
    rw [lehnerBlockPairs, lcf_block_reduce (l r) (m r) hx]
    have hsplit : ((1 :: rcfTailFrom l m r (k + 1)).map fun n : ℕ ↦ ((1 : ℤ), (n : ℝ))) =
        List.replicate (l r + 1) (1, (1 : ℝ)) ++
          ((1, ((m r + 2 : ℕ) : ℝ)) ::
            (rcfTailFrom l m (r + 1) k).map fun n : ℕ ↦ ((1 : ℤ), (n : ℝ))) := by
      rw [rcfTailFrom, List.append_assoc, ← List.cons_append, ← List.replicate_succ,
        List.map_append, List.map_replicate]
      simp
    rw [hsplit, srcfPairEval_append, srcfPairEval_cons, Int.cast_one, Nat.cast_add,
      Nat.cast_ofNat]
    ring_nf

private lemma map_range_lehnerToRcfSeq (l m : ℕ → ℕ) (k : ℕ) :
    (List.range (lehnerT l (k + 1))).map (lehnerToRcfSeq l m) =
      1 :: rcfTailFrom l m 0 k := by
  induction k with
  | zero =>
    rw [lehnerT_succ, lehnerT_zero, zero_add, rcfTailFrom, ← List.replicate_succ]
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hi0 : i < l 0 + 1 := by simpa using hi
    rw [List.getElem_map, List.getElem_range, List.getElem_replicate, lehnerToRcfSeq_def,
      lehnerRcfFrom_def]
    simp [hi0, show i < l 0 + 1 + 1 by omega]
  | succ k ih =>
    have hsplit : lehnerT l (k + 2) = (lehnerT l (k + 1) + 1) + l (k + 1) := by
      rw [lehnerT_succ]; omega
    rw [hsplit, List.range_add, List.map_append, List.range_succ, List.map_append,
      List.map_singleton, ih, lehnerToRcfSeq_lehnerT, rcfTailFrom_succ_right, zero_add,
      List.map_map]
    have hones : (List.range (l (k + 1))).map
        (lehnerToRcfSeq l m ∘ fun x ↦ lehnerT l (k + 1) + 1 + x) =
        List.replicate (l (k + 1)) 1 := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      have hik : i < l (k + 1) := by simpa using hi
      rw [List.getElem_map, List.getElem_range, List.getElem_replicate, Function.comp_apply,
        lehnerToRcfSeq_def, ← rcfSegStart_eq_lehnerT_succ, lehnerRcfFrom_add_segStart,
        lehnerRcfFrom_def]
      simp [hik, show i < l (k + 1) + 1 by omega]
    rw [hones]
    simp [List.append_assoc]

/-- Exact value identity (`main.tex:898-1153`):
`srcfVal 0 (lehnerBlockA l m) (lehnerBlockB l m) = Real.ofContFract 0 (lehnerToRcfSeq l m)`. -/
theorem lehnerBlockVal_eq_ofContFract (l m : ℕ → ℕ) :
    srcfVal 0 (lehnerBlockA l m) (lehnerBlockB l m) =
      Real.ofContFract 0 (lehnerToRcfSeq l m) := by
  have hlcf := isLCF_lehnerBlock l m
  have hbase : IsSRCFBase (lehnerBlockA l m) (lehnerBlockB l m) := hlcf.isSRCF.base
  have hrcf : ∀ n : ℕ, 1 ≤ lehnerToRcfSeq l m n := one_le_lehnerToRcfSeq l m
  have hrcfBase : IsSRCFBase (fun _ : ℕ ↦ (1 : ℤ)) (lehnerToRcfSeq l m) :=
    (IsRCF.isSRCF ((isRCF_def _ _).mpr ⟨fun _ ↦ rfl, hrcf⟩)).base
  have hconv_eq : ∀ k : ℕ,
      (srcfGCF 0 (lehnerBlockA l m) (lehnerBlockB l m)).convs (lehnerBlockEnd l m (k + 1)) =
        (GenContFract.ofSeq 0 (lehnerToRcfSeq l m)).convs (lehnerT l (k + 1)) := by
    intro k
    rw [← srcfGCF_convs'_eq_convs _ 0 _ _ hbase, ← srcfPairEval_range_eq_convs',
      map_range_lehnerBlockEnd, srcfPairEval_lehnerBlocksFrom l m k 0,
      ← map_range_lehnerToRcfSeq, List.map_map]
    have hr := srcfPairEval_range_eq_convs' (lehnerT l (k + 1)) (fun _ ↦ 1) (lehnerToRcfSeq l m)
    simp only [Function.comp_def] at *
    rw [hr, srcfGCF_convs'_eq_convs _ 0 _ _ hrcfBase, srcfGCF_eq_ofSeq (fun _ ↦ rfl)]
  have htend_end : Tendsto (fun k ↦ lehnerBlockEnd l m (k + 1)) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun k ↦ by
      change k ≤ lehnerBlockEnd l m (k + 1)
      have := two_mul_le_lehnerBlockEnd l m (k + 1)
      omega) tendsto_id
  have htend_t : Tendsto (fun k ↦ lehnerT l (k + 1)) atTop atTop :=
    (strictMono_lehnerT_succ l).tendsto_atTop
  have ht_lhs := (tendsto_srcfGCF_convs 0 hbase).comp htend_end
  have ht_rhs := (Real.tendsto_ofContFract_convs 0 hrcf).comp htend_t
  exact tendsto_nhds_unique ht_lhs (ht_rhs.congr fun k ↦ (hconv_eq k).symm)

private lemma limsup_subseq_eq_of_zero {u : ℕ → ℝ≥0∞} {t : ℕ → ℕ} (ht : StrictMono t)
    (hzero : ∀ n : ℕ, (∀ k : ℕ, n ≠ t k) → u n = 0) :
    Filter.limsup u Filter.atTop = Filter.limsup (fun k ↦ u (t k)) Filter.atTop := by
  have hset : {a : ℝ≥0∞ | ∀ᶠ n in Filter.atTop, u n ≤ a} =
      {a : ℝ≥0∞ | ∀ᶠ k in Filter.atTop, u (t k) ≤ a} := by
    ext a
    simp only [Set.mem_ofPred_eq, Filter.eventually_atTop]
    refine ⟨fun ⟨N, hN⟩ ↦ ⟨N, fun k hk ↦ hN (t k) (hk.trans (ht.id_le k))⟩, fun ⟨K, hK⟩ ↦ ?_⟩
    refine ⟨t K, fun n hn ↦ ?_⟩
    by_cases hmem : ∃ k : ℕ, n = t k
    · obtain ⟨k, rfl⟩ := hmem
      exact hK k (ht.le_iff_le.mp hn)
    · push Not at hmem
      rw [hzero n hmem]
      exact zero_le
  rw [Filter.limsup_eq, Filter.limsup_eq, hset]

/-- Irrationality exponent formula `(\ref{Yes1})` (`main.tex:1155-1158`) for any block-parametrized
Lehner continued fraction `1 + β(l, m)`. -/
theorem irrationalityExponent_lehnerBlock (l m : ℕ → ℕ) :
    TauCeti.irrationalityExponent (1 + srcfVal 0 (lehnerBlockA l m) (lehnerBlockB l m)) =
      2 + Filter.limsup (fun k : ℕ ↦
        ENNReal.ofReal (Real.log (m k + 2 : ℝ) /
          Real.log (Real.contDen (lehnerToRcfSeq l m) (lehnerT l (k + 1)) : ℝ)))
        Filter.atTop := by
  rw [lehnerBlockVal_eq_ofContFract, add_comm, show (1 : ℝ) = ((1 : ℤ) : ℚ) by norm_num,
    TauCeti.irrationalityExponent_add_ratCast,
    Real.irrationalityExponent_ofContFract 0 (one_le_lehnerToRcfSeq l m)]
  congr 1
  rw [limsup_subseq_eq_of_zero (strictMono_lehnerT_succ l) fun n hn ↦ by
    rw [lehnerToRcfSeq_eq_one_of_ne l m hn]
    simp]
  congr 1
  funext k
  simp only [lehnerToRcfSeq_lehnerT, Nat.cast_add, Nat.cast_ofNat]

/-! ### General `IsLCF` dichotomy and all-ones counterexample (`main.tex:715-718`) -/

private noncomputable def extractBlocks (b : ℕ → ℕ)
    (h1 : ∀ N : ℕ, ∃ n ≥ N, b n = 1) (h2 : ∀ N : ℕ, ∃ n ≥ N, b n = 2) :
    ℕ → ℕ × ℕ × ℕ
  | 0 =>
    let p := Nat.find (h2 0)
    let q := Nat.find (h1 (p + 1))
    (p, q - (p + 1), q + 1)
  | k + 1 =>
    let s := (extractBlocks b h1 h2 k).2.2
    let p := Nat.find (h2 s)
    let q := Nat.find (h1 (p + 1))
    (p - s, q - (p + 1), q + 1)

private lemma isLCF_a_eq_of_b_eq {b₀ : ℤ} {a₁ a₂ : ℕ → ℤ} {b : ℕ → ℕ}
    (h₁ : IsLCF b₀ a₁ b) (h₂ : IsLCF b₀ a₂ b) : a₁ = a₂ := by
  obtain ⟨h₁0, h₁s, _⟩ := (isLCF_def _ _ _).mp h₁
  obtain ⟨h₂0, h₂s, _⟩ := (isLCF_def _ _ _).mp h₂
  funext n
  cases n with
  | zero =>
    rcases h₁0 with ⟨hb1, ha1⟩ | ⟨hb2, ha1⟩ <;> rcases h₂0 with ⟨hb1', ha2⟩ | ⟨hb2', ha2⟩
    · rw [ha1, ha2]
    · omega
    · omega
    · rw [ha1, ha2]
  | succ j =>
    rcases h₁s j with ⟨hb1, ha1⟩ | ⟨hb2, ha1⟩ <;>
      rcases h₂s j with ⟨hb1', ha2⟩ | ⟨hb2', ha2⟩
    · rw [ha1, ha2]
    · omega
    · omega
    · rw [ha1, ha2]

private lemma extractBlocks_spec {b : ℕ → ℕ} (hb : ∀ n, b n = 1 ∨ b n = 2)
    (h1 : ∀ N : ℕ, ∃ n ≥ N, b n = 1) (h2 : ∀ N : ℕ, ∃ n ≥ N, b n = 2) :
    let l := fun k ↦ (extractBlocks b h1 h2 k).1
    let m := fun k ↦ (extractBlocks b h1 h2 k).2.1
    (∀ k, (extractBlocks b h1 h2 k).2.2 = lehnerBlockEnd l m (k + 1)) ∧
      (∀ k n, n < lehnerBlockEnd l m k → b n = lehnerBlockB l m n) := by
  classical
  dsimp only
  set l := fun k ↦ (extractBlocks b h1 h2 k).1
  set m := fun k ↦ (extractBlocks b h1 h2 k).2.1
  have hS : ∀ k, (extractBlocks b h1 h2 k).2.2 = lehnerBlockEnd l m (k + 1) := by
    intro k
    induction k with
    | zero =>
      simp only [extractBlocks, lehnerBlockEnd_succ, lehnerBlockEnd_zero, zero_add]
      have hps : 0 ≤ Nat.find (h2 0) := (Nat.find_spec (h2 0)).1
      have hqp : Nat.find (h2 0) + 1 ≤ Nat.find (h1 (Nat.find (h2 0) + 1)) :=
        (Nat.find_spec (h1 (Nat.find (h2 0) + 1))).1
      change Nat.find (h1 (Nat.find (h2 0) + 1)) + 1 =
        Nat.find (h2 0) + (Nat.find (h1 (Nat.find (h2 0) + 1)) - (Nat.find (h2 0) + 1)) + 2
      omega
    | succ k ih =>
      simp only [extractBlocks, lehnerBlockEnd_succ]
      set s := (extractBlocks b h1 h2 k).2.2
      have hps : s ≤ Nat.find (h2 s) := (Nat.find_spec (h2 s)).1
      have hqp : Nat.find (h2 s) + 1 ≤ Nat.find (h1 (Nat.find (h2 s) + 1)) :=
        (Nat.find_spec (h1 (Nat.find (h2 s) + 1))).1
      have hs : s = lehnerBlockEnd l m (k + 1) := ih
      change Nat.find (h1 (Nat.find (h2 s) + 1)) + 1 =
        lehnerBlockEnd l m (k + 1) +
          (Nat.find (h2 s) - s +
            (Nat.find (h1 (Nat.find (h2 s) + 1)) - (Nat.find (h2 s) + 1)) + 2)
      omega
  refine ⟨hS, fun k ↦ ?_⟩
  induction k with
  | zero => intro n hn; simp at hn
  | succ k ih =>
    intro n hn
    by_cases hlt : n < lehnerBlockEnd l m k
    · exact ih n hlt
    · have hge : lehnerBlockEnd l m k ≤ n := Nat.le_of_not_lt hlt
      have hlt' : n < lehnerBlockEnd l m (k + 1) := hn
      set r := n - lehnerBlockEnd l m k
      have hnr : n = lehnerBlockEnd l m k + r := (Nat.add_sub_cancel' hge).symm
      have hr : r < l k + m k + 2 := by rw [lehnerBlockEnd_succ] at hlt'; omega
      rw [hnr, lehnerBlockB_def, lehnerBlockPairFrom_add_block, lehnerBlockPairFrom_def]
      simp only [hr, ↓reduceIte]
      have hblock :
          ∀ s : ℕ, s = lehnerBlockEnd l m k →
            l k = Nat.find (h2 s) - s →
            m k = Nat.find (h1 (Nat.find (h2 s) + 1)) - (Nat.find (h2 s) + 1) →
            b (lehnerBlockEnd l m k + r) =
              (if r < l k then (1, 1)
               else if r = l k then (1, 2)
               else if r ≤ l k + m k then (-1, 2)
               else (-1, 1)).2 := by
        intro s hsk hlk hmk
        have hps : s ≤ Nat.find (h2 s) := (Nat.find_spec (h2 s)).1
        have hpb : b (Nat.find (h2 s)) = 2 := (Nat.find_spec (h2 s)).2
        have hqp : Nat.find (h2 s) + 1 ≤ Nat.find (h1 (Nat.find (h2 s) + 1)) :=
          (Nat.find_spec (h1 (Nat.find (h2 s) + 1))).1
        have hqb : b (Nat.find (h1 (Nat.find (h2 s) + 1))) = 1 :=
          (Nat.find_spec (h1 (Nat.find (h2 s) + 1))).2
        have hmin2 : ∀ j < Nat.find (h2 s), s ≤ j → b j ≠ 2 := fun j hjp hjs hj2 ↦
          Nat.find_min (h2 s) hjp ⟨hjs, hj2⟩
        have hmin1 :
            ∀ j < Nat.find (h1 (Nat.find (h2 s) + 1)), Nat.find (h2 s) + 1 ≤ j → b j ≠ 1 :=
          fun j hjq hjp hj1 ↦ Nat.find_min (h1 (Nat.find (h2 s) + 1)) hjq ⟨hjp, hj1⟩
        by_cases hrl : r < l k
        · simp only [hrl, ↓reduceIte]
          have hne2 := hmin2 (lehnerBlockEnd l m k + r) (by omega) (by omega)
          exact (hb _).resolve_right hne2
        · by_cases hre : r = l k
          · simp only [hre, lt_irrefl, ↓reduceIte]
            rw [show lehnerBlockEnd l m k + l k = Nat.find (h2 s) by omega, hpb]
          · by_cases hrm : r ≤ l k + m k
            · simp only [hrl, ↓reduceIte, hre, hrm]
              have hne1 := hmin1 (lehnerBlockEnd l m k + r) (by omega) (by omega)
              exact (hb _).resolve_left hne1
            · simp only [hrl, ↓reduceIte, hre, hrm]
              have hrq :
                  lehnerBlockEnd l m k + r = Nat.find (h1 (Nat.find (h2 s) + 1)) := by
                omega
              rw [hrq, hqb]
      cases k with
      | zero => exact hblock 0 (by simp) rfl rfl
      | succ j => exact hblock (extractBlocks b h1 h2 j).2.2 (hS j) rfl rfl

private lemma isLCF_block_decomp {a : ℕ → ℤ} {b : ℕ → ℕ}
    (h : IsLCF 1 a b) (h2 : ∀ N : ℕ, ∃ n ≥ N, b n = 2) :
    ∃ l m : ℕ → ℕ, a = lehnerBlockA l m ∧ b = lehnerBlockB l m := by
  obtain ⟨_, hstep, h1⟩ := (isLCF_def _ _ _).mp h
  have hb : ∀ n, b n = 1 ∨ b n = 2 := fun n ↦
    (hstep n).imp (fun h1' ↦ h1'.1) (fun h2' ↦ h2'.1)
  have hspec := extractBlocks_spec hb h1 h2
  let l' : ℕ → ℕ := fun k ↦ (extractBlocks b h1 h2 k).1
  let m' : ℕ → ℕ := fun k ↦ (extractBlocks b h1 h2 k).2.1
  have hb_eq : b = lehnerBlockB l' m' := funext fun n ↦ by
    have hn := two_mul_le_lehnerBlockEnd (fun k ↦ (extractBlocks b h1 h2 k).1)
      (fun k ↦ (extractBlocks b h1 h2 k).2.1) (n + 1)
    exact hspec.2 (n + 1) n (by omega)
  have hlcf_b : IsLCF 1 (lehnerBlockA l' m') b := by
    rw [hb_eq]
    exact isLCF_lehnerBlock l' m'
  exact ⟨l', m', isLCF_a_eq_of_b_eq h hlcf_b, hb_eq⟩

/-- **General `IsLCF` dichotomy** (`main.tex:715-718`): any `IsLCF b₀ a b` either has
`(b n, a (n + 1)) = (1, 1)` for all sufficiently large `n` (with irrationality exponent `2`), or
has `(b n, a (n + 1)) = (2, -1)` infinitely often and admits block sequences `l, m : ℕ → ℕ` with
`srcfVal b₀ a b = 1 + β(l, m)` (when `b₀ = 1`) or `srcfVal b₀ a b = 2 - β(l, m)` (when `b₀ = 2`),
satisfying `(\ref{Yes1})`. -/
theorem isLCF_dichotomy {b₀ : ℤ} {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsLCF b₀ a b) :
    ((∃ N : ℕ, ∀ n ≥ N, b n = 1 ∧ a (n + 1) = 1) ∧
      TauCeti.irrationalityExponent (srcfVal b₀ a b) = 2) ∨
    ((∀ N : ℕ, ∃ n ≥ N, b n = 2 ∧ a (n + 1) = -1) ∧
      ∃ l m : ℕ → ℕ,
        ((b₀ = 1 ∧ srcfVal b₀ a b = 1 + srcfVal 0 (lehnerBlockA l m) (lehnerBlockB l m)) ∨
          (b₀ = 2 ∧ srcfVal b₀ a b = 2 - srcfVal 0 (lehnerBlockA l m) (lehnerBlockB l m))) ∧
        TauCeti.irrationalityExponent (srcfVal b₀ a b) =
          2 + Filter.limsup (fun k : ℕ ↦
            ENNReal.ofReal (Real.log (m k + 2 : ℝ) /
              Real.log (Real.contDen (lehnerToRcfSeq l m) (lehnerT l (k + 1)) : ℝ)))
            Filter.atTop) := by
  obtain ⟨h0, hstep, h1⟩ := (isLCF_def _ _ _).mp h
  by_cases hinf2 : ∀ N : ℕ, ∃ n ≥ N, b n = 2 ∧ a (n + 1) = -1
  · right
    have h2 : ∀ N : ℕ, ∃ n ≥ N, b n = 2 := fun N ↦
      let ⟨n, hn, hb2, _⟩ := hinf2 N
      ⟨n, hn, hb2⟩
    rcases h0 with ⟨rfl, ha0⟩ | ⟨rfl, ha0⟩
    · obtain ⟨l, m, rfl, rfl⟩ := isLCF_block_decomp h h2
      have hval : srcfVal 1 (lehnerBlockA l m) (lehnerBlockB l m) =
          1 + srcfVal 0 (lehnerBlockA l m) (lehnerBlockB l m) := by
        simpa using srcfVal_eq_add 1 h.isSRCF.base
      refine ⟨hinf2, l, m, Or.inl ⟨rfl, hval⟩, ?_⟩
      rw [hval]
      exact irrationalityExponent_lehnerBlock l m
    · let a' : ℕ → ℤ := fun | 0 => 1 | i + 1 => a (i + 1)
      have h' : IsLCF 1 a' b := (isLCF_def _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hstep, h1⟩
      obtain ⟨l, m, ha', rfl⟩ := isLCF_block_decomp h' h2
      have hval2 : srcfVal 2 a (lehnerBlockB l m) =
          2 - srcfVal 0 (lehnerBlockA l m) (lehnerBlockB l m) := by
        have hv1 := srcfVal_eq_add_div h.isSRCF.base 2
        have hv2 := srcfVal_eq_add_div h'.isSRCF.base 0
        have hshift : (fun k ↦ a' (k + 1)) = fun k ↦ a (k + 1) := rfl
        have ha'0 : a' 0 = 1 := rfl
        rw [ha0, Int.cast_neg, Int.cast_one] at hv1
        rw [ha'0, Int.cast_zero, zero_add, Int.cast_one, hshift] at hv2
        rw [ha'] at hv2
        rw [hv1, hv2]
        push_cast
        ring
      refine ⟨hinf2, l, m, Or.inr ⟨rfl, hval2⟩, ?_⟩
      rw [hval2]
      set β := srcfVal 0 (lehnerBlockA l m) (lehnerBlockB l m)
      have hmu_neg : TauCeti.irrationalityExponent (2 - β) =
          TauCeti.irrationalityExponent (1 + β) := by
        rw [show (2 : ℝ) - β = -β + ((2 : ℚ) : ℝ) by push_cast; ring,
          TauCeti.irrationalityExponent_add_ratCast, TauCeti.irrationalityExponent_neg,
          show (1 : ℝ) + β = β + ((1 : ℚ) : ℝ) by push_cast; ring,
          TauCeti.irrationalityExponent_add_ratCast]
      rw [hmu_neg]
      exact irrationalityExponent_lehnerBlock l m
  · left
    push Not at hinf2
    obtain ⟨N, hN⟩ := hinf2
    have htail : ∀ n ≥ N, b n = 1 ∧ a (n + 1) = 1 := fun n hn ↦ by
      rcases hstep n with h1' | h2'
      · exact h1'
      · exact absurd h2'.2 (hN n hn h2'.1)
    refine ⟨⟨N, htail⟩, ?_⟩
    have hbase := h.isSRCF.base
    have hmob := srcfVal_eq_mobius_tail hbase b₀ N
    have hx : srcfTail a b (N + 1) = Real.ofContFract 0 (fun _ ↦ 1) := by
      have ha_shift : (fun k ↦ a (k + (N + 1))) = fun _ ↦ 1 := by
        funext k
        rw [show k + (N + 1) = (k + N) + 1 by omega]
        exact (htail (k + N) (by omega)).2
      have hb_shift : (fun k ↦ b (k + (N + 1))) = fun _ ↦ 1 := by
        funext k
        exact (htail (k + (N + 1)) (by omega)).1
      rw [srcfTail_def, ha_shift, hb_shift, srcfVal_eq_ofContFract 0 (fun _ ↦ rfl)]
    have hdetZ : srcfNum b₀ a b N * srcfDen a b (N + 1) -
        srcfNum b₀ a b (N + 1) * srcfDen a b N ≠ 0 := by
      have hdet := srcfNum_succ_mul_srcfDen_sub b₀ a b N
      have hprod : ∏ k : Fin (N + 1), a k ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
          rcases hbase.pm k with hk | hk <;> simp [hk]
      intro h0'
      have : (-1 : ℤ) ^ N * ∏ k : Fin (N + 1), a k = 0 := by linarith
      rcases mul_eq_zero.mp this with hpow | hp
      · exact absurd hpow (pow_ne_zero _ (by norm_num))
      · exact hprod hp
    have hdetQ : (srcfNum b₀ a b N : ℚ) * (srcfDen a b (N + 1) : ℚ) -
        (srcfNum b₀ a b (N + 1) : ℚ) * (srcfDen a b N : ℚ) ≠ 0 := by
      exact_mod_cast hdetZ
    rw [hmob, hx]
    have hcast :
        ((srcfNum b₀ a b (N + 1) : ℝ) +
          Real.ofContFract 0 (fun _ ↦ 1) * (srcfNum b₀ a b N : ℝ)) /
        ((srcfDen a b (N + 1) : ℝ) +
          Real.ofContFract 0 (fun _ ↦ 1) * (srcfDen a b N : ℝ)) =
        (((srcfNum b₀ a b N : ℚ) : ℝ) * Real.ofContFract 0 (fun _ ↦ 1) +
          ((srcfNum b₀ a b (N + 1) : ℚ) : ℝ)) /
        (((srcfDen a b N : ℚ) : ℝ) * Real.ofContFract 0 (fun _ ↦ 1) +
          ((srcfDen a b (N + 1) : ℚ) : ℝ)) := by
      simp only [Rat.cast_intCast]
      ring
    rw [hcast, TauCeti.irrationalityExponent_mul_add_div_mul_add _ hdetQ,
      Real.irrationalityExponent_ofContFract_zero_one]

/-- Counterexample witnessing why `main.tex:715-718` requires infinitely many `(2, -1)` transitions:
the all-ones golden-ratio continued fraction `(1, fun _ ↦ 1, fun _ ↦ 1)` satisfies `IsLCF`, has
no `(2, -1)` steps at all, and cannot be written as `1 + β(l, m)` or `2 - β(l, m)` for any
`l, m : ℕ → ℕ`. -/
theorem not_lcf_block_inf_neg_of_all_ones :
    let a : ℕ → ℤ := fun _ ↦ 1
    let b : ℕ → ℕ := fun _ ↦ 1
    IsLCF 1 a b ∧
      ¬ (∀ N : ℕ, ∃ n ≥ N, b n = 2 ∧ a (n + 1) = -1) ∧
      ∀ l m : ℕ → ℕ,
        srcfVal 1 a b ≠ 1 + srcfVal 0 (lehnerBlockA l m) (lehnerBlockB l m) ∧
        srcfVal 1 a b ≠ 2 - srcfVal 0 (lehnerBlockA l m) (lehnerBlockB l m) := by
  let a : ℕ → ℤ := fun _ ↦ 1
  let b : ℕ → ℕ := fun _ ↦ 1
  have hlcf : IsLCF 1 a b :=
    (isLCF_def _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, fun _ ↦ Or.inl ⟨rfl, rfl⟩, fun N ↦ ⟨N, le_rfl, rfl⟩⟩
  have hno2 : ¬ (∀ N : ℕ, ∃ n ≥ N, b n = 2 ∧ a (n + 1) = -1) := by
    intro h
    obtain ⟨n, _, hn, _⟩ := h 0
    simp [b] at hn
  refine ⟨hlcf, hno2, fun l m ↦ ?_⟩
  have hgold : srcfVal 1 a b = Real.goldenRatio := by
    rw [srcfVal_eq_ofContFract 1 (fun _ ↦ rfl), Real.ofContFract_one_one]
  have hbeta : srcfVal 0 (lehnerBlockA l m) (lehnerBlockB l m) =
      Real.ofContFract 0 (lehnerToRcfSeq l m) :=
    lehnerBlockVal_eq_ofContFract l m
  have hrcf := one_le_lehnerToRcfSeq l m
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have heq' : Real.ofContFract 1 (fun _ ↦ 1) = Real.ofContFract 1 (lehnerToRcfSeq l m) := by
      have h1 : 1 + Real.ofContFract 0 (lehnerToRcfSeq l m) =
          Real.ofContFract 1 (lehnerToRcfSeq l m) := by
        have hb : IsSRCFBase (fun _ : ℕ ↦ (1 : ℤ)) (lehnerToRcfSeq l m) :=
          (IsRCF.isSRCF ((isRCF_def _ _).mpr ⟨fun _ ↦ rfl, hrcf⟩)).base
        rw [← srcfVal_eq_ofContFract 0 (fun _ ↦ rfl),
          ← srcfVal_eq_ofContFract 1 (fun _ ↦ rfl), srcfVal_eq_add 1 hb, Int.cast_one]
      have hgold' : srcfVal 1 (fun _ ↦ 1) (fun _ ↦ 1) = Real.ofContFract 1 (fun _ ↦ 1) :=
        srcfVal_eq_ofContFract 1 (fun _ ↦ rfl)
      rw [← hgold', heq, hbeta, h1]
    have hpq := congrArg (fun x ↦ Real.partialQuotient x (lehnerT l 1)) heq'
    rw [Real.partialQuotient_ofContFract 1 (fun _ ↦ le_rfl),
      Real.partialQuotient_ofContFract 1 hrcf, lehnerToRcfSeq_lehnerT] at hpq
    omega
  · have hc0 : lehnerToRcfSeq l m 0 = 1 :=
      lehnerToRcfSeq_eq_one_of_ne l m fun k ↦ by
        rw [lehnerT_succ]
        omega
    have hshift : ∀ k, 1 ≤ lehnerToRcfSeq l m (k + 1) := fun k ↦ hrcf (k + 1)
    have htail := Real.ofContFract_eq_add_inv 0 hrcf
    rw [Int.cast_zero, zero_add, hc0, Nat.cast_one] at htail
    have hmem := Real.ofContFract_mem_Ioo 1 hshift
    rw [Int.cast_one] at hmem
    have hhalf : 1 / 2 < Real.ofContFract 0 (lehnerToRcfSeq l m) := by
      rw [htail, one_div]
      exact (inv_lt_inv₀ (by norm_num) (by linarith [hmem.1])).mpr (by linarith [hmem.2])
    have hsqrt : (2 : ℝ) < √5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hgr : (3 / 2 : ℝ) < Real.goldenRatio := by
      rw [Real.goldenRatio]
      linarith
    linarith [hgold, hbeta]

/-! ### Example `(\ref{ExAlpha1})`, `(\ref{Mu1})`, and `Theorem \ref{ThSec4}` (`main.tex:1159-1223`)
-/

/-- Partial-numerator sequence for the example `(\ref{ExAlpha1})` (`main.tex:1161-1206`),
obtained by setting `l = 0` in `lehnerBlockA`. -/
def exAlphaA (m : ℕ → ℕ) : ℕ → ℤ :=
  lehnerBlockA (fun _ ↦ 0) m

/-- Definitional formula for `exAlphaA`. -/
theorem exAlphaA_def (m : ℕ → ℕ) : exAlphaA m = lehnerBlockA (fun _ ↦ 0) m := by
  rfl

/-- Partial-denominator sequence for the example `(\ref{ExAlpha1})` (`main.tex:1161-1206`),
obtained by setting `l = 0` in `lehnerBlockB`. -/
def exAlphaB (m : ℕ → ℕ) : ℕ → ℕ :=
  lehnerBlockB (fun _ ↦ 0) m

/-- Definitional formula for `exAlphaB`. -/
theorem exAlphaB_def (m : ℕ → ℕ) : exAlphaB m = lehnerBlockB (fun _ ↦ 0) m := by
  rfl

private lemma lehnerToRcfSeq_zero_left (m : ℕ → ℕ) :
    lehnerToRcfSeq (fun _ ↦ 0) m = fun | 0 => 1 | k + 1 => m k + 2 := by
  funext n
  cases n with
  | zero =>
    exact lehnerToRcfSeq_eq_one_of_ne (fun _ ↦ 0) m fun k ↦ by
      rw [lehnerT_succ]
      omega
  | succ k =>
    have ht : lehnerT (fun _ ↦ 0) (k + 1) = k + 1 := by
      simp [lehnerT_def]
    have hl := lehnerToRcfSeq_lehnerT (fun _ ↦ 0) m k
    rw [ht] at hl
    exact hl

private lemma one_add_ofContFract_zero {c : ℕ → ℕ} (hc : ∀ i, 1 ≤ c i) :
    1 + Real.ofContFract 0 c = Real.ofContFract 1 c := by
  have hbase : IsSRCFBase (fun _ : ℕ ↦ (1 : ℤ)) c :=
    (IsRCF.isSRCF ((isRCF_def _ _).mpr ⟨fun _ ↦ rfl, hc⟩)).base
  have h1 := srcfVal_eq_add 1 hbase
  rw [Int.cast_one] at h1
  rw [← srcfVal_eq_ofContFract 0 (fun _ ↦ rfl),
    ← srcfVal_eq_ofContFract 1 (fun _ ↦ rfl), h1]

/-- Exact regular continued fraction expansion `[1; 1, m 0 + 2, m 1 + 2, …]` of
`(\ref{ExAlpha1})` (`main.tex:1208`). -/
theorem exAlphaVal_eq_ofContFract (m : ℕ → ℕ) :
    1 + srcfVal 0 (exAlphaA m) (exAlphaB m) =
      Real.ofContFract 1 (fun | 0 => 1 | j + 1 => m j + 2) := by
  rw [exAlphaA_def, exAlphaB_def, lehnerBlockVal_eq_ofContFract]
  norm_cast
  rw [one_add_ofContFract_zero (one_le_lehnerToRcfSeq _ _), lehnerToRcfSeq_zero_left]
  congr 1

/-- Irrationality exponent formula `(\ref{Mu1})` (`main.tex:1211-1212`) for `(\ref{ExAlpha1})`. -/
theorem irrationalityExponent_exAlpha (m : ℕ → ℕ) :
    TauCeti.irrationalityExponent (1 + srcfVal 0 (exAlphaA m) (exAlphaB m)) =
      2 + Filter.limsup (fun k : ℕ ↦
        ENNReal.ofReal (Real.log (m k + 2 : ℝ) /
          Real.log (Real.contDen (fun i ↦ match i with | 0 => 1 | j + 1 => m j + 2)
            (k + 1) : ℝ)))
        Filter.atTop := by
  have ht : ∀ k, lehnerT (fun _ ↦ 0) (k + 1) = k + 1 := fun k ↦ by simp [lehnerT_def]
  rw [exAlphaA_def, exAlphaB_def, irrationalityExponent_lehnerBlock]
  simp only [lehnerToRcfSeq_zero_left, ht]
  norm_cast

private noncomputable def hanclSeq (s : ℝ) : ℕ → ℕ
  | k =>
    let q : ℕ := Real.contDen (fun i ↦ match i with
      | 0 => 1
      | j + 1 => if _ : j < k then hanclSeq s j + 2 else 2) (k + 1)
    Nat.floor ((q : ℝ) ^ (s - 2)) - 2

private lemma hanclSeq_eq (s : ℝ) (k : ℕ) :
    let c : ℕ → ℕ := fun | 0 => 1 | j + 1 => hanclSeq s j + 2
    hanclSeq s k = Nat.floor ((Real.contDen c (k + 1) : ℝ) ^ (s - 2)) - 2 := by
  dsimp only
  rw [hanclSeq]
  have hcongr : Real.contDen (fun i ↦ match i with
      | 0 => 1
      | j + 1 => if _ : j < k then hanclSeq s j + 2 else 2) (k + 1) =
      Real.contDen (fun | 0 => 1 | j + 1 => hanclSeq s j + 2) (k + 1) := by
    refine Real.contDen_congr fun i hi ↦ ?_
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < k := by omega
      simp [hj]
  rw [hcongr]

/-- **Main theorem of Section 4 (`Theorem \ref{ThSec4}`, `main.tex:1220-1223`)**: for every real
`s > 2`, there exists `m : ℕ → ℕ` such that `(1, exAlphaA m, exAlphaB m)` is an LCF with
irrationality exponent `s`. -/
theorem exists_exAlpha_irrationalityExponent_eq {s : ℝ} (hs : 2 < s) :
    ∃ m : ℕ → ℕ,
      IsLCF 1 (exAlphaA m) (exAlphaB m) ∧
      TauCeti.irrationalityExponent (srcfVal 1 (exAlphaA m) (exAlphaB m)) = ENNReal.ofReal s := by
  let m : ℕ → ℕ := hanclSeq s
  let c : ℕ → ℕ := fun | 0 => 1 | j + 1 => m j + 2
  have hlcf : IsLCF 1 (exAlphaA m) (exAlphaB m) := isLCF_lehnerBlock (fun _ ↦ 0) m
  have hval : srcfVal 1 (exAlphaA m) (exAlphaB m) = 1 + srcfVal 0 (exAlphaA m) (exAlphaB m) := by
    simpa using srcfVal_eq_add 1 hlcf.isSRCF.base
  refine ⟨m, hlcf, ?_⟩
  rw [hval, irrationalityExponent_exAlpha]
  have hc1 : ∀ i : ℕ, 1 ≤ c i := fun i ↦ by
    cases i with
    | zero => exact le_rfl
    | succ _ => simp [c]
  have hQ_tend : Tendsto (fun k ↦ Real.contDen c (k + 1)) atTop atTop :=
    (Real.tendsto_contDen hc1).comp (tendsto_add_atTop_nat 1)
  have hQR_tend : Tendsto (fun k ↦ (Real.contDen c (k + 1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hQ_tend
  have hpow_tend : Tendsto (fun k ↦ (Real.contDen c (k + 1) : ℝ) ^ (s - 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < s - 2)).comp hQR_tend
  have hlog_tend : Tendsto (fun k ↦ Real.log (Real.contDen c (k + 1) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hQR_tend
  have hev_Q : ∀ᶠ k in atTop, 2 ≤ Real.contDen c (k + 1) :=
    hQ_tend.eventually_ge_atTop 2
  have hev_pow : ∀ᶠ k in atTop, (3 : ℝ) ≤ (Real.contDen c (k + 1) : ℝ) ^ (s - 2) :=
    hpow_tend.eventually_ge_atTop 3
  have hev_bounds : ∀ᶠ k in atTop,
      (s - 2) + Real.log (1 / 2) / Real.log (Real.contDen c (k + 1) : ℝ) ≤
        Real.log (m k + 2 : ℝ) / Real.log (Real.contDen c (k + 1) : ℝ) ∧
      Real.log (m k + 2 : ℝ) / Real.log (Real.contDen c (k + 1) : ℝ) ≤ s - 2 := by
    filter_upwards [hev_Q, hev_pow] with k hQk hpk
    have hQkR : (2 : ℝ) ≤ (Real.contDen c (k + 1) : ℝ) := by exact_mod_cast hQk
    have hQpos : (0 : ℝ) < (Real.contDen c (k + 1) : ℝ) := by linarith
    have hlogQ_pos : 0 < Real.log (Real.contDen c (k + 1) : ℝ) :=
      Real.log_pos (by linarith)
    have hfl2 : 2 ≤ Nat.floor ((Real.contDen c (k + 1) : ℝ) ^ (s - 2)) :=
      Nat.le_floor (by norm_cast; linarith)
    have hmk : (m k + 2 : ℝ) =
        ((Nat.floor ((Real.contDen c (k + 1) : ℝ) ^ (s - 2)) : ℕ) : ℝ) := by
      have hm_eq : m k = Nat.floor ((Real.contDen c (k + 1) : ℝ) ^ (s - 2)) - 2 :=
        hanclSeq_eq s k
      have hm2 : m k + 2 = Nat.floor ((Real.contDen c (k + 1) : ℝ) ^ (s - 2)) := by omega
      exact_mod_cast hm2
    have hlo_y : (1 / 2 : ℝ) * (Real.contDen c (k + 1) : ℝ) ^ (s - 2) < (m k + 2 : ℝ) := by
      rw [hmk]
      have hsub1 := Nat.sub_one_lt_floor ((Real.contDen c (k + 1) : ℝ) ^ (s - 2))
      linarith
    have hhi_y : (m k + 2 : ℝ) ≤ (Real.contDen c (k + 1) : ℝ) ^ (s - 2) := by
      rw [hmk]
      exact Nat.floor_le (by linarith)
    have hy_pos : 0 < (m k + 2 : ℝ) := by positivity
    have hpow_pos : 0 < (Real.contDen c (k + 1) : ℝ) ^ (s - 2) := by positivity
    have hlog_lo : Real.log (1 / 2) + (s - 2) * Real.log (Real.contDen c (k + 1) : ℝ) ≤
        Real.log (m k + 2 : ℝ) := by
      calc Real.log (1 / 2) + (s - 2) * Real.log (Real.contDen c (k + 1) : ℝ)
          = Real.log (1 / 2) + Real.log ((Real.contDen c (k + 1) : ℝ) ^ (s - 2)) := by
            rw [Real.log_rpow hQpos]
        _ = Real.log ((1 / 2 : ℝ) * (Real.contDen c (k + 1) : ℝ) ^ (s - 2)) := by
            rw [Real.log_mul (by norm_num) hpow_pos.ne']
        _ ≤ Real.log (m k + 2 : ℝ) := Real.log_le_log (by positivity) hlo_y.le
    have hlog_hi : Real.log (m k + 2 : ℝ) ≤
        (s - 2) * Real.log (Real.contDen c (k + 1) : ℝ) := by
      rw [← Real.log_rpow hQpos]
      exact Real.log_le_log hy_pos hhi_y
    refine ⟨?_, ?_⟩
    · have hdiv := div_le_div_of_nonneg_right hlog_lo hlogQ_pos.le
      have hid : (Real.log (1 / 2) + (s - 2) * Real.log (Real.contDen c (k + 1) : ℝ)) /
            Real.log (Real.contDen c (k + 1) : ℝ) =
          (s - 2) + Real.log (1 / 2) / Real.log (Real.contDen c (k + 1) : ℝ) := by
        field_simp [hlogQ_pos.ne']
        ring
      rwa [hid] at hdiv
    · have hdiv := div_le_div_of_nonneg_right hlog_hi hlogQ_pos.le
      have hid : ((s - 2) * Real.log (Real.contDen c (k + 1) : ℝ)) /
          Real.log (Real.contDen c (k + 1) : ℝ) = s - 2 := by
        field_simp [hlogQ_pos.ne']
      rwa [hid] at hdiv
  have hlo_tend :
      Tendsto (fun k ↦ (s - 2) + Real.log (1 / 2) / Real.log (Real.contDen c (k + 1) : ℝ))
        atTop (𝓝 (s - 2)) := by
    have h0 : Tendsto (fun k ↦ Real.log (1 / 2) / Real.log (Real.contDen c (k + 1) : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_tend
    simpa using tendsto_const_nhds.add h0
  have hratio_tend :
      Tendsto (fun k ↦ Real.log (m k + 2 : ℝ) / Real.log (Real.contDen c (k + 1) : ℝ))
        atTop (𝓝 (s - 2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend tendsto_const_nhds
      (hev_bounds.mono fun _ h ↦ h.1) (hev_bounds.mono fun _ h ↦ h.2)
  have henn_tend :
      Tendsto (fun k ↦
          ENNReal.ofReal (Real.log (m k + 2 : ℝ) / Real.log (Real.contDen c (k + 1) : ℝ)))
        atTop (𝓝 (ENNReal.ofReal (s - 2))) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto).comp hratio_tend
  have hlim : Filter.limsup (fun k ↦
      ENNReal.ofReal (Real.log (m k + 2 : ℝ) / Real.log (Real.contDen c (k + 1) : ℝ)))
      atTop = ENNReal.ofReal (s - 2) :=
    henn_tend.limsup_eq
  change 2 + Filter.limsup (fun k ↦
      ENNReal.ofReal (Real.log (m k + 2 : ℝ) / Real.log (Real.contDen c (k + 1) : ℝ)))
      atTop = ENNReal.ofReal s
  rw [hlim, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_add (by norm_num) (by linarith)]
  congr 1
  ring

end Papers.arxiv_2202_10738
