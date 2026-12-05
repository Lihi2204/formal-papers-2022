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

public import Papers.arxiv_2202_10738.Convergence
public import PaperLib.Algebra.ContinuedFractions.Evaluation

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Negative Continued Fractions and Lagrange–Ito–Hančl Transformation

Formalizes Section 3 (, `main.tex:505-695`) of Duverney and Shiokawa,
*"Irrationality exponents of semi-regular continued fractions"* (`arXiv:2202.10738`):

1. Finite negative continued fraction (NCF) evaluation `ncfFinEval`, agreement with
   `(srcfGCF b₀ (fun _ ↦ -1) b).convs`, irrationality and excess-approximation characteristics
   `(a)`–`(b)`, elementary identities `(\ref{F1})` and `(\ref{F2})`, and the finite NCF-to-RCF
   formula `(\ref{Trans1})`.
2. Jump-index block decomposition `ncfJumpIdx` (`(\ref{n_k})`) and RCF transform `ncfToRcfSeq`
   (`(\ref{ck})`), proving `(\ref{Trans2})`, the convergent-gap formula (`main.tex:609-612`), and
   the infinite NCF-to-RCF transformation `(\ref{Trans10})`.
3. Ito's inverse RCF-to-NCF construction (`Remark \ref{RemIto}`) via cumulative block sums
   `rcfBlockSum` and `rcfToNcfSeq`.
4. Counterexample `hanclNcfSeq` showing that the RCF irrationality exponent formula `(\ref{Form})`
   fails for `{2, 3}`-valued NCFs (`(\ref{mualpha})`, `(\ref{Rec})`), together with the full
   realization theorem `Theorem \ref{ThHancl}` for `s ∈ {1} ∪ [2, +∞)` (plus `s = +∞`).

## Main declarations

- `Papers.arxiv_2202_10738.ncfFinEval`, `Papers.arxiv_2202_10738.ncfFinEval_range_eq_convs`,
  `Papers.arxiv_2202_10738.ncf_excess_approx`: finite NCF evaluation and excess approximation.
- `Papers.arxiv_2202_10738.sub_inv_eq_sub_one_add`,
  `Papers.arxiv_2202_10738.add_inv_zero_add_inv`,
  `Papers.arxiv_2202_10738.ncfFinEval_eq_finEvalReal`:
  identities `(\ref{F1})`, `(\ref{F2})`, and `(\ref{Trans1})`.
- `Papers.arxiv_2202_10738.ncfJumpIdx`, `Papers.arxiv_2202_10738.ncfToRcfSeq`,
  `Papers.arxiv_2202_10738.ncf_convs_jump_eq_finEvalList`,
  `Papers.arxiv_2202_10738.abs_ncf_convs_jump_sub_rcf`,
  `Papers.arxiv_2202_10738.srcfVal_ncf_eq_ofContFract`: `(\ref{n_k})`, `(\ref{Trans2})`,
  `(\ref{ck})`, and `(\ref{Trans10})`.
- `Papers.arxiv_2202_10738.rcfBlockSum`, `Papers.arxiv_2202_10738.rcfToNcfSeq`,
  `Papers.arxiv_2202_10738.isNCF_rcfToNcfSeq`,
  `Papers.arxiv_2202_10738.ofContFract_zero_eq_srcfVal_rcfToNcfSeq`: `Remark \ref{RemIto}`.
- `Papers.arxiv_2202_10738.hanclRcfSeq`, `Papers.arxiv_2202_10738.hanclNcfSeq`,
  `Papers.arxiv_2202_10738.irrationalityExponent_hancl_eq`,
  `Papers.arxiv_2202_10738.hanclNcfSeq_counterexample_form`,
  `Papers.arxiv_2202_10738.exists_ncf_two_three_irrationalityExponent_eq`,
  `Papers.arxiv_2202_10738.exists_ncf_two_three_irrationalityExponent_eq_top`:
  `(\ref{mualpha})`, `(\ref{Rec})`, and `Theorem \ref{ThHancl}`.

## Source correspondence

- `main.tex`, Section 3 (, lines 505–695):
  characteristics `(a)`–`(b)`, `(\ref{F1})`, `(\ref{F2})`, `(\ref{Trans1})`, `(\ref{n_k})`,
  `(\ref{Trans2})`, `(\ref{ck})`, `(\ref{Trans10})`, `Remark \ref{RemIto}`, `(\ref{bn})`,
  `(\ref{mualpha})`, `(\ref{Rec})`, and `Theorem \ref{ThHancl}`.

## Formalization Notes

- In `Theorem \ref{ThHancl}` (`main.tex:669-692`), the `s = 1` case is realized by the boundary
  expansion `(\ref{Omega})` (`b_n = 2` for all `n`), which satisfies `IsSRCFBase (fun _ ↦ -1) b`
  (every `IsNCF` satisfies `b_n ≥ 3` infinitely often and is therefore irrational with exponent
  `≥ 2`). Both `2 ≤ s → IsNCF (fun _ ↦ -1) b` and `IsSRCFBase (fun _ ↦ -1) b` are recorded in
  `exists_ncf_two_three_irrationalityExponent_eq`.
-/

public section

namespace Papers.arxiv_2202_10738

open Filter
open scoped ENNReal Topology

/-! ### Finite NCF evaluation, characteristics `(a)`–`(b)`, and elementary identities -/

/-- Finite negative continued fraction evaluation `[b₀; b₁, …, bₙ]⁻ = b₀ - 1 / (b₁ - …)`
in `ℝ`. -/
noncomputable def ncfFinEval (b₀ : ℤ) : List ℕ → ℝ
  | [] => (b₀ : ℝ)
  | b₁ :: rest => (b₀ : ℝ) - (ncfFinEval (b₁ : ℤ) rest)⁻¹

/-- Definitional recurrence for `ncfFinEval`. -/
theorem ncfFinEval_def (b₀ : ℤ) (l : List ℕ) :
    ncfFinEval b₀ l =
      match l with
      | [] => (b₀ : ℝ)
      | b₁ :: rest => (b₀ : ℝ) - (ncfFinEval (b₁ : ℤ) rest)⁻¹ := by
  cases l <;> rfl

/-- Empty-tail evaluation `[b₀]⁻ = b₀`. -/
@[simp, grind =]
theorem ncfFinEval_nil (b₀ : ℤ) : ncfFinEval b₀ [] = (b₀ : ℝ) := by
  rfl

/-- Recursive evaluation `[b₀; b₁, rest]⁻ = b₀ - ([b₁; rest]⁻)⁻¹`. -/
@[simp, grind =]
theorem ncfFinEval_cons (b₀ : ℤ) (b₁ : ℕ) (rest : List ℕ) :
    ncfFinEval b₀ (b₁ :: rest) = (b₀ : ℝ) - (ncfFinEval (b₁ : ℤ) rest)⁻¹ := by
  rfl

private lemma isSRCFBase_neg_one_of_two_le {b : ℕ → ℕ} (hb : ∀ k : ℕ, 2 ≤ b k) :
    IsSRCFBase (fun _ ↦ -1) b := (isSRCFBase_def _ _).mpr fun k ↦ by
  refine ⟨Or.inl rfl, ?_, ?_⟩ <;> have := hb k <;> omega

/-- Every partial denominator of an infinite NCF satisfies `2 ≤ b k`. -/
theorem IsNCF.two_le {b : ℕ → ℕ} (h : IsNCF (fun _ ↦ -1) b) (k : ℕ) : 2 ≤ b k :=
  ((isNCF_def _ _).mp h).2.1 k

/-- Every infinite NCF has `3 ≤ b n` infinitely often. -/
theorem IsNCF.inf_three {b : ℕ → ℕ} (h : IsNCF (fun _ ↦ -1) b) :
    ∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n :=
  ((isNCF_def _ _).mp h).2.2

/-- Agreement of `ncfFinEval` on `(List.range n).map b` with the `n`-th convergent of
`srcfGCF b₀ (fun _ ↦ -1) b` when `∀ k, 2 ≤ b k`. -/
theorem ncfFinEval_range_eq_convs (b₀ : ℤ) {b : ℕ → ℕ} (hb : ∀ k : ℕ, 2 ≤ b k) (n : ℕ) :
    ncfFinEval b₀ ((List.range n).map b) = (srcfGCF b₀ (fun _ ↦ -1) b).convs n := by
  induction n generalizing b₀ b with
  | zero =>
    simp
  | succ m ih =>
    have hbase : IsSRCFBase (fun _ ↦ -1) b := isSRCFBase_neg_one_of_two_le hb
    have hshift : IsSRCFBase (fun _ ↦ -1) (fun k ↦ b (k + 1)) := hbase.shift 1
    have hrec := srcfGCF_convs_eq_add_inv_tail b₀ (fun _ ↦ -1) b m
      (srcfDen_ne_zero hbase (m + 1)) (srcfDen_ne_zero hshift m)
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, ncfFinEval_cons, hrec]
    simp only [Function.comp_def]
    rw [ih (b 0 : ℤ) (fun k ↦ hb (k + 1)), Int.cast_neg, Int.cast_one]
    ring

/-- Agreement of `ncfFinEval` on `List.ofFn (fun i : Fin n ↦ b i)` with the `n`-th convergent
of `srcfGCF b₀ (fun _ ↦ -1) b` when `∀ k, 2 ≤ b k`. -/
theorem ncfFinEval_ofFn_eq_convs (b₀ : ℤ) {b : ℕ → ℕ} (hb : ∀ k : ℕ, 2 ≤ b k) (n : ℕ) :
    ncfFinEval b₀ (List.ofFn fun i : Fin n ↦ b i) = (srcfGCF b₀ (fun _ ↦ -1) b).convs n := by
  have hlist : (List.ofFn fun i : Fin n ↦ b i) = (List.range n).map b := by
    refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
    simp
  rw [hlist, ncfFinEval_range_eq_convs b₀ hb n]

/-- Characteristic `(a)` of infinite NCFs (`main.tex:540-541`): every infinite NCF satisfying
`IsNCF (fun _ ↦ -1) b` has irrational value `srcfVal b₀ (fun _ ↦ -1) b`. -/
theorem irrational_ncf (b₀ : ℤ) {b : ℕ → ℕ} (hb : IsNCF (fun _ ↦ -1) b) :
    Irrational (srcfVal b₀ (fun _ ↦ -1) b) :=
  irrational_srcfVal b₀ hb.isSRCF

/-- Characteristic `(b)` of infinite NCFs (`main.tex:543-545`): every convergent `p_n / q_n` is a
strict approximation by excess to the infinite NCF value `srcfVal b₀ (fun _ ↦ -1) b`. -/
theorem ncf_excess_approx (b₀ : ℤ) {b : ℕ → ℕ} (hb : IsNCF (fun _ ↦ -1) b) (n : ℕ) :
    srcfVal b₀ (fun _ ↦ -1) b <
      (srcfNum b₀ (fun _ ↦ -1) b n : ℝ) / (srcfDen (fun _ ↦ -1) b n : ℝ) := by
  have hbase : IsSRCFBase (fun _ ↦ -1) b := hb.isSRCF.base
  let t : ℕ → ℝ := fun k ↦
    1 / ((srcfDen (fun _ ↦ -1) b k : ℝ) * (srcfDen (fun _ ↦ -1) b (k + 1) : ℝ))
  have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ by
    have hk0 : (0 : ℝ) < (srcfDen (fun _ ↦ -1) b k : ℝ) :=
      Int.cast_pos.mpr (srcfDen_pos hbase k)
    have hk1 : (0 : ℝ) < (srcfDen (fun _ ↦ -1) b (k + 1) : ℝ) :=
      Int.cast_pos.mpr (srcfDen_pos hbase (k + 1))
    exact one_div_pos.mpr (mul_pos hk0 hk1)
  have hsum : ∀ m : ℕ, (srcfGCF b₀ (fun _ ↦ -1) b).convs m =
      (b₀ : ℝ) + ∑ k ∈ Finset.range m, -(t k) := by
    intro m
    rw [srcfGCF_convs_eq_sum b₀ _ b m fun k _ ↦ srcfDen_ne_zero hbase k]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hprod : (-1 : ℝ) ^ k * (∏ _j : Fin (k + 1), ((-1 : ℤ) : ℝ)) = -1 := by
      simp only [Int.cast_neg, Int.cast_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega, pow_add, pow_mul]
      norm_num
    rw [hprod]
    dsimp only [t]
    ring
  have hanti : ∀ m ≥ n + 1,
      (srcfGCF b₀ (fun _ ↦ -1) b).convs m ≤ (srcfGCF b₀ (fun _ ↦ -1) b).convs (n + 1) := by
    intro m hm
    rw [hsum m, hsum (n + 1)]
    have hsub : Finset.range (n + 1) ⊆ Finset.range m := Finset.range_mono hm
    have hle := Finset.sum_le_sum_of_subset_of_nonpos hsub fun k _ _ ↦ neg_nonpos.mpr (ht_pos k).le
    linarith
  have hle_succ :
      srcfVal b₀ (fun _ ↦ -1) b ≤ (srcfGCF b₀ (fun _ ↦ -1) b).convs (n + 1) :=
    le_of_tendsto (tendsto_srcfGCF_convs b₀ hbase) (eventually_atTop.mpr ⟨n + 1, hanti⟩)
  have hlt :
      (srcfGCF b₀ (fun _ ↦ -1) b).convs (n + 1) < (srcfGCF b₀ (fun _ ↦ -1) b).convs n := by
    rw [hsum (n + 1), hsum n, Finset.sum_range_succ]
    linarith [ht_pos n]
  rw [← srcfGCF_convs]
  exact lt_of_le_of_lt hle_succ hlt

/-- Elementary identity `(\ref{F1})`: `x - y⁻¹ = (x - 1) + (1 + (y - 1)⁻¹)⁻¹` for `y ≠ 0` and
`y ≠ 1`. -/
theorem sub_inv_eq_sub_one_add (x y : ℝ) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    x - y⁻¹ = (x - 1) + (1 + (y - 1)⁻¹)⁻¹ := by
  have hsub : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
  have hden : 1 + (y - 1)⁻¹ ≠ 0 := by
    rw [← one_div, one_add_div hsub, sub_add_cancel]
    exact div_ne_zero hy0 hsub
  field_simp [hy0, hsub, hden]
  ring

/-- Elementary identity `(\ref{F2})`: `x + (0 + y⁻¹)⁻¹ = x + y` for `x y : ℝ`. -/
theorem add_inv_zero_add_inv (x y : ℝ) : x + (0 + y⁻¹)⁻¹ = x + y := by
  simp [zero_add, inv_inv]

private lemma one_lt_ncfFinEval (b₀ : ℤ) (hb₀ : 2 ≤ b₀) (l : List ℕ) (hl : ∀ d ∈ l, 2 ≤ d) :
    1 < ncfFinEval b₀ l := by
  induction l generalizing b₀ with
  | nil =>
    simp only [ncfFinEval_nil]
    exact_mod_cast (by omega : (1 : ℤ) < b₀)
  | cons d rest ih =>
    have hd2 : 2 ≤ d := hl d List.mem_cons_self
    have hrest : ∀ x ∈ rest, 2 ≤ x := fun x hx ↦ hl x (List.mem_cons_of_mem d hx)
    have h1 : 1 < ncfFinEval (d : ℤ) rest := ih (d : ℤ) (by omega) hrest
    have hinv : (ncfFinEval (d : ℤ) rest)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    have hb0R : (2 : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast hb₀
    rw [ncfFinEval_cons]
    linarith

/-- Finite NCF-to-RCF expansion identity `(\ref{Trans1})`:
`[b₀; d₁, …, dₙ]⁻ = [b₀ - 1; 1, d₁ - 2, …, 1, dₙ - 2, 1]` whenever `2 ≤ d` for all `d ∈ l`. -/
theorem ncfFinEval_eq_finEvalReal (b₀ : ℤ) (l : List ℕ) (hl : ∀ d ∈ l, 2 ≤ d) :
    ncfFinEval b₀ l =
      GenContFract.finEvalReal
        ((b₀ - 1 : ℝ) :: ((l.flatMap fun d : ℕ ↦ [(1 : ℝ), ((d : ℝ) - 2)]) ++ [1])) := by
  induction l generalizing b₀ with
  | nil =>
    simp [GenContFract.finEvalReal_cons, GenContFract.finEvalTail_cons,
      GenContFract.gaussBranch_eq_inv]
  | cons d rest ih =>
    have hd2 : 2 ≤ d := hl d List.mem_cons_self
    have hrest : ∀ x ∈ rest, 2 ≤ x := fun x hx ↦ hl x (List.mem_cons_of_mem d hx)
    have hgt1 : 1 < ncfFinEval (d : ℤ) rest := one_lt_ncfFinEval (d : ℤ) (by omega) rest hrest
    have hih := ih (d : ℤ) hrest
    rw [ncfFinEval_cons, sub_inv_eq_sub_one_add _ _ (zero_lt_one.trans hgt1).ne' hgt1.ne']
    have hy1 : ncfFinEval (d : ℤ) rest - 1 =
        GenContFract.finEvalReal
          (((d : ℝ) - 2) :: ((rest.flatMap fun x : ℕ ↦ [(1 : ℝ), ((x : ℝ) - 2)]) ++ [1])) := by
      rw [hih, GenContFract.finEvalReal_cons, GenContFract.finEvalReal_cons, Int.cast_natCast]
      ring
    rw [hy1]
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      GenContFract.finEvalReal_cons_cons]

/-! ### Infinite NCF-to-RCF transformation `(\ref{n_k})`, `(\ref{Trans2})`, `(\ref{ck})`,
`(\ref{Trans10})` -/

/-- Jump indices `n_0 < n_1 < n_2 < …` from `(\ref{n_k})` for a sequence `b` having `3 ≤ b n`
infinitely often: `n_0 = 0`, and `n_{k+1} = Nat.find (hinf (n_k)) + 1`, so `b (n_{k+1} - 1) ≥ 3`
and `b j = 2` on `[n_k, n_{k+1} - 1)`. -/
def ncfJumpIdx (b : ℕ → ℕ) (hinf : ∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.find (hinf (ncfJumpIdx b hinf k)) + 1

/-- Base index `ncfJumpIdx b hinf 0 = 0`. -/
@[simp, grind =]
theorem ncfJumpIdx_zero (b : ℕ → ℕ) (hinf : ∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n) :
    ncfJumpIdx b hinf 0 = 0 := by
  rfl

/-- Step recurrence `ncfJumpIdx b hinf (k + 1) = Nat.find (hinf (ncfJumpIdx b hinf k)) + 1`. -/
@[simp, grind =]
theorem ncfJumpIdx_succ (b : ℕ → ℕ) (hinf : ∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n) (k : ℕ) :
    ncfJumpIdx b hinf (k + 1) = Nat.find (hinf (ncfJumpIdx b hinf k)) + 1 := by
  rfl

/-- Strict one-step growth `ncfJumpIdx b hinf k < ncfJumpIdx b hinf (k + 1)`. -/
theorem ncfJumpIdx_lt_succ (b : ℕ → ℕ) (hinf : ∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n) (k : ℕ) :
    ncfJumpIdx b hinf k < ncfJumpIdx b hinf (k + 1) := by
  have hle : ncfJumpIdx b hinf k ≤ Nat.find (hinf (ncfJumpIdx b hinf k)) :=
    (Nat.find_spec (hinf (ncfJumpIdx b hinf k))).1
  rw [ncfJumpIdx_succ]
  omega

/-- Strict monotonicity of `ncfJumpIdx b hinf`. -/
theorem strictMono_ncfJumpIdx (b : ℕ → ℕ) (hinf : ∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n) :
    StrictMono (ncfJumpIdx b hinf) :=
  strictMono_nat_of_lt_succ (ncfJumpIdx_lt_succ b hinf)

/-- At each jump endpoint `n_{k+1} - 1`, `3 ≤ b (n_{k+1} - 1)`. -/
theorem three_le_at_ncfJumpIdx_pred (b : ℕ → ℕ) (hinf : ∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n) (k : ℕ) :
    3 ≤ b (ncfJumpIdx b hinf (k + 1) - 1) := by
  simpa [ncfJumpIdx_succ] using (Nat.find_spec (hinf (ncfJumpIdx b hinf k))).2

/-- Between consecutive jump indices (`n_k ≤ j < n_{k+1} - 1`), `b j = 2`. -/
theorem eq_two_between_ncfJumpIdx {b : ℕ → ℕ} (hb2 : ∀ j : ℕ, 2 ≤ b j)
    (hinf : ∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n) {k j : ℕ}
    (hj1 : ncfJumpIdx b hinf k ≤ j) (hj2 : j < ncfJumpIdx b hinf (k + 1) - 1) :
    b j = 2 := by
  have hj_lt : j < Nat.find (hinf (ncfJumpIdx b hinf k)) := by
    simpa [ncfJumpIdx_succ] using hj2
  have hnot := Nat.find_min (hinf (ncfJumpIdx b hinf k)) hj_lt
  have hlt3 : ¬ 3 ≤ b j := fun h3 ↦ hnot ⟨hj1, h3⟩
  have := hb2 j
  omega

/-- Uniqueness of `ncfJumpIdx`: any strictly increasing sequence `n` starting at `0` whose
blocks end at `3 ≤ b (n (k + 1) - 1)` with `b j = 2` on `[n k, n (k + 1) - 1)` coincides with
`ncfJumpIdx`. -/
theorem ncfJumpIdx_eq_of_block {b : ℕ → ℕ} (hinf : ∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n)
    {n : ℕ → ℕ} (hn0 : n 0 = 0) (hn_lt : ∀ k : ℕ, n k < n (k + 1))
    (h3 : ∀ k : ℕ, 3 ≤ b (n (k + 1) - 1))
    (h2 : ∀ k j : ℕ, n k ≤ j → j < n (k + 1) - 1 → b j = 2) (k : ℕ) :
    ncfJumpIdx b hinf k = n k := by
  induction k with
  | zero => exact hn0.symm
  | succ k ih =>
    rw [ncfJumpIdx_succ, ih]
    have hfind : Nat.find (hinf (n k)) = n (k + 1) - 1 := by
      refine (Nat.find_eq_iff (hinf (n k))).mpr ⟨⟨by have := hn_lt k; omega, h3 k⟩, ?_⟩
      intro j hj ⟨hjn, hj3⟩
      have := h2 k j hjn hj
      omega
    rw [hfind]
    have := hn_lt k
    omega

/-- Transformed RCF partial-quotient sequence `c_0, c_1, …` from `(\ref{ck})` (0-indexed):
`c (2 * k) = n_{k+1} - n_k` and `c (2 * k + 1) = b (n_{k+1} - 1) - 2`. -/
def ncfToRcfSeq (b : ℕ → ℕ) (hinf : ∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n) (m : ℕ) : ℕ :=
  if m % 2 = 0 then
    ncfJumpIdx b hinf (m / 2 + 1) - ncfJumpIdx b hinf (m / 2)
  else
    b (ncfJumpIdx b hinf (m / 2 + 1) - 1) - 2

/-- Even entries `c (2 * k) = n_{k+1} - n_k`. -/
@[simp, grind =]
theorem ncfToRcfSeq_even (b : ℕ → ℕ) (hinf : ∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n) (k : ℕ) :
    ncfToRcfSeq b hinf (2 * k) = ncfJumpIdx b hinf (k + 1) - ncfJumpIdx b hinf k := by
  simp [ncfToRcfSeq]

/-- Odd entries `c (2 * k + 1) = b (n_{k+1} - 1) - 2`. -/
@[simp, grind =]
theorem ncfToRcfSeq_odd (b : ℕ → ℕ) (hinf : ∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n) (k : ℕ) :
    ncfToRcfSeq b hinf (2 * k + 1) = b (ncfJumpIdx b hinf (k + 1) - 1) - 2 := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [ncfToRcfSeq, hdiv]

/-- Positivity `1 ≤ ncfToRcfSeq b hinf m` for all `m : ℕ`. -/
theorem one_le_ncfToRcfSeq (b : ℕ → ℕ) (hinf : ∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n) (m : ℕ) :
    1 ≤ ncfToRcfSeq b hinf m := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [ncfToRcfSeq_even]
    have := ncfJumpIdx_lt_succ b hinf k
    omega
  · rw [ncfToRcfSeq_odd]
    have := three_le_at_ncfJumpIdx_pred b hinf k
    omega

private lemma finEvalTail_cons_zero_cons (x y : ℝ) (rest : List ℝ) :
    GenContFract.finEvalTail (x :: 0 :: y :: rest) =
      GenContFract.finEvalTail ((x + y) :: rest) := by
  conv_lhs =>
    rw [GenContFract.finEvalTail_cons, GenContFract.finEvalTail_cons,
      GenContFract.finEvalTail_cons, GenContFract.gaussBranch_eq_inv,
      GenContFract.gaussBranch_eq_inv, GenContFract.gaussBranch_eq_inv]
  conv_rhs =>
    rw [GenContFract.finEvalTail_cons, GenContFract.gaussBranch_eq_inv]
  rw [add_inv_zero_add_inv x (y + GenContFract.finEvalTail rest), add_assoc]

private lemma finEvalTail_replicate_one_zero_append (m : ℕ) (x : ℝ) (rest : List ℝ) :
    GenContFract.finEvalTail ((List.replicate m [(1 : ℝ), 0]).flatten ++ x :: rest) =
      GenContFract.finEvalTail (((m : ℝ) + x) :: rest) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, List.cons_append,
      List.singleton_append, GenContFract.finEvalTail_cons, GenContFract.finEvalTail_cons, ih,
      ← GenContFract.finEvalTail_cons, ← GenContFract.finEvalTail_cons,
      finEvalTail_cons_zero_cons]
    congr 2
    push_cast
    ring

private lemma finEvalTail_jump_block {b : ℕ → ℕ} (hb2 : ∀ j : ℕ, 2 ≤ b j)
    (hinf : ∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n) (k : ℕ) (tail : List ℝ) :
    let n := ncfJumpIdx b hinf
    let c := ncfToRcfSeq b hinf
    let F : ℕ → List ℝ := fun j ↦ [(1 : ℝ), ((b j : ℝ) - 2)]
    GenContFract.finEvalTail
        (((List.range (n (k + 1) - n k)).flatMap fun t ↦ F (n k + t)) ++ 1 :: tail) =
      GenContFract.finEvalTail ((c (2 * k) : ℝ) :: (c (2 * k + 1) : ℝ) :: 1 :: tail) := by
  intro n c F
  have hlt : n k < n (k + 1) := ncfJumpIdx_lt_succ b hinf k
  let m := n (k + 1) - n k - 1
  have hdiff : n (k + 1) - n k = m + 1 := by omega
  have hflat : ∀ (l : List ℕ) (g : ℕ → List ℝ), l.flatMap g = (l.map g).flatten := by
    intro l g
    induction l <;> simp [*]
  have hsplit : (List.range (n (k + 1) - n k)).flatMap (fun t ↦ F (n k + t)) =
      (List.replicate m [(1 : ℝ), 0]).flatten ++ [(1 : ℝ), (c (2 * k + 1) : ℝ)] := by
    rw [hdiff, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    congr 1
    · have hrep : List.map (fun t ↦ F (n k + t)) (List.range m) =
          List.replicate m [(1 : ℝ), 0] := by
        refine List.ext_getElem (by simp) fun t ht1 _ ↦ ?_
        have htm : t < m := by simpa using ht1
        have hbt : b (n k + t) = 2 := by
          dsimp only [n, m] at htm ⊢
          exact eq_two_between_ncfJumpIdx hb2 hinf (k := k) (by omega) (by omega)
        simp [F, hbt]
      rw [hflat, hrep]
    · have hind : n k + m = n (k + 1) - 1 := by omega
      have h3 : 3 ≤ b (n (k + 1) - 1) := three_le_at_ncfJumpIdx_pred b hinf k
      dsimp only [F, c, n] at hind h3 ⊢
      rw [hind, ncfToRcfSeq_odd, Nat.cast_sub (by omega)]
      norm_num
  rw [hsplit, List.append_assoc, List.cons_append, List.singleton_append]
  rw [finEvalTail_replicate_one_zero_append m 1 ((c (2 * k + 1) : ℝ) :: 1 :: tail)]
  have hck : (c (2 * k) : ℝ) = (m : ℝ) + 1 := by
    dsimp only [c, m]
    rw [ncfToRcfSeq_even, hdiff]
    push_cast
    rfl
  rw [hck]

private lemma finEvalTail_jump_prefix_eq {b : ℕ → ℕ} (hb2 : ∀ j : ℕ, 2 ≤ b j)
    (hinf : ∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n) (k : ℕ) :
    ∀ tail : List ℝ,
      GenContFract.finEvalTail
          (((List.range (ncfJumpIdx b hinf k)).flatMap
            fun j ↦ [(1 : ℝ), ((b j : ℝ) - 2)]) ++ 1 :: tail) =
        GenContFract.finEvalTail
          (((List.range (2 * k)).map fun i ↦ (ncfToRcfSeq b hinf i : ℝ)) ++ 1 :: tail) := by
  let n := ncfJumpIdx b hinf
  let c := ncfToRcfSeq b hinf
  let F : ℕ → List ℝ := fun j ↦ [(1 : ℝ), ((b j : ℝ) - 2)]
  induction k with
  | zero =>
    intro tail
    simp
  | succ k ih =>
    intro tail
    have hlt : n k < n (k + 1) := ncfJumpIdx_lt_succ b hinf k
    have hrange : List.range (n (k + 1)) =
        List.range (n k) ++ (List.range (n (k + 1) - n k)).map fun t ↦ n k + t := by
      refine List.ext_getElem (by simp; omega) fun i h1 _ ↦ ?_
      simp only [List.length_range] at h1
      by_cases hi : i < n k
      · simp [List.getElem_append_left, hi]
      · have hge : n k ≤ i := Nat.le_of_not_lt hi
        rw [List.getElem_append_right (by simpa using hge)]
        simp only [List.getElem_range, List.getElem_map, List.length_range]
        omega
    have hblock_ne : ∃ rest : List ℝ,
        ((List.range (n (k + 1) - n k)).flatMap fun t ↦ F (n k + t)) = 1 :: rest := by
      have hpos : 0 < n (k + 1) - n k := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      refine ⟨((b (n k) : ℝ) - 2) ::
          ((List.range m).flatMap fun t ↦ F (n k + (t + 1))), ?_⟩
      rw [hm, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp [F]
    obtain ⟨rest, hrest⟩ := hblock_ne
    have h1 :
        ((List.range (n (k + 1))).flatMap F) ++ 1 :: tail =
          ((List.range (n k)).flatMap F) ++ 1 :: (rest ++ 1 :: tail) := by
      rw [hrange, List.flatMap_append, List.flatMap_map]
      have hrest' : ((List.range (n (k + 1) - n k)).flatMap fun t ↦ F (n k + t)) ++ 1 :: tail =
          1 :: (rest ++ 1 :: tail) := by
        rw [hrest, List.cons_append]
      rw [List.append_assoc, hrest']
    rw [h1, ih (rest ++ 1 :: tail)]
    have h2 :
        ((List.range (2 * k)).map fun i ↦ (c i : ℝ)) ++ 1 :: (rest ++ 1 :: tail) =
          ((List.range (2 * k)).map fun i ↦ (c i : ℝ)) ++
            (((List.range (n (k + 1) - n k)).flatMap fun t ↦ F (n k + t)) ++ 1 :: tail) := by
      rw [hrest, List.cons_append]
    rw [h2, GenContFract.finEvalTail_append,
      finEvalTail_jump_block hb2 hinf k tail, ← GenContFract.finEvalTail_append]
    have hr2 : List.range (2 * (k + 1)) = List.range (2 * k) ++ [2 * k, 2 * k + 1] := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.range_succ, List.range_succ,
        List.append_assoc, List.singleton_append]
    rw [hr2, List.map_append, List.map_cons, List.map_singleton, List.append_assoc]
    rfl

/-- Finite jump-index NCF-to-RCF identity `(\ref{Trans2})`:
`T_{n_k} = [b₀ - 1; c₀, c₁, …, c_{2k-1}, 1]` for all `k : ℕ`. -/
theorem ncf_convs_jump_eq_finEvalList (b₀ : ℤ) {b : ℕ → ℕ}
    (hb2 : ∀ j : ℕ, 2 ≤ b j) (hinf : ∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n) (k : ℕ) :
    (srcfGCF b₀ (fun _ ↦ -1) b).convs (ncfJumpIdx b hinf k) =
      GenContFract.finEvalList (b₀ - 1)
        ((List.range (2 * k)).map (ncfToRcfSeq b hinf) ++ [1]) := by
  have hl : ∀ d ∈ (List.range (ncfJumpIdx b hinf k)).map b, 2 ≤ d := by
    intro d hd
    rcases List.mem_map.mp hd with ⟨j, _, rfl⟩
    exact hb2 j
  rw [← ncfFinEval_range_eq_convs b₀ hb2 (ncfJumpIdx b hinf k),
    ncfFinEval_eq_finEvalReal b₀ _ hl, GenContFract.finEvalReal_cons,
    List.flatMap_map]
  have htail := finEvalTail_jump_prefix_eq hb2 hinf k []
  rw [htail]
  simp only [GenContFract.finEvalList_def, List.map_append, List.map_map, List.map_cons,
    List.map_nil, Nat.cast_one, Int.cast_sub, Int.cast_one]
  rfl

private lemma cfDenSeq_pred_eq_contDen (c : ℕ → ℕ) (m : ℕ) :
    GenContFract.cfDenSeq (fun i ↦ c (i - 1)) m = Real.contDen c m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp
    · simp
    · rw [GenContFract.cfDenSeq_add_two, Real.contDen_add_two,
        ih (k + 1) (by omega), ih k (by omega)]
      rfl

private lemma cfNumSeqInt_pred_eq_contNum (a₀ : ℤ) (c : ℕ → ℕ) (m : ℕ) :
    GenContFract.cfNumSeqInt a₀ (fun i ↦ c (i - 1)) m = Real.contNum a₀ c m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp
    · simp
    · rw [GenContFract.cfNumSeqInt_add_two, Real.contNum_add_two,
        ih (k + 1) (by omega), ih k (by omega)]
      rfl

/-- Exact gap between the jump convergent `T_{n_k}` and the `2k`-th RCF convergent `P_{2k}/Q_{2k}`
(`main.tex:609-612`):
`|T_{n_k} - P_{2k} / Q_{2k}| = 1 / (Q_{2k} * (Q_{2k} + Q_{2k-1}))` for `1 ≤ k`. -/
theorem abs_ncf_convs_jump_sub_rcf (b₀ : ℤ) {b : ℕ → ℕ}
    (hb2 : ∀ j : ℕ, 2 ≤ b j) (hinf : ∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n) {k : ℕ} (hk : 1 ≤ k) :
    |(srcfGCF b₀ (fun _ ↦ -1) b).convs (ncfJumpIdx b hinf k) -
        (GenContFract.ofSeq (b₀ - 1) (ncfToRcfSeq b hinf)).convs (2 * k)| =
      1 / ((Real.contDen (ncfToRcfSeq b hinf) (2 * k) : ℝ) *
        ((Real.contDen (ncfToRcfSeq b hinf) (2 * k) : ℝ) +
          (Real.contDen (ncfToRcfSeq b hinf) (2 * k - 1) : ℝ))) := by
  let c := ncfToRcfSeq b hinf
  have hc : ∀ m : ℕ, 1 ≤ c m := one_le_ncfToRcfSeq b hinf
  let c' : ℕ → ℕ := fun i ↦ c (i - 1)
  have hc' : ∀ j, 1 ≤ j → j ≤ 2 * k → 1 ≤ c' j := fun j _ _ ↦ hc (j - 1)
  have hmob := GenContFract.add_finEvalTail_append_real_eq_mobius (b₀ - 1) (a := c')
    (n := 2 * k + 1) (by omega) (by simpa using hc') (y := 1) one_pos
  have hfin : (srcfGCF b₀ (fun _ ↦ -1) b).convs (ncfJumpIdx b hinf k) =
      ((Real.contNum (b₀ - 1) c (2 * k) : ℝ) +
          (Real.contNum (b₀ - 1) c (2 * k - 1) : ℝ)) /
        ((Real.contDen c (2 * k) : ℝ) + (Real.contDen c (2 * k - 1) : ℝ)) := by
    rw [ncf_convs_jump_eq_finEvalList b₀ hb2 hinf k, GenContFract.finEvalList_def,
      List.map_append, List.map_map, List.map_singleton, Nat.cast_one]
    have hmap : ((List.range (2 * k)).map ((Nat.cast : ℕ → ℝ) ∘ c)) =
        ((List.range (2 * k + 1 - 1)).map fun i ↦ (c' (i + 1) : ℝ)) := by
      simp [c', Function.comp_def]
    rw [hmap, hmob]
    simp only [Nat.add_sub_cancel, show 2 * k + 1 - 2 = 2 * k - 1 by omega, one_mul]
    dsimp only [c']
    rw [cfNumSeqInt_pred_eq_contNum, cfNumSeqInt_pred_eq_contNum,
      cfDenSeq_pred_eq_contDen, cfDenSeq_pred_eq_contDen]
  have hq2k : (0 : ℝ) < (Real.contDen c (2 * k) : ℝ) :=
    Nat.cast_pos.mpr (Real.contDen_pos hc (2 * k))
  have hq2k1 : (0 : ℝ) < (Real.contDen c (2 * k - 1) : ℝ) :=
    Nat.cast_pos.mpr (Real.contDen_pos hc (2 * k - 1))
  have hsum_pos : 0 < (Real.contDen c (2 * k) : ℝ) + (Real.contDen c (2 * k - 1) : ℝ) :=
    add_pos hq2k hq2k1
  have hdet :
      (Real.contNum (b₀ - 1) c (2 * k - 1) : ℝ) * (Real.contDen c (2 * k) : ℝ) -
        (Real.contNum (b₀ - 1) c (2 * k) : ℝ) * (Real.contDen c (2 * k - 1) : ℝ) = 1 := by
    have hz := Real.contNum_mul_contDen_succ_sub (b₀ - 1) c (2 * k - 1)
    have hsucc : 2 * k - 1 + 1 = 2 * k := by omega
    rw [hsucc, show (-1 : ℤ) ^ (2 * k) = 1 by simp [pow_mul]] at hz
    exact_mod_cast hz
  have hdiff :
      (srcfGCF b₀ (fun _ ↦ -1) b).convs (ncfJumpIdx b hinf k) -
          (GenContFract.ofSeq (b₀ - 1) c).convs (2 * k) =
        1 / ((Real.contDen c (2 * k) : ℝ) *
          ((Real.contDen c (2 * k) : ℝ) + (Real.contDen c (2 * k - 1) : ℝ))) := by
    rw [hfin, GenContFract.ofSeq_convs]
    field_simp [hq2k.ne', hsum_pos.ne']
    linear_combination hdet
  rw [hdiff, abs_of_pos (one_div_pos.mpr (mul_pos hq2k hsum_pos))]

/-- Convergence of the NCF–RCF jump-convergent difference `T_{n_k} - P_{2k} / Q_{2k} → 0`. -/
theorem tendsto_ncf_convs_jump_sub_rcf (b₀ : ℤ) {b : ℕ → ℕ}
    (hb2 : ∀ j : ℕ, 2 ≤ b j) (hinf : ∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n) :
    Tendsto (fun k : ℕ ↦
      (srcfGCF b₀ (fun _ ↦ -1) b).convs (ncfJumpIdx b hinf k) -
        (GenContFract.ofSeq (b₀ - 1) (ncfToRcfSeq b hinf)).convs (2 * k))
      atTop (𝓝 0) := by
  let c := ncfToRcfSeq b hinf
  have hc : ∀ m : ℕ, 1 ≤ c m := one_le_ncfToRcfSeq b hinf
  refine squeeze_zero_norm' (a := fun k : ℕ ↦ 1 / (k : ℝ)) ?_ tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [Real.norm_eq_abs, abs_ncf_convs_jump_sub_rcf b₀ hb2 hinf hk]
  have hle : k ≤ Real.contDen c (2 * k) :=
    le_trans (by omega : k ≤ 2 * k) (Real.le_contDen hc (2 * k))
  have hq2k : (k : ℝ) ≤ (Real.contDen c (2 * k) : ℝ) := by exact_mod_cast hle
  have hq2k1 : (1 : ℝ) ≤ (Real.contDen c (2 * k - 1) : ℝ) :=
    by exact_mod_cast Real.one_le_contDen hc (2 * k - 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  exact one_div_le_one_div_of_le hk_pos (by nlinarith)

/-- **Infinite NCF-to-RCF transformation** `(\ref{Trans10})`: for any sequence `b` with
`∀ j, 2 ≤ b j` and `3 ≤ b n` infinitely often,
`srcfVal b₀ (fun _ ↦ -1) b = Real.ofContFract (b₀ - 1) (ncfToRcfSeq b hinf)`. -/
theorem srcfVal_ncf_eq_ofContFract (b₀ : ℤ) {b : ℕ → ℕ}
    (hb2 : ∀ j : ℕ, 2 ≤ b j) (hinf : ∀ N : ℕ, ∃ n ≥ N, 3 ≤ b n) :
    srcfVal b₀ (fun _ ↦ -1) b = Real.ofContFract (b₀ - 1) (ncfToRcfSeq b hinf) := by
  have hbase : IsSRCFBase (fun _ ↦ -1) b := isSRCFBase_neg_one_of_two_le hb2
  have hc : ∀ m : ℕ, 1 ≤ ncfToRcfSeq b hinf m := one_le_ncfToRcfSeq b hinf
  have h1 : Tendsto (fun k : ℕ ↦ (srcfGCF b₀ (fun _ ↦ -1) b).convs (ncfJumpIdx b hinf k))
      atTop (𝓝 (srcfVal b₀ (fun _ ↦ -1) b)) :=
    (tendsto_srcfGCF_convs b₀ hbase).comp (strictMono_ncfJumpIdx b hinf).tendsto_atTop
  have h2 : Tendsto (fun k : ℕ ↦
      (GenContFract.ofSeq (b₀ - 1) (ncfToRcfSeq b hinf)).convs (2 * k))
      atTop (𝓝 (Real.ofContFract (b₀ - 1) (ncfToRcfSeq b hinf))) :=
    (Real.tendsto_ofContFract_convs (b₀ - 1) hc).comp
      (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩)
  have hdiff := h1.sub h2
  have heq : srcfVal b₀ (fun _ ↦ -1) b - Real.ofContFract (b₀ - 1) (ncfToRcfSeq b hinf) = 0 :=
    tendsto_nhds_unique hdiff (tendsto_ncf_convs_jump_sub_rcf b₀ hb2 hinf)
  linarith

/-! ### Remark `RemIto`: Inverse RCF-to-NCF construction -/

/-- Cumulative block-length prefix sums for `Remark \ref{RemIto}` (`main.tex:627-631`):
block `k` has length `(a (2 * k) - 1) + 1`, consisting of `(a (2 * k) - 1)` copies of `2`
followed by `a (2 * k + 1) + 2`. -/
def rcfBlockSum (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => rcfBlockSum a k + ((a (2 * k) - 1) + 1)

/-- Base value `rcfBlockSum a 0 = 0`. -/
@[simp, grind =]
theorem rcfBlockSum_zero (a : ℕ → ℕ) : rcfBlockSum a 0 = 0 := by
  rfl

/-- Recurrence `rcfBlockSum a (k + 1) = rcfBlockSum a k + ((a (2 * k) - 1) + 1)`. -/
@[simp, grind =]
theorem rcfBlockSum_succ (a : ℕ → ℕ) (k : ℕ) :
    rcfBlockSum a (k + 1) = rcfBlockSum a k + ((a (2 * k) - 1) + 1) := by
  rfl

/-- Strict growth `rcfBlockSum a k < rcfBlockSum a (k + 1)`. -/
theorem rcfBlockSum_lt_succ (a : ℕ → ℕ) (k : ℕ) : rcfBlockSum a k < rcfBlockSum a (k + 1) := by
  rw [rcfBlockSum_succ]
  omega

/-- Strict monotonicity of `rcfBlockSum a`. -/
theorem strictMono_rcfBlockSum (a : ℕ → ℕ) : StrictMono (rcfBlockSum a) :=
  strictMono_nat_of_lt_succ (rcfBlockSum_lt_succ a)

private lemma exists_lt_rcfBlockSum (a : ℕ → ℕ) (m : ℕ) : ∃ k : ℕ, m < rcfBlockSum a (k + 1) :=
  ⟨m, lt_of_lt_of_le (Nat.lt_succ_self m) ((strictMono_rcfBlockSum a).id_le (m + 1))⟩

/-- Inverse RCF-to-NCF sequence from `Remark \ref{RemIto}` (`main.tex:627-631`), interleaving
`(a (2 * k) - 1)` copies of `2` followed by `a (2 * k + 1) + 2`. -/
def rcfToNcfSeq (a : ℕ → ℕ) (m : ℕ) : ℕ :=
  let k := Nat.find (exists_lt_rcfBlockSum a m)
  if m + 1 = rcfBlockSum a (k + 1) then a (2 * k + 1) + 2 else 2

/-- Every entry of `rcfToNcfSeq a` satisfies `2 ≤ rcfToNcfSeq a m`. -/
theorem two_le_rcfToNcfSeq (a : ℕ → ℕ) (m : ℕ) : 2 ≤ rcfToNcfSeq a m := by
  dsimp only [rcfToNcfSeq]
  split_ifs <;> omega

private lemma find_rcfBlockSum_eq {a : ℕ → ℕ} {k j : ℕ}
    (hj1 : rcfBlockSum a k ≤ j) (hj2 : j < rcfBlockSum a (k + 1)) :
    Nat.find (exists_lt_rcfBlockSum a j) = k := by
  refine (Nat.find_eq_iff (exists_lt_rcfBlockSum a j)).mpr ⟨hj2, fun r hr hlt ↦ ?_⟩
  have hle : rcfBlockSum a (r + 1) ≤ rcfBlockSum a k :=
    (strictMono_rcfBlockSum a).monotone (by omega)
  omega

/-- Interior entries of block `k` (`rcfBlockSum a k ≤ j < rcfBlockSum a (k + 1) - 1`) equal `2`.
-/
theorem rcfToNcfSeq_eq_two_of_mem_block (a : ℕ → ℕ) {k j : ℕ}
    (hj1 : rcfBlockSum a k ≤ j) (hj2 : j < rcfBlockSum a (k + 1) - 1) :
    rcfToNcfSeq a j = 2 := by
  have hlt : j < rcfBlockSum a (k + 1) := by
    have := rcfBlockSum_lt_succ a k
    omega
  have hfind : Nat.find (exists_lt_rcfBlockSum a j) = k := find_rcfBlockSum_eq hj1 hlt
  dsimp only [rcfToNcfSeq]
  rw [hfind]
  split_ifs with h
  · omega
  · rfl

/-- The endpoint entry of block `k` equals `a (2 * k + 1) + 2`. -/
theorem rcfToNcfSeq_block_end (a : ℕ → ℕ) (k : ℕ) :
    rcfToNcfSeq a (rcfBlockSum a (k + 1) - 1) = a (2 * k + 1) + 2 := by
  have hlt_k : rcfBlockSum a k < rcfBlockSum a (k + 1) := rcfBlockSum_lt_succ a k
  have hfind : Nat.find (exists_lt_rcfBlockSum a (rcfBlockSum a (k + 1) - 1)) = k :=
    find_rcfBlockSum_eq (by omega) (by omega)
  dsimp only [rcfToNcfSeq]
  rw [hfind]
  split_ifs with h
  · rfl
  · omega

/-- When `∀ k, 1 ≤ a k`, the RCF-to-NCF transform `rcfToNcfSeq a` satisfies `IsNCF`. -/
theorem isNCF_rcfToNcfSeq {a : ℕ → ℕ} (ha : ∀ k : ℕ, 1 ≤ a k) :
    IsNCF (fun _ ↦ -1) (rcfToNcfSeq a) := by
  refine (isNCF_def _ _).mpr ⟨fun _ ↦ rfl, two_le_rcfToNcfSeq a, fun N ↦ ?_⟩
  refine ⟨rcfBlockSum a (N + 1) - 1, ?_, ?_⟩
  · have hN : N ≤ rcfBlockSum a N := (strictMono_rcfBlockSum a).id_le N
    have hlt := rcfBlockSum_lt_succ a N
    omega
  · rw [rcfToNcfSeq_block_end]
    have := ha (2 * N + 1)
    omega

/-- The jump indices of `rcfToNcfSeq a` coincide with `rcfBlockSum a`. -/
theorem ncfJumpIdx_rcfToNcfSeq {a : ℕ → ℕ} (ha : ∀ k : ℕ, 1 ≤ a k) (k : ℕ) :
    ncfJumpIdx (rcfToNcfSeq a) (isNCF_rcfToNcfSeq ha).inf_three k = rcfBlockSum a k :=
  ncfJumpIdx_eq_of_block (isNCF_rcfToNcfSeq ha).inf_three
    (rcfBlockSum_zero a) (rcfBlockSum_lt_succ a)
    (fun j ↦ by rw [rcfToNcfSeq_block_end]; have := ha (2 * j + 1); omega)
    (fun _ j hj1 hj2 ↦ rcfToNcfSeq_eq_two_of_mem_block a hj1 hj2) k

/-- Left-inverse property: applying `ncfToRcfSeq` to `rcfToNcfSeq a` recovers `a`. -/
theorem ncfToRcfSeq_rcfToNcfSeq {a : ℕ → ℕ} (ha : ∀ k : ℕ, 1 ≤ a k) (m : ℕ) :
    ncfToRcfSeq (rcfToNcfSeq a) (isNCF_rcfToNcfSeq ha).inf_three m = a m := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [ncfToRcfSeq_even, ncfJumpIdx_rcfToNcfSeq ha (k + 1), ncfJumpIdx_rcfToNcfSeq ha k,
      rcfBlockSum_succ, Nat.add_sub_cancel_left]
    have := ha (2 * k)
    omega
  · rw [ncfToRcfSeq_odd, ncfJumpIdx_rcfToNcfSeq ha (k + 1), rcfToNcfSeq_block_end]
    omega

/-- **Ito's inverse transformation** (`Remark \ref{RemIto}`, `main.tex:627-631`):
`Real.ofContFract 0 a = srcfVal 1 (fun _ ↦ -1) (rcfToNcfSeq a)` for any `∀ k, 1 ≤ a k`. -/
theorem ofContFract_zero_eq_srcfVal_rcfToNcfSeq {a : ℕ → ℕ} (ha : ∀ k : ℕ, 1 ≤ a k) :
    Real.ofContFract 0 a = srcfVal 1 (fun _ ↦ -1) (rcfToNcfSeq a) := by
  have hncf := isNCF_rcfToNcfSeq ha
  rw [srcfVal_ncf_eq_ofContFract 1 hncf.two_le hncf.inf_three]
  simp only [sub_self]
  congr 1
  funext m
  exact (ncfToRcfSeq_rcfToNcfSeq ha m).symm

/-! ### Counterexample to `(\ref{Form})` and `Theorem \ref{ThHancl}` -/

private noncomputable def seqTrunc (step : (ℕ → ℕ) → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ ↦ 1
  | n + 1 =>
    let prev := seqTrunc step n
    fun m ↦ if m = n then step prev n else prev m

private lemma seqTrunc_lt {step : (ℕ → ℕ) → ℕ → ℕ} {m n : ℕ} (hmn : m < n) :
    seqTrunc step n m = seqTrunc step (m + 1) m := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hmn) with rfl | hlt
    · rfl
    · conv_lhs => dsimp only [seqTrunc]
      split_ifs with h
      · omega
      · exact ih hlt

private lemma seqTrunc_diag_eq (step : (ℕ → ℕ) → ℕ → ℕ) (m : ℕ) :
    seqTrunc step (m + 1) m = step (seqTrunc step m) m := by
  conv_lhs => dsimp only [seqTrunc]
  split_ifs with h
  · rfl
  · omega

private lemma contDen_seqTrunc_eq (step : (ℕ → ℕ) → ℕ → ℕ) (m : ℕ) :
    Real.contDen (seqTrunc step m) m = Real.contDen (fun i ↦ seqTrunc step (i + 1) i) m :=
  Real.contDen_congr fun _ hk ↦ seqTrunc_lt hk

/-- Recursive RCF sequence `hanclRcfSeq s` from `(\ref{Rec})` (`main.tex:662`):
`c (2 * k) = max 1 ⌊(Q_{2k}) ^ (s - 2)⌋` and `c (2 * k + 1) = 1`. -/
noncomputable def hanclRcfSeq (s : ℝ) (m : ℕ) : ℕ :=
  seqTrunc
    (fun a j ↦ if j % 2 = 0 then max 1 (Nat.floor ((Real.contDen a j : ℝ) ^ (s - 2))) else 1)
    (m + 1) m

/-- Even entries of `hanclRcfSeq s` satisfy
`hanclRcfSeq s (2 * k) = max 1 (Nat.floor ((Real.contDen (hanclRcfSeq s) (2 * k) : ℝ) ^ (s - 2)))`.
-/
theorem hanclRcfSeq_even (s : ℝ) (k : ℕ) :
    hanclRcfSeq s (2 * k) =
      max 1 (Nat.floor ((Real.contDen (hanclRcfSeq s) (2 * k) : ℝ) ^ (s - 2))) := by
  let step : (ℕ → ℕ) → ℕ → ℕ :=
    fun a j ↦ if j % 2 = 0 then max 1 (Nat.floor ((Real.contDen a j : ℝ) ^ (s - 2))) else 1
  change seqTrunc step (2 * k + 1) (2 * k) = _
  rw [seqTrunc_diag_eq step (2 * k)]
  dsimp only [step]
  split_ifs with h
  · rw [contDen_seqTrunc_eq step (2 * k)]
    rfl
  · omega

/-- Odd entries of `hanclRcfSeq s` equal `1`. -/
@[simp, grind =]
theorem hanclRcfSeq_odd (s : ℝ) (k : ℕ) : hanclRcfSeq s (2 * k + 1) = 1 := by
  let step : (ℕ → ℕ) → ℕ → ℕ :=
    fun a j ↦ if j % 2 = 0 then max 1 (Nat.floor ((Real.contDen a j : ℝ) ^ (s - 2))) else 1
  change seqTrunc step (2 * k + 1 + 1) (2 * k + 1) = 1
  rw [seqTrunc_diag_eq step (2 * k + 1)]
  dsimp only [step]
  split_ifs with h
  · omega
  · rfl

/-- Positivity `1 ≤ hanclRcfSeq s m` for all `s : ℝ` and `m : ℕ`. -/
theorem one_le_hanclRcfSeq (s : ℝ) (m : ℕ) : 1 ≤ hanclRcfSeq s m := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [hanclRcfSeq_even]
    exact le_max_left 1 _
  · rw [hanclRcfSeq_odd]

/-- When `2 ≤ s`,
`hanclRcfSeq s (2 * k) = Nat.floor ((Real.contDen (hanclRcfSeq s) (2 * k)) ^ (s - 2))`
(`(\ref{Rec})`). -/
theorem hanclRcfSeq_even_of_two_le {s : ℝ} (hs : 2 ≤ s) (k : ℕ) :
    hanclRcfSeq s (2 * k) =
      Nat.floor ((Real.contDen (hanclRcfSeq s) (2 * k) : ℝ) ^ (s - 2)) := by
  rw [hanclRcfSeq_even]
  have hq1 : (1 : ℝ) ≤ (Real.contDen (hanclRcfSeq s) (2 * k) : ℝ) := by
    exact_mod_cast Real.one_le_contDen (one_le_hanclRcfSeq s) (2 * k)
  have hpow : 1 ≤ (Real.contDen (hanclRcfSeq s) (2 * k) : ℝ) ^ (s - 2) :=
    Real.one_le_rpow hq1 (sub_nonneg.mpr hs)
  have hfl : 1 ≤ Nat.floor ((Real.contDen (hanclRcfSeq s) (2 * k) : ℝ) ^ (s - 2)) :=
    Nat.floor_pos.mpr hpow
  exact max_eq_right hfl

/-- Matching `{2, 3}`-valued NCF sequence `hanclNcfSeq s` whose RCF transform equals
`hanclRcfSeq s`. -/
noncomputable def hanclNcfSeq (s : ℝ) : ℕ → ℕ :=
  rcfToNcfSeq (hanclRcfSeq s)

/-- Every digit of `hanclNcfSeq s` belongs to `{2, 3}`. -/
theorem hanclNcfSeq_mem_two_three (s : ℝ) (n : ℕ) :
    hanclNcfSeq s n = 2 ∨ hanclNcfSeq s n = 3 := by
  dsimp only [hanclNcfSeq, rcfToNcfSeq]
  split_ifs
  · rw [hanclRcfSeq_odd]
    exact Or.inr rfl
  · exact Or.inl rfl

/-- For every `s : ℝ`, `hanclNcfSeq s` is an infinite NCF (`IsNCF (fun _ ↦ -1) (hanclNcfSeq s)`).
-/
theorem isNCF_hanclNcfSeq (s : ℝ) : IsNCF (fun _ ↦ -1) (hanclNcfSeq s) :=
  isNCF_rcfToNcfSeq (one_le_hanclRcfSeq s)

/-- Applying `ncfToRcfSeq` to `hanclNcfSeq s` recovers `hanclRcfSeq s`. -/
theorem ncfToRcfSeq_hanclNcfSeq (s : ℝ) (m : ℕ) :
    ncfToRcfSeq (hanclNcfSeq s) (isNCF_hanclNcfSeq s).inf_three m = hanclRcfSeq s m :=
  ncfToRcfSeq_rcfToNcfSeq (one_le_hanclRcfSeq s) m

/-- Value identification
`srcfVal 0 (fun _ ↦ -1) (hanclNcfSeq s) = Real.ofContFract (-1) (hanclRcfSeq s)`. -/
theorem srcfVal_hanclNcfSeq (s : ℝ) :
    srcfVal 0 (fun _ ↦ -1) (hanclNcfSeq s) = Real.ofContFract (-1) (hanclRcfSeq s) := by
  have hncf := isNCF_hanclNcfSeq s
  rw [srcfVal_ncf_eq_ofContFract 0 hncf.two_le hncf.inf_three]
  norm_num
  congr 1
  funext m
  exact ncfToRcfSeq_hanclNcfSeq s m

/-- **Hančl–Duverney–Shiokawa exponent formula** `(\ref{mualpha})`–`(\ref{Rec})`:
for every `s ≥ 2`,
`TauCeti.irrationalityExponent (srcfVal 0 (fun _ ↦ -1) (hanclNcfSeq s)) = ENNReal.ofReal s`. -/
theorem irrationalityExponent_hancl_eq {s : ℝ} (hs : 2 ≤ s) :
    TauCeti.irrationalityExponent (srcfVal 0 (fun _ ↦ -1) (hanclNcfSeq s)) =
      ENNReal.ofReal s := by
  let a := hanclRcfSeq s
  let Q := Real.contDen a
  have ha : ∀ m : ℕ, 1 ≤ a m := one_le_hanclRcfSeq s
  rw [srcfVal_hanclNcfSeq s, Real.irrationalityExponent_ofContFract (-1) ha]
  let f : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (Real.log (a m : ℝ) / Real.log (Q m : ℝ))
  have hs_split : ENNReal.ofReal s = 2 + ENNReal.ofReal (s - 2) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_add (by norm_num) (sub_nonneg.mpr hs)]
    congr 1
    ring
  rw [hs_split]
  congr 1
  have hQ_two_le : ∀ k ≥ 1, 2 ≤ Q (2 * k) := fun k hk ↦ by
    have hpow := Real.two_pow_div_two_le_contDen ha (2 * k)
    rw [show 2 * k / 2 = k by omega] at hpow
    have h2 : 2 ≤ 2 ^ k := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
    exact h2.trans hpow
  have hlogQ_pos : ∀ k ≥ 1, 0 < Real.log (Q (2 * k) : ℝ) := fun k hk ↦
    Real.log_pos (by exact_mod_cast (by have := hQ_two_le k hk; omega : 1 < Q (2 * k)))
  have hle_all : ∀ m : ℕ, f m ≤ ENNReal.ofReal (s - 2) := by
    intro m
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
      · simp [f, Q]
      · have hqpos : (0 : ℝ) < (Q (2 * k) : ℝ) := Nat.cast_pos.mpr (Real.contDen_pos ha (2 * k))
        have hlogq : 0 < Real.log (Q (2 * k) : ℝ) := hlogQ_pos k hk
        have hapos : (0 : ℝ) < (a (2 * k) : ℝ) := Nat.cast_pos.mpr (ha (2 * k))
        have hale : (a (2 * k) : ℝ) ≤ (Q (2 * k) : ℝ) ^ (s - 2) := by
          dsimp only [a]
          rw [hanclRcfSeq_even_of_two_le hs k]
          exact Nat.floor_le (by positivity)
        have hlog_le : Real.log (a (2 * k) : ℝ) ≤ (s - 2) * Real.log (Q (2 * k) : ℝ) := by
          calc Real.log (a (2 * k) : ℝ)
              ≤ Real.log ((Q (2 * k) : ℝ) ^ (s - 2)) := Real.log_le_log hapos hale
            _ = (s - 2) * Real.log (Q (2 * k) : ℝ) := Real.log_rpow hqpos (s - 2)
        have hdiv_le : Real.log (a (2 * k) : ℝ) / Real.log (Q (2 * k) : ℝ) ≤ s - 2 :=
          (div_le_iff₀ hlogq).mpr hlog_le
        exact ENNReal.ofReal_le_ofReal hdiv_le
    · dsimp only [f, a]
      rw [hanclRcfSeq_odd]
      simp
  have hupper : limsup f atTop ≤ ENNReal.ofReal (s - 2) :=
    Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hle_all)
  have hlower : ENNReal.ofReal (s - 2) ≤ limsup f atTop := by
    rcases eq_or_lt_of_le hs with rfl | hs2
    · simp
    · let g : ℕ → ℝ := fun k ↦ (s - 2) - Real.log 2 / Real.log (Q (2 * k) : ℝ)
      have hgf : ∀ k ≥ 1, ENNReal.ofReal (g k) ≤ f (2 * k) := by
        intro k hk
        have hqpos : (0 : ℝ) < (Q (2 * k) : ℝ) := Nat.cast_pos.mpr (Real.contDen_pos ha (2 * k))
        have hlogq : 0 < Real.log (Q (2 * k) : ℝ) := hlogQ_pos k hk
        have ha1 : (1 : ℝ) ≤ (a (2 * k) : ℝ) := by exact_mod_cast ha (2 * k)
        have hapos : (0 : ℝ) < (a (2 * k) : ℝ) := by linarith
        have hlt_floor : (Q (2 * k) : ℝ) ^ (s - 2) < (a (2 * k) : ℝ) + 1 := by
          dsimp only [a]
          rw [hanclRcfSeq_even_of_two_le hs k]
          exact Nat.lt_floor_add_one _
        have hhalf_lt : ((Q (2 * k) : ℝ) ^ (s - 2)) / 2 < (a (2 * k) : ℝ) := by linarith
        have hlog_lt :
            (s - 2) * Real.log (Q (2 * k) : ℝ) - Real.log 2 < Real.log (a (2 * k) : ℝ) := by
          have h1 := Real.log_lt_log (by positivity) hhalf_lt
          rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hqpos (s - 2)] at h1
          exact h1
        have hdiv_lt : g k < Real.log (a (2 * k) : ℝ) / Real.log (Q (2 * k) : ℝ) := by
          dsimp only [g]
          rw [lt_div_iff₀ hlogq, sub_mul, div_mul_cancel₀ _ hlogq.ne']
          exact hlog_lt
        exact ENNReal.ofReal_le_ofReal hdiv_lt.le
      have hQ_tend : Tendsto (fun k : ℕ ↦ (Q (2 * k) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          ((Real.tendsto_contDen ha).comp
            (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩))
      have hlog_tend : Tendsto (fun k : ℕ ↦ Real.log (Q (2 * k) : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp hQ_tend
      have hg_tend :
          Tendsto (fun k : ℕ ↦ ENNReal.ofReal (g k)) atTop (𝓝 (ENNReal.ofReal (s - 2))) :=
        ENNReal.tendsto_ofReal <| by
          simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_tend)
      refine le_of_forall_lt fun y hy ↦ ?_
      obtain ⟨z, hyz, hz⟩ := exists_between hy
      refine lt_of_lt_of_le hyz (le_limsup_of_frequently_le ?_ ?_)
      · have hev : ∀ᶠ k in atTop, z < ENNReal.ofReal (g k) :=
          hg_tend.eventually (Ioi_mem_nhds hz)
        rw [eventually_atTop] at hev
        obtain ⟨K, hK⟩ := hev
        rw [frequently_atTop]
        intro N
        let k := max 1 (max K N)
        refine ⟨2 * k, by omega, ?_⟩
        exact (hK k (by omega)).le.trans (hgf k (by omega))
      · isBoundedDefault
  exact le_antisymm hupper hlower

/-- Counterexample showing `(\ref{Form})` fails for `{2, 3}`-valued NCFs (`main.tex:647-666`):
for every `s > 2`, `b := hanclNcfSeq s` is an infinite NCF with `b n ∈ {2, 3}` for which both
expressions in `(\ref{Form})` evaluate to `2`, whereas `μ(α) = ENNReal.ofReal s > 2`. -/
theorem hanclNcfSeq_counterexample_form {s : ℝ} (hs : 2 < s) :
    let b := hanclNcfSeq s
    let q := srcfDen (fun _ ↦ -1) b
    IsNCF (fun _ ↦ -1) b ∧
      (∀ n : ℕ, b n = 2 ∨ b n = 3) ∧
      (1 + limsup (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (q (n + 1) : ℝ) / Real.log (q n : ℝ))) atTop = 2) ∧
      (2 + limsup (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (b n : ℝ) / Real.log (q n : ℝ))) atTop = 2) ∧
      2 < TauCeti.irrationalityExponent (srcfVal 0 (fun _ ↦ -1) b) := by
  intro b q
  have hncf : IsNCF (fun _ ↦ -1) b := isNCF_hanclNcfSeq s
  have hbase : IsSRCFBase (fun _ ↦ -1) b := hncf.isSRCF.base
  have hb23 : ∀ n : ℕ, b n = 2 ∨ b n = 3 := hanclNcfSeq_mem_two_three s
  have hq_tend : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop atTop :=
    tendsto_intCast_atTop_atTop.comp (tendsto_srcfDen_atTop hbase)
  have hlogq_tend : Tendsto (fun n : ℕ ↦ Real.log (q n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hq_tend
  have hq2_ge : 3 ≤ q 2 := by
    have hq0 : q 0 = 1 := srcfDen_zero _ _
    have hq1 : q 1 = (b 0 : ℤ) := srcfDen_one _ _
    have hb0 : 2 ≤ b 0 := hncf.two_le 0
    have hb1 : 2 ≤ b 1 := hncf.two_le 1
    have hq2 : q 2 = (b 1 : ℤ) * (b 0 : ℤ) - 1 := by
      dsimp only [q]
      rw [srcfDen_add_two, srcfDen_one, srcfDen_zero]
      ring
    nlinarith
  have hq_mono : ∀ n : ℕ, q n < q (n + 1) :=
    fun n ↦ srcfDen_lt_succ_of_two_le hbase n (hncf.two_le n)
  have hq_ge3 : ∀ n ≥ 2, 3 ≤ q n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hq2_ge
    | succ m _ ih => exact ih.trans (hq_mono m).le
  have hq_upper : ∀ n : ℕ, q (n + 1) ≤ 3 * q n := by
    intro n
    have hb3 : (b n : ℤ) ≤ 3 := by
      rcases hb23 n with h | h <;> simp [h]
    cases n with
    | zero =>
      dsimp only [q]
      rw [srcfDen_one, srcfDen_zero]
      linarith
    | succ m =>
      have hqm : 0 < q m := srcfDen_pos hbase m
      have hqm1 : 0 < q (m + 1) := srcfDen_pos hbase (m + 1)
      have hrec : q (m + 2) = (b (m + 1) : ℤ) * q (m + 1) - q m := by
        dsimp only [q]
        rw [srcfDen_add_two]
        ring
      have hb3' : (b (m + 1) : ℤ) ≤ 3 := by
        rcases hb23 (m + 1) with h | h <;> simp [h]
      nlinarith
  have hlim1 :
      limsup (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (q (n + 1) : ℝ) / Real.log (q n : ℝ))) atTop = 1 := by
    have ht : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (q (n + 1) : ℝ) / Real.log (q n : ℝ))) atTop (𝓝 1) := by
      have hlo : ∀ᶠ n in atTop, (1 : ℝ) ≤ Real.log (q (n + 1) : ℝ) / Real.log (q n : ℝ) := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hqn_pos : (0 : ℝ) < (q n : ℝ) := Int.cast_pos.mpr (srcfDen_pos hbase n)
        have hlog_pos : 0 < Real.log (q n : ℝ) :=
          Real.log_pos (by exact_mod_cast (by have := hq_ge3 n hn; omega : (1 : ℤ) < q n))
        exact (le_div_iff₀ hlog_pos).mpr <| by
          rw [one_mul]
          exact Real.log_le_log hqn_pos (by exact_mod_cast (hq_mono n).le)
      have hhi : ∀ᶠ n in atTop,
          Real.log (q (n + 1) : ℝ) / Real.log (q n : ℝ) ≤ 1 + Real.log 3 / Real.log (q n : ℝ) := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hqn_pos : (0 : ℝ) < (q n : ℝ) := Int.cast_pos.mpr (srcfDen_pos hbase n)
        have hqn1_pos : (0 : ℝ) < (q (n + 1) : ℝ) := Int.cast_pos.mpr (srcfDen_pos hbase (n + 1))
        have hlog_pos : 0 < Real.log (q n : ℝ) :=
          Real.log_pos (by exact_mod_cast (by have := hq_ge3 n hn; omega : (1 : ℤ) < q n))
        have hlog_le : Real.log (q (n + 1) : ℝ) ≤ Real.log (q n : ℝ) + Real.log 3 := by
          calc Real.log (q (n + 1) : ℝ)
              ≤ Real.log (3 * (q n : ℝ)) :=
                Real.log_le_log hqn1_pos (by exact_mod_cast hq_upper n)
            _ = Real.log 3 + Real.log (q n : ℝ) := Real.log_mul (by norm_num) hqn_pos.ne'
            _ = Real.log (q n : ℝ) + Real.log 3 := add_comm _ _
        rw [div_le_iff₀ hlog_pos, add_mul, one_mul, div_mul_cancel₀ _ hlog_pos.ne']
        exact hlog_le
      have hhi_tend :
          Tendsto (fun n : ℕ ↦ 1 + Real.log 3 / Real.log (q n : ℝ)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlogq_tend)
      have hreal :
          Tendsto (fun n : ℕ ↦ Real.log (q (n + 1) : ℝ) / Real.log (q n : ℝ)) atTop (𝓝 1) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_tend hlo hhi
      simpa using ENNReal.tendsto_ofReal hreal
    exact ht.limsup_eq
  have hlim2 :
      limsup (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (b n : ℝ) / Real.log (q n : ℝ))) atTop = 0 := by
    have ht : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (b n : ℝ) / Real.log (q n : ℝ))) atTop (𝓝 0) := by
      have hlo : ∀ᶠ n in atTop, (0 : ℝ) ≤ Real.log (b n : ℝ) / Real.log (q n : ℝ) := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hb1 : (1 : ℝ) ≤ (b n : ℝ) :=
          Nat.one_le_cast.mpr (by have := hncf.two_le n; omega)
        have hlog_pos : 0 < Real.log (q n : ℝ) :=
          Real.log_pos (by exact_mod_cast (by have := hq_ge3 n hn; omega : (1 : ℤ) < q n))
        exact div_nonneg (Real.log_nonneg hb1) hlog_pos.le
      have hhi : ∀ᶠ n in atTop,
          Real.log (b n : ℝ) / Real.log (q n : ℝ) ≤ Real.log 3 / Real.log (q n : ℝ) := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hb_pos : (0 : ℝ) < (b n : ℝ) :=
          Nat.cast_pos.mpr (by have := hncf.two_le n; omega)
        have hb3 : (b n : ℝ) ≤ 3 := by
          rcases hb23 n with h | h <;> (rw [h]; norm_num)
        have hlog_pos : 0 < Real.log (q n : ℝ) :=
          Real.log_pos (by exact_mod_cast (by have := hq_ge3 n hn; omega : (1 : ℤ) < q n))
        exact div_le_div_of_nonneg_right (Real.log_le_log hb_pos hb3) hlog_pos.le
      have hhi_tend : Tendsto (fun n : ℕ ↦ Real.log 3 / Real.log (q n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlogq_tend
      have hreal :
          Tendsto (fun n : ℕ ↦ Real.log (b n : ℝ) / Real.log (q n : ℝ)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_tend hlo hhi
      simpa using ENNReal.tendsto_ofReal hreal
    exact ht.limsup_eq
  refine ⟨hncf, hb23, by rw [hlim1]; norm_num, by rw [hlim2, add_zero], ?_⟩
  rw [irrationalityExponent_hancl_eq hs.le]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hs

/-- **Theorem \ref{ThHancl}** (`main.tex:668-690`): for every `s ∈ {1} ∪ [2, +∞)`, there exists
a `{2, 3}`-valued negative continued fraction `b : ℕ → ℕ` (satisfying `IsNCF (fun _ ↦ -1) b` when
`2 ≤ s`, and `IsSRCFBase (fun _ ↦ -1) b` in all cases including the boundary `ω = -1` for `s = 1`)
with `TauCeti.irrationalityExponent (srcfVal 0 (fun _ ↦ -1) b) = ENNReal.ofReal s`. -/
theorem exists_ncf_two_three_irrationalityExponent_eq (s : ℝ) (hs : s = 1 ∨ 2 ≤ s) :
    ∃ b : ℕ → ℕ,
      (∀ n : ℕ, b n = 2 ∨ b n = 3) ∧
      (2 ≤ s → IsNCF (fun _ ↦ -1) b) ∧
      IsSRCFBase (fun _ ↦ -1) b ∧
      TauCeti.irrationalityExponent (srcfVal 0 (fun _ ↦ -1) b) = ENNReal.ofReal s := by
  rcases hs with rfl | hs2
  · refine ⟨fun _ ↦ 2, fun _ ↦ Or.inl rfl, fun h ↦ by norm_num at h, omegaCF_eq_one.1, ?_⟩
    have hval : srcfVal 0 (fun _ ↦ -1) (fun _ ↦ 2) = ((-1 : ℚ) : ℝ) := by
      have hω := omegaCF_eq_one.2.2.1
      push_cast
      linarith
    rw [hval, TauCeti.irrationalityExponent_ratCast (-1)]
    norm_num
  · refine ⟨hanclNcfSeq s, hanclNcfSeq_mem_two_three s, fun _ ↦ isNCF_hanclNcfSeq s,
      (isNCF_hanclNcfSeq s).isSRCF.base, irrationalityExponent_hancl_eq hs2⟩

/-- Liouville `{2, 3}`-valued NCF realization (`s = +∞` extension of `Theorem \ref{ThHancl}`):
there exists an infinite NCF `b : ℕ → ℕ` with `b n ∈ {2, 3}` and irrationality exponent `⊤`. -/
theorem exists_ncf_two_three_irrationalityExponent_eq_top :
    ∃ b : ℕ → ℕ,
      (∀ n : ℕ, b n = 2 ∨ b n = 3) ∧
      IsNCF (fun _ ↦ -1) b ∧
      TauCeti.irrationalityExponent (srcfVal 0 (fun _ ↦ -1) b) = ⊤ := by
  let step : (ℕ → ℕ) → ℕ → ℕ :=
    fun a j ↦ if j % 2 = 0 then max 1 ((Real.contDen a j) ^ j) else 1
  let c : ℕ → ℕ := fun m ↦ seqTrunc step (m + 1) m
  have hc_even : ∀ k : ℕ, c (2 * k) = max 1 ((Real.contDen c (2 * k)) ^ (2 * k)) := fun k ↦ by
    dsimp only [c]
    rw [seqTrunc_diag_eq step (2 * k)]
    dsimp only [step]
    split_ifs with h
    · rw [contDen_seqTrunc_eq step (2 * k)]
    · omega
  have hc_odd : ∀ k : ℕ, c (2 * k + 1) = 1 := fun k ↦ by
    dsimp only [c]
    rw [seqTrunc_diag_eq step (2 * k + 1)]
    dsimp only [step]
    split_ifs with h
    · omega
    · rfl
  have hc_pos : ∀ m : ℕ, 1 ≤ c m := fun m ↦ by
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [hc_even]; exact le_max_left 1 _
    · rw [hc_odd]
  let b := rcfToNcfSeq c
  have hb23 : ∀ n : ℕ, b n = 2 ∨ b n = 3 := fun n ↦ by
    dsimp only [b, rcfToNcfSeq]
    split_ifs
    · rw [hc_odd]; exact Or.inr rfl
    · exact Or.inl rfl
  have hncf : IsNCF (fun _ ↦ -1) b := isNCF_rcfToNcfSeq hc_pos
  have hval : srcfVal 0 (fun _ ↦ -1) b = Real.ofContFract (-1) c := by
    rw [srcfVal_ncf_eq_ofContFract 0 hncf.two_le hncf.inf_three]
    norm_num
    congr 1
    funext m
    exact ncfToRcfSeq_rcfToNcfSeq hc_pos m
  refine ⟨b, hb23, hncf, ?_⟩
  rw [hval, Real.irrationalityExponent_ofContFract (-1) hc_pos]
  let f : ℕ → ℝ≥0∞ := fun m ↦
    ENNReal.ofReal (Real.log (c m : ℝ) / Real.log (Real.contDen c m : ℝ))
  have hlim : limsup f atTop = ⊤ := by
    refine eq_top_iff.mpr (le_of_forall_lt fun y hy ↦ ?_)
    obtain ⟨z, hyz, hz⟩ := exists_between hy
    refine lt_of_lt_of_le hyz (le_limsup_of_frequently_le ?_ ?_)
    · have hz_ne : z ≠ ⊤ := ne_top_of_lt hz
      let M : ℕ := Nat.ceil z.toReal + 1
      rw [frequently_atTop]
      intro N
      let k := max 1 (max M N)
      refine ⟨2 * k, by omega, ?_⟩
      have hq2 : 2 ≤ Real.contDen c (2 * k) := by
        have hpow := Real.two_pow_div_two_le_contDen hc_pos (2 * k)
        rw [show 2 * k / 2 = k by omega] at hpow
        have h2 : 2 ≤ 2 ^ k := by
          simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ k)
        exact h2.trans hpow
      have hlogq : 0 < Real.log (Real.contDen c (2 * k) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < Real.contDen c (2 * k)))
      have hc_eq : c (2 * k) = (Real.contDen c (2 * k)) ^ (2 * k) := by
        rw [hc_even]
        exact max_eq_right (Nat.one_le_pow _ _ (Real.contDen_pos hc_pos (2 * k)))
      have hlog_eq :
          Real.log (c (2 * k) : ℝ) / Real.log (Real.contDen c (2 * k) : ℝ) = (2 * k : ℝ) := by
        rw [hc_eq, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hlogq.ne']
      have hz_le : z ≤ ENNReal.ofReal (2 * k : ℝ) := by
        calc z = ENNReal.ofReal z.toReal := (ENNReal.ofReal_toReal hz_ne).symm
          _ ≤ ENNReal.ofReal (M : ℝ) := ENNReal.ofReal_le_ofReal (by
              have := Nat.le_ceil z.toReal
              linarith [show (M : ℝ) = (Nat.ceil z.toReal : ℝ) + 1 by simp [M]])
          _ ≤ ENNReal.ofReal (2 * k : ℝ) := ENNReal.ofReal_le_ofReal (by
              exact_mod_cast (by omega : M ≤ 2 * k))
      rw [show f (2 * k) = ENNReal.ofReal (2 * k : ℝ) by dsimp only [f]; rw [hlog_eq]]
      exact hz_le
    · isBoundedDefault
  rw [hlim, add_top]

end Papers.arxiv_2202_10738
