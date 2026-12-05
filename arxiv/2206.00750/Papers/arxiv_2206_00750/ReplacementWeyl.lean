module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Angelo, "A hidden signal in
   Hofstadter's $H$ sequence", arXiv:2206.00750 (v1), https://arxiv.org/abs/2206.00750. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Papers.arxiv_2206_00750.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Weyl Sums and Equidistribution for Base-Replacement Sequences

This module formalizes Section 4 (*"Writing in one base and reading as another"*) of Rodrigo
Angelo's *"A hidden signal in Hofstadter's $H$ sequence"* (`arXiv:2206.00750v1`):

## Main declarations

- `Papers.arxiv_2206_00750.strictBaseIdx`: the unique index $k$ with $a_k < n \le a_{k+1}$ for
  $n \ge 2$, together with `strictBaseIdx_spec` and `replacementSeq_add_of_lt`.
- `Papers.arxiv_2206_00750.weylSum_replacementSeq_recurrence`: the exact Weyl-sum recurrence
  $W_n = \frac{n - a_k}{n} e(\alpha b_k) W_{n - a_k} + \frac{a_k}{n} W_{a_k}$ for $n \ge 2$.
- `Papers.arxiv_2206_00750.tendsto_of_exact_base_recurrence`: Lemma 4.2, establishing convergence
  of any complex sequence satisfying the unperturbed convex base recurrence for large $n$.
- `tendsto_weylSum_replacementSeq_of_summable`: Theorem 4.1, proving convergence of Weyl sums
  when $\sum_i \|\alpha b_i\| < \infty$.
- `tendsto_weylSum_replacementSeq_zero_of_not_tendsto`: Theorem 4.2, proving convergence of Weyl
  sums to $0$ when $\|\beta b_i\| \not\to 0$.
- `Papers.arxiv_2206_00750.tendsto_probabilityMeasure_of_forall_fourier_tendsto` and
  `tendsto_haarAddCircle_of_forall_fourier_tendsto_zero`: Theorem 4.3, Weyl's weak-convergence
  criterion on `UnitAddCircle`.

## Source correspondence

Corresponds to `hofstadter_h.ver4.tex`, Section 4 (lines 431–650).
-/

@[expose] public section
open scoped ENNReal
open Filter MeasureTheory Set Topology
namespace Papers.arxiv_2206_00750
/-! ### Strict-Less-Than Base Index and Greedy Decomposition -/
/-- For a strictly increasing sequence $a : \mathbb{N} \to \mathbb{N}$ with $a_0 = 1$ and $n \ge 2$,
`strictBaseIdx a n` is the unique index $k \in \mathbb{N}$ such that $a(k) < n \le a(k + 1)$,
defined as `greatestBaseIdx a (n - 1)`. -/
noncomputable def strictBaseIdx (a : ℕ → ℕ) (n : ℕ) : ℕ := greatestBaseIdx a (n - 1)
/-- Definitional formula for `strictBaseIdx`. -/
lemma strictBaseIdx_def (a : ℕ → ℕ) (n : ℕ) : strictBaseIdx a n = greatestBaseIdx a (n - 1) := rfl
/-- When `StrictMono a`, `a 0 = 1`, and `2 ≤ n`, `strictBaseIdx a n` satisfies
$a(\text{strictBaseIdx } a\ n) < n \le a(\text{strictBaseIdx } a\ n + 1)$. -/
theorem strictBaseIdx_spec {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1) {n : ℕ} (hn : 2 ≤ n) :
    a (strictBaseIdx a n) < n ∧ n ≤ a (strictBaseIdx a n + 1) := by
  have hn1 : 1 ≤ n - 1 := by omega
  have hle := apply_greatestBaseIdx_le ha ha0 hn1
  have hlt := lt_apply_greatestBaseIdx_succ ha (n - 1)
  dsimp [strictBaseIdx]; omega
/-- Characterization of `strictBaseIdx a n = k` for `2 ≤ n`. -/
theorem strictBaseIdx_eq_iff {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1)
    {n k : ℕ} (hn : 2 ≤ n) : strictBaseIdx a n = k ↔ a k < n ∧ n ≤ a (k + 1) := by
  have hn1 : 1 ≤ n - 1 := by omega
  dsimp [strictBaseIdx]; rw [greatestBaseIdx_eq_iff ha ha0 hn1]; omega
/-- At $n = a(k + 1)$, the largest sequence element strictly below $n$ has index $k$. -/
lemma strictBaseIdx_apply_succ {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1) (k : ℕ) :
    strictBaseIdx a (a (k + 1)) = k := by
  have hlt0 : a 0 < a (k + 1) := ha (Nat.zero_lt_succ k)
  rw [strictBaseIdx_eq_iff ha ha0 (by omega)]; exact ⟨ha (Nat.lt_succ_self k), le_rfl⟩
/-- For $2 \le n$, $k = \text{strictBaseIdx } a\ n$, and $m < n - a(k)$, we have
$a(k) \le a(k) + m < a(k + 1)$, so $\text{greatestBaseIdx } a\ (a(k) + m) = k$ and
$A(a(k) + m) = b(k) + A(m)$. -/
theorem replacementSeq_add_of_lt {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1)
    (b : ℕ → ℤ) {n m : ℕ} (hn : 2 ≤ n) (hm : m < n - a (strictBaseIdx a n)) :
    a (strictBaseIdx a n) ≤ a (strictBaseIdx a n) + m ∧
      a (strictBaseIdx a n) + m < a (strictBaseIdx a n + 1) ∧
      greatestBaseIdx a (a (strictBaseIdx a n) + m) = strictBaseIdx a n ∧
      replacementSeq a b (a (strictBaseIdx a n) + m) =
        b (strictBaseIdx a n) + replacementSeq a b m := by
  obtain ⟨hk_lt, hk_le⟩ := strictBaseIdx_spec ha ha0 hn; set k := strictBaseIdx a n
  have h1 : a k ≤ a k + m := Nat.le_add_right _ _; have h2 : a k + m < a (k + 1) := by omega
  have hpos : 1 ≤ a k + m := by have : 1 ≤ a k := ha0 ▸ ha.monotone (Nat.zero_le k); omega
  have hidx : greatestBaseIdx a (a k + m) = k := (greatestBaseIdx_eq_iff ha ha0 hpos).mpr ⟨h1, h2⟩
  refine ⟨h1, h2, hidx, ?_⟩; rw [replacementSeq_of_pos ha ha0 b hpos, hidx, Nat.add_sub_cancel_left]
/-! ### Exact Weyl-Sum Recurrence -/
private lemma fourier_one_add_real (x y : ℝ) :
    fourier 1 ((x + y : ℝ) : UnitAddCircle) =
      fourier 1 (x : UnitAddCircle) * fourier 1 (y : UnitAddCircle) := by
  simp only [fourier_coe_apply, Int.cast_one, Complex.ofReal_one, mul_one, div_one]
  rw [← Complex.exp_add]; congr 1; push_cast; ring
/-- Exact Weyl-sum recurrence (Section 4): for `StrictMono a`, `a 0 = 1`, `b : ℕ → ℤ`, `α : ℝ`,
and `2 ≤ n`, with $k = \text{strictBaseIdx } a\ n$,
$$W_n = \frac{n - a_k}{n} e(\alpha b_k) W_{n - a_k} + \frac{a_k}{n} W_{a_k}.$$ -/
theorem weylSum_replacementSeq_recurrence {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1)
    (b : ℕ → ℤ) (α : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    weylSum (fun j ↦ α * (replacementSeq a b j : ℝ)) n =
      (((n - a (strictBaseIdx a n) : ℕ) : ℂ) / (n : ℂ)) *
        fourier 1 ((α * (b (strictBaseIdx a n) : ℝ) : ℝ) : UnitAddCircle) *
        weylSum (fun j ↦ α * (replacementSeq a b j : ℝ)) (n - a (strictBaseIdx a n)) +
      (((a (strictBaseIdx a n) : ℕ) : ℂ) / (n : ℂ)) *
        weylSum (fun j ↦ α * (replacementSeq a b j : ℝ)) (a (strictBaseIdx a n)) := by
  obtain ⟨hk_lt, _⟩ := strictBaseIdx_spec ha ha0 hn; set k := strictBaseIdx a n
  have hak_pos : 1 ≤ a k := ha0 ▸ ha.monotone (Nat.zero_le k)
  have hn0 : n ≠ 0 := by omega
  have hdiff0 : n - a k ≠ 0 := by omega
  have hak0 : a k ≠ 0 := by omega
  rw [weylSum_of_ne_zero _ hn0, weylSum_of_ne_zero _ hdiff0, weylSum_of_ne_zero _ hak0]
  have hsplit :
      ∑ j ∈ Finset.range n, fourier 1 ((α * (replacementSeq a b j : ℝ) : ℝ) : UnitAddCircle) =
        (∑ j ∈ Finset.range (a k),
          fourier 1 ((α * (replacementSeq a b j : ℝ) : ℝ) : UnitAddCircle)) +
        fourier 1 ((α * (b k : ℝ) : ℝ) : UnitAddCircle) *
          ∑ m ∈ Finset.range (n - a k),
            fourier 1 ((α * (replacementSeq a b m : ℝ) : ℝ) : UnitAddCircle) := by
    have hnsplit : n = a k + (n - a k) := (Nat.add_sub_of_le hk_lt.le).symm
    conv_lhs => rw [hnsplit, Finset.sum_range_add]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨_, _, _, hrep⟩ := replacementSeq_add_of_lt ha ha0 b hn (Finset.mem_range.mp hm)
    rw [hrep]; push_cast; rw [mul_add, fourier_one_add_real]
  rw [hsplit]; have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hdiffC : ((n - a k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdiff0
  have hakC : ((a k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hak0; field_simp [hnC, hdiffC, hakC]; ring
/-! ### Mild-Signature Growth and Cutoff Greedy Unraveling -/
private lemma ev_all_nat {p : ℕ → Prop} (h : ∀ k, p k) : ∀ᶠ k in (atTop : Filter ℕ), p k :=
  Eventually.of_forall h
private lemma isCoboundedUnder_le_of_ge {g : ℕ → ℝ} {c : ℝ} (h : ∀ k, c ≤ g k) :
    IsCoboundedUnder (· ≤ ·) atTop g :=
  ⟨c, fun _ hb ↦ by rcases eventually_atTop.mp hb with ⟨k, hk⟩; exact le_trans (h k) (hk k le_rfl)⟩
private lemma isCoboundedUnder_ge_of_le {g : ℕ → ℝ} {c : ℝ} (h : ∀ k, g k ≤ c) :
    IsCoboundedUnder (· ≥ ·) atTop g :=
  ⟨c, fun _ hb ↦ by rcases eventually_atTop.mp hb with ⟨k, hk⟩; exact le_trans (hk k le_rfl) (h k)⟩
private lemma le_limsup_of_forall_ge {g : ℕ → ℝ} {c : ℝ} (hB : ∃ B, ∀ k, g k ≤ B)
    (hc : ∀ k, c ≤ g k) : c ≤ limsup g atTop :=
  le_csInf ⟨hB.choose, ev_all_nat hB.choose_spec⟩ fun _ hb ↦ by
    rcases eventually_atTop.mp hb with ⟨k, hk⟩; exact le_trans (hc k) (hk k le_rfl)
private lemma apply_pos_of_strictMono {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1) (k : ℕ) :
    1 ≤ a k := ha0 ▸ ha.monotone (Nat.zero_le k)
private lemma rpow_mul_le_apply_add {a : ℕ → ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ n, r * (a n : ℝ) < (a (n + 1) : ℝ)) (k m : ℕ) :
    r ^ m * (a k : ℝ) ≤ (a (k + m) : ℝ) := by
  induction m with | zero => simp | succ m ih =>
    calc r ^ (m + 1) * (a k : ℝ) = r * (r ^ m * (a k : ℝ)) := by ring
      _ ≤ r * (a (k + m) : ℝ) := mul_le_mul_of_nonneg_left ih hr0
      _ ≤ (a (k + m + 1) : ℝ) := (hr (k + m)).le
      _ = (a (k + (m + 1)) : ℝ) := by ring_nf
private lemma tendsto_apply_atTop_of_mild {a : ℕ → ℕ} (ha : IsMildSignature a) :
    Tendsto a atTop atTop := by
  obtain ⟨r, _, hr1, _, hrs⟩ := ha.exists_growth_rates; rw [tendsto_atTop_atTop]; intro B
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hr1)) (B : ℝ)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h2 := rpow_mul_le_apply_add (by linarith) (fun m ↦ (hrs m).1) 0 n
  rw [ha.zero_eq_one, Nat.cast_one, mul_one, zero_add] at h2
  exact Nat.cast_le.mp (le_trans (hN n hn) h2)

private lemma diff_gt_of_r_bound {a : ℕ → ℕ} (ha : StrictMono a) {r X : ℝ} (hr1 : 1 < r)
    (hr : ∀ n, r * (a n : ℝ) < (a (n + 1) : ℝ)) {j : ℕ} (haj : X / (r - 1) + 1 < (a j : ℝ)) :
    X < ((a (j + 1) - a j : ℕ) : ℝ) := by
  have hr_sub : 0 < r - 1 := by linarith
  have : X < (r - 1) * (a j : ℝ) := by
    rw [div_add_one hr_sub.ne', div_lt_iff₀ hr_sub] at haj; nlinarith
  rw [Nat.cast_sub (ha (Nat.lt_succ_self j)).le]; linarith [hr j]

private lemma apply_le_of_mem_greedyBase {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1)
    (w j : ℕ) (hj : j ∈ greedyBase a w) : a j ≤ w := by
  induction w using Nat.strong_induction_on generalizing j with
  | ind w ih =>
    cases w with | zero => simp at hj | succ w' =>
      rw [greedyBase_of_pos ha ha0 (Nat.succ_pos w')] at hj; simp only [List.mem_cons] at hj
      rcases hj with rfl | hj
      · exact apply_greatestBaseIdx_le ha ha0 (Nat.succ_pos w')
      · exact le_trans (ih _ (Nat.sub_lt (Nat.succ_pos w')
          (apply_pos_of_strictMono ha ha0 _)) j hj) (Nat.sub_le _ _)

private lemma subrec_mul_le {n m k : ℕ} {f : ℕ → ℝ} (hn : 0 < n)
    (h : f n ≤ ((m : ℝ) / (n : ℝ)) * f m + ((k : ℝ) / (n : ℝ)) * f k) :
    (n : ℝ) * f n ≤ (m : ℝ) * f m + (k : ℝ) * f k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have := mul_le_mul_of_nonneg_left h hn_pos.le
  have : (n : ℝ) * (((m : ℝ) / (n : ℝ)) * f m + ((k : ℝ) / (n : ℝ)) * f k) =
      (m : ℝ) * f m + (k : ℝ) * f k := by field_simp [hn_pos.ne']
  linarith

private lemma list_sum_mul_le_of_forall_le {a : ℕ → ℕ} {f : ℕ → ℝ} {B : ℝ} {l : List ℕ}
    (hl : ∀ i ∈ l, f (a i) ≤ B) :
    (l.map (fun i ↦ (a i : ℝ) * f (a i))).sum ≤ (l.map (fun i ↦ (a i : ℝ))).sum * B := by
  induction l with | nil => simp | cons i tl ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    have := mul_le_mul_of_nonneg_left (hl i (List.mem_cons_self ..)) (Nat.cast_nonneg (a i))
    have := ih (fun j hj ↦ hl j (List.mem_cons_of_mem _ hj)); linarith

private lemma backward_step_of_subrec {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1)
    {f : ℕ → ℝ} {s A ε η : ℝ} (hs : ∀ n, (a (n + 1) : ℝ) < s * (a n : ℝ))
    (hε0 : 0 ≤ ε) (hεη : ε ≤ η) {j : ℕ}
    (hstep : f (a (j + 1)) ≤
      (((a (j + 1) - a (strictBaseIdx a (a (j + 1))) : ℕ) : ℝ) / (a (j + 1) : ℝ)) *
        f (a (j + 1) - a (strictBaseIdx a (a (j + 1)))) +
      (((a (strictBaseIdx a (a (j + 1))) : ℕ) : ℝ) / (a (j + 1) : ℝ)) *
        f (a (strictBaseIdx a (a (j + 1)))))
    (hdiff : f (a (j + 1) - a j) ≤ A + ε) (hsucc : A - η ≤ f (a (j + 1))) :
    A - (2 * s - 1) * η ≤ f (a j) := by
  rw [strictBaseIdx_apply_succ ha ha0 j] at hstep
  have hle_j : a j ≤ a (j + 1) := (ha (Nat.lt_succ_self j)).le
  have := subrec_mul_le (apply_pos_of_strictMono ha ha0 (j + 1)) hstep
  rw [Nat.cast_sub hle_j] at *
  have := mul_le_mul_of_nonneg_left (le_trans hdiff (by linarith : A + ε ≤ A + η))
    (show (0 : ℝ) ≤ (a (j + 1) : ℝ) - (a j : ℝ) by
      linarith [show (a j : ℝ) ≤ (a (j + 1) : ℝ) by exact_mod_cast hle_j])
  have := mul_le_mul_of_nonneg_left hsucc (Nat.cast_nonneg (a (j + 1)))
  have := mul_le_mul_of_nonneg_right (hs j).le (le_trans hε0 hεη)
  exact le_of_mul_le_mul_left (by nlinarith) (Nat.cast_pos.mpr (apply_pos_of_strictMono ha ha0 j))

private noncomputable def cutoffDecomp (a : ℕ → ℕ) (C n : ℕ) : List ℕ × ℕ :=
  if C ≤ n ∧ 0 < a (strictBaseIdx a n) ∧ a (strictBaseIdx a n) ≤ n then
    let sub := cutoffDecomp a C (n - a (strictBaseIdx a n))
    (strictBaseIdx a n :: sub.1, sub.2)
  else ([], n)
termination_by n
decreasing_by omega

private noncomputable abbrev cutoffIndices (a : ℕ → ℕ) (C n : ℕ) : List ℕ := (cutoffDecomp a C n).1
private noncomputable abbrev cutoffRem (a : ℕ → ℕ) (C n : ℕ) : ℕ := (cutoffDecomp a C n).2

private lemma cutoffDecomp_of_ge {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1)
    {C n : ℕ} (hC : 2 ≤ C) (hn : C ≤ n) :
    cutoffDecomp a C n = (strictBaseIdx a n :: cutoffIndices a C (n - a (strictBaseIdx a n)),
      cutoffRem a C (n - a (strictBaseIdx a n))) := by
  obtain ⟨hk_lt, _⟩ := strictBaseIdx_spec ha ha0 (le_trans hC hn)
  have hpos : 0 < a (strictBaseIdx a n) := apply_pos_of_strictMono ha ha0 _
  rw [cutoffDecomp]; simp [hn, hpos, hk_lt.le]

private lemma cutoffDecomp_of_lt {a : ℕ → ℕ} {C n : ℕ} (hn : n < C) :
    cutoffDecomp a C n = ([], n) := by rw [cutoffDecomp]; simp [not_le.mpr hn]

private lemma sum_cutoffIndices_add_rem {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1)
    {C : ℕ} (hC : 2 ≤ C) (n : ℕ) : ((cutoffIndices a C n).map a).sum + cutoffRem a C n = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : C ≤ n
    · obtain ⟨hk_lt, _⟩ := strictBaseIdx_spec ha ha0 (le_trans hC hn)
      have hak_pos := apply_pos_of_strictMono ha ha0 (strictBaseIdx a n)
      simp only [cutoffIndices, cutoffRem, cutoffDecomp_of_ge ha ha0 hC hn, List.map_cons,
        List.sum_cons, add_assoc]; rw [ih _ (by omega), Nat.add_sub_of_le hk_lt.le]
    · simp [cutoffIndices, cutoffRem, cutoffDecomp_of_lt (not_le.mp hn)]

private lemma cutoffRem_lt {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1)
    {C : ℕ} (hC : 2 ≤ C) (n : ℕ) : cutoffRem a C n < C := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : C ≤ n
    · obtain ⟨hk_lt, _⟩ := strictBaseIdx_spec ha ha0 (le_trans hC hn)
      have hak_pos := apply_pos_of_strictMono ha ha0 (strictBaseIdx a n)
      simp only [cutoffRem, cutoffDecomp_of_ge ha ha0 hC hn]; exact ih _ (by omega)
    · simp [cutoffRem, cutoffDecomp_of_lt (not_le.mp hn), not_le.mp hn]

private lemma cutoffIndices_mem_bounds {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1)
    {C : ℕ} (hC : 2 ≤ C) (n : ℕ) : ∀ i ∈ cutoffIndices a C n, C ≤ a (i + 1) ∧ a i < n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : C ≤ n
    · obtain ⟨hk_lt, hk_le⟩ := strictBaseIdx_spec ha ha0 (le_trans hC hn)
      have hak_pos := apply_pos_of_strictMono ha ha0 (strictBaseIdx a n)
      simp only [cutoffIndices, cutoffDecomp_of_ge ha ha0 hC hn, List.mem_cons]
      rintro i (rfl | hi)
      · exact ⟨le_trans hn hk_le, hk_lt⟩
      · obtain ⟨h1, h2⟩ := ih _ (by omega) i hi; exact ⟨h1, lt_of_lt_of_le h2 (Nat.sub_le _ _)⟩
    · simp [cutoffIndices, cutoffDecomp_of_lt (not_le.mp hn)]

private lemma count_mul_le_sum_map (a : ℕ → ℕ) (l : List ℕ) (i : ℕ) :
    l.count i * a i ≤ (l.map a).sum := by
  induction l with | nil => simp | cons _ _ ih =>
    simp only [List.count_cons, List.map_cons, List.sum_cons, beq_iff_eq]
    split_ifs <;> simp_all <;> linarith

private lemma count_cutoffIndices_le {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1)
    {s : ℝ} (hs : ∀ n, (a (n + 1) : ℝ) < s * (a n : ℝ)) {C : ℕ} (hC : 2 ≤ C) (n i : ℕ) :
    (cutoffIndices a C n).count i ≤ Nat.ceil s := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : C ≤ n
    · obtain ⟨hk_lt, _⟩ := strictBaseIdx_spec ha ha0 (le_trans hC hn)
      have hak_pos := apply_pos_of_strictMono ha ha0 (strictBaseIdx a n)
      by_cases hle : n ≤ a (i + 1)
      · have hcnt : ((cutoffIndices a C n).count i * a i : ℕ) ≤ a (i + 1) := le_trans
          (le_trans (count_mul_le_sum_map a _ i)
            (le_trans (Nat.le_add_right _ _)
              (le_of_eq (sum_cutoffIndices_add_rem ha ha0 hC n)))) hle
        have h1 : (((cutoffIndices a C n).count i * a i : ℕ) : ℝ) ≤ (a (i + 1) : ℝ) :=
          Nat.cast_le.mpr hcnt
        push_cast at h1; exact (Nat.cast_lt.mp (lt_of_lt_of_le (lt_of_mul_lt_mul_right
          (by linarith [hs i]) (Nat.cast_nonneg (a i))) (Nat.le_ceil s))).le
      · have hne : i ≠ strictBaseIdx a n := by rintro rfl; omega
        simp only [cutoffIndices, cutoffDecomp_of_ge ha ha0 hC hn, List.count_cons,
          beq_eq_false_iff_ne.mpr hne.symm]; exact ih _ (by omega)
    · simp [cutoffIndices, cutoffDecomp_of_lt (not_le.mp hn)]

private lemma sub_recurrence_cutoff_bound {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1)
    {f : ℕ → ℝ} {C : ℕ} (hC : 2 ≤ C)
    (hrec : ∀ n : ℕ, C ≤ n →
      f n ≤ (((n - a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) * f (n - a (strictBaseIdx a n)) +
        (((a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) * f (a (strictBaseIdx a n))) (n : ℕ) :
    (n : ℝ) * f n ≤ ((cutoffIndices a C n).map (fun i ↦ (a i : ℝ) * f (a i))).sum +
      (cutoffRem a C n : ℝ) * f (cutoffRem a C n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : C ≤ n
    · obtain ⟨hk_lt, _⟩ := strictBaseIdx_spec ha ha0 (le_trans hC hn)
      have hak_pos := apply_pos_of_strictMono ha ha0 (strictBaseIdx a n)
      have := subrec_mul_le (by omega) (hrec n hn)
      have := ih (n - a (strictBaseIdx a n)) (by omega)
      simp only [cutoffIndices, cutoffRem, cutoffDecomp_of_ge ha ha0 hC hn, List.map_cons,
        List.sum_cons]; linarith
    · simp [cutoffIndices, cutoffRem, cutoffDecomp_of_lt (not_le.mp hn)]

private lemma list_weighted_sum_le {a : ℕ → ℕ} {f : ℕ → ℝ} {M B : ℝ} {K : ℕ}
    (hM : ∀ n, |f n| ≤ M) (hBM : |B| ≤ M) (hK : ∀ i, K ≤ i → f (a i) ≤ B) (l : List ℕ) :
    (l.map (fun i ↦ (a i : ℝ) * f (a i))).sum ≤ ((l.map (fun i ↦ (a i : ℝ))).sum) * B +
      (2 * M) * ∑ i ∈ Finset.range K, ((l.count i : ℝ) * (a i : ℝ)) := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons, List.count_cons, beq_iff_eq]
    by_cases hx : K ≤ x
    · have := mul_le_mul_of_nonneg_left (hK x hx) (Nat.cast_nonneg (a x))
      have hcnt : ∑ i ∈ Finset.range K, (((tl.count i + if x = i then 1 else 0 : ℕ) : ℝ) *
          (a i : ℝ)) = ∑ i ∈ Finset.range K, ((tl.count i : ℝ) * (a i : ℝ)) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have := Finset.mem_range.mp hi; simp [show ¬x = i by omega]
      rw [hcnt]; linarith
    · push Not at hx; have := (abs_le.mp (hM (a x))).2; have := (abs_le.mp hBM).1
      have : (a x : ℝ) * f (a x) ≤ (a x : ℝ) * B + (2 * M) * (a x : ℝ) := by nlinarith
      have hcnt : ∑ i ∈ Finset.range K, (((tl.count i + if x = i then 1 else 0 : ℕ) : ℝ) *
          (a i : ℝ)) = (a x : ℝ) + ∑ i ∈ Finset.range K, ((tl.count i : ℝ) * (a i : ℝ)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hx),
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hx)]
        simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
        have herase : ∑ i ∈ (Finset.range K).erase x,
            (((tl.count i : ℝ) + ((if x = i then 1 else 0 : ℕ) : ℝ)) * (a i : ℝ)) =
            ∑ i ∈ (Finset.range K).erase x, ((tl.count i : ℝ) * (a i : ℝ)) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.ne_of_mem_erase hi).symm]
        rw [herase]; ring
      rw [hcnt]; linarith

private lemma eventually_le_limsup_add_of_sub_recurrence {a : ℕ → ℕ} (ha : IsMildSignature a)
    {f : ℕ → ℝ} {M : ℝ} (hM : ∀ n, |f n| ≤ M) {N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    (hrec : ∀ n : ℕ, N₀ ≤ n →
      f n ≤ (((n - a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) * f (n - a (strictBaseIdx a n)) +
        (((a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) * f (a (strictBaseIdx a n)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, f n ≤ limsup (fun k ↦ f (a k)) atTop + ε := by
  have ha0 := ha.zero_eq_one; have hmono := ha.strictMono
  obtain ⟨r, s, hr1, hs1, hrs⟩ := ha.exists_growth_rates
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  set A := limsup (fun k ↦ f (a k)) atTop
  have hAM : |A| ≤ M := abs_le.mpr
    ⟨le_limsup_of_forall_ge ⟨M, fun k ↦ (abs_le.mp (hM (a k))).2⟩
        fun k ↦ (abs_le.mp (hM (a k))).1,
      limsup_le_of_le (hf := isCoboundedUnder_le_of_ge fun k ↦ (abs_le.mp (hM (a k))).1)
        (ev_all_nat fun k ↦ (abs_le.mp (hM (a k))).2)⟩
  set B := min (A + ε / 2) M
  have hBM : |B| ≤ M :=
    abs_le.mpr ⟨le_min (by linarith [(abs_le.mp hAM).1]) (by linarith), min_le_right _ _⟩
  have hevK : ∀ᶠ k in atTop, f (a k) ≤ B := by
    dsimp [B]; by_cases htop : A + ε / 2 ≤ M
    · rw [min_eq_left htop]
      exact (eventually_lt_add_pos_of_limsup_le ⟨M, ev_all_nat fun k ↦ (abs_le.mp (hM (a k))).2⟩
        (le_rfl : A ≤ A) (half_pos hε)).mono fun _ h ↦ h.le
    · push Not at htop; rw [min_eq_right htop.le]; exact ev_all_nat fun k ↦ (abs_le.mp (hM (a k))).2
  obtain ⟨K, hK⟩ := eventually_atTop.mp hevK
  set E : ℝ := (2 * M) * ((Nat.ceil s : ℝ) * ∑ i ∈ Finset.range K, (a i : ℝ) + (N₀ : ℝ))
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * E / ε)
  refine eventually_atTop.mpr ⟨max N₀ (max 1 N₁), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcut := sub_recurrence_cutoff_bound hmono ha0 hN₀ hrec n
  have hlist := list_weighted_sum_le hM hBM hK (cutoffIndices a N₀ n)
  have hcnt_sum : ∑ i ∈ Finset.range K, (((cutoffIndices a N₀ n).count i : ℝ) * (a i : ℝ)) ≤
      (Nat.ceil s : ℝ) * ∑ i ∈ Finset.range K, (a i : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (count_cutoffIndices_le hmono ha0 (fun m ↦ (hrs m).2) hN₀ n i))
      (Nat.cast_nonneg _)
  have hrem_bound : (cutoffRem a N₀ n : ℝ) * f (cutoffRem a N₀ n) ≤
      (cutoffRem a N₀ n : ℝ) * B + (2 * M) * (N₀ : ℝ) := by
    have := (Nat.cast_le.mpr (cutoffRem_lt hmono ha0 hN₀ n).le : (cutoffRem a N₀ n : ℝ) ≤ N₀)
    have := (abs_le.mp (hM (cutoffRem a N₀ n))).2; have := (abs_le.mp hBM).1
    have : (0 : ℝ) ≤ (cutoffRem a N₀ n : ℝ) := Nat.cast_nonneg _; nlinarith
  have hpart : ((cutoffIndices a N₀ n).map (fun i ↦ (a i : ℝ))).sum +
      (cutoffRem a N₀ n : ℝ) = (n : ℝ) := by
    simpa [Function.comp_def] using
      congrArg (Nat.cast : ℕ → ℝ) (sum_cutoffIndices_add_rem hmono ha0 hN₀ n)
  have htotal : (n : ℝ) * f n ≤ (n : ℝ) * B + E := by
    have h1 : (n : ℝ) * f n ≤ (((cutoffIndices a N₀ n).map (fun i ↦ (a i : ℝ))).sum +
        (cutoffRem a N₀ n : ℝ)) * B +
        (2 * M) * ((Nat.ceil s : ℝ) * ∑ i ∈ Finset.range K, (a i : ℝ) + (N₀ : ℝ)) := by nlinarith
    rwa [hpart] at h1
  have hEn : E / (n : ℝ) ≤ ε / 2 := by
    have hn_gt : 2 * E / ε < (n : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (by omega))
    rw [div_le_iff₀ hn_pos]; rw [div_lt_iff₀ hε] at hn_gt; nlinarith
  have hdiv : f n ≤ B + E / (n : ℝ) := by
    refine le_of_mul_le_mul_left ?_ hn_pos
    have : (n : ℝ) * (B + E / (n : ℝ)) = (n : ℝ) * B + E := by field_simp [hn_pos.ne']
    linarith
  linarith [min_le_left (A + ε / 2) M]

private theorem tendsto_real_of_exact_base_recurrence {a : ℕ → ℕ} (ha : IsMildSignature a)
    {y : ℕ → ℝ} {M : ℝ} (hM : ∀ n, |y n| ≤ M) {N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    (hrec : ∀ n : ℕ, N₀ ≤ n →
      y n = (((n - a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) * y (n - a (strictBaseIdx a n)) +
        (((a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) * y (a (strictBaseIdx a n))) :
    ∃ L : ℝ, Tendsto y atTop (𝓝 L) := by
  have ha0 := ha.zero_eq_one; have hmono := ha.strictMono
  obtain ⟨r, s, hr1, hs1, hrs⟩ := ha.exists_growth_rates
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hrec_le : ∀ n : ℕ, N₀ ≤ n →
      y n ≤ (((n - a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) * y (n - a (strictBaseIdx a n)) +
        (((a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) * y (a (strictBaseIdx a n)) :=
    fun n hn ↦ (hrec n hn).le
  set A := limsup (fun k ↦ y (a k)) atTop
  have hcobdd_le := isCoboundedUnder_le_of_ge fun k ↦ (abs_le.mp (hM (a k))).1
  have hcobdd_ge := isCoboundedUnder_ge_of_le fun k ↦ (abs_le.mp (hM (a k))).2
  have hAM : |A| ≤ M := abs_le.mpr
    ⟨le_limsup_of_forall_ge ⟨M, fun k ↦ (abs_le.mp (hM (a k))).2⟩
        fun k ↦ (abs_le.mp (hM (a k))).1,
      limsup_le_of_le (hf := hcobdd_le) (ev_all_nat fun k ↦ (abs_le.mp (hM (a k))).2)⟩
  have hlim_subseq : Tendsto (fun k ↦ y (a k)) atTop (𝓝 A) := by
    refine tendsto_of_le_liminf_of_limsup_le
      (h' := ⟨-M, ev_all_nat fun k ↦ (abs_le.mp (hM (a k))).1⟩)
      (h := ⟨M, ev_all_nat fun k ↦ (abs_le.mp (hM (a k))).2⟩) ?_ le_rfl
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    suffices h_ev : ∀ᶠ m in atTop, A - δ ≤ y (a m) by
      linarith [le_liminf_of_le (hf := hcobdd_ge) h_ev]
    set q : ℝ := 1 / r
    have hq0 : 0 < q := one_div_pos.mpr (by linarith)
    have hq1 : q < 1 := (div_lt_one (by linarith)).mpr hr1
    set C_err : ℝ := 2 * (M + 1); have hC_err0 : 0 < C_err := by positivity
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp (tendsto_add_atTop_nat 1)))
      (δ * (1 - q) / (2 * C_err)) (by positivity)
    have hJ_bound : C_err * q ^ (J + 1) / (1 - q) < δ / 2 := by
      have h1 : q ^ (J + 1) < δ * (1 - q) / (2 * C_err) := by
        simpa [Function.comp_def, Real.dist_eq, abs_of_nonneg hq0.le] using hJ J le_rfl
      rw [div_lt_iff₀ (by linarith)]; rw [lt_div_iff₀ (by positivity)] at h1; nlinarith
    have h2s : 1 < 2 * s - 1 := by linarith
    have h2s_pow_pos : 0 < (2 * s - 1) ^ (J + 1) := pow_pos (by linarith) (J + 1)
    set ε : ℝ := δ / (4 * (2 * s - 1) ^ (J + 1)); have hε0 : 0 < ε := by positivity
    have hε_pow : (2 * s - 1) ^ (J + 1) * ε < δ / 2 := by
      have : (2 * s - 1) ^ (J + 1) * ε = δ / 4 := by dsimp [ε]; field_simp [h2s_pow_pos.ne']
      linarith
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (eventually_le_limsup_add_of_sub_recurrence ha hM hN₀ hrec_le hε0)
    obtain ⟨M_thresh, hM_thresh⟩ := exists_nat_gt (max (N₀ : ℝ) ((N₁ : ℝ) / (r - 1) + 1))
    obtain ⟨K₁, hK₁⟩ := (tendsto_atTop_atTop.mp (tendsto_apply_atTop_of_mild ha)) M_thresh
    obtain ⟨k, hk_ge, hk_val⟩ := frequently_atTop.mp
      (frequently_lt_of_lt_limsup hcobdd_le (by linarith : A - ε < A)) (K₁ + (J + 1))
    set K₀ : ℕ := k - J
    have haK₀_gt : max (N₀ : ℝ) ((N₁ : ℝ) / (r - 1) + 1) < (a K₀ : ℝ) :=
      lt_of_lt_of_le hM_thresh (Nat.cast_le.mpr (hK₁ K₀ (by omega)))
    have haK₀_N₀ : N₀ ≤ a K₀ := (Nat.cast_lt.mp (lt_of_le_of_lt (le_max_left _ _) haK₀_gt)).le
    have hback_iter : ∀ j ≤ J + 1, A - (2 * s - 1) ^ j * ε ≤ y (a (k - j)) := fun j hj ↦ by
      induction j with
      | zero => simpa using hk_val.le
      | succ j ih =>
        have hstep_ih := ih (by omega); rw [show k - j = (k - (j + 1)) + 1 by omega] at hstep_ih
        have hdiff_ge : N₁ ≤ a ((k - (j + 1)) + 1) - a (k - (j + 1)) :=
          (Nat.cast_lt.mp (diff_gt_of_r_bound hmono hr1 (fun m ↦ (hrs m).1)
            (lt_of_le_of_lt (le_max_right _ _)
              (lt_of_lt_of_le hM_thresh (Nat.cast_le.mpr (hK₁ _ (by omega))))))).le
        have hres := backward_step_of_subrec hmono ha0 (fun m ↦ (hrs m).2) hε0.le
          (le_mul_of_one_le_left hε0.le (one_le_pow₀ h2s.le))
          (hrec_le _ (le_trans haK₀_N₀ (hmono.monotone (by omega)))) (hN₁ _ hdiff_ge) hstep_ih
        rwa [show (2 * s - 1) ^ (j + 1) * ε = (2 * s - 1) * ((2 * s - 1) ^ j * ε) by ring]
    have hwin : ∀ i, k - (J + 1) ≤ i → i ≤ k → A - δ / 2 ≤ y (a i) := fun i hi0 hik ↦ by
      have hbi := hback_iter (k - i) (by omega); rw [show k - (k - i) = i by omega] at hbi
      have := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ h2s.le (show k - i ≤ J + 1 by omega)) hε0.le; linarith
    set err : ℕ → ℝ := fun t ↦ C_err * ∑ u ∈ Finset.range t, q ^ (J + 1 + u)
    have herr_lt : ∀ t, err t < δ / 2 := fun t ↦ by
      have hsum_eq : ∑ u ∈ Finset.range t, q ^ (J + 1 + u) =
          q ^ (J + 1) * ∑ u ∈ Finset.range t, q ^ u := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ pow_add q (J + 1) u
      have hgeom : ∑ u ∈ Finset.range t, q ^ u ≤ 1 / (1 - q) := by
        rw [le_div_iff₀ (show 0 < 1 - q by linarith)]
        have hgs := geom_sum_mul q t
        nlinarith [pow_nonneg hq0.le t]
      have h1 : err t ≤ C_err * q ^ (J + 1) / (1 - q) := by
        have h2 : ∑ u ∈ Finset.range t, q ^ (J + 1 + u) ≤ q ^ (J + 1) * (1 / (1 - q)) := by
          rw [hsum_eq]; exact mul_le_mul_of_nonneg_left hgeom (pow_nonneg hq0.le _)
        have h3 : C_err * ∑ u ∈ Finset.range t, q ^ (J + 1 + u) ≤
            C_err * (q ^ (J + 1) * (1 / (1 - q))) := mul_le_mul_of_nonneg_left h2 hC_err0.le
        have h4 : C_err * (q ^ (J + 1) * (1 / (1 - q))) = C_err * q ^ (J + 1) / (1 - q) := by ring
        exact le_trans h3 (le_of_eq h4)
      linarith
    have hC_ge2 : 2 ≤ a K₀ := le_trans hN₀ haK₀_N₀
    have hfwd : ∀ t : ℕ, A - δ / 2 - err t ≤ y (a (k + t)) := fun t ↦ by
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        cases t with
        | zero => simpa [err] using hwin k (by omega) le_rfl
        | succ t =>
          set n := a (k + t + 1)
          have hcut := sub_recurrence_cutoff_bound hmono ha0 hC_ge2 (f := fun m ↦ -y m)
            (fun m hm ↦ by simp [hrec m (le_trans haK₀_N₀ hm)]) n
          have hlist_lb := list_sum_mul_le_of_forall_le (a := a) (f := fun m ↦ -y m)
            (B := -(A - δ / 2 - err t)) (l := cutoffIndices a (a K₀) n) fun i hi ↦ neg_le_neg (by
              obtain ⟨hi_low, hi_high⟩ := cutoffIndices_mem_bounds hmono ha0 hC_ge2 n i hi
              have hi_ge : k - (J + 1) ≤ i := by have := hmono.le_iff_le.mp hi_low; omega
              have hi_le : i ≤ k + t := Nat.lt_succ_iff.mp (hmono.lt_iff_lt.mp hi_high)
              by_cases hik : i ≤ k
              · have herr_nn : 0 ≤ err t :=
                  mul_nonneg hC_err0.le (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0.le _)
                linarith [hwin i hi_ge hik, herr_nn]
              · push Not at hik; obtain ⟨u, rfl⟩ : ∃ u, i = k + u := ⟨i - k, by omega⟩
                have := mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg (f := fun m ↦ q ^ (J + 1 + m))
                    (Finset.range_mono (show u ≤ t by omega)) fun _ _ _ ↦ pow_nonneg hq0.le _)
                  hC_err0.le
                linarith [ih u (by omega)])
          set rem := cutoffRem a (a K₀) n
          have hrem_le : (rem : ℝ) ≤ q ^ (J + 1 + t) * (n : ℝ) := by
            have hpow_r := rpow_mul_le_apply_add (by linarith) (fun m ↦ (hrs m).1) K₀ (J + 1 + t)
            rw [show K₀ + (J + 1 + t) = k + t + 1 by omega] at hpow_r
            have hr_pow_pos : 0 < r ^ (J + 1 + t) := pow_pos (by linarith) (J + 1 + t)
            have hdiv := div_le_div_of_nonneg_right hpow_r hr_pow_pos.le
            rw [mul_div_cancel_left₀ _ hr_pow_pos.ne'] at hdiv
            have haK₀_le : (a K₀ : ℝ) ≤ q ^ (J + 1 + t) * (n : ℝ) := by
              simpa [q, one_div, inv_pow, div_eq_mul_inv, mul_comm] using hdiv
            exact le_trans (Nat.cast_le.mpr (cutoffRem_lt hmono ha0 hC_ge2 n).le) haK₀_le
          have hrem_lb : (rem : ℝ) * (-y rem) ≤
              (rem : ℝ) * (-(A - δ / 2 - err t)) + (n : ℝ) * (C_err * q ^ (J + 1 + t)) := by
            have := (abs_le.mp (hM rem)).1; have := (abs_le.mp hAM).2
            have herr_nn : 0 ≤ err t :=
              mul_nonneg hC_err0.le (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0.le _)
            have := mul_le_mul_of_nonneg_left
              (show (A - δ / 2 - err t) - C_err ≤ y rem by
                have : C_err = 2 * (M + 1) := rfl; linarith) (Nat.cast_nonneg rem)
            have := mul_le_mul_of_nonneg_right hrem_le hC_err0.le; nlinarith
          have hpart :
              ((cutoffIndices a (a K₀) n).map (fun i ↦ (a i : ℝ))).sum + (rem : ℝ) = (n : ℝ) := by
            simpa [Function.comp_def, rem] using
              congrArg (Nat.cast : ℕ → ℝ) (sum_cutoffIndices_add_rem hmono ha0 hC_ge2 n)
          rw [show k + (t + 1) = k + t + 1 by ring]
          refine le_of_mul_le_mul_left ?_
            (Nat.cast_pos.mpr (apply_pos_of_strictMono hmono ha0 (k + t + 1)))
          rw [show err (t + 1) = err t + C_err * q ^ (J + 1 + t) by
            dsimp [err]; rw [Finset.sum_range_succ]; ring]
          nlinarith [show (n : ℝ) * (A - δ / 2 - (err t + C_err * q ^ (J + 1 + t))) =
            (((cutoffIndices a (a K₀) n).map (fun i ↦ (a i : ℝ))).sum + (rem : ℝ)) *
              (A - δ / 2 - err t) - (n : ℝ) * (C_err * q ^ (J + 1 + t)) by rw [hpart]; ring]
    exact eventually_atTop.mpr ⟨k, fun m hm ↦ by
      rw [← Nat.add_sub_of_le hm]; linarith [hfwd (m - k), herr_lt (m - k)]⟩
  refine ⟨A, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (eventually_le_limsup_add_of_sub_recurrence ha hM hN₀ hrec_le (half_pos hε))
  have hlow := eventually_le_limsup_add_of_sub_recurrence ha (f := fun n ↦ -y n)
    (fun n ↦ by simpa [abs_neg] using hM n) hN₀
    (fun n hn ↦ by simp only [hrec n hn]; ring_nf; exact le_rfl) (half_pos hε)
  rw [(hlim_subseq.neg).limsup_eq, eventually_atTop] at hlow; obtain ⟨N₃, hN₃⟩ := hlow
  refine ⟨max N₂ N₃, fun n hn ↦ ?_⟩
  have := hN₂ n (le_trans (le_max_left _ _) hn); have := hN₃ n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Lemma 4.2**: If $a$ has mild signature and $y : \mathbb{N} \to \mathbb{C}$ satisfies the
exact convex base recurrence
$$y_n = \frac{n - a_k}{n} y_{n - a_k} + \frac{a_k}{n} y_{a_k}$$
(with $k = \mathrm{strictBaseIdx}(a, n)$) for all sufficiently large $n$, then $y_n$ converges as
$n \to \infty$. -/
theorem tendsto_of_exact_base_recurrence {a : ℕ → ℕ} (ha : IsMildSignature a)
    {y : ℕ → ℂ} {N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    (hrec : ∀ n : ℕ, N₀ ≤ n →
      y n = (((n - a (strictBaseIdx a n) : ℕ) : ℂ) / (n : ℂ)) * y (n - a (strictBaseIdx a n)) +
        (((a (strictBaseIdx a n) : ℕ) : ℂ) / (n : ℂ)) * y (a (strictBaseIdx a n))) :
    ∃ L : ℂ, Tendsto y atTop (𝓝 L) := by
  have ha0 := ha.zero_eq_one; have hmono := ha.strictMono; set M : ℝ := ∑ n ∈ Finset.range N₀, ‖y n‖
  have hM : ∀ n, ‖y n‖ ≤ M := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < N₀
      · exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hn)
      · push Not at hn; obtain ⟨hk_lt, _⟩ := strictBaseIdx_spec hmono ha0 (le_trans hN₀ hn)
        have hak_pos := apply_pos_of_strictMono hmono ha0 (strictBaseIdx a n)
        have hih1 := ih (n - a (strictBaseIdx a n)) (by omega)
        have hih2 := ih (a (strictBaseIdx a n)) hk_lt
        rw [hrec n hn]; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have htri : ‖(((n - a (strictBaseIdx a n) : ℕ) : ℂ) / (n : ℂ)) *
              y (n - a (strictBaseIdx a n)) +
            (((a (strictBaseIdx a n) : ℕ) : ℂ) / (n : ℂ)) * y (a (strictBaseIdx a n))‖ ≤
            (((n - a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) * M +
              (((a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) * M := by
          refine (norm_add_le _ _).trans ?_; simp only [norm_mul, norm_div, Complex.norm_natCast]
          gcongr
        have hsum : (((n - a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) * M +
            (((a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) * M = M := by
          rw [Nat.cast_sub hk_lt.le]; field_simp [hn_pos.ne']; ring
        linarith
  obtain ⟨L_re, hL_re⟩ := tendsto_real_of_exact_base_recurrence ha
    (fun n ↦ (Complex.abs_re_le_norm (y n)).trans (hM n)) hN₀
    (fun n hn ↦ by simpa [Complex.add_re, Complex.div_ofReal_re, Complex.mul_re]
      using congrArg Complex.re (hrec n hn))
  obtain ⟨L_im, hL_im⟩ := tendsto_real_of_exact_base_recurrence ha
    (fun n ↦ (Complex.abs_im_le_norm (y n)).trans (hM n)) hN₀
    (fun n hn ↦ by simpa [Complex.add_im, Complex.div_ofReal_im, Complex.mul_im]
      using congrArg Complex.im (hrec n hn))
  exact ⟨(L_re : ℂ) + (L_im : ℂ) * Complex.I, by
    simpa [Complex.re_add_im] using ((Complex.continuous_ofReal.tendsto L_re |>.comp hL_re).add
      ((Complex.continuous_ofReal.tendsto L_im |>.comp hL_im).mul_const Complex.I))⟩

/-! ### Theorem 4.1: Convergence for Summable `distToInt (α * b i)` -/

private noncomputable def driftBound (a : ℕ → ℕ) (w : ℕ → ℝ) (R n : ℕ) : ℝ :=
  if R < n ∧ 0 < a (strictBaseIdx a n) ∧ a (strictBaseIdx a n) < n then
    max (w (strictBaseIdx a n) + driftBound a w R (n - a (strictBaseIdx a n)))
      (driftBound a w R (a (strictBaseIdx a n)))
  else 0
termination_by n
decreasing_by all_goals omega

private lemma driftBound_of_le {a : ℕ → ℕ} {w : ℕ → ℝ} {R n : ℕ} (hn : n ≤ R) :
    driftBound a w R n = 0 := by rw [driftBound]; simp [not_lt.mpr hn]

private lemma driftBound_of_gt {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1)
    (w : ℕ → ℝ) {R n : ℕ} (hR : 2 ≤ R) (hn : R < n) :
    driftBound a w R n = max (w (strictBaseIdx a n) + driftBound a w R (n - a (strictBaseIdx a n)))
      (driftBound a w R (a (strictBaseIdx a n))) := by
  obtain ⟨hk_lt, _⟩ := strictBaseIdx_spec ha ha0 (show 2 ≤ n by omega)
  have hpos : 0 < a (strictBaseIdx a n) := apply_pos_of_strictMono ha ha0 _
  rw [driftBound]; simp [hn, hpos, hk_lt]

private noncomputable def dampedWeyl (a : ℕ → ℕ) (x : ℕ → ℂ) (R n : ℕ) : ℂ :=
  if R < n ∧ 0 < a (strictBaseIdx a n) ∧ a (strictBaseIdx a n) < n then
    (((n - a (strictBaseIdx a n) : ℕ) : ℂ) / (n : ℂ)) *
      dampedWeyl a x R (n - a (strictBaseIdx a n)) +
    (((a (strictBaseIdx a n) : ℕ) : ℂ) / (n : ℂ)) *
      dampedWeyl a x R (a (strictBaseIdx a n))
  else x n
termination_by n
decreasing_by all_goals omega

private lemma dampedWeyl_of_le {a : ℕ → ℕ} {x : ℕ → ℂ} {R n : ℕ} (hn : n ≤ R) :
    dampedWeyl a x R n = x n := by rw [dampedWeyl]; simp [not_lt.mpr hn]

private lemma dampedWeyl_of_gt {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1)
    (x : ℕ → ℂ) {R n : ℕ} (hR : 2 ≤ R) (hn : R < n) :
    dampedWeyl a x R n =
      (((n - a (strictBaseIdx a n) : ℕ) : ℂ) / (n : ℂ)) *
        dampedWeyl a x R (n - a (strictBaseIdx a n)) +
      (((a (strictBaseIdx a n) : ℕ) : ℂ) / (n : ℂ)) *
        dampedWeyl a x R (a (strictBaseIdx a n)) := by
  obtain ⟨hk_lt, _⟩ := strictBaseIdx_spec ha ha0 (show 2 ≤ n by omega)
  have hpos : 0 < a (strictBaseIdx a n) := apply_pos_of_strictMono ha ha0 _
  rw [dampedWeyl]; simp [hn, hpos, hk_lt]

private lemma driftBound_le_tail {a : ℕ → ℕ} (ha : IsMildSignature a)
    {w : ℕ → ℝ} (hw : ∀ k, 0 ≤ w k) (hw_sum : Summable w) {R : ℕ} (hR : 2 ≤ R) (n : ℕ) :
    driftBound a w R n ≤ (Nat.ceil (ha.exists_growth_rates.choose_spec.choose) : ℝ) *
      ∑' i, w (i + strictBaseIdx a (R + 1)) := by
  have ha0 := ha.zero_eq_one; have hmono := ha.strictMono
  set s : ℝ := ha.exists_growth_rates.choose_spec.choose
  have hs_spec := ha.exists_growth_rates.choose_spec.choose_spec
  have hrs_s : ∀ m, (a (m + 1) : ℝ) < s * (a m : ℝ) := fun m ↦ (hs_spec.2.2 m).2
  set C_s : ℝ := (Nat.ceil s : ℝ)
  have hCs_ge1 : 1 ≤ C_s := by
    dsimp [C_s]; exact_mod_cast Nat.one_le_ceil_iff.mpr (by linarith [hs_spec.2.1])
  set K := strictBaseIdx a (R + 1)
  have hK_spec : a K < R + 1 ∧ R + 1 ≤ a (K + 1) := strictBaseIdx_spec hmono ha0 (by omega)
  have hK_le : ∀ u, R < u → K ≤ strictBaseIdx a u := fun u hu ↦
    Nat.lt_succ_iff.mp (hmono.lt_iff_lt.mp
      (lt_of_lt_of_le hK_spec.1 (le_trans hu (strictBaseIdx_spec hmono ha0 (by omega)).2)))
  have hico_step : ∀ u p q : ℕ, K ≤ p → p < q → u ≤ a (p + 1) →
      C_s * ∑ i ∈ Finset.Ico K p, w i + ((u / a p : ℕ) : ℝ) * w p ≤
        C_s * ∑ i ∈ Finset.Ico K q, w i := by
    intro u p q hKp hpq hup
    have hpos_ap : (0 : ℝ) < (a p : ℝ) := Nat.cast_pos.mpr (apply_pos_of_strictMono hmono ha0 p)
    have hdiv_le : ((u / a p : ℕ) : ℝ) ≤ C_s := by
      have hmul : (((u / a p) * a p : ℕ) : ℝ) ≤ (a (p + 1) : ℝ) :=
        Nat.cast_le.mpr (le_trans (Nat.div_mul_le_self u (a p)) hup)
      push_cast at hmul
      exact le_trans (lt_of_mul_lt_mul_right (by linarith [hrs_s p]) hpos_ap.le).le (Nat.le_ceil s)
    have hsub : insert p (Finset.Ico K p) ⊆ Finset.Ico K q := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_Ico] at hx ⊢; rcases hx with rfl | ⟨_, _⟩ <;> omega
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ hw i)
    rw [Finset.sum_insert (by simp : p ∉ Finset.Ico K p)] at h1; nlinarith [hw p]
  have hind : ∀ m : ℕ, driftBound a w R m ≤
      if R < m then C_s * ∑ i ∈ Finset.Ico K (strictBaseIdx a m), w i +
        ((m / a (strictBaseIdx a m) : ℕ) : ℝ) * w (strictBaseIdx a m) else 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : R < m
      · simp only [hm, ↓reduceIte]
        obtain ⟨hk_lt, hk_le⟩ := strictBaseIdx_spec hmono ha0 (show 2 ≤ m by omega)
        set k := strictBaseIdx a m; have hak_pos : 0 < a k := apply_pos_of_strictMono hmono ha0 k
        have hdiv_ge1 : (1 : ℝ) ≤ ((m / a k : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_pos hk_lt.le hak_pos
        have hw_le_div : w k ≤ ((m / a k : ℕ) : ℝ) * w k := by nlinarith [hw k]
        rw [driftBound_of_gt hmono ha0 w hR hm]; refine max_le ?_ ?_
        · set m' := m - a k; have hih_l := ih m' (by omega)
          by_cases hm'R : R < m'
          · simp only [hm'R, ↓reduceIte] at hih_l
            obtain ⟨hk'_lt, hk'_le⟩ := strictBaseIdx_spec hmono ha0 (show 2 ≤ m' by omega)
            set k' := strictBaseIdx a m'
            have hk'_le_k : k' ≤ k := Nat.lt_succ_iff.mp
              (hmono.lt_iff_lt.mp (lt_of_lt_of_le hk'_lt (le_trans (Nat.sub_le m (a k)) hk_le)))
            by_cases heq : k' = k
            · have hcast_div : ((m / a k : ℕ) : ℝ) = ((m' / a k : ℕ) : ℝ) + 1 := by
                have := Nat.div_eq_sub_div hak_pos hk_lt.le; dsimp [m']
                exact_mod_cast (by omega : m / a k = m' / a k + 1)
              rw [heq] at hih_l; rw [hcast_div]; linarith
            · have := hico_step m' k' k (hK_le m' hm'R) (lt_of_le_of_ne hk'_le_k heq) hk'_le
              linarith
          · simp only [hm'R, ↓reduceIte] at hih_l; dsimp [k] at hw_le_div ⊢
            linarith [mul_nonneg (show 0 ≤ C_s by linarith)
              (Finset.sum_nonneg (s := Finset.Ico K (strictBaseIdx a m)) fun i _ ↦ hw i)]
        · have hih_r := ih (a k) hk_lt
          by_cases hakR : R < a k
          · simp only [hakR, ↓reduceIte] at hih_r
            have hk_ne0 : k ≠ 0 := by intro hk0; rw [hk0, ha0] at hakR; omega
            obtain ⟨k', hk_eq⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            have hK_le_k' : K ≤ k' := by
              have h1 := hK_le _ hakR; rwa [hk_eq, strictBaseIdx_apply_succ hmono ha0 k'] at h1
            change driftBound a w R (a k) ≤ _ at hih_r ⊢
            rw [hk_eq, strictBaseIdx_apply_succ hmono ha0 k'] at hih_r; rw [hk_eq]
            have := hico_step (a (k' + 1)) k' (k' + 1) hK_le_k' (Nat.lt_succ_self k') le_rfl
            linarith [mul_nonneg (Nat.cast_nonneg (m / a (k' + 1))) (hw (k' + 1))]
          · simp only [hakR, ↓reduceIte] at hih_r
            linarith [mul_nonneg (show 0 ≤ C_s by linarith)
              (Finset.sum_nonneg (s := Finset.Ico K (strictBaseIdx a m)) fun i _ ↦ hw i),
              mul_nonneg (Nat.cast_nonneg (m / a k)) (hw k)]
      · simp only [hm, ↓reduceIte]; rw [driftBound_of_le (not_lt.mp hm)]
  have h1 := hind n
  by_cases hn : R < n
  · simp only [hn, ↓reduceIte] at h1; set k := strictBaseIdx a n
    have := hico_step n k (k + 1) (hK_le n hn) (Nat.lt_succ_self k)
      (strictBaseIdx_spec hmono ha0 (show 2 ≤ n by omega)).2
    have hico_range : ∑ i ∈ Finset.Ico K (k + 1), w i ≤ ∑' j, w (j + K) := by
      rw [Finset.sum_Ico_eq_sum_range]; simpa [add_comm] using
        ((summable_nat_add_iff K).mpr hw_sum).sum_le_tsum (Finset.range (k + 1 - K))
          (fun j _ ↦ hw (j + K))
    nlinarith [show 0 ≤ C_s by linarith]
  · simp only [hn, ↓reduceIte] at h1
    have htsum_nn : 0 ≤ ∑' i, w (i + K) := tsum_nonneg fun i ↦ hw (i + K)
    nlinarith [show 0 ≤ C_s by linarith]

private lemma norm_one_sub_fourier_le (x : ℝ) :
    ‖(1 : ℂ) - fourier 1 (x : UnitAddCircle)‖ ≤ 2 * Real.pi * Real.distInt x := by
  have h : fourier 1 (x : UnitAddCircle) = CircleMethod.stdExp x := by
    rw [CircleMethod.stdExp_def, fourier_coe_apply]; simp
  rw [h, norm_sub_rev]
  exact CircleMethod.norm_stdExp_sub_one_le_two_pi_mul_distInt x

/-- **Theorem 4.1**: If $a$ has mild signature, $b : \mathbb{N} \to \mathbb{Z}$,
and $\sum_{i=0}^\infty \|\alpha b_i\| < \infty$, then the Weyl sums
$W_n(\alpha A) = \frac{1}{n}\sum_{j=0}^{n-1} e(\alpha A(j))$ converge to some $L \in \mathbb{C}$. -/
theorem tendsto_weylSum_replacementSeq_of_summable {a : ℕ → ℕ} (ha : IsMildSignature a)
    (b : ℕ → ℤ) (α : ℝ) (hsum : Summable (fun i ↦ Real.distInt (α * (b i : ℝ)))) :
    ∃ L : ℂ, Tendsto (weylSum (fun j ↦ α * (replacementSeq a b j : ℝ))) atTop (𝓝 L) := by
  have ha0 := ha.zero_eq_one; have hmono := ha.strictMono
  set x : ℕ → ℂ := weylSum (fun j ↦ α * (replacementSeq a b j : ℝ))
  set w : ℕ → ℝ := fun i ↦ 2 * Real.pi * Real.distInt (α * (b i : ℝ))
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ mul_nonneg (by positivity) (Real.distInt_nonneg _)
  have hw_sum : Summable w := hsum.mul_left (2 * Real.pi)
  have hK_tendsto : Tendsto (fun R : ℕ ↦ strictBaseIdx a (R + 1)) atTop atTop := by
    rw [tendsto_atTop_atTop]; refine fun B ↦ ⟨a (B + 1), fun R (hR : a (B + 1) ≤ R) ↦ ?_⟩
    have haB_pos : 1 ≤ a (B + 1) := apply_pos_of_strictMono hmono ha0 (B + 1)
    obtain ⟨_, hle_R⟩ := strictBaseIdx_spec hmono ha0 (show 2 ≤ R + 1 by omega)
    have hlt1 : a (B + 1) < a (strictBaseIdx a (R + 1) + 1) := by omega
    have hlt2 : B + 1 < strictBaseIdx a (R + 1) + 1 := hmono.lt_iff_lt.mp hlt1; omega
  set C_s : ℝ := (Nat.ceil (ha.exists_growth_rates.choose_spec.choose) : ℝ)
  have hCs_pos : 0 < C_s := lt_of_lt_of_le zero_lt_one (by
    dsimp [C_s]; exact_mod_cast Nat.one_le_ceil_iff.mpr
      (by linarith [ha.exists_growth_rates.choose_spec.choose_spec.2.1]))
  refine cauchySeq_tendsto_of_complete ?_; rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp ((_root_.tendsto_sum_nat_add w).comp hK_tendsto))
    (ε / (3 * C_s)) (by positivity)
  set R : ℕ := max 2 R₀; have hR2 : 2 ≤ R := le_max_left _ _
  have hR_tail : ∀ n, driftBound a w R n < ε / 3 := fun n ↦ by
    have h2 : ∑' i, w (i + strictBaseIdx a (R + 1)) < ε / (3 * C_s) := by
      simpa [Function.comp_def, Real.dist_eq,
        abs_of_nonneg (tsum_nonneg fun i ↦ hw_nonneg _)] using hR₀ R (le_max_right _ _)
    calc driftBound a w R n ≤ C_s * ∑' i, w (i + strictBaseIdx a (R + 1)) :=
          driftBound_le_tail ha hw_nonneg hw_sum hR2 n
      _ < C_s * (ε / (3 * C_s)) := mul_lt_mul_of_pos_left h2 hCs_pos
      _ = ε / 3 := by field_simp [hCs_pos.ne']
  set yR : ℕ → ℂ := dampedWeyl a x R
  have hdrift : ∀ n : ℕ, ‖x n - yR n‖ ≤ driftBound a w R n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : R < n
      · obtain ⟨hk_lt, _⟩ := strictBaseIdx_spec hmono ha0 (show 2 ≤ n by omega)
        set k := strictBaseIdx a n
        set c₁ : ℂ := ((n - a k : ℕ) : ℂ) / (n : ℂ); set c₂ : ℂ := ((a k : ℕ) : ℂ) / (n : ℂ)
        set u : ℂ := fourier 1 ((α * (b k : ℝ) : ℝ) : UnitAddCircle)
        have hdecomp : x n - yR n = c₁ * (x (n - a k) - yR (n - a k)) +
            c₂ * (x (a k) - yR (a k)) + c₁ * (u - 1) * x (n - a k) := by
          have hx_rec := weylSum_replacementSeq_recurrence hmono ha0 b α (show 2 ≤ n by omega)
          have hy_rec := dampedWeyl_of_gt hmono ha0 x hR2 hn
          change weylSum _ n - dampedWeyl a x R n = _; rw [hx_rec, hy_rec]
          dsimp [c₁, c₂, u, x, k]; ring
        have hc_sum : ‖c₁‖ + ‖c₂‖ = 1 := by
          simp only [c₁, c₂, norm_div, Complex.norm_natCast]; rw [Nat.cast_sub hk_lt.le]
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          field_simp [hn_pos.ne']; ring
        have hu_norm : ‖u - 1‖ ≤ w k := norm_sub_rev u 1 ▸ norm_one_sub_fourier_le _
        have herr_norm : ‖c₁ * (u - 1) * x (n - a k)‖ ≤ ‖c₁‖ * w k := by
          rw [norm_mul, norm_mul]
          have h1 := mul_le_mul_of_nonneg_left
            (norm_weylSum_le_one (fun j ↦ α * (replacementSeq a b j : ℝ)) (n - a k))
            (mul_nonneg (norm_nonneg c₁) (norm_nonneg (u - 1)))
          have h2 := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg c₁); linarith
        have hak_pos := apply_pos_of_strictMono hmono ha0 k
        have hih1 := ih (n - a k) (by omega); have hih2 := ih (a k) hk_lt
        rw [driftBound_of_gt hmono ha0 w hR2 hn]
        set D := max (w k + driftBound a w R (n - a k)) (driftBound a w R (a k))
        have htri : ‖x n - yR n‖ ≤ ‖c₁‖ * ‖x (n - a k) - yR (n - a k)‖ +
            ‖c₂‖ * ‖x (a k) - yR (a k)‖ + ‖c₁ * (u - 1) * x (n - a k)‖ := by
          rw [hdecomp]
          have := norm_add_le (c₁ * (x (n - a k) - yR (n - a k)) +
            c₂ * (x (a k) - yR (a k))) (c₁ * (u - 1) * x (n - a k))
          have := norm_add_le (c₁ * (x (n - a k) - yR (n - a k))) (c₂ * (x (a k) - yR (a k)))
          simp only [norm_mul] at *; linarith
        have hD1 : w k + driftBound a w R (n - a k) ≤ D := le_max_left _ _
        have hD2 : driftBound a w R (a k) ≤ D := le_max_right _ _
        have := mul_le_mul_of_nonneg_left (le_trans (add_le_add_right hih1 (w k)) hD1)
          (norm_nonneg c₁)
        have := mul_le_mul_of_nonneg_left (le_trans hih2 hD2) (norm_nonneg c₂)
        linarith [show ‖c₁‖ * D + ‖c₂‖ * D = D by rw [← add_mul, hc_sum, one_mul]]
      · push Not at hn; rw [show yR n = x n from dampedWeyl_of_le hn, driftBound_of_le hn]; simp
  obtain ⟨L, hL⟩ := tendsto_of_exact_base_recurrence ha (N₀ := R + 1) (by omega)
    (fun n hn ↦ dampedWeyl_of_gt hmono ha0 x hR2 (by omega))
  obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hL.cauchySeq) (ε / 3) (by positivity)
  use N; intro m hm n hn
  have h1 : dist (x m) (yR m) < ε / 3 :=
    Complex.dist_eq (x m) (yR m) ▸ lt_of_le_of_lt (hdrift m) (hR_tail m)
  have h3 : dist (yR n) (x n) < ε / 3 :=
    (dist_comm (yR n) (x n) ▸ Complex.dist_eq (x n) (yR n)) ▸ lt_of_le_of_lt (hdrift n) (hR_tail n)
  linarith [hN m hm n hn, dist_triangle (x m) (yR m) (x n), dist_triangle (yR m) (yR n) (x n)]

/-! ### Theorem 4.2: Equidistribution When `Real.distInt (β * b i)` Does Not Tend to Zero -/

private lemma four_mul_distToInt_le_norm_one_sub_fourier (x : ℝ) :
    4 * Real.distInt x ≤ ‖(1 : ℂ) - fourier 1 (x : UnitAddCircle)‖ := by
  have heq : fourier 1 (x : UnitAddCircle) =
      fourier 1 ((x - (round x : ℝ) : ℝ) : UnitAddCircle) := by
    congr 1; rw [QuotientAddGroup.eq_iff_sub_mem]; exact ⟨round x, by simp⟩
  rw [heq, fourier_coe_apply]; simp only [Int.cast_one, Complex.ofReal_one, mul_one, div_one]
  set t : ℝ := x - (round x : ℝ); set θ : ℝ := 2 * Real.pi * t
  have hθ : (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) = (θ : ℂ) * Complex.I := by
    dsimp [θ]; push_cast; ring
  have hsq : ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 =
      (2 * |Real.sin (Real.pi * t)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
    have hhalf : θ / 2 = Real.pi * t := by dsimp [θ]; ring
    have hcos : Real.cos θ = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
      have h1 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring, hhalf] at h1
      linarith [Real.cos_sq_add_sin_sq (Real.pi * t)]
    have hsin : Real.sin θ = 2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) := by
      have h1 := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring, hhalf] at h1
    have hcs := Real.cos_sq_add_sin_sq (Real.pi * t)
    rw [hcos, hsin]; conv_rhs => rw [mul_pow, sq_abs]
    linear_combination 4 * Real.sin (Real.pi * t) ^ 2 * hcs
  rw [hθ, le_antisymm ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (le_of_eq hsq))
    ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mp (le_of_eq hsq.symm))]
  have ht_le : |t| ≤ 1 / 2 := abs_sub_round x
  have hu_le : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hjordan := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg _)) hu_le
  have hsin_abs : Real.sin (Real.pi * |t|) ≤ |Real.sin (Real.pi * t)| := by
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0]; exact le_abs_self _
    · rw [abs_of_nonpos ht0, mul_neg, Real.sin_neg]; exact neg_le_abs _
  have : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp [Real.pi_pos.ne']
  rw [Real.distInt_def]; linarith
private lemma norm_unit_sq_eq (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖u / (‖u‖ : ℂ) - v / (‖v‖ : ℂ)‖ ^ 2 * (‖u‖ * ‖v‖) =
      2 * (‖u‖ * ‖v‖ - (u * star v).re) := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu; have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm_u : ‖u / (‖u‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hu_pos.le, div_self hu_pos.ne']
  have hnorm_v : ‖v / (‖v‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le, div_self hv_pos.ne']
  have hre_div : ((u / (‖u‖ : ℂ)) * star (v / (‖v‖ : ℂ))).re = (u * star v).re / (‖u‖ * ‖v‖) := by
    have h1 : (u / (‖u‖ : ℂ)) * star (v / (‖v‖ : ℂ)) = (u * star v) / ((‖u‖ * ‖v‖ : ℝ) : ℂ) := by
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [h1, Complex.div_ofReal_re]
  rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm,
    hnorm_u, hnorm_v, ← Complex.star_def, hre_div]
  field_simp [hu_pos.ne', hv_pos.ne']; ring
private lemma norm_unit_add_sub_unit_right {z₁ z₂ : ℂ} {c η : ℝ}
    (hc : 0 < c) (hη : 0 ≤ η) (hz₂ : c ≤ ‖z₂‖) (hw : c ≤ ‖z₁ + z₂‖)
    (htri : ‖z₁‖ + ‖z₂‖ ≤ ‖z₁ + z₂‖ + η) :
    ‖(z₁ + z₂) / (‖z₁ + z₂‖ : ℂ) - z₂ / (‖z₂‖ : ℂ)‖ ^ 2 ≤ 2 * η / c + η ^ 2 / c ^ 2 := by
  set w := z₁ + z₂
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hc hw; have hz₂_pos : 0 < ‖z₂‖ := lt_of_lt_of_le hc hz₂
  have hsq : ‖w - z₂‖ ^ 2 ≤ (‖w‖ - ‖z₂‖ + η) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by rw [← show z₁ = w - z₂ by dsimp [w]; ring]; linarith) 2
  rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm,
    ← Complex.star_def] at hsq
  have hre : 2 * (‖w‖ * ‖z₂‖ - (w * star z₂).re) ≤ 2 * η * ‖w‖ + η ^ 2 := by
    nlinarith [norm_nonneg z₂]
  have hunit := norm_unit_sq_eq w z₂ (norm_pos_iff.mp hw_pos) (norm_pos_iff.mp hz₂_pos)
  have h1 : ‖w / (‖w‖ : ℂ) - z₂ / (‖z₂‖ : ℂ)‖ ^ 2 ≤ 2 * η / ‖z₂‖ + η ^ 2 / (‖w‖ * ‖z₂‖) := by
    have h1' : ‖w / (‖w‖ : ℂ) - z₂ / (‖z₂‖ : ℂ)‖ ^ 2 ≤ (2 * η * ‖w‖ + η ^ 2) / (‖w‖ * ‖z₂‖) :=
      (le_div_iff₀ (mul_pos hw_pos hz₂_pos)).mpr (by linarith)
    have h2 : (2 * η * ‖w‖ + η ^ 2) / (‖w‖ * ‖z₂‖) = 2 * η / ‖z₂‖ + η ^ 2 / (‖w‖ * ‖z₂‖) := by
      field_simp [hw_pos.ne', hz₂_pos.ne']
    linarith
  have := div_le_div_of_nonneg_left (show 0 ≤ 2 * η by positivity) hc hz₂
  have := div_le_div_of_nonneg_left (sq_nonneg η) (sq_pos_of_pos hc)
    (show c ^ 2 ≤ ‖w‖ * ‖z₂‖ by rw [sq]; exact mul_le_mul hw hz₂ hc.le (norm_nonneg _))
  linarith
private lemma norm_unit_sub_unit_of_add_ge {z₁ z₂ : ℂ} {c η : ℝ}
    (hc : 0 < c) (hη : 0 ≤ η) (hηc : η ≤ 2 * c) (hz₁ : c ≤ ‖z₁‖) (hz₂ : c ≤ ‖z₂‖)
    (htri : ‖z₁‖ + ‖z₂‖ ≤ ‖z₁ + z₂‖ + η) :
    ‖z₁ / (‖z₁‖ : ℂ) - z₂ / (‖z₂‖ : ℂ)‖ ^ 2 ≤ 4 * η / c := by
  have hz₁_pos : 0 < ‖z₁‖ := lt_of_lt_of_le hc hz₁; have hz₂_pos : 0 < ‖z₂‖ := lt_of_lt_of_le hc hz₂
  have hsq : (‖z₁‖ + ‖z₂‖ - η) ^ 2 ≤ ‖z₁ + z₂‖ ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm,
    ← Complex.star_def] at hsq
  have hre : 2 * (‖z₁‖ * ‖z₂‖ - (z₁ * star z₂).re) ≤ 2 * η * (‖z₁‖ + ‖z₂‖) := by
    nlinarith [sq_nonneg η]
  have hunit := norm_unit_sq_eq z₁ z₂ (norm_pos_iff.mp hz₁_pos) (norm_pos_iff.mp hz₂_pos)
  have h1 : ‖z₁ / (‖z₁‖ : ℂ) - z₂ / (‖z₂‖ : ℂ)‖ ^ 2 ≤ 2 * η / ‖z₂‖ + 2 * η / ‖z₁‖ := by
    have h1' : ‖z₁ / (‖z₁‖ : ℂ) - z₂ / (‖z₂‖ : ℂ)‖ ^ 2 ≤
        (2 * η * (‖z₁‖ + ‖z₂‖)) / (‖z₁‖ * ‖z₂‖) :=
      (le_div_iff₀ (mul_pos hz₁_pos hz₂_pos)).mpr (by linarith)
    have h2 : (2 * η * (‖z₁‖ + ‖z₂‖)) / (‖z₁‖ * ‖z₂‖) = 2 * η / ‖z₂‖ + 2 * η / ‖z₁‖ := by
      field_simp [hz₁_pos.ne', hz₂_pos.ne']
    linarith
  have := div_le_div_of_nonneg_left (show 0 ≤ 2 * η by positivity) hc hz₂
  have := div_le_div_of_nonneg_left (show 0 ≤ 2 * η by positivity) hc hz₁
  have : 2 * η / c + 2 * η / c = 4 * η / c := by ring
  linarith
private lemma sq_div_add_sq_div_le {x c δ : ℝ} (hc : 0 < c) (hx : 0 ≤ x)
    (hxc : x ≤ c / 4) (hxδ : 4 * x ≤ δ ^ 2 * c) : 2 * x / c + x ^ 2 / c ^ 2 ≤ δ ^ 2 := by
  have h2 : x ^ 2 / c ^ 2 ≤ x / c := (div_le_iff₀ (sq_pos_of_pos hc)).mpr (by
    have := mul_le_mul_of_nonneg_right hxc hx
    have := mul_le_mul_of_nonneg_right (show c / 4 ≤ c by linarith) hx
    have : c ^ 2 * (x / c) = c * x := by field_simp [hc.ne']
    nlinarith [sq x])
  have h3 : 2 * x / c ≤ δ ^ 2 / 2 := by rw [div_le_div_iff₀ hc (by norm_num)]; linarith
  have h4 : x / c ≤ δ ^ 2 / 2 := by rw [div_le_div_iff₀ hc (by norm_num)]; linarith
  linarith
private lemma unit_ofReal_mul {t : ℝ} (ht : 0 < t) (z : ℂ) :
    ((t : ℂ) * z) / (‖(t : ℂ) * z‖ : ℂ) = z / (‖z‖ : ℂ) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]; push_cast
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ht.ne')
private lemma unit_unit_mul {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    (u * z) / (‖u * z‖ : ℂ) = u * (z / (‖z‖ : ℂ)) := by rw [norm_mul, hu, one_mul, mul_div_assoc]
private lemma greedyBase_subrec_bound {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1) {f : ℕ → ℝ}
    (hrec : ∀ n : ℕ, 2 ≤ n →
      f n ≤ (((n - a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) * f (n - a (strictBaseIdx a n)) +
        (((a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) * f (a (strictBaseIdx a n))) (m : ℕ) :
    (m : ℝ) * f m ≤ ((greedyBase a m).map (fun i ↦ (a i : ℝ) * f (a i))).sum := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m'
    · simp
    · have hidx1 : greatestBaseIdx a 1 = 0 := (greatestBaseIdx_eq_iff ha ha0 le_rfl).mpr
        ⟨by rw [ha0], calc 1 = a 0 := ha0.symm
          _ < a (0 + 1) := ha (Nat.lt_succ_self 0)⟩
      rw [greedyBase_of_pos ha ha0 le_rfl, hidx1, ha0, Nat.sub_self, greedyBase_zero]; simp [ha0]
    · have hm2 : 2 ≤ m' + 2 := by omega
      set k := greatestBaseIdx a (m' + 2)
      have hle_k : a k ≤ m' + 2 := apply_greatestBaseIdx_le ha ha0 (by omega)
      have hlt_k : m' + 2 < a (k + 1) := lt_apply_greatestBaseIdx_succ ha (m' + 2)
      have hk_pos : 0 < a k := apply_pos_of_strictMono ha ha0 k
      rw [greedyBase_of_pos ha ha0 (by omega)]; simp only [List.map_cons, List.sum_cons]
      by_cases heq : m' + 2 = a k
      · have hidx_ak : greatestBaseIdx a (a k) = k :=
          (greatestBaseIdx_eq_iff ha ha0 hk_pos).mpr ⟨le_rfl, ha (Nat.lt_succ_self k)⟩
        rw [show greedyBase a (m' + 2 - a k) = [] by rw [heq, Nat.sub_self, greedyBase_zero]]
        simp [heq, hidx_ak]
      · have hstrict_idx : strictBaseIdx a (m' + 2) = k :=
          (strictBaseIdx_eq_iff ha ha0 hm2).mpr ⟨lt_of_le_of_ne hle_k (Ne.symm heq), hlt_k.le⟩
        have hstep := hrec (m' + 2) hm2; rw [hstrict_idx] at hstep
        have := subrec_mul_le (by omega : 0 < m' + 2) hstep
        have := ih (m' + 2 - a k) (by omega); linarith

private theorem tendsto_apply_of_subrec_and_window {a : ℕ → ℕ} (ha : IsMildSignature a)
    {f : ℕ → ℝ} (hf_bound : ∀ n, 0 ≤ f n ∧ f n ≤ 1)
    (hrec : ∀ n : ℕ, 2 ≤ n →
      f n ≤ (((n - a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) * f (n - a (strictBaseIdx a n)) +
        (((a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) * f (a (strictBaseIdx a n))) :
    Tendsto (fun k ↦ f (a k)) atTop (𝓝 (limsup (fun k ↦ f (a k)) atTop)) := by
  have ha0 := ha.zero_eq_one; have hmono := ha.strictMono
  obtain ⟨r, s, hr1, hs1, hrs⟩ := ha.exists_growth_rates
  obtain ⟨L_raw, hL_raw⟩ := ha.exists_sig_window; set L : ℕ := max L_raw 1
  set A := limsup (fun k ↦ f (a k)) atTop
  have hcobdd_le := isCoboundedUnder_le_of_ge fun k ↦ (hf_bound (a k)).1
  have hcobdd_ge := isCoboundedUnder_ge_of_le fun k ↦ (hf_bound (a k)).2
  have hf_M : ∀ n, |f n| ≤ 1 := fun n ↦ (abs_of_nonneg (hf_bound n).1).trans_le (hf_bound n).2
  refine tendsto_of_le_liminf_of_limsup_le (h' := ⟨0, ev_all_nat fun k ↦ (hf_bound (a k)).1⟩)
    (h := ⟨1, ev_all_nat fun k ↦ (hf_bound (a k)).2⟩) ?_ le_rfl
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  suffices h_ev : ∀ᶠ m in atTop, A - δ ≤ f (a m) by
    linarith [le_liminf_of_le (hf := hcobdd_ge) h_ev]
  have h2s : 1 < 2 * s - 1 := by linarith
  have h2s_pow_pos : 0 < (2 * s - 1) ^ L := pow_pos (by linarith) L
  set ε : ℝ := δ / (2 * (2 * s - 1) ^ L); have hε0 : 0 < ε := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (eventually_le_limsup_add_of_sub_recurrence ha hf_M (N₀ := 2) (by omega) hrec hε0)
  obtain ⟨M_thresh, hM_thresh⟩ := exists_nat_gt (max (2 : ℝ) ((N₁ : ℝ) / (r - 1) + 1))
  obtain ⟨K₁, hK₁⟩ := (tendsto_atTop_atTop.mp (tendsto_apply_atTop_of_mild ha)) M_thresh
  have hback : ∀ {j : ℕ} {η : ℝ}, ε ≤ η → K₁ ≤ j → A - η ≤ f (a (j + 1)) →
      A - (2 * s - 1) * η ≤ f (a j) := fun {j η} hεη hjK₁ hsucc ↦ by
    have haj_gt : max (2 : ℝ) ((N₁ : ℝ) / (r - 1) + 1) < (a j : ℝ) :=
      lt_of_lt_of_le hM_thresh (Nat.cast_le.mpr (hK₁ j hjK₁))
    have hj2 : 2 ≤ a (j + 1) := le_trans
      (Nat.cast_lt.mp (lt_of_le_of_lt (le_max_left _ _) haj_gt)).le (hmono (Nat.lt_succ_self j)).le
    have hdiff_ge : N₁ ≤ a (j + 1) - a j := (Nat.cast_lt.mp (diff_gt_of_r_bound hmono hr1
      (fun m ↦ (hrs m).1) (lt_of_le_of_lt (le_max_right _ _) haj_gt))).le
    exact backward_step_of_subrec hmono ha0 (fun m ↦ (hrs m).2) hε0.le hεη
      (hrec _ hj2) (hN₁ _ hdiff_ge) hsucc
  have hex_win : ∀ m, K₁ + L ≤ m → ∃ i, m - L ≤ i ∧ i ≤ m ∧ A - ε ≤ f (a i) := fun m hm ↦ by
    by_contra hnone; push Not at hnone
    have hall_lt : ∀ u, m - L ≤ u → f (a u) < A - ε := fun u hu ↦ by
      induction u using Nat.strong_induction_on with
      | ind u ih =>
        by_cases hum : u ≤ m
        · exact hnone u hu hum
        · push Not at hum; obtain ⟨n, rfl⟩ : ∃ n, u = n + 1 := ⟨u - 1, by omega⟩
          have hn2 : 2 ≤ a (n + 1) := le_trans (Nat.cast_lt.mp (lt_of_le_of_lt (le_max_left _ _)
            (lt_of_lt_of_le hM_thresh (Nat.cast_le.mpr (hK₁ n (by omega)))))).le
            (hmono (Nat.lt_succ_self n)).le
          have hstep := hrec (a (n + 1)) hn2; rw [strictBaseIdx_apply_succ hmono ha0 n] at hstep
          have hle_n : a n ≤ a (n + 1) := (hmono (Nat.lt_succ_self n)).le
          have h1 := subrec_mul_le (apply_pos_of_strictMono hmono ha0 (n + 1)) hstep
          have hg := greedyBase_subrec_bound hmono ha0 hrec (a (n + 1) - a n)
          rw [Nat.cast_sub hle_n] at h1 hg
          have hlist_lt := list_sum_mul_le_of_forall_le fun i hi ↦ (by
            have hi_win : n + 1 ≤ i + L := by have := hL_raw n i hi; omega
            have hle_diff := apply_le_of_mem_greedyBase hmono ha0 (a (n + 1) - a n) i hi
            have han_pos : 0 < a n := apply_pos_of_strictMono hmono ha0 n
            exact (ih i (hmono.lt_iff_lt.mp (by omega)) (by omega)).le : f (a i) ≤ A - ε)
          have hsum_greedy : ((greedyBase a (a (n + 1) - a n)).map (fun i ↦ (a i : ℝ))).sum =
              ((a (n + 1) - a n : ℕ) : ℝ) := by
            simpa [Function.comp_def] using
              congrArg (Nat.cast : ℕ → ℝ) (sum_map_greedyBase hmono ha0 (a (n + 1) - a n))
          have hxn_mul := mul_lt_mul_of_pos_left (ih n (by omega) (by omega))
            (Nat.cast_pos.mpr (apply_pos_of_strictMono hmono ha0 n))
          rw [hsum_greedy, Nat.cast_sub hle_n] at hlist_lt
          exact lt_of_mul_lt_mul_left (show (a (n + 1) : ℝ) * f (a (n + 1)) <
            (a (n + 1) : ℝ) * (A - ε) by nlinarith) (Nat.cast_nonneg (a (n + 1)))
    linarith [limsup_le_of_le (hf := hcobdd_le)
      (eventually_atTop.mpr ⟨m - L, fun u hu ↦ (hall_lt u hu).le⟩)]
  refine eventually_atTop.mpr ⟨K₁, fun k hk ↦ ?_⟩
  obtain ⟨i, hi_low, hi_high, hi_val⟩ := hex_win (k + L) (by omega)
  have hback_steps : ∀ d ≤ i - k, A - (2 * s - 1) ^ d * ε ≤ f (a (i - d)) := fun d hd ↦ by
    induction d with
    | zero => simpa using hi_val
    | succ d ih =>
      have hstep_ih := ih (by omega); rw [show i - d = (i - (d + 1)) + 1 by omega] at hstep_ih
      have hres := hback (le_mul_of_one_le_left hε0.le (one_le_pow₀ h2s.le)) (by omega) hstep_ih
      rwa [show (2 * s - 1) ^ (d + 1) * ε = (2 * s - 1) * ((2 * s - 1) ^ d * ε) by ring]
  have hb := hback_steps (i - k) le_rfl; rw [show i - (i - k) = k by omega] at hb
  have := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h2s.le (show i - k ≤ L by omega)) hε0.le
  have : (2 * s - 1) ^ L * ε = δ / 2 := by dsimp [ε]; field_simp [h2s_pow_pos.ne']
  linarith

private lemma convex_rec_alignment {z u x_diff x_base : ℂ}
    {w₁ w₂ w₁_min w₂_min A ε η₁ c C_diff δ_each : ℝ}
    (hw₁_pos : 0 < w₁_min) (hw₁ : w₁_min < w₁) (hw₂_pos : 0 < w₂_min) (hw₂ : w₂_min < w₂)
    (hw_sum : w₁ + w₂ = 1) (hz : z = (w₁ : ℂ) * u * x_diff + (w₂ : ℂ) * x_base) (hu : ‖u‖ = 1)
    (hc : 0 < c) (hc₁ : c ≤ w₁_min * A / 2) (hc₂ : c ≤ w₂_min * A / 2) (hc_A : c ≤ A / 2)
    (hC : w₁_min * C_diff = 2) (hε : 0 ≤ ε) (hη₁ : 0 ≤ η₁) (hδ : 0 < δ_each)
    (hbound_A : (1 + C_diff) * (ε + η₁) ≤ A / 4) (hbound_c : ε + η₁ ≤ c / 4)
    (hbound_δ : 4 * (ε + η₁) ≤ δ_each ^ 2 * c)
    (hz_low : A - η₁ ≤ ‖z‖) (hbase_low : A - ε ≤ ‖x_base‖)
    (hbase_up : ‖x_base‖ ≤ A + ε) (hdiff_up : ‖x_diff‖ ≤ A + ε) :
    (A - C_diff * (ε + η₁) ≤ ‖x_diff‖) ∧
      (‖z / (‖z‖ : ℂ) - x_base / (‖x_base‖ : ℂ)‖ ≤ δ_each) ∧
      (‖u * (x_diff / (‖x_diff‖ : ℂ)) - x_base / (‖x_base‖ : ℂ)‖ ≤ δ_each) := by
  have hw₁0 : 0 < w₁ := lt_trans hw₁_pos hw₁; have hw₂0 : 0 < w₂ := lt_trans hw₂_pos hw₂
  have hw₂_le1 : w₂ ≤ 1 := by linarith
  have hC_ge1 : 1 ≤ C_diff := by
    have : w₁_min ≤ 1 := by linarith
    nlinarith
  set z₁ : ℂ := (w₁ : ℂ) * u * x_diff; set z₂ : ℂ := (w₂ : ℂ) * x_base
  have hz₁_norm : ‖z₁‖ = w₁ * ‖x_diff‖ := by
    dsimp [z₁]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw₁0.le, hu, mul_one]
  have hz₂_norm : ‖z₂‖ = w₂ * ‖x_base‖ := by
    dsimp [z₂]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw₂0.le]
  have htri_up : ‖z‖ ≤ w₁ * ‖x_diff‖ + w₂ * ‖x_base‖ :=
    hz ▸ (norm_add_le z₁ z₂).trans (by rw [hz₁_norm, hz₂_norm])
  have hdiff_low : A - C_diff * (ε + η₁) ≤ ‖x_diff‖ := by
    have h1 := mul_le_mul_of_nonneg_right hw₁.le (show 0 ≤ C_diff * (ε + η₁) by positivity)
    rw [← mul_assoc w₁_min C_diff, ← mul_assoc w₁ C_diff, hC] at h1
    have := mul_le_mul_of_nonneg_left hbase_low hw₂0.le
    have : w₁ * A + w₂ * A = A := by linear_combination A * hw_sum
    have : w₂ * ε ≤ ε := mul_le_of_le_one_left hε hw₂_le1
    exact le_of_mul_le_mul_left (by nlinarith) hw₁0
  have hCD_bound : C_diff * (ε + η₁) ≤ A / 4 := by nlinarith
  have hz₁_ge : c ≤ ‖z₁‖ := by
    rw [hz₁_norm]; nlinarith [mul_le_mul hw₁.le (show A / 2 ≤ ‖x_diff‖ by linarith)
      (by linarith [show 0 < A by linarith]) hw₁0.le]
  have hz₂_ge : c ≤ ‖z₂‖ := by
    rw [hz₂_norm]; nlinarith [mul_le_mul hw₂.le (show A / 2 ≤ ‖x_base‖ by linarith)
      (by linarith [show 0 < A by linarith]) hw₂0.le]
  have htri_z : ‖z₁‖ + ‖z₂‖ ≤ ‖z₁ + z₂‖ + (ε + η₁) := by
    rw [← hz, hz₁_norm, hz₂_norm]; have := mul_le_mul_of_nonneg_left hdiff_up hw₁0.le
    have := mul_le_mul_of_nonneg_left hbase_up hw₂0.le
    have : w₁ * (A + ε) + w₂ * (A + ε) = A + ε := by linear_combination (A + ε) * hw_sum
    linarith
  have hsq1 := norm_unit_add_sub_unit_right hc (by linarith) hz₂_ge (by rw [← hz]; linarith) htri_z
  have hsq2 := norm_unit_sub_unit_of_add_ge hc (by linarith) (by linarith) hz₁_ge hz₂_ge htri_z
  have hz₁_unit : z₁ / (‖z₁‖ : ℂ) = u * (x_diff / (‖x_diff‖ : ℂ)) := by
    dsimp [z₁]; rw [mul_assoc, unit_ofReal_mul hw₁0, unit_unit_mul hu]
  rw [← hz, unit_ofReal_mul hw₂0 _] at hsq1; rw [hz₁_unit, unit_ofReal_mul hw₂0 _] at hsq2
  have hsq_b1 := sq_div_add_sq_div_le hc (by linarith) hbound_c hbound_δ
  have hsq_b2 : 4 * (ε + η₁) / c ≤ δ_each ^ 2 := (div_le_iff₀ hc).mpr (by linarith)
  exact ⟨hdiff_low, (sq_le_sq₀ (norm_nonneg _) hδ.le).mp (by linarith),
    (sq_le_sq₀ (norm_nonneg _) hδ.le).mp (le_trans hsq2 hsq_b2)⟩

private lemma mid_step_unit_close {x : ℕ → ℂ} {a : ℕ → ℕ} {b : ℕ → ℤ} {β s A ε c C_diff δ_each : ℝ}
    {m j N₁ : ℕ} (hmono : StrictMono a) (ha0 : a 0 = 1) (hs1 : 1 < s)
    (hs : ∀ n, (a (n + 1) : ℝ) < s * (a n : ℝ)) (hx_le1 : ∀ n, ‖x n‖ ≤ 1)
    (hN₁ : ∀ n, N₁ ≤ n → ‖x n‖ ≤ A + ε) (hm2 : 2 ≤ m) (hj_def : j = strictBaseIdx a m)
    (hrec_m : x m = (((m - a j : ℕ) : ℂ) / (m : ℂ)) *
        fourier 1 ((β * (b j : ℝ) : ℝ) : UnitAddCircle) * x (m - a j) +
      (((a j : ℕ) : ℂ) / (m : ℂ)) * x (a j))
    (hA : 0 < A) (hc : 0 < c) (hc₂ : c ≤ (1 / s) * A / 2)
    (hε : 0 < ε) (hC : 0 ≤ C_diff) (hδ : 0 < δ_each)
    (hm_small : (N₁ : ℝ) / (m : ℝ) ≤ ε) (_hCeps : (2 * C_diff) * ε ≤ A / 2)
    (hm_low : A - (2 * C_diff) * ε ≤ ‖x m‖) (hxj_low : A / 2 ≤ ‖x (a j)‖)
    (hxj_up : ‖x (a j)‖ ≤ A + ε) (hη_c : (2 + 2 * C_diff) * ε ≤ c / 4)
    (hη_δ : 4 * ((2 + 2 * C_diff) * ε) ≤ δ_each ^ 2 * c) :
    ‖x m / (‖x m‖ : ℂ) - x (a j) / (‖x (a j)‖ : ℂ)‖ ≤ δ_each := by
  obtain ⟨hj_lt_m, hj_le_m⟩ := strictBaseIdx_spec hmono ha0 hm2; rw [← hj_def] at hj_lt_m hj_le_m
  have hpos_m : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set v₁ : ℝ := ((m - a j : ℕ) : ℝ) / (m : ℝ); set v₂ : ℝ := (a j : ℝ) / (m : ℝ)
  set u_j : ℂ := fourier 1 ((β * (b j : ℝ) : ℝ) : UnitAddCircle)
  set wz₁ : ℂ := (v₁ : ℂ) * u_j * x (m - a j); set wz₂ : ℂ := (v₂ : ℂ) * x (a j)
  have hxm_eq : x m = wz₁ + wz₂ := by dsimp [wz₁, wz₂, v₁, v₂, u_j]; push_cast; exact hrec_m
  have hv₁_nn : 0 ≤ v₁ := div_nonneg (Nat.cast_nonneg _) hpos_m.le
  have hv₂_pos : 0 < v₂ := div_pos (Nat.cast_pos.mpr (apply_pos_of_strictMono hmono ha0 j)) hpos_m
  have hv_sum : v₁ + v₂ = 1 := by
    dsimp [v₁, v₂]; rw [Nat.cast_sub hj_lt_m.le]; field_simp [hpos_m.ne']; ring
  have hwz₁_norm : ‖wz₁‖ = v₁ * ‖x (m - a j)‖ := by
    have hfour : ‖u_j‖ = 1 := by simp [u_j, fourier_apply, Circle.norm_coe]
    dsimp [wz₁]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv₁_nn, hfour, mul_one]
  have hwz₂_norm : ‖wz₂‖ = v₂ * ‖x (a j)‖ := by
    dsimp [wz₂]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv₂_pos.le]
  have hwz₁_up : ‖wz₁‖ ≤ v₁ * (A + ε) + ε := by
    rw [hwz₁_norm]; by_cases hrem : N₁ ≤ m - a j
    · linarith [mul_le_mul_of_nonneg_left (hN₁ _ hrem) hv₁_nn]
    · push Not at hrem; have := mul_le_mul_of_nonneg_left (hx_le1 (m - a j)) hv₁_nn
      have : v₁ ≤ ε := le_trans (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (by omega) : ((m - a j : ℕ) : ℝ) ≤ N₁) hpos_m.le) hm_small
      linarith [show 0 ≤ v₁ * (A + ε) by positivity]
  have htri_m : ‖wz₁‖ + ‖wz₂‖ ≤ ‖wz₁ + wz₂‖ + (2 + 2 * C_diff) * ε := by
    have : ‖wz₂‖ ≤ v₂ * (A + ε) := hwz₂_norm ▸ mul_le_mul_of_nonneg_left hxj_up hv₂_pos.le
    have : v₁ * (A + ε) + v₂ * (A + ε) = A + ε := by linear_combination (A + ε) * hv_sum
    rw [← hxm_eq]; linarith
  have hwz₂_ge : c ≤ ‖wz₂‖ := by
    have hv₂_gt : 1 / s < v₂ := by
      dsimp [v₂]; rw [div_lt_div_iff₀ (by linarith) hpos_m]
      have : (m : ℝ) ≤ (a (j + 1) : ℝ) := Nat.cast_le.mpr hj_le_m; nlinarith [hs j]
    rw [hwz₂_norm]; nlinarith [mul_le_mul hv₂_gt.le hxj_low (by linarith) hv₂_pos.le]
  have hxm_ge : c ≤ ‖wz₁ + wz₂‖ := by
    rw [← hxm_eq]; have : 1 / s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); nlinarith
  have hsq_m := norm_unit_add_sub_unit_right hc (by positivity) hwz₂_ge hxm_ge htri_m
  have hsq_b := sq_div_add_sq_div_le hc (by positivity) hη_c hη_δ
  rw [← hxm_eq, unit_ofReal_mul hv₂_pos _] at hsq_m
  exact (sq_le_sq₀ (norm_nonneg _) hδ.le).mp (by linarith)

private lemma norm_weylSum_replacementSeq_subrec {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1)
    (b : ℕ → ℤ) (β : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ‖weylSum (fun j ↦ β * (replacementSeq a b j : ℝ)) n‖ ≤
      (((n - a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) *
        ‖weylSum (fun j ↦ β * (replacementSeq a b j : ℝ)) (n - a (strictBaseIdx a n))‖ +
      (((a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) *
        ‖weylSum (fun j ↦ β * (replacementSeq a b j : ℝ)) (a (strictBaseIdx a n))‖ := by
  set k := strictBaseIdx a n
  have hfour : ‖fourier 1 ((β * (b k : ℝ) : ℝ) : UnitAddCircle)‖ = 1 := by
    simp [fourier_apply, Circle.norm_coe]
  rw [weylSum_replacementSeq_recurrence ha ha0 b β hn]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_div, Complex.norm_natCast]; rw [hfour, mul_one]

private lemma exists_alignment_params {r s A η : ℝ} {K_off : ℕ}
    (hr1 : 1 < r) (hrs : r < s) (hA : 0 < A) (hη : 0 < η) :
    ∃ c C_diff δ_each eps_bound : ℝ,
      0 < c ∧ c ≤ ((r - 1) / s) * A / 2 ∧ c ≤ (1 / s) * A / 2 ∧ c ≤ A / 2 ∧
      0 < C_diff ∧ ((r - 1) / s) * C_diff = 2 ∧
      0 < δ_each ∧ ((K_off : ℝ) + 2) * δ_each ≤ 2 * η ∧
      0 < eps_bound ∧ eps_bound ≤ 1 ∧
      (2 + 2 * C_diff) * eps_bound ≤ A / 4 ∧
      (2 + 2 * C_diff) * eps_bound ≤ c / 4 ∧
      4 * ((2 + 2 * C_diff) * eps_bound) ≤ δ_each ^ 2 * c := by
  have hs1 : 1 < s := lt_trans hr1 hrs; set w₁ : ℝ := (r - 1) / s; set w₂ : ℝ := 1 / s
  have hw₁ : 0 < w₁ := div_pos (by linarith) (by linarith)
  have hw₂ : 0 < w₂ := one_div_pos.mpr (by linarith)
  set c : ℝ := min (w₁ * A / 2) (w₂ * A / 2)
  have hcA : c ≤ A / 2 := by
    have : w₂ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith [min_le_right (w₁ * A / 2) (w₂ * A / 2)]
  set C_diff : ℝ := 2 * s / (r - 1)
  have hCeq : w₁ * C_diff = 2 := by
    dsimp [w₁, C_diff]; field_simp [show r - 1 ≠ 0 by linarith, show s ≠ 0 by linarith]
  set M_step : ℝ := (K_off : ℝ) + 2; have hM : 0 < M_step := by positivity
  set δ_each : ℝ := (2 * min (η / 2) 1) / M_step
  have hMδ : M_step * δ_each ≤ 2 * η := by
    have : M_step * δ_each = 2 * min (η / 2) 1 := by dsimp [δ_each]; field_simp [hM.ne']
    linarith [min_le_left (η / 2) 1]
  set K_lin : ℝ := 2 + 2 * C_diff; have hK : 0 < K_lin := by positivity
  have h4K : 0 < 4 * K_lin := by positivity
  set b1 : ℝ := A / (4 * K_lin); set b2 : ℝ := c / (4 * K_lin)
  set b3 : ℝ := (δ_each ^ 2 * c) / (4 * K_lin); set eps_bound : ℝ := min 1 (min b1 (min b2 b3))
  have hb1 : eps_bound * (4 * K_lin) ≤ A :=
    (le_div_iff₀ h4K).mp (le_trans (min_le_right 1 _) (min_le_left b1 _))
  have hb2 : eps_bound * (4 * K_lin) ≤ c := (le_div_iff₀ h4K).mp
    (le_trans (min_le_right 1 _) (le_trans (min_le_right b1 _) (min_le_left b2 _)))
  have hb3 : eps_bound * (4 * K_lin) ≤ δ_each ^ 2 * c := (le_div_iff₀ h4K).mp
    (le_trans (min_le_right 1 _) (le_trans (min_le_right b1 _) (min_le_right b2 _)))
  exact ⟨c, C_diff, δ_each, eps_bound, lt_min (by positivity) (by positivity),
    min_le_left _ _, min_le_right _ _, hcA, div_pos (by positivity) (by linarith), hCeq,
    div_pos (by positivity [lt_min (half_pos hη) zero_lt_one]) hM, hMδ,
    lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity))),
    min_le_left 1 _, by linarith, by linarith, by linarith⟩

private lemma not_tendsto_of_limsup_norm_pos {a : ℕ → ℕ} (ha : IsMildSignature a)
    (b : ℕ → ℤ) (β : ℝ) (hnot : ¬ Tendsto (fun i ↦ Real.distInt (β * (b i : ℝ))) atTop (𝓝 0))
    {A : ℝ} (hA_pos : 0 < A)
    (hA_eq : A = limsup (fun k ↦ ‖weylSum (fun j ↦ β * (replacementSeq a b j : ℝ)) (a k)‖) atTop)
    (hlim_norm :
      Tendsto (fun k ↦ ‖weylSum (fun j ↦ β * (replacementSeq a b j : ℝ)) (a k)‖) atTop (𝓝 A)) :
    False := by
  have ha0 := ha.zero_eq_one; have hmono := ha.strictMono
  obtain ⟨r, s, hr1, hs1, hrs⟩ := ha.exists_growth_rates
  have hrs_lt : r < s := by
    have h0 := hrs 0; rw [ha0, Nat.cast_one, mul_one, mul_one] at h0; linarith
  set x : ℕ → ℂ := weylSum (fun j ↦ β * (replacementSeq a b j : ℝ))
  have hx_le1 : ∀ n, ‖x n‖ ≤ 1 := norm_weylSum_le_one _
  have hnorm_subrec : ∀ n : ℕ, 2 ≤ n →
      ‖x n‖ ≤ (((n - a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) * ‖x (n - a (strictBaseIdx a n))‖ +
        (((a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) * ‖x (a (strictBaseIdx a n))‖ :=
    fun _ hn ↦ norm_weylSum_replacementSeq_subrec hmono ha0 b β hn
  obtain ⟨K_off, hN_off⟩ :=
    (tendsto_atTop_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hr1)) (max s (s / (r - 1)))
  have hK_off : max s (s / (r - 1)) ≤ r ^ K_off := hN_off K_off le_rfl
  obtain ⟨M_two, hM_two⟩ := exists_nat_gt (2 / (r - 1) + 1)
  obtain ⟨K_two, hK_two⟩ := (tendsto_atTop_atTop.mp (tendsto_apply_atTop_of_mild ha)) M_two
  have hm_ge2 : ∀ k, K_two ≤ k → 2 ≤ a (k + 1) - a k := fun k hk ↦
    (Nat.cast_lt.mp (diff_gt_of_r_bound hmono hr1 (fun m ↦ (hrs m).1)
      (lt_of_lt_of_le hM_two (Nat.cast_le.mpr (hK_two k hk))))).le
  have hj_bounds : ∀ k, K_two + K_off ≤ k →
      let j := strictBaseIdx a (a (k + 1) - a k); k - K_off ≤ j ∧ j ≤ k + K_off := fun k hk ↦ by
    obtain ⟨hj_lt, hj_le⟩ := strictBaseIdx_spec hmono ha0 (hm_ge2 k (by omega))
    set j := strictBaseIdx a (a (k + 1) - a k)
    have hm_sub : ((a (k + 1) - a k : ℕ) : ℝ) = (a (k + 1) : ℝ) - (a k : ℝ) :=
      Nat.cast_sub (hmono (Nat.lt_succ_self k)).le
    have hr_sub : 0 < r - 1 := by linarith
    refine ⟨(hmono.lt_iff_lt.mp ((Nat.cast_lt (α := ℝ)).mp (by
      by_contra hle_a; rw [not_lt] at hle_a
      have : (r - 1) * (a k : ℝ) < s * (a j : ℝ) := by
        have : ((a (k + 1) - a k : ℕ) : ℝ) ≤ (a (j + 1) : ℝ) := Nat.cast_le.mpr hj_le
        linarith [(hrs k).1, (hrs j).2]
      have hs_le2 : s ≤ r ^ K_off * (r - 1) :=
        (div_le_iff₀ hr_sub).mp (le_trans (le_max_right _ _) hK_off)
      have hpow_r : r ^ K_off * (a (k - K_off) : ℝ) ≤ (a k : ℝ) := by
        simpa [show (k - K_off) + K_off = k by omega] using
          rpow_mul_le_apply_add (by linarith) (fun n ↦ (hrs n).1) (k - K_off) K_off
      have := mul_le_mul hs_le2 hle_a (Nat.cast_nonneg (a j)) (by positivity)
      have := mul_le_mul_of_nonneg_left hpow_r hr_sub.le; nlinarith))).le, ?_⟩
    have : (a j : ℝ) < s * (a k : ℝ) := by
      have : (a j : ℝ) < ((a (k + 1) - a k : ℕ) : ℝ) := Nat.cast_lt.mpr hj_lt
      linarith [(hrs k).2]
    have h1 : s * (a k : ℝ) ≤ r ^ K_off * (a k : ℝ) :=
      mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) hK_off) (Nat.cast_nonneg (a k))
    have hpow_r := rpow_mul_le_apply_add (by linarith) (fun n ↦ (hrs n).1) k K_off
    have hlt_ak : (a j : ℝ) < (a (k + K_off) : ℝ) := by linarith
    exact (hmono.lt_iff_lt.mp (Nat.cast_lt.mp hlt_ak)).le
  apply hnot; refine Metric.tendsto_atTop.mpr fun η hη ↦ ?_
  obtain ⟨c, C_diff, δ_each, eps_bound, hc_pos, hc₁, hc₂, hc_A, hC_diff_pos, hC_eq,
    hδ_each_pos, hMδ, heps_pos, heps1, hKlin_A, hKlin_c, hKlin_δ⟩ :=
    exists_alignment_params (K_off := K_off) hr1 hrs_lt hA_pos hη
  have hC_ge1 : 1 ≤ C_diff := by
    have : (r - 1) / s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); nlinarith
  have hw₁_pos : 0 < (r - 1) / s := div_pos (by linarith) (by linarith)
  have hw₂_pos : 0 < 1 / s := one_div_pos.mpr (by linarith)
  obtain ⟨N₁, hN₁_raw⟩ := eventually_atTop.mp (eventually_le_limsup_add_of_sub_recurrence ha
    (fun n ↦ (abs_of_nonneg (norm_nonneg _)).trans_le (hx_le1 n)) (N₀ := 2) (by omega)
    hnorm_subrec heps_pos)
  have hN₁ : ∀ n, N₁ ≤ n → ‖x n‖ ≤ A + eps_bound := fun n hn ↦ hA_eq ▸ hN₁_raw n hn
  obtain ⟨M_small, hM_small⟩ := exists_nat_gt (((N₁ : ℝ) / eps_bound) / (r - 1) + 1)
  obtain ⟨K_small, hK_small⟩ := (tendsto_atTop_atTop.mp (tendsto_apply_atTop_of_mild ha)) M_small
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hlim_norm) eps_bound heps_pos
  refine ⟨max (max (K_two + K_off) (K_small + K_off)) (K₂ + K_off), fun k hk ↦ ?_⟩
  simp only [Nat.max_le] at hk; obtain ⟨⟨hk_two, hk_small⟩, hk_K₂⟩ := hk
  have hdiff_gt_N1 : ∀ q, K_small ≤ q → ((N₁ : ℝ) / eps_bound) < ((a (q + 1) - a q : ℕ) : ℝ) :=
    fun q hq ↦ diff_gt_of_r_bound hmono hr1 (fun m ↦ (hrs m).1)
      (lt_of_lt_of_le hM_small (Nat.cast_le.mpr (hK_small q hq)))
  have hm_small : (N₁ : ℝ) / ((a (k + 1) - a k : ℕ) : ℝ) ≤ eps_bound := by
    have hm_pos : (0 : ℝ) < ((a (k + 1) - a k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by have := hm_ge2 k (by omega); omega)
    have h1 := (hdiff_gt_N1 k (by omega)).le
    rw [div_le_iff₀ hm_pos]; rw [div_le_iff₀ heps_pos] at h1; nlinarith
  have hnorm_in : ∀ i, k - K_off ≤ i → A - eps_bound ≤ ‖x (a i)‖ ∧ ‖x (a i)‖ ≤ A + eps_bound :=
    fun i hi ↦ by
      have h1 := Real.dist_eq (‖x (a i)‖) A ▸ hK₂ i (by omega)
      rw [abs_lt] at h1; exact ⟨by linarith, by linarith⟩
  set unit : ℕ → ℂ := fun i ↦ x (a i) / (‖x (a i)‖ : ℂ)
  have halign_all : ∀ q, k - K_off ≤ q →
      (A - C_diff * (eps_bound + eps_bound) ≤ ‖x (a (q + 1) - a q)‖) ∧
      (‖unit (q + 1) - unit q‖ ≤ δ_each) ∧
      (‖fourier 1 ((β * (b q : ℝ) : ℝ) : UnitAddCircle) *
        (x (a (q + 1) - a q) / (‖x (a (q + 1) - a q)‖ : ℂ)) - unit q‖ ≤ δ_each) := fun q hq ↦ by
    have hq2 : 2 ≤ a (q + 1) := by have := hm_ge2 q (by omega); omega
    have hrec_q := weylSum_replacementSeq_recurrence hmono ha0 b β hq2
    rw [strictBaseIdx_apply_succ hmono ha0 q] at hrec_q
    have hpos_q1 : (0 : ℝ) < (a (q + 1) : ℝ) :=
      Nat.cast_pos.mpr (apply_pos_of_strictMono hmono ha0 (q + 1))
    obtain ⟨hxq_low, hxq_up⟩ := hnorm_in q hq; obtain ⟨hxq1_low, _⟩ := hnorm_in (q + 1) (by omega)
    have hq_ge_N1 : N₁ ≤ a (q + 1) - a q := Nat.cast_le.mp (le_trans (by
      rw [le_div_iff₀ heps_pos]; exact mul_le_of_le_one_right (Nat.cast_nonneg _) heps1)
      (hdiff_gt_N1 q (by omega)).le)
    have hrec_q' : x (a (q + 1)) = (((a (q + 1) - a q : ℕ) : ℝ) / (a (q + 1) : ℝ) : ℂ) *
        fourier 1 ((β * (b q : ℝ) : ℝ) : UnitAddCircle) * x (a (q + 1) - a q) +
      (((a q : ℕ) : ℝ) / (a (q + 1) : ℝ) : ℂ) * x (a q) := hrec_q
    clear hrec_q; dsimp only [unit]; clear unit; clear_value x
    refine convex_rec_alignment (w₁ := ((a (q + 1) - a q : ℕ) : ℝ) / (a (q + 1) : ℝ))
      (w₂ := (a q : ℝ) / (a (q + 1) : ℝ)) hw₁_pos ?_ hw₂_pos ?_ ?_ ?_
      (by simp [fourier_apply, Circle.norm_coe]) hc_pos hc₁ hc₂ hc_A hC_eq heps_pos.le
      heps_pos.le hδ_each_pos (by nlinarith only [hKlin_A, hC_diff_pos, heps_pos])
      (by nlinarith only [hKlin_c, hC_diff_pos, heps_pos])
      (by nlinarith only [hKlin_δ, hC_diff_pos, heps_pos]) hxq1_low hxq_low hxq_up
      (hN₁ _ hq_ge_N1)
    · rw [Nat.cast_sub (hmono (Nat.lt_succ_self q)).le,
        div_lt_div_iff₀ (by linarith only [hs1]) hpos_q1]
      have hq1 := (hrs q).1; have hq2' := (hrs q).2
      have hr_mul : (r - 1) * (a q : ℝ) < (a (q + 1) : ℝ) - (a q : ℝ) := by nlinarith only [hq1]
      have hm1 := mul_lt_mul_of_pos_left hq2' (show 0 < r - 1 by linarith only [hr1])
      have hm2 := mul_lt_mul_of_pos_left hr_mul (show 0 < s by linarith only [hs1])
      nlinarith only [hm1, hm2]
    · rw [div_lt_div_iff₀ (show 0 < s by linarith only [hs1]) hpos_q1]; nlinarith only [(hrs q).2]
    · rw [Nat.cast_sub (hmono (Nat.lt_succ_self q)).le, ← add_div, sub_add_cancel,
        div_self hpos_q1.ne']
    · push_cast; exact hrec_q'
  obtain ⟨hj_low, hj_high⟩ := hj_bounds k hk_two
  obtain ⟨hm_low_raw, _, halign_1⟩ := halign_all k (by omega)
  have halign_chain : ∀ p q : ℕ, k - K_off ≤ p → p ≤ q →
      ‖unit q - unit p‖ ≤ ((q - p : ℕ) : ℝ) * δ_each := fun p q hp hpq ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq; induction d with
    | zero => simp
    | succ d ih =>
      have := ih (by omega); have := (halign_all (p + d) (by omega)).2.1
      have := norm_sub_le_norm_sub_add_norm_sub (unit (p + d + 1)) (unit (p + d)) (unit p)
      rw [show p + (d + 1) = p + d + 1 by ring,
        show p + d + 1 - p = (p + d - p) + 1 by omega, Nat.cast_add, Nat.cast_one]; linarith
  set j := strictBaseIdx a (a (k + 1) - a k)
  have halign_2 : ‖unit k - unit j‖ ≤ (K_off : ℝ) * δ_each := by
    have hsub_le : ∀ (u v : ℕ), u ≤ v → v - u ≤ K_off → ((v - u : ℕ) : ℝ) * δ_each ≤
        (K_off : ℝ) * δ_each := fun u v huv hdiff ↦ mul_le_mul_of_nonneg_right
      (by exact_mod_cast hdiff : ((v - u : ℕ) : ℝ) ≤ K_off) hδ_each_pos.le
    rcases le_total j k with hjk | hkj
    · linarith [halign_chain j k hj_low hjk, hsub_le j k hjk (by omega)]
    · rw [norm_sub_rev]; linarith [halign_chain k j (by omega) hkj, hsub_le k j hkj (by omega)]
  obtain ⟨hxj_low, hxj_up⟩ := hnorm_in j hj_low
  have h2C_eps : (2 * C_diff) * eps_bound ≤ A / 4 := by nlinarith [hKlin_A]
  have heps_A2 : eps_bound ≤ A / 2 := by nlinarith [hKlin_A, hC_diff_pos]
  have halign_3 := mid_step_unit_close (m := a (k + 1) - a k) (j := j)
    hmono ha0 hs1 (fun n ↦ (hrs n).2) hx_le1 hN₁ (hm_ge2 k (by omega)) rfl
    (weylSum_replacementSeq_recurrence hmono ha0 b β (hm_ge2 k (by omega)))
    hA_pos hc_pos hc₂ heps_pos hC_diff_pos.le hδ_each_pos hm_small
    (by linarith) (by linarith) (by linarith) hxj_up hKlin_c hKlin_δ
  set u_k : ℂ := fourier 1 ((β * (b k : ℝ) : ℝ) : UnitAddCircle)
  set unit_xm : ℂ := x (a (k + 1) - a k) / (‖x (a (k + 1) - a k)‖ : ℂ)
  have hxm_pos : 0 < ‖x (a (k + 1) - a k)‖ := by nlinarith [hm_low_raw]
  have hunit_xm_norm : ‖unit_xm‖ = 1 := by
    dsimp [unit_xm]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hxm_pos.le, div_self hxm_pos.ne']
  have huk_sub : ‖u_k - 1‖ ≤ ((K_off : ℝ) + 2) * δ_each := by
    have hnorm_eq : ‖u_k - 1‖ = ‖u_k * unit_xm - unit_xm‖ := by
      rw [← mul_one ‖u_k - 1‖, ← hunit_xm_norm, ← norm_mul]; congr 1; ring
    have := norm_sub_le_norm_sub_add_norm_sub (u_k * unit_xm) (unit k) unit_xm
    have := norm_sub_le_norm_sub_add_norm_sub (unit k) (unit j) unit_xm
    have : ‖unit j - unit_xm‖ ≤ δ_each := norm_sub_rev unit_xm (unit j) ▸ halign_3; linarith
  have := four_mul_distToInt_le_norm_one_sub_fourier (β * (b k : ℝ))
  have : ‖(1 : ℂ) - u_k‖ = ‖u_k - 1‖ := norm_sub_rev _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.distInt_nonneg _)]; linarith

/-- **Theorem 4.2**: If $a$ has mild signature, $b : \mathbb{N} \to \mathbb{Z}$,
and $\|\beta b_i\|$ does not converge to $0$, then the Weyl sums
$W_n(\beta A) = \frac{1}{n}\sum_{j=0}^{n-1} e(\beta A(j))$ converge to $0$. -/
theorem tendsto_weylSum_replacementSeq_zero_of_not_tendsto {a : ℕ → ℕ} (ha : IsMildSignature a)
    (b : ℕ → ℤ) (β : ℝ)
    (hnot : ¬ Tendsto (fun i ↦ Real.distInt (β * (b i : ℝ))) atTop (𝓝 0)) :
    Tendsto (weylSum (fun j ↦ β * (replacementSeq a b j : ℝ))) atTop (𝓝 0) := by
  have ha0 := ha.zero_eq_one; have hmono := ha.strictMono
  set x : ℕ → ℂ := weylSum (fun j ↦ β * (replacementSeq a b j : ℝ))
  have hx_bound : ∀ n, 0 ≤ ‖x n‖ ∧ ‖x n‖ ≤ 1 := fun n ↦ ⟨norm_nonneg _, norm_weylSum_le_one _ n⟩
  have hnorm_subrec : ∀ n : ℕ, 2 ≤ n →
      ‖x n‖ ≤ (((n - a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) * ‖x (n - a (strictBaseIdx a n))‖ +
        (((a (strictBaseIdx a n) : ℕ) : ℝ) / (n : ℝ)) * ‖x (a (strictBaseIdx a n))‖ :=
    fun _ hn ↦ norm_weylSum_replacementSeq_subrec hmono ha0 b β hn
  set A := limsup (fun k ↦ ‖x (a k)‖) atTop
  have hA_zero : A = 0 := by
    by_contra hA_ne
    have hA_nn : 0 ≤ A :=
      le_limsup_of_forall_ge ⟨1, fun k ↦ (hx_bound (a k)).2⟩ fun k ↦ norm_nonneg (x (a k))
    exact not_tendsto_of_limsup_norm_pos ha b β hnot (lt_of_le_of_ne hA_nn (Ne.symm hA_ne))
      rfl (tendsto_apply_of_subrec_and_window ha hx_bound hnorm_subrec)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_le_limsup_add_of_sub_recurrence ha
    (fun n ↦ (abs_of_nonneg (norm_nonneg _)).trans_le (hx_bound n).2) (N₀ := 2) (by omega)
    hnorm_subrec (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_zero_right]
  have h1 : ‖x n‖ ≤ A + ε / 2 := hN n hn; rw [hA_zero, zero_add] at h1; linarith
/-! ### Theorem 4.3: Weyl's Equidistribution Criterion on `UnitAddCircle` -/
/-- **Theorem 4.3**: If a sequence of probability measures $\mu_n$ on
`UnitAddCircle` has convergent $d$-th Fourier moments for every $d \in \mathbb{Z}$, then $\mu_n$
converges weakly to a probability measure $\mu$ on `UnitAddCircle` whose $d$-th Fourier moment is
the limit of the $d$-th Fourier moments of $\mu_n$. -/
theorem tendsto_probabilityMeasure_of_forall_fourier_tendsto
    (μs : ℕ → ProbabilityMeasure UnitAddCircle) (h : ∀ d : ℤ, ∃ c : ℂ,
      Tendsto (fun n ↦ ∫ x, fourier d x ∂(μs n : Measure UnitAddCircle)) atTop (𝓝 c)) :
    ∃ μ : ProbabilityMeasure UnitAddCircle, Tendsto μs atTop (𝓝 μ) ∧
      ∀ d : ℤ, Tendsto (fun n ↦ ∫ x, fourier d x ∂(μs n : Measure UnitAddCircle)) atTop
        (𝓝 (∫ x, fourier d x ∂(μ : Measure UnitAddCircle))) := by
  obtain ⟨μ, -, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq (x := μs) (fun _ ↦ mem_univ _)
  have hfourier_lim : ∀ d : ℤ, Tendsto (fun n ↦ ∫ x, fourier d x ∂(μs n : Measure UnitAddCircle))
      atTop (𝓝 (∫ x, fourier d x ∂(μ : Measure UnitAddCircle))) := fun d ↦ by
    obtain ⟨c, hc⟩ := h d; have hsub1 := hc.comp hφ_mono.tendsto_atTop
    have hsub2 :=
      (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_fourier_tendsto.1 hφ_lim) d
    rwa [← tendsto_nhds_unique hsub1 hsub2]
  exact ⟨μ, MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_fourier_tendsto.2
    hfourier_lim, hfourier_lim⟩
/-- Special case of Theorem 4.3: if every nonzero integer Fourier moment of
$\mu_n$ converges to $0$, then $\mu_n$ converges weakly to Haar measure on `UnitAddCircle`. -/
theorem tendsto_haarAddCircle_of_forall_fourier_tendsto_zero
    (μs : ℕ → ProbabilityMeasure UnitAddCircle) (h : ∀ d : ℤ, d ≠ 0 →
      Tendsto (fun n ↦ ∫ x, fourier d x ∂(μs n : Measure UnitAddCircle)) atTop (𝓝 0)) :
    Tendsto μs atTop (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) :=
  MeasureTheory.ProbabilityMeasure.tendsto_haarAddCircle_iff.2 h
end Papers.arxiv_2206_00750
