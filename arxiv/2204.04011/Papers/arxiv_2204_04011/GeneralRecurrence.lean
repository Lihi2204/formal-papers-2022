module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, Maciej Ulas, "Solutions
   of certain meta-Fibonacci recurrences", arXiv:2204.04011, https://arxiv.org/abs/2204.04011,
   DOI: https://doi.org/10.4064/aa220613-19-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04011.Defs
public import PaperLib.Algebra.LinearRecurrence.Basic
public import PaperLib.Computability.RegularSequence.Basic
public import PaperLib.NumberTheory.Additive.BinaryPartition.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Nth
public import TauCeti.Computability.AutomaticSequence

/-!
# General `(u, v)` Meta-Fibonacci Recurrences (`arXiv:2204.04011`, Sections 1 & 7)

This module formalizes the general `(u, v)` meta-Fibonacci results and open questions from
Sections 1 and 7 of Bartosz Sobolewski and Maciej Ulas, *Solutions of certain meta-Fibonacci
recurrences* (`arXiv:2204.04011`), all inside `namespace Papers.arxiv_2204_04011` and under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 1 (`v = 1`) eventual arithmetic progression** (`main.tex:111-114`):
   `metaUV_one_strictMono_tail`, `metaUV_one_ap_of_le`, `metaUV_one_ap_of_gt_tail` (with
   sharp threshold `2 * u - 1 ≤ n₀` ensuring `n₀ - u ≥ u - 1`), and `metaUV_one_eventually_ap`.
2. **Section 1 & Section 7 open questions (`main.tex:101-103, 852-906`)**:
   `IsSlow`, `not_isSlow_h11_two_mul`, `IsUVMetaFibonacci`, `MainQuestionProp`, `metaMultiUV`,
   `LinearCombinationQuestionProp`, `BinSubseqMetaQuestionProp`, `BinSubseqMultiMetaQuestionProp`,
   `H11ModAutomaticQuestionProp`, `rFiberEnum` (with `rMod2_fiber_infinite`,
   `rFiberEnum_strictMono`), and `RFiberRegularQuestionProp`.
3. **Section 7 `u = 2, v = 1, k = 2` characterization (`main.tex:908-914`) and `u = 1, v = 3`**:
   `u2v1_one_one_or_two_eq`, `u2v1_one_ge_three_eq`, `u2v1_two_one_eq`,
   `u2v1_2_2_counterexample` (`f(4) = 8 ≠ 6`), repaired `u2v1_2_2_eq` (`f(n) = 2n` for `n ≥ 2`),
   `u2v1_ge_two_ge_three_eq`, `u1v3_three_mul_recurrence`, `u1v3_three_mul_recurrence_iff_sum`,
   `u1v3_three_mul_sum`, `u1v3_prefix_holds_9584`, `u1v3_sum_orig_counterexample`, and
   `u1v3_no_global_three_mul_add_two` (`main.tex:920-927`).

## Formalization notes

1. In Section 1 (`main.tex:113`, `README.md#formalization-notes` §1), the sub-claim that
   `n₀ < f(n₀ - u)` for `n₀ : ℕ` implies `f(n) = f(n - 1) + c` for all `n ≥ n₀` requires
   `2 * u - 1 ≤ n₀` (`metaUV_one_ap_of_gt_tail`), since arbitrary positive initial values on
   `[0, u)` need not be monotone (`metaUV_one_ap_of_gt_counterexample`: for `u = 3, c = 2, init =
   [1, 6, 1], n₀ = 4`, `n₀ < f(n₀ - u)` holds yet `f(n₀ + 1) ≠ f(n₀) + c`). The main eventual
   arithmetic-progression claim (`metaUV_one_eventually_ap`) holds unconditionally.
2. In Section 7 (`main.tex:912`, `README.md#formalization-notes` §3), item 3 states `f(n) = 2n - b`
   for `a = 2`, `b ∈ {1, 2}`, and `n ≥ 4`. While valid for `b = 1` (`u2v1_two_one_eq`), for `b = 2`
   it fails at `n = 4` (`u2v1_2_2_counterexample`: `f(4) = 8 ≠ 2 * 4 - 2`); the true formula is
   `f(n) = 2n` for all `n ≥ 2` (`u2v1_2_2_eq`), matching `a * n + b - a`.
3. In Section 7 (`main.tex:920-927`, `README.md#formalization-notes` §4), for `u = 1, v = 3, k = 2,
   a₀ = f(1) = 1`:
   (a) the sum formula `f(3n) = 211 + ∑_{i=1}^n f(2i - 19162)` has an off-by-1 index shift and
   fails unconditionally at `n = 9583` (`u1v3_sum_orig_counterexample`: `9798 ≠ 9797`), where the
   sharp formula uses `2i - 19161` (`u1v3_three_mul_recurrence_iff_sum`, `u1v3_three_mul_sum`);
   and (b) `f(3n + 2) = n + 19162` holds on `[120, 9584)` (`u1v3_prefix_holds_9584`) and further,
   but cannot hold globally for all `n ≥ 120` (`u1v3_no_global_three_mul_add_two`), so the
   conditional derivations are stated over finite prefixes `[120, N)` (while `30 ≤ n ≤ 120` holds
   unconditionally via `u1v3_three_mul_recurrence_le_120`).
-/

namespace Papers.arxiv_2204_04011.TauCeti
export PaperLib.Computability (IsKRegular)
end Papers.arxiv_2204_04011.TauCeti

public section

namespace Papers.arxiv_2204_04011

open PaperLib

/-! ### Section 1: Eventual arithmetic progression for `v = 1` (`c ≥ 1`) -/

section VEqualsOne

private lemma metaUV_one_pos_all {u c : ℕ} (hu : 1 ≤ u) (hc : 1 ≤ c) (init : ℕ → ℕ)
    (hinit : ∀ i < u, 1 ≤ init i) (n : ℤ) :
    1 ≤ metaUV u 1 c init u n := by
  rcases le_or_gt 0 n with hn | hn
  · exact metaUV_one_pos hu c init hinit hn
  · rw [metaUV_of_neg u 1 c init u hn]; exact hc

/-- For `u ≥ 1`, `c ≥ 1`, and positive initial terms on `[0, u)`, `metaUV u 1 c init u` is
strictly increasing from `u - 1` onwards (`f(n - 1) < f(n)` for `n ≥ u`). -/
theorem metaUV_one_strictMono_tail {u c : ℕ} (hu : 1 ≤ u) (hc : 1 ≤ c) (init : ℕ → ℕ)
    (hinit : ∀ i < u, 1 ≤ init i) (n : ℕ) (hn : u ≤ n) :
    metaUV u 1 c init u (n - 1 : ℤ) < metaUV u 1 c init u (n : ℤ) := by
  rw [metaUV_one_rec hu c init hinit (by omega : (u : ℤ) ≤ (n : ℤ))]
  have hpos :=
    metaUV_one_pos_all hu hc init hinit ((n : ℤ) - metaUV u 1 c init u ((n : ℤ) - u))
  omega

private lemma metaUV_one_ap_of_le_tail {u c : ℕ} (hu : 1 ≤ u) (hc : 1 ≤ c) (init : ℕ → ℕ)
    (hinit : ∀ i < u, 1 ≤ init i)
    (hle : ∀ n : ℕ, 2 * u - 1 ≤ n → metaUV u 1 c init u (n - u : ℤ) ≤ n) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      metaUV u 1 c init u (n : ℤ) = metaUV u 1 c init u (n - 1 : ℤ) + 1 := by
  classical
  let d : ℕ → ℕ := fun n ↦ n - metaUV u 1 c init u (n - u : ℤ)
  have hd_step : ∀ n : ℕ, 2 * u - 1 ≤ n → d (n + 1) ≤ d n := fun n hn ↦ by
    have hlt := metaUV_one_strictMono_tail hu hc init hinit (n + 1 - u) (by omega)
    rw [show ((n + 1 - u : ℕ) : ℤ) - 1 = (n - u : ℤ) by omega,
      show ((n + 1 - u : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) - u by omega] at hlt
    dsimp only [d]; omega
  have hd_anti : ∀ m n : ℕ, 2 * u - 1 ≤ m → m ≤ n → d n ≤ d m := fun m n hm hmn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction k with
    | zero => simp
    | succ k ih => rw [← add_assoc]; exact (hd_step (m + k) (by omega)).trans (ih (by omega))
  have hex : ∃ k n : ℕ, 2 * u - 1 ≤ n ∧ d n = k := ⟨d (2 * u - 1), 2 * u - 1, le_rfl, rfl⟩
  let k₀ : ℕ := Nat.find hex
  obtain ⟨n₁, hn₁, hdn₁⟩ := Nat.find_spec hex
  have hd_const : ∀ n : ℕ, n₁ ≤ n → d n = k₀ := fun n hn ↦ by
    have hge : k₀ ≤ d n := Nat.find_min' hex ⟨n, by omega, rfl⟩
    have hle' : d n ≤ d n₁ := hd_anti n₁ n hn₁ hn
    omega
  refine ⟨n₁ + 1, fun n hn ↦ ?_⟩
  have hdn := hd_const (n + u) (by omega)
  have hdm := hd_const (n - 1 + u) (by omega)
  have hle_n : metaUV u 1 c init u (n : ℤ) ≤ n + u := by
    simpa [show ((n + u : ℕ) : ℤ) - u = (n : ℤ) by omega] using hle (n + u) (by omega)
  have hle_m : metaUV u 1 c init u (n - 1 : ℤ) ≤ n - 1 + u := by
    have hh := hle (n - 1 + u) (by omega)
    rwa [show ((n - 1 + u : ℕ) : ℤ) - u = (n : ℤ) - 1 by omega] at hh
  have hpos_m := metaUV_one_pos_all hu hc init hinit (n - 1 : ℤ)
  dsimp only [d] at hdn hdm
  rw [show ((n + u : ℕ) : ℤ) - u = (n : ℤ) by omega] at hdn
  rw [show ((n - 1 + u : ℕ) : ℤ) - u = (n - 1 : ℤ) by omega] at hdm
  omega

/-- If `f(n - u) ≤ n` for all `n ≥ u`, then `f(n) = f(n - 1) + 1` for all sufficiently large `n`. -/
theorem metaUV_one_ap_of_le {u c : ℕ} (hu : 1 ≤ u) (hc : 1 ≤ c) (init : ℕ → ℕ)
    (hinit : ∀ i < u, 1 ≤ init i)
    (hle : ∀ n : ℕ, u ≤ n → metaUV u 1 c init u (n - u : ℤ) ≤ n) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      metaUV u 1 c init u (n : ℤ) = metaUV u 1 c init u (n - 1 : ℤ) + 1 :=
  metaUV_one_ap_of_le_tail hu hc init hinit fun n hn ↦ hle n (by omega)

/-- If `n₀ < f(n₀ - u)` for some `n₀ ≥ 2 * u - 1`, then `f(n) = f(n - 1) + c` for all `n ≥ n₀`. -/
theorem metaUV_one_ap_of_gt_tail {u c : ℕ} (hu : 1 ≤ u) (hc : 1 ≤ c) (init : ℕ → ℕ)
    (hinit : ∀ i < u, 1 ≤ init i) {n₀ : ℕ} (hn₀ : 2 * u - 1 ≤ n₀)
    (hgt : n₀ < metaUV u 1 c init u (n₀ - u : ℤ)) :
    ∀ n : ℕ, n₀ ≤ n →
      metaUV u 1 c init u (n : ℤ) = metaUV u 1 c init u (n - 1 : ℤ) + c := by
  have hgt_all : ∀ k : ℕ, n₀ + k < metaUV u 1 c init u ((n₀ + k : ℕ) - u : ℤ) := by
    intro k
    induction k with
    | zero => simpa using hgt
    | succ k ih =>
      have hlt := metaUV_one_strictMono_tail hu hc init hinit (n₀ + k + 1 - u) (by omega)
      rw [show ((n₀ + k + 1 - u : ℕ) : ℤ) - 1 = ((n₀ + k : ℕ) : ℤ) - u by omega,
        show ((n₀ + k + 1 - u : ℕ) : ℤ) = ((n₀ + (k + 1) : ℕ) : ℤ) - u by omega] at hlt
      omega
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hgt_n := hgt_all k
  rw [metaUV_one_rec hu c init hinit (by omega : (u : ℤ) ≤ (n₀ + k : ℕ))]
  have hneg : ((n₀ + k : ℕ) : ℤ) - metaUV u 1 c init u (((n₀ + k : ℕ) : ℤ) - u) < 0 := by omega
  rw [metaUV_of_neg u 1 c init u hneg]
  omega

/-- Sharpness counterexample for the `2 * u - 1 ≤ n₀` threshold in `metaUV_one_ap_of_gt_tail`
(`main.tex:113`): for `u = 3`, `c = 2`, and positive initial terms `init = [1, 6, 1]` on `[0, 3)`,
at `n₀ = 4 = 2 * u - 2 ≥ u` we have `n₀ < f(n₀ - u)` (`4 < f(1) = 6`), yet at `n = 5 ≥ n₀` we have
`f(5) = 8 ≠ f(4) + c = 6`. -/
theorem metaUV_one_ap_of_gt_counterexample :
    let init : ℕ → ℕ := fun i ↦ if i = 1 then 6 else 1
    (∀ i < 3, 1 ≤ init i) ∧
      4 < metaUV 3 1 2 init 3 ((4 : ℕ) - 3 : ℤ) ∧
      metaUV 3 1 2 init 3 5 ≠ metaUV 3 1 2 init 3 4 + 2 := by
  dsimp only
  have hinit : ∀ i < 3, 1 ≤ (if i = 1 then 6 else 1) := fun i _ ↦ by split_ifs <;> omega
  have h1 : metaUV 3 1 2 (fun i ↦ if i = 1 then 6 else 1) 3 1 = 6 := by
    rw [metaUV_of_nonneg_lt _ _ _ _ _ (by omega) (by omega)]; decide
  have h2 : metaUV 3 1 2 (fun i ↦ if i = 1 then 6 else 1) 3 2 = 1 := by
    rw [metaUV_of_nonneg_lt _ _ _ _ _ (by omega) (by omega)]; decide
  have h0 : metaUV 3 1 2 (fun i ↦ if i = 1 then 6 else 1) 3 0 = 1 := by
    rw [metaUV_of_nonneg_lt _ _ _ _ _ (by omega) (by omega)]; decide
  have h3 : metaUV 3 1 2 (fun i ↦ if i = 1 then 6 else 1) 3 3 = 2 := by
    have hr := metaUV_one_rec (u := 3) (by omega) 2 _ hinit (n := 3) (by omega)
    simpa [h0, h2] using hr
  have h4 : metaUV 3 1 2 (fun i ↦ if i = 1 then 6 else 1) 3 4 = 4 := by
    have hr := metaUV_one_rec (u := 3) (by omega) 2 _ hinit (n := 4) (by omega)
    simpa [h1, h3] using hr
  have h5 : metaUV 3 1 2 (fun i ↦ if i = 1 then 6 else 1) 3 5 = 8 := by
    have hr := metaUV_one_rec (u := 3) (by omega) 2 _ hinit (n := 5) (by omega)
    simpa [h2, h4] using hr
  refine ⟨hinit, ?_, ?_⟩
  · simp
  · omega

/-- Unconditionally for all `u ≥ 1`, `c ≥ 1`, and positive initial terms on `[0, u)`,
`metaUV u 1 c init u` is eventually an arithmetic progression with step `1 ≤ d` (`d ∈ {1, c}`). -/
theorem metaUV_one_eventually_ap {u c : ℕ} (hu : 1 ≤ u) (hc : 1 ≤ c) (init : ℕ → ℕ)
    (hinit : ∀ i < u, 1 ≤ init i) :
    ∃ N d : ℕ, 1 ≤ d ∧ ∀ n : ℕ, N ≤ n →
      metaUV u 1 c init u (n : ℤ) = metaUV u 1 c init u (n - 1 : ℤ) + d := by
  by_cases h : ∀ n : ℕ, 2 * u - 1 ≤ n → metaUV u 1 c init u (n - u : ℤ) ≤ n
  · obtain ⟨N, hN⟩ := metaUV_one_ap_of_le_tail hu hc init hinit h
    exact ⟨N, 1, le_rfl, hN⟩
  · push Not at h
    obtain ⟨n₀, hn₀, hgt⟩ := h
    exact ⟨n₀, c, hc, metaUV_one_ap_of_gt_tail hu hc init hinit hn₀ hgt⟩

end VEqualsOne

/-! ### Section 1 & Section 7 predicates, `metaMultiUV`, and open questions -/

section OpenQuestions

/-- A sequence `f : ℕ → ℕ` is *slow* if `f(n + 1) - f(n) ∈ {0, 1}` for every `n : ℕ`. -/
def IsSlow (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, f n ≤ f (n + 1) ∧ f (n + 1) - f n ≤ 1

/-- Definitional unfolding of `IsSlow`. -/
theorem isSlow_def :
    IsSlow = fun f : ℕ → ℕ ↦ ∀ n : ℕ, f n ≤ f (n + 1) ∧ f (n + 1) - f n ≤ 1 := by
  funext f; rw [IsSlow]

/-- Characterization of `IsSlow`. -/
theorem isSlow_iff (f : ℕ → ℕ) :
    IsSlow f ↔ ∀ n : ℕ, f n ≤ f (n + 1) ∧ f (n + 1) - f n ≤ 1 := by
  rw [IsSlow]

/-- The even subsequence `n ↦ h_{1,1}(2n)` is not slow (`h_{1,1}(4) - h_{1,1}(2) = 4 - 2 = 2`). -/
theorem not_isSlow_h11_two_mul : ¬ IsSlow fun n : ℕ ↦ metaH 1 1 (2 * n : ℤ) := by
  intro hslow
  rw [isSlow_iff] at hslow
  have hstep := (hslow 1).2
  have h2 : metaH 1 1 2 = 2 := by
    simpa using metaH_add_two (a := 1) (b := 1) le_rfl le_rfl 0
  have h3 : metaH 1 1 3 = 2 := by
    simpa [h2] using metaH_add_two (a := 1) (b := 1) le_rfl le_rfl 1
  have h4 : metaH 1 1 4 = 4 := by
    simpa [h3, h2] using metaH_add_two (a := 1) (b := 1) le_rfl le_rfl 2
  rw [show (2 * ((1 + 1 : ℕ) : ℤ)) = 4 by omega,
    show (2 * ((1 : ℕ) : ℤ)) = 2 by omega, h4, h2] at hstep
  omega

/-- Predicate asserting that `f : ℕ → ℕ` is a non-dying `(u, v)` meta-Fibonacci sequence
generated by `metaUV u v c init k` for some `1 ≤ u`, `1 ≤ v`, `1 ≤ k`, `c : ℕ`, positive initial
terms on `[0, k)`, and `1 ≤ metaUV u v c init k (n - u)` for all `n ≥ k` (so the unguarded
recurrence `f(n) = f(n - f(n - u)) + f(n - v)` holds without `max 1` totalization artifacts). -/
def IsUVMetaFibonacci (f : ℕ → ℕ) : Prop :=
  ∃ u v c init k,
    1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ k ∧ (∀ i < k, 1 ≤ init i) ∧
      (∀ n : ℕ, k ≤ n → 1 ≤ metaUV u v c init k ((n : ℤ) - u)) ∧
      ∀ n : ℕ, f n = metaUV u v c init k (n : ℤ)

/-- Definitional unfolding of `IsUVMetaFibonacci`. -/
theorem isUVMetaFibonacci_def :
    IsUVMetaFibonacci = fun f : ℕ → ℕ ↦
      ∃ u v c init k,
        1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ k ∧ (∀ i < k, 1 ≤ init i) ∧
          (∀ n : ℕ, k ≤ n → 1 ≤ metaUV u v c init k ((n : ℤ) - u)) ∧
          ∀ n : ℕ, f n = metaUV u v c init k (n : ℤ) := by
  funext f; rw [IsUVMetaFibonacci]

/-- Characterization of `IsUVMetaFibonacci`. -/
theorem isUVMetaFibonacci_iff (f : ℕ → ℕ) :
    IsUVMetaFibonacci f ↔
      ∃ u v c init k,
        1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ k ∧ (∀ i < k, 1 ≤ init i) ∧
          (∀ n : ℕ, k ≤ n → 1 ≤ metaUV u v c init k ((n : ℤ) - u)) ∧
          ∀ n : ℕ, f n = metaUV u v c init k (n : ℤ) := by
  rw [IsUVMetaFibonacci]

/-- Section 1 Question (, `main.tex:101-103`): existence of a `(u, v)`
meta-Fibonacci sequence possessing an arithmetic-progression subsequence that is neither C-finite
(over `ℂ`, hence also over `ℚ` and `ℤ`) nor slow. -/
def MainQuestionProp : Prop :=
  ∃ f : ℕ → ℕ, IsUVMetaFibonacci f ∧
    ∃ d e : ℕ, 1 ≤ d ∧
      ¬ LinearRecurrence.IsCFinite (fun n : ℕ ↦ (f (d * n + e) : ℂ)) ∧
      ¬ IsSlow (fun n : ℕ ↦ f (d * n + e))

/-- Definitional unfolding of `MainQuestionProp`. -/
theorem mainQuestionProp_def :
    MainQuestionProp =
      (∃ f : ℕ → ℕ, IsUVMetaFibonacci f ∧
        ∃ d e : ℕ, 1 ≤ d ∧
          ¬ LinearRecurrence.IsCFinite (fun n : ℕ ↦ (f (d * n + e) : ℂ)) ∧
          ¬ IsSlow (fun n : ℕ ↦ f (d * n + e))) := by
  rw [MainQuestionProp]

private def metaMultiUVNat (u v : List ℕ) (c : ℕ) (init : ℕ → ℕ) (k m : ℕ) : ℕ :=
  Nat.lt_wfRel.wf.fix
    (fun m ih ↦
      if m < max 1 k then init m
      else
        (u.map fun i ↦
          let prev :=
            if h1 : m < max 1 i then c
            else ih (m - max 1 i) (Nat.sub_lt_of_pos_le (by omega) (Nat.not_lt.mp h1))
          let step := max 1 prev
          if h2 : m < step then c
          else ih (m - step) (Nat.sub_lt_of_pos_le (by omega) (Nat.not_lt.mp h2))).sum +
        (v.map fun j ↦
          if h3 : m < max 1 j then c
          else ih (m - max 1 j) (Nat.sub_lt_of_pos_le (by omega) (Nat.not_lt.mp h3))).sum)
    m

private lemma metaMultiUVNat_eq (u v : List ℕ) (c : ℕ) (init : ℕ → ℕ) (k m : ℕ) :
    metaMultiUVNat u v c init k m =
      if m < max 1 k then init m
      else
        (u.map fun i ↦
          let prev := if m < max 1 i then c else metaMultiUVNat u v c init k (m - max 1 i)
          let step := max 1 prev
          if m < step then c else metaMultiUVNat u v c init k (m - step)).sum +
        (v.map fun j ↦
          if m < max 1 j then c else metaMultiUVNat u v c init k (m - max 1 j)).sum := by
  rw [metaMultiUVNat, WellFounded.fix_eq]
  rfl

/-- Multi-term meta-Fibonacci sequence `w : ℤ → ℕ` (`main.tex:867`) defined by `w(n) = c` for
`n < 0`, `w(n) = init n.toNat` for `0 ≤ n < max 1 k`, and
`w(n) = ∑ i ∈ u, w(n - max 1 (w(n - max 1 i))) + ∑ j ∈ v, w(n - max 1 j)` for `n ≥ max 1 k`. -/
def metaMultiUV (u v : List ℕ) (c : ℕ) (init : ℕ → ℕ) (k : ℕ) (n : ℤ) : ℕ :=
  if n < 0 then c else metaMultiUVNat u v c init k n.toNat

private lemma metaMultiUV_sub_nat (u v : List ℕ) (c : ℕ) (init : ℕ → ℕ) (k m d : ℕ) :
    metaMultiUV u v c init k ((m : ℤ) - d) =
      if m < d then c else metaMultiUVNat u v c init k (m - d) := by
  by_cases h : m < d
  · rw [ite_eq_left h, metaMultiUV, ite_eq_left (by omega : (m : ℤ) - d < 0)]
  · rw [ite_eq_right h, metaMultiUV, ite_eq_right (by omega : ¬ (m : ℤ) - d < 0),
      show ((m : ℤ) - d).toNat = m - d by omega]

/-- Unfolding identity for `metaMultiUV`. -/
theorem metaMultiUV_def (u v : List ℕ) (c : ℕ) (init : ℕ → ℕ) (k : ℕ) (n : ℤ) :
    metaMultiUV u v c init k n =
      if n < 0 then c
      else if n < ((max 1 k : ℕ) : ℤ) then init n.toNat
      else
        (u.map fun i : ℕ ↦
          metaMultiUV u v c init k
            (n - ((max 1 (metaMultiUV u v c init k (n - ((max 1 i : ℕ) : ℤ))) : ℕ) : ℤ))).sum +
        (v.map fun j : ℕ ↦
          metaMultiUV u v c init k (n - ((max 1 j : ℕ) : ℤ))).sum := by
  by_cases hn0 : n < 0
  · rw [ite_eq_left hn0, metaMultiUV, ite_eq_left hn0]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.not_lt.mp hn0)
    rw [ite_eq_right hn0]
    by_cases hmk : (m : ℤ) < ((max 1 k : ℕ) : ℤ)
    · rw [ite_eq_left hmk, metaMultiUV, ite_eq_right hn0, Int.toNat_natCast,
        metaMultiUVNat_eq, ite_eq_left (by omega : m < max 1 k)]
    · rw [ite_eq_right hmk, metaMultiUV, ite_eq_right hn0, Int.toNat_natCast,
        metaMultiUVNat_eq, ite_eq_right (by omega : ¬ m < max 1 k)]
      simp only [metaMultiUV_sub_nat]

/-- For `n < 0`, `metaMultiUV u v c init k n = c`. -/
@[simp, grind =]
theorem metaMultiUV_of_neg (u v : List ℕ) (c : ℕ) (init : ℕ → ℕ) (k : ℕ) {n : ℤ} (hn : n < 0) :
    metaMultiUV u v c init k n = c := by
  rw [metaMultiUV_def, ite_eq_left hn]

/-- For `0 ≤ n < k`, `metaMultiUV u v c init k n = init n.toNat`. -/
@[simp, grind =]
theorem metaMultiUV_of_nonneg_lt (u v : List ℕ) (c : ℕ) (init : ℕ → ℕ) (k : ℕ) {n : ℤ}
    (hn0 : 0 ≤ n) (hnk : n < (k : ℤ)) :
    metaMultiUV u v c init k n = init n.toNat := by
  have hmax : n < ((max 1 k : ℕ) : ℤ) := lt_of_lt_of_le hnk (by exact_mod_cast le_max_right 1 k)
  rw [metaMultiUV_def, ite_eq_right (by omega), ite_eq_left hmax]

/-- Guarded recurrence for `metaMultiUV` when all shifts in `u, v` are `≥ 1` and `n ≥ k ≥ 1`. -/
theorem metaMultiUV_ge {u v : List ℕ} (hu : ∀ i ∈ u, 1 ≤ i) (hv : ∀ j ∈ v, 1 ≤ j) (c : ℕ)
    (init : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) {n : ℤ} (hn0 : 0 ≤ n) (hnk : (k : ℤ) ≤ n) :
    metaMultiUV u v c init k n =
      (u.map fun i : ℕ ↦
        metaMultiUV u v c init k
          (n - ((max 1 (metaMultiUV u v c init k (n - (i : ℤ))) : ℕ) : ℤ))).sum +
      (v.map fun j : ℕ ↦
        metaMultiUV u v c init k (n - (j : ℤ))).sum := by
  rw [metaMultiUV_def, ite_eq_right (by omega), max_eq_right hk, ite_eq_right (by omega)]
  congr 1
  · congr 1; apply List.map_congr_left; intro i hi; rw [max_eq_right (hu i hi)]
  · congr 1; apply List.map_congr_left; intro j hj; rw [max_eq_right (hv j hj)]

/-- Question 7.1 (, `main.tex:852-854`): is every positive-valued
`ℤ`-linear combination of `(u, v)` meta-Fibonacci sequences again a `(u, v)` meta-Fibonacci
sequence? -/
def LinearCombinationQuestionProp : Prop :=
  ∀ (m : ℕ) (coeff : Fin m → ℤ) (g : Fin m → ℕ → ℕ) (f : ℕ → ℕ),
    (∀ i, IsUVMetaFibonacci (g i)) →
    (∀ n, 1 ≤ f n) →
    (∀ n, (f n : ℤ) = ∑ i : Fin m, coeff i * (g i n : ℤ)) →
    IsUVMetaFibonacci f

/-- Definitional unfolding of `LinearCombinationQuestionProp`. -/
theorem linearCombinationQuestionProp_def :
    LinearCombinationQuestionProp =
      (∀ (m : ℕ) (coeff : Fin m → ℤ) (g : Fin m → ℕ → ℕ) (f : ℕ → ℕ),
        (∀ i, IsUVMetaFibonacci (g i)) →
        (∀ n, 1 ≤ f n) →
        (∀ n, (f n : ℤ) = ∑ i : Fin m, coeff i * (g i n : ℤ)) →
        IsUVMetaFibonacci f) := by
  rw [LinearCombinationQuestionProp]

/-- Question 7.2 (`main.tex:859-861`): can `(bin(n))_{n ∈ ℕ}` be realized as a subsequence of
a `(u, v)` meta-Fibonacci sequence along an arithmetic progression? -/
def BinSubseqMetaQuestionProp : Prop :=
  ∃ f : ℕ → ℕ, IsUVMetaFibonacci f ∧
    ∃ d e : ℕ, 1 ≤ d ∧ ∀ n : ℕ, Nat.binaryPartition n = f (d * n + e)

/-- Definitional unfolding of `BinSubseqMetaQuestionProp`. -/
theorem binSubseqMetaQuestionProp_def :
    BinSubseqMetaQuestionProp =
      (∃ f : ℕ → ℕ, IsUVMetaFibonacci f ∧
        ∃ d e : ℕ, 1 ≤ d ∧ ∀ n : ℕ, Nat.binaryPartition n = f (d * n + e)) := by
  rw [BinSubseqMetaQuestionProp]

/-- Question 7.3 (`main.tex:865-869`): can `(bin(n))_{n ∈ ℕ}` be realized as an arithmetic-
progression subsequence of a non-dying multi-term `(uᵢ, vⱼ)` meta-Fibonacci sequence
`metaMultiUV`? -/
def BinSubseqMultiMetaQuestionProp : Prop :=
  ∃ (u v : List ℕ) (c : ℕ) (init : ℕ → ℕ) (k d e : ℕ),
    u ≠ [] ∧ v ≠ [] ∧ (∀ i ∈ u, 1 ≤ i) ∧ (∀ j ∈ v, 1 ≤ j) ∧
      1 ≤ k ∧ (∀ i < k, 1 ≤ init i) ∧
      (∀ n : ℕ, k ≤ n → ∀ i ∈ u, 1 ≤ metaMultiUV u v c init k ((n : ℤ) - i)) ∧
      1 ≤ d ∧
      ∀ n : ℕ, Nat.binaryPartition n = metaMultiUV u v c init k (d * n + e : ℤ)

/-- Definitional unfolding of `BinSubseqMultiMetaQuestionProp`. -/
theorem binSubseqMultiMetaQuestionProp_def :
    BinSubseqMultiMetaQuestionProp =
      (∃ (u v : List ℕ) (c : ℕ) (init : ℕ → ℕ) (k d e : ℕ),
        u ≠ [] ∧ v ≠ [] ∧ (∀ i ∈ u, 1 ≤ i) ∧ (∀ j ∈ v, 1 ≤ j) ∧
          1 ≤ k ∧ (∀ i < k, 1 ≤ init i) ∧
          (∀ n : ℕ, k ≤ n → ∀ i ∈ u, 1 ≤ metaMultiUV u v c init k ((n : ℤ) - i)) ∧
          1 ≤ d ∧
          ∀ n : ℕ,
            Nat.binaryPartition n = metaMultiUV u v c init k (d * n + e : ℤ)) := by
  rw [BinSubseqMultiMetaQuestionProp]

/-- Question 7.4 (`main.tex:873-875`): for a positive integer `m : ℕ+`, is
`(h_{1,1}(n) mod m)_{n ∈ ℕ}` a `2`-automatic sequence? -/
def H11ModAutomaticQuestionProp (m : ℕ+) : Prop :=
  TauCeti.IsAutomatic 2 fun n : ℕ ↦ metaH 1 1 (n : ℤ) % (m : ℕ)

/-- Definitional unfolding of `H11ModAutomaticQuestionProp`. -/
theorem h11ModAutomaticQuestionProp_def :
    H11ModAutomaticQuestionProp =
      fun m : ℕ+ ↦ TauCeti.IsAutomatic 2 fun n : ℕ ↦ metaH 1 1 (n : ℤ) % (m : ℕ) := by
  funext m; rw [H11ModAutomaticQuestionProp]

/-- Characterization of `H11ModAutomaticQuestionProp`. -/
theorem h11ModAutomaticQuestionProp_iff (m : ℕ+) :
    H11ModAutomaticQuestionProp m ↔
      TauCeti.IsAutomatic 2 fun n : ℕ ↦ metaH 1 1 (n : ℤ) % (m : ℕ) := by
  rw [H11ModAutomaticQuestionProp]

/-- Increasing enumeration `uᵢ(n)` of indices `m : ℕ` where `rMod2 m = i` (`main.tex:886-888`). -/
noncomputable def rFiberEnum (i : ZMod 2) : ℕ → ℕ :=
  Nat.nth fun n ↦ rMod2 n = i

/-- Definitional unfolding of `rFiberEnum`. -/
theorem rFiberEnum_def :
    rFiberEnum = fun i : ZMod 2 ↦ Nat.nth fun n ↦ rMod2 n = i := by
  funext i; rw [rFiberEnum]

/-- Evaluation formula for `rFiberEnum`. -/
@[simp]
theorem rFiberEnum_apply (i : ZMod 2) (n : ℕ) :
    rFiberEnum i n = Nat.nth (fun m ↦ rMod2 m = i) n := by
  rw [rFiberEnum_def]

private lemma h11_two_mul_ge_and_odd :
    ∀ n : ℕ, 2 * n ≤ metaH 1 1 (2 * n : ℤ) ∧ metaH 1 1 (2 * n + 1 : ℤ) = n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · have h2 : metaH 1 1 2 = 2 := by
        simpa using metaH_add_two (a := 1) (b := 1) le_rfl le_rfl 0
      have h3 : metaH 1 1 3 = 2 := by
        have h := metaH_add_two (a := 1) (b := 1) le_rfl le_rfl 1
        simpa [h2] using h
      exact ⟨by simpa using h2.ge, by simpa using h3⟩
    · have hrec_e := metaH_add_two (a := 1) (b := 1) le_rfl le_rfl (2 * (n + 1))
      have hodd_prev := (ih (n + 1) (by omega)).2
      have heven_prev := (ih (n + 1) (by omega)).1
      rw [show ((2 * (n + 1) : ℕ) : ℤ) + 1 = 2 * ((n + 1 : ℕ) : ℤ) + 1 by omega,
        show ((2 * (n + 1) : ℕ) : ℤ) + 2 = 2 * ((n + 2 : ℕ) : ℤ) by omega,
        show ((2 * (n + 1) : ℕ) : ℤ) = 2 * ((n + 1 : ℕ) : ℤ) by omega, hodd_prev] at hrec_e
      rw [show 2 * ((n + 2 : ℕ) : ℤ) - ((n + 1 + 1 : ℕ) : ℤ) = ((n + 2 : ℕ) : ℤ) by omega]
        at hrec_e
      have heven : 2 * (n + 2) ≤ metaH 1 1 (2 * ((n + 2 : ℕ) : ℤ)) := by
        rcases Nat.even_or_odd (n + 2) with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hge := (ih m (by omega)).1
          conv_rhs at hrec_e => rw [show ((n + 2 : ℕ) : ℤ) = 2 * (m : ℤ) by omega]
          omega
        · have heq := (ih m (by omega)).2
          conv_rhs at hrec_e => rw [show ((n + 2 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 by omega, heq]
          omega
      have hrec_o := metaH_add_two (a := 1) (b := 1) le_rfl le_rfl (2 * (n + 1) + 1)
      rw [show ((2 * (n + 1) + 1 : ℕ) : ℤ) + 1 = 2 * ((n + 2 : ℕ) : ℤ) by omega,
        show ((2 * (n + 1) + 1 : ℕ) : ℤ) + 2 = 2 * ((n + 2 : ℕ) : ℤ) + 1 by omega,
        show ((2 * (n + 1) + 1 : ℕ) : ℤ) = 2 * ((n + 1 : ℕ) : ℤ) + 1 by omega, hodd_prev]
        at hrec_o
      have hone : metaH 1 1 (2 * ((n + 2 : ℕ) : ℤ) + 1 -
          (metaH 1 1 (2 * ((n + 2 : ℕ) : ℤ)) : ℤ)) = 1 := by
        rcases le_or_gt (2 * ((n + 2 : ℕ) : ℤ) + 1 -
            (metaH 1 1 (2 * ((n + 2 : ℕ) : ℤ)) : ℤ)) 0 with h0 | h1
        · exact metaH_of_le_zero 1 1 h0
        · rw [show 2 * ((n + 2 : ℕ) : ℤ) + 1 - (metaH 1 1 (2 * ((n + 2 : ℕ) : ℤ)) : ℤ) = 1
            by omega, metaH_one]
      rw [hone] at hrec_o
      rw [show (n + 1 + 1 : ℕ) = n + 2 from rfl]
      exact ⟨heven, by omega⟩

/-- Both parity fibers `{n : ℕ | rMod2 n = i}` (`i : ZMod 2`) are infinite. -/
theorem rMod2_fiber_infinite (i : ZMod 2) : (Set.ofPred fun n ↦ rMod2 n = i).Infinite := by
  have hi : i = 0 ∨ i = 1 := by
    rcases i with ⟨v, hv⟩
    interval_cases v <;> [left; right] <;> rfl
  rcases hi with rfl | rfl
  · refine (Set.infinite_range_of_injective (f := fun n ↦ 4 * n + 3)
        (fun a b h ↦ by dsimp at h; omega)).mono ?_
    rintro _ ⟨n, rfl⟩
    change rMod2 (4 * n + 3) = 0
    rw [rMod2_def, show ((4 * n + 3 : ℕ) : ℤ) = 2 * ((2 * n + 1 : ℕ) : ℤ) + 1 by omega,
      (h11_two_mul_ge_and_odd (2 * n + 1)).2, show (2 * n + 1 + 1 : ℕ) = 2 * (n + 1) by omega]
    push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
  · refine (Set.infinite_range_of_injective (f := fun n ↦ 4 * n + 1)
        (fun a b h ↦ by dsimp at h; omega)).mono ?_
    rintro _ ⟨n, rfl⟩
    change rMod2 (4 * n + 1) = 1
    rw [rMod2_def, show ((4 * n + 1 : ℕ) : ℤ) = 2 * ((2 * n : ℕ) : ℤ) + 1 by omega,
      (h11_two_mul_ge_and_odd (2 * n)).2]
    push_cast; rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]

/-- `rFiberEnum i` is strictly increasing for each `i : ZMod 2`. -/
theorem rFiberEnum_strictMono (i : ZMod 2) : StrictMono (rFiberEnum i) :=
  Nat.nth_strictMono (rMod2_fiber_infinite i)

/-- Every value `rFiberEnum i n` satisfies `rMod2 (rFiberEnum i n) = i`. -/
theorem rMod2_rFiberEnum (i : ZMod 2) (n : ℕ) : rMod2 (rFiberEnum i n) = i :=
  Nat.nth_mem_of_infinite (rMod2_fiber_infinite i) n

/-- Question 7.5 (`main.tex:886-888`, with Section 2 convention `k ≥ 2`): is the fiber
enumeration `rFiberEnum i` (`uᵢ`) `k`-regular for some `k ≥ 2`? -/
def RFiberRegularQuestionProp (i : ZMod 2) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ TauCeti.IsKRegular ℤ k fun n ↦ (rFiberEnum i n : ℤ)

/-- Definitional unfolding of `RFiberRegularQuestionProp`. -/
theorem rFiberRegularQuestionProp_def :
    RFiberRegularQuestionProp = fun i : ZMod 2 ↦
      ∃ k : ℕ, 2 ≤ k ∧ TauCeti.IsKRegular ℤ k fun n ↦ (rFiberEnum i n : ℤ) := by
  funext i; rw [RFiberRegularQuestionProp]

/-- Characterization of `RFiberRegularQuestionProp`. -/
theorem rFiberRegularQuestionProp_iff (i : ZMod 2) :
    RFiberRegularQuestionProp i ↔
      ∃ k : ℕ, 2 ≤ k ∧ TauCeti.IsKRegular ℤ k fun n ↦ (rFiberEnum i n : ℤ) := by
  rw [RFiberRegularQuestionProp]

end OpenQuestions

/-! ### Section 7: `u = 2, v = 1, k = 2` characterization, Erratum 3, and `u = 1, v = 3` -/

section Section7Examples

private lemma u2v1_zero (a b : ℕ) : metaUVLeZero 2 1 a (fun _ ↦ b) 2 0 = a :=
  metaUVLeZero_of_le_zero _ _ _ _ (by omega) le_rfl

private lemma u2v1_one (a b : ℕ) : metaUVLeZero 2 1 a (fun _ ↦ b) 2 1 = b :=
  metaUVLeZero_of_one_le_lt _ _ _ _ _ le_rfl (by omega)

private lemma u2v1_step {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {n : ℕ} (hn : 2 ≤ n) :
    metaUVLeZero 2 1 a (fun _ ↦ b) 2 (n : ℤ) =
      metaUVLeZero 2 1 a (fun _ ↦ b) 2
          ((n : ℤ) - metaUVLeZero 2 1 a (fun _ ↦ b) 2 ((n - 2 : ℕ) : ℤ)) +
        metaUVLeZero 2 1 a (fun _ ↦ b) 2 ((n - 1 : ℕ) : ℤ) := by
  have h := metaUVLeZero_rec (u := 2) (v := 1) (a₀ := a) ha (by omega) le_rfl (fun _ ↦ b)
    (k := 2) (by omega) (fun _ _ _ ↦ hb) (n := (n : ℤ)) (by omega)
  rwa [show (n : ℤ) - (2 : ℕ) = ((n - 2 : ℕ) : ℤ) by omega,
    show (n : ℤ) - (1 : ℕ) = ((n - 1 : ℕ) : ℤ) by omega] at h

private lemma u2v1_step_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {n : ℕ} (hn : 2 ≤ n)
    (hle : n ≤ metaUVLeZero 2 1 a (fun _ ↦ b) 2 ((n - 2 : ℕ) : ℤ)) :
    metaUVLeZero 2 1 a (fun _ ↦ b) 2 (n : ℤ) =
      a + metaUVLeZero 2 1 a (fun _ ↦ b) 2 ((n - 1 : ℕ) : ℤ) := by
  rw [u2v1_step ha hb hn, metaUVLeZero_of_le_zero _ _ _ _ (by omega) (by omega)]

/-- Item 1 (`main.tex:910`): for `u = 2, v = 1, k = 2`, `a = 1`, and `b ∈ {1, 2}`,
`f(n) = n + b + 1` for all `n ≥ 4`. -/
theorem u2v1_one_one_or_two_eq {b : ℕ} (hb : b = 1 ∨ b = 2) :
    ∀ n : ℕ, 4 ≤ n → metaUVLeZero 2 1 1 (fun _ ↦ b) 2 (n : ℤ) = n + b + 1 := by
  rcases hb with rfl | rfl
  · have h2 : metaUVLeZero 2 1 1 (fun _ ↦ 1) 2 2 = 2 := by
      simpa [u2v1_zero, u2v1_one] using u2v1_step (a := 1) (b := 1) le_rfl le_rfl (n := 2) le_rfl
    have h3 : metaUVLeZero 2 1 1 (fun _ ↦ 1) 2 3 = 4 := by
      simpa [u2v1_one, h2] using u2v1_step (a := 1) (b := 1) le_rfl le_rfl (n := 3) (by omega)
    have h4 : metaUVLeZero 2 1 1 (fun _ ↦ 1) 2 4 = 6 := by
      simpa [h2, h3] using u2v1_step (a := 1) (b := 1) le_rfl le_rfl (n := 4) (by omega)
    intro n hn; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases (by omega : n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | hn6
      · exact h4
      · simpa [h3, h4, u2v1_one] using u2v1_step (a := 1) (b := 1) le_rfl le_rfl (n := 5) (by omega)
      · have ih2 := ih (n - 2) (by omega) (by omega)
        rw [u2v1_step_le le_rfl le_rfl (by omega) (by omega), ih (n - 1) (by omega) (by omega)]
        omega
  · have h2 : metaUVLeZero 2 1 1 (fun _ ↦ 2) 2 2 = 4 := by
      simpa [u2v1_zero, u2v1_one] using
        u2v1_step (a := 1) (b := 2) le_rfl (by omega) (n := 2) le_rfl
    have h3 : metaUVLeZero 2 1 1 (fun _ ↦ 2) 2 3 = 6 := by
      simpa [u2v1_one, h2] using
        u2v1_step (a := 1) (b := 2) le_rfl (by omega) (n := 3) (by omega)
    intro n hn; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases (by omega : n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | hn6
      · rw [u2v1_step_le le_rfl (by omega) (by omega) (by simpa using h2.ge),
          show ((4 - 1 : ℕ) : ℤ) = 3 from rfl, h3]
      · have ih4 := ih 4 (by omega) (by omega)
        rw [u2v1_step_le le_rfl (by omega) (by omega)
          (by rw [show ((5 - 2 : ℕ) : ℤ) = 3 from rfl, h3]; omega)]
        simpa using congrArg (1 + ·) ih4
      · have ih2 := ih (n - 2) (by omega) (by omega)
        rw [u2v1_step_le le_rfl (by omega) (by omega) (by omega),
          ih (n - 1) (by omega) (by omega)]
        omega

/-- Item 2 (`main.tex:911`): for `u = 2, v = 1, k = 2`, `a = 1`, and `3 ≤ b`,
`f(n) = n + 2 * b - 2` for all `n ≥ 4`. -/
theorem u2v1_one_ge_three_eq {b : ℕ} (hb : 3 ≤ b) :
    ∀ n : ℕ, 4 ≤ n → metaUVLeZero 2 1 1 (fun _ ↦ b) 2 (n : ℤ) = n + 2 * b - 2 := by
  have hb1 : 1 ≤ b := by omega
  have h2 : metaUVLeZero 2 1 1 (fun _ ↦ b) 2 2 = 2 * b := by
    simpa [u2v1_zero, u2v1_one, two_mul] using
      u2v1_step (a := 1) (b := b) le_rfl hb1 (n := 2) le_rfl
  have hge3 : ∀ n : ℕ, 3 ≤ n → metaUVLeZero 2 1 1 (fun _ ↦ b) 2 (n : ℤ) = n + 2 * b - 2 := by
    intro n hn; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases (by omega : n = 3 ∨ n = 4 ∨ 5 ≤ n) with rfl | rfl | hn5
      · rw [u2v1_step_le le_rfl hb1 (by omega) (by simpa [u2v1_one] using hb),
          show ((3 - 1 : ℕ) : ℤ) = 2 from rfl, h2]; omega
      · rw [u2v1_step_le le_rfl hb1 (by omega) (by simpa [h2] using by omega),
          ih 3 (by omega) (by omega)]; omega
      · have ih2 := ih (n - 2) (by omega) (by omega)
        rw [u2v1_step_le le_rfl hb1 (by omega) (by omega), ih (n - 1) (by omega) (by omega)]
        omega
  exact fun n hn ↦ hge3 n (by omega)

/-- Item 3 valid case (`main.tex:912`): for `u = 2, v = 1, k = 2`, `a = 2`, `b = 1`,
`f(n) = 2 * n - 1` for all `n ≥ 4`. -/
theorem u2v1_two_one_eq :
    ∀ n : ℕ, 4 ≤ n → metaUVLeZero 2 1 2 (fun _ ↦ 1) 2 (n : ℤ) = 2 * n - 1 := by
  have h2 : metaUVLeZero 2 1 2 (fun _ ↦ 1) 2 2 = 3 := by
    simpa [u2v1_zero, u2v1_one] using u2v1_step (a := 2) (b := 1) (by omega) le_rfl (n := 2) le_rfl
  have h3 : metaUVLeZero 2 1 2 (fun _ ↦ 1) 2 3 = 6 := by
    simpa [u2v1_one, h2] using u2v1_step (a := 2) (b := 1) (by omega) le_rfl (n := 3) (by omega)
  intro n hn; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases (by omega : n = 4 ∨ n = 5 ∨ 6 ≤ n) with rfl | rfl | hn6
    · simpa [h2, h3, u2v1_one] using
        u2v1_step (a := 2) (b := 1) (by omega) le_rfl (n := 4) (by omega)
    · rw [u2v1_step_le (by omega) le_rfl (by omega) (by simp [h3]), ih 4 (by omega) (by omega)]
    · have ih2 := ih (n - 2) (by omega) (by omega)
      rw [u2v1_step_le (by omega) le_rfl (by omega) (by omega), ih (n - 1) (by omega) (by omega)]
      omega

/-- Erratum 3 repair (`main.tex:912`): for `u = 2, v = 1, k = 2`, `a = 2`, `b = 2`,
`f(n) = 2 * n` for all `n ≥ 2` (in fact for `n ≥ 1`). -/
theorem u2v1_2_2_eq :
    ∀ n : ℕ, 2 ≤ n → metaUVLeZero 2 1 2 (fun _ ↦ 2) 2 (n : ℤ) = 2 * n := by
  have hge1 : ∀ n : ℕ, 1 ≤ n → metaUVLeZero 2 1 2 (fun _ ↦ 2) 2 (n : ℤ) = 2 * n := by
    intro n hn; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | hn4
      · exact u2v1_one 2 2
      · simpa [u2v1_zero, u2v1_one] using
          u2v1_step (a := 2) (b := 2) (by omega) (by omega) (n := 2) le_rfl
      · have ih2 : metaUVLeZero 2 1 2 (fun _ ↦ 2) 2 2 = 4 := ih 2 (by omega) (by omega)
        simpa [u2v1_one, ih2] using
          u2v1_step (a := 2) (b := 2) (by omega) (by omega) (n := 3) (by omega)
      · have ih2 := ih (n - 2) (by omega) (by omega)
        rw [u2v1_step_le (by omega) (by omega) (by omega) (by omega),
          ih (n - 1) (by omega) (by omega)]
        omega
  exact fun n hn ↦ hge1 n (by omega)

/-- Erratum 3 counterexample (`main.tex:912`): for `u = 2, v = 1, k = 2`, `a = 2`, `b = 2`,
the claimed formula `2 * n - b` fails at `n = 4` (`f(4) = 8 ≠ 6`). -/
theorem u2v1_2_2_counterexample :
    metaUVLeZero 2 1 2 (fun _ ↦ 2) 2 4 ≠ 2 * 4 - 2 := by
  have h := u2v1_2_2_eq 4 (by omega)
  norm_num at h; omega

/-- Item 4 (`main.tex:913`): for `u = 2, v = 1, k = 2`, `2 ≤ a`, and `3 ≤ b`,
`f(n) = a * n + b - a` for all `n ≥ 4` (in fact for `n ≥ 1`). -/
theorem u2v1_ge_two_ge_three_eq {a b : ℕ} (ha : 2 ≤ a) (hb : 3 ≤ b) :
    ∀ n : ℕ, 4 ≤ n → metaUVLeZero 2 1 a (fun _ ↦ b) 2 (n : ℤ) = a * n + b - a := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hge1 : ∀ n : ℕ, 1 ≤ n → metaUVLeZero 2 1 a (fun _ ↦ b) 2 (n : ℤ) = a * n + b - a := by
    intro n hn; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | hn4
      · rw [show ((1 : ℕ) : ℤ) = 1 from rfl, u2v1_one]; omega
      · rw [u2v1_step_le ha1 hb1 (by omega) (by simpa [u2v1_zero] using ha),
          show ((2 - 1 : ℕ) : ℤ) = 1 from rfl, u2v1_one]; omega
      · rw [u2v1_step_le ha1 hb1 (by omega) (by simpa [u2v1_one] using hb),
          ih 2 (by omega) (by omega)]
        have ha2 : a ≤ a * 2 := by omega
        omega
      · have ih2 := ih (n - 2) (by omega) (by omega)
        have hmul1 : a * (n - 2) = a * (n - 3) + a := by
          conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, Nat.mul_succ]
        have hmul2 : 2 * (n - 3) ≤ a * (n - 3) := Nat.mul_le_mul_right (n - 3) ha
        rw [u2v1_step_le ha1 hb1 (by omega) (by omega), ih (n - 1) (by omega) (by omega)]
        have hmul3 : a * n = a * (n - 1) + a := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.mul_succ]
        have ha_le : a ≤ a * (n - 1) := Nat.le_mul_of_pos_right a (by omega)
        omega
  exact fun n hn ↦ hge1 n (by omega)

private def u1v3Get8 (a b c d e g h k : ℕ) : ℕ → ℕ
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => g | 6 => h | _ => k

private def u1v3Block (i : ℕ) : ℕ :=
  match i / 8 with
  | 0 => u1v3Get8 1 1 2 2 3 4 4 5 (i % 8)
  | 1 => u1v3Get8 6 6 8 8 9 11 10 13 (i % 8)
  | 2 => u1v3Get8 13 13 17 15 17 20 17 21 (i % 8)
  | 3 => u1v3Get8 22 19 26 23 23 30 24 28 (i % 8)
  | 4 => u1v3Get8 33 25 34 34 27 42 35 30 (i % 8)
  | 5 => u1v3Get8 50 36 34 56 37 40 60 38 (i % 8)
  | 6 => u1v3Get8 48 61 39 57 62 40 67 63 (i % 8)
  | 7 => u1v3Get8 41 80 64 42 97 65 43 114 (i % 8)
  | 8 => u1v3Get8 66 44 131 67 45 153 68 47 (i % 8)
  | 9 => u1v3Get8 172 69 51 194 70 56 211 71 (i % 8)
  | 10 => u1v3Get8 62 226 72 70 236 73 81 240 (i % 8)
  | 11 => u1v3Get8 74 94 241 75 107 242 76 122 (i % 8)
  | 12 => u1v3Get8 243 77 142 244 78 163 245 79 (i % 8)
  | 13 => u1v3Get8 182 246 80 205 247 81 235 248 (i % 8)
  | 14 => u1v3Get8 82 263 249 83 288 250 84 322 (i % 8)
  | 15 => u1v3Get8 251 85 364 252 86 394 253 87 (i % 8)
  | 16 => u1v3Get8 430 254 88 486 255 89 526 256 (i % 8)
  | 17 => u1v3Get8 90 564 257 91 625 258 92 682 (i % 8)
  | 18 => u1v3Get8 259 93 722 260 94 785 261 95 (i % 8)
  | 19 => u1v3Get8 865 262 96 907 263 97 972 264 (i % 8)
  | 20 => u1v3Get8 98 1086 265 99 1130 266 100 1197 (i % 8)
  | 21 => u1v3Get8 267 101 1350 268 102 1397 269 103 (i % 8)
  | 22 => u1v3Get8 1466 270 104 1660 271 105 1716 272 (i % 8)
  | 23 => u1v3Get8 106 1787 273 107 2013 274 108 2083 (i % 8)
  | 24 => u1v3Get8 275 109 2156 276 110 2396 277 111 (i % 8)
  | 25 => u1v3Get8 2490 278 112 2565 279 113 2807 280 (i % 8)
  | 26 => u1v3Get8 114 2929 281 115 3006 282 116 3250 (i % 8)
  | 27 => u1v3Get8 283 117 3413 284 118 3492 285 119 (i % 8)
  | 28 => u1v3Get8 3738 286 120 3943 287 121 4024 288 (i % 8)
  | 29 => u1v3Get8 122 4272 289 123 4535 290 124 4618 (i % 8)
  | 30 => u1v3Get8 291 125 4868 292 126 5190 293 127 (i % 8)
  | 31 => u1v3Get8 5275 294 128 5527 295 129 5921 296 (i % 8)
  | 32 => u1v3Get8 130 6008 297 131 6262 298 132 6748 (i % 8)
  | 33 => u1v3Get8 299 133 6837 300 134 7093 301 135 (i % 8)
  | 34 => u1v3Get8 7657 302 136 7748 303 137 8006 304 (i % 8)
  | 35 => u1v3Get8 138 8688 305 139 8781 306 140 9041 (i % 8)
  | 36 => u1v3Get8 307 141 9826 308 142 9921 309 143 (i % 8)
  | 37 => u1v3Get8 10183 310 144 11090 311 145 11187 312 (i % 8)
  | 38 => u1v3Get8 146 11451 313 147 12537 314 148 12636 (i % 8)
  | 39 => u1v3Get8 315 149 12902 316 150 14099 317 152 (i % 8)
  | 40 => u1v3Get8 14366 318 155 14633 319 159 15830 320 (i % 8)
  | 41 => u1v3Get8 165 16960 321 173 17224 322 182 17486 (i % 8)
  | 42 => u1v3Get8 323 192 18208 324 205 18298 325 222 (i % 8)
  | 43 => u1v3Get8 18662 326 239 18909 327 256 18985 328 (i % 8)
  | 44 => u1v3Get8 278 19179 329 304 19241 330 327 19274 (i % 8)
  | 45 => u1v3Get8 331 351 19282 332 384 19283 0 0 (i % 8)
  | _ => 0

private def u1v3Get (z : ℤ) : ℕ := if z ≤ 0 then 1 else u1v3Block z.toNat

private lemma u1v3Block_spec :
    ∀ (a : Fin 6) (b : Fin 64), let i := a.1 * 64 + b.1; i < 366 →
      u1v3Block i = if i < 2 then 1 else
        u1v3Get ((i : ℤ) - u1v3Get ((i : ℤ) - 1)) + u1v3Get ((i : ℤ) - 3) := by
  decide

private lemma u1v3_eq_block {i : ℕ} (hi : i < 366) :
    metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (i : ℤ) = u1v3Block i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hsp := u1v3Block_spec ⟨i / 64, by omega⟩ ⟨i % 64, Nat.mod_lt _ (by omega)⟩
    have hi_eq : i / 64 * 64 + i % 64 = i := by omega
    dsimp only at hsp
    rw [hi_eq] at hsp
    have hsp' := hsp hi
    by_cases hi2 : i < 2
    · rw [ite_eq_left hi2] at hsp'
      rw [hsp']
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact metaUVLeZero_of_le_zero _ _ _ _ (by omega) le_rfl
      · exact metaUVLeZero_of_one_le_lt _ _ _ _ _ le_rfl (by omega)
    · rw [ite_eq_right hi2] at hsp'
      rw [hsp']
      have hrec := metaUVLeZero_rec (u := 1) (v := 3) (a₀ := 1) le_rfl le_rfl (by omega)
        (fun _ ↦ 1) (k := 2) (by omega) (fun _ _ _ ↦ le_rfl) (n := (i : ℤ)) (by omega)
      have eval_get : ∀ z : ℤ, z < (i : ℤ) →
          metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 z = u1v3Get z := fun z hz ↦ by
        by_cases hz0 : z ≤ 0
        · rw [metaUVLeZero_of_le_zero _ _ _ _ (by omega) hz0, u1v3Get, ite_eq_left hz0]
        · have hz_nat : z.toNat < i := by omega
          rw [u1v3Get, ite_eq_right hz0, ← ih z.toNat hz_nat (by omega)]
          simp [Int.toNat_of_nonneg (by omega : 0 ≤ z)]
      have h1 : metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 ((i : ℤ) - 1) = u1v3Get ((i : ℤ) - 1) :=
        eval_get _ (by omega)
      have hpos : 1 ≤ u1v3Get ((i : ℤ) - 1) := by
        rw [← h1]
        exact metaUVLeZero_pos le_rfl le_rfl (by omega) _ (by omega) (fun _ _ _ ↦ le_rfl) _
      rw [hrec, show (i : ℤ) - (1 : ℕ) = (i : ℤ) - 1 by omega,
        show (i : ℤ) - (3 : ℕ) = (i : ℤ) - 3 by omega, h1,
        eval_get ((i : ℤ) - u1v3Get ((i : ℤ) - 1)) (by omega),
        eval_get ((i : ℤ) - 3) (by omega)]

private lemma u1v3_rec {n : ℕ} (hn : 2 ≤ n) :
    metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (n : ℤ) =
      metaUVLeZero 1 3 1 (fun _ ↦ 1) 2
          ((n : ℤ) - metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 ((n : ℤ) - 1)) +
        metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 ((n : ℤ) - 3) := by
  simpa using metaUVLeZero_rec (u := 1) (v := 3) (a₀ := 1) le_rfl le_rfl (by omega)
    (fun _ ↦ 1) (k := 2) (by omega) (fun _ _ _ ↦ le_rfl) (n := (n : ℤ)) (by omega)

private lemma u1v3_pos (z : ℤ) : 1 ≤ metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 z :=
  metaUVLeZero_pos le_rfl le_rfl (by omega) _ (by omega) (fun _ _ _ ↦ le_rfl) z

private lemma u1v3_ge_four_of_five_le {m : ℕ} (hm : 5 ≤ m) :
    4 ≤ metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (m : ℤ) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases (by omega : m = 5 ∨ m = 6 ∨ m = 7 ∨ 8 ≤ m) with rfl | rfl | rfl | hm8
    · rw [u1v3_eq_block (by omega)]; decide
    · rw [u1v3_eq_block (by omega)]; decide
    · rw [u1v3_eq_block (by omega)]; decide
    · have hm3 : 4 ≤ metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 ((m - 3 : ℕ) : ℤ) :=
        ih (m - 3) (by omega) (by omega)
      have hpos := u1v3_pos ((m : ℤ) - metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 ((m : ℤ) - 1))
      rw [u1v3_rec (by omega), show (m : ℤ) - 3 = ((m - 3 : ℕ) : ℤ) by omega]
      omega

/-- Unconditional recurrence on `30 ≤ n ≤ 120` for `u = 1, v = 3, k = 2, a₀ = b = 1`
(`main.tex:920-926`): on this range `f(3n - 1) ≥ 3n`, so `f(3n) = 1 + f(3(n - 1))` matches
`f(2n - 19161) + f(3(n - 1))`. -/
theorem u1v3_three_mul_recurrence_le_120 {n : ℕ} (hn1 : 30 ≤ n) (hn2 : n ≤ 120) :
    metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * n : ℤ) =
      metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (2 * n - 19161 : ℤ) +
        metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * (n - 1) : ℤ) := by
  have hge : ∀ k : Fin 121, 30 ≤ k.1 → 3 * k.1 ≤ u1v3Block (3 * k.1 - 1) := by decide
  have hle : 3 * n ≤ metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 ((3 * n : ℤ) - 1) := by
    rw [show (3 * n : ℤ) - 1 = ((3 * n - 1 : ℕ) : ℤ) by omega, u1v3_eq_block (by omega)]
    exact hge ⟨n, by omega⟩ hn1
  have hrec := u1v3_rec (n := 3 * n) (by omega)
  have hneg1 : (3 * n : ℤ) - metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 ((3 * n : ℤ) - 1) ≤ 0 := by omega
  have hneg2 : (2 * (n : ℤ) - 19161) ≤ 0 := by omega
  rw [Nat.cast_mul, Nat.cast_ofNat] at hrec
  rw [hrec, metaUVLeZero_of_le_zero _ _ _ _ (by omega) hneg1,
    metaUVLeZero_of_le_zero _ _ _ _ (by omega) hneg2,
    show 3 * (n : ℤ) - 3 = 3 * ((n : ℤ) - 1) by omega]

/-- Bounded-prefix conditional reduction for `u = 1, v = 3, k = 2, a₀ = b = 1`
(`main.tex:920-923`): for any `N : ℕ`, if `f(3k + 2) = k + 19162` on `120 ≤ k < N` (witnessed
non-vacuously up to `N = 9584` by `u1v3_prefix_holds_9584`), then
`f(3n) = f(2n - 19161) + f(3(n - 1))` holds for all `30 ≤ n ≤ N` (`30 ≤ n ≤ 120` holds
unconditionally). -/
theorem u1v3_three_mul_recurrence (N : ℕ)
    (h : ∀ k : ℕ, 120 ≤ k → k < N →
      metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * k + 2 : ℤ) = k + 19162) :
    ∀ n : ℕ, 30 ≤ n → n ≤ N →
      metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * n : ℤ) =
        metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (2 * n - 19161 : ℤ) +
          metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * (n - 1) : ℤ) := by
  intro n hn30 hnN
  by_cases hn120 : n ≤ 120
  · exact u1v3_three_mul_recurrence_le_120 hn30 hn120
  · have hrec := u1v3_rec (n := 3 * n) (by omega)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hrec
    have hidx1 : 3 * (n : ℤ) - 1 = (3 * ((n - 1 : ℕ) : ℤ) + 2) := by omega
    have hidx3 : 3 * (n : ℤ) - 3 = 3 * ((n : ℤ) - 1) := by omega
    rw [hidx1, hidx3, h (n - 1) (by omega) (by omega)] at hrec
    have hsub : 3 * (n : ℤ) - ((n - 1 + 19162 : ℕ) : ℤ) = (2 * n - 19161 : ℤ) := by omega
    rwa [hsub] at hrec

/-- Unconditional equivalence (`main.tex:924`, repaired from `2i - 19162` to `2i - 19161`) on any
range `30 ≤ n ≤ N`: the recurrence `f(3n) = f(2n - 19161) + f(3(n - 1))` holds on `30 ≤ n ≤ N`
if and only if the telescoping sum formula `f(3n) = 211 + ∑ i ∈ Icc 1 n, f(2i - 19161)` holds
on `30 ≤ n ≤ N`. -/
theorem u1v3_three_mul_recurrence_iff_sum (N : ℕ) :
    (∀ n : ℕ, 30 ≤ n → n ≤ N →
      metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * n : ℤ) =
        metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (2 * n - 19161 : ℤ) +
          metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * (n - 1) : ℤ)) ↔
    (∀ n : ℕ, 30 ≤ n → n ≤ N →
      metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * n : ℤ) =
        211 + ∑ i ∈ Finset.Icc (1 : ℕ) n,
          metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (2 * (i : ℤ) - 19161)) := by
  have hf87 : metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * ((29 : ℕ) : ℤ)) = 240 := by
    rw [show 3 * ((29 : ℕ) : ℤ) = ((87 : ℕ) : ℤ) by omega, u1v3_eq_block (by omega)]; decide
  have hsum29 :
      ∑ i ∈ Finset.Icc (1 : ℕ) 29,
        metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (2 * (i : ℤ) - 19161) = 29 := by
    have hcongr :
        ∑ i ∈ Finset.Icc (1 : ℕ) 29, metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (2 * (i : ℤ) - 19161) =
          ∑ _i ∈ Finset.Icc (1 : ℕ) 29, 1 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      exact metaUVLeZero_of_le_zero _ _ _ _ (by omega) (by omega)
    rw [hcongr, Finset.sum_const, Nat.card_Icc]; simp
  constructor
  · intro hrec n hn30 hnN
    induction n with
    | zero => omega
    | succ m ih =>
      have hstep := hrec (m + 1) hn30 hnN
      have hsubm : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [hsubm] at hstep
      rw [Finset.sum_Icc_succ_top (by omega)]
      rcases eq_or_lt_of_le hn30 with hm | hm
      · have hm29 : m = 29 := by omega
        subst hm29; rw [hstep, hf87, hsum29]; omega
      · have ihm := ih (by omega) (by omega)
        rw [hstep, ihm]; omega
  · intro hsum n hn30 hnN
    rcases n with _ | m
    · omega
    · have h1 := hsum (m + 1) hn30 hnN
      have hsubm : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [Finset.sum_Icc_succ_top (by omega)] at h1
      rcases eq_or_lt_of_le hn30 with hm | hm
      · have hm29 : m = 29 := by omega
        subst hm29; rw [h1, hsum29, hsubm, hf87]; omega
      · have h0 := hsum m (by omega) (by omega)
        rw [h1, hsubm, h0]; omega

/-- Repaired bounded-prefix sum formula for `u = 1, v = 3, k = 2, a₀ = b = 1` (`main.tex:926`,
with `2i - 19161` in place of `2i - 19162`): under the prefix hypothesis on `[120, N)`,
`f(3n) = 211 + ∑ i ∈ Icc 1 n, f(2i - 19161)` holds for all `30 ≤ n ≤ N`. -/
theorem u1v3_three_mul_sum (N : ℕ)
    (h : ∀ k : ℕ, 120 ≤ k → k < N →
      metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * k + 2 : ℤ) = k + 19162) :
    ∀ n : ℕ, 30 ≤ n → n ≤ N →
      metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * n : ℤ) =
        211 + ∑ i ∈ Finset.Icc (1 : ℕ) n,
          metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (2 * (i : ℤ) - 19161) :=
  (u1v3_three_mul_recurrence_iff_sum N).mp (u1v3_three_mul_recurrence N h)

private lemma u1v3_range_121_to_9583 :
    ∀ k : ℕ, k ≤ 9462 →
      let n := 121 + k
      metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * n : ℤ) =
        211 + n + (if n = 9582 then 1 else if n = 9583 then 4 else 0) ∧
      3 * n + 2 ≤ metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * n + 1 : ℤ) ∧
      metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * n + 2 : ℤ) = n + 19162 := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · rw [show (3 * ((121 + 0 : ℕ) : ℤ)) = ((363 : ℕ) : ℤ) by omega,
        u1v3_eq_block (by omega)]
      decide
    · rw [show (3 * ((121 + 0 : ℕ) : ℤ) + 1) = ((364 : ℕ) : ℤ) by omega,
        u1v3_eq_block (by omega)]
      decide
    · rw [show (3 * ((121 + 0 : ℕ) : ℤ) + 2) = ((365 : ℕ) : ℤ) by omega,
        u1v3_eq_block (by omega)]
      decide
  | succ j ih =>
    obtain ⟨ih0, ih1, ih2⟩ := ih (by omega)
    set m : ℕ := 121 + j
    have hm_ge : 121 ≤ m := by omega
    have hm_le : m ≤ 9582 := by omega
    have hstep0 : metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * ((m + 1 : ℕ) : ℤ)) =
        211 + (m + 1) + (if m + 1 = 9582 then 1 else if m + 1 = 9583 then 4 else 0) := by
      have hrec := u1v3_rec (n := 3 * (m + 1)) (by omega)
      rw [Nat.cast_mul, Nat.cast_ofNat] at hrec
      have hidx1 : 3 * ((m + 1 : ℕ) : ℤ) - 1 = (3 * (m : ℤ) + 2) := by omega
      have hidx3 : 3 * ((m + 1 : ℕ) : ℤ) - 3 = (3 * (m : ℤ)) := by omega
      rw [hidx1, hidx3, ih2, ih0] at hrec
      have hsub : 3 * ((m + 1 : ℕ) : ℤ) - ((m + 19162 : ℕ) : ℤ) = 2 * (m + 1 : ℤ) - 19161 := by
        omega
      rw [hsub] at hrec
      by_cases hm9580 : m + 1 ≤ 9580
      · have hneg : 2 * (m + 1 : ℤ) - 19161 ≤ 0 := by omega
        rw [metaUVLeZero_of_le_zero _ _ _ _ (by omega) hneg] at hrec
        split_ifs at hrec ⊢ <;> omega
      · rcases (by omega : m + 1 = 9581 ∨ m + 1 = 9582 ∨ m + 1 = 9583) with _ | _ | _
        · have h1v : metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (2 * (m + 1 : ℤ) - 19161) = 1 := by
            rw [show 2 * (m + 1 : ℤ) - 19161 = ((1 : ℕ) : ℤ) by omega,
              u1v3_eq_block (by omega)]; decide
          rw [h1v] at hrec; split_ifs at hrec ⊢ <;> omega
        · have h3v : metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (2 * (m + 1 : ℤ) - 19161) = 2 := by
            rw [show 2 * (m + 1 : ℤ) - 19161 = ((3 : ℕ) : ℤ) by omega,
              u1v3_eq_block (by omega)]; decide
          rw [h3v] at hrec; split_ifs at hrec ⊢ <;> omega
        · have h5v : metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (2 * (m + 1 : ℤ) - 19161) = 4 := by
            rw [show 2 * (m + 1 : ℤ) - 19161 = ((5 : ℕ) : ℤ) by omega,
              u1v3_eq_block (by omega)]; decide
          rw [h5v] at hrec; split_ifs at hrec ⊢ <;> omega
    have hstep1 :
        3 * (m + 1) + 2 ≤ metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * ((m + 1 : ℕ) : ℤ) + 1) := by
      have hrec := u1v3_rec (n := 3 * (m + 1) + 1) (by omega)
      rw [show ((3 * (m + 1) + 1 : ℕ) : ℤ) = 3 * ((m + 1 : ℕ) : ℤ) + 1 by omega] at hrec
      have hidx1 : 3 * ((m + 1 : ℕ) : ℤ) + 1 - 1 = 3 * ((m + 1 : ℕ) : ℤ) := by omega
      have hidx3 : 3 * ((m + 1 : ℕ) : ℤ) + 1 - 3 = (3 * (m : ℤ) + 1) := by omega
      rw [hidx1, hidx3, hstep0] at hrec
      have hdiff_ge : 5 ≤ 3 * (m + 1) + 1 -
          (211 + (m + 1) + (if m + 1 = 9582 then 1 else if m + 1 = 9583 then 4 else 0)) := by
        split_ifs <;> omega
      have hsub : 3 * ((m + 1 : ℕ) : ℤ) + 1 -
          ((211 + (m + 1) +
            (if m + 1 = 9582 then 1 else if m + 1 = 9583 then 4 else 0) : ℕ) : ℤ) =
          ((3 * (m + 1) + 1 - (211 + (m + 1) +
            (if m + 1 = 9582 then 1 else if m + 1 = 9583 then 4 else 0)) : ℕ) : ℤ) := by
        split_ifs <;> omega
      have hge4 := u1v3_ge_four_of_five_le hdiff_ge
      rw [hsub] at hrec; omega
    have hstep2 :
        metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * ((m + 1 : ℕ) : ℤ) + 2) = (m + 1) + 19162 := by
      have hrec := u1v3_rec (n := 3 * (m + 1) + 2) (by omega)
      rw [show ((3 * (m + 1) + 2 : ℕ) : ℤ) = 3 * ((m + 1 : ℕ) : ℤ) + 2 by omega] at hrec
      have hidx1 : 3 * ((m + 1 : ℕ) : ℤ) + 2 - 1 = 3 * ((m + 1 : ℕ) : ℤ) + 1 := by omega
      have hidx3 : 3 * ((m + 1 : ℕ) : ℤ) + 2 - 3 = (3 * (m : ℤ) + 2) := by omega
      rw [hidx1, hidx3, ih2] at hrec
      have hneg : 3 * ((m + 1 : ℕ) : ℤ) + 2 -
          metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * ((m + 1 : ℕ) : ℤ) + 1) ≤ 0 := by omega
      rw [metaUVLeZero_of_le_zero _ _ _ _ (by omega) hneg] at hrec
      exact hrec.trans (by omega)
    exact ⟨hstep0, hstep1, hstep2⟩

/-- Non-vacuity witness for `u1v3_three_mul_recurrence` and `u1v3_three_mul_sum`: the hypothesis
`f(3k + 2) = k + 19162` holds unconditionally for all `120 ≤ k < 9584`, and `f(3 * 9583) = 9798`.
-/
theorem u1v3_prefix_holds_9584 :
    (∀ k : ℕ, 120 ≤ k → k < 9584 →
      metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * k + 2 : ℤ) = k + 19162) ∧
      metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * 9583 : ℤ) = 9798 := by
  refine ⟨fun k hk1 hk2 ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le hk1 with rfl | hk121
    · rw [show (3 * (120 : ℕ) + 2 : ℤ) = ((362 : ℕ) : ℤ) by omega,
        u1v3_eq_block (by omega)]; decide
    · have hk' := (u1v3_range_121_to_9583 (k - 121) (by omega)).2.2
      rwa [show 121 + (k - 121) = k by omega] at hk'
  · have h0 := (u1v3_range_121_to_9583 (9583 - 121) (by omega)).1
    rw [show 121 + (9583 - 121) = 9583 by omega] at h0
    simpa using h0

private lemma sum_Icc_one_9583_ite :
    ∑ i ∈ Finset.Icc (1 : ℕ) 9583, (if i ≤ 9581 then 1 else if i = 9582 then 2 else 3) =
      9586 := by
  have h1 : Finset.Icc (1 : ℕ) 9583 =
      insert 9583 (insert 9582 (Finset.Icc 1 9581)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hcongr : ∑ i ∈ Finset.Icc (1 : ℕ) 9581,
      (if i ≤ 9581 then 1 else if i = 9582 then 2 else 3) =
      ∑ _i ∈ Finset.Icc (1 : ℕ) 9581, 1 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [ite_eq_left hi.2]
  rw [hcongr, Finset.sum_const, Nat.card_Icc]; simp

/-- Unconditional Erratum 4 counterexample (`main.tex:926`): the printed sum formula
`f(3n) = 211 + ∑_{i=1}^n f(2i - 19162)` fails at `n = 9583` (`9798 ≠ 9797`), because `f(5) = 4`
whereas `f(4) = 3`. -/
theorem u1v3_sum_orig_counterexample :
    metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * 9583 : ℤ) ≠
      211 + ∑ i ∈ Finset.Icc (1 : ℕ) 9583,
        metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (2 * (i : ℤ) - 19162) := by
  have hlhs : metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * 9583 : ℤ) = 9798 :=
    u1v3_prefix_holds_9584.2
  have hb2 : metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 ((2 : ℕ) : ℤ) = 2 := by
    rw [u1v3_eq_block (by omega)]; rfl
  have hb3 : metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 ((4 : ℕ) : ℤ) = 3 := by
    rw [u1v3_eq_block (by omega)]; rfl
  have hcongr :
      ∑ i ∈ Finset.Icc (1 : ℕ) 9583,
          metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (2 * (i : ℤ) - 19162) =
        ∑ i ∈ Finset.Icc (1 : ℕ) 9583,
          (if i ≤ 9581 then 1 else if i = 9582 then 2 else 3) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    by_cases hi1 : i ≤ 9581
    · rw [ite_eq_left hi1]
      exact metaUVLeZero_of_le_zero _ _ _ _ (by omega) (by omega)
    · by_cases hi2 : i = 9582
      · subst hi2
        rw [ite_eq_right hi1, ite_eq_left rfl,
          show (2 * ((9582 : ℕ) : ℤ) - 19162) = ((2 : ℕ) : ℤ) by omega]
        exact hb2
      · have hi3 : i = 9583 := by omega
        subst hi3
        rw [ite_eq_right hi1, ite_eq_right hi2,
          show (2 * ((9583 : ℕ) : ℤ) - 19162) = ((4 : ℕ) : ℤ) by omega]
        exact hb3
  rw [hlhs, hcongr, sum_Icc_one_9583_ite]
  omega

/-- Disproof of the global `∀ n ≥ 120` observation (`main.tex:920`): `f(3n + 2) = n + 19162`
cannot hold for all `n ≥ 120` (`u = 1, v = 3, k = 2, a₀ = b = 1`). -/
theorem u1v3_no_global_three_mul_add_two :
    ¬ ∀ n : ℕ, 120 ≤ n →
      metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * n + 2 : ℤ) = n + 19162 := by
  intro h
  have hrec := fun n hn ↦ u1v3_three_mul_recurrence (n + 1) (fun k hk _ ↦ h k hk) n hn (by omega)
  have h4step : ∀ k : ℕ, 4 * k ≤ metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * (9582 + k : ℕ) : ℤ) := by
    intro k; induction k with
    | zero => omega
    | succ j ih =>
      have hj := hrec (9582 + j + 1) (by omega)
      have hge4 : 4 ≤ metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (2 * (9582 + j + 1 : ℕ) - 19161 : ℤ) := by
        rw [show (2 * ((9582 + j + 1 : ℕ) : ℤ) - 19161) = ((2 * j + 5 : ℕ) : ℤ) by omega]
        exact u1v3_ge_four_of_five_le (by omega)
      have hsubm : ((9582 + j + 1 : ℕ) : ℤ) - 1 = ((9582 + j : ℕ) : ℤ) := by omega
      rw [hsubm] at hj
      rw [show (9582 + (j + 1) : ℕ) = 9582 + j + 1 by omega, hj]; omega
  have hlin1 : ∀ n : ℕ, 40000 ≤ n →
      3 * n + 1 ≤ metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * n : ℤ) := fun n hn ↦ by
    have hk := h4step (n - 9582)
    rw [show 9582 + (n - 9582) = n by omega] at hk
    omega
  set M : ℕ := metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * 40000 + 1 : ℤ)
  have hseq1 : ∀ t : ℕ,
      metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * (40000 + t : ℕ) + 1 : ℤ) = M + t := by
    intro t; induction t with
    | zero => rfl
    | succ s ih =>
      have hr := u1v3_rec (n := 3 * (40000 + s + 1) + 1) (by omega)
      rw [show ((3 * (40000 + s + 1) + 1 : ℕ) : ℤ) =
          3 * ((40000 + s + 1 : ℕ) : ℤ) + 1 by omega] at hr
      have hidx1 :
          3 * ((40000 + s + 1 : ℕ) : ℤ) + 1 - 1 = 3 * ((40000 + s + 1 : ℕ) : ℤ) := by omega
      have hidx3 :
          3 * ((40000 + s + 1 : ℕ) : ℤ) + 1 - 3 = 3 * ((40000 + s : ℕ) : ℤ) + 1 := by omega
      have hle0 := hlin1 (40000 + s + 1) (by omega)
      have hneg : 3 * ((40000 + s + 1 : ℕ) : ℤ) + 1 -
          metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * ((40000 + s + 1 : ℕ) : ℤ)) ≤ 0 := by omega
      rw [hidx1, hidx3, metaUVLeZero_of_le_zero _ _ _ _ (by omega) hneg] at hr
      rw [show 40000 + (s + 1) = 40000 + s + 1 by omega, hr, ih]; omega
  set n₀ : ℕ := 40000 + M + 5
  have h1val := hseq1 (M + 5)
  rw [show 40000 + (M + 5) = n₀ by omega] at h1val
  have hrec0 := u1v3_rec (n := 3 * n₀ + 2) (by omega)
  rw [show ((3 * n₀ + 2 : ℕ) : ℤ) = 3 * (n₀ : ℤ) + 2 by omega] at hrec0
  have hidx1 : 3 * (n₀ : ℤ) + 2 - 1 = 3 * (n₀ : ℤ) + 1 := by omega
  have hidx3 : 3 * (n₀ : ℤ) + 2 - 3 = 3 * ((n₀ - 1 : ℕ) : ℤ) + 2 := by omega
  rw [hidx1, hidx3, h1val, h (n₀ - 1) (by omega)] at hrec0
  have hge5 : 5 ≤ 3 * n₀ + 2 - (M + (M + 5)) := by omega
  have hsub : 3 * (n₀ : ℤ) + 2 - ((M + (M + 5) : ℕ) : ℤ) =
      ((3 * n₀ + 2 - (M + (M + 5)) : ℕ) : ℤ) := by omega
  have hge4 := u1v3_ge_four_of_five_le hge5
  have hn0 := h n₀ (by omega)
  rw [hsub] at hrec0; omega

end Section7Examples

end Papers.arxiv_2204_04011
