module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Fox, "Connecting Slow Solutions to
Nested Recurrences with Linear Recurrent Sequences", arXiv:2203.09340 (v2),
https://arxiv.org/abs/2203.09340. Original paper copyright (c) 2022 Nathan Fox, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring

/-!
# Slow Sequences, Linear Recurrence Specifications, and Nested Recurrences

Lean 4 formalization of Section 1 / Subsection 1.1 (slow sequences, frequency sequences, and
generalized Conolly sequences) and Subsection 2.1 (admissible linear recurrence specifications,
auxiliary index maps, the nested argument operator `R`, and nested recurrence solutions `C_a`) of
Nathan Fox, *Connecting Slow Solutions to Nested Recurrences with Linear Recurrent Sequences*
(`arXiv:2203.09340v2`).

## Main declarations

* `IsSlowSeq`, `seqFreq`,
  `seqFreq_pos_of_isSlowSeq`: slow sequences on positive natural numbers and
  positive frequency counts on finite fibers.
* `genConolly`, `conollySeq`, `tannySeq`,
  `genConolly_isSlowSeq`: generalized Conolly sequences `C_s(n)`, specializing at
  `s = 0` and `s = 1` to the Conolly and Tanny sequences with checks matching Tables 1 and 2.
* `LinearRecSpec`, `LinearRecSpec.constMul`,
  `LinearRecSpec.conolly`, `LinearRecSpec.fib`,
  `LinearRecSpec.ex1203`: admissible positive-integer linear recurrence
  specifications `a = [λ_1, ..., λ_k]`.
* `LinearRecSpec.seq`, `LinearRecSpec.seqRat`,
  `LinearRecSpec.toLinearRecurrence`,
  `LinearRecSpec.isSolution_seqRat`,
  `LinearRecSpec.charPoly_toLinearRecurrence`: the linear recurrent sequence
  `a_n` and its bridge to Mathlib's `LinearRecurrence ℚ`.
* `LinearRecSpec.bigLambda`, `LinearRecSpec.totalLambda`,
  `LinearRecSpec.mu`, `LinearRecSpec.delta`: partial
  coefficient sums `Λ_j`, total sum `Λ`, minimum threshold index `μ_ℓ`, and successive
  differences `Δ_i`.
* `nestedArg`, `liftNat`,
  `IsNestedRecSolution`, `nestedArg_strict_lt`,
  `eq_of_isNestedRecSolution`,
  `genConolly_isNestedRecSolution`: nested operator `R`, nested recurrence
  predicate `C_a`, uniqueness on positive initial conditions, and realization of `genConolly s`.

## Source correspondence

* Section 1 (`TreeStuff.tex`, lines 128–133): `IsSlowSeq`,
  `seqFreq`, `seqFreq_pos_of_isSlowSeq`.
* Tables 1 and 2 (`tab:con`, `tab:tan`, lines 134–163): `conollySeq`,
  `tannySeq`, `conollySeq_table1_terms`,
  `conollySeq_table1_freqs`, `tannySeq_table2_terms`,
  `tannySeq_table2_freqs`.
* Subsection 1.1 (`ss:tree`, line 184): `genConolly`,
  `genConolly_spec_init`, `genConolly_rec`.
* Subsection 2.1 (`ss:not`, lines 334–384, 85–89): `LinearRecSpec`,
  `LinearRecSpec.seq`, `LinearRecSpec.bigLambda`,
  `LinearRecSpec.totalLambda`, `LinearRecSpec.mu`,
  `LinearRecSpec.delta`, `nestedArg`,
  `IsNestedRecSolution`, `genConolly_isNestedRecSolution`.
* Appendix A.3 (line 1534): `LinearRecSpec.ex1203`,
  `LinearRecSpec.ex1203_checks`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_09340

section SlowSeq

/-- A sequence `f : ℕ → ℕ` is *slow* (on positive indices) if `f 1 = 1` and each step from
`n ≥ 1` to `n + 1` increases `f` by `0` or `1`. -/
def IsSlowSeq (f : ℕ → ℕ) : Prop :=
  f 1 = 1 ∧ ∀ n ≥ 1, f (n + 1) = f n ∨ f (n + 1) = f n + 1

/-- Definitional equality for `IsSlowSeq`. -/
theorem isSlowSeq_def (f : ℕ → ℕ) :
    IsSlowSeq f = (f 1 = 1 ∧ ∀ n ≥ 1, f (n + 1) = f n ∨ f (n + 1) = f n + 1) :=
  rfl

/-- Characterization of `IsSlowSeq` as an equivalence. -/
@[simp]
theorem isSlowSeq_iff (f : ℕ → ℕ) :
    IsSlowSeq f ↔ f 1 = 1 ∧ ∀ n, 1 ≤ n → f (n + 1) = f n ∨ f (n + 1) = f n + 1 :=
  Iff.rfl

/-- The initial term `f 1` of a slow sequence is `1`. -/
theorem IsSlowSeq.one_eq {f : ℕ → ℕ} (hf : IsSlowSeq f) : f 1 = 1 :=
  hf.1

/-- Successive terms of a slow sequence at `n ≥ 1` differ by `0` or `1`. -/
theorem IsSlowSeq.step {f : ℕ → ℕ} (hf : IsSlowSeq f) {n : ℕ} (hn : 1 ≤ n) :
    f (n + 1) = f n ∨ f (n + 1) = f n + 1 :=
  hf.2 n hn

/-- A slow sequence is nondecreasing on `[1, ∞)`. -/
theorem IsSlowSeq.le_succ {f : ℕ → ℕ} (hf : IsSlowSeq f) {n : ℕ} (hn : 1 ≤ n) :
    f n ≤ f (n + 1) := by
  rcases hf.step hn with h | h <;> omega

/-- Each step of a slow sequence on `[1, ∞)` increases by at most `1`. -/
theorem IsSlowSeq.succ_le {f : ℕ → ℕ} (hf : IsSlowSeq f) {n : ℕ} (hn : 1 ≤ n) :
    f (n + 1) ≤ f n + 1 := by
  rcases hf.step hn with h | h <;> omega

/-- A slow sequence is monotone on indices `1 ≤ m ≤ n`. -/
theorem IsSlowSeq.mono {f : ℕ → ℕ} (hf : IsSlowSeq f) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    f m ≤ f n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih => exact ih.trans (hf.le_succ (hm.trans hmk))

/-- A slow sequence is monotone on `Set.Ici 1`. -/
theorem IsSlowSeq.monotoneOn {f : ℕ → ℕ} (hf : IsSlowSeq f) : MonotoneOn f (Set.Ici 1) :=
  fun _ hm _ _ hmn ↦ hf.mono hm hmn

/-- Every term `f n` (`n ≥ 1`) of a slow sequence is at least `1`. -/
theorem IsSlowSeq.one_le {f : ℕ → ℕ} (hf : IsSlowSeq f) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ f n :=
  hf.one_eq ▸ hf.mono le_rfl hn

/-- Every term `f n` (`n ≥ 1`) of a slow sequence satisfies `f n ≤ n`. -/
theorem IsSlowSeq.le_self {f : ℕ → ℕ} (hf : IsSlowSeq f) {n : ℕ} (hn : 1 ≤ n) : f n ≤ n := by
  induction n, hn using Nat.le_induction with
  | base => exact hf.one_eq.le
  | succ k hk ih => exact (hf.succ_le hk).trans (Nat.add_le_add_right ih 1)

/-- Discrete intermediate value property: every `v` with `1 ≤ v ≤ f m` (`1 ≤ m`) is attained by
some `n` with `1 ≤ n ≤ m`. -/
theorem IsSlowSeq.exists_eq_of_le {f : ℕ → ℕ} (hf : IsSlowSeq f) {m v : ℕ}
    (hm : 1 ≤ m) (hv : 1 ≤ v) (hvm : v ≤ f m) : ∃ n, 1 ≤ n ∧ n ≤ m ∧ f n = v := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hv1 : v = 1 := by rw [hf.one_eq] at hvm; omega
    exact ⟨1, le_rfl, le_rfl, hf.one_eq.trans hv1.symm⟩
  | succ k hk ih =>
    rcases hf.step hk with hstep | hstep
    · rw [hstep] at hvm
      obtain ⟨n, hn1, hnk, hfn⟩ := ih hvm
      exact ⟨n, hn1, hnk.trans (Nat.le_succ k), hfn⟩
    · by_cases hvk : v ≤ f k
      · obtain ⟨n, hn1, hnk, hfn⟩ := ih hvk
        exact ⟨n, hn1, hnk.trans (Nat.le_succ k), hfn⟩
      · refine ⟨k + 1, Nat.succ_pos k, le_rfl, ?_⟩
        omega

/-- If `v < f m` for some `m ≥ 1`, the fiber `{n ≥ 1 | f n = v}` is bounded above by `m`. -/
theorem IsSlowSeq.bddAbove_fiber_of_exists_lt {f : ℕ → ℕ} (hf : IsSlowSeq f) {v : ℕ}
    (h : ∃ m ≥ 1, v < f m) : BddAbove {n : ℕ | 1 ≤ n ∧ f n = v} := by
  obtain ⟨m, hm, hvm⟩ := h
  refine ⟨m, fun n ⟨_, hfn⟩ ↦ ?_⟩
  by_contra hlt
  have hle : f m ≤ f n := hf.mono hm (le_of_not_ge hlt)
  omega

/-- If `v < f m` for some `m ≥ 1`, the fiber `{n ≥ 1 | f n = v}` is finite. -/
theorem IsSlowSeq.finite_fiber_of_exists_lt {f : ℕ → ℕ} (hf : IsSlowSeq f) {v : ℕ}
    (h : ∃ m ≥ 1, v < f m) : {n : ℕ | 1 ≤ n ∧ f n = v}.Finite := by
  obtain ⟨m, hm, hvm⟩ := h
  refine (Set.finite_Iio m).subset fun n ⟨_, hfn⟩ ↦ ?_
  by_contra hlt
  have hle : f m ≤ f n := hf.mono hm (not_lt.mp hlt)
  omega

/-- Conversely, a sequence on `[1, ∞)` that is positive, monotone on `Set.Ici 1`, and hits every
positive integer is slow. -/
theorem isSlowSeq_of_monotoneOn {f : ℕ → ℕ} (hpos : ∀ n, 1 ≤ n → 1 ≤ f n)
    (hmono : MonotoneOn f (Set.Ici 1)) (hsurj : ∀ v, 1 ≤ v → ∃ n, 1 ≤ n ∧ f n = v) :
    IsSlowSeq f := by
  refine ⟨?_, ?_⟩
  · obtain ⟨n, hn, hfn⟩ := hsurj 1 le_rfl
    have h1 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hn) hn
    have h0 := hpos 1 le_rfl
    omega
  · intro n hn
    by_contra hne
    have hle : f n ≤ f (n + 1) :=
      hmono (Set.mem_Ici.mpr hn) (Set.mem_Ici.mpr (Nat.le_succ_of_le hn)) (Nat.le_succ n)
    have hgt : f n + 1 < f (n + 1) := by omega
    obtain ⟨m, hm, hfm⟩ := hsurj (f n + 1) (Nat.succ_pos _)
    rcases le_or_gt m n with hmn | hnm
    · have := hmono (Set.mem_Ici.mpr hm) (Set.mem_Ici.mpr hn) hmn
      omega
    · have hnm' : n + 1 ≤ m := hnm
      have := hmono (Set.mem_Ici.mpr (by omega : 1 ≤ n + 1)) (Set.mem_Ici.mpr hm) hnm'
      omega

/-- The frequency `seqFreq f v` of a value `v` in `f` over positive indices `n ≥ 1`. -/
noncomputable def seqFreq (f : ℕ → ℕ) (v : ℕ) : ℕ :=
  Set.ncard {n : ℕ | 1 ≤ n ∧ f n = v}

/-- Definitional equality for `seqFreq`. -/
theorem seqFreq_def (f : ℕ → ℕ) (v : ℕ) :
    seqFreq f v = Set.ncard {n : ℕ | 1 ≤ n ∧ f n = v} :=
  rfl

/-- In a slow sequence, every positive integer `v` that is strictly exceeded by some `f m` (`m ≥ 1`)
has positive finite frequency. -/
theorem seqFreq_pos_of_isSlowSeq {f : ℕ → ℕ} (hf : IsSlowSeq f) {v : ℕ}
    (hv : 1 ≤ v) (h : ∃ m ≥ 1, v < f m) : 0 < seqFreq f v := by
  obtain ⟨m, hm, hvm⟩ := h
  have hfin : {n : ℕ | 1 ≤ n ∧ f n = v}.Finite :=
    hf.finite_fiber_of_exists_lt ⟨m, hm, hvm⟩
  obtain ⟨n, hn1, _, hfn⟩ := hf.exists_eq_of_le hm hv hvm.le
  rw [seqFreq, Set.ncard_pos hfin]
  exact ⟨n, hn1, hfn⟩

/-- When `v < f m` for a slow sequence `f` (`1 ≤ m`), `seqFreq f v` equals the cardinality of the
filtered finite interval `Finset.Ico 1 m`. -/
theorem seqFreq_eq_card_filter_of_isSlowSeq {f : ℕ → ℕ} (hf : IsSlowSeq f) {v m : ℕ}
    (hm : 1 ≤ m) (hvm : v < f m) :
    seqFreq f v = ((Finset.Ico 1 m).filter (fun n ↦ f n = v)).card := by
  have hset : {n : ℕ | 1 ≤ n ∧ f n = v} = ↑((Finset.Ico 1 m).filter (fun n ↦ f n = v)) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨fun ⟨hn1, hfn⟩ ↦ ⟨⟨hn1, ?_⟩, hfn⟩, fun ⟨⟨hn1, _⟩, hfn⟩ ↦ ⟨hn1, hfn⟩⟩
    by_contra hlt
    have hle : f m ≤ f n := hf.mono hm (not_lt.mp hlt)
    omega
  rw [seqFreq, hset, Set.ncard_coe_finset]

end SlowSeq

section GenConolly

/-- Generalized Conolly sequence `C_s(n)` for shift `s : ℕ`: `1` on `1 ≤ n ≤ s + 1`, `2` at
`n = s + 2`, and `C_s(n - s - C_s(n - 1)) + C_s(n - s - 1 - C_s(n - 2))` for `n > s + 2` (taking
value `0` at `n = 0`). -/
def genConolly (s : ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n ≤ s + 1 then 1
  else if n = s + 2 then 2
  else
    genConolly s (n - s - max 1 (genConolly s (n - 1))) +
      genConolly s (n - s - 1 - max 1 (genConolly s (n - 2)))
decreasing_by
  all_goals omega

/-- At `n = 0`, `genConolly s 0 = 0`. -/
@[simp]
theorem genConolly_zero (s : ℕ) : genConolly s 0 = 0 := by
  rw [genConolly]
  simp

/-- Initial conditions of `genConolly s`: `1` on `1..s+1` and `2` at `s + 2`. -/
theorem genConolly_spec_init (s : ℕ) :
    (∀ {n : ℕ}, 1 ≤ n → n ≤ s + 1 → genConolly s n = 1) ∧ genConolly s (s + 2) = 2 := by
  refine ⟨fun {n} hn1 hns ↦ ?_, ?_⟩
  · rw [genConolly]
    have h0 : n ≠ 0 := by omega
    simp [h0, hns]
  · rw [genConolly]
    have h1 : ¬ s + 2 ≤ s + 1 := by omega
    simp [h1]

private theorem genConolly_step_unfold {s n : ℕ} (hn : s + 2 < n) :
    genConolly s n =
      genConolly s (n - s - max 1 (genConolly s (n - 1))) +
        genConolly s (n - s - 1 - max 1 (genConolly s (n - 2))) := by
  conv_lhs => rw [genConolly]
  have h0 : n ≠ 0 := by omega
  have h1 : ¬ n ≤ s + 1 := by omega
  have h2 : n ≠ s + 2 := by omega
  simp [h0, h1, h2]

private theorem genConolly_mono_of_slow {s N : ℕ}
    (hslow : ∀ n, 1 ≤ n → n < N →
      genConolly s (n + 1) = genConolly s n ∨ genConolly s (n + 1) = genConolly s n + 1)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) :
    genConolly s a ≤ genConolly s b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ihk =>
    have hstep := hslow k (ha.trans hak) (lt_of_lt_of_le (Nat.lt_succ_self k) hb)
    have ih := ihk (Nat.le_of_succ_le hb)
    rcases hstep with h | h <;> omega

private theorem genConolly_slow_step {s N : ℕ} (hN : 1 ≤ N)
    (ih_pos : ∀ n, 1 ≤ n → n ≤ N → 1 ≤ genConolly s n)
    (ih_le : ∀ n, s + 1 ≤ n → n ≤ N → genConolly s n ≤ n - s)
    (ih_slow : ∀ n, 1 ≤ n → n < N →
      genConolly s (n + 1) = genConolly s n ∨ genConolly s (n + 1) = genConolly s n + 1) :
    genConolly s (N + 1) = genConolly s N ∨ genConolly s (N + 1) = genConolly s N + 1 := by
  have h_mono : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → b ≤ N → genConolly s a ≤ genConolly s b :=
    fun ha hab hb ↦ genConolly_mono_of_slow ih_slow ha hab hb
  by_cases h1 : N + 1 ≤ s + 1
  · left
    rw [(genConolly_spec_init s).1 (by omega) h1, (genConolly_spec_init s).1 hN (by omega)]
  · by_cases h2 : N + 1 = s + 2
    · right
      have hs1 : N = s + 1 := by omega
      rw [h2, hs1, (genConolly_spec_init s).2, (genConolly_spec_init s).1 (by omega) le_rfl]
    · have hgt : s + 2 < N + 1 := by omega
      have hN_ge2 : 2 ≤ genConolly s N := by
        have := h_mono (by omega : 1 ≤ s + 2) (by omega : s + 2 ≤ N) le_rfl
        rw [(genConolly_spec_init s).2] at this
        exact this
      have hNm1_pos : 1 ≤ genConolly s (N - 1) := ih_pos (N - 1) (by omega) (by omega)
      have hrec_n :
          genConolly s (N + 1) =
            genConolly s (N + 1 - s - genConolly s N) +
              genConolly s (N + 1 - s - 1 - genConolly s (N - 1)) := by
        rw [genConolly_step_unfold hgt,
          show N + 1 - 1 = N by omega, show N + 1 - 2 = N - 1 by omega,
          max_eq_right (by omega : 1 ≤ genConolly s N), max_eq_right hNm1_pos]
      by_cases hN2 : N = s + 2
      · left
        have hA1 : N + 1 - s - genConolly s N = 1 := by
          rw [hN2, (genConolly_spec_init s).2]; omega
        have hB1 : N + 1 - s - 1 - genConolly s (N - 1) = 1 := by
          have hNm1 : N - 1 = s + 1 := by omega
          rw [show N + 1 - s - 1 = N - s by omega, hNm1,
            (genConolly_spec_init s).1 (by omega) le_rfl]
          omega
        rw [hrec_n, hA1, hB1, hN2, (genConolly_spec_init s).2,
          (genConolly_spec_init s).1 (by omega) (by omega)]
      · have hNgt : s + 2 < N := by omega
        have hNm2_pos : 1 ≤ genConolly s (N - 2) := ih_pos (N - 2) (by omega) (by omega)
        have hrec_N :
            genConolly s N =
              genConolly s (N - s - genConolly s (N - 1)) +
                genConolly s (N - s - 1 - genConolly s (N - 2)) := by
          rw [genConolly_step_unfold hNgt, max_eq_right hNm1_pos, max_eq_right hNm2_pos]
        set A := N + 1 - s - genConolly s N
        set B := N + 1 - s - 1 - genConolly s (N - 1)
        set A' := N - s - genConolly s (N - 1)
        set B' := N - s - 1 - genConolly s (N - 2)
        have hA_le : genConolly s N ≤ N - s := ih_le N (by omega) le_rfl
        have hNm1_le : genConolly s (N - 1) ≤ N - 1 - s := ih_le (N - 1) (by omega) (by omega)
        have hNm2_le : genConolly s (N - 2) ≤ N - 2 - s := ih_le (N - 2) (by omega) (by omega)
        have hA_ge : 1 ≤ A := by dsimp [A]; omega
        have hA'_ge : 1 ≤ A' := by dsimp [A']; omega
        have hB'_ge : 1 ≤ B' := by dsimp [B']; omega
        have hBA' : B = A' := by dsimp [B, A']; omega
        have hA'N_lt : A' < N := by dsimp [A']; omega
        have hB'N_lt : B' < N := by dsimp [B']; omega
        have hstepN := ih_slow (N - 1) (by omega) (by omega)
        rw [show N - 1 + 1 = N by omega] at hstepN
        have hA_step : A = A' ∨ A = A' + 1 := by dsimp [A, A']; rcases hstepN with h | h <;> omega
        have hstepNm1 := ih_slow (N - 2) (by omega) (by omega)
        rw [show N - 2 + 1 = N - 1 by omega] at hstepNm1
        have hB_step : B = B' ∨ B = B' + 1 := by
          dsimp [B, B']; rcases hstepNm1 with h | h <;> omega
        have hfA : genConolly s A = genConolly s A' ∨ genConolly s A = genConolly s A' + 1 :=
          hA_step.elim (fun h ↦ Or.inl (by rw [h]))
            (fun h ↦ by rw [h]; exact ih_slow A' hA'_ge hA'N_lt)
        have hfB : genConolly s B = genConolly s B' ∨ genConolly s B = genConolly s B' + 1 :=
          hB_step.elim (fun h ↦ Or.inl (by rw [h]))
            (fun h ↦ by rw [h]; exact ih_slow B' hB'_ge hB'N_lt)
        rcases hfA with hfa | hfa <;> rcases hfB with hfb | hfb
        · left; rw [hrec_n, hrec_N, hfa, hfb]
        · right; rw [hrec_n, hrec_N, hfa, hfb]; omega
        · right; rw [hrec_n, hrec_N, hfa, hfb]; omega
        · exfalso
          have hA_ne : A ≠ A' := fun h ↦ by rw [h] at hfa; omega
          have hB_ne : B ≠ B' := fun h ↦ by rw [h] at hfb; omega
          have hN_eq_prev : genConolly s N = genConolly s (N - 1) := by
            rcases hstepN with h | h
            · exact h
            · exfalso; apply hA_ne; dsimp [A, A']; omega
          by_cases hN3 : N = s + 3
          · have hB1 : B = 1 := by
              dsimp [B]
              have h1' : genConolly s (N - 1) = 2 := by
                rw [show N - 1 = s + 2 by omega, (genConolly_spec_init s).2]
              omega
            have hB'1 : B' = 1 := by
              dsimp [B']
              have h2' : genConolly s (N - 2) = 1 :=
                (genConolly_spec_init s).1 (by omega) (by omega)
              omega
            exact hB_ne (hB1.trans hB'1.symm)
          · have hNm1_gt : s + 2 < N - 1 := by omega
            have hNm3_pos : 1 ≤ genConolly s (N - 3) := ih_pos (N - 3) (by omega) (by omega)
            have hNm3_le : genConolly s (N - 3) ≤ N - 3 - s :=
              ih_le (N - 3) (by omega) (by omega)
            have hrec_Nm1 :
                genConolly s (N - 1) =
                  genConolly s (N - 1 - s - genConolly s (N - 2)) +
                    genConolly s (N - 1 - s - 1 - genConolly s (N - 3)) := by
              rw [genConolly_step_unfold hNm1_gt,
                show N - 1 - 1 = N - 2 by omega, show N - 1 - 2 = N - 3 by omega,
                max_eq_right hNm2_pos, max_eq_right hNm3_pos]
            set A'' := N - 1 - s - genConolly s (N - 2)
            set B'' := N - 1 - s - 1 - genConolly s (N - 3)
            have hA''B' : A'' = B' := by dsimp [A'', B']; omega
            have hleA : genConolly s A'' ≤ genConolly s A' :=
              h_mono (by dsimp [A'']; omega) (by
                have := h_mono (by omega : 1 ≤ N - 2) (by omega : N - 2 ≤ N - 1) (by omega)
                dsimp [A'', A']; omega) hA'N_lt.le
            have hleB : genConolly s B'' ≤ genConolly s B' :=
              h_mono (by dsimp [B'']; omega) (by
                have hs3 := ih_slow (N - 3) (by omega) (by omega)
                rw [show N - 3 + 1 = N - 2 by omega] at hs3
                dsimp [B'', B']; rcases hs3 with h | h <;> omega) hB'N_lt.le
            rw [hrec_N, hrec_Nm1] at hN_eq_prev
            have hA'A''_eq : genConolly s A' = genConolly s A'' := by omega
            rw [hBA', hA'A''_eq, hA''B'] at hfb
            omega

private theorem genConolly_inductive_invariant (s N : ℕ) :
    (∀ n, 1 ≤ n → n ≤ N → 1 ≤ genConolly s n) ∧
      (∀ n, s + 1 ≤ n → n ≤ N → genConolly s n ≤ n - s) ∧
      (∀ n, 1 ≤ n → n < N →
        genConolly s (n + 1) = genConolly s n ∨ genConolly s (n + 1) = genConolly s n + 1) := by
  induction N with
  | zero =>
    refine ⟨fun n hn1 hn0 ↦ by omega, fun n _ hn0 ↦ by omega, fun n hn1 hn0 ↦ by omega⟩
  | succ N ih =>
    rcases ih with ⟨ih_pos, ih_le, ih_slow⟩
    have h_slow_succ : 1 ≤ N →
        genConolly s (N + 1) = genConolly s N ∨ genConolly s (N + 1) = genConolly s N + 1 :=
      fun hN ↦ genConolly_slow_step hN ih_pos ih_le ih_slow
    have h_pos_succ : 1 ≤ genConolly s (N + 1) := by
      by_cases h1 : N + 1 ≤ s + 1
      · rw [(genConolly_spec_init s).1 (Nat.succ_pos N) h1]
      · by_cases h2 : N + 1 = s + 2
        · rw [h2, (genConolly_spec_init s).2]; omega
        · have hN : 1 ≤ N := by omega
          rcases h_slow_succ hN with h | h <;> have := ih_pos N hN le_rfl <;> omega
    have h_le_succ : s + 1 ≤ N + 1 → genConolly s (N + 1) ≤ N + 1 - s := by
      intro hs1
      by_cases heq : N + 1 = s + 1
      · rw [heq, (genConolly_spec_init s).1 (Nat.succ_pos s) le_rfl]; omega
      · have hN : s + 1 ≤ N := by omega
        have := ih_le N hN le_rfl
        rcases h_slow_succ (by omega) with h | h <;> omega
    refine ⟨?_, ?_, ?_⟩
    · intro n hn1 hnN
      rcases eq_or_lt_of_le hnN with rfl | hlt
      · exact h_pos_succ
      · exact ih_pos n hn1 (Nat.lt_succ_iff.mp hlt)
    · intro n hsn hnN
      rcases eq_or_lt_of_le hnN with rfl | hlt
      · exact h_le_succ hsn
      · exact ih_le n hsn (Nat.lt_succ_iff.mp hlt)
    · intro n hn1 hnN
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hnN) with rfl | hlt
      · exact h_slow_succ hn1
      · exact ih_slow n hn1 hlt

/-- Every positive term `genConolly s n` (`n ≥ 1`) is at least `1`. -/
theorem genConolly_one_le (s : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ genConolly s n :=
  (genConolly_inductive_invariant s n).1 n hn le_rfl

/-- For `n ≥ s + 1`, `genConolly s n ≤ n - s`. -/
theorem genConolly_le_sub (s : ℕ) {n : ℕ} (hn : s + 1 ≤ n) : genConolly s n ≤ n - s :=
  (genConolly_inductive_invariant s n).2.1 n hn le_rfl

/-- Recurrence relation satisfied by `genConolly s` for `n > s + 2`. -/
theorem genConolly_rec (s : ℕ) {n : ℕ} (hn : s + 2 < n) :
    genConolly s n =
      genConolly s (n - s - genConolly s (n - 1)) +
        genConolly s (n - s - 1 - genConolly s (n - 2)) := by
  have h1 : 1 ≤ genConolly s (n - 1) := genConolly_one_le s (by omega)
  have h2 : 1 ≤ genConolly s (n - 2) := genConolly_one_le s (by omega)
  rw [genConolly_step_unfold hn, max_eq_right h1, max_eq_right h2]

/-- Every generalized Conolly sequence `genConolly s` is a slow sequence. -/
theorem genConolly_isSlowSeq (s : ℕ) : IsSlowSeq (genConolly s) := by
  refine ⟨(genConolly_spec_init s).1 le_rfl (Nat.le_add_left 1 s), fun n hn ↦ ?_⟩
  exact (genConolly_inductive_invariant s (n + 1)).2.2 n hn (Nat.lt_succ_self n)

/-- The Conolly sequence (`s = 0`). -/
def conollySeq : ℕ → ℕ := genConolly 0

/-- The Tanny sequence (`s = 1`). -/
def tannySeq : ℕ → ℕ := genConolly 1

/-- The Conolly sequence is a slow sequence. -/
theorem conollySeq_isSlowSeq : IsSlowSeq conollySeq :=
  genConolly_isSlowSeq 0

/-- The Tanny sequence is a slow sequence. -/
theorem tannySeq_isSlowSeq : IsSlowSeq tannySeq :=
  genConolly_isSlowSeq 1

private theorem genConolly_eval_step {s n a b : ℕ} (hn : s + 2 < n)
    (ha : genConolly s (n - 1) = a) (hb : genConolly s (n - 2) = b) :
    genConolly s n = genConolly s (n - s - a) + genConolly s (n - s - 1 - b) := by
  rw [genConolly_rec s hn, ha, hb]

private theorem conollySeq_vals_16 :
    conollySeq 1 = 1 ∧ conollySeq 2 = 2 ∧ conollySeq 3 = 2 ∧ conollySeq 4 = 3 ∧
    conollySeq 5 = 4 ∧ conollySeq 6 = 4 ∧ conollySeq 7 = 4 ∧ conollySeq 8 = 5 ∧
    conollySeq 9 = 6 ∧ conollySeq 10 = 6 ∧ conollySeq 11 = 7 ∧ conollySeq 12 = 8 ∧
    conollySeq 13 = 8 ∧ conollySeq 14 = 8 ∧ conollySeq 15 = 8 ∧ conollySeq 16 = 9 := by
  have h1 : genConolly 0 1 = 1 := (genConolly_spec_init 0).1 le_rfl le_rfl
  have h2 : genConolly 0 2 = 2 := (genConolly_spec_init 0).2
  have h3 : genConolly 0 3 = 2 := by rw [genConolly_eval_step (by omega) h2 h1, h1]
  have h4 : genConolly 0 4 = 3 := by rw [genConolly_eval_step (by omega) h3 h2, h2, h1]
  have h5 : genConolly 0 5 = 4 := by rw [genConolly_eval_step (by omega) h4 h3, h2]
  have h6 : genConolly 0 6 = 4 := by rw [genConolly_eval_step (by omega) h5 h4, h2]
  have h7 : genConolly 0 7 = 4 := by rw [genConolly_eval_step (by omega) h6 h5, h3, h2]
  have h8 : genConolly 0 8 = 5 := by rw [genConolly_eval_step (by omega) h7 h6, h4, h3]
  have h9 : genConolly 0 9 = 6 := by rw [genConolly_eval_step (by omega) h8 h7, h4]
  have h10 : genConolly 0 10 = 6 := by rw [genConolly_eval_step (by omega) h9 h8, h4]
  have h11 : genConolly 0 11 = 7 := by rw [genConolly_eval_step (by omega) h10 h9, h5, h4]
  have h12 : genConolly 0 12 = 8 := by rw [genConolly_eval_step (by omega) h11 h10, h5]
  have h13 : genConolly 0 13 = 8 := by rw [genConolly_eval_step (by omega) h12 h11, h5]
  have h14 : genConolly 0 14 = 8 := by rw [genConolly_eval_step (by omega) h13 h12, h6, h5]
  have h15 : genConolly 0 15 = 8 := by rw [genConolly_eval_step (by omega) h14 h13, h7, h6]
  have h16 : genConolly 0 16 = 9 := by rw [genConolly_eval_step (by omega) h15 h14, h8, h7]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- First 16 terms of `conollySeq`, matching Table 1. -/
theorem conollySeq_table1_terms :
    (List.range 16).map (fun i ↦ conollySeq (i + 1)) =
      [1, 2, 2, 3, 4, 4, 4, 5, 6, 6, 7, 8, 8, 8, 8, 9] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ :=
    conollySeq_vals_16
  simp [List.range_succ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

/-- Frequencies of `1..8` in `conollySeq`, matching Table 1. -/
theorem conollySeq_table1_freqs :
    (List.range 8).map (fun i ↦ seqFreq conollySeq (i + 1)) = [1, 2, 1, 3, 1, 2, 1, 4] := by
  let tbl : List ℕ := [1, 2, 2, 3, 4, 4, 4, 5, 6, 6, 7, 8, 8, 8, 8, 9]
  have hval : ∀ n ∈ Finset.Ico 1 16, conollySeq n = tbl[n - 1]! := by
    intro n hn
    have hlt : n - 1 < 16 := by rw [Finset.mem_Ico] at hn; omega
    have h1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hmap := congrArg (fun l : List ℕ ↦ l[n - 1]!) conollySeq_table1_terms
    have hlen1 : n - 1 < ((List.range 16).map fun i ↦ conollySeq (i + 1)).length := by
      simpa using hlt
    have hlen2 : n - 1 < tbl.length := by simpa [tbl] using hlt
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
      List.getElem_map, List.getElem_range] at hmap
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen2]
    simpa [Nat.sub_add_cancel h1] using hmap
  have h16 : conollySeq 16 = 9 := conollySeq_vals_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hfreq : ∀ v ≤ 8,
      seqFreq conollySeq v = ((Finset.Ico 1 16).filter (fun n ↦ tbl[n - 1]! = v)).card := by
    intro v hv
    rw [seqFreq_eq_card_filter_of_isSlowSeq conollySeq_isSlowSeq (m := 16)
      (by omega) (by rw [h16]; omega)]
    have hfilt :
        (Finset.Ico 1 16).filter (fun n ↦ conollySeq n = v) =
          (Finset.Ico 1 16).filter (fun n ↦ tbl[n - 1]! = v) :=
      Finset.filter_congr fun n hn ↦ by rw [hval n hn]
    rw [hfilt]
  simp only [List.range_succ, List.range_zero, List.map_nil, List.map_cons, List.nil_append,
    List.cons_append]
  rw [hfreq 1 (by omega), hfreq 2 (by omega), hfreq 3 (by omega), hfreq 4 (by omega),
    hfreq 5 (by omega), hfreq 6 (by omega), hfreq 7 (by omega), hfreq 8 (by omega)]
  decide

private theorem tannySeq_vals_20 :
    tannySeq 1 = 1 ∧ tannySeq 2 = 1 ∧ tannySeq 3 = 2 ∧ tannySeq 4 = 2 ∧
    tannySeq 5 = 2 ∧ tannySeq 6 = 3 ∧ tannySeq 7 = 4 ∧ tannySeq 8 = 4 ∧
    tannySeq 9 = 4 ∧ tannySeq 10 = 4 ∧ tannySeq 11 = 5 ∧ tannySeq 12 = 6 ∧
    tannySeq 13 = 6 ∧ tannySeq 14 = 7 ∧ tannySeq 15 = 8 ∧ tannySeq 16 = 8 ∧
    tannySeq 17 = 8 ∧ tannySeq 18 = 8 ∧ tannySeq 19 = 8 ∧ tannySeq 20 = 9 := by
  have h1 : genConolly 1 1 = 1 := (genConolly_spec_init 1).1 le_rfl (by omega)
  have h2 : genConolly 1 2 = 1 := (genConolly_spec_init 1).1 (by omega) le_rfl
  have h3 : genConolly 1 3 = 2 := (genConolly_spec_init 1).2
  have h4 : genConolly 1 4 = 2 := by rw [genConolly_eval_step (by omega) h3 h2, h1]
  have h5 : genConolly 1 5 = 2 := by rw [genConolly_eval_step (by omega) h4 h3, h2, h1]
  have h6 : genConolly 1 6 = 3 := by rw [genConolly_eval_step (by omega) h5 h4, h3, h2]
  have h7 : genConolly 1 7 = 4 := by rw [genConolly_eval_step (by omega) h6 h5, h3]
  have h8 : genConolly 1 8 = 4 := by rw [genConolly_eval_step (by omega) h7 h6, h3]
  have h9 : genConolly 1 9 = 4 := by rw [genConolly_eval_step (by omega) h8 h7, h4, h3]
  have h10 : genConolly 1 10 = 4 := by rw [genConolly_eval_step (by omega) h9 h8, h5, h4]
  have h11 : genConolly 1 11 = 5 := by rw [genConolly_eval_step (by omega) h10 h9, h6, h5]
  have h12 : genConolly 1 12 = 6 := by rw [genConolly_eval_step (by omega) h11 h10, h6]
  have h13 : genConolly 1 13 = 6 := by rw [genConolly_eval_step (by omega) h12 h11, h6]
  have h14 : genConolly 1 14 = 7 := by rw [genConolly_eval_step (by omega) h13 h12, h7, h6]
  have h15 : genConolly 1 15 = 8 := by rw [genConolly_eval_step (by omega) h14 h13, h7]
  have h16 : genConolly 1 16 = 8 := by rw [genConolly_eval_step (by omega) h15 h14, h7]
  have h17 : genConolly 1 17 = 8 := by rw [genConolly_eval_step (by omega) h16 h15, h8, h7]
  have h18 : genConolly 1 18 = 8 := by rw [genConolly_eval_step (by omega) h17 h16, h9, h8]
  have h19 : genConolly 1 19 = 8 := by rw [genConolly_eval_step (by omega) h18 h17, h10, h9]
  have h20 : genConolly 1 20 = 9 := by rw [genConolly_eval_step (by omega) h19 h18, h11, h10]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

/-- First 20 terms of `tannySeq`, matching Table 2. -/
theorem tannySeq_table2_terms :
    (List.range 20).map (fun i ↦ tannySeq (i + 1)) =
      [1, 1, 2, 2, 2, 3, 4, 4, 4, 4, 5, 6, 6, 7, 8, 8, 8, 8, 8, 9] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := tannySeq_vals_20
  simp [List.range_succ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]

/-- Frequencies of `1..8` in `tannySeq`, matching Table 2. -/
theorem tannySeq_table2_freqs :
    (List.range 8).map (fun i ↦ seqFreq tannySeq (i + 1)) = [2, 3, 1, 4, 1, 2, 1, 5] := by
  let tbl : List ℕ := [1, 1, 2, 2, 2, 3, 4, 4, 4, 4, 5, 6, 6, 7, 8, 8, 8, 8, 8, 9]
  have hval : ∀ n ∈ Finset.Ico 1 20, tannySeq n = tbl[n - 1]! := by
    intro n hn
    have hlt : n - 1 < 20 := by rw [Finset.mem_Ico] at hn; omega
    have h1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hmap := congrArg (fun l : List ℕ ↦ l[n - 1]!) tannySeq_table2_terms
    have hlen1 : n - 1 < ((List.range 20).map fun i ↦ tannySeq (i + 1)).length := by
      simpa using hlt
    have hlen2 : n - 1 < tbl.length := by simpa [tbl] using hlt
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
      List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
      List.getElem_map, List.getElem_range] at hmap
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlen2]
    simpa [Nat.sub_add_cancel h1] using hmap
  have h20 : tannySeq 20 = 9 :=
    tannySeq_vals_20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hfreq : ∀ v ≤ 8,
      seqFreq tannySeq v = ((Finset.Ico 1 20).filter (fun n ↦ tbl[n - 1]! = v)).card := by
    intro v hv
    rw [seqFreq_eq_card_filter_of_isSlowSeq tannySeq_isSlowSeq (m := 20)
      (by omega) (by rw [h20]; omega)]
    have hfilt :
        (Finset.Ico 1 20).filter (fun n ↦ tannySeq n = v) =
          (Finset.Ico 1 20).filter (fun n ↦ tbl[n - 1]! = v) :=
      Finset.filter_congr fun n hn ↦ by rw [hval n hn]
    rw [hfilt]
  simp only [List.range_succ, List.range_zero, List.map_nil, List.map_cons, List.nil_append,
    List.cons_append]
  rw [hfreq 1 (by omega), hfreq 2 (by omega), hfreq 3 (by omega), hfreq 4 (by omega),
    hfreq 5 (by omega), hfreq 6 (by omega), hfreq 7 (by omega), hfreq 8 (by omega)]
  decide

end GenConolly

section LinearRecSpec

/-- Admissible linear recurrence specification `a = [λ_1, ..., λ_k]` with nonnegative integer
coefficients `λ_i`, `λ_1 > 0`, `λ_k > 0`, and `λ_1 ≥ 2` when the order `k = 1`. -/
@[ext]
structure LinearRecSpec where
  /-- List `[λ_1, ..., λ_k]` of recurrence coefficients. -/
  coeffs : List ℕ
  /-- The coefficient list is nonempty (`k ≥ 1`). -/
  coeffs_ne_nil : coeffs ≠ []
  /-- The first coefficient `λ_1` is positive. -/
  head_pos : 0 < coeffs[0]'(List.length_pos_of_ne_nil coeffs_ne_nil)
  /-- The last coefficient `λ_k` is positive. -/
  last_pos :
    0 < coeffs[coeffs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil coeffs_ne_nil)
      Nat.one_pos)
  /-- If the recurrence has order `1`, its sole coefficient satisfies `λ_1 ≥ 2`. -/
  not_unit_order_one :
    coeffs.length = 1 → 2 ≤ coeffs[0]'(List.length_pos_of_ne_nil coeffs_ne_nil)

namespace LinearRecSpec

/-- Order-1 linear recurrence specification `[lam]` (`a_n = lam * a_{n-1}`) for `lam ≥ 2`. -/
def constMul (lam : ℕ) (h : 2 ≤ lam) : LinearRecSpec where
  coeffs := [lam]
  coeffs_ne_nil := by simp
  head_pos := by simp; omega
  last_pos := by simp; omega
  not_unit_order_one := fun _ ↦ by simpa using h

/-- Linear recurrence specification `[2]` corresponding to the generalized Conolly sequences. -/
def conolly : LinearRecSpec :=
  constMul 2 le_rfl

/-- Linear recurrence specification `[1, 1]` corresponding to the Fibonacci sequence. -/
def fib : LinearRecSpec where
  coeffs := [1, 1]
  coeffs_ne_nil := by simp
  head_pos := by simp
  last_pos := by simp
  not_unit_order_one := fun h ↦ by simp at h

/-- Linear recurrence specification `[1, 2, 0, 3]` (`a_n = a_{n-1} + 2 a_{n-2} + 3 a_{n-4}`). -/
def ex1203 : LinearRecSpec where
  coeffs := [1, 2, 0, 3]
  coeffs_ne_nil := by simp
  head_pos := by simp
  last_pos := by simp
  not_unit_order_one := fun h ↦ by simp at h

/-- The order `k` of a linear recurrence specification `a`. -/
def order (a : LinearRecSpec) : ℕ :=
  a.coeffs.length

/-- Definitional equality for `LinearRecSpec.order`. -/
theorem order_def (a : LinearRecSpec) : a.order = a.coeffs.length :=
  rfl

/-- The order of an admissible linear recurrence specification is positive. -/
theorem order_pos (a : LinearRecSpec) : 0 < a.order :=
  List.length_pos_of_ne_nil a.coeffs_ne_nil

/-- The `i`-th coefficient `λ_i` (1-indexed), padded with `0` at `i = 0` and for `i > a.order`. -/
def coeff (a : LinearRecSpec) (i : ℕ) : ℕ :=
  if h : 1 ≤ i ∧ i ≤ a.order then a.coeffs[i - 1]'(by rw [order_def] at h; omega) else 0

/-- Definitional equality for `LinearRecSpec.coeff`. -/
theorem coeff_def (a : LinearRecSpec) (i : ℕ) :
    a.coeff i =
      if h : 1 ≤ i ∧ i ≤ a.order then a.coeffs[i - 1]'(by rw [order_def] at h; omega) else 0 :=
  rfl

/-- For `1 ≤ i ≤ a.order`, `a.coeff i` is the `(i - 1)`-th entry of `a.coeffs`. -/
theorem coeff_eq_getElem (a : LinearRecSpec) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ a.order) :
    a.coeff i = a.coeffs[i - 1]'(by rw [order_def] at hi2; omega) := by
  simp only [coeff_def, hi1, hi2, and_self, ↓reduceDIte]

/-- At index `0`, `a.coeff 0 = 0`. -/
@[simp]
theorem coeff_zero (a : LinearRecSpec) : a.coeff 0 = 0 := by
  simp [coeff_def]

/-- The first recurrence coefficient `a.coeff 1` is positive. -/
theorem coeff_one_pos (a : LinearRecSpec) : 0 < a.coeff 1 := by
  rw [a.coeff_eq_getElem le_rfl a.order_pos]
  exact a.head_pos

/-- The top recurrence coefficient `a.coeff a.order` is positive. -/
theorem coeff_order_pos (a : LinearRecSpec) : 0 < a.coeff a.order := by
  rw [a.coeff_eq_getElem a.order_pos le_rfl]
  exact a.last_pos

/-- All recurrence coefficients past the order `a.order` vanish. -/
theorem coeff_eq_zero_of_gt (a : LinearRecSpec) {i : ℕ} (hi : a.order < i) : a.coeff i = 0 := by
  have hneg : ¬ (1 ≤ i ∧ i ≤ a.order) := by omega
  simp only [coeff_def, hneg, ↓reduceDIte]

/-- Partial sum `Λ_j = ∑ i ∈ Icc 1 j, λ_i`. -/
def bigLambda (a : LinearRecSpec) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 j, a.coeff i

/-- Definitional equality for `LinearRecSpec.bigLambda`. -/
theorem bigLambda_def (a : LinearRecSpec) (j : ℕ) :
    a.bigLambda j = ∑ i ∈ Finset.Icc 1 j, a.coeff i :=
  rfl

/-- At `j = 0`, `Λ_0 = 0`. -/
@[simp]
theorem bigLambda_zero (a : LinearRecSpec) : a.bigLambda 0 = 0 := by
  simp [bigLambda_def]

/-- Recurrence relation `Λ_{j + 1} = Λ_j + λ_{j + 1}`. -/
theorem bigLambda_succ (a : LinearRecSpec) (j : ℕ) :
    a.bigLambda (j + 1) = a.bigLambda j + a.coeff (j + 1) := by
  rw [bigLambda_def, bigLambda_def, Finset.sum_Icc_succ_top (Nat.succ_pos j)]

/-- Total coefficient sum `Λ = Λ_k = ∑ i ∈ Icc 1 k, λ_i`. -/
def totalLambda (a : LinearRecSpec) : ℕ :=
  a.bigLambda a.order

/-- Definitional equality for `LinearRecSpec.totalLambda`. -/
theorem totalLambda_def (a : LinearRecSpec) : a.totalLambda = a.bigLambda a.order :=
  rfl

/-- Every admissible recurrence specification has `Λ ≥ 2`. -/
theorem two_le_totalLambda (a : LinearRecSpec) : 2 ≤ a.totalLambda := by
  by_cases h1 : a.order = 1
  · rw [totalLambda_def, h1, bigLambda_def, Finset.Icc_self, Finset.sum_singleton,
      a.coeff_eq_getElem le_rfl (by omega)]
    exact a.not_unit_order_one h1
  · have hlt : 1 < a.order := lt_of_le_of_ne a.order_pos (Ne.symm h1)
    have hsub : ({1, a.order} : Finset ℕ) ⊆ Finset.Icc 1 a.order := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Finset.mem_Icc] <;> omega
    have hsum : ∑ i ∈ ({1, a.order} : Finset ℕ), a.coeff i ≤ a.totalLambda :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair hlt.ne] at hsum
    have c1 : 1 ≤ a.coeff 1 := a.coeff_one_pos
    have ck : 1 ≤ a.coeff a.order := a.coeff_order_pos
    omega

/-- `bigLambda` is monotone in `j`. -/
theorem bigLambda_mono (a : LinearRecSpec) : Monotone a.bigLambda :=
  monotone_nat_of_le_succ fun j ↦ by rw [bigLambda_succ]; exact Nat.le_add_right _ _

/-- For `j ≥ a.order`, `Λ_j = Λ`. -/
theorem bigLambda_eq_totalLambda_of_le (a : LinearRecSpec) {j : ℕ} (hj : a.order ≤ j) :
    a.bigLambda j = a.totalLambda := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [bigLambda_succ, ih, a.coeff_eq_zero_of_gt (by omega), add_zero]

/-- `Λ_1 ≥ 1` because `λ_1 > 0`. -/
theorem one_le_bigLambda_one (a : LinearRecSpec) : 1 ≤ a.bigLambda 1 := by
  rw [bigLambda_def, Finset.Icc_self, Finset.sum_singleton]
  exact a.coeff_one_pos

/-- `Λ_j > 0` for every `j ≥ 1`. -/
theorem bigLambda_pos (a : LinearRecSpec) {j : ℕ} (hj : 1 ≤ j) : 0 < a.bigLambda j :=
  lt_of_lt_of_le a.one_le_bigLambda_one (a.bigLambda_mono hj)

/-- Minimum index `j ∈ [1, k]` with `l < Λ_j`, defaulting to `k` if `l ≥ Λ`. -/
def mu (a : LinearRecSpec) (l : ℕ) : ℕ :=
  let s := (Finset.Icc 1 a.order).filter (fun j ↦ l < a.bigLambda j)
  if h : s.Nonempty then s.min' h else a.order

/-- Definitional equality for `LinearRecSpec.mu`. -/
theorem mu_def (a : LinearRecSpec) (l : ℕ) :
    a.mu l =
      let s := (Finset.Icc 1 a.order).filter (fun j ↦ l < a.bigLambda j)
      if h : s.Nonempty then s.min' h else a.order :=
  rfl

/-- `μ_ℓ ≥ 1` for all `ℓ`. -/
theorem mu_pos (a : LinearRecSpec) (l : ℕ) : 0 < a.mu l := by
  rw [mu_def]
  dsimp only
  split_ifs with h
  · have hmem := Finset.mem_filter.mp (Finset.min'_mem _ h)
    exact (Finset.mem_Icc.mp hmem.1).1
  · exact a.order_pos

/-- `μ_ℓ ≤ k` for all `ℓ`. -/
theorem mu_le_order (a : LinearRecSpec) (l : ℕ) : a.mu l ≤ a.order := by
  rw [mu_def]
  dsimp only
  split_ifs with h
  · have hmem := Finset.mem_filter.mp (Finset.min'_mem _ h)
    exact (Finset.mem_Icc.mp hmem.1).2
  · exact le_rfl

/-- For `0 ≤ ℓ < Λ`, `ℓ < Λ_{μ_ℓ}`. -/
theorem lt_bigLambda_mu (a : LinearRecSpec) {l : ℕ} (hl : l < a.totalLambda) :
    l < a.bigLambda (a.mu l) := by
  let s := (Finset.Icc 1 a.order).filter (fun j ↦ l < a.bigLambda j)
  have hs : s.Nonempty := ⟨a.order, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨a.order_pos, le_rfl⟩, hl⟩⟩
  rw [mu_def]
  dsimp only
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · exact absurd hs h

/-- For every `ℓ`, `Λ_{μ_ℓ - 1} ≤ ℓ`. -/
theorem bigLambda_pred_mu_le (a : LinearRecSpec) (l : ℕ) : a.bigLambda (a.mu l - 1) ≤ l := by
  by_cases hl : l < a.totalLambda
  · by_cases h1 : a.mu l = 1
    · simp [h1]
    · have hpos : 1 < a.mu l := lt_of_le_of_ne (a.mu_pos l) (Ne.symm h1)
      let s := (Finset.Icc 1 a.order).filter (fun j ↦ l < a.bigLambda j)
      have hs : s.Nonempty := ⟨a.order, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨a.order_pos, le_rfl⟩, hl⟩⟩
      have hnot : a.mu l - 1 ∉ s := by
        intro hmem
        have hle := Finset.min'_le s _ hmem
        have hmu : a.mu l = s.min' hs := by
          rw [mu_def]; dsimp only; split_ifs with h
          · rfl
          · exact absurd hs h
        rw [← hmu] at hle
        omega
      have hicc : a.mu l - 1 ∈ Finset.Icc 1 a.order := by
        have := a.mu_le_order l
        rw [Finset.mem_Icc]
        omega
      simp only [s, Finset.mem_filter, hicc, true_and, not_lt] at hnot
      exact hnot
  · have hle_ord : a.mu l - 1 ≤ a.order := (Nat.sub_le _ _).trans (a.mu_le_order l)
    exact (a.bigLambda_mono hle_ord).trans (le_of_not_gt hl)

/-- For `ℓ < Λ` and `j ≥ 1`, `μ_ℓ ≤ j ↔ ℓ < Λ_j`. -/
theorem mu_le_iff (a : LinearRecSpec) {l j : ℕ} (hl : l < a.totalLambda) (hj : 1 ≤ j) :
    a.mu l ≤ j ↔ l < a.bigLambda j := by
  constructor
  · intro hmu
    exact lt_of_lt_of_le (a.lt_bigLambda_mu hl) (a.bigLambda_mono hmu)
  · intro hlt
    by_cases hjo : j ≤ a.order
    · let s := (Finset.Icc 1 a.order).filter (fun j ↦ l < a.bigLambda j)
      have hmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, hjo⟩, hlt⟩
      have hs : s.Nonempty := ⟨j, hmem⟩
      rw [mu_def]
      dsimp only
      split_ifs with h
      · exact Finset.min'_le _ j hmem
      · exact absurd hs h
    · exact (a.mu_le_order l).trans (le_of_not_ge hjo)

/-- At `ℓ = 0`, `μ_0 = 1`. -/
@[simp]
theorem mu_zero (a : LinearRecSpec) : a.mu 0 = 1 := by
  apply le_antisymm
  · exact (a.mu_le_iff (lt_of_lt_of_le (by omega) a.two_le_totalLambda) le_rfl).mpr
      a.one_le_bigLambda_one
  · exact a.mu_pos 0

/-- Exactly `λ_i` indices `ℓ ∈ {0, ..., Λ - 1}` satisfy `μ_ℓ = i` for each `i ≥ 1`. -/
theorem card_filter_mu_eq (a : LinearRecSpec) {i : ℕ} (hi : 1 ≤ i) :
    ((Finset.range a.totalLambda).filter (fun l ↦ a.mu l = i)).card = a.coeff i := by
  by_cases hio : a.order < i
  · rw [a.coeff_eq_zero_of_gt hio, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l _ hmu
    have := a.mu_le_order l
    omega
  · have hi_ord : i ≤ a.order := le_of_not_gt hio
    have hset :
        (Finset.range a.totalLambda).filter (fun l ↦ a.mu l = i) =
          Finset.Ico (a.bigLambda (i - 1)) (a.bigLambda i) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hl, rfl⟩
        exact ⟨a.bigLambda_pred_mu_le l, a.lt_bigLambda_mu hl⟩
      · rintro ⟨hlow, hhigh⟩
        have hlt_tot : l < a.totalLambda := lt_of_lt_of_le hhigh (a.bigLambda_mono hi_ord)
        refine ⟨hlt_tot, le_antisymm ((a.mu_le_iff hlt_tot hi).mpr hhigh) ?_⟩
        by_cases hi1 : i = 1
        · subst hi1; exact a.mu_pos l
        · have him1 : 1 ≤ i - 1 := by omega
          by_contra hlt
          have := (a.mu_le_iff hlt_tot him1).mp (by omega)
          omega
    rw [hset, Nat.card_Ico]
    have hsucc : i - 1 + 1 = i := by omega
    have hbig : a.bigLambda i = a.bigLambda (i - 1) + a.coeff i := by
      calc
        a.bigLambda i = a.bigLambda (i - 1 + 1) := by rw [hsucc]
        _ = a.bigLambda (i - 1) + a.coeff (i - 1 + 1) := a.bigLambda_succ (i - 1)
        _ = a.bigLambda (i - 1) + a.coeff i := by rw [hsucc]
    omega

/-- The linear recurrent sequence `(a_n)_{n : ℤ}` with `a_n = 1` for `n ≤ 0` and
`a_n = ∑_{i=1}^k λ_i a_{n-i}` for `n > 0`. -/
def seq (a : LinearRecSpec) (n : ℤ) : ℕ :=
  if _hn : 0 < n then
    ∑ i ∈ Finset.Icc 1 a.order,
      a.coeff i * (if _hi : 1 ≤ (i : ℤ) ∧ 0 < n - i then a.seq (n - i) else 1)
  else 1
termination_by n.natAbs
decreasing_by omega

/-- For `n ≤ 0`, `a.seq n = 1`. -/
theorem seq_le_zero (a : LinearRecSpec) {n : ℤ} (hn : n ≤ 0) : a.seq n = 1 := by
  have hneg : ¬ 0 < n := not_lt.mpr hn
  rw [seq]
  simp only [hneg, ↓reduceDIte]

/-- For `n > 0`, `a.seq n` satisfies `∑ i ∈ Icc 1 a.order, a.coeff i * a.seq (n - i)`. -/
theorem seq_pos_rec (a : LinearRecSpec) {n : ℤ} (hn : 0 < n) :
    a.seq n = ∑ i ∈ Finset.Icc 1 a.order, a.coeff i * a.seq (n - i) := by
  conv_lhs => rw [seq]
  simp only [hn, ↓reduceDIte]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  split_ifs with h
  · rfl
  · rw [a.seq_le_zero (by omega)]

/-- Natural-number form of the recurrence for `a.seq n` when `n > 0`. -/
theorem seq_nat_rec (a : LinearRecSpec) {n : ℕ} (hn : 0 < n) :
    a.seq n = ∑ i ∈ Finset.Icc 1 a.order, a.coeff i * a.seq ((n : ℤ) - i) :=
  a.seq_pos_rec (Int.natCast_pos.mpr hn)

/-- Shifted natural-number form `a.seq (n + a.order)` of the linear recurrence. -/
theorem seq_nat_add_order (a : LinearRecSpec) (n : ℕ) :
    a.seq (n + a.order : ℕ) =
      ∑ i ∈ Finset.Icc 1 a.order, a.coeff i * a.seq (n + a.order - i : ℕ) := by
  have hpos : 0 < ((n + a.order : ℕ) : ℤ) := by
    exact_mod_cast Nat.add_pos_right n a.order_pos
  rw [a.seq_pos_rec hpos]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hio : i ≤ a.order := (Finset.mem_Icc.mp hi).2
  have hcast : ((n + a.order : ℕ) : ℤ) - (i : ℤ) = ((n + a.order - i : ℕ) : ℤ) := by omega
  rw [hcast]

/-- Every term `a.seq n` (`n : ℤ`) is at least `1`. -/
theorem one_le_seq (a : LinearRecSpec) (n : ℤ) : 1 ≤ a.seq n := by
  by_cases hn : n ≤ 0
  · rw [a.seq_le_zero hn]
  · have hpos : 0 < n := lt_of_not_ge hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m + 1 : ℕ) := ⟨n.natAbs - 1, by omega⟩
    clear hn hpos
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rw [a.seq_pos_rec (by omega)]
      have h1 : 1 ∈ Finset.Icc 1 a.order := Finset.mem_Icc.mpr ⟨le_rfl, a.order_pos⟩
      have hterm : a.coeff 1 * a.seq ((m + 1 : ℕ) - (1 : ℕ)) ≤
          ∑ i ∈ Finset.Icc 1 a.order, a.coeff i * a.seq ((m + 1 : ℕ) - i) := by
        simpa using Finset.single_le_sum (f := fun i ↦ a.coeff i * a.seq ((m + 1 : ℕ) - i))
          (fun _ _ ↦ Nat.zero_le _) h1
      have hprev : 1 ≤ a.seq ((m + 1 : ℕ) - (1 : ℕ)) := by
        cases m with
        | zero => simp [a.seq_le_zero]
        | succ k =>
          rw [show ((k + 1 + 1 : ℕ) : ℤ) - (1 : ℕ) = ((k + 1 : ℕ) : ℤ) by omega]
          exact ih k (Nat.lt_succ_self k)
      have hmul : 1 ≤ a.coeff 1 * a.seq ((m + 1 : ℕ) - (1 : ℕ)) :=
        Nat.mul_pos a.coeff_one_pos hprev
      exact hmul.trans hterm

/-- At `n = 1`, `a_1 = Λ`. -/
theorem seq_one_eq_totalLambda (a : LinearRecSpec) : a.seq 1 = a.totalLambda := by
  rw [a.seq_pos_rec zero_lt_one, totalLambda_def, bigLambda_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  rw [a.seq_le_zero (by omega), mul_one]

/-- On `ℕ`, `n ↦ a.seq n` is strictly increasing. -/
theorem seq_strictMono_nat (a : LinearRecSpec) : StrictMono (fun n : ℕ ↦ a.seq n) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [Nat.cast_zero, a.seq_le_zero le_rfl, Nat.zero_add, Nat.cast_one,
        a.seq_one_eq_totalLambda]
      exact lt_of_lt_of_le (by omega) a.two_le_totalLambda
    | succ m =>
      have hmono_int : ∀ x y : ℤ, x ≤ y → y ≤ (m + 1 : ℤ) → a.seq x ≤ a.seq y := by
        intro x y hxy hy
        by_cases hy0 : y ≤ 0
        · rw [a.seq_le_zero (hxy.trans hy0), a.seq_le_zero hy0]
        · by_cases hx0 : x ≤ 0
          · rw [a.seq_le_zero hx0]; exact a.one_le_seq y
          · have hstep : ∀ k d : ℕ, k + d ≤ m + 1 → a.seq k ≤ a.seq (k + d : ℕ) := by
              intro k d hkd
              induction d with
              | zero => simp
              | succ d ihd =>
                have hlt := ih (k + d) (by omega)
                have h1 : a.seq (k + d : ℕ) ≤ a.seq (k + (d + 1) : ℕ) := by
                  exact_mod_cast hlt.le
                exact (ihd (by omega)).trans h1
            have hx_eq : x = (x.natAbs : ℤ) := by omega
            have hy_eq : y = ((x.natAbs + (y.natAbs - x.natAbs) : ℕ) : ℤ) := by omega
            rw [hx_eq, hy_eq]
            exact hstep x.natAbs (y.natAbs - x.natAbs) (by omega)
      rw [a.seq_pos_rec (by omega), a.seq_pos_rec (by omega)]
      refine Finset.sum_lt_sum ?_ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, a.order_pos⟩, ?_⟩
      · intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        exact Nat.mul_le_mul_left _ (hmono_int _ _ (by omega) (by omega))
      · refine Nat.mul_lt_mul_of_pos_left ?_ a.coeff_one_pos
        have hlt := ih m (Nat.lt_succ_self m)
        rw [show ((m + 1 : ℕ) : ℤ) - (1 : ℕ) = (m : ℤ) by omega,
          show ((m + 1 + 1 : ℕ) : ℤ) - (1 : ℕ) = ((m + 1 : ℕ) : ℤ) by omega]
        exact hlt

/-- On `ℤ`, `a.seq` is monotone. -/
theorem seq_mono (a : LinearRecSpec) : Monotone a.seq := by
  intro x y hxy
  by_cases hy : y ≤ 0
  · rw [a.seq_le_zero (hxy.trans hy), a.seq_le_zero hy]
  · by_cases hx : x ≤ 0
    · rw [a.seq_le_zero hx]; exact a.one_le_seq y
    · have hle : x.natAbs ≤ y.natAbs := by omega
      rw [show x = (x.natAbs : ℤ) by omega, show y = (y.natAbs : ℤ) by omega]
      exact a.seq_strictMono_nat.monotone hle

/-- Rational coercion `n ↦ (a.seq n : ℚ)` of `a.seq` on `ℕ`. -/
def seqRat (a : LinearRecSpec) (n : ℕ) : ℚ :=
  (a.seq n : ℚ)

/-- Definitional equality for `LinearRecSpec.seqRat`. -/
theorem seqRat_def (a : LinearRecSpec) (n : ℕ) : a.seqRat n = (a.seq n : ℚ) :=
  rfl

/-- Bridge from `LinearRecSpec` to Mathlib's `LinearRecurrence ℚ`, reversing the coefficient list
to match `u (n + k) = ∑ i : Fin k, coeffs i * u (n + i)`. -/
def toLinearRecurrence (a : LinearRecSpec) : LinearRecurrence ℚ :=
  ⟨a.order, fun i ↦ (a.coeff (a.order - i) : ℚ)⟩

/-- `a.seqRat` is a solution of `a.toLinearRecurrence`. -/
theorem isSolution_seqRat (a : LinearRecSpec) : a.toLinearRecurrence.IsSolution a.seqRat := by
  intro n
  change (a.seq (n + a.order : ℕ) : ℚ) =
    ∑ i : Fin a.order, (a.coeff (a.order - i) : ℚ) * (a.seq (n + i : ℕ) : ℚ)
  rw [a.seq_nat_add_order n]
  push_cast
  refine (Finset.sum_bij (s := (Finset.univ : Finset (Fin a.order)))
    (t := Finset.Icc 1 a.order) (fun i _ ↦ a.order - (i : ℕ)) ?_ ?_ ?_ ?_).symm
  · intro i _
    exact Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt i.isLt, Nat.sub_le _ _⟩
  · intro i₁ _ i₂ _ h
    ext
    omega
  · intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjo : j ≤ a.order := (Finset.mem_Icc.mp hj).2
    refine ⟨⟨a.order - j, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only
    omega
  · intro i _
    rw [show n + a.order - (a.order - (i : ℕ)) = n + (i : ℕ) by omega, Nat.cast_add]

/-- Characteristic polynomial of `a.toLinearRecurrence` in `X^k - ∑_{i=1}^k λ_i X^{k-i}`
form. -/
theorem charPoly_toLinearRecurrence (a : LinearRecSpec) :
    a.toLinearRecurrence.charPoly =
      Polynomial.X ^ a.order -
        ∑ i ∈ Finset.Icc 1 a.order,
          Polynomial.C (a.coeff i : ℚ) * Polynomial.X ^ (a.order - i) := by
  rw [LinearRecurrence.charPoly]
  simp only [toLinearRecurrence, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
  congr 1
  refine Finset.sum_bij (s := (Finset.univ : Finset (Fin a.order)))
    (t := Finset.Icc 1 a.order) (fun i _ ↦ a.order - (i : ℕ)) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt i.isLt, Nat.sub_le _ _⟩
  · intro i₁ _ i₂ _ h
    ext
    omega
  · intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjo : j ≤ a.order := (Finset.mem_Icc.mp hj).2
    refine ⟨⟨a.order - j, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only
    omega
  · intro i _
    rw [show a.order - (a.order - (i : ℕ)) = (i : ℕ) by omega]

/-- Successive difference `Δ_i = a_{i + 1} - a_i` for `i : ℕ`. -/
def delta (a : LinearRecSpec) (i : ℕ) : ℕ :=
  a.seq (i + 1 : ℕ) - a.seq i

/-- Definitional equality for `LinearRecSpec.delta`. -/
theorem delta_def (a : LinearRecSpec) (i : ℕ) : a.delta i = a.seq (i + 1 : ℕ) - a.seq i :=
  rfl

/-- `Δ_i ≥ 1` for every `i : ℕ`. -/
theorem one_le_delta (a : LinearRecSpec) (i : ℕ) : 1 ≤ a.delta i := by
  have hlt : a.seq i < a.seq (i + 1 : ℕ) := a.seq_strictMono_nat (Nat.lt_add_one i)
  rw [delta_def]
  omega

/-- Additive form `a_{i + 1} = a_i + Δ_i`. -/
theorem seq_add_one_eq_seq_add_delta (a : LinearRecSpec) (i : ℕ) :
    a.seq (i + 1 : ℕ) = a.seq i + a.delta i := by
  have hle : a.seq i ≤ a.seq (i + 1 : ℕ) := a.seq_strictMono_nat.monotone (Nat.le_add_right i 1)
  rw [delta_def]
  omega

/-- Concrete verification of `Λ_j`, `Λ`, `μ_ℓ`, and `a_0..a_6` for `[1, 2, 0, 3]` (Appendix A.3). -/
theorem ex1203_checks :
    (ex1203.bigLambda 1 = 1 ∧ ex1203.bigLambda 2 = 3 ∧ ex1203.bigLambda 3 = 3 ∧
      ex1203.totalLambda = 6) ∧
      ((List.range 6).map ex1203.mu = [1, 2, 2, 4, 4, 4]) ∧
      ((List.range 7).map (fun i ↦ ex1203.seq i) = [1, 6, 11, 26, 51, 121, 256]) := by
  have hl :
      ex1203.bigLambda 1 = 1 ∧ ex1203.bigLambda 2 = 3 ∧ ex1203.bigLambda 3 = 3 ∧
        ex1203.totalLambda = 6 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  have hmu : (List.range 6).map ex1203.mu = [1, 2, 2, 4, 4, 4] := by decide
  have hc1 : ex1203.coeff 1 = 1 := rfl
  have hc2 : ex1203.coeff 2 = 2 := rfl
  have hc3 : ex1203.coeff 3 = 0 := rfl
  have hc4 : ex1203.coeff 4 = 3 := rfl
  have hord : ex1203.order = 4 := rfl
  have h0 : ex1203.seq 0 = 1 := ex1203.seq_le_zero le_rfl
  have hm1 : ex1203.seq (-1) = 1 := ex1203.seq_le_zero (by omega)
  have hm2 : ex1203.seq (-2) = 1 := ex1203.seq_le_zero (by omega)
  have h1 : ex1203.seq 1 = 6 := by rw [ex1203.seq_one_eq_totalLambda, hl.2.2.2]
  have h2 : ex1203.seq 2 = 11 := by
    rw [ex1203.seq_pos_rec (by omega), hord]
    simp [Finset.sum_Icc_succ_top, hc1, hc2, hc3, hc4, h1, h0, hm1, hm2]
  have h3 : ex1203.seq 3 = 26 := by
    rw [ex1203.seq_pos_rec (by omega), hord]
    simp [Finset.sum_Icc_succ_top, hc1, hc2, hc3, hc4, h2, h1, h0, hm1]
  have h4 : ex1203.seq 4 = 51 := by
    rw [ex1203.seq_pos_rec (by omega), hord]
    simp [Finset.sum_Icc_succ_top, hc1, hc2, hc3, hc4, h3, h2, h1, h0]
  have h5 : ex1203.seq 5 = 121 := by
    rw [ex1203.seq_pos_rec (by omega), hord]
    simp [Finset.sum_Icc_succ_top, hc1, hc2, hc3, hc4, h4, h3, h2, h1]
  have h6 : ex1203.seq 6 = 256 := by
    rw [ex1203.seq_pos_rec (by omega), hord]
    simp [Finset.sum_Icc_succ_top, hc1, hc2, hc3, hc4, h5, h4, h3, h2]
  refine ⟨hl, hmu, ?_⟩
  simp [List.range_succ, h0, h1, h2, h3, h4, h5, h6]

end LinearRecSpec

end LinearRecSpec

section NestedRec

/-- Fox's nested argument operator `R(C, n, d, s, l)`:
`R(C, n, 0, s, l) = n - l` and
`R(C, n, d + 1, s, l) = R(C, n, d, s, l) - s - C (R(C, n, d, s, l) - 1)`. -/
def nestedArg (C : ℤ → ℤ) (n : ℤ) : ℕ → ℤ → ℤ → ℤ
  | 0, _, l => n - l
  | d + 1, s, l =>
    let prev := nestedArg C n d s l
    prev - s - C (prev - 1)

/-- Definitional equality for `nestedArg` at depth `0`. -/
@[simp]
theorem nestedArg_zero (C : ℤ → ℤ) (n s l : ℤ) : nestedArg C n 0 s l = n - l :=
  rfl

/-- Definitional equality for `nestedArg` at depth `d + 1`. -/
@[simp]
theorem nestedArg_succ (C : ℤ → ℤ) (n : ℤ) (d : ℕ) (s l : ℤ) :
    nestedArg C n (d + 1) s l = nestedArg C n d s l - s - C (nestedArg C n d s l - 1) :=
  rfl

/-- Lift a sequence `C : ℕ → ℕ` to `ℤ → ℤ`, mapping negative integers to `0`. -/
def liftNat (C : ℕ → ℕ) : ℤ → ℤ
  | .ofNat m => (C m : ℤ)
  | .negSucc _ => 0

/-- Evaluating `liftNat C` on a natural number cast `(m : ℤ)` yields `(C m : ℤ)`. -/
@[simp]
theorem liftNat_natCast (C : ℕ → ℕ) (m : ℕ) : liftNat C (m : ℤ) = (C m : ℤ) :=
  rfl

/-- Evaluating `liftNat C` on `Int.negSucc m` yields `0`. -/
theorem liftNat_negSucc (C : ℕ → ℕ) (m : ℕ) : liftNat C (Int.negSucc m) = 0 :=
  rfl

/-- `liftNat C z` is always nonnegative. -/
theorem liftNat_nonneg (C : ℕ → ℕ) (z : ℤ) : 0 ≤ liftNat C z := by
  cases z with
  | ofNat m => exact Int.natCast_nonneg (C m)
  | negSucc _ => exact le_rfl

/-- On nonnegative integers `0 ≤ z`, `liftNat C z = (C z.natAbs : ℤ)`. -/
theorem liftNat_of_nonneg (C : ℕ → ℕ) {z : ℤ} (hz : 0 ≤ z) :
    liftNat C z = (C z.natAbs : ℤ) := by
  cases z with
  | ofNat m => rfl
  | negSucc m => exact absurd hz (by omega)

/-- Predicate stating that `C : ℕ → ℕ` solves the nested recurrence `C_a` associated with linear
recurrence specification `a`, shift `s`, and initial conditions `ic` on `1 ≤ n ≤ t`. Every nested
argument `nestedArg (liftNat C) n d s l` for `l < Λ` and `0 ≤ d ≤ μ_l` is required to stay at least
`1` when `n > t`. -/
def IsNestedRecSolution (a : LinearRecSpec) (s t : ℕ) (ic C : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → n ≤ t → C n = ic n) ∧
    ∀ n, t < n →
      (∀ l < a.totalLambda, ∀ d ≤ a.mu l, 1 ≤ nestedArg (liftNat C) n d s l) ∧
        C n =
          ∑ l ∈ Finset.range a.totalLambda,
            C (Int.natAbs (nestedArg (liftNat C) n (a.mu l) s l))

/-- Definitional equality for `IsNestedRecSolution`. -/
theorem isNestedRecSolution_def (a : LinearRecSpec) (s t : ℕ) (ic C : ℕ → ℕ) :
    IsNestedRecSolution a s t ic C =
      ((∀ n, 1 ≤ n → n ≤ t → C n = ic n) ∧
        ∀ n, t < n →
          (∀ l < a.totalLambda, ∀ d ≤ a.mu l, 1 ≤ nestedArg (liftNat C) n d s l) ∧
            C n =
              ∑ l ∈ Finset.range a.totalLambda,
                C (Int.natAbs (nestedArg (liftNat C) n (a.mu l) s l))) :=
  rfl

/-- For `s ≥ 0` and `l ≥ 0`, `nestedArg (liftNat C) n d s l ≤ n` at every depth `d`. -/
theorem nestedArg_le (C : ℕ → ℕ) (n : ℤ) (d : ℕ) {s l : ℤ} (hs : 0 ≤ s) (hl : 0 ≤ l) :
    nestedArg (liftNat C) n d s l ≤ n := by
  induction d with
  | zero => rw [nestedArg_zero]; omega
  | succ d ih =>
    rw [nestedArg_succ]
    have hnonneg := liftNat_nonneg C (nestedArg (liftNat C) n d s l - 1)
    omega

/-- `nestedArg (liftNat C) n d s l` is antitone in the depth `d` when `s ≥ 0`. -/
theorem nestedArg_antitone_depth (C : ℕ → ℕ) (n : ℤ) {s : ℤ} (hs : 0 ≤ s) (l : ℤ)
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    nestedArg (liftNat C) n d₂ s l ≤ nestedArg (liftNat C) n d₁ s l := by
  induction hd with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [nestedArg_succ]
    have hnonneg := liftNat_nonneg C (nestedArg (liftNat C) n k s l - 1)
    omega

private theorem nestedArg_strict_lt_of_prefix (C : ℕ → ℕ) {n s l : ℕ} (hn : 1 < n)
    (hC : ∀ m, 1 ≤ m → m < n → 1 ≤ C m) {d : ℕ} (hd : 1 ≤ d) :
    nestedArg (liftNat C) n d s l < n := by
  have h1 : nestedArg (liftNat C) n 1 s l < n := by
    rw [nestedArg_succ, nestedArg_zero]
    by_cases hle : (n : ℤ) - l ≤ 1
    · have hnonneg := liftNat_nonneg C ((n : ℤ) - l - 1)
      omega
    · have hm1 : 1 ≤ ((n : ℤ) - l - 1).natAbs := by omega
      have hmn : ((n : ℤ) - l - 1).natAbs < n := by omega
      have hlift : 1 ≤ liftNat C ((n : ℤ) - l - 1) := by
        rw [liftNat_of_nonneg C (by omega)]
        exact_mod_cast hC _ hm1 hmn
      omega
  exact lt_of_le_of_lt
    (nestedArg_antitone_depth C n (Int.natCast_nonneg s) l hd) h1

/-- When `∀ m ≥ 1, 1 ≤ C m` and `n > 1`, `nestedArg (liftNat C) n d s l < n` for every positive
depth `d ≥ 1`. -/
theorem nestedArg_strict_lt (C : ℕ → ℕ) (hC : ∀ m, 1 ≤ m → 1 ≤ C m)
    {n s l : ℕ} (hn : 1 < n) {d : ℕ} (hd : 1 ≤ d) :
    nestedArg (liftNat C) n d s l < n :=
  nestedArg_strict_lt_of_prefix C hn (fun m hm _ ↦ hC m hm) hd

/-- Any solution of `IsNestedRecSolution` with positive initial conditions (`ic n ≥ 1` on
`1 ≤ n ≤ t`) satisfies `C n ≥ 1` for all `n ≥ 1`. -/
theorem one_le_of_isNestedRecSolution {a : LinearRecSpec} {s t : ℕ} {ic C : ℕ → ℕ}
    (h : IsNestedRecSolution a s t ic C) (hic : ∀ n, 1 ≤ n → n ≤ t → 1 ≤ ic n)
    {n : ℕ} (hn : 1 ≤ n) : 1 ≤ C n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnt : n ≤ t
    · rw [h.1 n hn hnt]
      exact hic n hn hnt
    · obtain ⟨hargs, hsum⟩ := h.2 n (lt_of_not_ge hnt)
      have h1_tot : 1 < a.totalLambda := lt_of_lt_of_le (by omega) a.two_le_totalLambda
      have hpos1 := hargs 1 h1_tot 0 (Nat.zero_le _)
      rw [nestedArg_zero] at hpos1
      have h0_tot : 0 < a.totalLambda := lt_trans zero_lt_one h1_tot
      have hge1 := hargs 0 h0_tot (a.mu 0) le_rfl
      have hlt_n := nestedArg_strict_lt_of_prefix C (s := s) (l := 0)
        (by omega) (fun m hm hmn ↦ ih m hmn hm) (a.mu_pos 0)
      have hge1' : 1 ≤ nestedArg (liftNat C) n (a.mu 0) s (0 : ℕ) := by simpa using hge1
      have hC0 : 1 ≤ C (Int.natAbs (nestedArg (liftNat C) n (a.mu 0) s (0 : ℕ))) :=
        ih _ (by omega) (by omega)
      have hle : C (Int.natAbs (nestedArg (liftNat C) n (a.mu 0) s (0 : ℕ))) ≤ C n := by
        rw [hsum]
        simpa using Finset.single_le_sum
          (f := fun l ↦ C (Int.natAbs (nestedArg (liftNat C) n (a.mu l) s l)))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr h0_tot)
      exact hC0.trans hle

/-- Uniqueness of solutions to `IsNestedRecSolution` with positive initial conditions on
`1 ≤ n ≤ t`. -/
theorem eq_of_isNestedRecSolution {a : LinearRecSpec} {s t : ℕ} {ic C₁ C₂ : ℕ → ℕ}
    (h₁ : IsNestedRecSolution a s t ic C₁) (h₂ : IsNestedRecSolution a s t ic C₂)
    (hic : ∀ n, 1 ≤ n → n ≤ t → 1 ≤ ic n) {n : ℕ} (hn : 1 ≤ n) : C₁ n = C₂ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnt : n ≤ t
    · rw [h₁.1 n hn hnt, h₂.1 n hn hnt]
    · obtain ⟨hargs₁, hsum₁⟩ := h₁.2 n (lt_of_not_ge hnt)
      obtain ⟨hargs₂, hsum₂⟩ := h₂.2 n (lt_of_not_ge hnt)
      have h1_tot : 1 < a.totalLambda := lt_of_lt_of_le (by omega) a.two_le_totalLambda
      have hpos1 := hargs₁ 1 h1_tot 0 (Nat.zero_le _)
      rw [nestedArg_zero] at hpos1
      have hn1 : 1 < n := by omega
      have hC₂_pos : ∀ m, 1 ≤ m → 1 ≤ C₂ m :=
        fun _ hm ↦ one_le_of_isNestedRecSolution h₂ hic hm
      have harg_eq :
          ∀ l < a.totalLambda, ∀ d ≤ a.mu l,
            nestedArg (liftNat C₁) n d s l = nestedArg (liftNat C₂) n d s l := by
        intro l hl d hd
        induction d with
        | zero => rfl
        | succ d ihd =>
          have hprev_eq := ihd (Nat.le_of_succ_le hd)
          have hprev_pos := hargs₁ l hl d (Nat.le_of_succ_le hd)
          have hprev_le : nestedArg (liftNat C₁) n d s l ≤ n :=
            nestedArg_le C₁ n d (Int.natCast_nonneg s) (Int.natCast_nonneg l)
          rw [nestedArg_succ, nestedArg_succ, hprev_eq]
          set p := nestedArg (liftNat C₂) n d s l
          have h1' := hargs₁ l hl (d + 1) hd
          have h2' := hargs₂ l hl (d + 1) hd
          rw [nestedArg_succ, hprev_eq] at h1'
          rw [nestedArg_succ] at h2'
          change 1 ≤ p - s - liftNat C₂ (p - 1) at h2'
          by_cases hp1 : p = 1
          · have h0z : (1 : ℤ) - 1 = ((0 : ℕ) : ℤ) := rfl
            have hC1_zero : C₁ 0 = 0 := by
              rw [hp1, h0z, liftNat_natCast] at h1'
              omega
            have hC2_zero : C₂ 0 = 0 := by
              rw [hp1, h0z, liftNat_natCast] at h2'
              omega
            rw [hp1, h0z, liftNat_natCast, liftNat_natCast, hC1_zero, hC2_zero]
          · have hp2 : 2 ≤ p := by omega
            have heq := ih _ (by omega : (p - 1).natAbs < n) (by omega : 1 ≤ (p - 1).natAbs)
            rw [liftNat_of_nonneg C₁ (by omega), liftNat_of_nonneg C₂ (by omega), heq]
      rw [hsum₁, hsum₂]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlt : l < a.totalLambda := Finset.mem_range.mp hl
      have heq_arg := harg_eq l hlt (a.mu l) le_rfl
      have hpos_arg := hargs₂ l hlt (a.mu l) le_rfl
      have hlt_n := nestedArg_strict_lt C₂ hC₂_pos (s := s) (l := l) hn1 (a.mu_pos l)
      rw [heq_arg]
      exact ih _ (by omega) (by omega)

/-- Every generalized Conolly sequence `genConolly s` solves the nested recurrence `C_a` for
`LinearRecSpec.conolly = [2]` with shift `s`, cutoff `t = s + 2`, and initial condition
`n ↦ if n ≤ s + 1 then 1 else 2`. -/
theorem genConolly_isNestedRecSolution (s : ℕ) :
    IsNestedRecSolution LinearRecSpec.conolly s (s + 2)
      (fun n ↦ if n ≤ s + 1 then 1 else 2) (genConolly s) := by
  have htot : LinearRecSpec.conolly.totalLambda = 2 := by decide
  have hmu0 : LinearRecSpec.conolly.mu 0 = 1 := by simp
  have hmu1 : LinearRecSpec.conolly.mu 1 = 1 := by decide
  refine ⟨fun n hn1 hnt ↦ ?_, fun n htn ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · exact (genConolly_spec_init s).1 hn1 h
    · have : n = s + 2 := by omega
      subst this
      exact (genConolly_spec_init s).2
  · have hsub1 : genConolly s (n - 1) ≤ (n - 1) - s := genConolly_le_sub s (by omega)
    have hsub2 : genConolly s (n - 2) ≤ (n - 2) - s := genConolly_le_sub s (by omega)
    have hpos0 : 1 ≤ (n : ℤ) - s - genConolly s (n - 1) := by omega
    have hpos1 : 1 ≤ (n : ℤ) - 1 - s - genConolly s (n - 2) := by omega
    have hnm1 : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
    have hnm2 : (n : ℤ) - 1 - 1 = ((n - 2 : ℕ) : ℤ) := by omega
    refine ⟨fun l hl d hd ↦ ?_, ?_⟩
    · rw [htot] at hl
      rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
      · rw [hmu0] at hd
        rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
        · simp; omega
        · simp only [nestedArg_succ, nestedArg_zero, Nat.cast_zero, sub_zero]
          rw [hnm1, liftNat_natCast]
          exact hpos0
      · rw [hmu1] at hd
        rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
        · simp; omega
        · simp only [nestedArg_succ, nestedArg_zero, Nat.cast_one]
          rw [hnm2, liftNat_natCast]
          exact hpos1
    · rw [htot, Finset.sum_range_succ, Finset.sum_range_one, hmu0, hmu1]
      simp only [nestedArg_succ, nestedArg_zero, Nat.cast_zero, sub_zero, Nat.cast_one]
      rw [hnm2, hnm1, liftNat_natCast, liftNat_natCast]
      have ha1 :
          Int.natAbs ((n : ℤ) - s - genConolly s (n - 1)) = n - s - genConolly s (n - 1) := by
        omega
      have ha2 :
          Int.natAbs (((n - 1 : ℕ) : ℤ) - s - genConolly s (n - 2)) =
            n - s - 1 - genConolly s (n - 2) := by
        omega
      rw [ha1, ha2, genConolly_rec s htn]

/-- Any solution to the `LinearRecSpec.conolly` nested recurrence with standard initial conditions
agrees with `genConolly s` on all positive integers `n ≥ 1`. -/
theorem eq_genConolly_of_isNestedRecSolution {s : ℕ} {C : ℕ → ℕ}
    (h : IsNestedRecSolution LinearRecSpec.conolly s (s + 2)
      (fun n ↦ if n ≤ s + 1 then 1 else 2) C)
    {n : ℕ} (hn : 1 ≤ n) : C n = genConolly s n :=
  eq_of_isNestedRecSolution h (genConolly_isNestedRecSolution s)
    (fun m _ _ ↦ by split_ifs <;> omega) hn

end NestedRec

end Papers.arxiv_2203_09340
