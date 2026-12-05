module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Milan Janjić, "Cassini, d'Ocagne, and Vajda
identities for n-step Fibonacci numbers", arXiv:2201.06269 (v1), https://arxiv.org/abs/2201.06269.
Original paper copyright (c) 2022 Milan Janjić, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Tactic.Positivity

/-!
# Bilateral `n`-Step Fibonacci, Determinant `n`-Step Fibonacci, Fibonacci, and Tribonacci Sequences

This module develops the bilateral `ℤ`-indexed theory of `n`-step Fibonacci sequences underlying
Milan Janjić, *Cassini, d'Ocagne, and Vajda identities for $n$-step Fibonacci numbers*
(`arXiv:2201.06269v1`).

For every positive step order `n = m + 1`, we construct the invertible companion state-shift
permutation `Int.nStepShift m : Equiv.Perm (Fin (m + 1) → ℤ)` on `ℤ^(m + 1)` and define the
bilateral `n`-step Fibonacci sequence `Int.nStepFib n : ℤ → ℤ` via integer group powers `(· ^ ·)`
applied to the initial state vector `Int.nStepInit m = (0, …, 0, 1)`. Because `zpow` satisfies
`σ ^ (l + 1) = σ * σ ^ l` for all `l : ℤ`, the `n`-step recurrence holds uniformly across all
positive, zero, and negative indices without case splits.

We also formalize the homogeneous `LinearRecurrence` model `LinearRecurrence.nStepLinearRecurrence`,
the one-step shifted determinant sequence `Int.detNStepFib n k = Int.nStepFib n (k + 1)` together
with its initial power-of-two characterization, and the specializations `Int.intFib` (bridged to
`Nat.fib` on nonnegative and negative indices) and `Int.tribonacci`.

## Main declarations

* `LinearRecurrence.nStepLinearRecurrence`, `LinearRecurrence.nStepLinearRecurrence_def`,
  `LinearRecurrence.isSolution_nStepLinearRecurrence_iff`: the order-`n` homogeneous linear
  recurrence with unit coefficients over any commutative ring.
* `Int.nStepShift`, `Int.nStepInit`, `Int.nStepFib`, `Int.nStepFib_def`: invertible state-shift
  permutation, initial state vector, and bilateral `n`-step Fibonacci sequence.
* `Int.nStepFib_one`, `Int.nStepFib_eq_zero_of_init`, `Int.nStepFib_zero`, `Int.nStepFib_one_left`,
  `Int.nStepFib_eq_sum`, `Int.nStepFib_add_eq_sum`, `Int.nStepFib_add_one_eq_two_mul_sub`,
  `Int.nStepFib_add_one_eq_two_pow`, `Int.nStepFib_pos`, `Int.isSolution_nStepFib`: initial values,
  bilateral recurrence, telescoping doubling law, power-of-two initial segment, positivity, and
  `LinearRecurrence.IsSolution` bridge for `Int.nStepFib`.
* `Int.detNStepFib`, `Int.detNStepFib_def`, `Int.detNStepFib_eq_nStepFib_add_one`,
  `Int.detNStepFib_zero`, `Int.detNStepFib_one`, `Int.detNStepFib_eq_zero_of_neg`,
  `Int.detNStepFib_eq_two_pow`, `Int.detNStepFib_eq_sum`, `Int.detNStepFib_add_eq_sum`,
  `Int.eq_detNStepFib_of_two_pow_of_rec`: the shifted determinant `n`-step Fibonacci sequence and
  its uniqueness characterization from power-of-two initial values.
* `Int.intFib`, `Int.intFib_def`, `Int.nStepFib_two_eq_intFib`, `Int.intFib_natCast`,
  `Int.intFib_zero`, `Int.intFib_one`, `Int.intFib_two`, `Int.intFib_add_two`, `Int.intFib_neg`:
  bilateral Fibonacci numbers and their bridge to `Nat.fib`.
* `Int.tribonacci`, `Int.tribonacci_def`, `Int.nStepFib_three_eq_tribonacci`,
  `Int.tribonacci_neg_one` through `Int.tribonacci_seven`, `Int.tribonacci_add_three`: bilateral
  Tribonacci numbers, concrete evaluations, and three-step recurrence.

## Source correspondence

* `arXiv:2201.06269v1`, Section 1 (`lines 84–93`, sequence $F^{(n)}_r = \det Q_r$ with
  $F^{(n)}_1 = 1, F^{(n)}_2 = 2, \dots, F^{(n)}_n = 2^{n-1}$ and $n$-step recurrence):
  `Int.detNStepFib`, `Int.detNStepFib_eq_two_pow`, `Int.detNStepFib_eq_sum`,
  `Int.eq_detNStepFib_of_two_pow_of_rec`.
* `arXiv:2201.06269v1`, Sections 2–4 (`lines 112–281`, bilateral standard $n$-step Fibonacci
  numbers $F^{(n)}_k$, Fibonacci numbers $F_k$, and Tribonacci numbers $T_k$):
  `Int.nStepFib`, `Int.nStepFib_eq_sum`, `Int.nStepFib_add_one_eq_two_pow`,
  `Int.isSolution_nStepFib`, `Int.intFib`, `Int.intFib_natCast`, `Int.intFib_neg`,
  `Int.tribonacci`, `Int.tribonacci_add_three`.
-/

@[expose] public section

namespace Papers.arxiv_2201_06269

namespace LinearRecurrence

/-- The homogeneous `n`-step Fibonacci linear recurrence over a commutative ring `R`, having order
`n` and all recurrence coefficients equal to `1`. -/
def nStepLinearRecurrence (n : ℕ) (R : Type*) [CommRing R] : LinearRecurrence R :=
  ⟨n, fun _ ↦ 1⟩

/-- Explicit constructor formula for `LinearRecurrence.nStepLinearRecurrence`. -/
theorem nStepLinearRecurrence_def (n : ℕ) (R : Type*) [CommRing R] :
    nStepLinearRecurrence n R = ⟨n, fun _ ↦ 1⟩ :=
  rfl

@[simp, grind =]
theorem nStepLinearRecurrence_order (n : ℕ) (R : Type*) [CommRing R] :
    (nStepLinearRecurrence n R).order = n :=
  rfl

@[simp, grind =]
theorem nStepLinearRecurrence_coeffs (n : ℕ) (R : Type*) [CommRing R]
    (i : Fin (nStepLinearRecurrence n R).order) :
    (nStepLinearRecurrence n R).coeffs i = 1 :=
  rfl

/-- A sequence `u : ℕ → R` solves `nStepLinearRecurrence n R` if and only if every `(m + n)`-th
term equals the sum of the preceding `n` terms `∑ i : Fin n, u (m + i)`. -/
@[simp, grind =]
theorem isSolution_nStepLinearRecurrence_iff {n : ℕ} {R : Type*} [CommRing R] {u : ℕ → R} :
    (nStepLinearRecurrence n R).IsSolution u ↔ ∀ m : ℕ, u (m + n) = ∑ i : Fin n, u (m + i) := by
  change (∀ m : ℕ, u (m + n) = ∑ i : Fin n, (1 : R) * u (m + i)) ↔ _
  simp only [one_mul]

end LinearRecurrence

namespace Int

/-! ### Bilateral standard `n`-step Fibonacci sequence -/

/-- Invertible companion state-shift permutation on `Fin (m + 1) → ℤ` for the `(m + 1)`-step
Fibonacci recurrence: coordinates below `Fin.last m` shift up by one index, and the final coordinate
maps to the sum of all coordinates. -/
def nStepShift (m : ℕ) : Equiv.Perm (Fin (m + 1) → ℤ) where
  toFun v := Fin.lastCases (∑ j : Fin (m + 1), v j) (fun i : Fin m ↦ v i.succ)
  invFun w :=
    Fin.cases (w (Fin.last m) - ∑ j : Fin m, w j.castSucc) (fun i : Fin m ↦ w i.castSucc)
  left_inv v := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [Fin.sum_univ_succ]
    · intro j
      simp
  right_inv w := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.sum_univ_succ]
    · intro j
      simp

@[simp, grind =]
theorem nStepShift_apply_last (m : ℕ) (v : Fin (m + 1) → ℤ) :
    nStepShift m v (Fin.last m) = ∑ j : Fin (m + 1), v j := by
  simp [nStepShift]

@[simp, grind =]
theorem nStepShift_apply_castSucc (m : ℕ) (v : Fin (m + 1) → ℤ) (i : Fin m) :
    nStepShift m v i.castSucc = v i.succ := by
  simp [nStepShift]

@[simp, grind =]
theorem nStepShift_symm_apply_zero (m : ℕ) (w : Fin (m + 1) → ℤ) :
    (nStepShift m).symm w 0 = w (Fin.last m) - ∑ j : Fin m, w j.castSucc := by
  simp [nStepShift]

@[simp, grind =]
theorem nStepShift_symm_apply_succ (m : ℕ) (w : Fin (m + 1) → ℤ) (i : Fin m) :
    (nStepShift m).symm w i.succ = w i.castSucc := by
  simp [nStepShift]

/-- Initial state vector `(0, …, 0, 1) : Fin (m + 1) → ℤ` for the `(m + 1)`-step Fibonacci
sequence, taking value `1` at `Fin.last m` and `0` at all earlier coordinates. -/
def nStepInit (m : ℕ) : Fin (m + 1) → ℤ :=
  Fin.lastCases 1 (fun _ ↦ 0)

/-- Explicit definition of `Int.nStepInit`. -/
theorem nStepInit_def (m : ℕ) :
    nStepInit m = Fin.lastCases 1 (fun _ ↦ 0) :=
  rfl

@[simp, grind =]
theorem nStepInit_last (m : ℕ) : nStepInit m (Fin.last m) = 1 :=
  Fin.lastCases_last

@[simp, grind =]
theorem nStepInit_castSucc (m : ℕ) (i : Fin m) : nStepInit m i.castSucc = 0 :=
  Fin.lastCases_castSucc i

/-- Bilateral standard `n`-step Fibonacci sequence `F^{(n)}_k` indexed by `k : ℤ`. For `n > 0`,
`nStepFib n` vanishes on `2 - n ≤ k ≤ 0`, equals `1` at `k = 1`, and satisfies
`nStepFib n k = ∑ j : Fin n, nStepFib n (k - 1 - j)` for every integer `k : ℤ`. For `n = 0`, it is
identically `0`. -/
def nStepFib (n : ℕ) (k : ℤ) : ℤ :=
  match n with
  | 0 => 0
  | m + 1 => ((nStepShift m ^ (k - 1)) (nStepInit m)) (Fin.last m)

/-- Explicit definition of `Int.nStepFib` via `Int.nStepShift` and `Int.nStepInit`. -/
theorem nStepFib_def (n : ℕ) (k : ℤ) :
    nStepFib n k =
      match n with
      | 0 => 0
      | m + 1 => ((nStepShift m ^ (k - 1)) (nStepInit m)) (Fin.last m) :=
  rfl

@[simp, grind =]
theorem nStepFib_zero_left (k : ℤ) : nStepFib 0 k = 0 :=
  rfl

private lemma nStepShift_zpow_add_one (m : ℕ) (l : ℤ) (v : Fin (m + 1) → ℤ) :
    ((nStepShift m ^ (l + 1)) v) = nStepShift m ((nStepShift m ^ l) v) := by
  rw [add_comm l 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]

private lemma nStepShift_zpow_apply_sub (m : ℕ) :
    ∀ r, r ≤ m → ∀ l : ℤ,
      ((nStepShift m ^ l) (nStepInit m)) ⟨m - r, Nat.lt_succ_of_le (Nat.sub_le m r)⟩ =
        ((nStepShift m ^ (l - r)) (nStepInit m)) (Fin.last m)
  | 0, _, l => by simp [Fin.last]
  | r + 1, hr, l => by
    let i : Fin m := ⟨m - (r + 1), by omega⟩
    have hi_cast :
        (⟨m - (r + 1), Nat.lt_succ_of_le (Nat.sub_le m (r + 1))⟩ : Fin (m + 1)) = i.castSucc :=
      rfl
    have hi_succ :
        i.succ = ⟨m - r, Nat.lt_succ_of_le (Nat.sub_le m r)⟩ := by
      ext
      dsimp [i]
      omega
    have hl : l = (l - 1) + 1 := by ring
    have hexp : l - 1 - (r : ℤ) = l - ((r + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hi_cast, hl, nStepShift_zpow_add_one, nStepShift_apply_castSucc, ← hl, hi_succ,
      nStepShift_zpow_apply_sub m r (Nat.le_of_succ_le hr) (l - 1), hexp]

@[simp, grind =]
theorem nStepFib_one {n : ℕ} (hn : 0 < n) : nStepFib n 1 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [nStepFib]

/-- For `0 < n`, `nStepFib n k = 0` on the `n - 1` initial indices `2 - n ≤ k ≤ 0`. -/
theorem nStepFib_eq_zero_of_init {n : ℕ} (hn : 0 < n) {k : ℤ}
    (hk1 : 2 - (n : ℤ) ≤ k) (hk2 : k ≤ 0) :
    nStepFib n k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let r : ℕ := (1 - k).toNat
  have hr_le : r ≤ m := by omega
  have hsub : (0 : ℤ) - (r : ℤ) = k - 1 := by omega
  change ((nStepShift m ^ (k - 1)) (nStepInit m)) (Fin.last m) = 0
  rw [← hsub, ← nStepShift_zpow_apply_sub m r hr_le 0, zpow_zero, Equiv.Perm.coe_one, id_eq]
  let i : Fin m := ⟨m - r, by omega⟩
  exact nStepInit_castSucc m i

@[simp, grind =]
theorem nStepFib_zero {n : ℕ} (hn : 2 ≤ n) : nStepFib n 0 = 0 :=
  nStepFib_eq_zero_of_init (by omega) (by omega) le_rfl

/-- Bilateral `n`-step recurrence: for `0 < n` and every `k : ℤ`, `nStepFib n k` equals the sum of
the preceding `n` terms `∑ j : Fin n, nStepFib n (k - 1 - j)`. -/
theorem nStepFib_eq_sum {n : ℕ} (hn : 0 < n) (k : ℤ) :
    nStepFib n k = ∑ j : Fin n, nStepFib n (k - 1 - (j : ℤ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change ((nStepShift m ^ (k - 1)) (nStepInit m)) (Fin.last m) = _
  have hk : k - 1 = (k - 2) + 1 := by ring
  rw [hk, nStepShift_zpow_add_one, nStepShift_apply_last]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
  simp only [Fin.revPerm_apply]
  have hj_eq : j = ⟨m - j.rev.1, Nat.lt_succ_of_le (Nat.sub_le m j.rev.1)⟩ := by
    ext
    dsimp
    have := j.2
    omega
  have hexp : k - 2 - (j.rev : ℤ) = k - 2 + 1 - (j.rev : ℤ) - 1 := by ring
  conv_lhs => rw [hj_eq]
  rw [nStepShift_zpow_apply_sub m j.rev.1 (Nat.le_of_lt_succ j.rev.2) (k - 2), hexp]
  rfl

@[simp, grind =]
theorem nStepFib_one_left (k : ℤ) : nStepFib 1 k = 1 := by
  have hstep : ∀ l : ℤ, nStepFib 1 (l + 1) = nStepFib 1 l := by
    intro l
    rw [nStepFib_eq_sum Nat.one_pos (l + 1), Fin.sum_univ_one]
    simp
  induction k using Int.induction_on with
  | zero =>
    have h0 := hstep 0
    simp at h0
    exact h0.symm
  | succ i ih => rw [hstep, ih]
  | pred i ih => rw [← hstep (-(i : ℤ) - 1), sub_add_cancel, ih]

/-- Forward-window form of the bilateral `n`-step recurrence: for `0 < n` and every `k : ℤ`,
`nStepFib n (k + n) = ∑ j : Fin n, nStepFib n (k + j)`. -/
theorem nStepFib_add_eq_sum {n : ℕ} (hn : 0 < n) (k : ℤ) :
    nStepFib n (k + n) = ∑ j : Fin n, nStepFib n (k + (j : ℤ)) := by
  rw [nStepFib_eq_sum hn (k + n)]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
  simp only [Fin.revPerm_apply]
  congr 1
  have hj : (j : ℕ) + 1 ≤ n := j.2
  rw [Fin.val_rev]
  omega

/-- Universal telescoping two-term recurrence for `nStepFib`: for `0 < n` and every `k : ℤ`,
`nStepFib n (k + 1) = 2 * nStepFib n k - nStepFib n (k - n)`. -/
theorem nStepFib_add_one_eq_two_mul_sub {n : ℕ} (hn : 0 < n) (k : ℤ) :
    nStepFib n (k + 1) = 2 * nStepFib n k - nStepFib n (k - n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h1 := nStepFib_eq_sum (Nat.succ_pos m) (k + 1)
  have h2 := nStepFib_eq_sum (Nat.succ_pos m) k
  rw [Fin.sum_univ_succ] at h1
  rw [Fin.sum_univ_castSucc] at h2
  have hsum :
      (∑ i : Fin m, nStepFib (m + 1) (k + 1 - 1 - (i.succ : ℤ))) =
        ∑ i : Fin m, nStepFib (m + 1) (k - 1 - (i.castSucc : ℤ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  have h0 : nStepFib (m + 1) (k + 1 - 1 - ((0 : Fin (m + 1)) : ℤ)) = nStepFib (m + 1) k := by
    simp
  have hlast :
      nStepFib (m + 1) (k - 1 - ((Fin.last m : Fin (m + 1)) : ℤ)) =
        nStepFib (m + 1) (k - ((m + 1 : ℕ) : ℤ)) := by
    congr 1
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
    ring
  linarith

/-- On `1 ≤ r ≤ n` (for `0 < n`), the `(r + 1)`-st standard `n`-step Fibonacci number equals
`2 ^ (r - 1)`. -/
theorem nStepFib_add_one_eq_two_pow {n r : ℕ} (hn : 0 < n) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    nStepFib n (r + 1 : ℤ) = 2 ^ (r - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.add_sub_cancel]
  induction d with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_zero, show ((0 + 1 : ℕ) + 1 : ℤ) = 2 by norm_num,
      nStepFib_eq_sum (Nat.succ_pos m) 2, Fin.sum_univ_succ]
    have h0 : nStepFib (m + 1) (2 - 1 - ((0 : Fin (m + 1)) : ℤ)) = 1 := by simp
    have hrest :
        (∑ i : Fin m, nStepFib (m + 1) (2 - 1 - (i.succ : ℤ))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      apply nStepFib_eq_zero_of_init (Nat.succ_pos m)
      · simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        have hi := i.2
        omega
      · simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        omega
    linarith
  | succ d ih =>
    have hprev : nStepFib n ((d + 1 : ℕ) + 1 : ℤ) = 2 ^ d :=
      ih (Nat.le_add_left 1 d) (by omega)
    have hstep := nStepFib_add_one_eq_two_mul_sub hn ((d + 1 : ℕ) + 1 : ℤ)
    have hzero : nStepFib n (((d + 1 : ℕ) + 1 : ℤ) - n) = 0 :=
      nStepFib_eq_zero_of_init hn (by omega) (by omega)
    have hidx : ((d + 1 + 1 : ℕ) + 1 : ℤ) = ((d + 1 : ℕ) + 1 : ℤ) + 1 := by push_cast; ring
    rw [hidx, hstep, hprev, hzero, sub_zero, pow_succ']

/-- Every standard `n`-step Fibonacci number with `0 < n` and index `1 ≤ k` is strictly positive. -/
theorem nStepFib_pos {n : ℕ} (hn : 0 < n) {k : ℤ} (hk : 1 ≤ k) : 0 < nStepFib n k := by
  suffices ∀ m : ℕ, 0 < nStepFib n ((m : ℤ) + 1) by
    have hm : k = (((k - 1).toNat : ℕ) : ℤ) + 1 := by omega
    rw [hm]
    exact this (k - 1).toNat
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [hn]
    · by_cases hmn : m ≤ n
      · rw [nStepFib_add_one_eq_two_pow hn (by omega) hmn]
        positivity
      · rw [nStepFib_eq_sum hn ((m : ℤ) + 1)]
        refine Finset.sum_pos (fun j _ ↦ ?_) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        have hj_lt : m - 1 - (j : ℕ) < m := by omega
        have hj_eq : (m : ℤ) + 1 - 1 - (j : ℤ) = ((m - 1 - (j : ℕ) : ℕ) : ℤ) + 1 := by
          have := j.2
          omega
        rw [hj_eq]
        exact ih (m - 1 - (j : ℕ)) hj_lt

/-- Every forward ray `m ↦ Int.nStepFib n (k₀ + m)` (for `0 < n` and any starting integer `k₀ : ℤ`)
is a solution of `LinearRecurrence.nStepLinearRecurrence n ℤ`. -/
theorem isSolution_nStepFib {n : ℕ} (hn : 0 < n) (k₀ : ℤ) :
    (LinearRecurrence.nStepLinearRecurrence n ℤ).IsSolution
      (fun m : ℕ ↦ Int.nStepFib n (k₀ + m)) := by
  rw [LinearRecurrence.isSolution_nStepLinearRecurrence_iff]
  intro m
  simpa only [Nat.cast_add, ← add_assoc] using nStepFib_add_eq_sum hn (k₀ + m)

/-! ### Shifted determinant `n`-step Fibonacci sequence -/

/-- The shifted determinant `n`-step Fibonacci sequence `detNStepFib n k = nStepFib n (k + 1)`,
satisfying `detNStepFib n r = 2 ^ (r - 1)` for `1 ≤ r ≤ n` and the `n`-step recurrence for all
`k : ℤ` when `0 < n`. -/
def detNStepFib (n : ℕ) (k : ℤ) : ℤ :=
  nStepFib n (k + 1)

/-- Explicit definition of `Int.detNStepFib`. -/
theorem detNStepFib_def (n : ℕ) (k : ℤ) : detNStepFib n k = nStepFib n (k + 1) :=
  rfl

/-- `Int.detNStepFib` equals `Int.nStepFib` shifted forward by one index. -/
theorem detNStepFib_eq_nStepFib_add_one (n : ℕ) (k : ℤ) :
    detNStepFib n k = nStepFib n (k + 1) :=
  rfl

@[simp, grind =]
theorem detNStepFib_zero {n : ℕ} (hn : 0 < n) : detNStepFib n 0 = 1 := by
  simp [detNStepFib_def, hn]

@[simp, grind =]
theorem detNStepFib_one {n : ℕ} (hn : 0 < n) : detNStepFib n 1 = 1 := by
  simpa [detNStepFib_def] using nStepFib_add_one_eq_two_pow hn le_rfl hn

/-- For `0 < n`, `detNStepFib n k = 0` on the negative window `1 - n ≤ k < 0`. -/
theorem detNStepFib_eq_zero_of_neg {n : ℕ} (hn : 0 < n) {k : ℤ}
    (hk1 : 1 - (n : ℤ) ≤ k) (hk2 : k < 0) :
    detNStepFib n k = 0 :=
  nStepFib_eq_zero_of_init hn (by omega) (by omega)

/-- On `1 ≤ r ≤ n` (for `0 < n`), `detNStepFib n r = 2 ^ (r - 1)`. -/
theorem detNStepFib_eq_two_pow {n r : ℕ} (hn : 0 < n) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    detNStepFib n (r : ℤ) = 2 ^ (r - 1) :=
  nStepFib_add_one_eq_two_pow hn hr1 hrn

/-- Bilateral `n`-step recurrence for `Int.detNStepFib`: for `0 < n` and every `k : ℤ`,
`detNStepFib n k = ∑ j : Fin n, detNStepFib n (k - 1 - j)`. -/
theorem detNStepFib_eq_sum {n : ℕ} (hn : 0 < n) (k : ℤ) :
    detNStepFib n k = ∑ j : Fin n, detNStepFib n (k - 1 - (j : ℤ)) := by
  rw [detNStepFib_def, nStepFib_eq_sum hn (k + 1)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [detNStepFib_def]
  congr 1
  ring

/-- Forward-window recurrence for `Int.detNStepFib`: for `0 < n` and every `k : ℤ`,
`detNStepFib n (k + n) = ∑ j : Fin n, detNStepFib n (k + j)`. -/
theorem detNStepFib_add_eq_sum {n : ℕ} (hn : 0 < n) (k : ℤ) :
    detNStepFib n (k + n) = ∑ j : Fin n, detNStepFib n (k + (j : ℤ)) := by
  rw [detNStepFib_def, add_right_comm k (n : ℤ) 1, nStepFib_add_eq_sum hn (k + 1)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [detNStepFib_def, add_right_comm k (j : ℤ) 1]

/-- Any sequence `g : ℕ → ℤ` satisfying `g r = 2 ^ (r - 1)` for `1 ≤ r ≤ n` and the `n`-step
recurrence `g r = ∑ k : Fin n, g (r - 1 - k.1)` for `r > n` agrees with `detNStepFib n` on all
positive integers `r ≥ 1`. -/
theorem eq_detNStepFib_of_two_pow_of_rec {n : ℕ} (hn : 0 < n) (g : ℕ → ℤ)
    (hinit : ∀ r, 1 ≤ r → r ≤ n → g r = 2 ^ (r - 1))
    (hrec : ∀ r, n < r → g r = ∑ k : Fin n, g (r - 1 - k.1))
    {r : ℕ} (hr : 1 ≤ r) :
    g r = detNStepFib n (r : ℤ) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases hrn : r ≤ n
    · rw [hinit r hr hrn, detNStepFib_eq_two_pow hn hr hrn]
    · have hnr : n < r := Nat.lt_of_not_ge hrn
      rw [hrec r hnr, detNStepFib_eq_sum hn (r : ℤ)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_lt : r - 1 - k.1 < r := by omega
      have hk_pos : 1 ≤ r - 1 - k.1 := by
        have := k.2
        omega
      rw [ih (r - 1 - k.1) hk_lt hk_pos]
      congr 1
      have := k.2
      omega

/-! ### Bilateral Fibonacci numbers (`n = 2`) -/

/-- Bilateral Fibonacci sequence `F_k` on `ℤ`, defined as the `2`-step Fibonacci sequence
`Int.nStepFib 2`. -/
@[pp_nodot]
def intFib (k : ℤ) : ℤ :=
  nStepFib 2 k

/-- Explicit definition of `Int.intFib`. -/
theorem intFib_def (k : ℤ) : intFib k = nStepFib 2 k :=
  rfl

/-- Specialization of `Int.nStepFib` at step order `n = 2` to `Int.intFib`. -/
theorem nStepFib_two_eq_intFib (k : ℤ) : nStepFib 2 k = intFib k :=
  rfl

@[simp]
theorem intFib_zero : intFib 0 = 0 := by
  simp [intFib_def]

@[simp]
theorem intFib_one : intFib 1 = 1 := by
  simp [intFib_def]

/-- Bilateral two-step Fibonacci recurrence `intFib (k + 2) = intFib (k + 1) + intFib k` for every
`k : ℤ`. -/
theorem intFib_add_two (k : ℤ) : intFib (k + 2) = intFib (k + 1) + intFib k := by
  have h := nStepFib_add_eq_sum (by decide : 0 < 2) k
  rw [Nat.cast_ofNat, Fin.sum_univ_two] at h
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one,
    nStepFib_two_eq_intFib] at h
  linarith

@[simp]
theorem intFib_two : intFib 2 = 1 := by
  simpa using intFib_add_two 0

/-- On nonnegative integer indices `(k : ℤ)`, `Int.intFib` agrees with `(Nat.fib k : ℤ)`. -/
@[simp, grind =]
theorem intFib_natCast (k : ℕ) : intFib (k : ℤ) = (Nat.fib k : ℤ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hk2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
    have hk1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hk2, intFib_add_two, hk1, ih1, ih0, Nat.fib_add_two, Nat.cast_add, add_comm]

/-- Negative-index reflection formula `intFib (-k) = (-1) ^ (k + 1) * Nat.fib k` for `k : ℕ`. -/
theorem intFib_neg (k : ℕ) : intFib (-(k : ℤ)) = (-1 : ℤ) ^ (k + 1) * (Nat.fib k : ℤ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h := intFib_add_two (-1)
    norm_num at h ⊢
    linarith
  | more k ih0 ih1 =>
    have h := intFib_add_two (-((k + 2 : ℕ) : ℤ))
    have hidx0 : -((k + 2 : ℕ) : ℤ) + 2 = -(k : ℤ) := by push_cast; ring
    have hidx1 : -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx0, hidx1, ih0, ih1] at h
    have hfib : (Nat.fib (k + 2) : ℤ) = (Nat.fib k : ℤ) + (Nat.fib (k + 1) : ℤ) := by
      rw [Nat.fib_add_two, Nat.cast_add]
    have hpow2 : (-1 : ℤ) ^ (k + 2) = -((-1 : ℤ) ^ (k + 1)) := by
      rw [pow_succ]
      ring
    have hpow3 : (-1 : ℤ) ^ (k + 2 + 1) = (-1 : ℤ) ^ (k + 1) := by
      rw [show k + 2 + 1 = (k + 1) + 2 by ring, pow_add]
      norm_num
    rw [hfib, hpow3]
    rw [hpow2] at h
    linarith

/-! ### Bilateral Tribonacci numbers (`n = 3`) -/

/-- Bilateral Tribonacci sequence `T_k` on `ℤ`, defined as the `3`-step Fibonacci sequence
`Int.nStepFib 3` with `T_{-1} = 0`, `T_0 = 0`, `T_1 = 1`, `T_2 = 1`, `T_3 = 2`, `T_4 = 4`, …. -/
@[pp_nodot]
def tribonacci (k : ℤ) : ℤ :=
  nStepFib 3 k

/-- Explicit definition of `Int.tribonacci`. -/
theorem tribonacci_def (k : ℤ) : tribonacci k = nStepFib 3 k :=
  rfl

/-- Specialization of `Int.nStepFib` at step order `n = 3` to `Int.tribonacci`. -/
theorem nStepFib_three_eq_tribonacci (k : ℤ) : nStepFib 3 k = tribonacci k :=
  rfl

/-- Bilateral three-step Tribonacci recurrence
`tribonacci (k + 3) = tribonacci (k + 2) + tribonacci (k + 1) + tribonacci k` for every `k : ℤ`. -/
theorem tribonacci_add_three (k : ℤ) :
    tribonacci (k + 3) = tribonacci (k + 2) + tribonacci (k + 1) + tribonacci k := by
  have h := nStepFib_add_eq_sum (by decide : 0 < 3) k
  rw [Nat.cast_ofNat, Fin.sum_univ_three] at h
  simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one, Fin.val_two,
    Nat.cast_ofNat, nStepFib_three_eq_tribonacci] at h
  linarith

@[simp]
theorem tribonacci_neg_one : tribonacci (-1) = 0 :=
  nStepFib_eq_zero_of_init (by decide) (by decide) (by decide)

@[simp]
theorem tribonacci_zero : tribonacci 0 = 0 := by
  simp [tribonacci_def]

@[simp]
theorem tribonacci_one : tribonacci 1 = 1 := by
  simp [tribonacci_def]

@[simp]
theorem tribonacci_two : tribonacci 2 = 1 := by
  simpa using tribonacci_add_three (-1)

@[simp]
theorem tribonacci_three : tribonacci 3 = 2 := by
  simpa using tribonacci_add_three 0

@[simp]
theorem tribonacci_four : tribonacci 4 = 4 := by
  simpa using tribonacci_add_three 1

@[simp]
theorem tribonacci_five : tribonacci 5 = 7 := by
  simpa using tribonacci_add_three 2

@[simp]
theorem tribonacci_six : tribonacci 6 = 13 := by
  simpa using tribonacci_add_three 3

@[simp]
theorem tribonacci_seven : tribonacci 7 = 24 := by
  simpa using tribonacci_add_three 4

end Int

end Papers.arxiv_2201_06269
