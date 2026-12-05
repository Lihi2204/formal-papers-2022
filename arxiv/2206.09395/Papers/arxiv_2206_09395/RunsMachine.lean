module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "On The Memory Complexity of Uniformity Testing", arXiv:2206.09395 (v1),
   https://arxiv.org/abs/2206.09395. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Deterministic Binary Hypothesis Testing Machine ($\mathrm{RUNS}(N, p, q)$)

This module formalizes the deterministic $N$-state runs machine $\mathrm{RUNS}(N, p, q)$ of
Berg, Ordentlich, and Shayevitz (*On The Memory Complexity of Uniformity Testing*,
`arXiv:2206.09395v1`, Section 4, Definition 1 & Figure 1) under standard Lean axioms.

Given i.i.d. $\mathrm{Bern}(\theta)$ samples $X_1, X_2, \ldots$ and thresholds $0 < q < p < 1$,
$\mathrm{RUNS}(N, p, q)$ is initialized at state
$$s = f(N, p, q) = 2 + \left\lfloor \frac{\log(p q)}{\log(p(1-p)) + \log(q(1-q))}(N - 3)
  + \frac{1}{2} \right\rfloor \in \{2, \ldots, N - 1\}$$
and decides between $\mathcal{H}_0 : \{\theta > p\}$ and $\mathcal{H}_1 : \{\theta < q\}$ by
tracking consecutive runs of ones (states $s + 1, \ldots, N$, absorbing at state $N$ for
$\mathcal{H}_0$ upon a run of $a = N - s$ ones) and consecutive runs of zeros (states
$s - 1, \ldots, 1$, absorbing at state $1$ for $\mathcal{H}_1$ upon a run of $b = s - 1$ zeros).

## Main declarations

- `Papers.«arxiv-2206.09395».runsStartRatio`: the logarithmic weight
  $\frac{\log(p q)}{\log(p(1-p)) + \log(q(1-q))}$.
- `Papers.«arxiv-2206.09395».runsStartOffset` and `Papers.«arxiv-2206.09395».runsStartState`:
  the nearest-integer rounded offset and 1-indexed initial state $s = f(N, p, q)$.
- `Papers.«arxiv-2206.09395».runsOnesTarget` and `Papers.«arxiv-2206.09395».runsZerosTarget`:
  the target run lengths $a = N - s$ of ones and $b = s - 1$ of zeros.
- `Papers.«arxiv-2206.09395».runsStepNat` and `Papers.«arxiv-2206.09395».runsStepFin`:
  the deterministic transition function of the $\mathrm{RUNS}(N, p, q)$ machine.
- `Papers.«arxiv-2206.09395».runsAbsorbH0ByLengths`,
  `Papers.«arxiv-2206.09395».runsAbsorbH1ByLengths`,
  `Papers.«arxiv-2206.09395».runsDecideH0Prob`, and
  `Papers.«arxiv-2206.09395».runsDecideH1Prob`:
  exact absorption probabilities for deciding $\mathcal{H}_0$ or $\mathcal{H}_1$ under
  i.i.d. $\mathrm{Bern}(\theta)$ inputs.
- `Papers.«arxiv-2206.09395».runsStateAbsorbH0` and
  `Papers.«arxiv-2206.09395».runsStateAbsorbH0_harmonic`:
  state-by-state absorption probability and its exact first-step Markov harmonic identity.

## Source correspondence

Source file: `uniformity.tex` (`arXiv:2206.09395v1`):
- Definition 1, eqs. `\label{eq:start_state}`–(6), and Figure 1 (`\label{fig:BHT_Machine}`,
  lines 165–190): `runsStartRatio`, `runsStartState`, `runsStepNat`, `runsStepFin`,
  `runsDecideH0Prob`, `runsDecideH1Prob`, `runsStateAbsorbH0`, `runsStateAbsorbH0_harmonic`.
-/

public section

namespace Papers.arxiv_2206_09395

/-! ### 1. Initial State Formula $s = f(N, p, q)$ and Run-Length Targets -/

/-- Logarithmic weight $\frac{\log(p q)}{\log(p(1-p)) + \log(q(1-q))}$ appearing in the initial
state formula $f(N, p, q)$ of the $\mathrm{RUNS}(N, p, q)$ machine. -/
noncomputable def runsStartRatio (p q : ℝ) : ℝ :=
  Real.log (p * q) / (Real.log (p * (1 - p)) + Real.log (q * (1 - q)))

theorem runsStartRatio_def (p q : ℝ) :
    runsStartRatio p q =
      Real.log (p * q) / (Real.log (p * (1 - p)) + Real.log (q * (1 - q))) := by
  rfl

private theorem log_mul_neg_of_mem_Ioo {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) :
    Real.log (x * y) < 0 := by
  have hxy0 : 0 < x * y := mul_pos hx0 hy0
  have hxy1 : x * y < 1 := by nlinarith
  exact Real.log_neg hxy0 hxy1

private theorem runsStartRatio_denom_eq {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Real.log (p * (1 - p)) + Real.log (q * (1 - q)) =
      Real.log (p * q) + Real.log ((1 - p) * (1 - q)) := by
  have hp1' : 0 < 1 - p := sub_pos.mpr hp1
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  rw [Real.log_mul hp0.ne' hp1'.ne', Real.log_mul hq0.ne' hq1'.ne',
    Real.log_mul hp0.ne' hq0.ne', Real.log_mul hp1'.ne' hq1'.ne']
  ring

private theorem runsStartRatio_denom_neg {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    Real.log (p * (1 - p)) + Real.log (q * (1 - q)) < 0 := by
  have hp1' : 0 < 1 - p := sub_pos.mpr hp1
  have hp1'' : 1 - p < 1 := sub_lt_self 1 hp0
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  have hq1'' : 1 - q < 1 := sub_lt_self 1 hq0
  exact add_neg (log_mul_neg_of_mem_Ioo hp0 hp1 hp1' hp1'')
    (log_mul_neg_of_mem_Ioo hq0 hq1 hq1' hq1'')

/-- For $p, q \in (0, 1)$, the complementary weight $1 - \mathrm{runsStartRatio}(p, q)$ equals
$\frac{\log((1-p)(1-q))}{\log(p(1-p)) + \log(q(1-q))}$. -/
theorem one_sub_runsStartRatio {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    1 - runsStartRatio p q =
      Real.log ((1 - p) * (1 - q)) / (Real.log (p * (1 - p)) + Real.log (q * (1 - q))) := by
  have hden : Real.log (p * (1 - p)) + Real.log (q * (1 - q)) ≠ 0 :=
    (runsStartRatio_denom_neg hp0 hp1 hq0 hq1).ne
  rw [runsStartRatio, one_sub_div hden, runsStartRatio_denom_eq hp0 hp1 hq0 hq1]
  ring

/-- For $p, q \in (0, 1)$, the logarithmic weight `runsStartRatio p q` is strictly positive. -/
theorem runsStartRatio_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    0 < runsStartRatio p q := by
  exact div_pos_of_neg_of_neg (log_mul_neg_of_mem_Ioo hp0 hp1 hq0 hq1)
    (runsStartRatio_denom_neg hp0 hp1 hq0 hq1)

/-- For $p, q \in (0, 1)$, the logarithmic weight `runsStartRatio p q` is strictly less than $1$. -/
theorem runsStartRatio_lt_one {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    runsStartRatio p q < 1 := by
  rw [← sub_pos, one_sub_runsStartRatio hp0 hp1 hq0 hq1]
  have hp1' : 0 < 1 - p := sub_pos.mpr hp1
  have hp1'' : 1 - p < 1 := sub_lt_self 1 hp0
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  have hq1'' : 1 - q < 1 := sub_lt_self 1 hq0
  exact div_pos_of_neg_of_neg (log_mul_neg_of_mem_Ioo hp1' hp1'' hq1' hq1'')
    (runsStartRatio_denom_neg hp0 hp1 hq0 hq1)

/-- Nearest-integer rounded offset
$\left\lfloor \mathrm{runsStartRatio}(p, q) \cdot (N - 3) + \frac{1}{2} \right\rfloor$ in the
initial state formula $f(N, p, q)$. -/
noncomputable def runsStartOffset (N : ℕ) (p q : ℝ) : ℤ :=
  ⌊runsStartRatio p q * ((N : ℝ) - 3) + 1 / 2⌋

theorem runsStartOffset_def (N : ℕ) (p q : ℝ) :
    runsStartOffset N p q = ⌊runsStartRatio p q * ((N : ℝ) - 3) + 1 / 2⌋ := by
  rfl

/-- Initial state $s = f(N, p, q) = 2 + \mathrm{runsStartOffset}(N, p, q)$ of the
$\mathrm{RUNS}(N, p, q)$ machine (1-indexed state in $\{2, \ldots, N - 1\}$). -/
noncomputable def runsStartState (N : ℕ) (p q : ℝ) : ℕ :=
  2 + (runsStartOffset N p q).toNat

theorem runsStartState_def (N : ℕ) (p q : ℝ) :
    runsStartState N p q = 2 + (runsStartOffset N p q).toNat := by
  rfl

/-- For $p, q \in (0, 1)$ and $N \ge 4$, `runsStartOffset N p q` is nonnegative. -/
theorem runsStartOffset_nonneg {N : ℕ} {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hN : 4 ≤ N) :
    0 ≤ runsStartOffset N p q := by
  rw [runsStartOffset, Int.floor_nonneg]
  have hN3 : (0 : ℝ) ≤ (N : ℝ) - 3 := by
    have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hr : 0 ≤ runsStartRatio p q := (runsStartRatio_pos hp0 hp1 hq0 hq1).le
  positivity

/-- For $p, q \in (0, 1)$ and $N \ge 4$, `runsStartOffset N p q ≤ N - 3`. -/
theorem runsStartOffset_le_sub_three {N : ℕ} {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hN : 4 ≤ N) :
    runsStartOffset N p q ≤ (N : ℤ) - 3 := by
  rw [runsStartOffset, Int.floor_le_iff]
  have hN3 : (0 : ℝ) < (N : ℝ) - 3 := by
    have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hr : runsStartRatio p q < 1 := runsStartRatio_lt_one hp0 hp1 hq0 hq1
  have hmul : runsStartRatio p q * ((N : ℝ) - 3) < 1 * ((N : ℝ) - 3) :=
    mul_lt_mul_of_pos_right hr hN3
  push_cast
  linarith

/-- Nearest-integer rounding error bound for `runsStartOffset`. -/
theorem abs_runsStartOffset_sub_le_half (N : ℕ) (p q : ℝ) :
    |(runsStartOffset N p q : ℝ) - runsStartRatio p q * ((N : ℝ) - 3)| ≤ 1 / 2 := by
  rw [runsStartOffset, abs_le]
  have h1 : (⌊runsStartRatio p q * ((N : ℝ) - 3) + 1 / 2⌋ : ℝ) ≤
      runsStartRatio p q * ((N : ℝ) - 3) + 1 / 2 :=
    Int.floor_le _
  have h2 : runsStartRatio p q * ((N : ℝ) - 3) + 1 / 2 <
      (⌊runsStartRatio p q * ((N : ℝ) - 3) + 1 / 2⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one _
  constructor <;> linarith

/-- The initial state $s = f(N, p, q)$ satisfies $2 \le s$. -/
theorem two_le_runsStartState (N : ℕ) (p q : ℝ) :
    2 ≤ runsStartState N p q :=
  Nat.le_add_right 2 _

/-- For $p, q \in (0, 1)$ and $N \ge 4$, the initial state $s = f(N, p, q)$ satisfies
$s \le N - 1$. -/
theorem runsStartState_le_sub_one {N : ℕ} {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hN : 4 ≤ N) :
    runsStartState N p q ≤ N - 1 := by
  have h0 : 0 ≤ runsStartOffset N p q := runsStartOffset_nonneg hp0 hp1 hq0 hq1 hN
  have h1 : runsStartOffset N p q ≤ (N : ℤ) - 3 :=
    runsStartOffset_le_sub_three hp0 hp1 hq0 hq1 hN
  rw [runsStartState]
  omega

/-- Target run length $a = N - s$ of consecutive ones needed for $\mathrm{RUNS}(N, p, q)$ to
decide $\mathcal{H}_0$. -/
noncomputable def runsOnesTarget (N : ℕ) (p q : ℝ) : ℕ :=
  N - runsStartState N p q

theorem runsOnesTarget_def (N : ℕ) (p q : ℝ) :
    runsOnesTarget N p q = N - runsStartState N p q := by
  rfl

/-- Target run length $b = s - 1$ of consecutive zeros needed for $\mathrm{RUNS}(N, p, q)$ to
decide $\mathcal{H}_1$. -/
noncomputable def runsZerosTarget (N : ℕ) (p q : ℝ) : ℕ :=
  runsStartState N p q - 1

theorem runsZerosTarget_def (N : ℕ) (p q : ℝ) :
    runsZerosTarget N p q = runsStartState N p q - 1 := by
  rfl

/-- For $p, q \in (0, 1)$ and $N \ge 4$, the target run length of ones is at least $1$. -/
theorem one_le_runsOnesTarget {N : ℕ} {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hN : 4 ≤ N) :
    1 ≤ runsOnesTarget N p q := by
  have hs : runsStartState N p q ≤ N - 1 := runsStartState_le_sub_one hp0 hp1 hq0 hq1 hN
  rw [runsOnesTarget]
  omega

/-- The target run length of zeros is at least $1$. -/
theorem one_le_runsZerosTarget (N : ℕ) (p q : ℝ) :
    1 ≤ runsZerosTarget N p q := by
  have hs : 2 ≤ runsStartState N p q := two_le_runsStartState N p q
  rw [runsZerosTarget]
  omega

/-- For $p, q \in (0, 1)$ and $N \ge 4$, the ones and zeros run-length targets sum to $N - 1$. -/
theorem runsOnesTarget_add_runsZerosTarget {N : ℕ} {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hN : 4 ≤ N) :
    runsOnesTarget N p q + runsZerosTarget N p q = N - 1 := by
  have hs1 : 2 ≤ runsStartState N p q := two_le_runsStartState N p q
  have hs2 : runsStartState N p q ≤ N - 1 := runsStartState_le_sub_one hp0 hp1 hq0 hq1 hN
  rw [runsOnesTarget, runsZerosTarget]
  omega

/-- `runsZerosTarget N p q - 1` equals `(runsStartOffset N p q).toNat`. -/
@[simp]
theorem runsZerosTarget_sub_one_eq_toNat (N : ℕ) (p q : ℝ) :
    runsZerosTarget N p q - 1 = (runsStartOffset N p q).toNat := by
  rw [runsZerosTarget, runsStartState]
  omega

/-- Rounding approximation bound for `runsZerosTarget N p q - 1`. -/
theorem abs_runsZerosTarget_sub_one_sub_le_half {N : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hN : 4 ≤ N) :
    |((runsZerosTarget N p q - 1 : ℕ) : ℝ) - runsStartRatio p q * ((N : ℝ) - 3)| ≤ 1 / 2 := by
  rw [runsZerosTarget_sub_one_eq_toNat]
  have h0 : 0 ≤ runsStartOffset N p q := runsStartOffset_nonneg hp0 hp1 hq0 hq1 hN
  have hcast : (((runsStartOffset N p q).toNat : ℕ) : ℝ) = (runsStartOffset N p q : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  rw [hcast]
  exact abs_runsStartOffset_sub_le_half N p q

/-- Rounding approximation bound for `runsOnesTarget N p q - 1`. -/
theorem abs_runsOnesTarget_sub_one_sub_le_half {N : ℕ} {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hN : 4 ≤ N) :
    |((runsOnesTarget N p q - 1 : ℕ) : ℝ) -
        (1 - runsStartRatio p q) * ((N : ℝ) - 3)| ≤ 1 / 2 := by
  have hsum : (runsOnesTarget N p q - 1) + (runsZerosTarget N p q - 1) = N - 3 := by
    have h1 := one_le_runsOnesTarget hp0 hp1 hq0 hq1 hN
    have h2 := one_le_runsZerosTarget N p q
    have h3 := runsOnesTarget_add_runsZerosTarget hp0 hp1 hq0 hq1 hN
    omega
  have hsumR : ((runsOnesTarget N p q - 1 : ℕ) : ℝ) + ((runsZerosTarget N p q - 1 : ℕ) : ℝ) =
      (N : ℝ) - 3 := by
    have hN3 : 3 ≤ N := by omega
    have hcast : (((runsOnesTarget N p q - 1) + (runsZerosTarget N p q - 1) : ℕ) : ℝ) =
        ((N - 3 : ℕ) : ℝ) := by exact_mod_cast hsum
    rw [Nat.cast_add, Nat.cast_sub hN3, Nat.cast_ofNat] at hcast
    exact hcast
  have heq : ((runsOnesTarget N p q - 1 : ℕ) : ℝ) - (1 - runsStartRatio p q) * ((N : ℝ) - 3) =
      -(((runsZerosTarget N p q - 1 : ℕ) : ℝ) - runsStartRatio p q * ((N : ℝ) - 3)) := by
    linarith
  rw [heq, abs_neg]
  exact abs_runsZerosTarget_sub_one_sub_le_half hp0 hp1 hq0 hq1 hN

/-! ### 2. Explicit Finite-State Machine of Figure 1 and Exact Absorption Probabilities -/

/-- One-step deterministic transition function of the $N$-state runs machine
$\mathrm{RUNS}(N, p, q)$ on 1-indexed states $\{1, \ldots, N\}$ with initial state $s$.
State $1$ is absorbing (deciding $\mathcal{H}_1$) and state $N$ is absorbing (deciding
$\mathcal{H}_0$). From any non-absorbing state $1 < x < N$, observing `true` (bit $1$) transitions
to $s + 1$ if $x \le s$ and to $x + 1$ if $x > s$; observing `false` (bit $0$) transitions to
$s - 1$ if $x \ge s$ and to $x - 1$ if $x < s$. -/
def runsStepNat (N s x : ℕ) (b : Bool) : ℕ :=
  if x ≤ 1 then 1
  else if N ≤ x then N
  else if b then
    if x ≤ s then s + 1 else x + 1
  else
    if s ≤ x then s - 1 else x - 1

theorem runsStepNat_def (N s x : ℕ) (b : Bool) :
    runsStepNat N s x b =
      if x ≤ 1 then 1
      else if N ≤ x then N
      else if b then if x ≤ s then s + 1 else x + 1
      else if s ≤ x then s - 1 else x - 1 := by rfl

@[simp]
theorem runsStepNat_one (N s : ℕ) (b : Bool) : runsStepNat N s 1 b = 1 := by simp [runsStepNat]

@[simp]
theorem runsStepNat_self_of_two_le {N : ℕ} (hN : 2 ≤ N) (s : ℕ) (b : Bool) :
    runsStepNat N s N b = N := by
  rw [runsStepNat]; split_ifs <;> omega

theorem runsStepNat_true_of_le {N s x : ℕ} (hx1 : 1 < x) (hxN : x < N) (hxs : x ≤ s) :
    runsStepNat N s x true = s + 1 := by
  simp only [runsStepNat, ↓reduceIte]; split_ifs <;> omega

theorem runsStepNat_true_of_gt {N s x : ℕ} (hx1 : 1 < x) (hxN : x < N) (hsx : s < x) :
    runsStepNat N s x true = x + 1 := by
  simp only [runsStepNat, ↓reduceIte]; split_ifs <;> omega

theorem runsStepNat_false_of_ge {N s x : ℕ} (hx1 : 1 < x) (hxN : x < N) (hsx : s ≤ x) :
    runsStepNat N s x false = s - 1 := by
  simp only [runsStepNat, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega

theorem runsStepNat_false_of_lt {N s x : ℕ} (hx1 : 1 < x) (hxN : x < N) (hxs : x < s) :
    runsStepNat N s x false = x - 1 := by
  simp only [runsStepNat, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega

/-- For $2 \le s \le N - 1$, `runsStepNat N s` maps $\{1, \ldots, N\}$ into $\{1, \ldots, N\}$. -/
theorem runsStepNat_bounds {N s x : ℕ} (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1) (b : Bool) :
    1 ≤ runsStepNat N s x b ∧ runsStepNat N s x b ≤ N := by
  rw [runsStepNat]; split_ifs <;> omega

/-- `Fin N`-indexed deterministic transition function of the $N$-state runs machine, where
`x : Fin N` represents 1-indexed state `x.val + 1 ∈ {1, ..., N}`. -/
def runsStepFin (N : ℕ) [NeZero N] (s : ℕ) (x : Fin N) (b : Bool) : Fin N :=
  ⟨min (runsStepNat N s (x.val + 1) b - 1) (N - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos N) Nat.zero_lt_one)⟩

theorem runsStepFin_val_add_one {N s : ℕ} [NeZero N] (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    (x : Fin N) (b : Bool) :
    (runsStepFin N s x b).val + 1 = runsStepNat N s (x.val + 1) b := by
  have hb := runsStepNat_bounds hs1 hs2 (x := x.val + 1) b; dsimp [runsStepFin]; omega

/-- Exact probability that a runs machine with target run length $a$ of ones and target run length
$b$ of zeros absorbs in $\mathcal{H}_0$ (observing $a$ consecutive ones before $b$ consecutive
zeros) under i.i.d. $\mathrm{Bern}(\theta)$ inputs. -/
noncomputable def runsAbsorbH0ByLengths (a b : ℕ) (θ : ℝ) : ℝ :=
  (θ ^ (a - 1) * (1 - (1 - θ) ^ b)) /
    (θ ^ (a - 1) + (1 - θ) ^ (b - 1) - θ ^ (a - 1) * (1 - θ) ^ (b - 1))

theorem runsAbsorbH0ByLengths_def (a b : ℕ) (θ : ℝ) :
    runsAbsorbH0ByLengths a b θ =
      (θ ^ (a - 1) * (1 - (1 - θ) ^ b)) /
        (θ ^ (a - 1) + (1 - θ) ^ (b - 1) - θ ^ (a - 1) * (1 - θ) ^ (b - 1)) := by rfl

/-- Exact probability that a runs machine with target run length $a$ of ones and target run length
$b$ of zeros absorbs in $\mathcal{H}_1$ (observing $b$ consecutive zeros before $a$ consecutive
ones) under i.i.d. $\mathrm{Bern}(\theta)$ inputs. -/
noncomputable def runsAbsorbH1ByLengths (a b : ℕ) (θ : ℝ) : ℝ :=
  ((1 - θ) ^ (b - 1) * (1 - θ ^ a)) /
    (θ ^ (a - 1) + (1 - θ) ^ (b - 1) - θ ^ (a - 1) * (1 - θ) ^ (b - 1))

theorem runsAbsorbH1ByLengths_def (a b : ℕ) (θ : ℝ) :
    runsAbsorbH1ByLengths a b θ =
      ((1 - θ) ^ (b - 1) * (1 - θ ^ a)) /
        (θ ^ (a - 1) + (1 - θ) ^ (b - 1) - θ ^ (a - 1) * (1 - θ) ^ (b - 1)) := by rfl

/-- Exact probability that $\mathrm{RUNS}(N, p, q)$ decides $\mathcal{H}_0$ under i.i.d.
$\mathrm{Bern}(\theta)$ samples. -/
noncomputable def runsDecideH0Prob (N : ℕ) (p q θ : ℝ) : ℝ :=
  runsAbsorbH0ByLengths (runsOnesTarget N p q) (runsZerosTarget N p q) θ

theorem runsDecideH0Prob_def (N : ℕ) (p q θ : ℝ) :
    runsDecideH0Prob N p q θ =
      runsAbsorbH0ByLengths (runsOnesTarget N p q) (runsZerosTarget N p q) θ := by rfl

/-- Exact probability that $\mathrm{RUNS}(N, p, q)$ decides $\mathcal{H}_1$ under i.i.d.
$\mathrm{Bern}(\theta)$ samples. -/
noncomputable def runsDecideH1Prob (N : ℕ) (p q θ : ℝ) : ℝ :=
  runsAbsorbH1ByLengths (runsOnesTarget N p q) (runsZerosTarget N p q) θ

theorem runsDecideH1Prob_def (N : ℕ) (p q θ : ℝ) :
    runsDecideH1Prob N p q θ =
      runsAbsorbH1ByLengths (runsOnesTarget N p q) (runsZerosTarget N p q) θ := by rfl

/-- Positivity of the absorption denominator
$\theta^{a-1} + (1-\theta)^{b-1} - \theta^{a-1}(1-\theta)^{b-1}$ for $\theta \in [0, 1]$. -/
theorem runsAbsorbDenom_pos_of_mem_Icc (a b : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    0 < θ ^ (a - 1) + (1 - θ) ^ (b - 1) - θ ^ (a - 1) * (1 - θ) ^ (b - 1) := by
  rcases eq_or_lt_of_le hθ1 with rfl | hθ1'
  · simp
  · have hx0 : 0 ≤ θ ^ (a - 1) := pow_nonneg hθ0 _
    have hy0 : 0 < (1 - θ) ^ (b - 1) := pow_pos (sub_pos.mpr hθ1') _
    have hy1 : (1 - θ) ^ (b - 1) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hθ1) (sub_le_self 1 hθ0)
    have hterm : 0 ≤ θ ^ (a - 1) * (1 - (1 - θ) ^ (b - 1)) :=
      mul_nonneg hx0 (sub_nonneg.mpr hy1)
    linarith

/-- Positivity of the absorption denominator
$\theta^{a-1} + (1-\theta)^{b-1} - \theta^{a-1}(1-\theta)^{b-1}$ for $\theta \in (0, 1)$. -/
theorem runsAbsorbDenom_pos (a b : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < θ ^ (a - 1) + (1 - θ) ^ (b - 1) - θ ^ (a - 1) * (1 - θ) ^ (b - 1) :=
  runsAbsorbDenom_pos_of_mem_Icc a b hθ0.le hθ1.le

/-- State-by-state probability of absorbing at state $N$ (deciding $\mathcal{H}_0$) starting from
any 1-indexed state $x \in \{1, \ldots, N\}$ in the runs machine of Figure 1 with initial state
$s$ and Bernoulli parameter $\theta$. -/
noncomputable def runsStateAbsorbH0 (N s : ℕ) (θ : ℝ) (x : ℕ) : ℝ :=
  let a := N - s
  let b := s - 1
  let D := θ ^ (a - 1) + (1 - θ) ^ (b - 1) - θ ^ (a - 1) * (1 - θ) ^ (b - 1)
  let u1 := θ ^ (a - 1) / D
  let u0 := (1 - (1 - θ) ^ (b - 1)) * u1
  if x ≤ 1 then 0
  else if N ≤ x then 1
  else if x = s then runsAbsorbH0ByLengths a b θ
  else if s < x then θ ^ (N - x) + (1 - θ ^ (N - x)) * u0
  else (1 - (1 - θ) ^ (x - 1)) * u1

@[simp]
theorem runsStateAbsorbH0_one (N s : ℕ) (θ : ℝ) :
    runsStateAbsorbH0 N s θ 1 = 0 := by
  simp [runsStateAbsorbH0]

@[simp]
theorem runsStateAbsorbH0_self_of_two_le {N : ℕ} (hN : 2 ≤ N) (s : ℕ) (θ : ℝ) :
    runsStateAbsorbH0 N s θ N = 1 := by
  rw [runsStateAbsorbH0]
  have h1 : ¬ N ≤ 1 := by omega
  simp [h1]

@[simp]
theorem runsStateAbsorbH0_start {N s : ℕ} (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1) (θ : ℝ) :
    runsStateAbsorbH0 N s θ s = runsAbsorbH0ByLengths (N - s) (s - 1) θ := by
  rw [runsStateAbsorbH0]
  have h1 : ¬ s ≤ 1 := by omega
  have h2 : ¬ N ≤ s := by omega
  simp [h1, h2]

private theorem runsStateAbsorbH0_succ_start {N s : ℕ} (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    runsStateAbsorbH0 N s θ (s + 1) =
      θ ^ (N - s - 1) /
        (θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2)) := by
  have hsub : s - 1 - 1 = s - 2 := by omega
  by_cases hNs : s + 1 = N
  · have hN2 : 2 ≤ N := by omega
    rw [hNs, runsStateAbsorbH0_self_of_two_le hN2]
    have hexp : N - s - 1 = 0 := by omega
    simp [hexp]
  · rw [runsStateAbsorbH0]
    have h1 : ¬ s + 1 ≤ 1 := by omega
    have h2 : ¬ N ≤ s + 1 := by omega
    have h3 : ¬ s + 1 = s := by omega
    have h4 : s < s + 1 := by omega
    have hexp : N - (s + 1) = N - s - 1 := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte, hexp, hsub]
    have hD : 0 < θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) -
        θ ^ (N - s - 1) * (1 - θ) ^ (s - 2) := by
      simpa [hsub] using runsAbsorbDenom_pos_of_mem_Icc (N - s) (s - 1) hθ0 hθ1
    have hDne : θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) -
        θ ^ (N - s - 1) * (1 - θ) ^ (s - 2) ≠ 0 := hD.ne'
    field_simp [hDne]
    ring

private theorem runsStateAbsorbH0_pred_start {N s : ℕ} (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    (θ : ℝ) :
    runsStateAbsorbH0 N s θ (s - 1) =
      (1 - (1 - θ) ^ (s - 2)) *
        (θ ^ (N - s - 1) /
          (θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2))) := by
  have hsub : s - 1 - 1 = s - 2 := by omega
  by_cases hs2' : s = 2
  · subst hs2'
    simp
  · rw [runsStateAbsorbH0]
    have h1 : ¬ s - 1 ≤ 1 := by omega
    have h2 : ¬ N ≤ s - 1 := by omega
    have h3 : ¬ s - 1 = s := by omega
    have h4 : ¬ s < s - 1 := by omega
    simp [h1, h2, h3, h4, hsub]

/-- Exact first-step Markov harmonic identity for `runsStateAbsorbH0` on $\theta \in [0, 1]$: at
every non-absorbing state $x \in \{2, \ldots, N - 1\}$ of Figure 1, the absorption probability
equals the $\mathrm{Bern}(\theta)$-weighted average of the absorption probabilities at its two
successor states `runsStepNat N s x true` and `runsStepNat N s x false`. -/
theorem runsStateAbsorbH0_harmonic_of_mem_Icc {N s x : ℕ} (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    (hx1 : 1 < x) (hxN : x < N) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    runsStateAbsorbH0 N s θ x =
      θ * runsStateAbsorbH0 N s θ (runsStepNat N s x true) +
        (1 - θ) * runsStateAbsorbH0 N s θ (runsStepNat N s x false) := by
  have hsub : s - 1 - 1 = s - 2 := by omega
  rcases lt_trichotomy x s with hxs | hxs_eq | hsx
  · rw [runsStepNat_true_of_le hx1 hxN hxs.le, runsStepNat_false_of_lt hx1 hxN hxs]
    rw [runsStateAbsorbH0_succ_start hs1 hs2 hθ0 hθ1]
    have hx_lhs : runsStateAbsorbH0 N s θ x =
        (1 - (1 - θ) ^ (x - 1)) *
          (θ ^ (N - s - 1) /
            (θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2))) := by
      rw [runsStateAbsorbH0]
      have h1 : ¬ x ≤ 1 := by omega
      have h2 : ¬ N ≤ x := by omega
      have h3 : ¬ x = s := by omega
      have h4 : ¬ s < x := by omega
      simp [h1, h2, h3, h4, hsub]
    have hx_pred : runsStateAbsorbH0 N s θ (x - 1) =
        (1 - (1 - θ) ^ (x - 2)) *
          (θ ^ (N - s - 1) /
            (θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2))) := by
      by_cases hx2 : x = 2
      · subst hx2
        simp
      · rw [runsStateAbsorbH0]
        have h1 : ¬ x - 1 ≤ 1 := by omega
        have h2 : ¬ N ≤ x - 1 := by omega
        have h3 : ¬ x - 1 = s := by omega
        have h4 : ¬ s < x - 1 := by omega
        have h5 : x - 1 - 1 = x - 2 := by omega
        simp [h1, h2, h3, h4, h5, hsub]
    rw [hx_lhs, hx_pred]
    have hpow : (1 - θ) ^ (x - 1) = (1 - θ) * (1 - θ) ^ (x - 2) := by
      have hidx : x - 1 = (x - 2) + 1 := by omega
      rw [hidx, pow_succ']
    rw [hpow]
    ring
  · subst hxs_eq
    rw [runsStepNat_true_of_le hx1 hxN le_rfl, runsStepNat_false_of_ge hx1 hxN le_rfl]
    rw [runsStateAbsorbH0_start hs1 hs2,
      runsStateAbsorbH0_succ_start hs1 hs2 hθ0 hθ1,
      runsStateAbsorbH0_pred_start hs1 hs2]
    rw [runsAbsorbH0ByLengths, hsub]
    have hpow : (1 - θ) ^ (x - 1) = (1 - θ) * (1 - θ) ^ (x - 2) := by
      have hidx : x - 1 = (x - 2) + 1 := by omega
      rw [hidx, pow_succ']
    rw [hpow]
    ring
  · rw [runsStepNat_true_of_gt hx1 hxN hsx, runsStepNat_false_of_ge hx1 hxN hsx.le]
    rw [runsStateAbsorbH0_pred_start hs1 hs2]
    set u0 := (1 - (1 - θ) ^ (s - 2)) *
      (θ ^ (N - s - 1) /
        (θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2)))
    have hx_lhs : runsStateAbsorbH0 N s θ x = θ ^ (N - x) + (1 - θ ^ (N - x)) * u0 := by
      rw [runsStateAbsorbH0]
      have h1 : ¬ x ≤ 1 := by omega
      have h2 : ¬ N ≤ x := by omega
      have h3 : ¬ x = s := by omega
      simp [h1, h2, h3, hsx, hsub, u0]
    have hx_succ : runsStateAbsorbH0 N s θ (x + 1) =
        θ ^ (N - (x + 1)) + (1 - θ ^ (N - (x + 1))) * u0 := by
      by_cases hxN' : x + 1 = N
      · have hN2 : 2 ≤ N := by omega
        rw [hxN', runsStateAbsorbH0_self_of_two_le hN2]
        simp
      · rw [runsStateAbsorbH0]
        have h1 : ¬ x + 1 ≤ 1 := by omega
        have h2 : ¬ N ≤ x + 1 := by omega
        have h3 : ¬ x + 1 = s := by omega
        have h4 : s < x + 1 := by omega
        simp [h1, h2, h3, h4, hsub, u0]
    rw [hx_lhs, hx_succ]
    have hpow : θ ^ (N - x) = θ * θ ^ (N - (x + 1)) := by
      have hidx : N - x = (N - (x + 1)) + 1 := by omega
      rw [hidx, pow_succ']
    rw [hpow]
    ring

/-- Exact first-step Markov harmonic identity for `runsStateAbsorbH0` on $\theta \in (0, 1)$. -/
theorem runsStateAbsorbH0_harmonic {N s x : ℕ} (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    (hx1 : 1 < x) (hxN : x < N) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    runsStateAbsorbH0 N s θ x =
      θ * runsStateAbsorbH0 N s θ (runsStepNat N s x true) +
        (1 - θ) * runsStateAbsorbH0 N s θ (runsStepNat N s x false) :=
  runsStateAbsorbH0_harmonic_of_mem_Icc hs1 hs2 hx1 hxN hθ0.le hθ1.le

/-- Exact first-step Markov harmonic identity for `runsStateAbsorbH0` at all $x \in \mathbb{N}$
and all $\theta \in [0, 1]$ (including the absorbing endpoints $x \le 1$ and $x \ge N$). -/
theorem runsStateAbsorbH0_harmonic_all {N s : ℕ} (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    (x : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    runsStateAbsorbH0 N s θ x =
      θ * runsStateAbsorbH0 N s θ (runsStepNat N s x true) +
        (1 - θ) * runsStateAbsorbH0 N s θ (runsStepNat N s x false) := by
  by_cases hx1 : x ≤ 1
  · have hstep (b : Bool) : runsStepNat N s x b = 1 := by simp [runsStepNat, hx1]
    have habs : runsStateAbsorbH0 N s θ x = 0 := by simp [runsStateAbsorbH0, hx1]
    rw [habs, hstep true, hstep false, runsStateAbsorbH0_one]; ring
  · by_cases hxN : N ≤ x
    · have hN1 : ¬ N ≤ 1 := by omega
      have hstep (b : Bool) : runsStepNat N s x b = N := by simp [runsStepNat, hx1, hxN]
      have habs : runsStateAbsorbH0 N s θ x = 1 := by simp [runsStateAbsorbH0, hx1, hxN]
      rw [habs, hstep true, hstep false, runsStateAbsorbH0_self_of_two_le (by omega)]; ring
    · exact runsStateAbsorbH0_harmonic_of_mem_Icc hs1 hs2 (by omega) (by omega) hθ0 hθ1

/-- From any state $x < N$ with $2 \le s \le N - 1$, observing `false` in `runsStepNat` stays
strictly below $N$. -/
theorem runsStepNat_false_lt {N s x : ℕ} (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1) (hx : x < N) :
    runsStepNat N s x false < N := by
  simp only [runsStepNat, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega

/-- From any non-absorbing state $1 < x < N$ with $s \le N - 1$, observing `true` in `runsStepNat`
strictly increases the state (and stays at most $N$). -/
theorem runsStepNat_true_gt {N s x : ℕ} (hs2 : s ≤ N - 1) (hx1 : 1 < x) (hxN : x < N) :
    x < runsStepNat N s x true ∧ runsStepNat N s x true ≤ N := by
  simp only [runsStepNat, ↓reduceIte]; split_ifs <;> omega

/-- From any non-absorbing state $1 < x < N$ with $2 \le s$, observing `false` in `runsStepNat`
strictly decreases the state (and stays at least $1$). -/
theorem runsStepNat_false_lt_self {N s x : ℕ} (hs1 : 2 ≤ s) (hx1 : 1 < x) (hxN : x < N) :
    1 ≤ runsStepNat N s x false ∧ runsStepNat N s x false < x := by
  simp only [runsStepNat, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega

/-- For $\theta \in (0, 1)$, `runsAbsorbH0ByLengths a b θ` is nonnegative. -/
theorem runsAbsorbH0ByLengths_nonneg (a b : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 ≤ runsAbsorbH0ByLengths a b θ := by
  rw [runsAbsorbH0ByLengths]
  have hnum : 0 ≤ θ ^ (a - 1) * (1 - (1 - θ) ^ b) := by
    refine mul_nonneg (pow_nonneg hθ0.le _) (sub_nonneg.mpr ?_)
    exact pow_le_one₀ (sub_nonneg.mpr hθ1.le) (sub_le_self 1 hθ0.le)
  exact div_nonneg hnum (runsAbsorbDenom_pos a b hθ0 hθ1).le

/-- For $\theta \in (0, 1)$, `runsAbsorbH1ByLengths a b θ` is nonnegative. -/
theorem runsAbsorbH1ByLengths_nonneg (a b : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 ≤ runsAbsorbH1ByLengths a b θ := by
  rw [runsAbsorbH1ByLengths]
  have hnum : 0 ≤ (1 - θ) ^ (b - 1) * (1 - θ ^ a) := by
    refine mul_nonneg (pow_nonneg (sub_nonneg.mpr hθ1.le) _) (sub_nonneg.mpr ?_)
    exact pow_le_one₀ hθ0.le hθ1.le
  exact div_nonneg hnum (runsAbsorbDenom_pos a b hθ0 hθ1).le

/-- For $a \ge 1$, $b \ge 1$, and $\theta \in (0, 1)$, the probabilities of absorbing in
$\mathcal{H}_0$ and $\mathcal{H}_1$ sum to $1$. -/
theorem runsAbsorbH0ByLengths_add_runsAbsorbH1ByLengths {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    runsAbsorbH0ByLengths a b θ + runsAbsorbH1ByLengths a b θ = 1 := by
  rw [runsAbsorbH0ByLengths, runsAbsorbH1ByLengths, ← add_div]
  have hD : θ ^ (a - 1) + (1 - θ) ^ (b - 1) - θ ^ (a - 1) * (1 - θ) ^ (b - 1) ≠ 0 :=
    (runsAbsorbDenom_pos a b hθ0 hθ1).ne'
  have ha' : θ ^ a = θ ^ (a - 1) * θ := by
    conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ]
  have hb' : (1 - θ) ^ b = (1 - θ) ^ (b - 1) * (1 - θ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ]
  rw [ha', hb']
  have hnum :
      θ ^ (a - 1) * (1 - (1 - θ) ^ (b - 1) * (1 - θ)) +
          (1 - θ) ^ (b - 1) * (1 - θ ^ (a - 1) * θ) =
        θ ^ (a - 1) + (1 - θ) ^ (b - 1) - θ ^ (a - 1) * (1 - θ) ^ (b - 1) := by
    ring
  rw [hnum, div_self hD]

/-- Key upper bound on the $\mathcal{H}_0$ absorption probability:
$\mathrm{runsAbsorbH0ByLengths}(a, b, \theta) \le \frac{\theta^{a-1}}{(1-\theta)^{b-1}}$. -/
theorem runsAbsorbH0ByLengths_le_div (a b : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    runsAbsorbH0ByLengths a b θ ≤ θ ^ (a - 1) / (1 - θ) ^ (b - 1) := by
  rw [runsAbsorbH0ByLengths]
  have hx0 : 0 < θ ^ (a - 1) := pow_pos hθ0 _
  have hy0 : 0 < (1 - θ) ^ (b - 1) := pow_pos (sub_pos.mpr hθ1) _
  have hy1 : (1 - θ) ^ (b - 1) ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hθ1.le) (sub_le_self 1 hθ0.le)
  have hb0 : 0 ≤ (1 - θ) ^ b := pow_nonneg (sub_nonneg.mpr hθ1.le) _
  have hnum : θ ^ (a - 1) * (1 - (1 - θ) ^ b) ≤ θ ^ (a - 1) := by nlinarith
  have hden : (1 - θ) ^ (b - 1) ≤
      θ ^ (a - 1) + (1 - θ) ^ (b - 1) - θ ^ (a - 1) * (1 - θ) ^ (b - 1) := by
    have : 0 ≤ θ ^ (a - 1) * (1 - (1 - θ) ^ (b - 1)) := mul_nonneg hx0.le (sub_nonneg.mpr hy1)
    linarith
  have hD0 : 0 < θ ^ (a - 1) + (1 - θ) ^ (b - 1) - θ ^ (a - 1) * (1 - θ) ^ (b - 1) :=
    runsAbsorbDenom_pos a b hθ0 hθ1
  calc
    (θ ^ (a - 1) * (1 - (1 - θ) ^ b)) /
        (θ ^ (a - 1) + (1 - θ) ^ (b - 1) - θ ^ (a - 1) * (1 - θ) ^ (b - 1))
      ≤ θ ^ (a - 1) /
          (θ ^ (a - 1) + (1 - θ) ^ (b - 1) - θ ^ (a - 1) * (1 - θ) ^ (b - 1)) :=
        div_le_div_of_nonneg_right hnum hD0.le
    _ ≤ θ ^ (a - 1) / (1 - θ) ^ (b - 1) :=
        div_le_div_of_nonneg_left hx0.le hy0 hden

/-- Key upper bound on the $\mathcal{H}_1$ absorption probability:
$\mathrm{runsAbsorbH1ByLengths}(a, b, \theta) \le \frac{(1-\theta)^{b-1}}{\theta^{a-1}}$. -/
theorem runsAbsorbH1ByLengths_le_div (a b : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    runsAbsorbH1ByLengths a b θ ≤ (1 - θ) ^ (b - 1) / θ ^ (a - 1) := by
  rw [runsAbsorbH1ByLengths]
  have hx0 : 0 < θ ^ (a - 1) := pow_pos hθ0 _
  have hx1 : θ ^ (a - 1) ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
  have hy0 : 0 < (1 - θ) ^ (b - 1) := pow_pos (sub_pos.mpr hθ1) _
  have ha0 : 0 ≤ θ ^ a := pow_nonneg hθ0.le _
  have hnum : (1 - θ) ^ (b - 1) * (1 - θ ^ a) ≤ (1 - θ) ^ (b - 1) := by nlinarith
  have hden : θ ^ (a - 1) ≤
      θ ^ (a - 1) + (1 - θ) ^ (b - 1) - θ ^ (a - 1) * (1 - θ) ^ (b - 1) := by
    have : 0 ≤ (1 - θ) ^ (b - 1) * (1 - θ ^ (a - 1)) := mul_nonneg hy0.le (sub_nonneg.mpr hx1)
    linarith
  have hD0 : 0 < θ ^ (a - 1) + (1 - θ) ^ (b - 1) - θ ^ (a - 1) * (1 - θ) ^ (b - 1) :=
    runsAbsorbDenom_pos a b hθ0 hθ1
  calc
    ((1 - θ) ^ (b - 1) * (1 - θ ^ a)) /
        (θ ^ (a - 1) + (1 - θ) ^ (b - 1) - θ ^ (a - 1) * (1 - θ) ^ (b - 1))
      ≤ (1 - θ) ^ (b - 1) /
          (θ ^ (a - 1) + (1 - θ) ^ (b - 1) - θ ^ (a - 1) * (1 - θ) ^ (b - 1)) :=
        div_le_div_of_nonneg_right hnum hD0.le
    _ ≤ (1 - θ) ^ (b - 1) / θ ^ (a - 1) :=
        div_le_div_of_nonneg_left hy0.le hx0 hden

/-- Monotonicity of the $\mathcal{H}_0$ upper-bound ratio on $0 < \theta \le q < 1$. -/
theorem pow_div_one_sub_pow_le_of_le (a b : ℕ) {θ q : ℝ}
    (hθ0 : 0 < θ) (hθq : θ ≤ q) (hq1 : q < 1) :
    θ ^ (a - 1) / (1 - θ) ^ (b - 1) ≤ q ^ (a - 1) / (1 - q) ^ (b - 1) := by
  have hnum : θ ^ (a - 1) ≤ q ^ (a - 1) := pow_le_pow_left₀ hθ0.le hθq _
  have hden : (1 - q) ^ (b - 1) ≤ (1 - θ) ^ (b - 1) :=
    pow_le_pow_left₀ (sub_nonneg.mpr hq1.le) (sub_le_sub_left hθq 1) _
  have hq0 : 0 ≤ q ^ (a - 1) := pow_nonneg (hθ0.le.trans hθq) _
  have h1q : 0 < (1 - q) ^ (b - 1) := pow_pos (sub_pos.mpr hq1) _
  exact div_le_div₀ hq0 hnum h1q hden

/-- Monotonicity of the $\mathcal{H}_1$ upper-bound ratio on $0 < p \le \theta < 1$. -/
theorem one_sub_pow_div_pow_le_of_le (a b : ℕ) {p θ : ℝ}
    (hp0 : 0 < p) (hpθ : p ≤ θ) (hθ1 : θ < 1) :
    (1 - θ) ^ (b - 1) / θ ^ (a - 1) ≤ (1 - p) ^ (b - 1) / p ^ (a - 1) := by
  have hnum : (1 - θ) ^ (b - 1) ≤ (1 - p) ^ (b - 1) :=
    pow_le_pow_left₀ (sub_nonneg.mpr hθ1.le) (sub_le_sub_left hpθ 1) _
  have hden : p ^ (a - 1) ≤ θ ^ (a - 1) := pow_le_pow_left₀ hp0.le hpθ _
  have h1p : 0 ≤ (1 - p) ^ (b - 1) := pow_nonneg (sub_nonneg.mpr (hpθ.trans hθ1.le)) _
  have hp_pos : 0 < p ^ (a - 1) := pow_pos hp0 _
  exact div_le_div₀ h1p hnum hp_pos hden

/-- At $\theta = 0$, the $\mathcal{H}_0$ absorption probability is $0$. -/
@[simp]
theorem runsAbsorbH0ByLengths_zero (a b : ℕ) : runsAbsorbH0ByLengths a b 0 = 0 := by
  simp [runsAbsorbH0ByLengths]

/-- At $\theta = 1$, the $\mathcal{H}_1$ absorption probability is $0$. -/
@[simp]
theorem runsAbsorbH1ByLengths_one (a b : ℕ) : runsAbsorbH1ByLengths a b 1 = 0 := by
  simp [runsAbsorbH1ByLengths]

/-- For $a \ge 1$, at $\theta = 0$ the $\mathcal{H}_1$ absorption probability is $1$. -/
theorem runsAbsorbH1ByLengths_zero_of_one_le {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    runsAbsorbH1ByLengths a b 0 = 1 := by
  have ha0 : a ≠ 0 := by omega
  simp [runsAbsorbH1ByLengths, zero_pow ha0]

/-- For $b \ge 1$, at $\theta = 1$ the $\mathcal{H}_0$ absorption probability is $1$. -/
theorem runsAbsorbH0ByLengths_one_of_one_le (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    runsAbsorbH0ByLengths a b 1 = 1 := by
  have hb0 : b ≠ 0 := by omega
  simp [runsAbsorbH0ByLengths, zero_pow hb0]

end Papers.arxiv_2206_09395
