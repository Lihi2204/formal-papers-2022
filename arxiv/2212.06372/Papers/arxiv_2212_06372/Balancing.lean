module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kisan Bhoi and Prasanta Kumar Ray,
"On the Diophantine equation $B_{n_{1}}+B_{n_{2}}=2^{a_{1}}+2^{a_{2}}+2^{a_{3}}$",
arXiv:2212.06372 (v2), https://arxiv.org/abs/2212.06372 (DOI: 10.46298/cm.10476).
Original paper copyright (c) 2022-2023 Kisan Bhoi and Prasanta Kumar Ray, arXiv source licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Papers.arxiv_2212_06372.BalancingDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Balancing Numbers, Binet Bounds, 2-adic Valuation, and Small-Range Classification

This module formalizes the foundational theory of balancing numbers and exponential Diophantine
predicates from Kisan Bhoi and Prasanta Kumar Ray,
*On the Diophantine equation $B_{n_{1}}+B_{n_{2}}=2^{a_{1}}+2^{a_{2}}+2^{a_{3}}$*
(`arXiv:2212.06372v2`, Communications in Mathematics 31 (2023), no. 1, 375--389), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Building on the balancing sequence `balancingNumber` and the Behera--Panda balancer
relation `IsBalancingWith` from `Papers.arxiv_2212_06372.BalancingDefs`, we provide
Lucas-sequence bridges (`LinearRecurrence.lucasU 6 1`), the characteristic roots `balancingAlpha`
and `balancingBeta` together with Binet's formula and the exponential sandwich
$\alpha^{n-1} < B_n < \alpha^n$, the Diophantine solution predicates and finite solution sets for
sums of two balancing numbers equal to one, two, or three powers of $2$, logarithmic exponent
bounds relating $n_1$ and $a_1$, an explicit counterexample refuting the intermediate Section 3.1
claim $a_1 < n_1$ ($n_1 \ge 3$), the sharp 2-adic bound $2^{a_3} \le 2 n_1$ via Pell and
Lucas-balancing/cobalancing factorizations, and the complete classification of solutions in the
range $n_1 \le 15$.

All declarations are isolated inside `Papers.arxiv_2212_06372`.

## Main declarations

* `Papers.arxiv_2212_06372.balancingNumber_three`,
  `Papers.arxiv_2212_06372.balancingNumber_add_one_eq_sub`,
  `Papers.arxiv_2212_06372.balancingNumber_pos`,
  `Papers.arxiv_2212_06372.intCast_balancingNumber_eq_lucasU`,
  `Papers.arxiv_2212_06372.cast_balancingNumber_eq_lucasU`,
  `Papers.arxiv_2212_06372.isBalancingWith_iff_sum`,
  `Papers.arxiv_2212_06372.exists_isBalancingWith_balancingNumber`:
  recurrence, positivity, `LinearRecurrence.lucasU 6 1` bridges, and Behera--Panda balancer
  identities for canonical `balancingNumber` and `IsBalancingWith`.
* `Papers.arxiv_2212_06372.balancingAlpha`, `Papers.arxiv_2212_06372.balancingBeta`,
  `Papers.arxiv_2212_06372.cast_balancingNumber_eq_binet`,
  `Papers.arxiv_2212_06372.balancingAlpha_pow_sub_one_le_balancingNumber`,
  `Papers.arxiv_2212_06372.balancingAlpha_pow_sub_one_lt_balancingNumber`,
  `Papers.arxiv_2212_06372.balancingNumber_lt_balancingAlpha_pow_of_one_le`,
  `Papers.arxiv_2212_06372.balancingNumber_lt_balancingAlpha_pow`:
  characteristic roots $3 \pm \sqrt{8}$, Binet's formula, and exponential bounds
  $\alpha^{n-1} < B_n < \alpha^n$ ($n > 1$).
* `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol`,
  `Papers.arxiv_2212_06372.balancingThreePowTwoSolSet`,
  `Papers.arxiv_2212_06372.IsBalancingTwoPowTwoSol`,
  `Papers.arxiv_2212_06372.balancingTwoPowTwoSolSet`,
  `Papers.arxiv_2212_06372.IsBalancingOnePowTwoSol`,
  `Papers.arxiv_2212_06372.balancingOnePowTwoSolSet`:
  Diophantine solution predicates and candidate solution sets for $B_{n_1} + B_{n_2}$ equal to
  sums of three, two, or one power of $2$.
* `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.two_le_first`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.sub_one_lt_div_log_balancingAlpha`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.gt_sub_one_mul_div_log_balancingAlpha`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.exponent_bounds`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.first_lt_first_exp_of_three_le`,
  `Papers.arxiv_2212_06372.not_forall_first_exp_lt_first`:
  lower bound $2 \le n_1$, logarithmic bounds comparing $n_1$ and $a_1$, and refutation of
  $a_1 < n_1$ for $n_1 \ge 3$.
* `Papers.arxiv_2212_06372.balancingNumber_mod_two`,
  `Papers.arxiv_2212_06372.two_pow_dvd_of_two_pow_dvd_balancingNumber`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.two_pow_third_le_two_mul`:
  2-adic divisibility $2^e \mid B_s \implies 2^e \mid s$ ($s \ge 1$) and the universal bound
  $2^{a_3} \le 2 n_1$.
* `Papers.arxiv_2212_06372.isBalancingThreePowTwoSol_iff_of_le_fifteen`,
  `Papers.arxiv_2212_06372.isBalancingTwoPowTwoSol_iff_of_le_fifteen`,
  `Papers.arxiv_2212_06372.isBalancingOnePowTwoSol_iff_of_le_fifteen`:
  complete small-range solution classifications for $n_1 \le 15$.

## Source correspondence

* Section 1, introductory balancer equation and recurrence (lines 57--65):
  `IsBalancingWith`, `balancingNumber`, `isBalancingWith_iff_sum`,
  `exists_isBalancingWith_balancingNumber`, `balancingNumber_add_one_eq_sub`.
* Section 1, Binet's formula and Eq. (1) (lines 65--73):
  `balancingAlpha`, `balancingBeta`, `cast_balancingNumber_eq_binet`,
  `balancingAlpha_pow_sub_one_lt_balancingNumber`, `balancingNumber_lt_balancingAlpha_pow`.
* Section 1, Eq. (2) and Theorem 1 statement, plus Section 3 corollaries (Theorems 3--4,
  lines 78--93 and 774--794): `IsBalancingThreePowTwoSol`, `balancingThreePowTwoSolSet`,
  `IsBalancingTwoPowTwoSol`, `balancingTwoPowTwoSolSet`, `IsBalancingOnePowTwoSol`,
  `balancingOnePowTwoSolSet`.
* Section 2, Lemma 3 (lines 192--219):
  `IsBalancingThreePowTwoSol.two_le_first`,
  `IsBalancingThreePowTwoSol.sub_one_lt_div_log_balancingAlpha`,
  `IsBalancingThreePowTwoSol.gt_sub_one_mul_div_log_balancingAlpha`,
  `IsBalancingThreePowTwoSol.exponent_bounds`.
* Section 3.1, intermediate exponent comparison (lines 276 and 555):
  `IsBalancingThreePowTwoSol.first_lt_first_exp_of_three_le`,
  `not_forall_first_exp_lt_first`.
* Section 3, initial search range and 2-adic structure:
  `IsBalancingThreePowTwoSol.two_pow_third_le_two_mul`,
  `isBalancingThreePowTwoSol_iff_of_le_fifteen`,
  `isBalancingTwoPowTwoSol_iff_of_le_fifteen`,
  `isBalancingOnePowTwoSol_iff_of_le_fifteen`.

## Formalization notes

* In `arXiv:2212.06372v2`, Section 3.1 (lines 276 and 555), the proof claims $a_1 < n_1$ (hence
  $D = \max\{1, n_1, |a_2|\} = n_1$). Since $B_n > 3 \cdot 2^n$ for all $n \ge 3$, every solution
  with $n_1 \ge 3$ actually satisfies $n_1 < a_1$
  (`IsBalancingThreePowTwoSol.first_lt_first_exp_of_three_le`), refuted explicitly at
  $(3, 0, 5, 1, 0)$ in `not_forall_first_exp_lt_first`.
* In `arXiv:2212.06372v2`, Section 3, Theorem 4 (final unlabelled theorem, lines 785--794), the
  displayed solution set for $B_{n_1} + B_{n_2} = 2^{a_1}$ ($n_1 \ge n_2 \ge 0$, $a_1 \ge 0$) is
  printed as $\{(1, 1, 0), (1, 1, 1)\}$. For $(1, 1, 0)$ one has $B_1 + B_1 = 2 \ne 1 = 2^0$,
  whereas $(1, 0, 0)$ satisfies $B_1 + B_0 = 1 + 0 = 2^0$; `balancingOnePowTwoSolSet` records the
  repaired set `{(1, 0, 0), (1, 1, 1)}` (verified for $n_1 \le 15$ in
  `isBalancingOnePowTwoSol_iff_of_le_fifteen`).
-/

public section

namespace Papers.arxiv_2212_06372

open scoped Papers.arxiv_2212_06372

/-! ### Balancing numbers and Lucas bridge -/

/-- The third balancing number is $B_3 = 35$. -/
theorem balancingNumber_three : balancingNumber 3 = 35 :=
  rfl

/-- Shifted recurrence $B_{n+1} = 6 B_n - B_{n-1}$ for all $n \ge 1$. -/
theorem balancingNumber_add_one_eq_sub {n : ℕ} (hn : 1 ≤ n) :
    balancingNumber (n + 1) =
      6 * balancingNumber n - balancingNumber (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa only [Nat.add_sub_cancel] using balancingNumber_add_two m

/-- Every balancing number of positive index is positive. -/
theorem balancingNumber_pos {n : ℕ} (hn : 1 ≤ n) : 0 < balancingNumber n :=
  balancingNumber_strictMono hn

private theorem cast_balancingNumber_eq_lucasU_ring {R : Type*} [CommRing R] (n : ℕ) :
    (balancingNumber n : R) = LinearRecurrence.lucasU 6 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    have hadd := balancingNumber_add_two_add m
    have hcast : (balancingNumber (m + 2) : R) + (balancingNumber m : R) =
        6 * (balancingNumber (m + 1) : R) := by
      simpa using congrArg (Nat.cast : ℕ → R) hadd
    rw [LinearRecurrence.lucasU_add_two, ← ih0, ← ih1]
    linear_combination hcast

/-- Over `ℤ`, the sequence `balancingNumber` coincides with `LinearRecurrence.lucasU 6 1`. -/
theorem intCast_balancingNumber_eq_lucasU (n : ℕ) :
    (balancingNumber n : ℤ) = LinearRecurrence.lucasU 6 1 n :=
  cast_balancingNumber_eq_lucasU_ring n

/-- Over `ℝ`, the sequence `balancingNumber` coincides with `LinearRecurrence.lucasU 6 1`. -/
theorem cast_balancingNumber_eq_lucasU (n : ℕ) :
    (balancingNumber n : ℝ) = LinearRecurrence.lucasU 6 1 n :=
  cast_balancingNumber_eq_lucasU_ring n

/-- Behera--Panda balancer equation $1 + \dots + (n - 1) = (n + 1) + \dots + (n + r)$ for
$n \ge 1$. -/
theorem isBalancingWith_iff_sum {n r : ℕ} (hn : 1 ≤ n) :
    IsBalancingWith n r ↔
      ∑ k ∈ Finset.Icc 1 (n - 1), k = ∑ k ∈ Finset.Icc (n + 1) (n + r), k := by
  rw [isBalancingWith_iff]
  have hleft : ∑ i ∈ Finset.Ico 1 n, i = ∑ k ∈ Finset.Icc 1 (n - 1), k := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    clear hn
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega)]
  have hright : ∑ j ∈ Finset.Icc 1 r, (n + j) = ∑ k ∈ Finset.Icc (n + 1) (n + r), k := by
    induction r with
    | zero => simp
    | succ d ih =>
      have htop : n + (d + 1) = (n + d) + 1 := by omega
      rw [Finset.sum_Icc_succ_top (by omega), ih, htop, Finset.sum_Icc_succ_top (by omega)]
  rw [hleft, hright]

/-- Every balancing number `balancingNumber m` admits a balancer $r$. -/
theorem exists_isBalancingWith_balancingNumber (m : ℕ) :
    ∃ r, IsBalancingWith (balancingNumber m) r :=
  ⟨cobalancingNumber m, isBalancingWith_balancingNumber_cobalancingNumber m⟩

/-! ### Characteristic roots `balancingAlpha` and `balancingBeta` -/

/-- The dominant characteristic root $\alpha = 3 + \sqrt{8}$ of the balancing polynomial
$X^2 - 6 X + 1$. -/
noncomputable def balancingAlpha : ℝ :=
  3 + Real.sqrt 8

/-- The conjugate characteristic root $\beta = 3 - \sqrt{8}$ of the balancing polynomial
$X^2 - 6 X + 1$. -/
noncomputable def balancingBeta : ℝ :=
  3 - Real.sqrt 8

/-- Definitional unfolding of `balancingAlpha`. -/
theorem balancingAlpha_def : balancingAlpha = 3 + Real.sqrt 8 := by
  rfl

/-- Definitional unfolding of `balancingBeta`. -/
theorem balancingBeta_def : balancingBeta = 3 - Real.sqrt 8 := by
  rfl

private theorem sqrt_eight_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  have h8 : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
  rw [h8, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- Representation $\alpha = 3 + 2\sqrt{2}$. -/
theorem balancingAlpha_eq_three_add_two_mul_sqrt_two :
    balancingAlpha = 3 + 2 * Real.sqrt 2 := by
  rw [balancingAlpha_def, sqrt_eight_eq]

/-- Representation $\beta = 3 - 2\sqrt{2}$. -/
theorem balancingBeta_eq_three_sub_two_mul_sqrt_two :
    balancingBeta = 3 - 2 * Real.sqrt 2 := by
  rw [balancingBeta_def, sqrt_eight_eq]

/-- The dominant root $\alpha$ is the square of the fundamental Pell unit $1 + \sqrt{2}$. -/
theorem balancingAlpha_eq_one_add_sqrt_two_sq :
    balancingAlpha = (1 + Real.sqrt 2) ^ 2 := by
  rw [balancingAlpha_eq_three_add_two_mul_sqrt_two]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  linear_combination -hsq

/-- The conjugate root $\beta$ is the square of $1 - \sqrt{2}$. -/
theorem balancingBeta_eq_one_sub_sqrt_two_sq :
    balancingBeta = (1 - Real.sqrt 2) ^ 2 := by
  rw [balancingBeta_eq_three_sub_two_mul_sqrt_two]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  linear_combination -hsq

@[scoped simp]
theorem balancingAlpha_add_balancingBeta :
    balancingAlpha + balancingBeta = 6 := by
  rw [balancingAlpha_def, balancingBeta_def]
  ring

@[scoped simp]
theorem balancingAlpha_sub_balancingBeta :
    balancingAlpha - balancingBeta = 4 * Real.sqrt 2 := by
  rw [balancingAlpha_eq_three_add_two_mul_sqrt_two, balancingBeta_eq_three_sub_two_mul_sqrt_two]
  ring

@[scoped simp]
theorem balancingAlpha_mul_balancingBeta :
    balancingAlpha * balancingBeta = 1 := by
  rw [balancingAlpha_def, balancingBeta_def]
  have hsq : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by positivity)
  linear_combination -hsq

@[scoped simp]
theorem balancingBeta_mul_balancingAlpha :
    balancingBeta * balancingAlpha = 1 := by
  rw [mul_comm, balancingAlpha_mul_balancingBeta]

@[scoped simp]
theorem inv_balancingBeta : balancingBeta⁻¹ = balancingAlpha :=
  inv_eq_of_mul_eq_one_left balancingAlpha_mul_balancingBeta

@[scoped simp]
theorem inv_balancingAlpha : balancingAlpha⁻¹ = balancingBeta :=
  inv_eq_of_mul_eq_one_right balancingAlpha_mul_balancingBeta

/-- The root $\alpha = 3 + \sqrt{8}$ satisfies $\alpha^2 - 6\alpha + 1 = 0$. -/
theorem balancingAlpha_sq_sub_six_mul_add_one :
    balancingAlpha ^ 2 - 6 * balancingAlpha + 1 = 0 := by
  calc
    balancingAlpha ^ 2 - 6 * balancingAlpha + 1
      = balancingAlpha ^ 2 - (balancingAlpha + balancingBeta) * balancingAlpha +
          balancingAlpha * balancingBeta := by
        rw [balancingAlpha_add_balancingBeta, balancingAlpha_mul_balancingBeta]
    _ = 0 := by ring

/-- The root $\beta = 3 - \sqrt{8}$ satisfies $\beta^2 - 6\beta + 1 = 0$. -/
theorem balancingBeta_sq_sub_six_mul_add_one :
    balancingBeta ^ 2 - 6 * balancingBeta + 1 = 0 := by
  calc
    balancingBeta ^ 2 - 6 * balancingBeta + 1
      = balancingBeta ^ 2 - (balancingAlpha + balancingBeta) * balancingBeta +
          balancingAlpha * balancingBeta := by
        rw [balancingAlpha_add_balancingBeta, balancingAlpha_mul_balancingBeta]
    _ = 0 := by ring

/-- Lower decimal bound $5.82 < \alpha$. -/
theorem balancingAlpha_gt_d2 : (5.82 : ℝ) < balancingAlpha := by
  rw [balancingAlpha_def]
  have h : (2.82 : ℝ) < Real.sqrt 8 := by
    rw [Real.lt_sqrt (by positivity)]
    norm_num
  linarith

/-- Upper decimal bound $\alpha < 5.83$. -/
theorem balancingAlpha_lt_d2 : balancingAlpha < (5.83 : ℝ) := by
  rw [balancingAlpha_def]
  have h : Real.sqrt 8 < (2.83 : ℝ) := by
    rw [Real.sqrt_lt' (by positivity)]
    norm_num
  linarith

/-- The conjugate root $\beta = 3 - \sqrt{8}$ is strictly positive. -/
theorem balancingBeta_pos : 0 < balancingBeta := by
  rw [balancingBeta_def]
  have h : Real.sqrt 8 < 3 := by
    rw [Real.sqrt_lt' (by positivity)]
    norm_num
  linarith

/-- Upper decimal bound $\beta < 0.18$. -/
theorem balancingBeta_lt_d2 : balancingBeta < (0.18 : ℝ) := by
  linarith [balancingAlpha_add_balancingBeta, balancingAlpha_gt_d2]

/-- The dominant root $\alpha$ is strictly greater than $1$. -/
theorem one_lt_balancingAlpha : 1 < balancingAlpha := by
  linarith [balancingAlpha_gt_d2]

/-- The dominant root $\alpha$ is strictly positive. -/
theorem balancingAlpha_pos : 0 < balancingAlpha := by
  linarith [balancingAlpha_gt_d2]

/-- The conjugate root $\beta$ is strictly less than $1$. -/
theorem balancingBeta_lt_one : balancingBeta < 1 := by
  linarith [balancingBeta_lt_d2]

/-- The natural logarithm $\log \alpha$ is strictly positive. -/
theorem log_balancingAlpha_pos : 0 < Real.log balancingAlpha :=
  Real.log_pos one_lt_balancingAlpha

/-! ### Binet's formula and exponential bounds for balancing numbers -/

/-- **Binet's formula for balancing numbers.** For every $n \in \mathbb{N}$,
$B_n = (\alpha^n - \beta^n) / (4\sqrt{2})$. -/
theorem cast_balancingNumber_eq_binet (n : ℕ) :
    (balancingNumber n : ℝ) =
      (balancingAlpha ^ n - balancingBeta ^ n) / (4 * Real.sqrt 2) := by
  rw [balancingNumber_binet n, balancingAlpha_eq_one_add_sqrt_two_sq,
    balancingBeta_eq_one_sub_sqrt_two_sq, ← pow_mul, ← pow_mul]

private theorem sub_four_sqrt_two_mul_pow_eq (m : ℕ) :
    (balancingAlpha ^ (m + 1) - balancingBeta ^ (m + 1)) -
        4 * Real.sqrt 2 * balancingAlpha ^ m =
      (balancingAlpha ^ m - balancingBeta ^ m) * balancingBeta := by
  have hsub : balancingAlpha - 4 * Real.sqrt 2 = balancingBeta := by
    linarith [balancingAlpha_sub_balancingBeta]
  calc
    (balancingAlpha ^ (m + 1) - balancingBeta ^ (m + 1)) -
        4 * Real.sqrt 2 * balancingAlpha ^ m
      = balancingAlpha ^ m * (balancingAlpha - 4 * Real.sqrt 2) -
          balancingBeta ^ m * balancingBeta := by ring
    _ = balancingAlpha ^ m * balancingBeta -
          balancingBeta ^ m * balancingBeta := by rw [hsub]
    _ = (balancingAlpha ^ m - balancingBeta ^ m) * balancingBeta := by ring

/-- Weak exponential lower bound $\alpha^{n-1} \le B_n$ for all $n \ge 1$ (with equality at
$n = 1$). -/
theorem balancingAlpha_pow_sub_one_le_balancingNumber {n : ℕ} (hn : 1 ≤ n) :
    balancingAlpha ^ (n - 1) ≤ (balancingNumber n : ℝ) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hden : 0 < 4 * Real.sqrt 2 := by positivity
    rw [cast_balancingNumber_eq_binet, le_div_iff₀ hden, mul_comm]
    have hle : balancingBeta ^ m ≤ balancingAlpha ^ m := by
      gcongr
      · exact balancingBeta_pos.le
      · linarith [balancingBeta_lt_one, one_lt_balancingAlpha]
    have hnonneg : 0 ≤ (balancingAlpha ^ m - balancingBeta ^ m) * balancingBeta :=
      mul_nonneg (sub_nonneg.mpr hle) balancingBeta_pos.le
    linarith [sub_four_sqrt_two_mul_pow_eq m]

/-- Strict exponential lower bound $\alpha^{n-1} < B_n$ for all $n > 1$. -/
theorem balancingAlpha_pow_sub_one_lt_balancingNumber {n : ℕ} (hn : 1 < n) :
    balancingAlpha ^ (n - 1) < (balancingNumber n : ℝ) := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : m ≠ 0 := by omega
    simp only [Nat.add_sub_cancel]
    have hden : 0 < 4 * Real.sqrt 2 := by positivity
    rw [cast_balancingNumber_eq_binet, lt_div_iff₀ hden, mul_comm]
    have hlt : balancingBeta ^ m < balancingAlpha ^ m :=
      pow_lt_pow_left₀
        (by linarith [balancingBeta_lt_one, one_lt_balancingAlpha])
        balancingBeta_pos.le hm
    have hpos : 0 < (balancingAlpha ^ m - balancingBeta ^ m) * balancingBeta :=
      mul_pos (sub_pos.mpr hlt) balancingBeta_pos
    linarith [sub_four_sqrt_two_mul_pow_eq m]

/-- Strict exponential upper bound $B_n < \alpha^n$ for all $n \ge 1$. -/
theorem balancingNumber_lt_balancingAlpha_pow_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    (balancingNumber n : ℝ) < balancingAlpha ^ n := by
  have hBn_pos : (0 : ℝ) < (balancingNumber n : ℝ) :=
    lt_of_lt_of_le (pow_pos balancingAlpha_pos _)
      (balancingAlpha_pow_sub_one_le_balancingNumber hn)
  have h1lt : 1 < 4 * Real.sqrt 2 := by
    have hsqrt : 1 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by positivity)]
      norm_num
    linarith
  have hβ : 0 < balancingBeta ^ n := pow_pos balancingBeta_pos n
  have hden : (4 * Real.sqrt 2) ≠ 0 := by positivity
  have hbinet : 4 * Real.sqrt 2 * (balancingNumber n : ℝ) =
      balancingAlpha ^ n - balancingBeta ^ n := by
    rw [cast_balancingNumber_eq_binet, mul_div_cancel₀ _ hden]
  calc
    (balancingNumber n : ℝ) < 4 * Real.sqrt 2 * (balancingNumber n : ℝ) :=
      lt_mul_of_one_lt_left hBn_pos h1lt
    _ = balancingAlpha ^ n - balancingBeta ^ n := hbinet
    _ < balancingAlpha ^ n := by linarith

/-- Strict exponential upper bound $B_n < \alpha^n$ for all $n > 1$. -/
theorem balancingNumber_lt_balancingAlpha_pow {n : ℕ} (hn : 1 < n) :
    (balancingNumber n : ℝ) < balancingAlpha ^ n :=
  balancingNumber_lt_balancingAlpha_pow_of_one_le (Nat.one_le_of_lt hn)

/-! ### Diophantine predicates and candidate solution sets -/

/-- Non-negative integer solution predicate for the ordered Diophantine equation
$B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ with $n_2 \le n_1$ and
$a_3 \le a_2 \le a_1$. -/
@[expose]
def IsBalancingThreePowTwoSol (n₁ n₂ a₁ a₂ a₃ : ℕ) : Prop :=
  n₂ ≤ n₁ ∧ a₃ ≤ a₂ ∧ a₂ ≤ a₁ ∧
    balancingNumber n₁ + balancingNumber n₂ = 2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃

/-- Definitional unfolding of `IsBalancingThreePowTwoSol`. -/
theorem isBalancingThreePowTwoSol_def (n₁ n₂ a₁ a₂ a₃ : ℕ) :
    IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃ =
      (n₂ ≤ n₁ ∧ a₃ ≤ a₂ ∧ a₂ ≤ a₁ ∧
        balancingNumber n₁ + balancingNumber n₂ = 2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃) :=
  rfl

@[scoped simp]
theorem isBalancingThreePowTwoSol_iff {n₁ n₂ a₁ a₂ a₃ : ℕ} :
    IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃ ↔
      n₂ ≤ n₁ ∧ a₃ ≤ a₂ ∧ a₂ ≤ a₁ ∧
        balancingNumber n₁ + balancingNumber n₂ = 2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃ :=
  Iff.rfl

/-- Decidability of `IsBalancingThreePowTwoSol`. -/
scoped instance instDecidableIsBalancingThreePowTwoSol (n₁ n₂ a₁ a₂ a₃ : ℕ) :
    Decidable (IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The $10$-element finite set of ordered non-negative integer solutions
$(n_1, n_2, a_1, a_2, a_3)$ to $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$. -/
@[expose]
def balancingThreePowTwoSolSet : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  {(2, 0, 1, 1, 1), (2, 0, 2, 0, 0), (2, 1, 2, 1, 0), (2, 2, 2, 2, 2), (2, 2, 3, 1, 1),
   (3, 0, 5, 1, 0), (3, 1, 4, 4, 2), (3, 1, 5, 1, 1), (3, 2, 5, 3, 0), (3, 3, 6, 2, 1)}

/-- Definitional unfolding of `balancingThreePowTwoSolSet`. -/
theorem balancingThreePowTwoSolSet_def :
    balancingThreePowTwoSolSet =
      {(2, 0, 1, 1, 1), (2, 0, 2, 0, 0), (2, 1, 2, 1, 0), (2, 2, 2, 2, 2), (2, 2, 3, 1, 1),
       (3, 0, 5, 1, 0), (3, 1, 4, 4, 2), (3, 1, 5, 1, 1), (3, 2, 5, 3, 0), (3, 3, 6, 2, 1)} :=
  rfl

@[scoped simp]
theorem mem_balancingThreePowTwoSolSet {t : ℕ × ℕ × ℕ × ℕ × ℕ} :
    t ∈ balancingThreePowTwoSolSet ↔
      t = (2, 0, 1, 1, 1) ∨ t = (2, 0, 2, 0, 0) ∨ t = (2, 1, 2, 1, 0) ∨
        t = (2, 2, 2, 2, 2) ∨ t = (2, 2, 3, 1, 1) ∨ t = (3, 0, 5, 1, 0) ∨
        t = (3, 1, 4, 4, 2) ∨ t = (3, 1, 5, 1, 1) ∨ t = (3, 2, 5, 3, 0) ∨
        t = (3, 3, 6, 2, 1) := by
  simp [balancingThreePowTwoSolSet_def]

/-- Non-negative integer solution predicate for the ordered Diophantine equation
$B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2}$ with $n_2 \le n_1$ and $a_2 \le a_1$. -/
@[expose]
def IsBalancingTwoPowTwoSol (n₁ n₂ a₁ a₂ : ℕ) : Prop :=
  n₂ ≤ n₁ ∧ a₂ ≤ a₁ ∧ balancingNumber n₁ + balancingNumber n₂ = 2 ^ a₁ + 2 ^ a₂

/-- Definitional unfolding of `IsBalancingTwoPowTwoSol`. -/
theorem isBalancingTwoPowTwoSol_def (n₁ n₂ a₁ a₂ : ℕ) :
    IsBalancingTwoPowTwoSol n₁ n₂ a₁ a₂ =
      (n₂ ≤ n₁ ∧ a₂ ≤ a₁ ∧ balancingNumber n₁ + balancingNumber n₂ = 2 ^ a₁ + 2 ^ a₂) :=
  rfl

@[scoped simp]
theorem isBalancingTwoPowTwoSol_iff {n₁ n₂ a₁ a₂ : ℕ} :
    IsBalancingTwoPowTwoSol n₁ n₂ a₁ a₂ ↔
      n₂ ≤ n₁ ∧ a₂ ≤ a₁ ∧ balancingNumber n₁ + balancingNumber n₂ = 2 ^ a₁ + 2 ^ a₂ :=
  Iff.rfl

/-- Decidability of `IsBalancingTwoPowTwoSol`. -/
scoped instance instDecidableIsBalancingTwoPowTwoSol (n₁ n₂ a₁ a₂ : ℕ) :
    Decidable (IsBalancingTwoPowTwoSol n₁ n₂ a₁ a₂) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The $4$-element finite set of ordered non-negative integer solutions $(n_1, n_2, a_1, a_2)$ to
$B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2}$. -/
@[expose]
def balancingTwoPowTwoSolSet : Finset (ℕ × ℕ × ℕ × ℕ) :=
  {(1, 1, 0, 0), (2, 0, 2, 1), (2, 2, 3, 2), (3, 1, 5, 2)}

/-- Definitional unfolding of `balancingTwoPowTwoSolSet`. -/
theorem balancingTwoPowTwoSolSet_def :
    balancingTwoPowTwoSolSet = {(1, 1, 0, 0), (2, 0, 2, 1), (2, 2, 3, 2), (3, 1, 5, 2)} :=
  rfl

@[scoped simp]
theorem mem_balancingTwoPowTwoSolSet {t : ℕ × ℕ × ℕ × ℕ} :
    t ∈ balancingTwoPowTwoSolSet ↔
      t = (1, 1, 0, 0) ∨ t = (2, 0, 2, 1) ∨ t = (2, 2, 3, 2) ∨ t = (3, 1, 5, 2) := by
  simp [balancingTwoPowTwoSolSet_def]

/-- Non-negative integer solution predicate for the ordered Diophantine equation
$B_{n_1} + B_{n_2} = 2^{a_1}$ with $n_2 \le n_1$. -/
@[expose]
def IsBalancingOnePowTwoSol (n₁ n₂ a₁ : ℕ) : Prop :=
  n₂ ≤ n₁ ∧ balancingNumber n₁ + balancingNumber n₂ = 2 ^ a₁

/-- Definitional unfolding of `IsBalancingOnePowTwoSol`. -/
theorem isBalancingOnePowTwoSol_def (n₁ n₂ a₁ : ℕ) :
    IsBalancingOnePowTwoSol n₁ n₂ a₁ =
      (n₂ ≤ n₁ ∧ balancingNumber n₁ + balancingNumber n₂ = 2 ^ a₁) :=
  rfl

@[scoped simp]
theorem isBalancingOnePowTwoSol_iff {n₁ n₂ a₁ : ℕ} :
    IsBalancingOnePowTwoSol n₁ n₂ a₁ ↔
      n₂ ≤ n₁ ∧ balancingNumber n₁ + balancingNumber n₂ = 2 ^ a₁ :=
  Iff.rfl

/-- Decidability of `IsBalancingOnePowTwoSol`. -/
scoped instance instDecidableIsBalancingOnePowTwoSol (n₁ n₂ a₁ : ℕ) :
    Decidable (IsBalancingOnePowTwoSol n₁ n₂ a₁) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The $2$-element finite set of ordered non-negative integer solutions $(n_1, n_2, a_1)$ to
$B_{n_1} + B_{n_2} = 2^{a_1}$. -/
@[expose]
def balancingOnePowTwoSolSet : Finset (ℕ × ℕ × ℕ) :=
  {(1, 0, 0), (1, 1, 1)}

/-- Definitional unfolding of `balancingOnePowTwoSolSet`. -/
theorem balancingOnePowTwoSolSet_def :
    balancingOnePowTwoSolSet = {(1, 0, 0), (1, 1, 1)} :=
  rfl

@[scoped simp]
theorem mem_balancingOnePowTwoSolSet {t : ℕ × ℕ × ℕ} :
    t ∈ balancingOnePowTwoSolSet ↔ t = (1, 0, 0) ∨ t = (1, 1, 1) := by
  simp [balancingOnePowTwoSolSet_def]

/-- Every tuple in `balancingThreePowTwoSolSet` satisfies `IsBalancingThreePowTwoSol`. -/
theorem isBalancingThreePowTwoSol_of_mem_solSet {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : (n₁, n₂, a₁, a₂, a₃) ∈ balancingThreePowTwoSolSet) :
    IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃ := by
  revert h
  rw [mem_balancingThreePowTwoSolSet]
  rintro (h | h | h | h | h | h | h | h | h | h) <;>
    simp only [Prod.mk.injEq] at h <;>
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
    decide

/-! ### Logarithmic exponent bounds and Section 3.1 exponent counterexample -/

/-- Every solution to $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ with $n_2 \le n_1$ has
$2 \le n_1$. -/
theorem IsBalancingThreePowTwoSol.two_le_first {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) : 2 ≤ n₁ := by
  rcases h with ⟨hn, _, _, heq⟩
  by_contra hlt
  have hn1_le : balancingNumber n₁ ≤ 1 := by
    have h1 : n₁ ≤ 1 := by omega
    simpa using balancingNumber_strictMono.monotone h1
  have hn2_le : balancingNumber n₂ ≤ 1 := by
    have h2 : n₂ ≤ 1 := by omega
    simpa using balancingNumber_strictMono.monotone h2
  have hp1 : 1 ≤ 2 ^ a₁ := Nat.one_le_two_pow
  have hp2 : 1 ≤ 2 ^ a₂ := Nat.one_le_two_pow
  have hp3 : 1 ≤ 2 ^ a₃ := Nat.one_le_two_pow
  omega

/-- **Upper bound on $n_1$ in terms of $a_1$.** Every solution $(n_1, n_2, a_1, a_2, a_3)$ of
$B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ satisfies
$(n_1 - 1) < \frac{\log 3}{\log \alpha} + a_1 \frac{\log 2}{\log \alpha}$. -/
theorem IsBalancingThreePowTwoSol.sub_one_lt_div_log_balancingAlpha {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) :
    ((n₁ : ℝ) - 1) <
      Real.log 3 / Real.log balancingAlpha +
        (a₁ : ℝ) * (Real.log 2 / Real.log balancingAlpha) := by
  have hn1 : 2 ≤ n₁ := h.two_le_first
  rcases h with ⟨_, ha32, ha21, heq⟩
  have ha2_pow : 2 ^ a₂ ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by decide) ha21
  have ha3_pow : 2 ^ a₃ ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by decide) (ha32.trans ha21)
  have hsum_le : balancingNumber n₁ ≤ 3 * 2 ^ a₁ := by omega
  have hpow_lt : balancingAlpha ^ (n₁ - 1) < 3 * (2 : ℝ) ^ a₁ := by
    calc
      balancingAlpha ^ (n₁ - 1) < (balancingNumber n₁ : ℝ) :=
        balancingAlpha_pow_sub_one_lt_balancingNumber (by omega)
      _ ≤ ((3 * 2 ^ a₁ : ℕ) : ℝ) := by exact_mod_cast hsum_le
      _ = 3 * (2 : ℝ) ^ a₁ := by push_cast; rfl
  have hlog := Real.log_lt_log (pow_pos balancingAlpha_pos _) hpow_lt
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have hcast_sub : ((n₁ - 1 : ℕ) : ℝ) = (n₁ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast_sub] at hlog
  have hlogα : 0 < Real.log balancingAlpha := log_balancingAlpha_pos
  have hdiv : ((n₁ : ℝ) - 1) < (Real.log 3 + (a₁ : ℝ) * Real.log 2) /
      Real.log balancingAlpha := (lt_div_iff₀ hlogα).mpr hlog
  calc
    ((n₁ : ℝ) - 1) < (Real.log 3 + (a₁ : ℝ) * Real.log 2) / Real.log balancingAlpha := hdiv
    _ = Real.log 3 / Real.log balancingAlpha +
          (a₁ : ℝ) * (Real.log 2 / Real.log balancingAlpha) := by ring

/-- **Lower bound on $n_1$ in terms of $a_1$.** Every solution $(n_1, n_2, a_1, a_2, a_3)$ of
$B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ satisfies
$n_1 > (a_1 - 1) \frac{\log 2}{\log \alpha}$. -/
theorem IsBalancingThreePowTwoSol.gt_sub_one_mul_div_log_balancingAlpha {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) :
    (n₁ : ℝ) > ((a₁ : ℝ) - 1) * (Real.log 2 / Real.log balancingAlpha) := by
  have hn1 : 2 ≤ n₁ := h.two_le_first
  rcases h with ⟨hn21, _, _, heq⟩
  have hBn2 : balancingNumber n₂ ≤ balancingNumber n₁ :=
    balancingNumber_strictMono.monotone hn21
  have hp2 : 1 ≤ 2 ^ a₂ := Nat.one_le_two_pow
  have hp3 : 1 ≤ 2 ^ a₃ := Nat.one_le_two_pow
  have hpow_lt_nat : 2 ^ a₁ < 2 * balancingNumber n₁ := by omega
  have hpow_lt : (2 : ℝ) ^ a₁ < 2 * balancingAlpha ^ n₁ := by
    calc
      (2 : ℝ) ^ a₁ = ((2 ^ a₁ : ℕ) : ℝ) := by push_cast; rfl
      _ < ((2 * balancingNumber n₁ : ℕ) : ℝ) := by exact_mod_cast hpow_lt_nat
      _ = 2 * (balancingNumber n₁ : ℝ) := by push_cast; rfl
      _ < 2 * balancingAlpha ^ n₁ := by
        gcongr
        exact balancingNumber_lt_balancingAlpha_pow (by omega)
  have hlog := Real.log_lt_log (by positivity) hpow_lt
  rw [Real.log_pow, Real.log_mul (by positivity) (pow_pos balancingAlpha_pos n₁).ne',
    Real.log_pow] at hlog
  have hsub : ((a₁ : ℝ) - 1) * Real.log 2 < (n₁ : ℝ) * Real.log balancingAlpha := by
    linarith
  have hlogα : 0 < Real.log balancingAlpha := log_balancingAlpha_pos
  have hdiv : ((a₁ : ℝ) - 1) * Real.log 2 / Real.log balancingAlpha < (n₁ : ℝ) :=
    (div_lt_iff₀ hlogα).mpr hsub
  calc
    ((a₁ : ℝ) - 1) * (Real.log 2 / Real.log balancingAlpha)
      = ((a₁ : ℝ) - 1) * Real.log 2 / Real.log balancingAlpha := by ring
    _ < (n₁ : ℝ) := hdiv

/-- **Combined logarithmic bounds on $n_1$ and $a_1$.** For every solution of
$B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$, both
$(n_1 - 1) < \frac{\log 3}{\log \alpha} + a_1 \frac{\log 2}{\log \alpha}$ and
$n_1 > (a_1 - 1) \frac{\log 2}{\log \alpha}$ hold. -/
theorem IsBalancingThreePowTwoSol.exponent_bounds {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) :
    ((n₁ : ℝ) - 1) <
        Real.log 3 / Real.log balancingAlpha +
          (a₁ : ℝ) * (Real.log 2 / Real.log balancingAlpha) ∧
      (n₁ : ℝ) > ((a₁ : ℝ) - 1) * (Real.log 2 / Real.log balancingAlpha) :=
  ⟨h.sub_one_lt_div_log_balancingAlpha, h.gt_sub_one_mul_div_log_balancingAlpha⟩

private theorem three_mul_two_pow_lt_balancingNumber {n : ℕ} (hn : 3 ≤ n) :
    3 * 2 ^ n < balancingNumber n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  induction k with
  | zero => decide
  | succ m ih =>
    have hrec := balancingNumber_add_two_add (m + 2)
    rw [show m + 2 + 2 = m + 1 + 3 by omega, show m + 2 + 1 = m + 3 by omega] at hrec
    have hlt := balancingNumber_strictMono (show m + 2 < m + 3 by omega)
    have hpow : 3 * 2 ^ (m + 1 + 3) = 2 * (3 * 2 ^ (m + 3)) := by
      rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ]
      ring
    rw [hpow]
    omega

/-- **Reverse exponent ordering for $n_1 \ge 3$.** Every solution $(n_1, n_2, a_1, a_2, a_3)$ of
$B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ with $n_1 \ge 3$ satisfies $n_1 < a_1$ (refuting
the intermediate claim $a_1 < n_1$ in Section 3.1 of `arXiv:2212.06372v2`). -/
theorem IsBalancingThreePowTwoSol.first_lt_first_exp_of_three_le {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 3 ≤ n₁) : n₁ < a₁ := by
  rcases h with ⟨_, ha32, ha21, heq⟩
  have ha2_pow : 2 ^ a₂ ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by decide) ha21
  have ha3_pow : 2 ^ a₃ ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by decide) (ha32.trans ha21)
  have hB : 3 * 2 ^ n₁ < balancingNumber n₁ := three_mul_two_pow_lt_balancingNumber hn₁
  have hpow : 2 ^ n₁ < 2 ^ a₁ := by omega
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow

/-- **Counterexample to the Section 3.1 exponent inequality $a_1 < n_1$ (`arXiv:2212.06372v2`,
lines 276 and 555).** Witnessed constructively by the solution $(3, 0, 5, 1, 0)$, where
$B_3 + B_0 = 35 = 2^5 + 2^1 + 2^0$ has $n_1 = 3 \ge 3$ and $a_1 = 5 > 3$. -/
theorem not_forall_first_exp_lt_first :
    ¬ ∀ n₁ n₂ a₁ a₂ a₃ : ℕ,
      IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃ → 3 ≤ n₁ → a₁ < n₁ := by
  intro h
  have hsol : IsBalancingThreePowTwoSol 3 0 5 1 0 := by decide
  have hlt := h 3 0 5 1 0 hsol (by decide)
  omega

/-! ### Pell / Lucas factorizations and 2-adic valuation bound -/

private theorem odd_lucasBalancingNumber (k : ℕ) : Odd (lucasBalancingNumber k) := by
  rw [Nat.odd_iff]
  have h := eight_mul_balancingNumber_sq_add_one k
  rcases Nat.mod_two_eq_zero_or_one (lucasBalancingNumber k) with h0 | h1
  · have hsq : lucasBalancingNumber k ^ 2 % 2 = 0 := by
      rw [sq, Nat.mul_mod, h0]
    omega
  · exact h1

private theorem odd_lucasCobalancingNumber (k : ℕ) : Odd (lucasCobalancingNumber k) := by
  rw [Nat.odd_iff]
  have h := eight_mul_cobalancingNumber_sq_add k
  rcases Nat.mod_two_eq_zero_or_one (lucasCobalancingNumber k) with h0 | h1
  · have hsq : lucasCobalancingNumber k ^ 2 % 2 = 0 := by
      rw [sq, Nat.mul_mod, h0]
    omega
  · exact h1

private theorem balancingNumber_add_sub_eq {s k : ℕ} (hks : k ≤ s) :
    balancingNumber (s + k) + balancingNumber (s - k) =
      2 * balancingNumber s * lucasBalancingNumber k := by
  have hden : (4 * Real.sqrt 2) ≠ 0 := by positivity
  suffices ((balancingNumber (s + k) + balancingNumber (s - k) : ℕ) : ℝ) =
      ((2 * balancingNumber s * lucasBalancingNumber k : ℕ) : ℝ) from
    Nat.cast_injective this
  push_cast
  rw [balancingNumber_binet (s + k), balancingNumber_binet (s - k),
    balancingNumber_binet s, lucasBalancingNumber_binet k]
  set δ : ℝ := 1 + Real.sqrt 2
  set ε : ℝ := 1 - Real.sqrt 2
  have hδε : δ * ε = -1 := by
    simp only [δ, ε]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    linear_combination -hsq
  have hδε_sq : (δ * ε) ^ (2 * k) = 1 := by
    rw [hδε, pow_mul]
    norm_num
  set d := s - k
  have hs : s = d + k := by omega
  have hsk : s + k = d + 2 * k := by omega
  have hnum : (δ ^ (2 * (s + k)) - ε ^ (2 * (s + k))) +
      (δ ^ (2 * d) - ε ^ (2 * d)) =
      (δ ^ (2 * s) - ε ^ (2 * s)) * (δ ^ (2 * k) + ε ^ (2 * k)) := by
    rw [hsk, hs, show 2 * (d + 2 * k) = 2 * d + (2 * k + 2 * k) by ring,
      show 2 * (d + k) = 2 * d + 2 * k by ring]
    calc
      (δ ^ (2 * d + (2 * k + 2 * k)) - ε ^ (2 * d + (2 * k + 2 * k))) +
          (δ ^ (2 * d) - ε ^ (2 * d))
        = δ ^ (2 * d) * δ ^ (2 * k + 2 * k) - ε ^ (2 * d) * ε ^ (2 * k + 2 * k) +
            δ ^ (2 * d) * (δ * ε) ^ (2 * k) - ε ^ (2 * d) * (δ * ε) ^ (2 * k) := by
          rw [hδε_sq, pow_add, pow_add]
          ring
      _ = (δ ^ (2 * d + 2 * k) - ε ^ (2 * d + 2 * k)) * (δ ^ (2 * k) + ε ^ (2 * k)) := by
          rw [mul_pow, pow_add, pow_add, pow_add, pow_add]
          ring
  field_simp [hden]
  linarith [hnum]

private theorem balancingNumber_two_mul_eq (m : ℕ) :
    balancingNumber (2 * m) =
      2 * balancingNumber m * lucasBalancingNumber m := by
  have h := balancingNumber_add_sub_eq (le_refl m)
  simpa [two_mul] using h

private theorem balancingNumber_add_eq_of_odd {n₁ n₂ : ℕ}
    (hn : n₂ ≤ n₁) (hodd : Odd (n₁ - n₂)) :
    balancingNumber n₁ + balancingNumber n₂ =
      lucasCobalancingNumber (n₂ + (n₁ - n₂) / 2 + 1) * pellNumber (n₁ - n₂) := by
  rcases hodd with ⟨k, hk⟩
  have hdiv : (n₁ - n₂) / 2 = k := by omega
  rw [hdiv]
  have hden : (4 * Real.sqrt 2) ≠ 0 := by positivity
  have hden2 : (2 * Real.sqrt 2) ≠ 0 := by positivity
  suffices ((balancingNumber n₁ + balancingNumber n₂ : ℕ) : ℝ) =
      ((lucasCobalancingNumber (n₂ + k + 1) * pellNumber (n₁ - n₂) : ℕ) : ℝ) from
    Nat.cast_injective this
  push_cast
  rw [balancingNumber_binet n₁, balancingNumber_binet n₂,
    lucasCobalancingNumber_binet (by omega), pellNumber_binet (n₁ - n₂)]
  set δ : ℝ := 1 + Real.sqrt 2
  set ε : ℝ := 1 - Real.sqrt 2
  have hδε : δ * ε = -1 := by
    simp only [δ, ε]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    linear_combination -hsq
  have hprod_odd : (δ * ε) ^ (2 * k + 1) = -1 := by
    rw [hδε, pow_add, pow_mul]
    norm_num
  have hidx1 : 2 * (n₂ + k + 1) - 1 = 2 * n₂ + (2 * k + 1) := by omega
  have hn1 : n₁ = n₂ + (2 * k + 1) := by omega
  have hnum : (δ ^ (2 * (n₂ + k + 1) - 1) + ε ^ (2 * (n₂ + k + 1) - 1)) *
      (δ ^ (n₁ - n₂) - ε ^ (n₁ - n₂)) =
      (δ ^ (2 * n₁) - ε ^ (2 * n₁)) + (δ ^ (2 * n₂) - ε ^ (2 * n₂)) := by
    rw [hidx1, hk, hn1,
      show 2 * (n₂ + (2 * k + 1)) = 2 * n₂ + (2 * k + 1) + (2 * k + 1) by omega]
    calc
      (δ ^ (2 * n₂ + (2 * k + 1)) + ε ^ (2 * n₂ + (2 * k + 1))) *
          (δ ^ (2 * k + 1) - ε ^ (2 * k + 1))
        = δ ^ (2 * n₂ + (2 * k + 1) + (2 * k + 1)) -
            δ ^ (2 * n₂) * (δ * ε) ^ (2 * k + 1) +
            ε ^ (2 * n₂) * (δ * ε) ^ (2 * k + 1) -
            ε ^ (2 * n₂ + (2 * k + 1) + (2 * k + 1)) := by
          rw [mul_pow, pow_add, pow_add, pow_add, pow_add]
          ring
      _ = (δ ^ (2 * n₂ + (2 * k + 1) + (2 * k + 1)) -
            ε ^ (2 * n₂ + (2 * k + 1) + (2 * k + 1))) +
            (δ ^ (2 * n₂) - ε ^ (2 * n₂)) := by
          rw [hprod_odd]
          ring
  field_simp [hden, hden2]
  linarith [hnum]

/-- The parity of `balancingNumber m` agrees with the parity of its index $m$. -/
theorem balancingNumber_mod_two (m : ℕ) : balancingNumber m % 2 = m % 2 := by
  induction m using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more d ih0 _ =>
    have hlt : balancingNumber d < balancingNumber (d + 1) :=
      balancingNumber_strictMono (Nat.lt_succ_self d)
    rw [balancingNumber_add_two]
    omega

/-- **2-adic divisibility for balancing numbers.** For every $s \ge 1$ and $e \in \mathbb{N}$, if
$2^e \mid B_s$, then $2^e \mid s$. -/
theorem two_pow_dvd_of_two_pow_dvd_balancingNumber {s e : ℕ} (hs : 1 ≤ s)
    (hdvd : 2 ^ e ∣ balancingNumber s) : 2 ^ e ∣ s := by
  induction s using Nat.strong_induction_on generalizing e with
  | ind s ih =>
    cases e with
    | zero => simp
    | succ e' =>
      have hdvd2 : 2 ∣ balancingNumber s := dvd_trans ⟨2 ^ e', by ring⟩ hdvd
      have hs_even : s % 2 = 0 := by
        rw [← balancingNumber_mod_two]
        exact Nat.mod_eq_zero_of_dvd hdvd2
      obtain ⟨m, rfl⟩ : 2 ∣ s := Nat.dvd_of_mod_eq_zero hs_even
      have hm_pos : 1 ≤ m := by omega
      have hm_lt : m < 2 * m := by omega
      rw [balancingNumber_two_mul_eq m, mul_assoc, pow_succ'] at hdvd
      have hdvd' : 2 ^ e' ∣ balancingNumber m * lucasBalancingNumber m :=
        (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
      have hcop : Nat.Coprime (2 ^ e') (lucasBalancingNumber m) :=
        (Nat.coprime_two_left.mpr (odd_lucasBalancingNumber m)).pow_left e'
      have hdvd_Bm : 2 ^ e' ∣ balancingNumber m := hcop.dvd_of_dvd_mul_right hdvd'
      have hdvd_m : 2 ^ e' ∣ m := ih m hm_lt hm_pos hdvd_Bm
      rw [pow_succ']
      exact mul_dvd_mul_left 2 hdvd_m

/-- **Universal 2-adic bound on the smallest exponent $a_3$.** Every solution
$(n_1, n_2, a_1, a_2, a_3)$ to $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ satisfies
$2^{a_3} \le 2 n_1$. -/
theorem IsBalancingThreePowTwoSol.two_pow_third_le_two_mul {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) :
    2 ^ a₃ ≤ 2 * n₁ := by
  have hn1 : 2 ≤ n₁ := h.two_le_first
  rcases h with ⟨hn21, ha32, ha21, heq⟩
  have hdvd_rhs : 2 ^ a₃ ∣ balancingNumber n₁ + balancingNumber n₂ := by
    rw [heq]
    have ha31 : a₃ ≤ a₁ := ha32.trans ha21
    exact dvd_add (dvd_add (pow_dvd_pow 2 ha31) (pow_dvd_pow 2 ha32)) (dvd_refl _)
  rcases Nat.even_or_odd (n₁ - n₂) with heven | hodd
  · rcases heven with ⟨k, hk⟩
    set s := n₂ + k
    have hs_pos : 1 ≤ s := by omega
    have hs_le : s ≤ n₁ := by omega
    have hn1_eq : n₁ = s + k := by omega
    have hn2_eq : n₂ = s - k := by omega
    have hks : k ≤ s := by omega
    rw [hn1_eq, hn2_eq, balancingNumber_add_sub_eq hks] at hdvd_rhs
    have hcop : Nat.Coprime (2 ^ a₃) (lucasBalancingNumber k) :=
      (Nat.coprime_two_left.mpr (odd_lucasBalancingNumber k)).pow_left a₃
    have hdvd_two_Bs : 2 ^ a₃ ∣ 2 * balancingNumber s :=
      hcop.dvd_of_dvd_mul_right hdvd_rhs
    cases a₃ with
    | zero => omega
    | succ e =>
      rw [pow_succ'] at hdvd_two_Bs
      have hdvd_Bs : 2 ^ e ∣ balancingNumber s :=
        (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd_two_Bs
      have hdvd_s : 2 ^ e ∣ s := two_pow_dvd_of_two_pow_dvd_balancingNumber hs_pos hdvd_Bs
      have hpow_le_s : 2 ^ e ≤ s := Nat.le_of_dvd (by omega) hdvd_s
      rw [pow_succ']
      omega
  · have hodd_pell : Odd (pellNumber (n₁ - n₂)) := by
      rcases hodd with ⟨k, hk⟩
      rw [hk]
      exact odd_pellNumber_two_mul_add_one k
    have hsum_odd : Odd (balancingNumber n₁ + balancingNumber n₂) := by
      rw [balancingNumber_add_eq_of_odd hn21 hodd]
      exact (odd_lucasCobalancingNumber _).mul hodd_pell
    cases a₃ with
    | zero => omega
    | succ e =>
      have hdvd2 : 2 ∣ balancingNumber n₁ + balancingNumber n₂ :=
        dvd_trans ⟨2 ^ e, by ring⟩ hdvd_rhs
      rcases hsum_odd with ⟨m, hm⟩
      omega

/-! ### Small-range classification for $n_1 \le 15$ -/

private def popBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n =>
    if Nat.ble (2 ^ k) n then 1 + popBound k (n - 2 ^ k)
    else popBound k n

private theorem popBound_succ (k n : ℕ) :
    popBound (k + 1) n =
      if 2 ^ k ≤ n then 1 + popBound k (n - 2 ^ k) else popBound k n := by
  by_cases h : 2 ^ k ≤ n
  · have hb : Nat.ble (2 ^ k) n = true := Nat.ble_eq.mpr h
    simp [popBound, hb, h]
  · have hb : Nat.ble (2 ^ k) n = false :=
      Bool.eq_false_iff.mpr fun ht ↦ h (Nat.ble_eq.mp ht)
    simp [popBound, hb, h]

private theorem popBound_zero_right (k : ℕ) : popBound k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hnot : ¬(2 ^ k ≤ 0) := not_le_of_gt Nat.one_le_two_pow
    simp [popBound_succ, hnot, ih]

private theorem popBound_two_pow {K a : ℕ} (ha : a < K) : popBound K (2 ^ a) = 1 := by
  induction K with
  | zero => omega
  | succ k ih =>
    rw [popBound_succ]
    rcases (by omega : a = k ∨ a < k) with rfl | hlt
    · simp [popBound_zero_right]
    · have hpow : 2 ^ a < 2 ^ k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hlt
      have hnot : ¬(2 ^ k ≤ 2 ^ a) := not_le_of_gt hpow
      simp [hnot, ih hlt]

private theorem popBound_two_pow_add_le_two {K a₁ a₂ : ℕ} (ha21 : a₂ ≤ a₁)
    (hsum : 2 ^ a₁ + 2 ^ a₂ < 2 ^ K) :
    popBound K (2 ^ a₁ + 2 ^ a₂) ≤ 2 := by
  induction K with
  | zero => simp [popBound]
  | succ k ih =>
    rcases eq_or_lt_of_le ha21 with rfl | hlt21
    · have h2 : 2 ^ a₂ + 2 ^ a₂ = 2 ^ (a₂ + 1) := by ring
      rw [h2] at hsum ⊢
      have ha_lt : a₂ + 1 < k + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hsum
      rw [popBound_two_pow ha_lt]
      decide
    · have hp2_pos : 1 ≤ 2 ^ a₂ := Nat.one_le_two_pow
      have ha1_lt : a₁ < k + 1 :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega : 2 ^ a₁ < 2 ^ (k + 1))
      rw [popBound_succ]
      rcases (by omega : a₁ = k ∨ a₁ < k) with rfl | hlt1k
      · have hle : 2 ^ a₁ ≤ 2 ^ a₁ + 2 ^ a₂ := Nat.le_add_right _ _
        simp only [hle, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [popBound_two_pow hlt21]
      · have hp21 : 2 ^ a₂ < 2 ^ a₁ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hlt21
        have hp1k : 2 ^ (a₁ + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        have hlt_pow : 2 ^ a₁ + 2 ^ a₂ < 2 ^ k := by
          rw [pow_succ'] at hp1k
          omega
        have hnot : ¬(2 ^ k ≤ 2 ^ a₁ + 2 ^ a₂) := not_le_of_gt hlt_pow
        simp only [hnot, ↓reduceIte]
        exact ih hlt_pow

private theorem popBound_three_pow_two_le_three {K a₁ a₂ a₃ : ℕ}
    (ha32 : a₃ ≤ a₂) (ha21 : a₂ ≤ a₁) (hsum : 2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃ < 2 ^ K) :
    popBound K (2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃) ≤ 3 := by
  induction K with
  | zero => simp [popBound]
  | succ k ih =>
    rcases eq_or_lt_of_le ha21 with rfl | hlt21
    · have h2 : 2 ^ a₂ + 2 ^ a₂ + 2 ^ a₃ = 2 ^ (a₂ + 1) + 2 ^ a₃ := by ring
      rw [h2] at hsum ⊢
      exact le_trans (popBound_two_pow_add_le_two (by omega) hsum) (by decide)
    · rcases eq_or_lt_of_le ha32 with rfl | hlt32
      · have h2 : 2 ^ a₁ + 2 ^ a₃ + 2 ^ a₃ = 2 ^ a₁ + 2 ^ (a₃ + 1) := by ring
        rw [h2] at hsum ⊢
        exact le_trans (popBound_two_pow_add_le_two (by omega) hsum) (by decide)
      · have hp2_pos : 1 ≤ 2 ^ a₂ := Nat.one_le_two_pow
        have hp3_pos : 1 ≤ 2 ^ a₃ := Nat.one_le_two_pow
        have ha1_lt : a₁ < k + 1 :=
          (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega : 2 ^ a₁ < 2 ^ (k + 1))
        have hp32 : 2 ^ a₃ < 2 ^ a₂ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hlt32
        have hp21 : 2 ^ (a₂ + 1) ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by decide) (by omega)
        have htail : 2 ^ a₂ + 2 ^ a₃ < 2 ^ a₁ := by
          rw [pow_succ'] at hp21
          omega
        rw [popBound_succ]
        rcases (by omega : a₁ = k ∨ a₁ < k) with rfl | hlt1k
        · have hle : 2 ^ a₁ ≤ 2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃ := by
            rw [add_assoc]
            exact Nat.le_add_right _ _
          have hsub : 2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃ - 2 ^ a₁ = 2 ^ a₂ + 2 ^ a₃ := by
            rw [add_assoc]
            exact Nat.add_sub_cancel_left _ _
          simp only [hle, ↓reduceIte, hsub]
          have h2 : popBound a₁ (2 ^ a₂ + 2 ^ a₃) ≤ 2 :=
            popBound_two_pow_add_le_two ha32 htail
          omega
        · have hp1k : 2 ^ (a₁ + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          have hlt_pow : 2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃ < 2 ^ k := by
            rw [pow_succ'] at hp1k
            omega
          have hnot : ¬(2 ^ k ≤ 2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃) := not_le_of_gt hlt_pow
          simp only [hnot, ↓reduceIte]
          exact ih hlt_pow

private def balancingPairsZeroToFifteen : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (2, 6), (3, 35), (4, 204), (5, 1189), (6, 6930), (7, 40391),
   (8, 235416), (9, 1372105), (10, 7997214), (11, 46611179), (12, 271669860),
   (13, 1583407981), (14, 9228778026), (15, 53789260175)]

private def balancingPairsFourToFifteen : List (ℕ × ℕ) :=
  [(4, 204), (5, 1189), (6, 6930), (7, 40391), (8, 235416), (9, 1372105),
   (10, 7997214), (11, 46611179), (12, 271669860), (13, 1583407981),
   (14, 9228778026), (15, 53789260175)]

private theorem mem_balancingPairsZeroToFifteen {n : ℕ} (hn : n ≤ 15) :
    (n, balancingNumber n) ∈ balancingPairsZeroToFifteen := by
  have b2 : balancingNumber 2 = 6 := rfl
  have b3 : balancingNumber 3 = 35 := rfl
  have b4 : balancingNumber 4 = 204 := by rw [balancingNumber_add_two 2, b3, b2]
  have b5 : balancingNumber 5 = 1189 := by rw [balancingNumber_add_two 3, b4, b3]
  have b6 : balancingNumber 6 = 6930 := by rw [balancingNumber_add_two 4, b5, b4]
  have b7 : balancingNumber 7 = 40391 := by rw [balancingNumber_add_two 5, b6, b5]
  have b8 : balancingNumber 8 = 235416 := by rw [balancingNumber_add_two 6, b7, b6]
  have b9 : balancingNumber 9 = 1372105 := by rw [balancingNumber_add_two 7, b8, b7]
  have b10 : balancingNumber 10 = 7997214 := by rw [balancingNumber_add_two 8, b9, b8]
  have b11 : balancingNumber 11 = 46611179 := by rw [balancingNumber_add_two 9, b10, b9]
  have b12 : balancingNumber 12 = 271669860 := by
    rw [balancingNumber_add_two 10, b11, b10]
  have b13 : balancingNumber 13 = 1583407981 := by
    rw [balancingNumber_add_two 11, b12, b11]
  have b14 : balancingNumber 14 = 9228778026 := by
    rw [balancingNumber_add_two 12, b13, b12]
  have b15 : balancingNumber 15 = 53789260175 := by
    rw [balancingNumber_add_two 13, b14, b13]
  rcases (by omega :
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
        n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [balancingPairsZeroToFifteen]

private theorem mem_balancingPairsFourToFifteen {n : ℕ} (h4 : 4 ≤ n) (hn : n ≤ 15) :
    (n, balancingNumber n) ∈ balancingPairsFourToFifteen := by
  have hmem := mem_balancingPairsZeroToFifteen hn
  simp only [balancingPairsZeroToFifteen, balancingPairsFourToFifteen, List.mem_cons,
    Prod.mk.injEq] at hmem ⊢
  rcases hmem with h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · exact h

private theorem four_le_popBound_of_pairs :
    ∀ p ∈ balancingPairsFourToFifteen, ∀ q ∈ balancingPairsZeroToFifteen,
      q.1 ≤ p.1 → 4 ≤ popBound 38 (p.2 + q.2) ∧ p.2 + q.2 < 2 ^ 38 := by
  decide

private theorem candsTwo_sol_mem_list :
    ∀ n₂ ∈ List.range 3, ∀ a₁ ∈ List.range 4,
      ∀ a₂ ∈ List.range (a₁ + 1), ∀ a₃ ∈ List.range (a₂ + 1),
        IsBalancingThreePowTwoSol 2 n₂ a₁ a₂ a₃ →
          (2, n₂, a₁, a₂, a₃) ∈
            [(2, 0, 1, 1, 1), (2, 0, 2, 0, 0), (2, 1, 2, 1, 0),
             (2, 2, 2, 2, 2), (2, 2, 3, 1, 1)] := by
  decide

private theorem candsThree_sol_mem_list :
    ∀ n₂ ∈ List.range 4, ∀ a₁ ∈ List.range' 4 3,
      ∀ a₂ ∈ List.range (a₁ + 1), ∀ a₃ ∈ List.range (min a₂ 2 + 1),
        IsBalancingThreePowTwoSol 3 n₂ a₁ a₂ a₃ →
          (3, n₂, a₁, a₂, a₃) ∈
            [(3, 0, 5, 1, 0), (3, 1, 4, 4, 2), (3, 1, 5, 1, 1),
             (3, 2, 5, 3, 0), (3, 3, 6, 2, 1)] := by
  decide

/-- **Small-range classification ($n_1 \le 15$) for three powers of $2$.** Under $n_1 \le 15$, the
tuple $(n_1, n_2, a_1, a_2, a_3)$ satisfies `IsBalancingThreePowTwoSol` if and only if it belongs
to `balancingThreePowTwoSolSet`. -/
theorem isBalancingThreePowTwoSol_iff_of_le_fifteen {n₁ n₂ a₁ a₂ a₃ : ℕ} (hn₁ : n₁ ≤ 15) :
    IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃ ↔
      (n₁, n₂, a₁, a₂, a₃) ∈ balancingThreePowTwoSolSet := by
  refine ⟨fun h ↦ ?_, isBalancingThreePowTwoSol_of_mem_solSet⟩
  have hge2 : 2 ≤ n₁ := h.two_le_first
  by_cases hge4 : 4 ≤ n₁
  · have hp := mem_balancingPairsFourToFifteen hge4 hn₁
    have hq := mem_balancingPairsZeroToFifteen (h.1.trans hn₁)
    obtain ⟨h4, hlt38⟩ :=
      four_le_popBound_of_pairs
        (n₁, balancingNumber n₁) hp (n₂, balancingNumber n₂) hq h.1
    dsimp only at h4 hlt38
    rw [h.2.2.2] at h4 hlt38
    have h3 := popBound_three_pow_two_le_three h.2.1 h.2.2.1 hlt38
    omega
  · have ha3_pow : 2 ^ a₃ ≤ 2 * n₁ := h.two_pow_third_le_two_mul
    rcases (by omega : n₁ = 2 ∨ n₁ = 3) with rfl | rfl
    · rcases h with ⟨hn2, ha32, ha21, heq⟩
      have hBn2 : balancingNumber n₂ ≤ 6 := by
        simpa using balancingNumber_strictMono.monotone hn2
      have ha1_lt : 2 ^ a₁ < 2 ^ 4 := by
        have hp2 : 1 ≤ 2 ^ a₂ := Nat.one_le_two_pow
        have hp3 : 1 ≤ 2 ^ a₃ := Nat.one_le_two_pow
        have hB2 : balancingNumber 2 = 6 := rfl
        omega
      have ha1_le : a₁ < 4 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ha1_lt
      have hlist := candsTwo_sol_mem_list
        n₂ (List.mem_range.mpr (by omega))
        a₁ (List.mem_range.mpr ha1_le)
        a₂ (List.mem_range.mpr (by omega))
        a₃ (List.mem_range.mpr (by omega))
        ⟨hn2, ha32, ha21, heq⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlist
      rw [mem_balancingThreePowTwoSolSet]
      tauto
    · rcases h with ⟨hn2, ha32, ha21, heq⟩
      have hBn2 : balancingNumber n₂ ≤ 35 := by
        simpa [balancingNumber_three] using balancingNumber_strictMono.monotone hn2
      have ha1_lt : 2 ^ a₁ < 2 ^ 7 := by
        have hp2 : 1 ≤ 2 ^ a₂ := Nat.one_le_two_pow
        have hp3 : 1 ≤ 2 ^ a₃ := Nat.one_le_two_pow
        have hB3 : balancingNumber 3 = 35 := rfl
        omega
      have ha1_le : a₁ ≤ 6 := by
        have hlt7 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ha1_lt
        omega
      have ha1_ge : 4 ≤ a₁ := by
        have ha2_pow : 2 ^ a₂ ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by decide) ha21
        have ha3_pow' : 2 ^ a₃ ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by decide) (ha32.trans ha21)
        have hB3 : balancingNumber 3 = 35 := rfl
        have hgt : 2 ^ 3 < 2 ^ a₁ := by omega
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hgt
      have ha3_lt : 2 ^ a₃ < 2 ^ 3 := by omega
      have ha3_le : a₃ ≤ 2 := by
        have hlt3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ha3_lt
        omega
      have hlist := candsThree_sol_mem_list
        n₂ (List.mem_range.mpr (by omega))
        a₁ (List.mem_range'.mpr ⟨a₁ - 4, by omega, by omega⟩)
        a₂ (List.mem_range.mpr (by omega))
        a₃ (List.mem_range.mpr (by omega))
        ⟨hn2, ha32, ha21, heq⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlist
      rw [mem_balancingThreePowTwoSolSet]
      tauto

/-- Every solution of `IsBalancingTwoPowTwoSol` either equals `(1, 1, 0, 0)` or lifts to a
solution of `IsBalancingThreePowTwoSol` by splitting $2^{a_1} = 2^{a_1 - 1} + 2^{a_1 - 1}$. -/
theorem IsBalancingTwoPowTwoSol.eq_one_or_threePowTwoSol {n₁ n₂ a₁ a₂ : ℕ}
    (h : IsBalancingTwoPowTwoSol n₁ n₂ a₁ a₂) :
    (n₁, n₂, a₁, a₂) = (1, 1, 0, 0) ∨
      (1 ≤ a₁ ∧ a₂ < a₁ ∧ IsBalancingThreePowTwoSol n₁ n₂ (a₁ - 1) (a₁ - 1) a₂) ∨
      (1 ≤ a₁ ∧ a₂ = a₁ ∧ IsBalancingThreePowTwoSol n₁ n₂ a₁ (a₁ - 1) (a₁ - 1)) := by
  rcases h with ⟨hn21, ha21, heq⟩
  cases a₁ with
  | zero =>
    have ha2 : a₂ = 0 := by omega
    subst ha2
    left
    have hsum : balancingNumber n₁ + balancingNumber n₂ = 2 := by simpa using heq
    have hn1_lt2 : n₁ < 2 := by
      by_contra hge2
      have h6 : 6 ≤ balancingNumber n₁ :=
        balancingNumber_strictMono.monotone (by omega : 2 ≤ n₁)
      omega
    have hn1_ge1 : 1 ≤ n₁ := by
      by_contra hlt1
      have hn10 : n₁ = 0 := by omega
      have hn20 : n₂ = 0 := by omega
      subst hn10 hn20
      simp at hsum
    have hn1_eq : n₁ = 1 := by omega
    subst hn1_eq
    have hn2_eq : n₂ = 1 := by
      rcases (by omega : n₂ = 0 ∨ n₂ = 1) with rfl | rfl
      · simp at hsum
      · rfl
    subst hn2_eq
    rfl
  | succ b =>
    right
    have hsplit : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
    rcases lt_or_eq_of_le ha21 with hlt | rfl
    · left
      refine ⟨by omega, hlt, hn21, by omega, le_refl _, ?_⟩
      simp only [Nat.add_sub_cancel]
      omega
    · right
      refine ⟨by omega, rfl, hn21, le_refl _, by omega, ?_⟩
      simp only [Nat.add_sub_cancel]
      omega

/-- Every solution of `IsBalancingOnePowTwoSol` either belongs to `balancingOnePowTwoSolSet` or
has $2 \le a_1$ and lifts to a solution of `IsBalancingThreePowTwoSol` via
$2^{a_1} = 2^{a_1 - 1} + 2^{a_1 - 2} + 2^{a_1 - 2}$. -/
theorem IsBalancingOnePowTwoSol.mem_solSet_or_threePowTwoSol {n₁ n₂ a₁ : ℕ}
    (h : IsBalancingOnePowTwoSol n₁ n₂ a₁) :
    (n₁, n₂, a₁) ∈ balancingOnePowTwoSolSet ∨
      (2 ≤ a₁ ∧ IsBalancingThreePowTwoSol n₁ n₂ (a₁ - 1) (a₁ - 2) (a₁ - 2)) := by
  rcases h with ⟨hn21, heq⟩
  by_cases ha : a₁ < 2
  · left
    have hn1_lt2 : n₁ < 2 := by
      by_contra hge2
      have h6 : 6 ≤ balancingNumber n₁ :=
        balancingNumber_strictMono.monotone (by omega : 2 ≤ n₁)
      have hp : 2 ^ a₁ ≤ 2 := by
        rcases (by omega : a₁ = 0 ∨ a₁ = 1) with rfl | rfl <;> decide
      omega
    rcases (by omega : a₁ = 0 ∨ a₁ = 1) with rfl | rfl <;>
      rcases (by omega : n₁ = 0 ∨ n₁ = 1) with rfl | rfl <;>
      rcases (by omega : n₂ = 0 ∨ n₂ = 1) with rfl | rfl <;>
      simp_all [balancingOnePowTwoSolSet_def]
  · right
    obtain ⟨b, rfl⟩ : ∃ b, a₁ = b + 2 := ⟨a₁ - 2, by omega⟩
    refine ⟨by omega, hn21, le_refl _, by omega, ?_⟩
    have hsplit : 2 ^ (b + 2) = 2 ^ (b + 1) + 2 ^ b + 2 ^ b := by ring
    simpa [hsplit] using heq

/-- **Small-range classification ($n_1 \le 15$) for two powers of $2$.** Under $n_1 \le 15$, the
tuple $(n_1, n_2, a_1, a_2)$ satisfies `IsBalancingTwoPowTwoSol` if and only if it belongs to
`balancingTwoPowTwoSolSet`. -/
theorem isBalancingTwoPowTwoSol_iff_of_le_fifteen {n₁ n₂ a₁ a₂ : ℕ} (hn₁ : n₁ ≤ 15) :
    IsBalancingTwoPowTwoSol n₁ n₂ a₁ a₂ ↔
      (n₁, n₂, a₁, a₂) ∈ balancingTwoPowTwoSolSet := by
  constructor
  · intro h
    rcases h.eq_one_or_threePowTwoSol with h1 | ⟨ha1, hlt, h3⟩ | ⟨ha1, rfl, h3⟩
    · rw [h1, mem_balancingTwoPowTwoSolSet]
      simp
    · rw [isBalancingThreePowTwoSol_iff_of_le_fifteen hn₁, mem_balancingThreePowTwoSolSet] at h3
      rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
        simp only [Prod.mk.injEq] at h3 <;>
        rw [mem_balancingTwoPowTwoSolSet] <;>
        simp only [Prod.mk.injEq] <;>
        omega
    · rw [isBalancingThreePowTwoSol_iff_of_le_fifteen hn₁, mem_balancingThreePowTwoSolSet] at h3
      rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
        simp only [Prod.mk.injEq] at h3 <;>
        rw [mem_balancingTwoPowTwoSolSet] <;>
        simp only [Prod.mk.injEq] <;>
        omega
  · rw [mem_balancingTwoPowTwoSolSet]
    rintro (h | h | h | h) <;>
      simp only [Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl, rfl, rfl, rfl⟩ <;>
      decide

/-- **Small-range classification ($n_1 \le 15$) for one power of $2$.** Under $n_1 \le 15$, the
tuple $(n_1, n_2, a_1)$ satisfies `IsBalancingOnePowTwoSol` if and only if it belongs to
`balancingOnePowTwoSolSet`. -/
theorem isBalancingOnePowTwoSol_iff_of_le_fifteen {n₁ n₂ a₁ : ℕ} (hn₁ : n₁ ≤ 15) :
    IsBalancingOnePowTwoSol n₁ n₂ a₁ ↔
      (n₁, n₂, a₁) ∈ balancingOnePowTwoSolSet := by
  constructor
  · intro h
    rcases h.mem_solSet_or_threePowTwoSol with hmem | ⟨ha1, h3⟩
    · exact hmem
    · rw [isBalancingThreePowTwoSol_iff_of_le_fifteen hn₁, mem_balancingThreePowTwoSolSet] at h3
      rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
        simp only [Prod.mk.injEq] at h3 <;>
        omega
  · rw [mem_balancingOnePowTwoSolSet]
    rintro (h | h) <;>
      simp only [Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl, rfl, rfl⟩ <;>
      decide

end Papers.arxiv_2212_06372
