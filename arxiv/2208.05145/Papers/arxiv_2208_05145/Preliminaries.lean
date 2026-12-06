module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katerina Santicola, "Reverse Engineered
   Diophantine Equations over $\mathbb{Q}$", arXiv:2208.05145 (v1),
   https://arxiv.org/abs/2208.05145, DOI: https://doi.org/10.5802/jtnb.1268. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.BinaryRecurrencePowers
public import PaperLib.NumberTheory.Diophantine.GeneralizedFermat
public import PaperLib.NumberTheory.Diophantine.PerfectPowers
public import PaperLib.NumberTheory.Diophantine.QuarticDescent
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diophantine Preliminaries, Gajović's Construction, and Shifted Dyadic Threshold

This module formalizes the background Diophantine results and Sections 1–2 of Katerina Santicola,
*Reverse engineered Diophantine equations over $\mathbb{Q}$* (`arXiv:2208.05145v1`), entirely inside
`namespace Papers.arxiv_2208_05145`:

1. **Background Diophantine theorems and quartic power-sum corollaries**:
   - Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): Lebesgue's
     classification of $x^2 + 1 = y^n$ (`Papers.arxiv_2208_05145.sq_add_one_eq_pow_iff`) and
     the Pethő–Shorey–Stewart theorem on perfect powers in binary recurrences
     (`Papers.arxiv_2208_05145.finite_setOf_isPerfectPower_mul_pow_add_mul_pow`,
     `Papers.arxiv_2208_05145.exists_forall_gt_not_isPerfectPower_mul_pow_add_mul_pow`,
     `Papers.arxiv_2208_05145.exists_int_forall_gt_not_isPerfectPower_mul_pow_add_mul_pow`).
   - Recalling the allowlisted `PaperLib` megatheorem `PaperLib.Int.sq_add_pow_four_ne_pow` and its
     quartic power-sum corollaries: `Theorem 4`
     (`Papers.arxiv_2208_05145.sq_add_pow_four_ne_pow`,
     `Papers.arxiv_2208_05145.sq_add_pow_four_ne_pow_of_gcd_eq_one`), `Corollary 7`
     (`Papers.arxiv_2208_05145.eq_pm_one_of_pow_four_add_pow_four_eq_two_mul_pow`,
     `Papers.arxiv_2208_05145.pow_four_add_pow_four_eq_two_mul_pow_iff`), and `Corollary 8`
     (`Papers.arxiv_2208_05145.eq_zero_pm_one_of_pow_four_add_pow_four_eq_pow`,
     `Papers.arxiv_2208_05145.pow_four_add_pow_four_eq_pow_iff`).
2. **Gajović's explicit polynomial construction over $\mathbb{Z}$ (`Question 1`)**: under standard
   Lean axioms, for any finite subset $S \subseteq \mathbb{Z}$, we define
   $$g_S(X) := \prod_{b \in S} (X - b)^2 + 1, \qquad
     h_S(X) := (X - 1) g_S(X) + 1, \qquad
     f_S(X) := g_S(X) h_S(X)$$
   in $\mathbb{Z}[X]$ (`Papers.arxiv_2208_05145.gajovicFactor`,
   `Papers.arxiv_2208_05145.gajovicAux`, `Papers.arxiv_2208_05145.gajovicPoly`), prove
   Santicola's reduction via Lebesgue's theorem uniformly for all finite $S \subseteq \mathbb{Z}$
   (including $S = \emptyset$), and prove Siksek's integer question: for every finite subset
   $S \subseteq \mathcal{P}_{\mathbb{Z}}$, there exists $f \in \mathbb{Z}[X]$ with
   $f(\mathbb{Z}) \cap \mathcal{P}_{\mathbb{Z}} = S$
   (`Papers.arxiv_2208_05145.exists_int_polynomial_range_eval_inter_perfectPowers_eq`).
3. **Canonical shifted-dyadic threshold $D(\gamma)$ over $\mathbb{Q}$ (`Lemma 6`)**: under standard
   Lean axioms, building on `Rat.finite_setOf_isPerfectPower_sub_two_pow` from
   `PaperLib.NumberTheory.Diophantine.BinaryRecurrencePowers`, we define
   `Papers.arxiv_2208_05145.santicolaThreshold` ($\gamma \mapsto D(\gamma) \in \mathbb{N}$) and
   prove that for every nonzero $\gamma \in \mathbb{Q}^\times$,
   $\gamma - 2^t \notin \mathcal{P}_{\mathbb{Q}}$ for all natural numbers and integers
   $t > D(\gamma)$.

## Main declarations

- Background recalls (`Papers.arxiv_2208_05145`):
  - `sq_add_one_eq_pow_iff` (Lebesgue's equation (2)).
  - `sq_add_pow_four_ne_pow`, `sq_add_pow_four_ne_pow_of_gcd_eq_one` (`Theorem 4`).
  - `finite_setOf_isPerfectPower_mul_pow_add_mul_pow`,
    `exists_forall_gt_not_isPerfectPower_mul_pow_add_mul_pow`,
    `exists_int_forall_gt_not_isPerfectPower_mul_pow_add_mul_pow` (`Theorem 5`).
  - `eq_pm_one_of_pow_four_add_pow_four_eq_two_mul_pow`,
    `pow_four_add_pow_four_eq_two_mul_pow_iff` (`Corollary 7`).
  - `eq_zero_pm_one_of_pow_four_add_pow_four_eq_pow`,
    `pow_four_add_pow_four_eq_pow_iff` (`Corollary 8`).
- Gajović's construction (`Question 1`, `Papers.arxiv_2208_05145`):
  - `gajovicFactor`, `gajovicFactor_def`, `gajovicAux`, `gajovicAux_def`, `gajovicPoly`,
    `gajovicPoly_def`.
  - `eval_gajovicFactor`, `eval_gajovicFactor_eq_sq_prod_add_one`, `eval_gajovicAux`,
    `eval_gajovicPoly`, `eval_gajovicFactor_of_mem`, `eval_gajovicAux_of_mem`,
    `eval_gajovicPoly_of_mem`, `eval_gajovicFactor_pos`,
    `isCoprime_eval_gajovicFactor_eval_gajovicAux`.
  - `mem_of_isPerfectPower_eval_gajovicPoly`, `isPerfectPower_eval_gajovicPoly_iff`,
    `range_eval_gajovicPoly_inter_perfectPowers`,
    `exists_int_polynomial_range_eval_inter_perfectPowers_eq`, `range_eval_gajovicPoly_witness`.
- Shifted-dyadic threshold (`Lemma 6`, `Papers.arxiv_2208_05145`):
  - `santicolaThreshold`, `santicolaThreshold_def`, `santicolaThreshold_zero`,
    `le_santicolaThreshold_of_isPerfectPower`,
    `not_isPerfectPower_sub_two_pow_of_santicolaThreshold_lt`,
    `not_mem_perfectPowers_sub_two_pow_of_santicolaThreshold_lt`,
    `not_isPerfectPower_sub_two_zpow_of_santicolaThreshold_lt`,
    `not_mem_perfectPowers_sub_two_zpow_of_santicolaThreshold_lt`,
    `exists_threshold_not_mem_perfectPowers_sub_two_pow`,
    `exists_int_threshold_not_mem_perfectPowers_sub_two_zpow`,
    `one_le_santicolaThreshold_nine_div_four`.

## Source correspondence

- `arXiv:2208.05145v1`:
  - Lebesgue's equation (2) (Section 1):
    `Papers.arxiv_2208_05145.sq_add_one_eq_pow_iff`.
  - Question 1 and Gajović's explicit polynomial construction (Section 1):
    `Papers.arxiv_2208_05145.gajovicFactor`,
    `Papers.arxiv_2208_05145.gajovicAux`, `Papers.arxiv_2208_05145.gajovicPoly`,
    `Papers.arxiv_2208_05145.mem_of_isPerfectPower_eval_gajovicPoly`,
    `Papers.arxiv_2208_05145.isPerfectPower_eval_gajovicPoly_iff`,
    `Papers.arxiv_2208_05145.range_eval_gajovicPoly_inter_perfectPowers`,
    `Papers.arxiv_2208_05145.exists_int_polynomial_range_eval_inter_perfectPowers_eq`,
    `Papers.arxiv_2208_05145.range_eval_gajovicPoly_witness`.
  - Theorem 4 (Ellenberg et al., Section 1):
    `Papers.arxiv_2208_05145.sq_add_pow_four_ne_pow`,
    `Papers.arxiv_2208_05145.sq_add_pow_four_ne_pow_of_gcd_eq_one`.
  - Theorem 5 (Pethő–Shorey–Stewart, Section 1):
    `Papers.arxiv_2208_05145.finite_setOf_isPerfectPower_mul_pow_add_mul_pow`,
    `Papers.arxiv_2208_05145.exists_forall_gt_not_isPerfectPower_mul_pow_add_mul_pow`,
    `Papers.arxiv_2208_05145.exists_int_forall_gt_not_isPerfectPower_mul_pow_add_mul_pow`.
  - Lemma 6 (Section 2):
    `Papers.arxiv_2208_05145.santicolaThreshold`,
    `Papers.arxiv_2208_05145.le_santicolaThreshold_of_isPerfectPower`,
    `Papers.arxiv_2208_05145.not_isPerfectPower_sub_two_pow_of_santicolaThreshold_lt`,
    `Papers.arxiv_2208_05145.not_mem_perfectPowers_sub_two_pow_of_santicolaThreshold_lt`,
    `Papers.arxiv_2208_05145.not_isPerfectPower_sub_two_zpow_of_santicolaThreshold_lt`,
    `Papers.arxiv_2208_05145.not_mem_perfectPowers_sub_two_zpow_of_santicolaThreshold_lt`,
    `Papers.arxiv_2208_05145.exists_threshold_not_mem_perfectPowers_sub_two_pow`,
    `Papers.arxiv_2208_05145.exists_int_threshold_not_mem_perfectPowers_sub_two_zpow`,
    `Papers.arxiv_2208_05145.one_le_santicolaThreshold_nine_div_four`.
  - Corollary 7 (Section 2):
    `Papers.arxiv_2208_05145.eq_pm_one_of_pow_four_add_pow_four_eq_two_mul_pow`,
    `Papers.arxiv_2208_05145.pow_four_add_pow_four_eq_two_mul_pow_iff`.
  - Corollary 8 (Section 2):
    `Papers.arxiv_2208_05145.eq_zero_pm_one_of_pow_four_add_pow_four_eq_pow`,
    `Papers.arxiv_2208_05145.pow_four_add_pow_four_eq_pow_iff`.
-/

public section

namespace Papers.arxiv_2208_05145

open Polynomial

/-! ### 1. Background Diophantine Theorems and Quartic Power-Sum Corollaries -/

/-- **Lebesgue's equation** (equation (2)): for integers $x, y \in \mathbb{Z}$ and any
natural number $n \ge 2$, $x^2 + 1 = y^n$ holds if and only if $x = 0$ and either $y = 1$, or $n$
is even and $y = -1$. -/
theorem sq_add_one_eq_pow_iff {x y : ℤ} {n : ℕ} (hn : 2 ≤ n) :
    x ^ 2 + 1 = y ^ n ↔ x = 0 ∧ (y = 1 ∨ Even n ∧ y = -1) :=
  Int.sq_add_one_eq_pow_iff hn

/-- **Theorem 4** (Bruin; Ellenberg; Bennett–Ellenberg–Ng): for every
natural number $n \ge 4$ and all nonzero coprime integers $a, b \in \mathbb{Z}$, one has
$a^2 + b^4 \neq c^n$ for all $c \in \mathbb{Z}$. -/
theorem sq_add_pow_four_ne_pow {n : ℕ} (hn : 4 ≤ n) {a b c : ℤ}
    (hcop : IsCoprime a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    a ^ 2 + b ^ 4 ≠ c ^ n :=
  PaperLib.Int.sq_add_pow_four_ne_pow hn hcop ha hb

/-- Primitive triple-gcd form of **Theorem 4**: for $n \ge 4$ and nonzero
integers $a, b \in \mathbb{Z}$ with $\gcd(\gcd(a, b), c) = 1$, one has $a^2 + b^4 \neq c^n$. -/
theorem sq_add_pow_four_ne_pow_of_gcd_eq_one {n : ℕ} (hn : 4 ≤ n) {a b c : ℤ}
    (hgcd : Int.gcd (Int.gcd a b : ℤ) c = 1) (ha : a ≠ 0) (hb : b ≠ 0) :
    a ^ 2 + b ^ 4 ≠ c ^ n :=
  PaperLib.Int.sq_add_pow_four_ne_pow_of_gcd_eq_one hn hgcd ha hb

/-- **Theorem 5** (Pethő–Shorey–Stewart, set-finiteness form): for nonzero
integers $a, b, \alpha, \beta \in \mathbb{Z}$ with $\alpha \neq \pm \beta$, the set of indices
$t \in \mathbb{N}$ such that $a \alpha^t + b \beta^t \in \mathcal{P}_{\mathbb{Z}}$ is finite. -/
theorem finite_setOf_isPerfectPower_mul_pow_add_mul_pow {a b α β : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β) (hαnβ : α ≠ -β) :
    {t : ℕ | IsPerfectPower (a * α ^ t + b * β ^ t)}.Finite :=
  Int.finite_setOf_isPerfectPower_mul_pow_add_mul_pow ha hb hα hβ hαβ hαnβ

/-- **Theorem 5** (Pethő–Shorey–Stewart, natural-number threshold form): for
nonzero integers $a, b, \alpha, \beta \in \mathbb{Z}$ with $\alpha \neq \pm \beta$, there exists
$C \in \mathbb{N}$ such that $a \alpha^t + b \beta^t \notin \mathcal{P}_{\mathbb{Z}}$ for all
$t > C$. -/
theorem exists_forall_gt_not_isPerfectPower_mul_pow_add_mul_pow {a b α β : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β) (hαnβ : α ≠ -β) :
    ∃ C : ℕ, ∀ t : ℕ, C < t → ¬ IsPerfectPower (a * α ^ t + b * β ^ t) :=
  Int.exists_forall_gt_not_isPerfectPower_mul_pow_add_mul_pow ha hb hα hβ hαβ hαnβ

/-- **Theorem 5** (Pethő–Shorey–Stewart, nonnegative integer threshold form): for
nonzero integers $a, b, \alpha, \beta \in \mathbb{Z}$ with $\alpha \neq \pm \beta$, there exists an
integer $C \ge 0$ such that $a \alpha^t + b \beta^t \notin \mathcal{P}_{\mathbb{Z}}$ for every
$t \in \mathbb{N}$ with $(t : \mathbb{Z}) > C$. -/
theorem exists_int_forall_gt_not_isPerfectPower_mul_pow_add_mul_pow {a b α β : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β) (hαnβ : α ≠ -β) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ t : ℕ, C < (t : ℤ) → ¬ IsPerfectPower (a * α ^ t + b * β ^ t) :=
  Int.exists_int_forall_gt_not_isPerfectPower_mul_pow_add_mul_pow ha hb hα hβ hαβ hαnβ

/-- **Corollary 7**: for every $n \ge 2$, every coprime integer
solution to $A^4 + B^4 = 2 C^n$ satisfies $A = \pm 1$ and $B = \pm 1$. -/
theorem eq_pm_one_of_pow_four_add_pow_four_eq_two_mul_pow {n : ℕ} (hn : 2 ≤ n) {A B C : ℤ}
    (hcop : IsCoprime A B) (h : A ^ 4 + B ^ 4 = 2 * C ^ n) :
    (A = 1 ∨ A = -1) ∧ (B = 1 ∨ B = -1) :=
  PaperLib.Int.eq_pm_one_of_pow_four_add_pow_four_eq_two_mul_pow hn hcop h

/-- Complete classification form of **Corollary 7**: for coprime
$A, B \in \mathbb{Z}$ and $n \ge 2$, $A^4 + B^4 = 2 C^n$ holds if and only if $A = \pm 1$,
$B = \pm 1$, and either $C = 1$ or ($n$ is even and $C = -1$). -/
theorem pow_four_add_pow_four_eq_two_mul_pow_iff {n : ℕ} (hn : 2 ≤ n) {A B C : ℤ}
    (hcop : IsCoprime A B) :
    A ^ 4 + B ^ 4 = 2 * C ^ n ↔
      (A = 1 ∨ A = -1) ∧ (B = 1 ∨ B = -1) ∧ (C = 1 ∨ Even n ∧ C = -1) :=
  PaperLib.Int.pow_four_add_pow_four_eq_two_mul_pow_iff hn hcop

/-- **Corollary 8**: for every $n \ge 2$, every coprime integer
solution to $A^4 + B^4 = C^n$ satisfies either $A = 0$ and $B = \pm 1$, or $B = 0$ and
$A = \pm 1$. -/
theorem eq_zero_pm_one_of_pow_four_add_pow_four_eq_pow {n : ℕ} (hn : 2 ≤ n) {A B C : ℤ}
    (hcop : IsCoprime A B) (h : A ^ 4 + B ^ 4 = C ^ n) :
    A = 0 ∧ (B = 1 ∨ B = -1) ∨ B = 0 ∧ (A = 1 ∨ A = -1) :=
  PaperLib.Int.eq_zero_pm_one_of_pow_four_add_pow_four_eq_pow hn hcop h

/-- Complete classification form of **Corollary 8**: for coprime
$A, B \in \mathbb{Z}$ and $n \ge 2$, $A^4 + B^4 = C^n$ holds if and only if either $(A = 0$ and
$B = \pm 1)$ or $(B = 0$ and $A = \pm 1)$, together with $C = 1$ or ($n$ even and $C = -1$). -/
theorem pow_four_add_pow_four_eq_pow_iff {n : ℕ} (hn : 2 ≤ n) {A B C : ℤ}
    (hcop : IsCoprime A B) :
    A ^ 4 + B ^ 4 = C ^ n ↔
      (A = 0 ∧ (B = 1 ∨ B = -1) ∨ B = 0 ∧ (A = 1 ∨ A = -1)) ∧
        (C = 1 ∨ Even n ∧ C = -1) :=
  PaperLib.Int.pow_four_add_pow_four_eq_pow_iff hn hcop

/-! ### 2. Gajović's Explicit Polynomial Construction over `ℤ` (`Question 1`) -/

/-- The square-product factor $g_S(X) := \prod_{b \in S} (X - b)^2 + 1 \in \mathbb{Z}[X]$ in
Gajović's explicit polynomial construction for a finite subset $S \subseteq \mathbb{Z}$. -/
noncomputable def gajovicFactor (S : Finset ℤ) : Polynomial ℤ :=
  (∏ b ∈ S, (X - C b) ^ 2) + 1

theorem gajovicFactor_def (S : Finset ℤ) :
    gajovicFactor S = (∏ b ∈ S, (X - C b) ^ 2) + 1 := by
  rfl

/-- The auxiliary factor $h_S(X) := (X - 1) g_S(X) + 1 \in \mathbb{Z}[X]$ in Gajović's explicit
polynomial construction for a finite subset $S \subseteq \mathbb{Z}$. -/
noncomputable def gajovicAux (S : Finset ℤ) : Polynomial ℤ :=
  (X - 1) * gajovicFactor S + 1

theorem gajovicAux_def (S : Finset ℤ) :
    gajovicAux S = (X - 1) * gajovicFactor S + 1 := by
  rfl

/-- Gajović's explicit polynomial $f_S(X) := g_S(X) h_S(X) \in \mathbb{Z}[X]$, whose integer values
intersect the set $\mathcal{P}_{\mathbb{Z}}$ of integer perfect powers in $S$ whenever
$S \subseteq \mathcal{P}_{\mathbb{Z}}$. -/
noncomputable def gajovicPoly (S : Finset ℤ) : Polynomial ℤ :=
  gajovicFactor S * gajovicAux S

theorem gajovicPoly_def (S : Finset ℤ) :
    gajovicPoly S = gajovicFactor S * gajovicAux S := by
  rfl

@[simp]
theorem eval_gajovicFactor (S : Finset ℤ) (x : ℤ) :
    (gajovicFactor S).eval x = (∏ b ∈ S, (x - b) ^ 2) + 1 := by
  rw [gajovicFactor_def, eval_add, eval_one, eval_prod]
  congr 1
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [eval_pow, eval_sub, eval_X, eval_C]

/-- At every integer $x \in \mathbb{Z}$, $(g_S)(x) = (\prod_{b \in S} (x - b))^2 + 1$. -/
theorem eval_gajovicFactor_eq_sq_prod_add_one (S : Finset ℤ) (x : ℤ) :
    (gajovicFactor S).eval x = (∏ b ∈ S, (x - b)) ^ 2 + 1 := by
  rw [eval_gajovicFactor, Finset.prod_pow]

@[simp]
theorem eval_gajovicAux (S : Finset ℤ) (x : ℤ) :
    (gajovicAux S).eval x = (x - 1) * (gajovicFactor S).eval x + 1 := by
  rw [gajovicAux_def, eval_add, eval_mul, eval_sub, eval_X, eval_one]

@[simp]
theorem eval_gajovicPoly (S : Finset ℤ) (x : ℤ) :
    (gajovicPoly S).eval x = (gajovicFactor S).eval x * (gajovicAux S).eval x := by
  rw [gajovicPoly_def, eval_mul]

/-- Evaluating $g_S$ at any member $b \in S$ yields $1$. -/
theorem eval_gajovicFactor_of_mem {S : Finset ℤ} {b : ℤ} (hb : b ∈ S) :
    (gajovicFactor S).eval b = 1 := by
  rw [eval_gajovicFactor, Finset.prod_eq_zero hb (by rw [sub_self, zero_pow two_ne_zero]), zero_add]

/-- Evaluating $h_S$ at any member $b \in S$ yields $b$. -/
theorem eval_gajovicAux_of_mem {S : Finset ℤ} {b : ℤ} (hb : b ∈ S) :
    (gajovicAux S).eval b = b := by
  rw [eval_gajovicAux, eval_gajovicFactor_of_mem hb]
  ring

/-- Evaluating $f_S$ at any member $b \in S$ yields $f_S(b) = b$. -/
theorem eval_gajovicPoly_of_mem {S : Finset ℤ} {b : ℤ} (hb : b ∈ S) :
    (gajovicPoly S).eval b = b := by
  rw [eval_gajovicPoly, eval_gajovicFactor_of_mem hb, eval_gajovicAux_of_mem hb, one_mul]

/-- For every finite set $S \subseteq \mathbb{Z}$ and integer $x \in \mathbb{Z}$, $g_S(x) > 0$. -/
theorem eval_gajovicFactor_pos (S : Finset ℤ) (x : ℤ) :
    0 < (gajovicFactor S).eval x := by
  rw [eval_gajovicFactor_eq_sq_prod_add_one]
  positivity

/-- For every finite set $S \subseteq \mathbb{Z}$ and integer $x \in \mathbb{Z}$, the integer
evaluations $g_S(x)$ and $h_S(x)$ are coprime. -/
theorem isCoprime_eval_gajovicFactor_eval_gajovicAux (S : Finset ℤ) (x : ℤ) :
    IsCoprime ((gajovicFactor S).eval x) ((gajovicAux S).eval x) := by
  refine ⟨-(x - 1), 1, ?_⟩
  rw [eval_gajovicAux]
  ring

/-- If $S \subseteq \mathbb{Z}$ is any finite set (possibly empty) and $x \in \mathbb{Z}$ is an
integer for which $f_S(x)$ is an integer perfect power, then $x \in S$. -/
theorem mem_of_isPerfectPower_eval_gajovicPoly {S : Finset ℤ} {x : ℤ}
    (h : IsPerfectPower ((gajovicPoly S).eval x)) : x ∈ S := by
  rcases isPerfectPower_iff.mp h with ⟨y, n, hn, hy⟩
  have hg_pos : 0 < (gajovicFactor S).eval x := eval_gajovicFactor_pos S x
  have hcop : IsCoprime ((gajovicFactor S).eval x) ((gajovicAux S).eval x) :=
    isCoprime_eval_gajovicFactor_eval_gajovicAux S x
  have hprod : (gajovicFactor S).eval x * (gajovicAux S).eval x = y ^ n := by
    rw [← eval_gajovicPoly, hy]
  obtain ⟨z₀, hz₀⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  have hg_eq : (gajovicFactor S).eval x = |z₀| ^ n := by
    have habs := congrArg (Nat.cast : ℕ → ℤ) (Int.associated_iff_natAbs.mp hz₀)
    simp only [Int.natCast_natAbs, abs_pow, abs_of_pos hg_pos] at habs
    exact habs.symm
  rw [eval_gajovicFactor_eq_sq_prod_add_one] at hg_eq
  have hc_zero : ∏ b ∈ S, (x - b) = 0 := ((sq_add_one_eq_pow_iff hn).mp hg_eq).1
  obtain ⟨b, hb, hxb⟩ := Finset.prod_eq_zero_iff.mp hc_zero
  rwa [sub_eq_zero.mp hxb]

/-- When $S \subseteq \mathcal{P}_{\mathbb{Z}}$, an integer $x \in \mathbb{Z}$ satisfies
$f_S(x) \in \mathcal{P}_{\mathbb{Z}}$ if and only if $x \in S$. -/
theorem isPerfectPower_eval_gajovicPoly_iff {S : Finset ℤ}
    (hS : (S : Set ℤ) ⊆ perfectPowers ℤ) {x : ℤ} :
    IsPerfectPower ((gajovicPoly S).eval x) ↔ x ∈ S := by
  refine ⟨mem_of_isPerfectPower_eval_gajovicPoly, fun hx ↦ ?_⟩
  rw [eval_gajovicPoly_of_mem hx, ← mem_perfectPowers_iff]
  exact hS hx

/-- For every finite subset $S \subseteq \mathcal{P}_{\mathbb{Z}}$, the set of integer perfect
powers attained by Gajović's polynomial $f_S$ on $\mathbb{Z}$ is precisely $S$:
$f_S(\mathbb{Z}) \cap \mathcal{P}_{\mathbb{Z}} = S$. -/
theorem range_eval_gajovicPoly_inter_perfectPowers {S : Finset ℤ}
    (hS : (S : Set ℤ) ⊆ perfectPowers ℤ) :
    Set.range (gajovicPoly S).eval ∩ perfectPowers ℤ = (S : Set ℤ) := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_range, mem_perfectPowers_iff, Finset.mem_coe]
  constructor
  · rintro ⟨⟨x, rfl⟩, hy⟩
    have hx : x ∈ S := mem_of_isPerfectPower_eval_gajovicPoly hy
    rwa [eval_gajovicPoly_of_mem hx]
  · intro hy
    exact ⟨⟨y, eval_gajovicPoly_of_mem hy⟩, mem_perfectPowers_iff.mp (hS hy)⟩

/-- Affirmative answer to Siksek's integer perfect-power question (`Question 1`): for every finite
subset $S \subseteq \mathcal{P}_{\mathbb{Z}}$, there exists an integer polynomial
$f \in \mathbb{Z}[X]$ such that $f(\mathbb{Z}) \cap \mathcal{P}_{\mathbb{Z}} = S$. -/
theorem exists_int_polynomial_range_eval_inter_perfectPowers_eq {S : Set ℤ} (hS_fin : S.Finite)
    (hS : S ⊆ perfectPowers ℤ) :
    ∃ f : Polynomial ℤ, Set.range f.eval ∩ perfectPowers ℤ = S := by
  refine ⟨gajovicPoly hS_fin.toFinset, ?_⟩
  rw [range_eval_gajovicPoly_inter_perfectPowers]
  · exact hS_fin.coe_toFinset
  · rwa [hS_fin.coe_toFinset]

/-- Intended-domain witness for Gajović's construction on the non-degenerate finite subset
$S = \{-8, 0, 1, 9\} \subseteq \mathcal{P}_{\mathbb{Z}}$ containing a negative odd cube, zero, a
unit, and a positive non-unit square: $f_S(\mathbb{Z}) \cap \mathcal{P}_{\mathbb{Z}} = S$. -/
theorem range_eval_gajovicPoly_witness :
    Set.range (gajovicPoly ({-8, 0, 1, 9} : Finset ℤ)).eval ∩ perfectPowers ℤ =
      ({-8, 0, 1, 9} : Set ℤ) := by
  have hsub : (({-8, 0, 1, 9} : Finset ℤ) : Set ℤ) ⊆ perfectPowers ℤ := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rw [mem_perfectPowers_iff, isPerfectPower_iff]
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨-2, 3, by decide, by norm_num⟩
    · exact ⟨0, 2, le_rfl, by norm_num⟩
    · exact ⟨1, 2, le_rfl, by norm_num⟩
    · exact ⟨3, 2, le_rfl, by norm_num⟩
  rw [range_eval_gajovicPoly_inter_perfectPowers hsub]
  simp only [Finset.coe_insert, Finset.coe_singleton]

/-! ### 3. Canonical Threshold `D(γ)` for Shifted Powers of Two over `ℚ` (`Lemma 6`) -/

/-- Canonical natural-number threshold $D(\gamma) \in \mathbb{N}$ for shifted powers of two over
$\mathbb{Q}$: for $\gamma \neq 0$, the supremum of the finite set
$\{t \in \mathbb{N} \mid \gamma - 2^t \in \mathcal{P}_{\mathbb{Q}}\}$ (and $0$ when $\gamma = 0$),
so that $\gamma - 2^t \notin \mathcal{P}_{\mathbb{Q}}$ for every integer $t > D(\gamma)$. -/
noncomputable def santicolaThreshold (γ : ℚ) : ℕ :=
  if hγ : γ = 0 then 0
  else (Rat.finite_setOf_isPerfectPower_sub_two_pow hγ).toFinset.sup id

theorem santicolaThreshold_def (γ : ℚ) :
    santicolaThreshold γ =
      if hγ : γ = 0 then 0
      else (Rat.finite_setOf_isPerfectPower_sub_two_pow hγ).toFinset.sup id := by
  rfl

@[simp]
theorem santicolaThreshold_zero : santicolaThreshold 0 = 0 := by
  rw [santicolaThreshold_def, dite_eq_left rfl]

/-- For every nonzero rational $\gamma \in \mathbb{Q}^\times$ and natural number $t \in \mathbb{N}$,
if $\gamma - 2^t$ is a rational perfect power, then $t \le D(\gamma)$. -/
theorem le_santicolaThreshold_of_isPerfectPower {γ : ℚ} (hγ : γ ≠ 0) {t : ℕ}
    (ht : IsPerfectPower (γ - (2 : ℚ) ^ t)) : t ≤ santicolaThreshold γ := by
  rw [santicolaThreshold_def, dite_eq_right hγ]
  exact Finset.le_sup (f := id)
    ((Rat.finite_setOf_isPerfectPower_sub_two_pow hγ).mem_toFinset.mpr ht)

/-- For every nonzero rational $\gamma \in \mathbb{Q}^\times$ and natural number
$t > D(\gamma)$, the shifted power $\gamma - 2^t$ is not a rational perfect power. -/
theorem not_isPerfectPower_sub_two_pow_of_santicolaThreshold_lt {γ : ℚ} (hγ : γ ≠ 0) {t : ℕ}
    (ht : santicolaThreshold γ < t) : ¬ IsPerfectPower (γ - (2 : ℚ) ^ t) :=
  fun hpow ↦ ht.not_ge (le_santicolaThreshold_of_isPerfectPower hγ hpow)

/-- Set-membership form of
`Papers.arxiv_2208_05145.not_isPerfectPower_sub_two_pow_of_santicolaThreshold_lt`: for
$\gamma \neq 0$ and every natural number $t > D(\gamma)$,
$\gamma - 2^t \notin \mathcal{P}_{\mathbb{Q}}$. -/
theorem not_mem_perfectPowers_sub_two_pow_of_santicolaThreshold_lt {γ : ℚ} (hγ : γ ≠ 0) {t : ℕ}
    (ht : santicolaThreshold γ < t) : γ - (2 : ℚ) ^ t ∉ perfectPowers ℚ := by
  rw [mem_perfectPowers_iff]
  exact not_isPerfectPower_sub_two_pow_of_santicolaThreshold_lt hγ ht

/-- Integer-exponent form of Santicola's shifted-dyadic threshold: for every nonzero rational
$\gamma \in \mathbb{Q}^\times$ and every integer $t > D(\gamma)$, $\gamma - 2^t$ is not a rational
perfect power. -/
theorem not_isPerfectPower_sub_two_zpow_of_santicolaThreshold_lt {γ : ℚ} (hγ : γ ≠ 0) {t : ℤ}
    (ht : (santicolaThreshold γ : ℤ) < t) : ¬ IsPerfectPower (γ - (2 : ℚ) ^ t) := by
  lift t to ℕ using (by omega)
  rw [zpow_natCast]
  exact not_isPerfectPower_sub_two_pow_of_santicolaThreshold_lt hγ (Nat.cast_lt.mp ht)

/-- Set-membership integer-exponent form: for every nonzero rational $\gamma \in \mathbb{Q}^\times$
and every integer $t > D(\gamma)$, $\gamma - 2^t \notin \mathcal{P}_{\mathbb{Q}}$. -/
theorem not_mem_perfectPowers_sub_two_zpow_of_santicolaThreshold_lt {γ : ℚ} (hγ : γ ≠ 0) {t : ℤ}
    (ht : (santicolaThreshold γ : ℤ) < t) : γ - (2 : ℚ) ^ t ∉ perfectPowers ℚ := by
  rw [mem_perfectPowers_iff]
  exact not_isPerfectPower_sub_two_zpow_of_santicolaThreshold_lt hγ ht

/-- **Lemma 6** (natural-number threshold form): for every nonzero rational
$\gamma \in \mathbb{Q}^\times$, there exists $D \in \mathbb{N}$ such that
$\gamma - 2^t \notin \mathcal{P}_{\mathbb{Q}}$ for every natural number $t > D$. -/
theorem exists_threshold_not_mem_perfectPowers_sub_two_pow {γ : ℚ} (hγ : γ ≠ 0) :
    ∃ D : ℕ, ∀ t : ℕ, D < t → γ - (2 : ℚ) ^ t ∉ perfectPowers ℚ :=
  ⟨santicolaThreshold γ, fun _ ht ↦
    not_mem_perfectPowers_sub_two_pow_of_santicolaThreshold_lt hγ ht⟩

/-- **Lemma 6** (nonnegative integer threshold form): for every nonzero
rational $\gamma \in \mathbb{Q}^\times$, there exists an integer $D \ge 0$ such that
$\gamma - 2^t \notin \mathcal{P}_{\mathbb{Q}}$ for every integer $t > D$. -/
theorem exists_int_threshold_not_mem_perfectPowers_sub_two_zpow {γ : ℚ} (hγ : γ ≠ 0) :
    ∃ D : ℤ, 0 ≤ D ∧ ∀ t : ℤ, D < t → γ - (2 : ℚ) ^ t ∉ perfectPowers ℚ :=
  ⟨(santicolaThreshold γ : ℤ), Nat.cast_nonneg _, fun _ ht ↦
    not_mem_perfectPowers_sub_two_zpow_of_santicolaThreshold_lt hγ ht⟩

/-- Positive non-integer witness: at $\gamma = 9 / 4$, $9 / 4 - 2^1 = (1 / 2)^2 \in
\mathcal{P}_{\mathbb{Q}}$, so $1 \le D(9 / 4)$. -/
theorem one_le_santicolaThreshold_nine_div_four :
    1 ≤ santicolaThreshold ((9 : ℚ) / 4) := by
  refine le_santicolaThreshold_of_isPerfectPower (by norm_num) ?_
  rw [isPerfectPower_iff]
  exact ⟨(1 : ℚ) / 2, 2, le_rfl, by norm_num⟩

end Papers.arxiv_2208_05145
