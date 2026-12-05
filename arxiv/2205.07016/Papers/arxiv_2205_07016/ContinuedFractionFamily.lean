module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Prakash, "A note on class number of
   certain real cyclotomic field", arXiv:2205.07016 (v1), https://arxiv.org/abs/2205.07016.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07016.PeriodicSqrtCF
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Pell
public import PaperLib.NumberTheory.Zsqrtd.SignedPell
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.Algebra.ContinuedFractions.Determinant
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.Tactic

/-!
# Even-Period Continued-Fraction Quadratic Families and Fundamental Units

Formalization in Lean with standard axioms of the even-period, odd-$q_{t-1}$ quadratic
continued-fraction family `CFFamily`, its quadratic polynomial parameterization $(d(n), z(n))$,
Pell unit witnesses, completeness of $(d(n), z(n))$, the repaired fundamental unit criterion
(`isFundamental_of_lt`), and the Section 5 specialization to $a = [1]$ ($t = 2$) for
`arXiv:2205.07016v1`.
-/

@[expose] public section

namespace Papers.arxiv_2205_07016

/-! ### Section 4A: Even-$t$, Odd-$q_{t-1}$ Family, Completeness & Fundamental Unit Criterion -/

/-- Symmetric sequence $a = [a_1, \dots, a_{t-1}]$ of positive integers with
$t = a.\mathrm{length} + 1$ even (`Odd a.length`) and $q_{t-1}$ odd (`Odd (qSeq a a.length)`). -/
@[ext]
structure CFFamily where
  /-- Partial denominators $a_1, \dots, a_{t-1}$ of the symmetric period. -/
  a : List ℕ
  /-- Positivity of every entry $a_i$. -/
  a_pos : ∀ x ∈ a, 0 < x
  /-- Palindrome symmetry $a^{\mathrm{rev}} = a$. -/
  a_symm : a.reverse = a
  /-- Even period length $t = a.\mathrm{length} + 1$. -/
  odd_len : Odd a.length
  /-- Oddness of $q_{t-1}$. -/
  q_odd : Odd (qSeq a a.length)

/-- Canonical $t = 2$ family $a = [1]$ ($q_1 = 1$). -/
def t2One : CFFamily where
  a := [1]
  a_pos := by decide
  a_symm := by decide
  odd_len := by decide
  q_odd := by decide

/-- Canonical $t = 4$ family $a = [1, 1, 1]$ ($q_3 = 3$). -/
def t4OneOneOne : CFFamily where
  a := [1, 1, 1]
  a_pos := by decide
  a_symm := by decide
  odd_len := by decide
  q_odd := by decide

/-- Canonical $t = 6$ family $a = [1, 2, 1, 2, 1]$ ($q_5 = 15$). -/
def t6Alt : CFFamily where
  a := [1, 2, 1, 2, 1]
  a_pos := by decide
  a_symm := by decide
  odd_len := by decide
  q_odd := by decide

instance : Inhabited CFFamily := ⟨t2One⟩

namespace CFFamily

/-- The constant Pell $y$-coordinate $q = q_{t-1} \ge 1$ of `F : CFFamily`. -/
def q (F : CFFamily) : ℕ := (qSeq F.a F.a.length).natAbs
/-- Second-to-last continuant denominator $q_{t-2}$ of `F : CFFamily`. -/
def R (F : CFFamily) : ℤ := qSeq F.a ((F.a.length : ℤ) - 1)
/-- Second-to-last continuant numerator $r_{t-2}$ of `F : CFFamily`. -/
def S (F : CFFamily) : ℤ := rSeq F.a ((F.a.length : ℤ) - 1)

/-- Coercion of `F.q` to `ℤ` equals `qSeq F.a F.a.length`. -/
lemma q_coe (F : CFFamily) : (F.q : ℤ) = qSeq F.a F.a.length :=
  Int.natAbs_of_nonneg (qSeq_pos F.a_pos le_rfl).le

/-- Positivity $q \ge 1$ of `F.q`. -/
theorem q_pos (F : CFFamily) : 0 < F.q := by
  have hpos := qSeq_pos F.a_pos le_rfl; rw [← F.q_coe] at hpos; exact_mod_cast hpos

/-- Oddness of `F.q`. -/
theorem q_odd_nat (F : CFFamily) : Odd F.q := by
  obtain ⟨k, hk⟩ := F.q_odd; rw [← F.q_coe] at hk; exact ⟨k.natAbs, by omega⟩

/-- Positivity $0 < F.R$ of $q_{t-2}$ (since $t - 1$ is odd, hence $\ge 1$). -/
lemma R_pos (F : CFFamily) : 0 < F.R := by
  obtain ⟨k, hk⟩ := F.odd_len
  rw [R, hk, show ((2 * k + 1 : ℕ) : ℤ) - 1 = ((2 * k : ℕ) : ℤ) by omega]
  exact qSeq_pos F.a_pos (by omega)

/-- Monotonicity bound $F.R \le F.q$. -/
lemma R_le_q (F : CFFamily) : F.R ≤ F.q := by
  rw [F.q_coe, R]; exact (qSeq_pos_and_pred_le F.a_pos le_rfl).2

/-- Continuant determinant identity $q \cdot S - R^2 = -1$ for `F : CFFamily`. -/
lemma det_eq_neg_one (F : CFFamily) : (F.q : ℤ) * F.S - F.R ^ 2 = -1 := by
  have h1 := qSeq_mul_rSeq_pred_sub_sq F.a_symm
  rw [← F.q_coe, ← R, ← S, F.odd_len.neg_one_pow] at h1; exact h1

/-- Normalized $n = 1$ integer part $\mu_1 \in \{1, \dots, 2q\}$ for `F : CFFamily`. -/
def muOne (F : CFFamily) : ℤ :=
  let Q : ℤ := F.q; let zQ : ℤ := -F.R * ((Q + 1) / 2) * F.S
  let z0 : ℤ := zQ + ((zQ - F.R) % 2) * Q
  (z0 - 1) % (2 * Q) + 1

/-- Bounds $1 \le \mu_1 \le 2q$ on `F.muOne`. -/
lemma muOne_bounds (F : CFFamily) : 1 ≤ F.muOne ∧ F.muOne ≤ 2 * (F.q : ℤ) := by
  set Q : ℤ := (F.q : ℤ); set zQ : ℤ := -F.R * ((Q + 1) / 2) * F.S
  set z0 : ℤ := zQ + ((zQ - F.R) % 2) * Q
  have hQ : (0 : ℤ) < 2 * Q := by have := F.q_pos; omega
  have h1 := Int.emod_nonneg (z0 - 1) hQ.ne'; have h2 := Int.emod_lt_of_pos (z0 - 1) hQ
  change 1 ≤ (z0 - 1) % (2 * Q) + 1 ∧ (z0 - 1) % (2 * Q) + 1 ≤ 2 * Q; omega

/-- Divisibility $q \mid (2 R \mu_1 + S)$ for `F.muOne`. -/
lemma muOne_cong_Q (F : CFFamily) : (F.q : ℤ) ∣ (2 * F.R * F.muOne + F.S) := by
  set Q : ℤ := (F.q : ℤ); set zQ : ℤ := -F.R * ((Q + 1) / 2) * F.S
  set z0 : ℤ := zQ + ((zQ - F.R) % 2) * Q
  obtain ⟨kq0, hkq0⟩ := F.q_odd
  have hQ_eq : Q = 2 * kq0 + 1 := by rw [← F.q_coe] at hkq0; exact hkq0
  have hdiv2 : 2 * ((Q + 1) / 2) = Q + 1 := by omega
  have hR2 : F.R ^ 2 = Q * F.S + 1 := by linear_combination -F.det_eq_neg_one
  have hkQ : 2 * F.R * zQ + F.S = Q * (-F.S ^ 2 * (Q + 1) - F.S) := by
    calc 2 * F.R * zQ + F.S = -F.R ^ 2 * (2 * ((Q + 1) / 2)) * F.S + F.S := by dsimp [zQ]; ring
      _ = -(Q * F.S + 1) * (Q + 1) * F.S + F.S := by rw [hdiv2, hR2]
      _ = Q * (-F.S ^ 2 * (Q + 1) - F.S) := by ring
  have hdiv := Int.mul_ediv_add_emod (z0 - 1) (2 * Q)
  have hz0_eq : z0 = zQ + ((zQ - F.R) % 2) * Q := rfl
  have hmu_eq : F.muOne = zQ + ((zQ - F.R) % 2 - (z0 - 1) / (2 * Q) * 2) * Q := by
    change (z0 - 1) % (2 * Q) + 1 = _; linear_combination hdiv + hz0_eq
  rw [hmu_eq]
  exact ⟨-F.S ^ 2 * (Q + 1) - F.S + 2 * F.R * ((zQ - F.R) % 2 - (z0 - 1) / (2 * Q) * 2),
    by linear_combination hkQ⟩

/-- Parity congruence $\mu_1 \equiv R \pmod 2$ for `F.muOne`. -/
lemma muOne_mod_two (F : CFFamily) : F.muOne % 2 = F.R % 2 := by
  set Q : ℤ := (F.q : ℤ); set zQ : ℤ := -F.R * ((Q + 1) / 2) * F.S
  set z0 : ℤ := zQ + ((zQ - F.R) % 2) * Q
  change ((z0 - 1) % (2 * Q) + 1) % 2 = F.R % 2
  obtain ⟨kq0, hkq0⟩ := F.q_odd
  have hQ2 : Q % 2 = 1 := by rw [← F.q_coe] at hkq0; omega
  have h1 : (z0 - F.R) % 2 = 0 := by
    rw [show z0 - F.R = (zQ - F.R) + ((zQ - F.R) % 2) * Q by dsimp [z0]; ring,
      Int.add_emod, Int.mul_emod, hQ2, mul_one, Int.emod_emod]
    rcases Int.emod_two_eq_zero_or_one (zQ - F.R) with h | h <;> simp [h]
  rw [Int.add_emod, Int.emod_emod_of_dvd (z0 - 1) ⟨Q, rfl⟩]; omega

/-- Linear slope $\eta = 2 q > 0$ in $z(n) = \eta n + \mu$. -/
def eta (F : CFFamily) : ℤ := 2 * (F.q : ℤ)
/-- Linear intercept $\mu = \mu_1 - 2 q \in [1 - 2q, 0]$ in $z(n) = \eta n + \mu$. -/
def mu (F : CFFamily) : ℤ := F.muOne - 2 * (F.q : ℤ)
/-- Parameterized integer part $z(n) = \eta n + \mu$ for $n \ge 1$. -/
def z (F : CFFamily) (n : ℕ) : ℕ := (F.eta * (n : ℤ) + F.mu).natAbs
/-- Parameterized Pell $x$-coordinate $p(n) = q z(n) + q_{t-2}$. -/
def p (F : CFFamily) (n : ℕ) : ℤ := (F.q : ℤ) * (F.z n : ℤ) + F.R
/-- Leading coefficient $\alpha = \eta^2 = 4 q^2$ in $d(n) = \alpha n^2 + \beta n + \gamma$. -/
def alpha (F : CFFamily) : ℤ := F.eta ^ 2
/-- Middle coefficient $\beta = 4(q \mu + q_{t-2})$ in $d(n) = \alpha n^2 + \beta n + \gamma$. -/
def beta (F : CFFamily) : ℤ := 4 * ((F.q : ℤ) * F.mu + F.R)
/-- Constant coefficient $\gamma = ((q \mu + q_{t-2})^2 - 1) / q^2$ in
$d(n) = \alpha n^2 + \beta n + \gamma$. -/
def gamma (F : CFFamily) : ℤ := (((F.q : ℤ) * F.mu + F.R) ^ 2 - 1) / (F.q : ℤ) ^ 2
/-- Parameterized radicand $d(n) = \alpha n^2 + \beta n + \gamma$ for $n \ge 1$. -/
def d (F : CFFamily) (n : ℕ) : ℕ :=
  (F.alpha * (n : ℤ) ^ 2 + F.beta * (n : ℤ) + F.gamma).natAbs

/-- Positivity $0 < \eta$ of `F.eta`. -/
theorem eta_pos (F : CFFamily) : 0 < F.eta := by have := F.q_pos; rw [eta]; omega
/-- Square relation $\alpha = \eta^2$. -/
theorem alpha_eq_eta_sq (F : CFFamily) : F.alpha = F.eta ^ 2 := rfl

lemma q_sq_mul_gamma (F : CFFamily) :
    (F.q : ℤ) ^ 2 * F.gamma = ((F.q : ℤ) * F.mu + F.R) ^ 2 - 1 := by
  obtain ⟨k, hk⟩ : (F.q : ℤ) ∣ (2 * F.R * F.mu + F.S) := by
    obtain ⟨k, hk⟩ := F.muOne_cong_Q; exact ⟨k - 4 * F.R, by rw [mu]; linear_combination hk⟩
  have hid : ((F.q : ℤ) * F.mu + F.R) ^ 2 - 1 = (F.q : ℤ) ^ 2 * (F.mu ^ 2 + k) := by
    linear_combination -F.det_eq_neg_one + (F.q : ℤ) * hk
  rw [gamma, hid, Int.mul_ediv_cancel_left _ (by have := F.q_pos; positivity)]

/-- Discriminant identity $\beta^2 - 4 \alpha \gamma = 16$. -/
theorem discr_eq (F : CFFamily) : F.beta ^ 2 - 4 * F.alpha * F.gamma = 16 := by
  have h1 : 4 * F.alpha * F.gamma = 16 * ((F.q : ℤ) ^ 2 * F.gamma) := by rw [alpha, eta]; ring
  rw [h1, F.q_sq_mul_gamma, beta]; ring

/-- Positivity $1 \le z(n)$ for all $n \ge 1$. -/
theorem z_pos (F : CFFamily) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ F.z n := by
  have hq := F.q_pos; have hmu := F.muOne_bounds
  have hnZ : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hval : 1 ≤ F.eta * (n : ℤ) + F.mu := by rw [eta, mu]; nlinarith
  rw [z]; omega

/-- Linear formula $(z(n) : \mathbb{Z}) = \eta n + \mu$ for all $n \ge 1$. -/
theorem z_eq (F : CFFamily) {n : ℕ} (hn : 1 ≤ n) :
    (F.z n : ℤ) = F.eta * (n : ℤ) + F.mu := by
  have hq := F.q_pos; have hmu := F.muOne_bounds
  have hnZ : (1 : ℤ) ≤ n := by exact_mod_cast hn
  exact Int.natAbs_of_nonneg (by rw [eta, mu]; nlinarith)

/-- Linear polynomial formula $p(n) = 2 q^2 n + (q \mu + R)$ for $n \ge 1$. -/
lemma p_linear (F : CFFamily) {n : ℕ} (hn : 1 ≤ n) :
    F.p n = 2 * (F.q : ℤ) ^ 2 * (n : ℤ) + ((F.q : ℤ) * F.mu + F.R) := by
  rw [p, F.z_eq hn, eta]; ring

private lemma q_sq_mul_poly (F : CFFamily) {n : ℕ} (hn : 1 ≤ n) :
    (F.q : ℤ) ^ 2 * (F.alpha * (n : ℤ) ^ 2 + F.beta * (n : ℤ) + F.gamma) = (F.p n) ^ 2 - 1 := by
  rw [alpha, beta, eta, F.p_linear hn]
  linear_combination F.q_sq_mul_gamma

/-- Quadratic polynomial formula $(d(n) : \mathbb{Z}) = \alpha n^2 + \beta n + \gamma$
for all $n \ge 1$. -/
theorem d_eq (F : CFFamily) {n : ℕ} (hn : 1 ≤ n) :
    (F.d n : ℤ) = F.alpha * (n : ℤ) ^ 2 + F.beta * (n : ℤ) + F.gamma := by
  have hp_ge : 2 ≤ F.p n := by
    have hq := F.q_pos; have hz := F.z_pos hn; have hR := F.R_pos; rw [p]; nlinarith
  have hmul := F.q_sq_mul_poly hn
  have hq2_pos : (0 : ℤ) < (F.q : ℤ) ^ 2 := by have := F.q_pos; positivity
  exact Int.natAbs_of_nonneg (by nlinarith)

/-- Pell identity $p(n)^2 - d(n) q^2 = 1$ for all $n \ge 1$. -/
theorem pell_eq (F : CFFamily) {n : ℕ} (hn : 1 ≤ n) :
    (F.p n) ^ 2 - (F.d n : ℤ) * (F.q : ℤ) ^ 2 = 1 := by
  have h := F.q_sq_mul_poly hn; rw [← F.d_eq hn] at h; linear_combination -h

/-- Signed Pell solution witness for `(F.d n, F.p n, F.q)`. -/
theorem isSignedPellSolution (F : CFFamily) {n : ℕ} (hn : 1 ≤ n) :
    Pell.IsSignedPellSolution (F.d n) (F.p n) F.q := Or.inl (F.pell_eq hn)

/-- Quadratic norm $1$ of $\langle p(n), q \rangle \in \mathbb{Z}[\sqrt{d(n)}]$ for $n \ge 1$. -/
theorem norm_zsqrtd (F : CFFamily) {n : ℕ} (hn : 1 ≤ n) :
    QuadraticAlgebra.norm (⟨F.p n, (F.q : ℤ)⟩ : QuadraticAlgebra ℤ (F.d n : ℤ) 0) = 1 := by
  rw [QuadraticAlgebra.norm_def]; linear_combination F.pell_eq hn

/-- Unit witness for $\langle p(n), q \rangle \in \mathbb{Z}[\sqrt{d(n)}]^\times$ for $n \ge 1$. -/
theorem isUnit_zsqrtd (F : CFFamily) {n : ℕ} (hn : 1 ≤ n) :
    IsUnit (⟨F.p n, (F.q : ℤ)⟩ : QuadraticAlgebra ℤ (F.d n : ℤ) 0) := by
  refine ⟨⟨⟨F.p n, (F.q : ℤ)⟩, ⟨F.p n, -(F.q : ℤ)⟩, ?_, ?_⟩, rfl⟩ <;>
    (ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]) <;>
    [linear_combination F.pell_eq hn; ring; linear_combination F.pell_eq hn; ring]

/-- Evenness of `F.p n` for all $n \ge 1$. -/
lemma p_even (F : CFFamily) {n : ℕ} (hn : 1 ≤ n) : Even (F.p n) := by
  obtain ⟨kq, hkq⟩ := F.q_odd; rw [← F.q_coe] at hkq
  have hz_mod : (F.z n : ℤ) % 2 = F.R % 2 := by
    rw [F.z_eq hn, eta, mu]; have := F.muOne_mod_two
    rw [show 2 * (F.q : ℤ) * (n : ℤ) + (F.muOne - 2 * (F.q : ℤ)) =
      F.muOne + 2 * ((F.q : ℤ) * (n : ℤ) - (F.q : ℤ)) by ring]; omega
  rw [Int.even_iff, p, hkq, Int.add_emod, Int.mul_emod, show (2 * kq + 1) % 2 = 1 by omega,
    one_mul, Int.emod_emod, hz_mod]; omega

/-- Congruence $d(n) \equiv 3 \pmod 4$ for all $n \ge 1$. -/
theorem d_mod_four (F : CFFamily) {n : ℕ} (hn : 1 ≤ n) : F.d n % 4 = 3 := by
  obtain ⟨kp, hkp⟩ := F.p_even hn; obtain ⟨kq, hkq⟩ := F.q_odd_nat; zify at hkq
  have hp2 : (F.p n) ^ 2 % 4 = 0 := by rw [hkp]; ring_nf; omega
  have hq2 : (F.q : ℤ) ^ 2 % 4 = 1 := by rw [hkq]; ring_nf; omega
  have hpell := F.pell_eq hn
  have h1 : ((F.d n : ℤ) % 4 * ((F.q : ℤ) ^ 2 % 4)) % 4 = 3 := by rw [← Int.mul_emod]; omega
  rw [hq2, mul_one] at h1; omega

/-- Lower bound $2 \le d(n)$ for all $n \ge 1$. -/
theorem two_le_d (F : CFFamily) {n : ℕ} (hn : 1 ≤ n) : 2 ≤ F.d n := by
  have := F.d_mod_four hn; omega

/-- Unit witness in $\mathcal{O}_{\mathbb{Q}(\sqrt{d(n)})}^\times$ via
`QuadraticAlgebra.ringOfIntegersEquiv` whenever $d(n)$ is squarefree ($n \ge 1$). -/
theorem isUnit_ringOfIntegers (F : CFFamily) {n : ℕ} (hn : 1 ≤ n)
    (hsf : Squarefree (F.d n : ℤ)) :
    let inst : Fact (¬ IsSquare (F.d n : ℤ)) := ⟨fun ⟨u, hu⟩ ↦ by
      have h2 := F.two_le_d hn
      rcases Int.isUnit_iff.mp (hsf u (by rw [hu])) with rfl | rfl <;> omega⟩
    have hd4 : (F.d n : ℤ) % 4 ≠ 1 := by have := F.d_mod_four hn; omega
    let e := @QuadraticAlgebra.ringOfIntegersEquiv (F.d n : ℤ) inst hsf hd4
    IsUnit (e.symm ⟨F.p n, (F.q : ℤ)⟩) := by
  dsimp only; exact RingHom.isUnit_map (RingEquiv.toRingHom _) (F.isUnit_zsqrtd hn)

/-- Periodic CF $\sqrt{d(n)} = [z(n); \overline{a_1, \dots, a_{t-1}, 2z(n)}]$ for $n \ge 1$. -/
theorem hasPeriodicSqrtCF (F : CFFamily) {n : ℕ} (hn : 1 ≤ n) (hnsq : ¬ IsSquare (F.d n)) :
    HasPeriodicSqrtCF F.a (F.d n) (F.z n) := by
  rw [hasPeriodicSqrtCF_iff_quadratic F.a_pos F.a_symm (F.z_pos hn) hnsq]
  apply mul_left_cancel₀ (by have := F.q_pos; omega : (F.q : ℤ) ≠ 0)
  rw [← F.q_coe]; change (F.q : ℤ) * ((F.q : ℤ) * (F.d n : ℤ)) =
    (F.q : ℤ) * ((F.q : ℤ) * (F.z n : ℤ) ^ 2 + 2 * F.R * (F.z n : ℤ) + F.S)
  have hp := F.pell_eq hn; rw [p] at hp; linear_combination -hp - F.det_eq_neg_one

/-- Completeness of `F.d n` and `F.z n`: every solution $(d, z)$ of
$\sqrt{d} = [z; \overline{a_1, \dots, a_{t-1}, 2z}]$ with $z \ge 1$, $d$ nonsquare, and
$d \equiv 2 \text{ or } 3 \pmod 4$ equals `(F.d n, F.z n)` for some $n \ge 1$, with
$d \equiv 3 \pmod 4$. -/
theorem eq_d_z_of_hasPeriodicSqrtCF (F : CFFamily) {d z : ℕ} (hz : 1 ≤ z)
    (hnsq : ¬ IsSquare d) (hd4 : d % 4 = 2 ∨ d % 4 = 3)
    (hcf : HasPeriodicSqrtCF F.a d z) :
    ∃ n : ℕ, 1 ≤ n ∧ d = F.d n ∧ z = F.z n ∧ d % 4 = 3 := by
  have hq := (hasPeriodicSqrtCF_iff_quadratic F.a_pos F.a_symm hz hnsq).mp hcf
  set Q : ℤ := (F.q : ℤ)
  have hq' : Q * (d : ℤ) = Q * (z : ℤ) ^ 2 + 2 * F.R * (z : ℤ) + F.S := by
    change qSeq F.a F.a.length * (d : ℤ) = _ at hq; rw [← F.q_coe] at hq; exact hq
  have hPsq : Q ^ 2 * (d : ℤ) = (Q * (z : ℤ) + F.R) ^ 2 - 1 := by
    linear_combination Q * hq' + F.det_eq_neg_one
  obtain ⟨kq, hkq⟩ := F.q_odd_nat
  have hQ_mod2 : Q % 2 = 1 := by dsimp [Q]; omega
  have hQ_sq4 : Q ^ 2 % 4 = 1 := by dsimp [Q]; rw [hkq]; push_cast; ring_nf; omega
  have hP_even : Even (Q * (z : ℤ) + F.R) := by
    rcases Int.even_or_odd (Q * (z : ℤ) + F.R) with h | ⟨m, hm⟩
    · exact h
    · exfalso; have hP2 : (Q * (z : ℤ) + F.R) ^ 2 % 4 = 1 := by rw [hm]; ring_nf; omega
      have h04 : (Q ^ 2 * (d : ℤ)) % 4 = 0 := by omega
      rw [Int.mul_emod, hQ_sq4, one_mul, Int.emod_emod] at h04; omega
  obtain ⟨m, hm⟩ := hP_even
  have hd_mod4 : d % 4 = 3 := by
    have hP2 : (Q * (z : ℤ) + F.R) ^ 2 % 4 = 0 := by rw [hm]; ring_nf; omega
    have h34 : (Q ^ 2 * (d : ℤ)) % 4 = 3 := by omega
    rw [Int.mul_emod, hQ_sq4, one_mul, Int.emod_emod] at h34; omega
  have hdvd2 : (2 : ℤ) ∣ ((z : ℤ) - F.muOne) := by
    have hP_mod2 : (Q * (z : ℤ) + F.R) % 2 = 0 := Int.even_iff.mp ⟨m, hm⟩
    have hz_mod : (z : ℤ) % 2 = F.R % 2 := by
      rw [Int.add_emod, Int.mul_emod, hQ_mod2, one_mul, Int.emod_emod] at hP_mod2; omega
    have hz_mu : (z : ℤ) % 2 = F.muOne % 2 := hz_mod.trans F.muOne_mod_two.symm
    exact Int.dvd_of_emod_eq_zero (by omega)
  have hcop2Q : IsCoprime (2 : ℤ) Q := ⟨-(kq : ℤ), 1, by dsimp [Q]; rw [hkq]; push_cast; ring⟩
  have hdvdQ : Q ∣ ((z : ℤ) - F.muOne) := by
    obtain ⟨c1, hc1⟩ : Q ∣ (2 * F.R * (z : ℤ) + F.S) :=
      ⟨(d : ℤ) - (z : ℤ) ^ 2, by linear_combination -hq'⟩
    obtain ⟨c2, hc2⟩ := F.muOne_cong_Q
    have hcopRQ : IsCoprime F.R Q := ⟨F.R, -F.S, by linear_combination -F.det_eq_neg_one⟩
    exact (hcop2Q.mul_left hcopRQ).symm.dvd_of_dvd_mul_left
      ⟨c1 - c2, by linear_combination hc1 - hc2⟩
  obtain ⟨k, hk⟩ : (2 * Q) ∣ ((z : ℤ) - F.muOne) := hcop2Q.mul_dvd hdvd2 hdvdQ
  have hQ_pos : (0 : ℤ) < Q := by dsimp [Q]; exact_mod_cast F.q_pos
  have hk_nn : 0 ≤ k := by have := F.muOne_bounds.2; nlinarith
  set n : ℕ := (k + 1).toNat; have hn1 : 1 ≤ n := by omega
  have hnZ : (n : ℤ) = k + 1 := Int.toNat_of_nonneg (by omega)
  have hz_eq : z = F.z n := by
    exact_mod_cast (by
      rw [F.z_eq hn1, eta, mu, hnZ]; dsimp [Q] at hk ⊢; linear_combination hk :
      (z : ℤ) = (F.z n : ℤ))
  have hd_eq : d = F.d n := by
    have hpell := F.pell_eq hn1
    have hmul : Q ^ 2 * (d : ℤ) = Q ^ 2 * (F.d n : ℤ) := by
      rw [hPsq, hz_eq]; dsimp [Q]; rw [← p]; linear_combination hpell
    exact_mod_cast mul_left_cancel₀ (by positivity : Q ^ 2 ≠ 0) hmul
  exact ⟨n, hn1, hd_eq, hz_eq, hd_mod4⟩

private lemma coprime_of_sq_sub_mul_sq {a b d s : ℤ} (h : a ^ 2 - d * b ^ 2 = s)
    (hs : s = 1 ∨ s = -1) : Nat.Coprime a.natAbs b.natAbs := by
  refine Nat.coprime_of_dvd fun p hp hpa hpb ↦ ?_
  obtain ⟨ua, hua⟩ := Int.natCast_dvd.mpr hpa; obtain ⟨ub, hub⟩ := Int.natCast_dvd.mpr hpb
  rw [hua, hub] at h
  have hdvd : (p : ℤ) ∣ s := ⟨(p : ℤ) * ua ^ 2 - d * (p : ℤ) * ub ^ 2, by linear_combination -h⟩
  rcases hs with rfl | rfl
  · exact hp.not_dvd_one (by exact_mod_cast hdvd)
  · exact hp.not_dvd_one (by exact_mod_cast Int.dvd_neg.mp hdvd)

private lemma sqrt_sub_rat_lt (d x' y' : ℕ) (hd : 2 ≤ d) (hy' : 1 ≤ y')
    (hpell : (x' : ℤ) ^ 2 - (d : ℤ) * (y' : ℤ) ^ 2 = 1) :
    |Real.sqrt d - (((x' : ℚ) / (y' : ℚ) : ℚ) : ℝ)| <
      1 / (2 * (((x' : ℚ) / (y' : ℚ)).den : ℝ) ^ 2) := by
  have hd_posR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsqrt_gt : (1 : ℝ) < Real.sqrt d := by
    rw [Real.lt_sqrt (by norm_num)]; exact_mod_cast (by omega : 1 < d)
  have hy'R : (0 : ℝ) < y' := by exact_mod_cast hy'
  have hsq : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt hd_posR.le
  have hx'_gt : (y' : ℝ) * Real.sqrt d < x' := by
    have hx'_posR : 0 < (x' : ℝ) := by exact_mod_cast (by nlinarith : 0 < x')
    rw [← abs_of_pos hx'_posR,
      ← abs_of_pos (mul_pos hy'R (Real.sqrt_pos.mpr hd_posR)), ← sq_lt_sq, mul_pow, hsq]
    exact_mod_cast (by linear_combination -hpell : (y' : ℤ) ^ 2 * (d : ℤ) < (x' : ℤ) ^ 2)
  have hsub : (((x' : ℚ) / (y' : ℚ) : ℚ) : ℝ) - Real.sqrt d =
      1 / ((y' : ℝ) * ((x' : ℝ) + (y' : ℝ) * Real.sqrt d)) := by
    push_cast; field_simp [hy'R.ne', show (x' : ℝ) + (y' : ℝ) * Real.sqrt d ≠ 0 by positivity]
    calc ((x' : ℝ) - (y' : ℝ) * Real.sqrt d) * ((x' : ℝ) + (y' : ℝ) * Real.sqrt d)
        = (x' : ℝ) ^ 2 - (y' : ℝ) ^ 2 * Real.sqrt d ^ 2 := by ring
      _ = 1 := by
        rw [hsq]; linear_combination (by exact_mod_cast hpell :
          (x' : ℝ) ^ 2 - (d : ℝ) * (y' : ℝ) ^ 2 = 1)
  rw [abs_sub_comm, hsub, abs_of_pos (by positivity)]
  have hden_le : (((x' : ℚ) / (y' : ℚ)).den : ℝ) ≤ y' := by
    exact_mod_cast Nat.le_of_dvd hy'
      (Int.natCast_dvd.mp (by simpa [Rat.divInt_eq_div] using Rat.den_dvd x' y'))
  have hden_pos : (0 : ℝ) < ((x' : ℚ) / (y' : ℚ)).den := by
    exact_mod_cast Nat.pos_of_ne_zero (Rat.den_nz _)
  have hden_sq : (((x' : ℚ) / (y' : ℚ)).den : ℝ) ^ 2 ≤ (y' : ℝ) ^ 2 := by nlinarith
  exact one_div_lt_one_div_of_lt (by positivity)
    (by nlinarith [mul_pos hy'R (zero_lt_one.trans hsqrt_gt)])

private lemma gcf_of_contsAux_int (a : List ℕ) (ha_pos : ∀ x ∈ a, 0 < x)
    (z : ℕ) (hz : 1 ≤ z) (d : ℕ) (hcf : HasPeriodicSqrtCF a d z) :
    ∀ j : ℕ, ∃ A B : ℤ,
      (GenContFract.of (Real.sqrt d)).contsAux j = ⟨(A : ℝ), (B : ℝ)⟩ ∧
        0 ≤ A ∧ 0 ≤ B ∧ (1 ≤ j → 0 < A ∧ 0 < B) ∧
        (1 ≤ j → j ≤ a.length + 1 → B = qSeq a ((j : ℤ) - 1))
  | 0 => ⟨1, 0, by simp, by omega, by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  | 1 => ⟨z, 1, by rw [GenContFract.first_contAux_eq_h_one, hcf.2.1]; simp,
      by omega, by omega, fun _ ↦ ⟨by exact_mod_cast hz, by omega⟩, fun _ _ ↦ by simp⟩
  | j + 2 => by
    obtain ⟨A1, B1, h1, _, _, hpos1, hq1⟩ := gcf_of_contsAux_int a ha_pos z hz d hcf (j + 1)
    obtain ⟨A0, B0, h0, hA0, hB0, _, _⟩ := gcf_of_contsAux_int a ha_pos z hz d hcf j
    set c : ℕ := (a ++ [2 * z])[j % (a.length + 1)]!
    have hrec := GenContFract.contsAux_recurrence (hcf.2.2 j) h0 h1
    obtain ⟨hA1, hB1⟩ := hpos1 (by omega)
    have hc_pos : (1 : ℤ) ≤ c := by
      have hmem : c ∈ a ++ [2 * z] := by simp [c, Nat.mod_lt _ (Nat.succ_pos _)]
      rcases List.mem_append.mp hmem with ha_mem | hz_mem
      · exact_mod_cast ha_pos c ha_mem
      · simp only [List.mem_singleton] at hz_mem; omega
    refine ⟨(c : ℤ) * A1 + A0, (c : ℤ) * B1 + B0, ?_, by nlinarith, by nlinarith,
      fun _ ↦ ⟨by nlinarith, by nlinarith⟩, fun _ hj_le ↦ ?_⟩
    · rw [hrec]; simp [c, mul_comm]
    · have hj_lt : j < a.length := by omega
      have hc_eq : c = a[j]! := by
        dsimp [c]; rw [Nat.mod_eq_of_lt (by omega)]
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hj_lt]
      have hB1_eq : B1 = qSeq a j := by
        simpa [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega] using hq1 (by omega) (by omega)
      have hB0_eq : B0 = qSeq a ((j : ℤ) - 1) := by
        rcases eq_or_ne j 0 with rfl | hj0
        · simp at h0; simp [show B0 = 0 by exact_mod_cast h0.2.symm]
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
          obtain ⟨_, B0', h0', _, _, _, hq0⟩ := gcf_of_contsAux_int a ha_pos z hz d hcf (k + 1)
          have hBB : B0 = B0' := by
            have h1' : (⟨(A0 : ℝ), (B0 : ℝ)⟩ : GenContFract.Pair ℝ) = ⟨_, (B0' : ℝ)⟩ :=
              h0.symm.trans h0'
            exact_mod_cast (GenContFract.Pair.mk.inj h1').2
          rw [hBB]; exact (hq0 (by omega) (by omega)).trans (by simp)
      rw [show ((j + 2 : ℕ) : ℤ) - 1 = ((j + 1 : ℕ) : ℤ) by omega, qSeq_nat_succ,
        hc_eq, hB1_eq, hB0_eq]

private lemma gcf_nums_dens_of_contsAux {v : ℝ} {k : ℕ} {A B : ℤ}
    (h : (GenContFract.of v).contsAux (k + 1) = ⟨(A : ℝ), (B : ℝ)⟩) :
    (GenContFract.of v).nums k = (A : ℝ) ∧ (GenContFract.of v).dens k = (B : ℝ) := by
  rw [GenContFract.num_eq_conts_a, GenContFract.den_eq_conts_b,
    GenContFract.nth_cont_eq_succ_nth_contAux, h]; exact ⟨rfl, rfl⟩

private lemma stream_eq_some_of_irrational {v : ℝ} (hv : Irrational v) :
    ∀ k : ℕ, ∃ ifp : GenContFract.IntFractPair ℝ,
      GenContFract.IntFractPair.stream v k = some ifp ∧ ifp.fr ≠ 0
  | 0 => ⟨GenContFract.IntFractPair.of v, rfl, fract_ne_zero_of_irrational hv⟩
  | k + 1 => by
    obtain ⟨ifp, hk, hfr⟩ := stream_eq_some_of_irrational hv k
    refine ⟨GenContFract.IntFractPair.of ifp.fr⁻¹,
      GenContFract.IntFractPair.stream_succ_of_some hk hfr, ?_⟩
    have heq : iterFractInv v (k + 1) = ifp.fr⁻¹ := by
      induction k generalizing v with
      | zero => simp only [GenContFract.IntFractPair.stream, Option.some.injEq] at hk; subst hk; rfl
      | succ k ih =>
        rw [GenContFract.IntFractPair.stream_succ (fract_ne_zero_of_irrational hv)] at hk
        rw [iterFractInv_add_one]; exact ih (irrational_iterFractInv hv 1) hk
    exact fract_ne_zero_of_irrational (heq ▸ irrational_iterFractInv hv (k + 1))

private lemma pell_complete_quotient_eq (d k : ℕ) (v s : ℝ) (hv_sq : v ^ 2 = (d : ℝ))
    (Akm1 Bkm1 Ak Bk : ℤ) (hAk_pell : Ak ^ 2 - (d : ℤ) * Bk ^ 2 = 1)
    (hdet_pred : Akm1 * Bk - Bkm1 * Ak = (-1) ^ k)
    (hden_ex : s * (Bk : ℝ) + (Bkm1 : ℝ) ≠ 0) (hsum_pos : (Ak : ℝ) + (Bk : ℝ) * v ≠ 0)
    (hexact : v = (s * (Ak : ℝ) + (Akm1 : ℝ)) / (s * (Bk : ℝ) + (Bkm1 : ℝ))) :
    let Mk : ℤ := (d : ℤ) * Bkm1 * Bk - Akm1 * Ak
    s = (Mk : ℝ) + (-1 : ℝ) ^ (k + 1) * v ∧
    (Mk : ℝ) - (-1 : ℝ) ^ (k + 1) * v =
      -((Akm1 : ℝ) + (Bkm1 : ℝ) * v) / ((Ak : ℝ) + (Bk : ℝ) * v) := by
  intro Mk
  have hdetR : (Akm1 : ℝ) * (Bk : ℝ) - (Bkm1 : ℝ) * (Ak : ℝ) = (-1 : ℝ) ^ k := by
    exact_mod_cast hdet_pred
  have hMkR : (Mk : ℝ) = (d : ℝ) * (Bkm1 : ℝ) * (Bk : ℝ) - (Akm1 : ℝ) * (Ak : ℝ) := by
    dsimp [Mk]; push_cast; ring
  have hpow_sgn : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
  have hAkR : (Ak : ℝ) ^ 2 - (d : ℝ) * (Bk : ℝ) ^ 2 = 1 := by exact_mod_cast hAk_pell
  refine ⟨?_, ?_⟩
  · have h1 : s * ((Ak : ℝ) - (Bk : ℝ) * v) = (Bkm1 : ℝ) * v - (Akm1 : ℝ) := by
      linear_combination -((eq_div_iff hden_ex).mp hexact)
    have h2 : ((Ak : ℝ) - (Bk : ℝ) * v) * ((Ak : ℝ) + (Bk : ℝ) * v) = 1 := by
      calc ((Ak : ℝ) - (Bk : ℝ) * v) * ((Ak : ℝ) + (Bk : ℝ) * v)
            = (Ak : ℝ) ^ 2 - (Bk : ℝ) ^ 2 * v ^ 2 := by ring
        _ = 1 := by rw [hv_sq]; linear_combination hAkR
    calc s = (s * ((Ak : ℝ) - (Bk : ℝ) * v)) * ((Ak : ℝ) + (Bk : ℝ) * v) := by
          rw [mul_assoc, h2, mul_one]
      _ = ((Bkm1 : ℝ) * v - (Akm1 : ℝ)) * ((Ak : ℝ) + (Bk : ℝ) * v) := by rw [h1]
      _ = (Bkm1 : ℝ) * (Bk : ℝ) * v ^ 2 - (Akm1 : ℝ) * (Ak : ℝ) -
            ((Akm1 : ℝ) * (Bk : ℝ) - (Bkm1 : ℝ) * (Ak : ℝ)) * v := by ring
      _ = (Mk : ℝ) + (-1 : ℝ) ^ (k + 1) * v := by rw [hv_sq, hdetR, hMkR, hpow_sgn]; ring
  · rw [eq_div_iff hsum_pos, hMkR, hpow_sgn, ← hdetR]
    linear_combination -((Akm1 : ℝ) + (Bkm1 : ℝ) * v) * hAkR +
      ((Akm1 : ℝ) * (Bk : ℝ) ^ 2 - (Bkm1 : ℝ) * (Ak : ℝ) * (Bk : ℝ)) * hv_sq

/-- Repaired fundamental unit criterion: if $n \ge 1$, $d(n)$ is nonsquare, and every partial
denominator $a_i$ satisfies $a_i < 2 z(n)$, then $(p(n), q)$ is the fundamental solution to
$x^2 - d(n) y^2 = 1$. -/
theorem isFundamental_of_lt (F : CFFamily) {n : ℕ} (hn : 1 ≤ n) (hnsq : ¬ IsSquare (F.d n))
    (hmax : ∀ x ∈ F.a, x < 2 * F.z n) :
    ∃ h : (F.p n) ^ 2 - (F.d n : ℤ) * (F.q : ℤ) ^ 2 = 1,
      Pell.IsFundamental (Pell.Solution₁.mk (F.p n) (F.q : ℤ) h) := by
  have hpell := F.pell_eq hn; have hcf := F.hasPeriodicSqrtCF hn hnsq
  have hd2 := F.two_le_d hn; have hq_pos := F.q_pos; have hz_pos := F.z_pos hn
  have hp_gt : 1 < F.p n := by have hR := F.R_pos; rw [p]; nlinarith
  refine ⟨hpell, hp_gt, by simp [hq_pos], fun {b} hb ↦ ?_⟩
  simp only [Pell.Solution₁.x_mk]
  set x' : ℕ := b.x.natAbs; set y' : ℕ := b.y.natAbs
  have hx'_eq : (x' : ℤ) = b.x := Int.natAbs_of_nonneg (by omega)
  have hy'_eq : (y' : ℤ) = |b.y| := by simp [y']
  have hy'_pos : 1 ≤ y' := by have := Pell.Solution₁.y_ne_zero_of_one_lt_x hb; omega
  have hbpell : (x' : ℤ) ^ 2 - (F.d n : ℤ) * (y' : ℤ) ^ 2 = 1 := by
    rw [hx'_eq, hy'_eq, sq_abs]; exact b.prop
  have hcop : Nat.Coprime x' y' := by
    simpa [x', y'] using coprime_of_sq_sub_mul_sq b.prop (Or.inl rfl)
  obtain ⟨k, hk⟩ := Real.exists_convs_eq_rat (sqrt_sub_rat_lt (F.d n) x' y' hd2 hy'_pos hbpell)
  set g := GenContFract.of (Real.sqrt (F.d n))
  obtain ⟨Ak, Bk, hk_conts, _, _, hk_pos, _⟩ :=
    gcf_of_contsAux_int F.a F.a_pos (F.z n) hz_pos (F.d n) hcf (k + 1)
  obtain ⟨Ak1, Bk1, hk1_conts, _, _, _, _⟩ :=
    gcf_of_contsAux_int F.a F.a_pos (F.z n) hz_pos (F.d n) hcf (k + 2)
  obtain ⟨hnums_k, hdens_k⟩ := gcf_nums_dens_of_contsAux hk_conts
  obtain ⟨hnums_k1, hdens_k1⟩ := gcf_nums_dens_of_contsAux hk1_conts
  obtain ⟨hAk_pos, hBk_pos⟩ := hk_pos (by omega)
  have hnot_term : ¬ g.TerminatedAt k := by
    rw [GenContFract.terminatedAt_iff_s_none, hcf.2.2 k]; simp
  have hdet_gcf := SimpContFract.determinant (s := SimpContFract.of (Real.sqrt (F.d n))) hnot_term
  change g.nums k * g.dens (k + 1) - g.dens k * g.nums (k + 1) = (-1) ^ (k + 1) at hdet_gcf
  rw [hnums_k, hdens_k, hnums_k1, hdens_k1] at hdet_gcf
  have hdet_int : Ak * Bk1 - Bk * Ak1 = (-1) ^ (k + 1) := by exact_mod_cast hdet_gcf
  have hcop_AB : Nat.Coprime Ak.natAbs Bk.natAbs := by
    refine Nat.coprime_of_dvd fun p hp hpA hpB ↦ ?_
    obtain ⟨uA, huA⟩ := Int.natCast_dvd.mpr hpA; obtain ⟨uB, hub⟩ := Int.natCast_dvd.mpr hpB
    have hdvd : (p : ℤ) ∣ (-1 : ℤ) ^ (k + 1) :=
      ⟨uA * Bk1 - uB * Ak1, by rw [← hdet_int, huA, hub]; ring⟩
    rcases neg_one_pow_eq_or ℤ (k + 1) with h1 | h1 <;> rw [h1] at hdvd
    · exact hp.not_dvd_one (by exact_mod_cast hdvd)
    · exact hp.not_dvd_one (by exact_mod_cast Int.dvd_neg.mp hdvd)
  have hratio : (Ak : ℝ) / (Bk : ℝ) = (x' : ℝ) / (y' : ℝ) := by
    rw [← hnums_k, ← hdens_k, ← GenContFract.conv_eq_num_div_den, hk]; push_cast; rfl
  have hy'_neR : (y' : ℝ) ≠ 0 := by exact_mod_cast (by omega : y' ≠ 0)
  have hcross_int : Ak * (y' : ℤ) = (x' : ℤ) * Bk := by
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast hBk_pos.ne') hy'_neR).mp hratio
  have hcross_nat : Ak.natAbs * y' = x' * Bk.natAbs := by
    zify [Int.natAbs_of_nonneg hAk_pos.le, Int.natAbs_of_nonneg hBk_pos.le]; exact hcross_int
  have hBk_eq_y' : Bk = (y' : ℤ) := by
    have hnat : Bk.natAbs = y' := Nat.dvd_antisymm
      (hcop_AB.symm.dvd_of_dvd_mul_left ⟨x', by linarith⟩)
      (hcop.symm.dvd_of_dvd_mul_left ⟨Ak.natAbs, by linarith⟩)
    rw [← Int.natAbs_of_nonneg hBk_pos.le, hnat]
  have hAk_eq_x' : Ak = (x' : ℤ) := by
    have hy'_neZ : (y' : ℤ) ≠ 0 := by omega
    exact mul_right_cancel₀ hy'_neZ (by simpa [hBk_eq_y'] using hcross_int)
  have hk_ge_m : F.a.length ≤ k := by
    by_contra! hk_lt
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [GenContFract.first_contAux_eq_h_one, hcf.2.1] at hk_conts
      simp only [GenContFract.Pair.mk.injEq] at hk_conts
      have hAk0 : Ak = F.z n := by exact_mod_cast hk_conts.1.symm
      have hBk0 : Bk = 1 := by exact_mod_cast hk_conts.2.symm
      rw [← hAk_eq_x', hAk0, ← hBk_eq_y', hBk0] at hbpell
      have hleR : (F.z n : ℝ) ≤ Real.sqrt (F.d n) := by
        have hfl0 := Int.floor_le (Real.sqrt (F.d n))
        rw [hcf.1, Int.cast_natCast] at hfl0; exact hfl0
      have hsq_le : (F.z n : ℤ) ^ 2 ≤ F.d n := by
        exact_mod_cast (show ((F.z n : ℤ) : ℝ) ^ 2 ≤ ((F.d n : ℤ) : ℝ) by
          have : (F.z n : ℝ) ^ 2 ≤ Real.sqrt (F.d n) ^ 2 := by
            nlinarith [show (0 : ℝ) ≤ F.z n by positivity]
          rw [Real.sq_sqrt (Nat.cast_nonneg _)] at this; exact_mod_cast this)
      omega
    · obtain ⟨Akm1, Bkm1, hkm1_conts, _, _, hkm1_pos, _⟩ :=
        gcf_of_contsAux_int F.a F.a_pos (F.z n) hz_pos (F.d n) hcf k
      obtain ⟨hAkm1_pos, hBkm1_pos⟩ := hkm1_pos (by omega)
      have hv_irr : Irrational (Real.sqrt (F.d n)) := irrational_sqrt_nat hnsq
      obtain ⟨ifp, hstream, hfr⟩ := stream_eq_some_of_irrational hv_irr k
      have hexact := GenContFract.compExactValue_correctness_of_stream_eq_some hstream
      dsimp only [GenContFract.compExactValue] at hexact
      split_ifs at hexact with h0; · exact absurd h0 hfr
      simp only [GenContFract.nextConts, GenContFract.nextNum, GenContFract.nextDen,
        hkm1_conts, hk_conts, one_mul] at hexact
      set s := ifp.fr⁻¹
      have hs_gt : 1 < s := by
        have h01 := GenContFract.IntFractPair.nth_stream_fr_nonneg_lt_one hstream
        exact one_lt_inv_iff₀.mpr ⟨lt_of_le_of_ne h01.1 hfr.symm, h01.2⟩
      have hnot_term_pred : ¬ g.TerminatedAt (k - 1) := by
        rw [GenContFract.terminatedAt_iff_s_none, hcf.2.2 (k - 1)]; simp
      have hdet_pred :=
        SimpContFract.determinant (s := SimpContFract.of (Real.sqrt (F.d n))) hnot_term_pred
      have hkm1_eq : (k - 1) + 1 = k := by omega
      change g.nums (k - 1) * g.dens ((k - 1) + 1) -
        g.dens (k - 1) * g.nums ((k - 1) + 1) = (-1) ^ ((k - 1) + 1) at hdet_pred
      obtain ⟨hnums_km1, hdens_km1⟩ := gcf_nums_dens_of_contsAux (hkm1_eq ▸ hkm1_conts)
      rw [hkm1_eq, hnums_km1, hdens_km1, hnums_k, hdens_k] at hdet_pred
      have hdet_pred_int : Akm1 * Bk - Bkm1 * Ak = (-1) ^ k := by exact_mod_cast hdet_pred
      have hAk_pell : Ak ^ 2 - (F.d n : ℤ) * Bk ^ 2 = 1 := by
        rw [hAk_eq_x', hBk_eq_y']; exact hbpell
      set v := Real.sqrt (F.d n)
      have hv_pos : 0 < v := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < F.d n))
      obtain ⟨hs_eq, hconj⟩ := pell_complete_quotient_eq (F.d n) k v s
        (Real.sq_sqrt (Nat.cast_nonneg (F.d n))) Akm1 Bkm1 Ak Bk hAk_pell hdet_pred_int
        (by positivity) (by positivity) hexact
      set Mk : ℤ := (F.d n : ℤ) * Bkm1 * Bk - Akm1 * Ak
      have hAB_lt : (Akm1 : ℝ) + (Bkm1 : ℝ) * v < (Ak : ℝ) + (Bk : ℝ) * v := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        set c' : ℕ := (F.a ++ [2 * F.z n])[k' % (F.a.length + 1)]!
        obtain ⟨Akm2, Bkm2, hkm2_conts, _, hBkm2_nn, hkm2_pos, _⟩ :=
          gcf_of_contsAux_int F.a F.a_pos (F.z n) hz_pos (F.d n) hcf k'
        have hrec' :=
          (GenContFract.contsAux_recurrence (hcf.2.2 k') hkm2_conts hkm1_conts).symm.trans hk_conts
        simp only [GenContFract.Pair.mk.injEq] at hrec'
        have hc'_mem : c' ∈ F.a ++ [2 * F.z n] := by
          dsimp [c']
          have hidx : k' % (F.a.length + 1) < (F.a ++ [2 * F.z n]).length := by
            simpa [List.length_append] using Nat.mod_lt k' (Nat.succ_pos F.a.length)
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
          exact List.getElem_mem hidx
        have hc'_ge : (1 : ℝ) ≤ c' := by
          rcases List.mem_append.mp hc'_mem with h1 | h2
          · exact_mod_cast F.a_pos c' h1
          · simp only [List.mem_singleton] at h2; exact_mod_cast (by omega : 1 ≤ c')
        have hAkm2_pos : (0 : ℝ) < Akm2 := by
          rcases eq_or_ne k' 0 with rfl | hk'0
          · simp at hkm2_conts; linarith
          · exact_mod_cast (hkm2_pos (by omega)).1
        have hA_lt : (Akm1 : ℝ) < (Ak : ℝ) := by
          have : (Ak : ℝ) = (c' : ℝ) * (Akm1 : ℝ) + (Akm2 : ℝ) := by simpa [c'] using hrec'.1.symm
          nlinarith [show (0 : ℝ) < Akm1 by exact_mod_cast hAkm1_pos]
        have hB_le : (Bkm1 : ℝ) ≤ (Bk : ℝ) := by
          have : (Bk : ℝ) = (c' : ℝ) * (Bkm1 : ℝ) + (Bkm2 : ℝ) := by simpa [c'] using hrec'.2.symm
          nlinarith [show (0 : ℝ) < Bkm1 by exact_mod_cast hBkm1_pos,
            show (0 : ℝ) ≤ Bkm2 by exact_mod_cast hBkm2_nn]
        nlinarith
      have hsum_pos : 0 < (Ak : ℝ) + (Bk : ℝ) * v := by positivity
      have hnum_pos : 0 < (Akm1 : ℝ) + (Bkm1 : ℝ) * v := by positivity
      have hdiv_lt : ((Akm1 : ℝ) + (Bkm1 : ℝ) * v) / ((Ak : ℝ) + (Bk : ℝ) * v) < 1 :=
        (div_lt_one hsum_pos).mpr hAB_lt
      have hdiv_pos : 0 < ((Akm1 : ℝ) + (Bkm1 : ℝ) * v) / ((Ak : ℝ) + (Bk : ℝ) * v) :=
        div_pos hnum_pos hsum_pos
      have hconj_bounds : -1 < (Mk : ℝ) - (-1 : ℝ) ^ (k + 1) * v ∧
          (Mk : ℝ) - (-1 : ℝ) ^ (k + 1) * v < 0 := by rw [hconj, neg_div]; constructor <;> linarith
      rcases Nat.even_or_odd k with hk_even | hk_odd
      · have hneg1 : (-1 : ℝ) ^ (k + 1) = -1 := by rw [pow_succ, hk_even.neg_one_pow]; ring
        rw [hneg1] at hs_eq hconj_bounds; linarith
      · rw [hk_odd.add_one.neg_one_pow, one_mul] at hs_eq hconj_bounds
        have hv_lo : (F.z n : ℝ) ≤ v := by
          have := Int.floor_le (Real.sqrt (F.d n)); rw [hcf.1, Int.cast_natCast] at this; exact this
        have hv_hi : v < (F.z n : ℝ) + 1 := by
          have := Int.lt_floor_add_one (Real.sqrt (F.d n))
          rw [hcf.1, Int.cast_natCast] at this; exact this
        have hMk_eq : Mk = (F.z n : ℤ) := by
          have h1 : (F.z n : ℤ) - 1 < Mk := by exact_mod_cast (by linarith : (F.z n : ℝ) - 1 < Mk)
          have h2 : Mk < (F.z n : ℤ) + 1 := by exact_mod_cast (by linarith : (Mk : ℝ) < F.z n + 1)
          omega
        have hs_eq' : s = (((2 * F.z n : ℕ) : ℤ) : ℝ) + (v - (F.z n : ℝ)) := by
          rw [hs_eq, hMk_eq]; push_cast; ring
        have hfl_s : ⌊s⌋ = (2 * F.z n : ℤ) := by
          rw [hs_eq', Int.floor_intCast_add,
            Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩, add_zero]
          push_cast; rfl
        have hg_s := (GenContFract.get?_of_eq_some_of_get?_intFractPair_stream_fr_ne_zero
          hstream hfr).symm.trans (hcf.2.2 k)
        have hb_eq : ((⌊s⌋ : ℤ) : ℝ) = ((F.a ++ [2 * F.z n])[k % (F.a.length + 1)]! : ℝ) := by
          simpa [s, GenContFract.IntFractPair.of] using hg_s
        simp only [hfl_s, Nat.mod_eq_of_lt (show k < F.a.length + 1 by omega),
          List.getElem!_eq_getElem?_getD, List.getElem?_append_left hk_lt] at hb_eq
        have hnat_eq : F.a[k] = 2 * F.z n := by
          exact_mod_cast (by simpa [List.getElem?_eq_getElem hk_lt] using hb_eq.symm :
            (F.a[k] : ℝ) = (2 * F.z n : ℝ))
        have hlt := hmax _ (List.getElem_mem hk_lt); omega
  obtain ⟨Am, Bm, hm_conts, _, _, _, hm_q⟩ :=
    gcf_of_contsAux_int F.a F.a_pos (F.z n) hz_pos (F.d n) hcf (F.a.length + 1)
  have hBm_eq : Bm = (F.q : ℤ) := by
    have h1 := hm_q (by omega) le_rfl
    rwa [show ((F.a.length + 1 : ℕ) : ℤ) - 1 = (F.a.length : ℤ) by omega, ← F.q_coe] at h1
  have hdens_m : g.dens F.a.length = (F.q : ℝ) := by
    rw [(gcf_nums_dens_of_contsAux hm_conts).2, hBm_eq]; push_cast; rfl
  have hmono_all : ∀ d0 : ℕ, g.dens F.a.length ≤ g.dens (F.a.length + d0) := fun d0 ↦ by
    induction d0 with
    | zero => simp
    | succ d0 ih => exact ih.trans (by rw [Nat.add_succ]; exact GenContFract.of_den_mono)
  obtain ⟨diff, rfl⟩ := Nat.exists_eq_add_of_le hk_ge_m
  have hmono := hmono_all diff; rw [hdens_m, hdens_k, hBk_eq_y'] at hmono
  have hq_le_y' : (F.q : ℤ) ≤ |b.y| := by rw [← hy'_eq]; exact_mod_cast hmono
  let bAbs : Pell.Solution₁ (F.d n : ℤ) :=
    Pell.Solution₁.mk b.x |b.y| (by simpa [sq_abs] using b.prop)
  exact ((F.isSignedPellSolution hn).x_le_iff_y_le (by exact_mod_cast hd2) (Or.inl bAbs.prop)
    (by omega) (by exact_mod_cast hq_pos) (by change 1 ≤ b.x; omega)
    (by change 1 ≤ |b.y|; rw [← hy'_eq]; exact_mod_cast hy'_pos)).mpr hq_le_y'

/-- Eventual fundamentality of `(F.p n, F.q)` for all sufficiently large $n$ with $d(n)$
nonsquare. -/
theorem eventually_isFundamental (F : CFFamily) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ IsSquare (F.d n) →
      ∃ h : (F.p n) ^ 2 - (F.d n : ℤ) * (F.q : ℤ) ^ 2 = 1,
        Pell.IsFundamental (Pell.Solution₁.mk (F.p n) (F.q : ℤ) h) := by
  set M : ℕ := F.a.sum
  refine ⟨M + 2, fun n hn hnsq ↦ F.isFundamental_of_lt (by omega) hnsq fun x hx ↦ ?_⟩
  have hx_le : x ≤ M := List.le_sum_of_mem hx
  have hzn : F.z n ≥ M + 1 := by
    have hz_eq := F.z_eq (by omega : 1 ≤ n)
    have hq1 := F.q_pos; have hmu1 := F.muOne_bounds.1; rw [eta, mu] at hz_eq; zify; nlinarith
  omega

end CFFamily

/-! ### Section 5: Concluding Remarks — Recovery of Chakraborty--Hoque's Family -/

/-- For the canonical $t = 2$ family `t2One` ($a = [1]$), $q = 1$. -/
@[simp] theorem t2One_q_eq : t2One.q = 1 := by decide

/-- For `t2One` ($a = [1]$) and $n \ge 1$, $z(n) = 2n - 1$. -/
theorem t2One_z_eq {n : ℕ} (hn : 1 ≤ n) : t2One.z n = 2 * n - 1 := by
  have h := t2One.z_eq hn
  rw [show t2One.eta = 2 by decide, show t2One.mu = -1 by decide] at h; omega

/-- For `t2One` ($a = [1]$) and $n \ge 1$, $p(n) = 2n$. -/
theorem t2One_p_eq {n : ℕ} (hn : 1 ≤ n) : t2One.p n = 2 * (n : ℤ) := by
  rw [CFFamily.p, t2One_q_eq, t2One_z_eq hn, show t2One.R = 1 by decide]; omega

/-- For the canonical $t = 2$ family `t2One` ($a = [1]$) and every $n \ge 1$,
`t2One.d n = (2 * n) ^ 2 - 1`. -/
theorem t2One_d_eq {n : ℕ} (hn : 1 ≤ n) : t2One.d n = (2 * n) ^ 2 - 1 := by
  have hd := t2One.d_eq hn
  rw [show t2One.alpha = 4 by decide, show t2One.beta = 0 by decide,
    show t2One.gamma = -1 by decide] at hd
  zify [show 1 ≤ (2 * n) ^ 2 by nlinarith]; linear_combination hd

/-- Two-parameter Chakraborty--Hoque specialization `t2One.d (n * p) = (2 * n * p) ^ 2 - 1`. -/
theorem t2One_d_mul_eq {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    t2One.d (n * p) = (2 * n * p) ^ 2 - 1 := by
  rw [t2One_d_eq (by nlinarith), show 2 * (n * p) = 2 * n * p by ring]

/-- For `t2One` ($a = [1]$), $(2n, 1)$ is the fundamental Pell solution of $x^2 - d(n) y^2 = 1$
for every $n \ge 1$ with $d(n)$ nonsquare. -/
theorem t2One_isFundamental {n : ℕ} (hn : 1 ≤ n) (hnsq : ¬ IsSquare (t2One.d n)) :
    ∃ h : (t2One.p n) ^ 2 - (t2One.d n : ℤ) * (t2One.q : ℤ) ^ 2 = 1,
      Pell.IsFundamental (Pell.Solution₁.mk (t2One.p n) (t2One.q : ℤ) h) := by
  refine t2One.isFundamental_of_lt hn hnsq fun x hx ↦ ?_
  change x ∈ ([1] : List ℕ) at hx; simp only [List.mem_singleton] at hx
  rw [hx, t2One_z_eq hn]; omega

/-- Characterization of periodic expansions with $a = [1]$: for $z \ge 1$ and nonsquare $d$,
`HasPeriodicSqrtCF [1] d z` implies $d = (z + 1)^2 - 1$; if in addition $d$ is squarefree, then
$z$ is odd and $d = \mathrm{t2One}.d(n)$ for some $n \ge 1$. -/
theorem t2One_eq_pred_sq_sub_one_and_odd_z_of_squarefree {d z : ℕ} (hz : 1 ≤ z)
    (hnsq : ¬ IsSquare d) (hcf : HasPeriodicSqrtCF [1] d z) :
    d = (z + 1) ^ 2 - 1 ∧ (Squarefree d → Odd z ∧ ∃ n : ℕ, 1 ≤ n ∧ d = t2One.d n) := by
  have hq := (hasPeriodicSqrtCF_iff_quadratic (by decide) (by decide) hz hnsq).mp hcf
  have hq1 : qSeq [1] 1 = 1 := by decide
  have hq0 : qSeq [1] 0 = 1 := by decide
  have hr0 : rSeq [1] 0 = 0 := by decide
  rw [show ([1] : List ℕ).length = 1 by rfl] at hq
  simp only [Nat.cast_one, sub_self] at hq
  rw [hq1, hq0, hr0] at hq
  have hd_eq : d = (z + 1) ^ 2 - 1 := by
    zify [show 1 ≤ (z + 1) ^ 2 by nlinarith]; linear_combination hq
  refine ⟨hd_eq, fun hsf ↦ ?_⟩
  have hz_odd : Odd z := by
    by_contra hnot; obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot
    have hd4 : 2 * 2 ∣ d := ⟨k * (k + 1), by
      zify [show 1 ≤ (z + 1) ^ 2 by nlinarith] at hd_eq
      exact_mod_cast (by rw [hk] at hd_eq; push_cast at hd_eq; linear_combination hd_eq :
        (d : ℤ) = (2 * 2 : ℤ) * ((k : ℤ) * ((k : ℤ) + 1)))⟩
    have h2 := Nat.isUnit_iff.mp (hsf 2 hd4); omega
  obtain ⟨k, hk⟩ := hz_odd
  refine ⟨⟨k, hk⟩, k + 1, by omega, ?_⟩
  rw [t2One_d_eq (by omega), hd_eq, hk, show 2 * (k + 1) = 2 * k + 1 + 1 by omega]

/-- Strict inclusion of the two-parameter subfamily `(2 * n * p) ^ 2 - 1` inside `t2One.d`:
`t2One.d 2 = 15` is squarefree, yet cannot be expressed as `(2 * n * p) ^ 2 - 1` for any
`n ≥ 1` and prime `p` with `p % 4 = 1`. -/
theorem t2One_d_two_not_chakraborty_hoque :
    t2One.d 2 = 15 ∧ Squarefree (t2One.d 2) ∧
      ¬ ∃ n p : ℕ, 1 ≤ n ∧ Nat.Prime p ∧ p % 4 = 1 ∧ t2One.d 2 = (2 * n * p) ^ 2 - 1 := by
  have hd2 : t2One.d 2 = 15 := by rw [t2One_d_eq (by omega)]; norm_num
  refine ⟨hd2, ?_, ?_⟩
  · rw [hd2, Nat.squarefree_iff_prime_squarefree]; intro p hp hdvd
    have : p * p ≤ 15 := Nat.le_of_dvd (by decide) hdvd
    have hp_le : p ≤ 3 := by nlinarith
    have hp2 := hp.two_le
    interval_cases p <;> norm_num at hdvd
  · rintro ⟨n, p, _, hp, hp4, heq⟩
    rw [hd2] at heq
    have hsq : (2 * n * p) ^ 2 = 4 ^ 2 := by omega
    have h4 : 2 * n * p = 4 := Nat.pow_left_injective (by decide) hsq
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ⟨n, by linarith⟩
    omega

end Papers.arxiv_2205_07016
