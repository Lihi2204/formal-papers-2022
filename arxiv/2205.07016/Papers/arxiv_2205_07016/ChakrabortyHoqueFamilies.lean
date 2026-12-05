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

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic
import Papers.arxiv_2205_07016.ContinuedFractionFamily
import Papers.arxiv_2205_07016.DiophantineNonSolvability
import Papers.arxiv_2205_07016.HilbertClassFieldLift
import Papers.arxiv_2205_07016.SmallQuadraticClassNumbers
import Papers.arxiv_2205_07016.SmallRealCyclotomicClassNumbers
import Papers.arxiv_2205_07016.SmallRealCyclotomicSixty

/-!
# Chakraborty--Hoque Families and Section 1 `Theorem 1.1` Analysis

Formalization in Lean with standard Lean axioms of Section 1 `Theorem 1.1` (citing Chakraborty
and Hoque, `main.tex:93-100`) and its Diophantine-to-cyclotomic lift mechanism (`main.tex:102-114`)
in Om Prakash, *"A note on the class number of certain real cyclotomic fields"*
(`arXiv:2205.07016v1`):

- **Disproofs of compiled discrepancies (`Theorem 1.1`, `main.tex:93-110`)**:
  - `not_theorem_1_1_item1`: compiled `Theorem 1.1(1)` (`main.tex:95`) omits primality of `p`,
    failing at `(p, n) = (1, 1)` (`d = 3`, `h₁₂⁺ = 1`) and `(p, n) = (1, 2)` (`d = 15` squarefree,
    `φ(15) = 8 > 4`, `h(ℚ(√15)) = 2`, yet `h₆₀⁺ = 1`).
  - `not_chakraborty_hoque_item2_claims`: in Family 2 (`d = (2np)^2 + 3`, `3 ∣ n`), the Section 1
    Diophantine non-solvability claim (`main.tex:106, 110`) fails at the prime `p = 3 ≡ -1 (mod 4)`
    and `n = 3` (`d = 327` squarefree, `18^2 - 327 * 1^2 = -3`), and `p ≡ ±1 (mod 4)` does not
    ensure `legendreSym p d = 1` (`p = 5`, `n = 3`, `d = 903` gives `(903 / 5) = -1`).
- **Sound Diophantine non-solvability (`main.tex:102-110`)**:
  `chakraborty_hoque_no_norm_pm_one`, `chakraborty_hoque_no_norm_pm_two` (with `p ≠ 3`),
  `chakraborty_hoque_no_norm_pm_three`, and `chakraborty_hoque_no_norm_pm_four`.
- **Repaired quadratic and real cyclotomic class-number bounds (`Theorem 1.1`, `main.tex:93-100`)**:
  `chakraborty_hoque_classNumber_item1` through `chakraborty_hoque_classNumber_item4` (repairing
  the refuted `Lemma 1.1` lift via `2 ^ (ω(d) - 1) < h(ℚ(√d))`, plus unconditional `h_{4d}⁺ > 1`
  for prime `d` in Items 3 and 4, witnessed by `chakraborty_hoque_prime_radicand_witnesses`).
-/

@[expose] public section

namespace Papers.arxiv_2205_07016

/-! ### 1. General Pell-Descent and Consecutive-Square-Gap Lemmas -/

private lemma y_ne_zero_of_norm_eq_pm {d p s x y : ℤ} (hp_nsq : ¬ IsSquare p) (hp_pos : 0 < p)
    (hs : s = 1 ∨ s = -1) (h : x ^ 2 - d * y ^ 2 = s * p) : y ≠ 0 := by
  rintro rfl
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at h
  rcases hs with rfl | rfl
  · exact hp_nsq ⟨x, by simpa [sq] using h.symm⟩
  · have : 0 ≤ x ^ 2 := sq_nonneg x
    omega

private lemma exists_min_pos_norm_pm_le {d p : ℕ} {P Q : ℤ}
    (hP : 2 ≤ P) (hQ : 1 ≤ Q) (hpell : P ^ 2 - (d : ℤ) * Q ^ 2 = 1)
    (hp_nsq : ¬ IsSquare p) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hsol : ∃ x y : ℤ, x ^ 2 - (d : ℤ) * y ^ 2 = s * (p : ℤ)) :
    ∃ x0 y0 : ℤ, 0 ≤ x0 ∧ 1 ≤ y0 ∧
      x0 ^ 2 - (d : ℤ) * y0 ^ 2 = s * (p : ℤ) ∧
      2 * (P - 1) * y0 ^ 2 ≤ Q ^ 2 * (p : ℤ) := by
  classical
  obtain ⟨x, y, hxy⟩ := hsol
  have hp_pos_nat : 0 < p := Nat.pos_of_ne_zero fun h ↦ hp_nsq ⟨0, by simp [h]⟩
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos_nat
  have hp_nsq_int : ¬ IsSquare (p : ℤ) := by
    rintro ⟨u, hu⟩
    refine hp_nsq ⟨u.natAbs, ?_⟩
    have hZ : (u.natAbs : ℤ) * u.natAbs = (p : ℤ) := by
      calc (u.natAbs : ℤ) * u.natAbs = |u| * |u| := by simp
        _ = u ^ 2 := by rw [← sq, sq_abs]
        _ = u * u := sq u
        _ = (p : ℤ) := hu.symm
    exact_mod_cast hZ.symm
  have hy_ne : y ≠ 0 := y_ne_zero_of_norm_eq_pm hp_nsq_int hp_pos hs hxy
  have hex : ∃ k : ℕ, 1 ≤ k ∧ ∃ x₁ : ℤ,
      x₁ ^ 2 - (d : ℤ) * (k : ℤ) ^ 2 = s * (p : ℤ) :=
    ⟨y.natAbs, Int.natAbs_pos.mpr hy_ne, x, by simpa [sq_abs] using hxy⟩
  set y0_nat : ℕ := Nat.find hex
  have hy0_spec := Nat.find_spec hex
  obtain ⟨x₁, hx₁⟩ := hy0_spec.2
  set x0 : ℤ := |x₁|
  set y0 : ℤ := (y0_nat : ℤ)
  have hx0_nn : 0 ≤ x0 := abs_nonneg x₁
  have hy0_ge : 1 ≤ y0 := by change (1 : ℤ) ≤ (y0_nat : ℤ); exact_mod_cast hy0_spec.1
  have heq0 : x0 ^ 2 - (d : ℤ) * y0 ^ 2 = s * (p : ℤ) := by simpa [x0, y0, sq_abs] using hx₁
  let x' : ℤ := P * x0 - (d : ℤ) * Q * y0
  let y' : ℤ := x0 * Q - P * y0
  have heq' : x' ^ 2 - (d : ℤ) * y' ^ 2 = s * (p : ℤ) := by
    have hmul : x' ^ 2 - (d : ℤ) * y' ^ 2 =
        (P ^ 2 - (d : ℤ) * Q ^ 2) * (x0 ^ 2 - (d : ℤ) * y0 ^ 2) := by
      dsimp [x', y']
      ring
    rw [hmul, hpell, one_mul, heq0]
  have hy'_ne : y' ≠ 0 := y_ne_zero_of_norm_eq_pm hp_nsq_int hp_pos hs heq'
  have hy0_le_abs : y0 ≤ |y'| := by
    have hmin : y0_nat ≤ y'.natAbs :=
      Nat.find_min' hex ⟨Int.natAbs_pos.mpr hy'_ne, x', by simpa [sq_abs] using heq'⟩
    calc y0 = (y0_nat : ℤ) := rfl
      _ ≤ (y'.natAbs : ℤ) := by exact_mod_cast hmin
      _ = |y'| := Int.natCast_natAbs y'
  have hQ2p_nn : 0 ≤ Q ^ 2 * (p : ℤ) := by positivity
  refine ⟨x0, y0, hx0_nn, hy0_ge, heq0, ?_⟩
  rcases le_or_gt 0 y' with hy' | hy'
  · rw [abs_of_nonneg hy'] at hy0_le_abs
    have hlin : (1 + P) * y0 ≤ x0 * Q := by dsimp [y'] at hy0_le_abs; linarith
    have hsq : ((1 + P) * y0) ^ 2 ≤ (x0 * Q) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self (by nlinarith) hlin
    have hsub : ((1 + P) ^ 2 - Q ^ 2 * (d : ℤ)) * y0 ^ 2 ≤ Q ^ 2 * s * (p : ℤ) := by
      calc ((1 + P) ^ 2 - Q ^ 2 * (d : ℤ)) * y0 ^ 2
          = ((1 + P) * y0) ^ 2 - ((d : ℤ) * y0 ^ 2) * Q ^ 2 := by ring
        _ ≤ (x0 * Q) ^ 2 - ((d : ℤ) * y0 ^ 2) * Q ^ 2 := by linarith
        _ = Q ^ 2 * (x0 ^ 2 - (d : ℤ) * y0 ^ 2) := by ring
        _ = Q ^ 2 * s * (p : ℤ) := by rw [heq0]; ring
    have hid : (1 + P) ^ 2 - Q ^ 2 * (d : ℤ) = 2 * (P + 1) := by linear_combination hpell
    rw [hid] at hsub
    have hs_le : Q ^ 2 * s * (p : ℤ) ≤ Q ^ 2 * (p : ℤ) := by
      rcases hs with rfl | rfl
      · rw [mul_one]
      · have hneg : Q ^ 2 * (-1) * (p : ℤ) = -(Q ^ 2 * (p : ℤ)) := by ring
        linarith
    nlinarith [sq_nonneg y0]
  · rw [abs_of_neg hy'] at hy0_le_abs
    have hlin : x0 * Q ≤ (P - 1) * y0 := by dsimp [y'] at hy0_le_abs; linarith
    have hsq : (x0 * Q) ^ 2 ≤ ((P - 1) * y0) ^ 2 := by
      rw [sq, sq]
      exact mul_self_le_mul_self (by positivity) hlin
    have hsub : Q ^ 2 * s * (p : ℤ) ≤ ((P - 1) ^ 2 - Q ^ 2 * (d : ℤ)) * y0 ^ 2 := by
      calc Q ^ 2 * s * (p : ℤ)
          = Q ^ 2 * (x0 ^ 2 - (d : ℤ) * y0 ^ 2) := by rw [heq0]; ring
        _ = (x0 * Q) ^ 2 - ((d : ℤ) * y0 ^ 2) * Q ^ 2 := by ring
        _ ≤ ((P - 1) * y0) ^ 2 - ((d : ℤ) * y0 ^ 2) * Q ^ 2 := by linarith
        _ = ((P - 1) ^ 2 - Q ^ 2 * (d : ℤ)) * y0 ^ 2 := by ring
    have hid : (P - 1) ^ 2 - Q ^ 2 * (d : ℤ) = -2 * (P - 1) := by linear_combination hpell
    rw [hid] at hsub
    have hs_le : -(Q ^ 2 * s * (p : ℤ)) ≤ Q ^ 2 * (p : ℤ) := by
      rcases hs with rfl | rfl
      · linarith
      · have hneg : -(Q ^ 2 * (-1) * (p : ℤ)) = Q ^ 2 * (p : ℤ) := by ring
        linarith
    linarith

private lemma not_sq_between_consecutive_sq {x M δ : ℤ}
    (hx : 0 ≤ x) (hM : 1 ≤ M) (hδ_ne : δ ≠ 0)
    (hδ_lo : -(2 * M - 1) < δ) (hδ_hi : δ < 2 * M + 1)
    (heq : x ^ 2 = M ^ 2 + δ) : False := by
  have hlo : (M - 1) ^ 2 < x ^ 2 := by
    calc (M - 1) ^ 2 = M ^ 2 - (2 * M - 1) := by ring
      _ < M ^ 2 + δ := by linarith
      _ = x ^ 2 := heq.symm
  have hhi : x ^ 2 < (M + 1) ^ 2 := by
    calc x ^ 2 = M ^ 2 + δ := heq
      _ < M ^ 2 + (2 * M + 1) := by linarith
      _ = (M + 1) ^ 2 := by ring
  have hx_gt : M - 1 < x := by nlinarith
  have hx_lt : x < M + 1 := by nlinarith
  have hx_eq : x = M := by omega
  rw [hx_eq] at heq
  omega

private lemma no_norm_pm_of_pell_near_sq {d p : ℕ} {A c P Q : ℤ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hA : 3 * (p : ℤ) ≤ A)
    (hd : (d : ℤ) = A ^ 2 + c) (hP : 2 ≤ P) (hQ : 1 ≤ Q)
    (hpell : P ^ 2 - (d : ℤ) * Q ^ 2 = 1)
    (hgap : ∀ y0 : ℤ, 1 ≤ y0 → 2 * (P - 1) * y0 ^ 2 ≤ Q ^ 2 * (p : ℤ) →
      |c| * y0 ^ 2 < (p : ℤ)) :
    ∀ x y : ℤ, x ^ 2 - (d : ℤ) * y ^ 2 ≠ (p : ℤ) ∧ x ^ 2 - (d : ℤ) * y ^ 2 ≠ -(p : ℤ) := by
  intro x y
  have hno_sign : ∀ s : ℤ, s = 1 ∨ s = -1 → x ^ 2 - (d : ℤ) * y ^ 2 ≠ s * (p : ℤ) := by
    intro s hs hsol
    obtain ⟨x0, y0, hx0, hy0, heq0, hbound⟩ :=
      exists_min_pos_norm_pm_le hP hQ hpell hp.prime.not_isSquare hs ⟨x, y, hsol⟩
    have hcy_abs : |c| * y0 ^ 2 < (p : ℤ) := hgap y0 hy0 hbound
    have hcy_lo : -(p : ℤ) < c * y0 ^ 2 := by
      have h1 : -(|c| * y0 ^ 2) ≤ c * y0 ^ 2 := by
        simpa [neg_mul] using mul_le_mul_of_nonneg_right (neg_abs_le c) (sq_nonneg y0)
      linarith
    have hcy_hi : c * y0 ^ 2 < (p : ℤ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg y0)) hcy_abs
    have hpZ : (3 : ℤ) ≤ p := by exact_mod_cast hp3
    set M : ℤ := A * y0
    set δ : ℤ := c * y0 ^ 2 + s * (p : ℤ)
    have hM_ge : 3 * (p : ℤ) ≤ M := by dsimp [M]; nlinarith
    have hx0_sq : x0 ^ 2 = M ^ 2 + δ := by
      rw [hd] at heq0; dsimp [M, δ]; linear_combination heq0
    have hδ_ne : δ ≠ 0 := by rcases hs with rfl | rfl <;> dsimp [δ] <;> omega
    have hδ_lo : -(2 * M - 1) < δ := by rcases hs with rfl | rfl <;> dsimp [δ] <;> linarith
    have hδ_hi : δ < 2 * M + 1 := by rcases hs with rfl | rfl <;> dsimp [δ] <;> linarith
    exact not_sq_between_consecutive_sq hx0 (by linarith) hδ_ne hδ_lo hδ_hi hx0_sq
  exact ⟨by simpa using hno_sign 1 (Or.inl rfl), by simpa using hno_sign (-1) (Or.inr rfl)⟩

/-! ### 2. Disproofs of Compiled Discrepancies in `Theorem 1.1` (`main.tex:93-110`) -/

private lemma nat_squarefree_three : Squarefree (3 : ℕ) := Nat.prime_three.squarefree

private lemma nat_squarefree_fifteen : Squarefree (15 : ℕ) := by
  rw [show (15 : ℕ) = 3 * 5 by rfl]
  exact (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr
    ⟨Nat.prime_three.squarefree, Nat.prime_five.squarefree⟩

private lemma nat_squarefree_327 : Squarefree (327 : ℕ) := by
  rw [show (327 : ℕ) = 3 * 109 by rfl]
  exact (Nat.squarefree_mul (by decide : Nat.Coprime 3 109)).mpr
    ⟨Nat.prime_three.squarefree, (by decide : Nat.Prime 109).squarefree⟩

private lemma nat_squarefree_903 : Squarefree (903 : ℕ) := by
  have h7_43 : Squarefree (7 * 43) :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 7 43)).mpr
      ⟨(by decide : Nat.Prime 7).squarefree, (by decide : Nat.Prime 43).squarefree⟩
  rw [show (903 : ℕ) = 3 * (7 * 43) by rfl]
  exact (Nat.squarefree_mul (by decide : Nat.Coprime 3 (7 * 43))).mpr
    ⟨Nat.prime_three.squarefree, h7_43⟩

private lemma classNumber_quad_congr {a b : ℚ}
    [Fact (¬ IsSquare a)] [Fact (¬ IsSquare b)] (hab : a = b) :
    NumberField.classNumber (QuadraticAlgebra ℚ a 0) =
      NumberField.classNumber (QuadraticAlgebra ℚ b 0) := by
  subst hab
  congr!

/-- Radicand `d = (2np)^2 - 1` of Chakraborty--Hoque Family 1. -/
abbrev chD1 (p n : ℕ) : ℕ := (2 * n * p) ^ 2 - 1

/-- Radicand `d = (2np)^2 + 3` of Chakraborty--Hoque Family 2. -/
abbrev chD2 (p n : ℕ) : ℕ := (2 * n * p) ^ 2 + 3

/-- Radicand `d = ((2n + 1)p)^2 + 2` of Chakraborty--Hoque Family 3. -/
abbrev chD3 (p n : ℕ) : ℕ := ((2 * n + 1) * p) ^ 2 + 2

/-- Radicand `d = ((2n + 1)p)^2 - 2` of Chakraborty--Hoque Family 4. -/
abbrev chD4 (p n : ℕ) : ℕ := ((2 * n + 1) * p) ^ 2 - 2

/-- Counterexample showing that Chakraborty--Hoque Family 1 (`d = (2np)^2 - 1`) fails to have
`1 < h(ℚ(ζ_{4d})⁺)` when `p` is not assumed prime and `p ≡ 1 (mod 4)`, `n ≥ 1`: `(p, n) = (1, 1)`
(`d = 3`) has `h₁₂⁺ = 1`, and even assuming `Squarefree d`, `4 < φ(d)`, and `1 < h(ℚ(√d))`,
`(p, n) = (1, 2)` (`d = 15`, `φ(15) = 8`, `h(ℚ(√15)) = 2`) still has `h₆₀⁺ = 1`. -/
theorem not_theorem_1_1_item1 :
    (¬ (∀ p n : ℕ, p % 4 = 1 → 1 ≤ n →
      1 < NumberField.classNumber
        (NumberField.maximalRealSubfield (CyclotomicField (4 * chD1 p n) ℚ)))) ∧
    (¬ (∀ (p n : ℕ) [Fact (¬ IsSquare (chD1 p n : ℚ))], p % 4 = 1 → 1 ≤ n →
        Squarefree (chD1 p n) → 4 < Nat.totient (chD1 p n) →
        1 < NumberField.classNumber (QuadraticAlgebra ℚ (chD1 p n : ℚ) 0) →
        1 < NumberField.classNumber
          (NumberField.maximalRealSubfield (CyclotomicField (4 * chD1 p n) ℚ)))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlt := h 1 1 (by decide) le_rfl
    rw [show 4 * chD1 1 1 = 12 by rfl, classNumber_realCyclotomic_twelve] at hlt
    exact absurd hlt (by decide)
  · have hd : chD1 1 2 = 15 := by decide
    have hd_q : (chD1 1 2 : ℚ) = (15 : ℚ) := by rw [hd]; norm_num
    let inst : Fact (¬ IsSquare (chD1 1 2 : ℚ)) := ⟨by
      rw [hd_q]; exact instFactNotIsSquareRatFifteen.out⟩
    have hcn := @classNumber_quad_congr (chD1 1 2 : ℚ) 15 inst
      instFactNotIsSquareRatFifteen hd_q
    change NumberField.classNumber (QuadraticAlgebra ℚ (chD1 1 2 : ℚ) 0) =
      NumberField.classNumber (QuadraticAlgebra ℚ 15 0) at hcn
    have hquad : 1 < NumberField.classNumber
        (QuadraticAlgebra ℚ (chD1 1 2 : ℚ) 0) := by
      rw [hcn, classNumber_quadraticAlgebra_fifteen]
      decide
    have hlt := @h 1 2 inst (by decide) (by decide)
      (by simpa only [hd] using nat_squarefree_fifteen) (by rw [hd]; decide) hquad
    rw [show 4 * chD1 1 2 = 60 by rfl, classNumber_realCyclotomic_sixty] at hlt
    exact absurd hlt (by decide)

/-- Counterexamples for Chakraborty--Hoque Family 2 (`d = (2np)^2 + 3`) with prime
`p ≡ 1` or `3 (mod 4)`, `n ≥ 1`, `3 ∣ n`, `Squarefree d`, and `4 < φ(d)`:
1. At `p = 3` and `n = 3`, `d = 327` satisfies `18^2 - 327 * 1^2 = -3 = -p`, showing that
   `x^2 - d y^2 = ±p` can have integer solutions when `p = 3`.
2. At `p = 5` and `n = 3`, `d = 903` is coprime to `5` with `legendreSym 5 903 = -1`, showing
   that `legendreSym p d = 1` can fail without `p ≡ ±1 (mod 12)`. -/
theorem not_chakraborty_hoque_item2_claims :
    (¬ (∀ p n : ℕ, p.Prime → (p % 4 = 1 ∨ p % 4 = 3) → 1 ≤ n → 3 ∣ n →
      Squarefree (chD2 p n) → 4 < Nat.totient (chD2 p n) →
      ∀ x y : ℤ, x ^ 2 - (chD2 p n : ℤ) * y ^ 2 ≠ (p : ℤ) ∧
        x ^ 2 - (chD2 p n : ℤ) * y ^ 2 ≠ -(p : ℤ))) ∧
    (¬ (∀ (p : ℕ) [Fact p.Prime] (n : ℕ), (p % 4 = 1 ∨ p % 4 = 3) → 1 ≤ n → 3 ∣ n →
      Squarefree (chD2 p n) → 4 < Nat.totient (chD2 p n) →
      Nat.Coprime (chD2 p n) p → legendreSym p (chD2 p n : ℤ) = 1)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h327 : chD2 3 3 = 327 := by decide
    have htot : 4 < Nat.totient 327 := by
      rw [show (327 : ℕ) = 3 * 109 by rfl, Nat.totient_mul (by decide : Nat.Coprime 3 109),
        Nat.totient_prime Nat.prime_three, Nat.totient_prime (by norm_num : Nat.Prime 109)]
      decide
    have hno := (h 3 3 Nat.prime_three (Or.inr (by decide)) (by decide) ⟨1, rfl⟩
      (by simpa only [h327] using nat_squarefree_327) (by simpa only [h327] using htot) 18 1).2
    exact hno (by decide)
  · have h903 : chD2 5 3 = 903 := by decide
    have htot : 4 < Nat.totient 903 := by
      rw [show (903 : ℕ) = 3 * (7 * 43) by rfl,
        Nat.totient_mul (by decide : Nat.Coprime 3 (7 * 43)),
        Nat.totient_mul (by decide : Nat.Coprime 7 43),
        Nat.totient_prime Nat.prime_three, Nat.totient_prime (by norm_num : Nat.Prime 7),
        Nat.totient_prime (by norm_num : Nat.Prime 43)]
      decide
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hleg := @h 5 ⟨Nat.prime_five⟩ 3 (Or.inl (by decide)) (by decide) ⟨1, rfl⟩
      (by simpa only [h903] using nat_squarefree_903) (by simpa only [h903] using htot) (by decide)
    have hneg : legendreSym 5 (chD2 5 3 : ℤ) = -1 := by
      rw [h903, Nat.cast_ofNat, legendreSym.eq_neg_one_iff 5]
      have hmod : ((903 : ℤ) : ZMod 5) = 3 := by decide
      rw [hmod]
      rintro ⟨u, hu⟩
      fin_cases u <;> revert hu <;> decide
    rw [hleg] at hneg
    exact absurd hneg (by decide)

/-! ### 3. Sound Diophantine Non-Solvability for Families 1--4 (`main.tex:102-110`) -/

/-- Diophantine non-solvability for Chakraborty--Hoque Family 1: for prime `p ≡ 1 (mod 4)` and
`n ≥ 1`, the equation `x^2 - ((2np)^2 - 1) y^2 = ±p` has no integer solutions. -/
theorem chakraborty_hoque_no_norm_pm_one (p n : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (hn : 1 ≤ n) :
    ∀ x y : ℤ, x ^ 2 - (chD1 p n : ℤ) * y ^ 2 ≠ (p : ℤ) ∧
      x ^ 2 - (chD1 p n : ℤ) * y ^ 2 ≠ -(p : ℤ) := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hnp : 1 ≤ n * p := by nlinarith
  have hd_eq : t2One.d (n * p) = chD1 p n := t2One_d_mul_eq hn (by omega)
  have hlt : (t2One.q : ℤ) ^ 2 * (p : ℤ) < 2 * (t2One.p (n * p) - 1) := by
    rw [t2One_q_eq, t2One_p_eq hnp]
    push_cast
    nlinarith
  simpa only [hd_eq] using no_norm_pm_prime_of_lt t2One hnp hp hlt

/-- Diophantine non-solvability for Chakraborty--Hoque Family 2: for prime `p ≠ 3` with
`p ≡ 1` or `3 (mod 4)` and `n ≥ 1` with `3 ∣ n`, the equation `x^2 - ((2np)^2 + 3) y^2 = ±p` has
no integer solutions. -/
theorem chakraborty_hoque_no_norm_pm_two (p n : ℕ) (hp : p.Prime) (hp3 : p ≠ 3)
    (hp4 : p % 4 = 1 ∨ p % 4 = 3) (hn : 1 ≤ n) (hn3 : 3 ∣ n) :
    ∀ x y : ℤ, x ^ 2 - (chD2 p n : ℤ) * y ^ 2 ≠ (p : ℤ) ∧
      x ^ 2 - (chD2 p n : ℤ) * y ^ 2 ≠ -(p : ℤ) := by
  obtain ⟨k, rfl⟩ := hn3
  have hk1 : 1 ≤ k := by omega
  have hp5 : 5 ≤ p := by have := hp.two_le; rcases hp4 with h | h <;> omega
  set u : ℕ := k * p
  have huZ : (p : ℤ) ≤ u := by exact_mod_cast Nat.le_mul_of_pos_left p hk1
  have hpZ : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hd_cast : (chD2 p (3 * k) : ℤ) = (6 * (u : ℤ)) ^ 2 + 3 := by
    dsimp [chD2, u]; ring
  refine no_norm_pm_of_pell_near_sq hp (by omega) (by linarith) hd_cast
    (P := 24 * (u : ℤ) ^ 2 + 1) (Q := 4 * (u : ℤ)) (by nlinarith) (by linarith)
    (by rw [hd_cast]; ring) fun y0 _ hbound ↦ ?_
  rw [abs_of_nonneg (by decide : (0 : ℤ) ≤ 3)]
  have hu2_pos : (0 : ℤ) < 16 * (u : ℤ) ^ 2 := by positivity
  have h3y_le : 3 * y0 ^ 2 ≤ (p : ℤ) :=
    le_of_mul_le_mul_left (by linarith : (16 * (u : ℤ) ^ 2) * (3 * y0 ^ 2) ≤
      (16 * (u : ℤ) ^ 2) * (p : ℤ)) hu2_pos
  refine lt_of_le_of_ne h3y_le fun heq_p ↦ ?_
  have hdvd : 3 ∣ p := Int.ofNat_dvd.mp ⟨y0 ^ 2, heq_p.symm⟩
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | h3
  · omega
  · exact hp3 h3.symm

/-- Diophantine non-solvability for Chakraborty--Hoque Family 3: for prime `p ≡ 1` or `7 (mod 8)`
and `n ≥ 1`, the equation `x^2 - (((2n + 1)p)^2 + 2) y^2 = ±p` has no integer solutions. -/
theorem chakraborty_hoque_no_norm_pm_three (p n : ℕ) (hp : p.Prime)
    (hp8 : p % 8 = 1 ∨ p % 8 = 7) (hn : 1 ≤ n) :
    ∀ x y : ℤ, x ^ 2 - (chD3 p n : ℤ) * y ^ 2 ≠ (p : ℤ) ∧
      x ^ 2 - (chD3 p n : ℤ) * y ^ 2 ≠ -(p : ℤ) := by
  have hp7 : 7 ≤ p := by have := hp.two_le; rcases hp8 with h | h <;> omega
  have hp_odd : p % 2 = 1 := by rcases hp8 with h | h <;> omega
  set m : ℕ := (2 * n + 1) * p
  have hmZ : 3 * (p : ℤ) ≤ m := by exact_mod_cast Nat.mul_le_mul_right p (by omega : 3 ≤ 2 * n + 1)
  have hpZ : (7 : ℤ) ≤ p := by exact_mod_cast hp7
  have hd_cast : (chD3 p n : ℤ) = (m : ℤ) ^ 2 + 2 := by dsimp [chD3, m]
  refine no_norm_pm_of_pell_near_sq hp (by omega) hmZ hd_cast
    (P := (m : ℤ) ^ 2 + 1) (Q := (m : ℤ)) (by nlinarith) (by linarith)
    (by rw [hd_cast]; ring) fun y0 _ hbound ↦ ?_
  rw [abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)]
  have hm2_pos : (0 : ℤ) < (m : ℤ) ^ 2 := by positivity
  have h2y_le : 2 * y0 ^ 2 ≤ (p : ℤ) :=
    le_of_mul_le_mul_left (by linarith : (m : ℤ) ^ 2 * (2 * y0 ^ 2) ≤ (m : ℤ) ^ 2 * (p : ℤ))
      hm2_pos
  omega

/-- Diophantine non-solvability for Chakraborty--Hoque Family 4: for prime `p ≡ 1` or `3 (mod 8)`
with `p ≠ 3` and `n ≥ 1`, the equation `x^2 - (((2n + 1)p)^2 - 2) y^2 = ±p` has no integer
solutions. -/
theorem chakraborty_hoque_no_norm_pm_four (p n : ℕ) (hp : p.Prime)
    (hp8 : p % 8 = 1 ∨ p % 8 = 3) (hp3 : p ≠ 3) (hn : 1 ≤ n) :
    ∀ x y : ℤ, x ^ 2 - (chD4 p n : ℤ) * y ^ 2 ≠ (p : ℤ) ∧
      x ^ 2 - (chD4 p n : ℤ) * y ^ 2 ≠ -(p : ℤ) := by
  have hp11 : 11 ≤ p := by
    have := hp.two_le
    have h9 : p ≠ 9 := fun h ↦ absurd (h ▸ hp) (by decide)
    rcases hp8 with h | h <;> omega
  have hp_odd : p % 2 = 1 := by rcases hp8 with h | h <;> omega
  set m : ℕ := (2 * n + 1) * p
  have hm_ge : 3 * p ≤ m := Nat.mul_le_mul_right p (by omega)
  have hm33 : 33 ≤ m := by omega
  have hmZ : 3 * (p : ℤ) ≤ m := by exact_mod_cast hm_ge
  have hpZ : (11 : ℤ) ≤ p := by exact_mod_cast hp11
  have hm2_ge : 1089 ≤ m ^ 2 := Nat.pow_le_pow_left hm33 2
  have hd_cast : (chD4 p n : ℤ) = (m : ℤ) ^ 2 + (-2) := by
    rw [show chD4 p n = m ^ 2 - 2 from rfl, Nat.cast_sub (by omega : 2 ≤ m ^ 2)]
    push_cast; ring
  refine no_norm_pm_of_pell_near_sq hp (by omega) hmZ hd_cast
    (P := (m : ℤ) ^ 2 - 1) (Q := (m : ℤ)) (by nlinarith) (by linarith)
    (by rw [hd_cast]; ring) fun y0 _ hbound ↦ ?_
  rw [show |(-2 : ℤ)| = 2 by decide]
  have hm2_gt : (m : ℤ) ^ 2 < 2 * ((m : ℤ) ^ 2 - 2) := by nlinarith
  have hy2_lt_p : y0 ^ 2 < (p : ℤ) := by nlinarith
  have h4y_lt_m2 : 4 * y0 ^ 2 < (m : ℤ) ^ 2 := by nlinarith
  by_contra hge
  have hp1_le : (p : ℤ) + 1 ≤ 2 * y0 ^ 2 := by omega
  nlinarith

/-! ### 4. Repaired Class-Number Bounds for `Theorem 1.1` (`main.tex:93-100`) -/

private lemma not_isSquare_rat_of_mod4_three {d : ℕ} (hd : d % 4 = 3) : ¬ IsSquare (d : ℚ) := by
  rw [show (d : ℚ) = ((d : ℤ) : ℚ) by norm_cast, Rat.isSquare_intCast_iff]
  exact not_isSquare_of_emod_four_eq_three (by omega)

/-- Class-number lower bounds for Chakraborty--Hoque Family 1 (`d = (2np)^2 - 1`): for prime
`p ≡ 1 (mod 4)`, `n ≥ 1`, and squarefree `d`, we have `1 < h(ℚ(√d))`, and `1 < h(ℚ(ζ_{4d})⁺)`
whenever `2 ^ (ω(d) - 1) < h(ℚ(√d))`. -/
theorem chakraborty_hoque_classNumber_item1 (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hp4 : p % 4 = 1) (hn : 1 ≤ n)
    [Fact (¬ IsSquare (chD1 p n : ℚ))]
    (hdsf : Squarefree (chD1 p n)) :
    1 < NumberField.classNumber (QuadraticAlgebra ℚ (chD1 p n : ℚ) 0) ∧
      (2 ^ ((chD1 p n).primeFactors.card - 1) <
          NumberField.classNumber (QuadraticAlgebra ℚ (chD1 p n : ℚ) 0) →
        1 < NumberField.classNumber
          (NumberField.maximalRealSubfield (CyclotomicField (4 * chD1 p n) ℚ))) := by
  have hp_prime : p.Prime := Fact.out
  have hp5 : 5 ≤ p := by have := hp_prime.two_le; omega
  have h10 : 10 ≤ 2 * n * p := calc
    10 = 2 * 1 * 5 := by decide
    _ ≤ 2 * n * p := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) hp5
  have h100 : 100 ≤ (2 * n * p) ^ 2 := Nat.pow_le_pow_left h10 2
  have hd_pos : 1 ≤ (2 * n * p) ^ 2 := by omega
  have hd_gt1 : 1 < chD1 p n := by dsimp [chD1]; omega
  have hd4 : chD1 p n % 4 = 3 := by
    dsimp [chD1]
    have h4 : 4 ∣ (2 * n * p) ^ 2 := ⟨(n * p) ^ 2, by ring⟩
    omega
  have hd_zmod : ((chD1 p n : ℤ) : ZMod p) = -1 := by
    dsimp [chD1]; rw [Nat.cast_sub hd_pos]; push_cast; rw [ZMod.natCast_self]; ring
  have hne : ((chD1 p n : ℤ) : ZMod p) ≠ 0 := by rw [hd_zmod]; exact neg_ne_zero.mpr one_ne_zero
  have hleg : legendreSym p (chD1 p n : ℤ) = 1 := by
    rw [legendreSym.eq_one_iff p hne, hd_zmod, ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hquad : 1 < NumberField.classNumber (QuadraticAlgebra ℚ (chD1 p n : ℚ) 0) :=
    one_lt_classNumber_quadraticAlgebra_of_legendreSym_eq_one (chD1 p n) hdsf (by omega) hleg
      (chakraborty_hoque_no_norm_pm_one p n hp_prime hp4 hn)
  exact ⟨hquad, one_lt_classNumber_realCyclotomic_of_lt (chD1 p n) hd_gt1 hdsf hd4⟩

/-- Class-number lower bounds for Chakraborty--Hoque Family 2 (`d = (2np)^2 + 3`): for prime
`p ≡ 1` or `11 (mod 12)`, `n ≥ 1` with `3 ∣ n`, and squarefree `d`, we have `1 < h(ℚ(√d))`, and
`1 < h(ℚ(ζ_{4d})⁺)` whenever `2 ^ (ω(d) - 1) < h(ℚ(√d))`. -/
theorem chakraborty_hoque_classNumber_item2 (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hp12 : p % 12 = 1 ∨ p % 12 = 11) (hn : 1 ≤ n) (hn3 : 3 ∣ n)
    [Fact (¬ IsSquare (chD2 p n : ℚ))]
    (hdsf : Squarefree (chD2 p n)) :
    1 < NumberField.classNumber (QuadraticAlgebra ℚ (chD2 p n : ℚ) 0) ∧
      (2 ^ ((chD2 p n).primeFactors.card - 1) <
          NumberField.classNumber (QuadraticAlgebra ℚ (chD2 p n : ℚ) 0) →
        1 < NumberField.classNumber
          (NumberField.maximalRealSubfield (CyclotomicField (4 * chD2 p n) ℚ))) := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : p ≠ 3 := by rcases hp12 with h | h <;> omega
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp12 with h | h <;> omega
  have hd_gt1 : 1 < chD2 p n := by dsimp [chD2]; omega
  have hd4 : chD2 p n % 4 = 3 := by
    dsimp [chD2]
    have h4 : 4 ∣ (2 * n * p) ^ 2 := ⟨(n * p) ^ 2, by ring⟩
    omega
  have hd_zmod : ((chD2 p n : ℤ) : ZMod p) = 3 := by
    dsimp [chD2]; push_cast; rw [ZMod.natCast_self]; ring
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
    · exact hp_prime.ne_one h1
    · exact hp3 h3
  have hne : ((chD2 p n : ℤ) : ZMod p) ≠ 0 := by rw [hd_zmod]; exact h3_ne
  have hleg : legendreSym p (chD2 p n : ℤ) = 1 := by
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [legendreSym.eq_one_iff p hne, hd_zmod, show (3 : ZMod p) = ((3 : ℕ) : ZMod p) by norm_cast]
    rcases hp12 with h1 | h11
    · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) (by decide)]
      obtain ⟨q, hq⟩ : ∃ q, p = 3 * q + 1 := ⟨p / 3, by omega⟩
      rw [hq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]
      exact ⟨1, by decide⟩
    · rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (by omega) (by decide) hp3]
      obtain ⟨q, hq⟩ : ∃ q, p = 3 * q + 2 := ⟨p / 3, by omega⟩
      rw [hq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      rintro ⟨u, hu⟩
      fin_cases u <;> revert hu <;> decide
  have hquad : 1 < NumberField.classNumber (QuadraticAlgebra ℚ (chD2 p n : ℚ) 0) :=
    one_lt_classNumber_quadraticAlgebra_of_legendreSym_eq_one (chD2 p n) hdsf (by omega) hleg
      (chakraborty_hoque_no_norm_pm_two p n hp_prime hp3 hp4 hn hn3)
  exact ⟨hquad, one_lt_classNumber_realCyclotomic_of_lt (chD2 p n) hd_gt1 hdsf hd4⟩

/-- Class-number lower bounds for Chakraborty--Hoque Family 3 (`d = ((2n + 1)p)^2 + 2`): for
prime `p ≡ 1` or `7 (mod 8)`, `n ≥ 1`, and squarefree `d`, we have `1 < h(ℚ(√d))`, and
`1 < h(ℚ(ζ_{4d})⁺)` both when `d` is prime and whenever `2 ^ (ω(d) - 1) < h(ℚ(√d))`. -/
theorem chakraborty_hoque_classNumber_item3 (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hp8 : p % 8 = 1 ∨ p % 8 = 7) (hn : 1 ≤ n)
    [Fact (¬ IsSquare (chD3 p n : ℚ))]
    (hdsf : Squarefree (chD3 p n)) :
    1 < NumberField.classNumber (QuadraticAlgebra ℚ (chD3 p n : ℚ) 0) ∧
      ((chD3 p n).Prime → 1 < NumberField.classNumber
        (NumberField.maximalRealSubfield (CyclotomicField (4 * chD3 p n) ℚ))) ∧
      (2 ^ ((chD3 p n).primeFactors.card - 1) <
          NumberField.classNumber (QuadraticAlgebra ℚ (chD3 p n : ℚ) 0) →
        1 < NumberField.classNumber
          (NumberField.maximalRealSubfield (CyclotomicField (4 * chD3 p n) ℚ))) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by rcases hp8 with h | h <;> omega
  have hd_gt1 : 1 < chD3 p n := by dsimp [chD3]; omega
  have hd4 : chD3 p n % 4 = 3 := by
    dsimp [chD3]
    obtain ⟨kp, hkp⟩ : Odd p := hp_prime.eq_two_or_odd'.resolve_left hp2
    have hodd : Odd ((2 * n + 1) * p) := Odd.mul ⟨n, rfl⟩ ⟨kp, hkp⟩
    obtain ⟨u, hu⟩ := hodd
    have hsq : ((2 * n + 1) * p) ^ 2 = 4 * (u * u + u) + 1 := by rw [hu]; ring
    omega
  have hd_zmod : ((chD3 p n : ℤ) : ZMod p) = 2 := by
    dsimp [chD3]; push_cast; rw [ZMod.natCast_self]; ring
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact hp_prime.ne_one h1
    · exact hp2 h2
  have hne : ((chD3 p n : ℤ) : ZMod p) ≠ 0 := by rw [hd_zmod]; exact h2_ne
  have hleg : legendreSym p (chD3 p n : ℤ) = 1 :=
    (legendreSym.eq_one_iff p hne).mpr (hd_zmod ▸ (ZMod.exists_sq_eq_two_iff hp2).mpr hp8)
  have hquad : 1 < NumberField.classNumber (QuadraticAlgebra ℚ (chD3 p n : ℚ) 0) :=
    one_lt_classNumber_quadraticAlgebra_of_legendreSym_eq_one (chD3 p n) hdsf (by omega) hleg
      (chakraborty_hoque_no_norm_pm_three p n hp_prime hp8 hn)
  refine ⟨hquad, fun hdp ↦ ?_, one_lt_classNumber_realCyclotomic_of_lt (chD3 p n) hd_gt1 hdsf hd4⟩
  have hdvd := classNumber_quadraticAlgebra_dvd_realCyclotomic_of_prime (chD3 p n) hdp hd4
  have hle := Nat.le_of_dvd (NumberField.classNumber_pos _) hdvd
  omega

/-- Class-number lower bounds for Chakraborty--Hoque Family 4 (`d = ((2n + 1)p)^2 - 2`): for
prime `p ≡ 1` or `3 (mod 8)` with `p ≠ 3`, `n ≥ 1`, and squarefree `d`, we have `1 < h(ℚ(√d))`,
and `1 < h(ℚ(ζ_{4d})⁺)` both when `d` is prime and whenever `2 ^ (ω(d) - 1) < h(ℚ(√d))`. -/
theorem chakraborty_hoque_classNumber_item4 (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hp8 : p % 8 = 1 ∨ p % 8 = 3) (hp3 : p ≠ 3) (hn : 1 ≤ n)
    [Fact (¬ IsSquare (chD4 p n : ℚ))]
    (hdsf : Squarefree (chD4 p n)) :
    1 < NumberField.classNumber (QuadraticAlgebra ℚ (chD4 p n : ℚ) 0) ∧
      ((chD4 p n).Prime → 1 < NumberField.classNumber
        (NumberField.maximalRealSubfield (CyclotomicField (4 * chD4 p n) ℚ))) ∧
      (2 ^ ((chD4 p n).primeFactors.card - 1) <
          NumberField.classNumber (QuadraticAlgebra ℚ (chD4 p n : ℚ) 0) →
        1 < NumberField.classNumber
          (NumberField.maximalRealSubfield (CyclotomicField (4 * chD4 p n) ℚ))) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by rcases hp8 with h | h <;> omega
  have hp11 : 11 ≤ p := by
    have := hp_prime.two_le
    have h9 : p ≠ 9 := fun h ↦ absurd (h ▸ hp_prime) (by decide)
    rcases hp8 with h | h <;> omega
  have hm33 : 33 ≤ (2 * n + 1) * p := calc
    33 = 3 * 11 := by decide
    _ ≤ (2 * n + 1) * p := Nat.mul_le_mul (by omega) hp11
  have hm2 : 1089 ≤ ((2 * n + 1) * p) ^ 2 := Nat.pow_le_pow_left hm33 2
  have hd_ge2 : 2 ≤ ((2 * n + 1) * p) ^ 2 := by omega
  have hd_gt1 : 1 < chD4 p n := by dsimp [chD4]; omega
  have hd4 : chD4 p n % 4 = 3 := by
    dsimp [chD4]
    obtain ⟨kp, hkp⟩ : Odd p := hp_prime.eq_two_or_odd'.resolve_left hp2
    have hodd : Odd ((2 * n + 1) * p) := Odd.mul ⟨n, rfl⟩ ⟨kp, hkp⟩
    obtain ⟨u, hu⟩ := hodd
    have hsq : ((2 * n + 1) * p) ^ 2 = 4 * (u * u + u) + 1 := by rw [hu]; ring
    omega
  have hd_zmod : ((chD4 p n : ℤ) : ZMod p) = -2 := by
    dsimp [chD4]; rw [Nat.cast_sub hd_ge2]; push_cast; rw [ZMod.natCast_self]; ring
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact hp_prime.ne_one h1
    · exact hp2 h2
  have hne : ((chD4 p n : ℤ) : ZMod p) ≠ 0 := by rw [hd_zmod]; exact neg_ne_zero.mpr h2_ne
  have hleg : legendreSym p (chD4 p n : ℤ) = 1 :=
    (legendreSym.eq_one_iff p hne).mpr (hd_zmod ▸ (ZMod.exists_sq_eq_neg_two_iff hp2).mpr hp8)
  have hquad : 1 < NumberField.classNumber (QuadraticAlgebra ℚ (chD4 p n : ℚ) 0) :=
    one_lt_classNumber_quadraticAlgebra_of_legendreSym_eq_one (chD4 p n) hdsf (by omega) hleg
      (chakraborty_hoque_no_norm_pm_four p n hp_prime hp8 hp3 hn)
  refine ⟨hquad, fun hdp ↦ ?_, one_lt_classNumber_realCyclotomic_of_lt (chD4 p n) hd_gt1 hdsf hd4⟩
  have hdvd := classNumber_quadraticAlgebra_dvd_realCyclotomic_of_prime (chD4 p n) hdp hd4
  have hle := Nat.le_of_dvd (NumberField.classNumber_pos _) hdvd
  omega

/-- Concrete prime-radicand witnesses for Chakraborty--Hoque Families 3 and 4: `(p, n) = (7, 1)`
yields prime `d = 443` with `1 < h(ℚ(ζ₁₇₇₂)⁺)`, and `(p, n) = (11, 1)` yields prime `d = 1087`
with `1 < h(ℚ(ζ₄₃₄₈)⁺)`. -/
theorem chakraborty_hoque_prime_radicand_witnesses :
    (chD3 7 1 = 443 ∧ Nat.Prime 443 ∧
      1 < NumberField.classNumber
        (NumberField.maximalRealSubfield (CyclotomicField 1772 ℚ))) ∧
    (chD4 11 1 = 1087 ∧ Nat.Prime 1087 ∧
      1 < NumberField.classNumber
        (NumberField.maximalRealSubfield (CyclotomicField 4348 ℚ))) := by
  have hp7 : Nat.Prime 7 := by norm_num
  have hp11 : Nat.Prime 11 := by norm_num
  have hp443 : Nat.Prime 443 := by norm_num
  have hp1087 : Nat.Prime 1087 := by norm_num
  have hd443 : (chD3 7 1).Prime := hp443
  have hd1087 : (chD4 11 1).Prime := hp1087
  let _ : Fact (Nat.Prime 7) := ⟨hp7⟩
  let _ : Fact (Nat.Prime 11) := ⟨hp11⟩
  let _ : Fact (¬ IsSquare (chD3 7 1 : ℚ)) := ⟨not_isSquare_rat_of_mod4_three (by decide)⟩
  let _ : Fact (¬ IsSquare (chD4 11 1 : ℚ)) := ⟨not_isSquare_rat_of_mod4_three (by decide)⟩
  have h3 := (chakraborty_hoque_classNumber_item3 7 1 (Or.inr (by decide)) le_rfl
    hd443.squarefree).2.1 hd443
  have h4 := (chakraborty_hoque_classNumber_item4 11 1 (Or.inr (by decide)) (by decide) le_rfl
    hd1087.squarefree).2.1 hd1087
  exact ⟨⟨rfl, hp443, h3⟩, ⟨rfl, hp1087, h4⟩⟩

end Papers.arxiv_2205_07016
