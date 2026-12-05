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
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.Pell
public import Papers.arxiv_2205_07016.ContinuedFractionFamily
public import Papers.arxiv_2205_07016.PeriodicSqrtCF

import Mathlib.Tactic
import Papers.arxiv_2205_07016.SmallQuadraticClassNumbers
import Papers.arxiv_2205_07016.SmallRealCyclotomicClassNumbers
import Papers.arxiv_2205_07016.SmallRealCyclotomicSixty
import Papers.arxiv_2205_07016.SquarefreeFamilySieve

/-!
# Formal Disproofs of Compiled Key Claims and Standing-Hypothesis Non-Vacuity

This module establishes in Lean under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) formal disproofs of the refuted compiled statements in Om Prakash, *"A note on the
class number of certain real cyclotomic fields"* (`arXiv:2205.07016v1`), preserving **all** §1–§2
standing and local hypotheses, together with a joint non-vacuity theorem for those hypotheses:

- `standing_hypotheses_nonempty`: witnesses that `CFFamily` together with `1 ≤ n`,
  `Squarefree (F.d n)`, `F.d n % 4 = 3`, `4 < Nat.totient (F.d n)`,
  `1 < classNumber (ℚ(√(d(n))))`, fundamental Pell solution, periodic CF, and infinitely many
  squarefree values `F.d n ≡ 3 (mod 4)` are all jointly inhabited.
- `not_lemma_l2` and `not_lemma_l2_squarefree_mod_four`: refutations of `Lemma \ref{l2}` at
  `d = 15` (`φ(15) = 8 > 4`, `h(ℚ(√15)) = 2`, `h₆₀⁺ = 1`).
- `not_theorem_t11` and `not_theorem_t11_of_classNumber_gt_one`: refutations of
  `Theorem \ref{t11}` under all standing §1–§2 hypotheses (`t2One` at `d = 3, 15`; `t4OneOneOne`
  at `d = 7`).
- `not_lemma_l1` and `not_lemma_l1_of_classNumber_gt_one`: refutations of fixed-`n` `Lemma \ref{l1}`
  (`(d, p, x, y) = (3, 13, 4, 1)`, `(7, 29, 6, 1)`, `(15, 61, 11, 2)`).
- `not_section4_legendreSym_claim`: refutation of the Section 4 Legendre-symbol claim at
  `(d, p) = (3, 5)` and `(15, 13)`.
- `not_prop1_parity_iff` and `not_prop1_fundamental_unit`: unified `Proposition \ref{p1}`
  disproofs combining the backward/forward parity and fundamental-unit counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2205_07016

private lemma nat_totient_seven : Nat.totient 7 = 6 := by decide
private lemma nat_totient_fifteen : Nat.totient 15 = 8 := by decide

private lemma t4OneOneOne_d_one : t4OneOneOne.d 1 = 7 := by
  have h1 := t4OneOneOne.d_eq (n := 1) le_rfl
  rw [show t4OneOneOne.alpha = 36 by decide, show t4OneOneOne.beta = -40 by decide,
    show t4OneOneOne.gamma = 11 by decide] at h1
  omega

private lemma t2One_d_one : t2One.d 1 = 3 := by
  rw [t2One_d_eq le_rfl]
  decide

private lemma t2One_d_two : t2One.d 2 = 15 := by
  rw [t2One_d_eq (by omega)]
  norm_num

private lemma not_isSquare_fifteen_nat : ¬ IsSquare (15 : ℕ) := by
  rintro ⟨u, hu⟩
  have hle : u ≤ 4 := by nlinarith
  interval_cases u <;> omega

private lemma nat_squarefree_three : Squarefree (3 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  have : p * p ≤ 3 := Nat.le_of_dvd (by decide) hd
  nlinarith [hp.two_le]

private lemma nat_squarefree_seven : Squarefree (7 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  have hle : p * p ≤ 7 := Nat.le_of_dvd (by decide) hd
  have hle2 : p ≤ 2 := by nlinarith
  have hp2 := hp.two_le
  interval_cases p; norm_num at hd

private lemma nat_squarefree_fifteen : Squarefree (15 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  have hle : p * p ≤ 15 := Nat.le_of_dvd (by decide) hd
  have hle3 : p ≤ 3 := by nlinarith
  have hp2 := hp.two_le
  interval_cases p <;> norm_num at hd

private lemma classNumber_quadraticAlgebra_congr {a b : ℚ}
    [Fact (¬ IsSquare a)] [Fact (¬ IsSquare b)] (hab : a = b) :
    NumberField.classNumber (QuadraticAlgebra ℚ a 0) =
      NumberField.classNumber (QuadraticAlgebra ℚ b 0) := by
  subst hab
  congr!

/-- Joint non-vacuity of the continued-fraction family conditions: there exist `F : CFFamily`
and `n ≥ 1` such that `Squarefree (F.d n)`, `F.d n ≡ 3 (mod 4)`, `φ(F.d n) > 4`, `(F.d n : ℚ)`
is nonsquare with `h(ℚ(√(F.d n))) > 1`, `(F.p n, F.q)` is a fundamental Pell solution, and
`HasPeriodicSqrtCF F.a (F.d n) (F.z n)` holds; moreover, some `F : CFFamily` admits
infinitely many `n ≥ 1` with `Squarefree (F.d n)`, `F.d n ≡ 3 (mod 4)`, and
`HasPeriodicSqrtCF F.a (F.d n) (F.z n)` (witnessed by `t2One`, with `n = 2`, `t2One.d 2 = 15`). -/
theorem standing_hypotheses_nonempty :
    (∃ (F : CFFamily) (n : ℕ),
      1 ≤ n ∧ Squarefree (F.d n) ∧ F.d n % 4 = 3 ∧ 4 < Nat.totient (F.d n) ∧
        (∃ _ : Fact (¬ IsSquare (F.d n : ℚ)),
          1 < NumberField.classNumber (QuadraticAlgebra ℚ (F.d n : ℚ) 0)) ∧
        (∃ h : (F.p n) ^ 2 - (F.d n : ℤ) * (F.q : ℤ) ^ 2 = 1,
          Pell.IsFundamental (Pell.Solution₁.mk (F.p n) (F.q : ℤ) h)) ∧
        HasPeriodicSqrtCF F.a (F.d n) (F.z n)) ∧
    (∃ F : CFFamily,
      {n : ℕ | 1 ≤ n ∧ Squarefree (F.d n) ∧ F.d n % 4 = 3 ∧
        HasPeriodicSqrtCF F.a (F.d n) (F.z n)}.Infinite) := by
  refine ⟨⟨t2One, 2, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨t2One, ?_⟩⟩
  · simpa only [t2One_d_two] using nat_squarefree_fifteen
  · rw [t2One_d_two]
  · rw [t2One_d_two, nat_totient_fifteen]; decide
  · have hd2 : (t2One.d 2 : ℚ) = (15 : ℚ) := by rw [t2One_d_two]; norm_num
    let inst : Fact (¬ IsSquare (t2One.d 2 : ℚ)) := ⟨by
      rw [hd2]; exact instFactNotIsSquareRatFifteen.out⟩
    refine ⟨inst, ?_⟩
    have hcn := @classNumber_quadraticAlgebra_congr (t2One.d 2 : ℚ) 15 inst
      instFactNotIsSquareRatFifteen hd2
    change NumberField.classNumber (QuadraticAlgebra ℚ (t2One.d 2 : ℚ) 0) =
      NumberField.classNumber (QuadraticAlgebra ℚ 15 0) at hcn
    rw [hcn, classNumber_quadraticAlgebra_fifteen]
    decide
  · have hnsq : ¬ IsSquare (t2One.d 2) := by
      rw [t2One_d_two]; exact not_isSquare_fifteen_nat
    exact t2One_isFundamental (by omega) hnsq
  · have hnsq : ¬ IsSquare (t2One.d 2) := by
      rw [t2One_d_two]; exact not_isSquare_fifteen_nat
    exact t2One.hasPeriodicSqrtCF (by omega) hnsq
  · refine (infinite_squarefree_d t2One).mono ?_
    rintro n ⟨hn1, hsf⟩
    have hd4 : t2One.d n % 4 = 3 := t2One.d_mod_four hn1
    have hnsq : ¬ IsSquare (t2One.d n) := fun ⟨u, hu⟩ ↦ by
      have : (u * u) % 4 = (u % 4) * (u % 4) % 4 := Nat.mul_mod u u 4
      have hlt : u % 4 < 4 := Nat.mod_lt u (by decide)
      interval_cases hm : u % 4 <;> omega
    exact ⟨hn1, hsf, hd4, t2One.hasPeriodicSqrtCF hn1 hnsq⟩

/-- Disproves the universal divisibility `h(ℚ(√d)) ∣ h_{4d}⁺` for positive integers `d` with
`(d : ℚ)` nonsquare and `φ(d) > 4`: at `d = 15`, one has `φ(15) = 8 > 4` and `h(ℚ(√15)) = 2`,
whereas the maximal real subfield of `ℚ(ζ₆₀)` has class number `h₆₀⁺ = 1`. -/
theorem not_lemma_l2 :
    ¬ (∀ (d : ℕ) [Fact (¬ IsSquare (d : ℚ))], 0 < d → 4 < Nat.totient d →
      NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) ∣
        NumberField.classNumber
          (NumberField.maximalRealSubfield (CyclotomicField (4 * d) ℚ))) := by
  intro h
  have hdvd := @h 15 instFactNotIsSquareRatFifteen (by decide)
    (by rw [nat_totient_fifteen]; decide)
  rw [show (4 * 15 : ℕ) = 60 by rfl, classNumber_realCyclotomic_sixty] at hdvd
  change NumberField.classNumber (QuadraticAlgebra ℚ 15 0) ∣ 1 at hdvd
  rw [classNumber_quadraticAlgebra_fifteen] at hdvd
  exact absurd hdvd (by decide)

/-- Disproves the universal divisibility `h(ℚ(√d)) ∣ h_{4d}⁺` even under the stronger
hypotheses `d > 1`, `Squarefree d`, `d ≡ 3 (mod 4)`, `(d : ℚ)` nonsquare, and `φ(d) > 4`:
taking `d = 15` yields `h(ℚ(√15)) = 2 ∤ 1 = h₆₀⁺`. -/
theorem not_lemma_l2_squarefree_mod_four :
    ¬ (∀ (d : ℕ) [Fact (¬ IsSquare (d : ℚ))], 1 < d → Squarefree d → d % 4 = 3 →
      4 < Nat.totient d →
      NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) ∣
        NumberField.classNumber
          (NumberField.maximalRealSubfield (CyclotomicField (4 * d) ℚ))) := by
  intro h
  have hdvd := @h 15 instFactNotIsSquareRatFifteen (by decide) nat_squarefree_fifteen
    (by decide) (by rw [nat_totient_fifteen]; decide)
  rw [show (4 * 15 : ℕ) = 60 by rfl, classNumber_realCyclotomic_sixty] at hdvd
  change NumberField.classNumber (QuadraticAlgebra ℚ 15 0) ∣ 1 at hdvd
  rw [classNumber_quadraticAlgebra_fifteen] at hdvd
  exact absurd hdvd (by decide)

/-- Disproves the universal inequality `h_{4d}⁺ > 1` for `d = F.d n` (`F : CFFamily`, `n ≥ 1`)
with `Squarefree d` and `d ≡ 3 (mod 4)`, both without and with the extra hypothesis `φ(d) > 4`:
`(t2One, 1)` gives `d = 3` (`h₁₂⁺ = 1`), and `(t4OneOneOne, 1)` gives `d = 7` (`φ(7) = 6 > 4`,
`h₂₈⁺ = 1`). -/
theorem not_theorem_t11 :
    (¬ (∀ (F : CFFamily) (n : ℕ), 1 ≤ n → Squarefree (F.d n) → F.d n % 4 = 3 →
      1 < NumberField.classNumber
        (NumberField.maximalRealSubfield (CyclotomicField (4 * F.d n) ℚ)))) ∧
    (¬ (∀ (F : CFFamily) (n : ℕ), 1 ≤ n → Squarefree (F.d n) → F.d n % 4 = 3 →
      4 < Nat.totient (F.d n) →
      1 < NumberField.classNumber
        (NumberField.maximalRealSubfield (CyclotomicField (4 * F.d n) ℚ)))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlt := h t2One 1 le_rfl (by simpa only [t2One_d_one] using nat_squarefree_three)
      (by rw [t2One_d_one])
    rw [t2One_d_one, show (4 * 3 : ℕ) = 12 by rfl, classNumber_realCyclotomic_twelve] at hlt
    exact absurd hlt (by decide)
  · have hlt := h t4OneOneOne 1 le_rfl
      (by simpa only [t4OneOneOne_d_one] using nat_squarefree_seven)
      (by rw [t4OneOneOne_d_one]) (by rw [t4OneOneOne_d_one, nat_totient_seven]; decide)
    rw [t4OneOneOne_d_one, show (4 * 7 : ℕ) = 28 by rfl,
      classNumber_realCyclotomic_twentyEight] at hlt
    exact absurd hlt (by decide)

/-- Disproves the universal inequality `h_{4d}⁺ > 1` for `d = F.d n` (`F : CFFamily`, `n ≥ 1`)
even under all of `Squarefree d`, `d ≡ 3 (mod 4)`, `(d : ℚ)` nonsquare, `φ(d) > 4`,
`h(ℚ(√d)) > 1`, and `(F.p n, F.q)` being a fundamental Pell solution: `(t2One, 2)` yields
`d = 15` with `h(ℚ(√15)) = 2` yet `h₆₀⁺ = 1`. -/
theorem not_theorem_t11_of_classNumber_gt_one :
    ¬ (∀ (F : CFFamily) (n : ℕ) [Fact (¬ IsSquare (F.d n : ℚ))],
      1 ≤ n → Squarefree (F.d n) → F.d n % 4 = 3 → 4 < Nat.totient (F.d n) →
      1 < NumberField.classNumber (QuadraticAlgebra ℚ (F.d n : ℚ) 0) →
      (∃ h : (F.p n) ^ 2 - (F.d n : ℤ) * (F.q : ℤ) ^ 2 = 1,
        Pell.IsFundamental (Pell.Solution₁.mk (F.p n) (F.q : ℤ) h)) →
      1 < NumberField.classNumber
        (NumberField.maximalRealSubfield (CyclotomicField (4 * F.d n) ℚ))) := by
  intro h
  have h15_sf : Squarefree (t2One.d 2) := by
    simpa only [t2One_d_two] using nat_squarefree_fifteen
  have hd2_q : (t2One.d 2 : ℚ) = (15 : ℚ) := by rw [t2One_d_two]; norm_num
  let inst : Fact (¬ IsSquare (t2One.d 2 : ℚ)) := ⟨by
    rw [hd2_q]; exact instFactNotIsSquareRatFifteen.out⟩
  have hcn := @classNumber_quadraticAlgebra_congr (t2One.d 2 : ℚ) 15 inst
    instFactNotIsSquareRatFifteen hd2_q
  change NumberField.classNumber (QuadraticAlgebra ℚ (t2One.d 2 : ℚ) 0) =
    NumberField.classNumber (QuadraticAlgebra ℚ 15 0) at hcn
  have hquad : 1 < NumberField.classNumber (QuadraticAlgebra ℚ (t2One.d 2 : ℚ) 0) := by
    rw [hcn, classNumber_quadraticAlgebra_fifteen]
    decide
  have hfund : ∃ h1 : (t2One.p 2) ^ 2 - (t2One.d 2 : ℤ) * (t2One.q : ℤ) ^ 2 = 1,
      Pell.IsFundamental (Pell.Solution₁.mk (t2One.p 2) (t2One.q : ℤ) h1) :=
    t2One_isFundamental (by omega) (by rw [t2One_d_two]; exact not_isSquare_fifteen_nat)
  have hlt := @h t2One 2 inst (by omega) h15_sf (by rw [t2One_d_two])
    (by rw [t2One_d_two, nat_totient_fifteen]; decide) hquad hfund
  rw [t2One_d_two, show (4 * 15 : ℕ) = 60 by rfl, classNumber_realCyclotomic_sixty] at hlt
  exact absurd hlt (by decide)

/-- Disproves the universal insolvability of `x ^ 2 - (F.d n : ℤ) * y ^ 2 = ±p` in integers
`x, y` for `F : CFFamily`, `n ≥ 1` with `Squarefree (F.d n)` and `F.d n ≡ 3 (mod 4)`, and primes
`p ≡ 1 (mod 4)`: `(t4OneOneOne, 1)` gives `t4OneOneOne.d 1 = 7`, where `p = 29 ≡ 1 (mod 4)`
satisfies `6 ^ 2 - 7 * 1 ^ 2 = 29`. -/
theorem not_lemma_l1 :
    ¬ (∀ (F : CFFamily) (n : ℕ), 1 ≤ n → Squarefree (F.d n) → F.d n % 4 = 3 →
      ∀ p : ℕ, p.Prime → p % 4 = 1 →
        ∀ x y : ℤ, x ^ 2 - (F.d n : ℤ) * y ^ 2 ≠ (p : ℤ) ∧
          x ^ 2 - (F.d n : ℤ) * y ^ 2 ≠ -(p : ℤ)) := by
  intro h
  have hsol := (h t4OneOneOne 1 le_rfl
    (by simpa only [t4OneOneOne_d_one] using nat_squarefree_seven)
    (by rw [t4OneOneOne_d_one]) 29 (by decide) (by decide) 6 1).1
  rw [t4OneOneOne_d_one] at hsol
  exact hsol (by decide)

/-- Disproves the universal insolvability of `x ^ 2 - (F.d n : ℤ) * y ^ 2 = ±p` in integers
`x, y` even under the additional hypotheses `(F.d n : ℚ)` nonsquare, `φ(F.d n) > 4`, and
`h(ℚ(√(F.d n))) > 1`: at `(t2One, 2)` (`t2One.d 2 = 15`, `φ(15) = 8`, `h(ℚ(√15)) = 2`) and prime
`p = 61 ≡ 1 (mod 4)`, `(x, y) = (11, 2)` satisfies `11 ^ 2 - 15 * 2 ^ 2 = 61`. -/
theorem not_lemma_l1_of_classNumber_gt_one :
    ¬ (∀ (F : CFFamily) (n : ℕ) [Fact (¬ IsSquare (F.d n : ℚ))],
      1 ≤ n → Squarefree (F.d n) → F.d n % 4 = 3 → 4 < Nat.totient (F.d n) →
      1 < NumberField.classNumber (QuadraticAlgebra ℚ (F.d n : ℚ) 0) →
      ∀ p : ℕ, p.Prime → p % 4 = 1 →
        ∀ x y : ℤ, x ^ 2 - (F.d n : ℤ) * y ^ 2 ≠ (p : ℤ) ∧
          x ^ 2 - (F.d n : ℤ) * y ^ 2 ≠ -(p : ℤ)) := by
  intro h
  have hd2_q : (t2One.d 2 : ℚ) = (15 : ℚ) := by rw [t2One_d_two]; norm_num
  let inst : Fact (¬ IsSquare (t2One.d 2 : ℚ)) := ⟨by
    rw [hd2_q]; exact instFactNotIsSquareRatFifteen.out⟩
  have hcn := @classNumber_quadraticAlgebra_congr (t2One.d 2 : ℚ) 15 inst
    instFactNotIsSquareRatFifteen hd2_q
  change NumberField.classNumber (QuadraticAlgebra ℚ (t2One.d 2 : ℚ) 0) =
    NumberField.classNumber (QuadraticAlgebra ℚ 15 0) at hcn
  have hquad : 1 < NumberField.classNumber (QuadraticAlgebra ℚ (t2One.d 2 : ℚ) 0) := by
    rw [hcn, classNumber_quadraticAlgebra_fifteen]
    decide
  have hsol := (@h t2One 2 inst (by omega)
    (by simpa only [t2One_d_two] using nat_squarefree_fifteen) (by rw [t2One_d_two])
    (by rw [t2One_d_two, nat_totient_fifteen]; decide) hquad 61 (by decide) (by decide) 11 2).1
  rw [t2One_d_two] at hsol
  exact hsol (by decide)

/-- Disproves the universal Legendre symbol identity `legendreSym p (F.d n : ℤ) = 1` for
`F : CFFamily`, `n ≥ 1` with `Squarefree (F.d n)` and `F.d n ≡ 3 (mod 4)`, and primes
`p ≡ 1 (mod 4)`, both without and with `φ(F.d n) > 4` and `Nat.Coprime (F.d n) p`: `(t2One, 1)`
with `p = 5` gives `(3 / 5) = -1`, and `(t2One, 2)` with `p = 13` gives `(15 / 13) = -1` (where
`φ(15) = 8 > 4` and `gcd(15, 13) = 1`). -/
theorem not_section4_legendreSym_claim :
    (¬ (∀ (F : CFFamily) (n : ℕ), 1 ≤ n → Squarefree (F.d n) → F.d n % 4 = 3 →
      ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → legendreSym p (F.d n : ℤ) = 1)) ∧
    (¬ (∀ (F : CFFamily) (n : ℕ), 1 ≤ n → Squarefree (F.d n) → F.d n % 4 = 3 →
      4 < Nat.totient (F.d n) →
      ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → Nat.Coprime (F.d n) p →
        legendreSym p (F.d n : ℤ) = 1)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hleg := @h t2One 1 le_rfl (by simpa only [t2One_d_one] using nat_squarefree_three)
      (by rw [t2One_d_one]) 5 ⟨Nat.prime_five⟩ (by decide)
    rw [show (t2One.d 1 : ℤ) = 3 by rw [t2One_d_one]; rfl] at hleg
    have hneg : @legendreSym 5 ⟨Nat.prime_five⟩ 3 = -1 := legendreSym_five_three_eq_neg_one
    rw [hleg] at hneg
    exact absurd hneg (by decide)
  · let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    have hleg := h t2One 2 (by omega)
      (by simpa only [t2One_d_two] using nat_squarefree_fifteen) (by rw [t2One_d_two])
      (by rw [t2One_d_two, nat_totient_fifteen]; decide) 13 (by decide)
      (by rw [t2One_d_two]; decide)
    rw [t2One_d_two, Nat.cast_ofNat] at hleg
    have hneg : legendreSym 13 (15 : ℤ) = -1 := by
      rw [legendreSym.eq_neg_one_iff 13]
      have hmod : ((15 : ℤ) : ZMod 13) = 2 := by decide
      rw [hmod]
      rintro ⟨u, hu⟩
      fin_cases u <;> revert hu <;> decide
    rw [hleg] at hneg
    exact absurd hneg (by decide)

/-- Disproves the universal parity equivalence for periodic square-root continued fractions: it
is false that for every nonempty palindromic list `a` of positive integers, infinitely many
nonsquare squarefree `d` with `d ≡ 2` or `3 (mod 4)` satisfy `HasPeriodicSqrtCF a d z` (for
some `z ≥ 1`) if and only if `qSeq a a.length` is odd or both `qSeq a a.length` and
`qSeq a ((a.length : ℤ) - 1) * qSeq a ((a.length : ℤ) - 2)` are even. Indeed, `a = [1, 2, 1]`
has `q₃ = 4` even and `q₂ q₁ = 3` odd, yet admits infinitely many squarefree `d ≡ 3 (mod 4)`. -/
theorem not_prop1_parity_iff :
    ¬ (∀ (a : List ℕ), a ≠ [] → (∀ x ∈ a, 0 < x) → a.reverse = a →
      ({d : ℕ | ∃ z : ℕ, 1 ≤ z ∧ ¬ IsSquare d ∧ Squarefree d ∧
        (d % 4 = 2 ∨ d % 4 = 3) ∧ HasPeriodicSqrtCF a d z}.Infinite ↔
          Odd (qSeq a a.length) ∨
            (Even (qSeq a a.length) ∧
              Even (qSeq a ((a.length : ℤ) - 1) * qSeq a ((a.length : ℤ) - 2))))) := by
  intro h
  obtain ⟨hpos, hsymm, _, _, hnot, hinf⟩ := prop1_parity_iff_forward_counterexample
  have hpar := (h [1, 2, 1] (by decide) hpos hsymm).mp hinf
  rw [show ([1, 2, 1] : List ℕ).length = 3 by rfl] at hpar
  exact hnot (by simpa using hpar)

private lemma pell_isFundamental_of_eq {d₁ d₂ x₁ y₁ x₂ y₂ : ℤ}
    (hd : d₁ = d₂) (hx : x₁ = x₂) (hy : y₁ = y₂)
    (h₁ : x₁ ^ 2 - d₁ * y₁ ^ 2 = 1) (h₂ : x₂ ^ 2 - d₂ * y₂ ^ 2 = 1)
    (hf : Pell.IsFundamental (Pell.Solution₁.mk x₁ y₁ h₁)) :
    Pell.IsFundamental (Pell.Solution₁.mk x₂ y₂ h₂) := by
  subst hd hx hy
  exact hf

/-- Disproves the universal fundamental-unit property for `F : CFFamily` and `n ≥ 1` with
`Squarefree (F.d n)` and `F.d n ≡ 3 (mod 4)`: `(F.p n, F.q)` need not be a fundamental Pell
solution (`Pell.IsFundamental`). At `(t6Alt, 1)`, one obtains `t6Alt.d 1 = 3` and
`(t6Alt.p 1, t6Alt.q) = (26, 15)`, which is not fundamental because `(2, 1)` is a smaller
solution for `d = 3`. -/
theorem not_prop1_fundamental_unit :
    ¬ (∀ (F : CFFamily) (n : ℕ), 1 ≤ n → Squarefree (F.d n) → F.d n % 4 = 3 →
      ∀ h : (F.p n) ^ 2 - (F.d n : ℤ) * (F.q : ℤ) ^ 2 = 1,
        Pell.IsFundamental (Pell.Solution₁.mk (F.p n) (F.q : ℤ) h)) := by
  intro h
  have hd1 : t6Alt.d 1 = 3 := by
    have heq := t6Alt.d_eq (n := 1) le_rfl
    rw [show t6Alt.alpha = 900 by decide, show t6Alt.beta = -1696 by decide,
      show t6Alt.gamma = 799 by decide] at heq
    omega
  have hp1 : t6Alt.p 1 = 26 := by
    rw [t6Alt.p_linear le_rfl, show t6Alt.q = 15 by decide, show t6Alt.mu = -29 by decide,
      show t6Alt.R = 11 by decide]
    norm_num
  have hq1 : t6Alt.q = 15 := by decide
  have hpell : (t6Alt.p 1) ^ 2 - (t6Alt.d 1 : ℤ) * (t6Alt.q : ℤ) ^ 2 = 1 := by
    rw [hd1, hp1, hq1]; decide
  have hfund := h t6Alt 1 le_rfl (by simpa only [hd1] using nat_squarefree_three)
    (by rw [hd1]) hpell
  obtain ⟨h0, hnot⟩ := prop1_fundamental_unit_counterexample.2.2.2.1
  exact hnot (pell_isFundamental_of_eq (by rw [hd1]; rfl) hp1 (by rw [hq1]; rfl) hpell h0 hfund)

end Papers.arxiv_2205_07016
