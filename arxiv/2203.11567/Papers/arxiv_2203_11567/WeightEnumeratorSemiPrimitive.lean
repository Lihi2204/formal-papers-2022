module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Minjia Shi, "The b-symbol
   weight distribution of irreducible cyclic codes and related consequences", arXiv:2203.11567
   (v1), https://arxiv.org/abs/2203.11567. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.Coding.BSymbolBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2203_11567.Defs
public import Papers.arxiv_2203_11567.GaussianPeriods
public import Papers.arxiv_2203_11567.WeightEnumerator

import Mathlib.Tactic.FinCases
import Papers.arxiv_2203_11567.CyclicBSymbol
import Papers.arxiv_2203_11567.WeightEnumeratorCases
import Papers.arxiv_2203_11567.WeightEnumeratorLemSix

/-!
# Semi-Primitive $b$-Symbol Weight Enumerators (Theorem 20, )

Formalization of Section 3.4 of `arXiv:2203.11567v1` (Theorem 20, ,
`main.tex:830–904`), together with the automatic even-`γ` bound `N₁ ≤ √Q`, the sharp repaired
condition `1 ≤ b ≤ m`, and the literal counterexample when `b > m`.

## Main declarations

* `Papers.arxiv_2203_11567.n1Param_sq_le_of_even_gamma`,
  `Papers.arxiv_2203_11567.n1Param_le_sqrt_of_even_gamma`,
  `Papers.arxiv_2203_11567.qOrderMod_eq_finrank_of_n1Param_le_sqrt`:
  when `Even γ` (`0 < γ`, `0 < j`, `N₁ ∣ p^j + 1`, `Q = p^{2 j γ}`), `N₁^2 ≤ Q` holds
  automatically; combined with the odd-`γ` bound `N₁ ≤ p^{j γ}`, this yields `k₀ = m`.
* `Papers.arxiv_2203_11567.bSymbolWeight_irrCyclicWord_semiprimitive`,
  `Papers.arxiv_2203_11567.bSymbolWeightPolynomial_semiprimitive`:
  repaired semi-primitive weight evaluation and complete $b$-symbol weight enumerator
  (Theorem 20, ) for `1 ≤ b ≤ m` across both Gaussian-period regimes.
* `Papers.arxiv_2203_11567.thm16_literal_b_gt_m_counterexample`:
  literal counterexample over `(ZMod 2, GaloisField 2 4, N = 3, j = 1, γ = 2, b = 5)` showing that
  Theorem 20 fails for `b > m` (`w_5(c(1)) = 5`, `#U(5, 0, 3) = 10`,
  `96 ∤ 492`, and `492 / 96 = 41 / 8 ≠ 5`).

## Source correspondence

* `main.tex` (`arXiv:2203.11567v1`, Section 3.4):
  * Theorem 20 (, L832–900): `n1Param_sq_le_of_even_gamma`,
    `qOrderMod_eq_finrank_of_n1Param_le_sqrt`, `bSymbolWeight_irrCyclicWord_semiprimitive`,
    `bSymbolWeightPolynomial_semiprimitive`, `thm16_literal_b_gt_m_counterexample`.

## Formalization Notes

* Theorem 20 (, `L832–873`) omits the upper bound `b ≤ m` (the proof uses
  `w_b(c(β))` expressed via `#U(b, j, N₁)` under `b ≤ k₀ = m` via Theorem 8); at
  `(ZMod 2, GaloisField 2 4, N = 3, j = 1, γ = 2)` and `b = 5 > 4 = m`, all stated hypotheses
  hold while `w_5(c(1)) = 5` and the formula yields `492 / 96 = 41 / 8 ≠ 5`
  (`thm16_literal_b_gt_m_counterexample`).
-/

public section

namespace Papers.arxiv_2203_11567

open Finset Polynomial

/-! ### Semi-Primitive `N₁ ≤ √Q` and `k₀ = m` Bounds -/

section SemiPrimitiveBounds

/-- In the semi-primitive regime `Q = p ^ (2 * j * γ)` with `N₁ ∣ p ^ j + 1`, whenever `γ` is
even (`0 < γ`, `0 < j`, `1 < p`), `N₁ ^ 2 ≤ Q` holds automatically. -/
theorem n1Param_sq_le_of_even_gamma {p j γ N : ℕ} {Fq FQ : Type*} [Fintype Fq] [Fintype FQ]
    (hj : 0 < j) (hγ : 0 < γ) (hγ_even : Even γ) (hp : 1 < p)
    (hcard : Fintype.card FQ = p ^ (2 * j * γ)) (hN1_dvd : n1Param Fq FQ N ∣ p ^ j + 1) :
    n1Param Fq FQ N ^ 2 ≤ Fintype.card FQ := by
  have hle : n1Param Fq FQ N ≤ p ^ j + 1 := Nat.le_of_dvd (Nat.succ_pos _) hN1_dvd
  have hpj_ge : 2 ≤ p ^ j := by
    calc 2 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right (by omega) hj
  have hle_sq : n1Param Fq FQ N ≤ p ^ (2 * j) := by
    rw [show 2 * j = j + j by omega, pow_add]
    nlinarith
  obtain ⟨t, ht⟩ := hγ_even
  have h2γ : 2 ≤ γ := by omega
  calc n1Param Fq FQ N ^ 2
      ≤ (p ^ (2 * j)) ^ 2 := Nat.pow_le_pow_left hle_sq 2
    _ = p ^ (2 * j * 2) := (pow_mul p (2 * j) 2).symm
    _ ≤ p ^ (2 * j * γ) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left (2 * j) h2γ)
    _ = Fintype.card FQ := hcard.symm

/-- When `γ` is even (`0 < γ`, `0 < j`, `1 < p`, `Q = p ^ (2 * j * γ)`, `N₁ ∣ p ^ j + 1`),
`N₁ ≤ p ^ (j * γ)` (i.e., `N₁ ≤ √Q`) holds automatically. -/
theorem n1Param_le_sqrt_of_even_gamma {p j γ N : ℕ} {Fq FQ : Type*} [Fintype Fq] [Fintype FQ]
    (hj : 0 < j) (hγ : 0 < γ) (hγ_even : Even γ) (hp : 1 < p)
    (hcard : Fintype.card FQ = p ^ (2 * j * γ)) (hN1_dvd : n1Param Fq FQ N ∣ p ^ j + 1) :
    n1Param Fq FQ N ≤ p ^ (j * γ) := by
  have hsq := n1Param_sq_le_of_even_gamma hj hγ hγ_even hp hcard hN1_dvd
  rw [hcard, show 2 * j * γ = j * γ * 2 by ring, pow_mul] at hsq
  exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq

/-- In the semi-primitive regime (`Q = p ^ (2 * j * γ)`, `0 < j`, `N₁ ∣ p ^ j + 1`), if
`Odd γ → N₁ ≤ p ^ (j * γ)`, then `N₁ ^ 2 ≤ Q` and hence `k₀ = Module.finrank Fq FQ`. -/
theorem qOrderMod_eq_finrank_of_n1Param_le_sqrt {p j γ N : ℕ} {Fq FQ : Type*} [Field Fq]
    [Fintype Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ] (hN : N ∣ Fintype.card FQ - 1)
    (hj : 0 < j) (hp : 1 < p) (hcard : Fintype.card FQ = p ^ (2 * j * γ))
    (hN1_dvd : n1Param Fq FQ N ∣ p ^ j + 1)
    (hN1_le : Odd γ → n1Param Fq FQ N ≤ p ^ (j * γ)) :
    qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) = Module.finrank Fq FQ := by
  have hγ_pos : 0 < γ := by
    by_contra h0
    have hγ0 : γ = 0 := by omega
    have h1 : 1 < Fintype.card FQ := Fintype.one_lt_card
    rw [hcard, hγ0, mul_zero, pow_zero] at h1
    omega
  apply qOrderMod_eq_finrank_of_n1Param_sq_le Fq FQ hN
  rcases Nat.even_or_odd γ with hγ_even | hγ_odd
  · exact n1Param_sq_le_of_even_gamma hj hγ_pos hγ_even hp hcard hN1_dvd
  · calc n1Param Fq FQ N ^ 2 ≤ (p ^ (j * γ)) ^ 2 := Nat.pow_le_pow_left (hN1_le hγ_odd) 2
      _ = p ^ (2 * j * γ) := by rw [← pow_mul]; congr 1; ring
      _ = Fintype.card FQ := hcard.symm

end SemiPrimitiveBounds

/-! ### Repaired Theorem 20 (, `L832–900`) and Counterexample -/

section SemiPrimitiveEnumerator

private lemma uSet_mod {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ]
    [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N b j k : ℕ} {α : FQˣ}
    (hα : IsPrimitiveElem α) (hk : k ∣ Fintype.card FQ - 1) :
    uSet Fq FQ N α b (j % k) k = uSet Fq FQ N α b j k := by
  ext u
  simp only [mem_uSet_iff, cyclotomicClass_mod hα hk]

private lemma add_sub_mod_eq {k i j₀ : ℕ} (hk : 0 < k) (hj₀ : j₀ < k) :
    (i + (k + j₀ - i % k) % k) % k = j₀ := by
  have hi : i % k < k := Nat.mod_lt i hk
  have hadd : (i % k + (k + j₀ - i % k) % k) % k = (i % k + (k + j₀ - i % k)) % k := by
    have hm := (Nat.add_mod (i % k) (k + j₀ - i % k) k).symm
    rwa [Nat.mod_eq_of_lt hi] at hm
  have hsum : i % k + (k + j₀ - i % k) = k + j₀ := by omega
  rw [Nat.add_mod, Nat.mod_mod, hadd, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hj₀]

private lemma card_uSet_eq_of_add_modEq {Fq FQ : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N b N₁ i j₀ k : ℕ}
    {α : FQˣ} (hα : IsPrimitiveElem α) (hN1_dvd : N₁ ∣ Fintype.card FQ - 1)
    (hN1_pos : 0 < N₁) (hj₀ : j₀ < N₁) (hcongr : i + k ≡ j₀ [MOD N₁]) :
    (uSet Fq FQ N α b k N₁).card =
      (uSet Fq FQ N α b ((N₁ + j₀ - i % N₁) % N₁) N₁).card := by
  set j := (N₁ + j₀ - i % N₁) % N₁
  have hj_lt : j < N₁ := Nat.mod_lt _ hN1_pos
  have hij : (i + j) % N₁ = j₀ := add_sub_mod_eq hN1_pos hj₀
  have hmod : i + k ≡ i + j [MOD N₁] := by
    rw [Nat.ModEq] at hcongr ⊢
    rw [hcongr, Nat.mod_eq_of_lt hj₀, hij]
  have hk_mod : k ≡ j [MOD N₁] := Nat.ModEq.add_left_cancel' i hmod
  have hk_eq : k % N₁ = j := by rwa [Nat.ModEq, Nat.mod_eq_of_lt hj_lt] at hk_mod
  rw [← uSet_mod hα hN1_dvd, hk_eq]

/-- **Repaired Theorem (, `main.tex:832–900`, word weights)**: in the
semi-primitive regime (`Q = p ^ (2 * j * γ)`, `0 < j`, `N₁ ∣ p ^ j + 1`, and `Odd γ → N₁ ≤ √Q`),
for `1 ≤ b ≤ m`, `k₀ = m` holds automatically and `w_b(c(β))` satisfies both Gaussian-period
formulas on `{0}` and `C_i^{(N₁, Q)}` (`i < N₁`). -/
theorem bSymbolWeight_irrCyclicWord_semiprimitive (p : ℕ) [NeZero p] {Fq FQ : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ]
    [Algebra Fq FQ] [CharP FQ p] {N b j γ : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    (hj : 0 < j) (hN1_dvd : n1Param Fq FQ N ∣ p ^ j + 1)
    (hcard : Fintype.card FQ = p ^ (2 * j * γ))
    (hN1_le : Odd γ → n1Param Fq FQ N ≤ p ^ (j * γ))
    {α : FQˣ} (hα : IsPrimitiveElem α) (hb : 1 ≤ b) (hbm : b ≤ Module.finrank Fq FQ) :
    let q := Fintype.card Fq
    let Q := Fintype.card FQ
    let N₁ := n1Param Fq FQ N
    let r := p ^ (j * γ)
    let j₁ : ℕ → ℕ := fun i ↦ (N₁ + N₁ / 2 - i % N₁) % N₁
    let j₂ : ℕ → ℕ := fun i ↦ (N₁ - i % N₁) % N₁
    let num₁ : ℕ → ℤ := fun i ↦ ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + (r : ℤ)) -
      (N₁ : ℤ) * (r : ℤ) * ((uSet Fq FQ N α b (j₁ i) N₁).card : ℤ)
    let num₂ : ℕ → ℤ := fun i ↦ ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) - (-1 : ℤ) ^ γ * (r : ℤ)) +
      (-1 : ℤ) ^ γ * (N₁ : ℤ) * (r : ℤ) * ((uSet Fq FQ N α b (j₂ i) N₁).card : ℤ)
    let u₁ : ℕ → ℕ := fun i ↦ (num₁ i / ((q ^ b * N : ℕ) : ℤ)).toNat
    let u₂ : ℕ → ℕ := fun i ↦ (num₂ i / ((q ^ b * N : ℕ) : ℤ)).toNat
    qOrderMod q ((Q - 1) / N) = Module.finrank Fq FQ ∧
    TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α 0) = 0 ∧
    (Odd γ ∧ Odd p ∧ Odd ((p ^ j + 1) / N₁) →
      (∀ i < N₁, i + j₁ i ≡ N₁ / 2 [MOD N₁]) ∧
      (∀ i < N₁, ((q ^ b * N : ℕ) : ℤ) ∣ num₁ i) ∧
      (∀ i < N₁, (u₁ i : ℝ) =
        (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) + Real.sqrt Q) -
          (N₁ : ℝ) * Real.sqrt Q * ((uSet Fq FQ N α b (j₁ i) N₁).card : ℝ)) /
          ((q ^ b * N : ℕ) : ℝ)) ∧
      (∀ i < N₁, ∀ k, i + k ≡ N₁ / 2 [MOD N₁] →
        (uSet Fq FQ N α b k N₁).card = (uSet Fq FQ N α b (j₁ i) N₁).card) ∧
      (∀ i < N₁, ∀ β ∈ cyclotomicClass FQ N₁ α i,
        TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) = u₁ i)) ∧
    (¬ (Odd γ ∧ Odd p ∧ Odd ((p ^ j + 1) / N₁)) →
      (∀ i < N₁, i + j₂ i ≡ 0 [MOD N₁]) ∧
      (∀ i < N₁, ((q ^ b * N : ℕ) : ℤ) ∣ num₂ i) ∧
      (∀ i < N₁, (u₂ i : ℝ) =
        (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) - (-1 : ℝ) ^ γ * Real.sqrt Q) +
          (-1 : ℝ) ^ γ * (N₁ : ℝ) * Real.sqrt Q * ((uSet Fq FQ N α b (j₂ i) N₁).card : ℝ)) /
          ((q ^ b * N : ℕ) : ℝ)) ∧
      (∀ i < N₁, ∀ k, i + k ≡ 0 [MOD N₁] →
        (uSet Fq FQ N α b k N₁).card = (uSet Fq FQ N α b (j₂ i) N₁).card) ∧
      (∀ i < N₁, ∀ β ∈ cyclotomicClass FQ N₁ α i,
        TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) = u₂ i)) := by
  intro q Q N₁ r j₁ j₂ num₁ num₂ u₁ u₂
  have hp_prime : p.Prime := CharP.char_is_prime FQ p
  have hN1_spec := n1Param_dvd_and_pos Fq FQ hN
  have hN1_dvd_Q : N₁ ∣ Q - 1 := hN1_spec.2.2.1
  have hN1_pos : 0 < N₁ := hN1_spec.2.2.2
  have hk0 : qOrderMod q ((Q - 1) / N) = Module.finrank Fq FQ :=
    qOrderMod_eq_finrank_of_n1Param_le_sqrt hN hj hp_prime.one_lt hcard hN1_dvd hN1_le
  have hbk : b ≤ qOrderMod q ((Q - 1) / N) := by rw [hk0]; exact hbm
  have hr_sq : r ^ 2 = Q := by
    dsimp [r, Q]; rw [hcard, ← pow_mul]; congr 1; ring
  have hsqrt : (Real.sqrt (Q : ℝ) : ℂ) = (r : ℂ) := by
    have hr : (Q : ℝ) = (r : ℝ) ^ 2 := by exact_mod_cast hr_sq.symm
    rw [hr, Real.sqrt_sq (Nat.cast_nonneg r), Complex.ofReal_natCast]
  have hsemi := gaussianPeriod_semiprimitive p hN1_pos hj hN1_dvd hcard hα
  have hmem : ∀ i : ℕ, (α : FQ) ^ i ∈ cyclotomicClass FQ N₁ α i := fun i ↦
    (mem_cyclotomicClass_iff hα hN1_dvd_Q).mpr ⟨0, by simp⟩
  refine ⟨hk0, by simp [TauCeti.bSymbolWeight_zero], fun hcond ↦ ?_, fun hnot ↦ ?_⟩
  · have hN1_even : Even N₁ := by
      have hpj1_even : Even (p ^ j + 1) := hcond.2.1.pow.add_one
      have hmul : N₁ * ((p ^ j + 1) / N₁) = p ^ j + 1 := Nat.mul_div_cancel' hN1_dvd
      by_contra hodd
      have hmul_odd : Odd (N₁ * ((p ^ j + 1) / N₁)) :=
        (Nat.not_even_iff_odd.mp hodd).mul hcond.2.2
      rw [hmul] at hmul_odd
      exact (Nat.not_odd_iff_even.mpr hpj1_even) hmul_odd
    have hhalf_lt : N₁ / 2 < N₁ := by obtain ⟨t, ht⟩ := hN1_even; omega
    obtain ⟨hgp_half', hgp_ne'⟩ := hsemi.1 hcond
    have hgp_half : gaussianPeriod p FQ N₁ α (N₁ / 2) =
        (-1 + ((1 : ℤ) : ℂ) * ((N₁ : ℂ) - 1) * (r : ℂ)) / (N₁ : ℂ) := by
      rw [hgp_half', show (Fintype.card FQ : ℝ) = (Q : ℝ) from rfl, hsqrt]; push_cast; ring
    have hgp_ne : ∀ k < N₁, k ≠ N₁ / 2 →
        gaussianPeriod p FQ N₁ α k = (-1 - ((1 : ℤ) : ℂ) * (r : ℂ)) / (N₁ : ℂ) := by
      intro k hk hne
      have hk_mod : k % N₁ ≠ N₁ / 2 := by rwa [Nat.mod_eq_of_lt hk]
      rw [hgp_ne' k hk_mod, show (Fintype.card FQ : ℝ) = (Q : ℝ) from rfl, hsqrt]
      push_cast; ring
    have hw : ∀ i < N₁, ∀ {β : FQ}, β ∈ cyclotomicClass FQ N₁ α i →
        ((q ^ b * N : ℕ) : ℤ) ∣ num₁ i ∧
        TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) = u₁ i ∧
        (TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) : ℝ) =
          (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) + Real.sqrt Q) -
            (N₁ : ℝ) * Real.sqrt Q * ((uSet Fq FQ N α b (j₁ i) N₁).card : ℝ)) /
            ((q ^ b * N : ℕ) : ℝ) := by
      intro i _ β hβ
      have hres := bSymbolWeight_of_twoValued_gaussianPeriod p (1 : ℤ) hN rfl hα hb hbk hr_sq
        hhalf_lt hgp_half hgp_ne (i := i) hβ
      have hnum_eq : ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + (1 : ℤ) * (r : ℤ)) -
          (1 : ℤ) * (N₁ : ℤ) * (r : ℤ) * ((uSet Fq FQ N α b (j₁ i) N₁).card : ℤ) = num₁ i := by
        dsimp [num₁]; ring
      refine ⟨?_, ?_, ?_⟩
      · rw [← hnum_eq]; exact hres.1
      · rw [hres.2.1]; dsimp only [u₁]; rw [hnum_eq]
      · rw [hres.2.2]; dsimp only [j₁, q, Q, N₁]; simp
    refine ⟨fun i _ ↦ ?_, fun i hi ↦ (hw i hi (hmem i)).1, fun i hi ↦ ?_,
      fun i _ k hk ↦ card_uSet_eq_of_add_modEq hα hN1_dvd_Q hN1_pos hhalf_lt hk,
      fun i hi β hβ ↦ (hw i hi hβ).2.1⟩
    · rw [Nat.ModEq, add_sub_mod_eq hN1_pos hhalf_lt, Nat.mod_eq_of_lt hhalf_lt]
    · have h := hw i hi (hmem i)
      rw [← h.2.1, h.2.2]
  · obtain ⟨hgp0', hgp_ne'⟩ := hsemi.2 hnot
    let sgn2 : ℤ := (-1 : ℤ) ^ (γ + 1)
    have hgp0 : gaussianPeriod p FQ N₁ α 0 =
        (-1 + (sgn2 : ℂ) * ((N₁ : ℂ) - 1) * (r : ℂ)) / (N₁ : ℂ) := by
      rw [hgp0', show (Fintype.card FQ : ℝ) = (Q : ℝ) from rfl, hsqrt]
      dsimp [sgn2]; push_cast; ring
    have hgp_ne : ∀ k < N₁, k ≠ 0 →
        gaussianPeriod p FQ N₁ α k = (-1 - (sgn2 : ℂ) * (r : ℂ)) / (N₁ : ℂ) := by
      intro k hk hne
      have hk_mod : k % N₁ ≠ 0 := by rwa [Nat.mod_eq_of_lt hk]
      rw [hgp_ne' k hk_mod, show (Fintype.card FQ : ℝ) = (Q : ℝ) from rfl, hsqrt]
      dsimp [sgn2]; push_cast; rw [pow_succ]; ring
    have hj₂_eq : ∀ i, (N₁ + 0 - i % N₁) % N₁ = j₂ i := fun i ↦ by simp [j₂]
    have hsgn2_eq : sgn2 = -((-1 : ℤ) ^ γ) := by dsimp [sgn2]; rw [pow_succ]; ring
    have hw : ∀ i < N₁, ∀ {β : FQ}, β ∈ cyclotomicClass FQ N₁ α i →
        ((q ^ b * N : ℕ) : ℤ) ∣ num₂ i ∧
        TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) = u₂ i ∧
        (TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) : ℝ) =
          (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) - (-1 : ℝ) ^ γ * Real.sqrt Q) +
            (-1 : ℝ) ^ γ * (N₁ : ℝ) * Real.sqrt Q * ((uSet Fq FQ N α b (j₂ i) N₁).card : ℝ)) /
            ((q ^ b * N : ℕ) : ℝ) := by
      intro i _ β hβ
      have hres := bSymbolWeight_of_twoValued_gaussianPeriod p sgn2 hN rfl hα hb hbk hr_sq
        hN1_pos hgp0 hgp_ne (i := i) hβ
      have hnum_eq : ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + sgn2 * (r : ℤ)) -
          sgn2 * (N₁ : ℤ) * (r : ℤ) * ((uSet Fq FQ N α b (j₂ i) N₁).card : ℤ) = num₂ i := by
        dsimp [num₂]; rw [hsgn2_eq]; ring
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [q, Q, N₁, r] at hnum_eq
        rw [← hnum_eq, ← hj₂_eq i]
        exact hres.1
      · rw [hres.2.1]; dsimp only [u₂]; rw [hj₂_eq i, hnum_eq]
      · rw [hres.2.2, hj₂_eq i]
        dsimp only [sgn2, q, Q, N₁]
        push_cast; rw [pow_succ]; ring
    refine ⟨fun i _ ↦ ?_, fun i hi ↦ (hw i hi (hmem i)).1, fun i hi ↦ ?_,
      fun i _ k hk ↦ ?_, fun i hi β hβ ↦ (hw i hi hβ).2.1⟩
    · rw [Nat.ModEq, ← hj₂_eq i, add_sub_mod_eq hN1_pos hN1_pos, Nat.zero_mod]
    · have h := hw i hi (hmem i)
      rw [← h.2.1, h.2.2]
    · rw [← hj₂_eq i]
      exact card_uSet_eq_of_add_modEq hα hN1_dvd_Q hN1_pos hN1_pos hk

/-- **Repaired Theorem (, `main.tex:832–900`, enumerator)**: for `1 ≤ b ≤ m` in
the semi-primitive regime (`Q = p ^ (2 * j * γ)`, `0 < j`, `N₁ ∣ p ^ j + 1`, and
`Odd γ → N₁ ≤ √Q`), the complete $b$-symbol weight enumerator of `C(Q, N)` is
`1 + ((Q - 1) / N₁) ∑_{i=1}^{N₁} T^{u_i}` in both branches. -/
theorem bSymbolWeightPolynomial_semiprimitive (p : ℕ) [NeZero p] {Fq FQ : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ]
    [Algebra Fq FQ] [CharP FQ p] {N b j γ : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    (hj : 0 < j) (hN1_dvd : n1Param Fq FQ N ∣ p ^ j + 1)
    (hcard : Fintype.card FQ = p ^ (2 * j * γ))
    (hN1_le : Odd γ → n1Param Fq FQ N ≤ p ^ (j * γ))
    {α : FQˣ} (hα : IsPrimitiveElem α) (hb : 1 ≤ b) (hbm : b ≤ Module.finrank Fq FQ) :
    let q := Fintype.card Fq
    let Q := Fintype.card FQ
    let N₁ := n1Param Fq FQ N
    let r := p ^ (j * γ)
    let j₁ : ℕ → ℕ := fun i ↦ (N₁ + N₁ / 2 - i % N₁) % N₁
    let j₂ : ℕ → ℕ := fun i ↦ (N₁ - i % N₁) % N₁
    let num₁ : ℕ → ℤ := fun i ↦ ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + (r : ℤ)) -
      (N₁ : ℤ) * (r : ℤ) * ((uSet Fq FQ N α b (j₁ i) N₁).card : ℤ)
    let num₂ : ℕ → ℤ := fun i ↦ ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) - (-1 : ℤ) ^ γ * (r : ℤ)) +
      (-1 : ℤ) ^ γ * (N₁ : ℤ) * (r : ℤ) * ((uSet Fq FQ N α b (j₂ i) N₁).card : ℤ)
    let u₁ : ℕ → ℕ := fun i ↦ (num₁ i / ((q ^ b * N : ℕ) : ℤ)).toNat
    let u₂ : ℕ → ℕ := fun i ↦ (num₂ i / ((q ^ b * N : ℕ) : ℤ)).toNat
    (Odd γ ∧ Odd p ∧ Odd ((p ^ j + 1) / N₁) →
      TauCeti.bSymbolWeightPolynomial b
          (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) =
        1 + Polynomial.C (((Q - 1) / N₁ : ℕ) : ℤ) *
          ∑ i ∈ Finset.Icc 1 N₁, (Polynomial.X : ℤ[X]) ^ u₁ i ∧
      TauCeti.bSymbolWeightPolynomial b
          (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) =
        1 + Polynomial.C (((Q - 1) / N₁ : ℕ) : ℤ) *
          ∑ i ∈ Finset.range N₁, (Polynomial.X : ℤ[X]) ^ u₁ i) ∧
    (¬ (Odd γ ∧ Odd p ∧ Odd ((p ^ j + 1) / N₁)) →
      TauCeti.bSymbolWeightPolynomial b
          (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) =
        1 + Polynomial.C (((Q - 1) / N₁ : ℕ) : ℤ) *
          ∑ i ∈ Finset.Icc 1 N₁, (Polynomial.X : ℤ[X]) ^ u₂ i ∧
      TauCeti.bSymbolWeightPolynomial b
          (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) =
        1 + Polynomial.C (((Q - 1) / N₁ : ℕ) : ℤ) *
          ∑ i ∈ Finset.range N₁, (Polynomial.X : ℤ[X]) ^ u₂ i) := by
  intro q Q N₁ r j₁ j₂ num₁ num₂ u₁ u₂
  have hN1_pos : 0 < N₁ := (n1Param_dvd_and_pos Fq FQ hN).2.2.2
  have hsum_eq : ∀ f : ℕ → ℤ[X], f N₁ = f 0 →
      ∑ i ∈ Finset.Icc 1 N₁, f i = ∑ i ∈ Finset.range N₁, f i := fun f hf ↦ by
    rw [← Finset.Ico_add_one_right_eq_Icc 1 N₁, Finset.sum_Ico_succ_top (by omega : 1 ≤ N₁), hf,
      add_comm, ← Finset.sum_eq_sum_Ico_succ_bot hN1_pos, Nat.Ico_zero_eq_range]
  have hmain :=
    bSymbolWeight_irrCyclicWord_semiprimitive p hN hj hN1_dvd hcard hN1_le hα hb hbm
  have hk0 := hmain.1
  constructor
  · intro hcond
    have hpoly := bSymbolWeightPolynomial_irrCyclicCode_eq hN hα hk0 u₁
      (hmain.2.2.1 hcond).2.2.2.2
    have hper : (Polynomial.X : ℤ[X]) ^ u₁ N₁ = (Polynomial.X : ℤ[X]) ^ u₁ 0 := by
      congr 1; dsimp only [u₁, num₁, j₁]; simp
    exact ⟨by rw [hpoly]; congr 2; exact (hsum_eq _ hper).symm, hpoly⟩
  · intro hnot
    have hpoly := bSymbolWeightPolynomial_irrCyclicCode_eq hN hα hk0 u₂
      (hmain.2.2.2 hnot).2.2.2.2
    have hper : (Polynomial.X : ℤ[X]) ^ u₂ N₁ = (Polynomial.X : ℤ[X]) ^ u₂ 0 := by
      congr 1; dsimp only [u₂, num₂, j₂]; simp
    exact ⟨by rw [hpoly]; congr 2; exact (hsum_eq _ hper).symm, hpoly⟩

/-- **Literal counterexample to unconditioned  (`main.tex:832–873`)**: over
`(ZMod 2, GaloisField 2 4)` with `N = 3`, `j = 1`, `γ = 2`, and `b = 5 > 4 = m`, all stated
hypotheses hold (`s * m = 4` even, `N₁ = 3 > 2`, `1` least with `2^1 ≡ -1 [MOD 3]`,
`Q = 2^(2 * 1 * 2)`, `N₁ ≤ √Q`), yet `1 ∈ C_0^{(3, 16)}`, `w_5(c(1)) = 5`, `#U(5, 0, 3) = 10`,
`96 ∤ 492`, and the formula yields `(492 : ℚ) / 96 = 41 / 8 ≠ 5`. -/
theorem thm16_literal_b_gt_m_counterexample :
    let _ := Fintype.ofFinite (GaloisField 2 4)
    let _ := Classical.decEq (GaloisField 2 4)
    Fintype.card (ZMod 2) = 2 ∧
    Fintype.card (GaloisField 2 4) = 2 ^ (2 * 1 * 2) ∧
    Module.finrank (ZMod 2) (GaloisField 2 4) = 4 ∧
    Even (Module.finrank (ZMod 2) (ZMod 2) * Module.finrank (ZMod 2) (GaloisField 2 4)) ∧
    3 ∣ Fintype.card (GaloisField 2 4) - 1 ∧
    2 < n1Param (ZMod 2) (GaloisField 2 4) 3 ∧
    n1Param (ZMod 2) (GaloisField 2 4) 3 ∣ 2 ^ 1 + 1 ∧
    (∀ j' : ℕ, 0 < j' → j' < 1 → ¬ n1Param (ZMod 2) (GaloisField 2 4) 3 ∣ 2 ^ j' + 1) ∧
    n1Param (ZMod 2) (GaloisField 2 4) 3 ≤ 2 ^ (1 * 2) ∧
    ¬ (Odd 2 ∧ Odd 2 ∧ Odd ((2 ^ 1 + 1) / n1Param (ZMod 2) (GaloisField 2 4) 3)) ∧
    Module.finrank (ZMod 2) (GaloisField 2 4) < 5 ∧
    (∃ α : (GaloisField 2 4)ˣ, IsPrimitiveElem α) ∧
    ∀ α : (GaloisField 2 4)ˣ, IsPrimitiveElem α →
      (1 : GaloisField 2 4) ∈ cyclotomicClass (GaloisField 2 4) 3 α 0 ∧
      TauCeti.bSymbolWeight 5 (irrCyclicWord (ZMod 2) (GaloisField 2 4) 3 α 1) = 5 ∧
      (uSet (ZMod 2) (GaloisField 2 4) 3 α 5 0 3).card = 10 ∧
      ¬ ((Fintype.card (ZMod 2) ^ 5 * 3 : ℕ) : ℤ) ∣
        (((Fintype.card (ZMod 2) ^ 5 - 1 : ℕ) : ℤ) *
            ((Fintype.card (GaloisField 2 4) : ℤ) - (-1 : ℤ) ^ 2 * (2 ^ (1 * 2) : ℤ)) +
          (-1 : ℤ) ^ 2 * (n1Param (ZMod 2) (GaloisField 2 4) 3 : ℤ) * (2 ^ (1 * 2) : ℤ) *
            ((uSet (ZMod 2) (GaloisField 2 4) 3 α 5 0 3).card : ℤ)) ∧
      ((Fintype.card (ZMod 2) ^ 5 - 1 : ℚ) *
          ((Fintype.card (GaloisField 2 4) : ℚ) - (-1 : ℚ) ^ 2 * (2 ^ (1 * 2) : ℚ)) +
        (-1 : ℚ) ^ 2 * (n1Param (ZMod 2) (GaloisField 2 4) 3 : ℚ) * (2 ^ (1 * 2) : ℚ) *
          ((uSet (ZMod 2) (GaloisField 2 4) 3 α 5 0 3).card : ℚ)) /
        ((Fintype.card (ZMod 2) ^ 5 * 3 : ℕ) : ℚ) = 41 / 8 ∧
      (((Fintype.card (ZMod 2) ^ 5 - 1 : ℕ) : ℝ) *
          ((Fintype.card (GaloisField 2 4) : ℝ) -
            (-1 : ℝ) ^ 2 * Real.sqrt (Fintype.card (GaloisField 2 4))) +
        (-1 : ℝ) ^ 2 * (n1Param (ZMod 2) (GaloisField 2 4) 3 : ℝ) *
          Real.sqrt (Fintype.card (GaloisField 2 4)) *
          ((uSet (ZMod 2) (GaloisField 2 4) 3 α 5 0 3).card : ℝ)) /
        ((Fintype.card (ZMod 2) ^ 5 * 3 : ℕ) : ℝ) = 41 / 8 ∧
      (TauCeti.bSymbolWeight 5 (irrCyclicWord (ZMod 2) (GaloisField 2 4) 3 α 1) : ℝ) ≠ 41 / 8 := by
  classical
  intro _ _
  have hQ : Fintype.card (GaloisField 2 4) = 16 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 4 (by norm_num)]
    norm_num
  have hQ_pow : Fintype.card (GaloisField 2 4) = 2 ^ (2 * 1 * 2) := by rw [hQ]; norm_num
  have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hm : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 := GaloisField.finrank 2 (by norm_num)
  have hm_self : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self (ZMod 2)
  have hN : 3 ∣ Fintype.card (GaloisField 2 4) - 1 := by rw [hQ]; norm_num
  have hN1 : n1Param (ZMod 2) (GaloisField 2 4) 3 = 3 := by rw [n1Param_def, hQ, hq]; norm_num
  have hk0 :
      qOrderMod (Fintype.card (ZMod 2)) ((Fintype.card (GaloisField 2 4) - 1) / 3) =
        Module.finrank (ZMod 2) (GaloisField 2 4) :=
    qOrderMod_eq_finrank_of_n1Param_le_sqrt hN one_pos (by norm_num) hQ_pow
      (by rw [hN1]; norm_num) (fun hodd ↦ absurd hodd (by decide))
  refine ⟨hq, hQ_pow, hm, by rw [hm, hm_self]; decide, hN, by rw [hN1]; omega,
    by rw [hN1]; norm_num, fun j' hj'1 hj'2 ↦ by omega, by rw [hN1]; norm_num, by decide,
    by rw [hm]; omega, ?_, fun α hα ↦ ?_⟩
  · obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 4)ˣ)
    exact ⟨α, (isPrimitiveElem_iff α).mpr ((Subgroup.eq_top_iff' _).mpr hα_gen)⟩
  · have h1_mem : (1 : GaloisField 2 4) ∈ cyclotomicClass (GaloisField 2 4) 3 α 0 :=
      (mem_cyclotomicClass_iff hα hN).mpr ⟨0, by simp⟩
    have hinj : Function.Injective (irrCyclicWord (ZMod 2) (GaloisField 2 4) 3 α) :=
      irrCyclicWord_injective_of_qOrderMod_eq_finrank hα hN hk0
    have hc1_ne : irrCyclicWord (ZMod 2) (GaloisField 2 4) 3 α 1 ≠ 0 := fun h0 ↦
      one_ne_zero (hinj (h0.trans (map_zero _).symm))
    have hwt5 : TauCeti.bSymbolWeight 5 (irrCyclicWord (ZMod 2) (GaloisField 2 4) 3 α 1) = 5 := by
      have hle :
          TauCeti.bSymbolWeight 5 (irrCyclicWord (ZMod 2) (GaloisField 2 4) 3 α 1) ≤ 5 := by
        simpa [hQ] using
          TauCeti.bSymbolWeight_le 5 (irrCyclicWord (ZMod 2) (GaloisField 2 4) 3 α 1)
      have hge :
          5 ≤ TauCeti.bSymbolWeight 5 (irrCyclicWord (ZMod 2) (GaloisField 2 4) 3 α 1) := by
        by_contra hlt
        have hlen : (Fintype.card (GaloisField 2 4) - 1) / 3 = 5 := by rw [hQ]
        have hlt' :
            TauCeti.bSymbolWeight 5 (irrCyclicWord (ZMod 2) (GaloisField 2 4) 3 α 1) <
              (Fintype.card (GaloisField 2 4) - 1) / 3 :=
          Nat.lt_of_lt_of_eq (Nat.lt_of_not_le hlt) hlen.symm
        have hbn := (linearIndependent_cyclicShift_of_bSymbolWeight_lt (by norm_num) hc1_ne hlt').1
        rw [hQ] at hbn
        omega
      omega
    set θ : GaloisField 2 4 := (α : GaloisField 2 4) ^ 3
    have hθ_prim : IsPrimitiveRoot θ 5 := by
      simpa [hQ] using hα.isPrimitiveRoot_pow hN
    have hθ5 : θ ^ 5 = 1 := hθ_prim.pow_eq_one
    have hθ1 : θ ≠ 1 := fun h1 ↦ by
      have hdvd := hθ_prim.dvd_of_pow_eq_one 1 (by simpa using h1)
      omega
    have hpoly : θ ^ 4 + θ ^ 3 + θ ^ 2 + θ + 1 = 0 := by
      have hfac : (θ - 1) * (θ ^ 4 + θ ^ 3 + θ ^ 2 + θ + 1) = 0 := by
        calc (θ - 1) * (θ ^ 4 + θ ^ 3 + θ ^ 2 + θ + 1) = θ ^ 5 - 1 := by ring
          _ = 0 := sub_eq_zero.mpr hθ5
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hθ1)
    have h2 : (2 : GaloisField 2 4) = 0 := CharP.cast_eq_zero _ 2
    have hθ4 : θ ^ 4 = 1 + θ + θ ^ 2 + θ ^ 3 := by
      linear_combination h2 * θ ^ 4 - hpoly
    let eval4 : (Fin 4 → ZMod 2) → GaloisField 2 4 :=
      fun v ↦ ∑ r : Fin 4, algebraMap (ZMod 2) (GaloisField 2 4) (v r) * θ ^ r.1
    have heval4_inj : Function.Injective eval4 := by
      intro v₁ v₂ heq
      have hsub : eval4 (v₁ - v₂) = 0 := by
        simp only [eval4, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr heq
      have hk4 : 4 ≤ qOrderMod (Fintype.card (ZMod 2))
          ((Fintype.card (GaloisField 2 4) - 1) / 3) := by
        rw [hk0, hm]
      exact sub_eq_zero.mp ((sum_algebraMap_mul_pow_eq_zero_iff hN hα hk4 (v₁ - v₂)).mp hsub)
    have heval4_bij : Function.Bijective eval4 :=
      (Fintype.bijective_iff_injective_and_card eval4).mpr
        ⟨heval4_inj, by rw [Fintype.card_fun, Fintype.card_fin, hq, hQ]; norm_num⟩
    obtain ⟨e4, he4⟩ :
        ∃ e4 : (Fin 4 → ZMod 2) ≃ GaloisField 2 4, ∀ v, e4 v = eval4 v :=
      ⟨Equiv.ofBijective eval4 heval4_bij, fun _ ↦ rfl⟩
    have heval5 : ∀ u : Fin 5 → ZMod 2,
        (∑ r : Fin 5, algebraMap (ZMod 2) (GaloisField 2 4) (u r) * θ ^ r.1) =
          eval4 (fun r : Fin 4 ↦ u r.castSucc + u 4) := fun u ↦ by
      rw [Fin.sum_univ_castSucc]
      change (∑ r : Fin 4, algebraMap (ZMod 2) (GaloisField 2 4) (u r.castSucc) * θ ^ r.1) +
        algebraMap (ZMod 2) (GaloisField 2 4) (u 4) * θ ^ 4 = _
      rw [hθ4]
      have hsum4 : (1 + θ + θ ^ 2 + θ ^ 3 : GaloisField 2 4) = ∑ r : Fin 4, θ ^ r.1 := by
        rw [Fin.sum_univ_four]
        simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two,
          show ((3 : Fin 4) : ℕ) = 3 by rfl]
      rw [hsum4, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_add, add_mul]
    let pairEquiv : (Fin 5 → ZMod 2) ≃ ZMod 2 × GaloisField 2 4 :=
      { toFun := fun u ↦ (u 4, e4 (fun r : Fin 4 ↦ u r.castSucc + u 4))
        invFun := fun p r ↦ if h : r.1 < 4 then e4.symm p.2 ⟨r.1, h⟩ - p.1 else p.1
        left_inv := fun u ↦ by
          ext r
          rcases lt_or_ge r.1 4 with hr | hr
          · have hsub : e4.symm (e4 (fun k : Fin 4 ↦ u k.castSucc + u 4)) ⟨r.1, hr⟩ =
                u r + u 4 := by
              rw [e4.symm_apply_apply]
              rfl
            dsimp only
            split_ifs with h
            · rw [hsub, add_sub_cancel_right]
            · exact absurd hr h
          · have hr4 : r = 4 := Fin.ext (by have := r.2; omega)
            subst hr4
            dsimp only
            split_ifs with h
            · exact absurd h (by decide)
            · rfl
        right_inv := fun p ↦ by
          have h1 : (if h : (4 : Fin 5).1 < 4 then e4.symm p.2 ⟨(4 : Fin 5).1, h⟩ - p.1
              else p.1) = p.1 := by
            split_ifs with h
            · exact absurd h (by decide)
            · rfl
          have h2 : (fun r : Fin 4 ↦
              (if h : (r.castSucc : Fin 5).1 < 4 then
                  e4.symm p.2 ⟨(r.castSucc : Fin 5).1, h⟩ - p.1 else p.1) +
              (if h : (4 : Fin 5).1 < 4 then e4.symm p.2 ⟨(4 : Fin 5).1, h⟩ - p.1
                else p.1)) = e4.symm p.2 := by
            ext r
            have hr4 : (r.castSucc : Fin 5).1 < 4 := r.2
            have h44 : ¬ ((4 : Fin 5).1 < 4) := by decide
            split_ifs
            rw [sub_add_cancel]; rfl
          exact Prod.ext h1 (by dsimp only; rw [h2, e4.apply_symm_apply]) }
    have hu_equiv :
        {u : Fin 5 → ZMod 2 // u ∈ uSet (ZMod 2) (GaloisField 2 4) 3 α 5 0 3} ≃
          ZMod 2 × {y : GaloisField 2 4 // y ∈ cyclotomicClass (GaloisField 2 4) 3 α 0} :=
      { toFun := fun ⟨u, hu⟩ ↦
          ⟨(pairEquiv u).1, (pairEquiv u).2, by
            rw [mem_uSet_iff] at hu
            dsimp [pairEquiv]
            rw [he4, ← heval5 u]
            exact hu.2⟩
        invFun := fun ⟨c, ⟨y, hy⟩⟩ ↦
          ⟨pairEquiv.symm (c, y), by
            rw [mem_uSet_iff]
            have hpe := pairEquiv.apply_symm_apply (c, y)
            have hy_eq : eval4 (fun r : Fin 4 ↦
                pairEquiv.symm (c, y) r.castSucc + pairEquiv.symm (c, y) 4) = y := by
              rw [← he4]
              exact congrArg Prod.snd hpe
            have hmem : (∑ r : Fin 5, algebraMap (ZMod 2) (GaloisField 2 4)
                (pairEquiv.symm (c, y) r) * θ ^ r.1) ∈
                cyclotomicClass (GaloisField 2 4) 3 α 0 := by
              rw [heval5, hy_eq]; exact hy
            refine ⟨fun h0 ↦ ?_, hmem⟩
            rw [h0] at hmem
            simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero] at hmem
            rcases (mem_cyclotomicClass_iff hα hN).mp hmem with ⟨t, ht⟩
            exact pow_ne_zero _ α.ne_zero ht.symm⟩
        left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (pairEquiv.symm_apply_apply u)
        right_inv := fun ⟨c, ⟨y, _⟩⟩ ↦ by
          have h := pairEquiv.apply_symm_apply (c, y)
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          exact Prod.ext h1 (Subtype.ext h2) }
    have hu10 : (uSet (ZMod 2) (GaloisField 2 4) 3 α 5 0 3).card = 10 := by
      rw [← Fintype.card_coe, Fintype.card_congr hu_equiv, Fintype.card_prod, Fintype.card_coe,
        card_cyclotomicClass hα hN 0, hq, hQ]
    have hsqrt : Real.sqrt (Fintype.card (GaloisField 2 4) : ℝ) = 4 := by
      rw [hQ, show ((16 : ℕ) : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine ⟨h1_mem, hwt5, hu10, ?_, ?_, ?_, ?_⟩
    · rw [hq, hQ, hN1, hu10]; norm_num
    · rw [hq, hQ, hN1, hu10]; norm_num
    · rw [hsqrt, hq, hQ, hN1, hu10]; norm_num
    · rw [hwt5]; norm_num

end SemiPrimitiveEnumerator

end Papers.arxiv_2203_11567
