module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import Papers.arxiv_2202_07961.SelbergBounds
import Papers.arxiv_2202_07961.SelbergQuadratic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.SelbergSieve
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.LSeries.Quadratic.RealZero
import TauCeti.NumberTheory.LSeries.ZetaMul
import TauCeti.NumberTheory.SelbergSieve
import TauCeti.NumberTheory.SelbergSieve.Bounds
import TauCeti.NumberTheory.SelbergSieve.LambdaSquared

/-!
# Selberg Sieve Bound for Primes Weighted by an Exceptional Quadratic Character (`arXiv:2202.07961`)

This module proves `exists_quad_prime_sum_le_of_real_zero`, bounding
`∑_{X < p ≤ 2X} (1 + Re χ₁(p)) ≤ 4 * (1 - β₁) * X` for a primitive real quadratic character `χ₁`
modulo `q₁` with a real zero `β₁ ∈ [3/4, 1)` and `X ≥ C_sel * q₁ ^ 32`.

## Main results

- `exists_quad_prime_sum_le_of_real_zero`: Selberg sieve upper bound on primes with `χ₁(p) = 1`.

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Filter Topology ArithmeticFunction
open scoped BigOperators Real ComplexOrder ArithmeticFunction.Moebius

namespace Papers.arxiv_2202_07961

/-- Multiplicative convolution identity for `g = (1 * χ₁).re` at squarefree multiples `d * m`:
`g(d * m) = ∑_{e ∣ d} μ(e) * (χ₁ e).re * (∏_{p ∣ d / e} (1 +
  (χ₁ p).re)) * (if e ∣ m then g(m/e) else 0)`. -/
private lemma zetaMul_re_mul_of_squarefree {q₁ : ℕ} (χ₁ : DirichletCharacter ℂ q₁)
    (hq : χ₁.IsQuadratic) {d : ℕ} (hd : Squarefree d) :
    ∀ m : ℕ, 1 ≤ m →
      (χ₁.zetaMul (d * m)).re =
        ∑ e ∈ d.divisors, (μ e : ℝ) * (χ₁ e).re *
          (∏ p ∈ (d / e).primeFactors, (1 + (χ₁ p).re)) *
          (if e ∣ m then (χ₁.zetaMul (m / e)).re else 0) := by
  have him_zero : ∀ k : ℕ, (χ₁ k).im = 0 := fun k => by
    rcases hq (k : ZMod q₁) with h | h | h <;> simp [h]
  have hχ_re_mul : ∀ a b : ℕ, (χ₁ (a * b)).re = (χ₁ a).re * (χ₁ b).re := fun a b => by
    rw [map_mul, Complex.mul_re, him_zero a, him_zero b, mul_zero, sub_zero]
  have hg_im_zero : ∀ k : ℕ, (χ₁.zetaMul k).im = 0 := fun k => by
    simp only [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [← χ₁.apply_eq_toArithmeticFunction_apply (Nat.pos_of_mem_divisors hb).ne']
    exact him_zero b
  have hg_mul : ∀ {a b : ℕ}, a.Coprime b →
      (χ₁.zetaMul (a * b)).re = (χ₁.zetaMul a).re * (χ₁.zetaMul b).re := fun {a b} hcop => by
    rw [χ₁.isMultiplicative_zetaMul.map_mul_of_coprime hcop, Complex.mul_re,
      hg_im_zero a, hg_im_zero b, mul_zero, sub_zero]
  have hprime_step : ∀ {p : ℕ}, p.Prime → ∀ m : ℕ, 1 ≤ m →
      (χ₁.zetaMul (p * m)).re = (1 + (χ₁ p).re) * (χ₁.zetaMul m).re -
        (χ₁ p).re * (if p ∣ m then (χ₁.zetaMul (m / p)).re else 0) := by
    intro p hp m hm
    set k := m.factorization p
    set r := ordCompl[p] m
    have hr_pos : 0 < r := Nat.ordCompl_pos p (by omega)
    have hcop_pr : p.Coprime r := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))
    have hm_eq : p ^ k * r = m := Nat.ordProj_mul_ordCompl_eq_self m p
    have hpm_eq : p * m = p ^ (k + 1) * r := by rw [← hm_eq, pow_succ']; ring
    rw [hpm_eq, hg_mul (hcop_pr.pow_left (k + 1)), ← hm_eq, hg_mul (hcop_pr.pow_left k)]
    have hpow_re : ∀ j : ℕ, (χ₁.zetaMul (p ^ j)).re =
      ∑ i ∈ Finset.range (j + 1), (χ₁ p).re ^ i := by
      intro j
      simp only [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply,
        Nat.sum_divisors_prime_pow hp, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← χ₁.apply_eq_toArithmeticFunction_apply (pow_ne_zero i hp.ne_zero),
        Nat.cast_pow, map_pow]
      have : ∀ t : ℕ, ((χ₁ p) ^ t).re = (χ₁ p).re ^ t := fun t => by
        induction t with
        | zero => simp
        | succ t iht => rw [pow_succ, pow_succ, Complex.mul_re, iht, him_zero p, mul_zero, sub_zero]
      exact this i
    by_cases hk0 : k = 0
    · have hndvd : ¬ p ∣ r := Nat.not_dvd_ordCompl hp (by omega)
      have h1 : (χ₁.zetaMul 1).re = 1 := by simpa using hpow_re 0
      rw [hk0, pow_zero, one_mul,
        show (if p ∣ r then (χ₁.zetaMul (r / p)).re else 0) = 0 from
          ite_eq_right_iff.mpr fun h => absurd h hndvd,
        mul_zero, sub_zero, show (0 : ℕ) + 1 = 1 from rfl, h1, hpow_re 1]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hdvd : p ∣ p ^ k * r := (dvd_pow_self p hk0).trans (dvd_mul_right _ r)
      have hdiv_eq : p ^ k * r / p = p ^ (k - 1) * r := by
        have h1 : p ^ k = p * p ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk1]
        rw [h1, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
      simp only [hdvd, ↓reduceIte, hdiv_eq, hg_mul (hcop_pr.pow_left (k - 1)), hpow_re]
      have hgeom_id : ∑ i ∈ Finset.range (k + 2), (χ₁ p).re ^ i =
          (1 + (χ₁ p).re) * (∑ i ∈ Finset.range (k + 1), (χ₁ p).re ^ i) -
            (χ₁ p).re * (∑ i ∈ Finset.range (k - 1 + 1), (χ₁ p).re ^ i) := by
        have h1 : (χ₁ p).re * ∑ i ∈ Finset.range (k + 1), (χ₁ p).re ^ i =
            (∑ i ∈ Finset.range (k + 2), (χ₁ p).re ^ i) - 1 := by
          rw [Finset.mul_sum]
          conv_rhs => rw [Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
          exact Finset.sum_congr rfl fun i _ => (pow_succ' _ _).symm
        have h2 : (χ₁ p).re * ∑ i ∈ Finset.range k, (χ₁ p).re ^ i =
            (∑ i ∈ Finset.range (k + 1), (χ₁ p).re ^ i) - 1 := by
          rw [Finset.mul_sum]
          conv_rhs => rw [Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
          exact Finset.sum_congr rfl fun i _ => (pow_succ' _ _).symm
        rw [Nat.sub_add_cancel hk1]; linarith
      rw [hgeom_id]; ring
  -- Induct on `d.primeFactors` via `Squarefree` factorization.
  have hmain : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∀ m : ℕ, 1 ≤ m →
      let d := ∏ p ∈ S, p
      (χ₁.zetaMul (d * m)).re =
        ∑ e ∈ d.divisors, (μ e : ℝ) * (χ₁ e).re *
          (∏ p ∈ (d / e).primeFactors, (1 + (χ₁ p).re)) *
          (if e ∣ m then (χ₁.zetaMul (m / e)).re else 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ m _; simp
    | insert p S hp ih =>
        intro hprim m hm
        have hp_p : p.Prime := hprim p (Finset.mem_insert_self p S)
        have hS_p : ∀ q ∈ S, q.Prime := fun q hq => hprim q (Finset.mem_insert_of_mem hq)
        set d' := ∏ q ∈ S, q
        have hcop_pd' : p.Coprime d' := Nat.coprime_prod_right_iff.mpr fun q hq =>
          (Nat.coprime_primes hp_p (hS_p q hq)).mpr (fun h => hp (h ▸ hq))
        have hd'_pos : 0 < d' := Finset.prod_pos fun q hq => (hS_p q hq).pos
        have hd_eq : ∏ q ∈ insert p S, q = p * d' := Finset.prod_insert hp
        dsimp only
        rw [hd_eq, mul_assoc, hprime_step hp_p (d' * m) (Nat.mul_pos hd'_pos hm)]
        have hp_dvd_iff : p ∣ d' * m ↔ p ∣ m := hcop_pd'.dvd_mul_left
        have hdiv_eq : p ∣ m → d' * m / p = d' * (m / p) := fun hpm =>
          Nat.mul_div_assoc d' hpm
        have hterm1 := ih hS_p m hm
        have hterm2 : (if p ∣ d' * m then (χ₁.zetaMul (d' * m / p)).re else 0) =
            ∑ e ∈ d'.divisors, (μ e : ℝ) * (χ₁ e).re *
              (∏ q ∈ (d' / e).primeFactors, (1 + (χ₁ q).re)) *
              (if p * e ∣ m then (χ₁.zetaMul (m / (p * e))).re else 0) := by
          by_cases hpm : p ∣ m
          · have hmp_pos : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd hm hpm) hp_p.pos
            rw [ite_eq_left_iff.mpr (fun h => absurd (hp_dvd_iff.mpr hpm) h),
              hdiv_eq hpm, ih hS_p (m / p) hmp_pos]
            refine Finset.sum_congr rfl fun e _ => ?_
            have hdvd_iff : e ∣ m / p ↔ p * e ∣ m :=
              ⟨fun ⟨k, hk⟩ => ⟨k, by rw [mul_assoc, ← hk, Nat.mul_div_cancel' hpm]⟩,
               fun ⟨k, hk⟩ => ⟨k, by
                 have : p * (e * k) = m := by linarith
                 rw [← this, Nat.mul_div_cancel_left _ hp_p.pos]⟩⟩
            have hdiv2 : m / p / e = m / (p * e) := Nat.div_div_eq_div_mul m p e
            simp only [hdvd_iff, hdiv2]
          · rw [ite_eq_right_iff.mpr (fun h => absurd (hp_dvd_iff.mp h) hpm)]
            symm; refine Finset.sum_eq_zero fun e _ => ?_
            have hnot : ¬ p * e ∣ m := fun h => hpm ((dvd_mul_right p e).trans h)
            simp [hnot]
        rw [hterm1, hterm2, Finset.mul_sum, Finset.mul_sum]
        -- Partition `(p * d').divisors` into `d'.divisors` and `d'.divisors.image (p * ·)`.
        have hdiv_part : (p * d').divisors = d'.divisors ∪ d'.divisors.image (p * ·) := by
          ext x
          simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨hxd, hne⟩
            by_cases hpx : p ∣ x
            · obtain ⟨b, rfl⟩ := hpx
              refine Or.inr ⟨b, ⟨(Nat.mul_dvd_mul_iff_left hp_p.pos).mp hxd, hd'_pos.ne'⟩, rfl⟩
            · have hcop_px : x.Coprime p := (hp_p.coprime_iff_not_dvd.mpr hpx).symm
              exact Or.inl ⟨hcop_px.dvd_of_dvd_mul_left hxd, hd'_pos.ne'⟩
          · rintro (⟨hxd, _⟩ | ⟨b, ⟨hbd, _⟩, rfl⟩)
            · exact ⟨hxd.trans (dvd_mul_left d' p), (Nat.mul_pos hp_p.pos hd'_pos).ne'⟩
            · exact ⟨Nat.mul_dvd_mul_left p hbd, (Nat.mul_pos hp_p.pos hd'_pos).ne'⟩
        have hdisj : Disjoint d'.divisors (d'.divisors.image (p * ·)) := by
          refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
          obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx2
          have hpd' : p ∣ d' := (dvd_mul_right p e).trans (Nat.dvd_of_mem_divisors hx1)
          exact hp_p.not_dvd_one (Nat.dvd_gcd dvd_rfl hpd' |> fun h => hcop_pd'.gcd_eq_one ▸ h)
        rw [hdiv_part, Finset.sum_union hdisj,
          Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp_p.pos h),
          sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun e he => ?_
          have hed : e ∣ d' := Nat.dvd_of_mem_divisors he
          have hcop_pe : p.Coprime (d' / e) :=
            hcop_pd'.coprime_dvd_right (Nat.div_dvd_of_dvd hed)
          have hdiv_pe : p * d' / e = p * (d' / e) := Nat.mul_div_assoc p hed
          have hpf : (p * (d' / e)).primeFactors = insert p (d' / e).primeFactors := by
            rw [Nat.primeFactors_mul hp_p.ne_zero (Nat.div_pos (Nat.le_of_dvd hd'_pos hed)
              (Nat.pos_of_mem_divisors he)).ne', hp_p.primeFactors, Finset.singleton_union]
          have hp_not : p ∉ (d' / e).primeFactors := fun h =>
            hp_p.not_dvd_one
              (hcop_pe.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors h))
          rw [hdiv_pe, hpf, Finset.prod_insert hp_not]; ring
        · refine Finset.sum_congr rfl fun e he => ?_
          have hed : e ∣ d' := Nat.dvd_of_mem_divisors he
          have hcop_pe : p.Coprime e := hcop_pd'.coprime_dvd_right hed
          have hdiv_pe : p * d' / (p * e) = d' / e := Nat.mul_div_mul_left d' e hp_p.pos
          have hmu_pe : μ (p * e) = -μ e := by
            rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pe,
              ArithmeticFunction.moebius_apply_prime hp_p]; ring
          rw [hdiv_pe, hmu_pe, Int.cast_neg, Nat.cast_mul, hχ_re_mul p e]; ring
  intro m hm
  have h1 := hmain d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) m hm
  simpa only [Nat.prod_primeFactors_of_squarefree hd] using h1

/-- Local Selberg sieve density `ν(p) = (1 + Re χ₁(p))/p - Re χ₁(p)/p^2` at primes. -/
private noncomputable def quadNuP {q₁ : ℕ} (χ₁ : DirichletCharacter ℂ q₁) (p : ℕ) : ℝ :=
  (1 + (χ₁ p).re) / (p : ℝ) - (χ₁ p).re / ((p : ℝ) ^ 2)

/-- Bounds `0 < ν(p) < 1` and factorization `1 - ν(p) = (1 - p⁻¹) * (1 - Re χ₁(p) / p)` for
quadratic `χ₁` and prime `p`. -/
private lemma quadNuP_bounds {q₁ : ℕ} (χ₁ : DirichletCharacter ℂ q₁) (hq : χ₁.IsQuadratic)
    {p : ℕ} (hp : p.Prime) :
    0 < quadNuP χ₁ p ∧ quadNuP χ₁ p < 1 ∧
    1 - quadNuP χ₁ p = (1 - (p : ℝ)⁻¹) * (1 - (χ₁ p).re / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hid : 1 - quadNuP χ₁ p = (1 - (p : ℝ)⁻¹) * (1 - (χ₁ p).re / (p : ℝ)) := by
    dsimp only [quadNuP]; field_simp [hp0.ne']; ring
  have hcases : (χ₁ p).re = 0 ∨ (χ₁ p).re = 1 ∨ (χ₁ p).re = -1 := by
    rcases hq (p : ZMod q₁) with h | h | h <;> simp [h]
  refine ⟨?_, ?_, hid⟩
  · dsimp only [quadNuP]
    rcases hcases with h | h | h <;> rw [h]
    · simp [hp0]
    · rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · rw [show (1 + (-1 : ℝ)) / (p : ℝ) - (-1 : ℝ) / (p : ℝ) ^ 2 = ((p : ℝ) ^ 2)⁻¹ by ring]
      positivity
  · rw [← sub_pos, hid]
    refine mul_pos (by rw [sub_pos]; exact inv_lt_one_of_one_lt₀ (by linarith)) ?_
    rcases hcases with h | h | h <;> rw [h]
    · norm_num
    · rw [sub_pos, div_lt_one hp0]; linarith
    · rw [sub_pos]; have : (-1 : ℝ) / (p : ℝ) < 0 :=
        div_neg_of_neg_of_pos (by norm_num) hp0; linarith

/-- The product of all primes in `[1, N]` is squarefree. -/
private lemma prod_primes_Icc_squarefree (N : ℕ) :
    Squarefree (∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, p) := by
  have haux : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert q S hqS ih =>
        intro hprim
        rw [Finset.prod_insert hqS, Nat.squarefree_mul_iff]
        have hq_p : q.Prime := hprim q (Finset.mem_insert_self q S)
        refine ⟨Nat.coprime_prod_right_iff.mpr fun r hr =>
          (Nat.coprime_primes hq_p (hprim r (Finset.mem_insert_of_mem hr))).mpr
            (fun h => hqS (h ▸ hr)), hq_p.squarefree,
          ih fun r hr => hprim r (Finset.mem_insert_of_mem hr)⟩
  exact haux _ fun p hp => (Finset.mem_filter.mp hp).2

/-- The Selberg `BoundingSieve` instance for `weights = (1 * χ₁).re` on `(X, 2X]` with sifting
primes up to `z`. -/
private noncomputable def quadSieve {q₁ : ℕ} [NeZero q₁] (χ₁ : DirichletCharacter ℂ q₁)
    (hq : χ₁.IsQuadratic) (X z : ℝ) : BoundingSieve where
  support := Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊
  prodPrimes := ∏ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, p
  prodPrimes_squarefree := prod_primes_Icc_squarefree ⌊z⌋₊
  weights := fun n => (χ₁.zetaMul n).re
  weights_nonneg := fun n =>
    (Complex.le_def.mp (χ₁.zetaMul_nonneg (MulChar.isQuadratic_iff_sq_eq_one.mp hq) n)).1
  totalMass := (χ₁.LFunction 1).re * X
  nu := ArithmeticFunction.prodPrimeFactors (quadNuP χ₁)
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors (quadNuP χ₁)
  nu_pos_of_prime := fun p hp _ => by
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
      Finset.prod_singleton]
    exact (quadNuP_bounds χ₁ hq hp).1
  nu_lt_one_of_prime := fun p hp _ => by
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
      Finset.prod_singleton]
    exact (quadNuP_bounds χ₁ hq hp).2.1

/-- Lower bound `∑_{m=1}^{⌊z⌋₊} (χ₁.zetaMul m).re / m ≤ (quadSieve χ₁ hq X z).truncatedSelbergSum z`
for `1 ≤ z`. -/
private lemma quadSieve_truncatedSelbergSum_ge {q₁ : ℕ} [NeZero q₁] (χ₁ : DirichletCharacter ℂ q₁)
    (hq : χ₁.IsQuadratic) (X : ℝ) {z : ℝ} (hz1 : 1 ≤ z) :
    ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, (χ₁.zetaMul m).re / (m : ℝ) ≤
      (quadSieve χ₁ hq X z).truncatedSelbergSum z := by
  let s : BoundingSieve := quadSieve χ₁ hq X z
  let Pset : Finset ℕ := (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime
  let P : ℕ := s.prodPrimes
  have hP_sq : Squarefree P := s.prodPrimes_squarefree
  let νp : ℕ → ℝ := quadNuP χ₁
  have hνp_bounds : ∀ p : ℕ, p.Prime → 0 < νp p ∧ νp p < 1 ∧
      1 - νp p = (1 - (p : ℝ)⁻¹) * (1 - (χ₁ p).re / (p : ℝ)) := fun p hp =>
    quadNuP_bounds χ₁ hq hp
  have hν_prime : ∀ p : ℕ, p.Prime → s.nu p = νp p := fun p hp => by
    simp [s, quadSieve, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, νp]
  change ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, (χ₁.zetaMul m).re / (m : ℝ) ≤ s.truncatedSelbergSum z
  rw [s.truncatedSelbergSum_def, ← Finset.sum_filter]
  have hpart : ∀ m ∈ Finset.Icc 1 ⌊z⌋₊,
      m ∈ (P.divisors.filter fun d : ℕ => (d : ℝ) ≤ z).biUnion
        (fun d : ℕ => (d ^ ⌊z⌋₊).divisors.filter (d ∣ ·)) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    let d := ∏ p ∈ m.primeFactors, p
    have hdP : d ∣ P := Finset.prod_primes_dvd P
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) fun p hp =>
      Finset.dvd_prod_of_mem (s := Pset) (fun x : ℕ => x) (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
          (Nat.le_of_mem_primeFactors hp).trans hm2⟩, Nat.prime_of_mem_primeFactors hp⟩)
    have hdm : d ∣ m := Nat.prod_primeFactors_dvd m
    have hdz : (d : ℝ) ≤ z :=
      (Nat.cast_le.mpr ((Nat.le_of_dvd hm1 hdm).trans hm2)).trans (Nat.floor_le (by linarith))
    refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdP, s.prodPrimes_ne_zero⟩, hdz⟩, Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_prod_primeFactors_pow_self (by omega)).trans
        (Nat.pow_dvd_pow d hm2), pow_ne_zero _ (Nat.squarefree_prod_primeFactors m).ne_zero⟩,
        hdm⟩⟩
  have hdisj : Set.PairwiseDisjoint (P.divisors.filter fun d : ℕ => (d : ℝ) ≤ z : Set ℕ)
      (fun d : ℕ => (d ^ ⌊z⌋₊).divisors.filter (d ∣ ·)) := fun i hi j hj hij =>
    Nat.pairwiseDisjoint_divisors_pow_filter_dvd hP_sq.isRadical ⌊z⌋₊
      (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hij
  -- For each prime `p` and `K ≥ 1`, `∑_{k=1}^K g(p^k) / p^k ≤ ν(p) / (1 - ν(p))`.
  have hprime_sum_le : ∀ (p : ℕ), p.Prime → ∀ K : ℕ,
      ∑ k ∈ Finset.Icc 1 K, (χ₁.zetaMul (p ^ k)).re / ((p ^ k : ℕ) : ℝ) ≤
        νp p / (1 - νp p) := by
    intro p hp K
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hr_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hgp_pow : ∀ k : ℕ, (χ₁.zetaMul (p ^ k)).re =
      ∑ i ∈ Finset.range (k + 1), (χ₁ p).re ^ i := by
      intro k
      simp only [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply,
        Nat.sum_divisors_prime_pow hp, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← χ₁.apply_eq_toArithmeticFunction_apply (pow_ne_zero i hp.ne_zero), Nat.cast_pow,
        map_pow]
      have hre : ∀ t : ℕ, ((χ₁ p) ^ t).re = (χ₁ p).re ^ t := fun t => by
        induction t with
        | zero => simp
        | succ t iht =>
            have him : (χ₁ p).im = 0 := by rcases hq (p : ZMod q₁) with h | h | h <;> simp [h]
            rw [pow_succ, pow_succ, Complex.mul_re, iht, him, mul_zero, sub_zero]
      exact hre i
    have hcases : (χ₁ p).re = 0 ∨ (χ₁ p).re = 1 ∨ (χ₁ p).re = -1 := by
      rcases hq (p : ZMod q₁) with h | h | h <;> simp [h]
    have hident : νp p / (1 - νp p) = ((1 - (p : ℝ)⁻¹) * (1 - (χ₁ p).re / (p : ℝ)))⁻¹ - 1 := by
      rw [← (hνp_bounds p hp).2.2]
      have hne1 : 1 - νp p ≠ 0 := (sub_pos.mpr (hνp_bounds p hp).2.1).ne'
      field_simp [hne1]; ring
    rw [hident]
    have hsum_0K : 1 + ∑ k ∈ Finset.Icc 1 K, (χ₁.zetaMul (p ^ k)).re / ((p ^ k : ℕ) : ℝ) =
        ∑ k ∈ Finset.range (K + 1), (χ₁.zetaMul (p ^ k)).re * ((p : ℝ)⁻¹) ^ k := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, χ₁.isMultiplicative_zetaMul.map_one, Complex.one_re, mul_one, add_comm]
      congr 1
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega)
      · intro a ha b hb h; have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have hk1 : k - 1 + 1 = k := by have := Finset.mem_Icc.mp hk; omega
        rw [hk1, Nat.cast_pow, div_eq_mul_inv, inv_pow]
    suffices hle : ∑ k ∈ Finset.range (K + 1), (χ₁.zetaMul (p ^ k)).re * ((p : ℝ)⁻¹) ^ k ≤
        ((1 - (p : ℝ)⁻¹) * (1 - (χ₁ p).re / (p : ℝ)))⁻¹ by linarith
    rcases hcases with h | h | h
    · -- `χ₁(p) = 0`: `g(p^k) = 1`.
      have h1 : ∀ k ∈ Finset.range (K + 1), (χ₁.zetaMul (p ^ k)).re = 1 := fun k _ => by
        rw [hgp_pow, h, Finset.sum_range_succ']; simp
      rw [Finset.sum_congr rfl fun k hk => by rw [h1 k hk, one_mul], h, zero_div, sub_zero,
        mul_one, geom_sum_eq hr_lt.ne]
      have heq : (((p : ℝ)⁻¹) ^ (K + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
          (1 - ((p : ℝ)⁻¹) ^ (K + 1)) / (1 - (p : ℝ)⁻¹) := by
        rw [← neg_sub 1 (((p : ℝ)⁻¹) ^ (K + 1)), ← neg_sub 1 (p : ℝ)⁻¹, neg_div_neg_eq]
      rw [heq, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith))
        (by linarith [pow_nonneg (inv_nonneg.mpr hp0.le) (K + 1)])
    · -- `χ₁(p) = 1`: `g(p^k) = k + 1`, bounded by `(∑_{a=0}^K p^{-a})^2 ≤ (1 - p⁻¹)^{-2}`.
      have h1 : ∀ k ∈ Finset.range (K + 1), (χ₁.zetaMul (p ^ k)).re = (k + 1 : ℕ) := fun k _ => by
        rw [hgp_pow, h]; simp
      have hsq_ge : ∑ k ∈ Finset.range (K + 1), ((k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ k ≤
          (∑ a ∈ Finset.range (K + 1), ((p : ℝ)⁻¹) ^ a) ^ 2 := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        have hbij : ∑ k ∈ Finset.range (K + 1), ((k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ k =
            ∑ x ∈ (Finset.range (K + 1)).sigma (fun k => Finset.range (k + 1)),
              ((p : ℝ)⁻¹) ^ x.2 * ((p : ℝ)⁻¹) ^ (x.1 - x.2) := by
          rw [← Finset.sum_sigma' (Finset.range (K + 1)) (fun k => Finset.range (k + 1))
            (fun k a => ((p : ℝ)⁻¹) ^ a * ((p : ℝ)⁻¹) ^ (k - a))]
          refine Finset.sum_congr rfl fun k _ => ?_
          trans ∑ _a ∈ Finset.range (k + 1), ((p : ℝ)⁻¹) ^ k
          · simp
          · refine Finset.sum_congr rfl fun a ha => ?_
            rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
        rw [hbij]
        let φ : (k : ℕ) × ℕ → ℕ × ℕ := fun x => (x.2, x.1 - x.2)
        have hinj : Set.InjOn φ
            ((Finset.range (K + 1)).sigma (fun k => Finset.range (k +
              1)) : Set ((k : ℕ) × ℕ)) := by
          rintro ⟨k₁, a₁⟩ h₁ ⟨k₂, a₂⟩ h₂ heq
          simp only [φ, Prod.mk.injEq] at heq
          have ha1 : a₁ ≤ k₁ :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp h₁).2)
          have ha2 : a₂ ≤ k₂ :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp h₂).2)
          rcases heq with ⟨ha_eq, hk_sub⟩
          have hk_eq : k₁ = k₂ := by omega
          exact Sigma.ext hk_eq (heq_of_eq ha_eq)
        have himg : ∑ x ∈ (Finset.range (K + 1)).sigma (fun k => Finset.range (k + 1)),
              ((p : ℝ)⁻¹) ^ x.2 * ((p : ℝ)⁻¹) ^ (x.1 - x.2) =
            ∑ y ∈ ((Finset.range (K + 1)).sigma (fun k => Finset.range (k + 1))).image φ,
              ((p : ℝ)⁻¹) ^ y.1 * ((p : ℝ)⁻¹) ^ y.2 :=
          (Finset.sum_image (f := fun y : ℕ × ℕ => ((p : ℝ)⁻¹) ^ y.1 * ((p : ℝ)⁻¹) ^ y.2)
            (fun x hx y hy h => hinj hx hy h)).symm
        rw [himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro ⟨a, b⟩ hab
        obtain ⟨⟨k, a'⟩, hka, heq⟩ := Finset.mem_image.mp hab
        simp only [φ, Prod.mk.injEq] at heq
        obtain ⟨hk, ha'⟩ := Finset.mem_sigma.mp hka
        dsimp only at hk ha' heq
        rw [Finset.mem_range] at hk ha'
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩
      have hgeom : ∑ a ∈ Finset.range (K + 1), ((p : ℝ)⁻¹) ^ a ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
        rw [geom_sum_eq hr_lt.ne]
        have heq : (((p : ℝ)⁻¹) ^ (K + 1) - 1) / ((p : ℝ)⁻¹ - 1) =
            (1 - ((p : ℝ)⁻¹) ^ (K + 1)) / (1 - (p : ℝ)⁻¹) := by
          rw [← neg_sub 1 (((p : ℝ)⁻¹) ^ (K + 1)), ← neg_sub 1 (p : ℝ)⁻¹, neg_div_neg_eq]
        rw [heq, div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith))
          (by linarith [pow_nonneg (inv_nonneg.mpr hp0.le) (K + 1)])
      rw [Finset.sum_congr rfl fun k hk => by rw [h1 k hk], h, one_div]
      calc ∑ k ∈ Finset.range (K + 1), ((k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ k
          ≤ (∑ a ∈ Finset.range (K + 1), ((p : ℝ)⁻¹) ^ a) ^ 2 := hsq_ge
        _ ≤ ((1 - (p : ℝ)⁻¹)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hgeom 2
        _ = ((1 - (p : ℝ)⁻¹) * (1 - (p : ℝ)⁻¹))⁻¹ := by rw [sq, mul_inv]
    · -- `χ₁(p) = -1`: `g(p^k) = 1` for even `k`, `0` for odd `k`; bounded by `(1 - p^{-2})⁻¹`.
      have h1 : ∀ k ∈ Finset.range (K + 1),
          (χ₁.zetaMul (p ^ k)).re = if Even k then 1 else 0 := fun k _ => by
        have hχp : χ₁ p = -1 := by
          apply Complex.ext
          · simpa using h
          · rcases hq (p : ZMod q₁) with hc | hc | hc <;> simp [hc] at h ⊢
        rw [DirichletCharacter.zetaMul_prime_pow_of_eq_neg_one hp hχp k]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun k hk => by rw [h1 k hk]]
      have heven : ∑ k ∈ Finset.range (K + 1), (if Even k then (1 : ℝ) else 0) * ((p : ℝ)⁻¹) ^ k ≤
          ∑ j ∈ Finset.range (K + 1), (((p : ℝ)⁻¹) ^ 2) ^ j := by
        simp_rw [ite_mul, one_mul, zero_mul]
        rw [← Finset.sum_filter]
        have hsub : ((Finset.range (K + 1)).filter Even) ⊆ (Finset.range (K +
          1)).image (2 * ·) := by
          intro k hk
          obtain ⟨hkr, ⟨j, hj⟩⟩ := Finset.mem_filter.mp hk
          exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by
            have := Finset.mem_range.mp hkr; omega), by omega⟩
        calc ∑ k ∈ (Finset.range (K + 1)).filter Even, ((p : ℝ)⁻¹) ^ k
            ≤ ∑ k ∈ (Finset.range (K + 1)).image (2 * ·), ((p : ℝ)⁻¹) ^ k :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ = ∑ j ∈ Finset.range (K + 1), (((p : ℝ)⁻¹) ^ 2) ^ j := by
              rw [Finset.sum_image (fun _ _ _ _ he => by omega)]
              refine Finset.sum_congr rfl fun j _ => by rw [← pow_mul]
      have hr2_lt : ((p : ℝ)⁻¹) ^ 2 < 1 := by nlinarith [inv_nonneg.mpr hp0.le]
      have hgeom2 : ∑ j ∈ Finset.range (K + 1), (((p : ℝ)⁻¹) ^ 2) ^ j ≤
          (1 - ((p : ℝ)⁻¹) ^ 2)⁻¹ := by
        rw [geom_sum_eq hr2_lt.ne]
        have heq : ((((p : ℝ)⁻¹) ^ 2) ^ (K + 1) - 1) / (((p : ℝ)⁻¹) ^ 2 - 1) =
            (1 - (((p : ℝ)⁻¹) ^ 2) ^ (K + 1)) / (1 - ((p : ℝ)⁻¹) ^ 2) := by
          rw [← neg_sub 1 ((((p : ℝ)⁻¹) ^ 2) ^ (K + 1)), ← neg_sub 1 (((p : ℝ)⁻¹) ^ 2),
            neg_div_neg_eq]
        rw [heq, div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith))
          (by linarith [pow_nonneg (sq_nonneg (p : ℝ)⁻¹) (K + 1)])
      have hden_eq : (1 - (p : ℝ)⁻¹) * (1 - (χ₁ p).re / (p : ℝ)) = 1 - ((p : ℝ)⁻¹) ^ 2 := by
        rw [h]; field_simp [hp0.ne']; ring
      rw [hden_eq]
      exact heven.trans hgeom2
  -- Combine prime-power bounds via multiplicativity for each `d ∣ P`.
  have hterm_le : ∀ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
      ∑ m ∈ (d ^ ⌊z⌋₊).divisors.filter (d ∣ ·), (χ₁.zetaMul m).re / (m : ℝ) ≤
        s.selbergTerms d := by
    intro d hd
    have hdP : d ∣ P := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hdsq : Squarefree d := s.squarefree_of_dvd_prodPrimes hdP
    have him_zero : ∀ k : ℕ, (χ₁.zetaMul k).im = 0 := fun k => by
      simp only [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply,
        Complex.im_sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [← χ₁.apply_eq_toArithmeticFunction_apply (Nat.pos_of_mem_divisors hb).ne']
      rcases hq (b : ZMod q₁) with h | h | h <;> simp [h]
    have hmult_f : ∀ {a b : ℕ}, a.Coprime b →
        (χ₁.zetaMul (a * b)).re / ((a * b : ℕ) : ℝ) =
          ((χ₁.zetaMul a).re / (a : ℝ)) * ((χ₁.zetaMul b).re / (b : ℝ)) := fun {a b} hcop => by
      rw [χ₁.isMultiplicative_zetaMul.map_mul_of_coprime hcop, Complex.mul_re,
        him_zero a, him_zero b, mul_zero, sub_zero, Nat.cast_mul]; ring
    -- Product identity over `p ∈ d.primeFactors`:
    have hprod_id : ∑ m ∈ (d ^ ⌊z⌋₊).divisors.filter (d ∣ ·), (χ₁.zetaMul m).re / (m : ℝ) =
        ∏ p ∈ d.primeFactors,
          ∑ k ∈ Finset.Icc 1 ⌊z⌋₊, (χ₁.zetaMul (p ^ k)).re / ((p ^ k : ℕ) : ℝ) := by
      -- Induct on `d.primeFactors`!
      have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
          let D := ∏ p ∈ T, p
          ∑ m ∈ (D ^ ⌊z⌋₊).divisors.filter (D ∣ ·), (χ₁.zetaMul m).re / (m : ℝ) =
            ∏ p ∈ T, ∑ k ∈ Finset.Icc 1 ⌊z⌋₊, (χ₁.zetaMul (p ^ k)).re / ((p ^ k : ℕ) : ℝ) := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
            intro _
            simp [χ₁.isMultiplicative_zetaMul.map_one]
        | insert p T hpT ih =>
            intro hT
            have hp_p := hT p (Finset.mem_insert_self p T)
            have hT_p : ∀ r ∈ T, r.Prime := fun r hr => hT r (Finset.mem_insert_of_mem hr)
            set D' := ∏ r ∈ T, r
            have hcop : p.Coprime D' := Nat.coprime_prod_right_iff.mpr fun r hr =>
              (Nat.coprime_primes hp_p (hT_p r hr)).mpr (fun h => hpT (h ▸ hr))
            dsimp only
            rw [Finset.prod_insert hpT, Finset.prod_insert hpT, ← ih hT_p, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_product']
            have hfl_pos : 1 ≤ ⌊z⌋₊ := (Nat.one_le_floor_iff z).mpr hz1
            refine Finset.sum_bij (fun m _ => (m.factorization p,
              m / p ^ m.factorization p)) ?_ ?_ ?_ ?_
            · intro m hm
              obtain ⟨hmd, hDm⟩ := Finset.mem_filter.mp hm
              have hm_pos : 0 < m := Nat.pos_of_mem_divisors hmd
              have hm_dvd : m ∣ p ^ ⌊z⌋₊ * D' ^ ⌊z⌋₊ := by
                rw [← mul_pow]; exact Nat.dvd_of_mem_divisors hmd
              have hpm : p ∣ m := (dvd_mul_right p D').trans hDm
              have hD'm : D' ∣ m := (dvd_mul_left D' p).trans hDm
              have hk_ge1 : 1 ≤ m.factorization p :=
                Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
                  rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp_p, hpm,
                    hm_pos.ne'⟩))
              have hk_le : m.factorization p ≤ ⌊z⌋₊ := by
                have h1 : p ^ m.factorization p ∣ p ^ ⌊z⌋₊ * D' ^ ⌊z⌋₊ :=
                  (Nat.ordProj_dvd m p).trans hm_dvd
                have h2 : p ^ m.factorization p ∣ p ^ ⌊z⌋₊ :=
                  ((hcop.pow_left _).pow_right _).dvd_of_dvd_mul_right h1
                exact (Nat.pow_dvd_pow_iff_le_right hp_p.one_lt).mp h2
              have hquot_dvd : ordCompl[p] m ∣ D' ^ ⌊z⌋₊ := by
                have h1 : ordCompl[p] m ∣ p ^ ⌊z⌋₊ * D' ^ ⌊z⌋₊ :=
                  (Nat.ordCompl_dvd m p).trans hm_dvd
                have hcop_q : (ordCompl[p] m).Coprime (p ^ ⌊z⌋₊) :=
                  (hp_p.coprime_iff_not_dvd.mpr
                    (Nat.not_dvd_ordCompl hp_p hm_pos.ne')).symm.pow_right _
                exact hcop_q.dvd_of_dvd_mul_left h1
              have hD'_dvd_q : D' ∣ ordCompl[p] m := by
                have h1 : D' ∣ p ^ m.factorization p * ordCompl[p] m := by
                  rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hD'm
                exact (hcop.symm.pow_right _).dvd_of_dvd_mul_left h1
              exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk_ge1, hk_le⟩,
                Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hquot_dvd,
                  pow_ne_zero _ (Finset.prod_pos fun r hr => (hT_p r hr).pos).ne'⟩, hD'_dvd_q⟩⟩
            · intro m₁ h₁ m₂ h₂ heq
              simp only [Prod.mk.injEq] at heq
              have h1 := Nat.mul_div_cancel' (Nat.ordProj_dvd m₁ p)
              have h2 := Nat.mul_div_cancel' (Nat.ordProj_dvd m₂ p)
              rw [← h1, ← h2, heq.2, heq.1]
            · rintro ⟨k, m'⟩ hx
              obtain ⟨hk, hm'⟩ := Finset.mem_product.mp hx
              obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
              obtain ⟨hm'd, hD'm'⟩ := Finset.mem_filter.mp hm'
              have hm'_pos : 0 < m' := Nat.pos_of_mem_divisors hm'd
              have hcop_pm' : p.Coprime m' :=
                (hcop.pow_right ⌊z⌋₊).coprime_dvd_right (Nat.dvd_of_mem_divisors hm'd)
              have hfac_p : (p ^ k * m').factorization p = k := by
                rw [Nat.factorization_mul (pow_ne_zero k hp_p.ne_zero) hm'_pos.ne',
                  Finsupp.add_apply, hp_p.factorization_pow, Finsupp.single_eq_same,
                  Nat.factorization_eq_zero_of_not_dvd (hp_p.coprime_iff_not_dvd.mp hcop_pm'),
                  add_zero]
              have hdvd_pow : p ^ k * m' ∣ (p * D') ^ ⌊z⌋₊ := by
                rw [mul_pow]
                exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p hk2) (Nat.dvd_of_mem_divisors hm'd)
              refine ⟨p ^ k * m', Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
                ⟨hdvd_pow,
                 pow_ne_zero _ (Nat.mul_pos hp_p.pos
                   (Finset.prod_pos fun r hr => (hT_p r hr).pos)).ne'⟩,
                Nat.mul_dvd_mul (dvd_pow_self p (by omega)) hD'm'⟩,
                Prod.ext hfac_p (by rw [hfac_p, Nat.mul_div_cancel_left _ (pow_pos hp_p.pos k)])⟩
            · intro m hm
              have hm_pos : 0 < m := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hm).1
              have hcop_q : (p ^ m.factorization p).Coprime (ordCompl[p] m) :=
                (hp_p.coprime_iff_not_dvd.mpr
                  (Nat.not_dvd_ordCompl hp_p hm_pos.ne')).pow_left _
              conv_lhs => rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd m p)]
              exact hmult_f hcop_q
      simpa only [Nat.prod_primeFactors_of_squarefree hdsq] using
        haux d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rw [hprod_id, s.selbergTerms_apply, ← s.prod_primeFactors_nu hdP, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun k _ =>
      div_nonneg (s.weights_nonneg _) (Nat.cast_nonneg _)) fun p hp => ?_
    have hp_p := Nat.prime_of_mem_primeFactors hp
    rw [show s.nu p = νp p from hν_prime p hp_p, ← div_eq_mul_inv]
    exact hprime_sum_le p hp_p ⌊z⌋₊
  calc ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, (χ₁.zetaMul m).re / (m : ℝ)
      ≤ ∑ m ∈ (P.divisors.filter fun d : ℕ => (d : ℝ) ≤ z).biUnion
          (fun d : ℕ => (d ^ ⌊z⌋₊).divisors.filter (d ∣ ·)), (χ₁.zetaMul m).re / (m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hpart fun _ _ _ =>
          div_nonneg (s.weights_nonneg _) (Nat.cast_nonneg _)
    _ = ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
          ∑ m ∈ (d ^ ⌊z⌋₊).divisors.filter (d ∣ ·), (χ₁.zetaMul m).re / (m : ℝ) :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z), s.selbergTerms d :=
        Finset.sum_le_sum hterm_le

/-- Remainder bound `|(quadSieve χ₁ hq X z).rem d|` for squarefree `d ∣ P` with `d ≤ z^2`. -/
private lemma quadSieve_rem_bound {q₁ : ℕ} [NeZero q₁] (χ₁ : DirichletCharacter ℂ q₁)
    (hq : χ₁.IsQuadratic) (hne : χ₁ ≠ 1) {X : ℝ} (hX1 : 1 ≤ X) :
    let z : ℝ := X ^ (1 / 8 : ℝ)
    let s : BoundingSieve := quadSieve χ₁ hq X z
    ∀ d ∈ s.prodPrimes.divisors, (d : ℝ) ≤ z ^ 2 →
      |s.rem d| ≤ 32 * (1 + Real.log (q₁ : ℝ)) * (4 : ℝ) ^ cardDistinctFactors d *
        Real.sqrt ((q₁ : ℝ) * X / (d : ℝ)) := by
  intro z s d hd hdz2
  have hq3 : (3 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast χ₁.three_le_level_of_ne_one hne
  have hq_pos : (0 : ℝ) < (q₁ : ℝ) := by linarith
  have hX_pos : 0 < X := by linarith
  let P : ℕ := s.prodPrimes
  let νp : ℕ → ℝ := quadNuP χ₁
  let ν : ArithmeticFunction ℝ := s.nu
  have hdP : d ∣ P := Nat.dvd_of_mem_divisors hd
  have hdsq : Squarefree d := s.squarefree_of_dvd_prodPrimes hdP
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  -- Express `s.multSum d = ∑_{m ∈ Ioc (⌊X⌋₊/d) (⌊2X⌋₊/d)} g(d * m)`.
  have hmult_eq : s.multSum d =
      ∑ m ∈ Finset.Ioc (⌊X⌋₊ / d) (⌊2 * X⌋₊ / d), (χ₁.zetaMul (d * m)).re := by
    simp only [BoundingSieve.multSum, s, quadSieve, ← Finset.sum_filter]
    refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnI, hdn⟩ := Finset.mem_filter.mp hn
      obtain ⟨hXn, hn2X⟩ := Finset.mem_Ioc.mp hnI
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hn2X⟩
      have h1 : ⌊X⌋₊ / d * d ≤ ⌊X⌋₊ := Nat.div_mul_le_self _ _
      have h2 : (n / d) * d = n := Nat.div_mul_cancel hdn
      by_contra hle; push Not at hle
      have := Nat.mul_le_mul_right d hle; linarith
    · intro n₁ h₁ n₂ h₂ heq
      rw [← Nat.div_mul_cancel (Finset.mem_filter.mp h₁).2,
        ← Nat.div_mul_cancel (Finset.mem_filter.mp h₂).2, heq]
    · intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
      have hdm_gt : ⌊X⌋₊ < d * m := by
        have := Nat.div_add_mod ⌊X⌋₊ d; have := Nat.mod_lt ⌊X⌋₊ hd_pos
        have hle : ⌊X⌋₊ / d + 1 ≤ m := hm1
        have hmul := Nat.mul_le_mul_left d hle
        nlinarith
      have hdm_le : d * m ≤ ⌊2 * X⌋₊ := by
        have := Nat.div_mul_le_self ⌊2 * X⌋₊ d
        have hmul := Nat.mul_le_mul_left d hm2
        nlinarith
      exact ⟨d * m, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hdm_gt, hdm_le⟩,
        dvd_mul_right d m⟩,
        Nat.mul_div_cancel_left m hd_pos⟩
    · intro n hn
      rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]
  -- Apply `zetaMul_re_mul_of_squarefree` and swap sums over `e ∣ d`.
  let coeff : ℕ → ℝ := fun e => (μ e : ℝ) * (χ₁ e).re *
    ∏ p ∈ (d / e).primeFactors, (1 + (χ₁ p).re)
  have hswap : s.multSum d =
      ∑ e ∈ d.divisors, coeff e *
        ∑ k ∈ Finset.Ioc (⌊X⌋₊ / (d * e)) (⌊2 * X⌋₊ / (d * e)), (χ₁.zetaMul k).re := by
    rw [hmult_eq]
    have hrew : ∀ m ∈ Finset.Ioc (⌊X⌋₊ / d) (⌊2 * X⌋₊ / d),
        (χ₁.zetaMul (d * m)).re =
          ∑ e ∈ d.divisors, coeff e * (if e ∣ m then (χ₁.zetaMul (m / e)).re else 0) :=
      fun m hm => zetaMul_re_mul_of_squarefree χ₁ hq hdsq m
        ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hm).1)
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun m _ => m / e) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨hmI, hem⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hmI
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hm2⟩
      have h1 := Nat.div_mul_le_self (⌊X⌋₊ / d) e
      have h2 := Nat.div_mul_cancel hem
      by_contra hle; push Not at hle
      have := Nat.mul_le_mul_right e hle; linarith
    · intro m₁ h₁ m₂ h₂ heq
      rw [← Nat.div_mul_cancel (Finset.mem_filter.mp h₁).2,
        ← Nat.div_mul_cancel (Finset.mem_filter.mp h₂).2, heq]
    · intro k hk
      rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk
      have hek_gt : ⌊X⌋₊ / d < e * k := by
        have := Nat.div_add_mod (⌊X⌋₊ / d) e; have := Nat.mod_lt (⌊X⌋₊ / d) he_pos
        have hmul := Nat.mul_le_mul_left e (show ⌊X⌋₊ / d / e + 1 ≤ k from hk1)
        nlinarith
      have hek_le : e * k ≤ ⌊2 * X⌋₊ / d := by
        have := Nat.div_mul_le_self (⌊2 * X⌋₊ / d) e
        have hmul := Nat.mul_le_mul_left e hk2
        nlinarith
      exact ⟨e * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hek_gt, hek_le⟩,
        dvd_mul_right e k⟩,
        Nat.mul_div_cancel_left k he_pos⟩
    · intro _ _; rfl
  -- Exact main-term identity: `∑_{e ∣ d} coeff e / (d * e) = ν d`!
  have hnu_sum : ∑ e ∈ d.divisors, coeff e / ((d * e : ℕ) : ℝ) = ν d := by
    have him_zero : ∀ k : ℕ, (χ₁ k).im = 0 := fun k => by
      rcases hq (k : ZMod q₁) with h | h | h <;> simp [h]
    have hχ_mul : ∀ a b : ℕ, (χ₁ ((a * b : ℕ) : ZMod q₁)).re = (χ₁ a).re * (χ₁ b).re :=
      fun a b => by
        rw [Nat.cast_mul, map_mul, Complex.mul_re, him_zero a, him_zero b, mul_zero, sub_zero]
    -- Induct on `d.primeFactors`!
    have haux : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
        let D := ∏ p ∈ S, p
        ∑ e ∈ D.divisors, ((μ e : ℝ) * (χ₁ e).re *
            ∏ p ∈ (D / e).primeFactors, (1 + (χ₁ p).re)) / ((D * e : ℕ) : ℝ) =
          ∏ p ∈ S, νp p := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert p S hpS ih =>
          intro hS
          have hp_p := hS p (Finset.mem_insert_self p S)
          have hS_p : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
          set D' := ∏ r ∈ S, r
          have hD'_pos : 0 < D' := Finset.prod_pos fun r hr => (hS_p r hr).pos
          have hcop : p.Coprime D' := Nat.coprime_prod_right_iff.mpr fun r hr =>
            (Nat.coprime_primes hp_p (hS_p r hr)).mpr (fun h => hpS (h ▸ hr))
          dsimp only
          rw [Finset.prod_insert hpS, Finset.prod_insert hpS, ← ih hS_p]
          have hdiv_part : (p * D').divisors = D'.divisors ∪ D'.divisors.image (p * ·) := by
            ext x
            simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image,
              ne_eq, mul_eq_zero, hp_p.ne_zero, hD'_pos.ne', or_self, not_false_eq_true,
              and_true]
            constructor
            · intro hx
              by_cases hpx : p ∣ x
              · obtain ⟨b, rfl⟩ := hpx
                exact Or.inr ⟨b, (mul_dvd_mul_iff_left hp_p.ne_zero).mp hx, rfl⟩
              · exact Or.inl ((hp_p.coprime_iff_not_dvd.mpr hpx).symm.dvd_of_dvd_mul_left hx)
            · rintro (hx | ⟨b, hb, rfl⟩)
              · exact hx.trans (dvd_mul_left D' p)
              · exact mul_dvd_mul_left p hb
          have hdisj : Disjoint D'.divisors (D'.divisors.image (p * ·)) := by
            refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
            obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx2
            have hpd' : p ∣ D' := (dvd_mul_right p e).trans (Nat.dvd_of_mem_divisors hx1)
            exact hp_p.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpd')
          rw [hdiv_part, Finset.sum_union hdisj,
            Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp_p.pos h),
            Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e he => ?_
          have hed : e ∣ D' := Nat.dvd_of_mem_divisors he
          have hcop_pe : p.Coprime e := hcop.coprime_dvd_right hed
          have hcop_pq : p.Coprime (D' / e) := hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hed)
          have hdiv1 : p * D' / e = p * (D' / e) := Nat.mul_div_assoc p hed
          have hdiv2 : p * D' / (p * e) = D' / e := Nat.mul_div_mul_left D' e hp_p.pos
          have hpf1 : (p * (D' / e)).primeFactors = insert p (D' / e).primeFactors := by
            rw [Nat.primeFactors_mul hp_p.ne_zero (Nat.div_pos (Nat.le_of_dvd hD'_pos hed)
              (Nat.pos_of_mem_divisors he)).ne', hp_p.primeFactors, Finset.singleton_union]
          have hp_not : p ∉ (D' / e).primeFactors := fun h =>
            hp_p.not_dvd_one
              (hcop_pq.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors h))
          have hmu_pe : μ (p * e) = -μ e := by
            rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pe,
              ArithmeticFunction.moebius_apply_prime hp_p]; ring
          rw [hdiv1, hpf1, Finset.prod_insert hp_not, hdiv2, hmu_pe, Int.cast_neg, hχ_mul p e]
          have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_p.ne_zero
          have hD'_ne : (D' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD'_pos.ne'
          have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors he).ne'
          have hD'_eq : ∏ x ∈ S, x = D' := rfl
          simp only [hD'_eq]
          dsimp only [νp, quadNuP]
          push_cast
          field_simp [hp_ne, hD'_ne, he_ne]
          ring
    have h1 := haux d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rw [Nat.prod_primeFactors_of_squarefree hdsq] at h1
    rw [h1, show ν d = ∏ p ∈ d.primeFactors, νp p from
      ArithmeticFunction.prodPrimeFactors_apply hd_pos.ne']
  -- Now bound each `e ∣ d` slice error using `norm_sum_zetaMul_sub_le`!
  rw [BoundingSieve.rem, hswap, show s.nu d = ν d from rfl, show s.totalMass =
    (χ₁.LFunction 1).re * X from rfl,
    ← hnu_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hslice_bd : ∀ e ∈ d.divisors,
      |(∑ k ∈ Finset.Ioc (⌊X⌋₊ / (d * e)) (⌊2 * X⌋₊ / (d * e)), (χ₁.zetaMul k).re) -
        (χ₁.LFunction 1).re * (X / ((d * e : ℕ) : ℝ))| ≤
        32 * (1 + Real.log (q₁ : ℝ)) * Real.sqrt ((q₁ : ℝ) * X / (d : ℝ)) := by
    intro e he
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    have hde_pos : (0 : ℝ) < ((d * e : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hd_pos he_pos)
    have he_le_d : (e : ℝ) ≤ (d : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_divisors he))
    have hde_le : ((d * e : ℕ) : ℝ) ≤ X := by
      have hz4 : z ^ 4 = X ^ (1 / 2 : ℝ) := by
        dsimp only [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      have h1 : ((d * e : ℕ) : ℝ) ≤ (z ^ 2) ^ 2 := by
        rw [Nat.cast_mul]; nlinarith
      have h2 : (z ^ 2) ^ 2 = z ^ 4 := by ring
      have h3 : X ^ (1 / 2 : ℝ) ≤ X :=
        (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
          (Real.rpow_one X)
      linarith
    have hY1 : 1 ≤ X / ((d * e : ℕ) : ℝ) := (one_le_div hde_pos).mpr hde_le
    have hY2 : 1 ≤ (2 * X) / ((d * e : ℕ) : ℝ) := (one_le_div hde_pos).mpr (by linarith)
    have hfl1 : ⌊X / ((d * e : ℕ) : ℝ)⌋₊ = ⌊X⌋₊ / (d * e) :=
      Nat.floor_div_natCast X (d * e)
    have hfl2 : ⌊(2 * X) / ((d * e : ℕ) : ℝ)⌋₊ = ⌊2 * X⌋₊ / (d * e) :=
      Nat.floor_div_natCast (2 * X) (d * e)
    have hsplit_Ioc : ∑ k ∈ Finset.Ioc (⌊X⌋₊ / (d * e)) (⌊2 * X⌋₊ / (d * e)), (χ₁.zetaMul k).re =
        (∑ k ∈ Finset.Icc 1 (⌊2 * X⌋₊ / (d * e)), (χ₁.zetaMul k).re) -
          ∑ k ∈ Finset.Icc 1 (⌊X⌋₊ / (d * e)), (χ₁.zetaMul k).re := by
      have hle : ⌊X⌋₊ / (d * e) ≤ ⌊2 * X⌋₊ / (d * e) :=
        Nat.div_le_div_right (Nat.floor_mono (by linarith))
      have hun : Finset.Icc 1 (⌊2 * X⌋₊ / (d * e)) =
          Finset.Icc 1 (⌊X⌋₊ / (d * e)) ∪ Finset.Ioc (⌊X⌋₊ / (d * e)) (⌊2 * X⌋₊ / (d * e)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 (⌊X⌋₊ / (d * e)))
          (Finset.Ioc (⌊X⌋₊ / (d * e)) (⌊2 * X⌋₊ / (d * e))) :=
        Finset.disjoint_left.mpr fun k h1 h2 => by
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [hun, Finset.sum_union hdisj]; ring
    have happrox := fun (Y : ℝ) (hY : 1 ≤ Y) => by
      have h := norm_sum_zetaMul_sub_le χ₁ hne hY
      have hre := (Complex.abs_re_le_norm _).trans h
      have h1 : ((∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, χ₁.zetaMul k) - χ₁.LFunction 1 * (Y : ℂ)).re =
          (∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (χ₁.zetaMul k).re) - (χ₁.LFunction 1).re * Y := by
        rw [Complex.sub_re, Complex.re_sum, mul_comm, Complex.re_ofReal_mul]; ring
      rwa [h1] at hre
    have ha1 := happrox (X / ((d * e : ℕ) : ℝ)) hY1
    have ha2 := happrox ((2 * X) / ((d * e : ℕ) : ℝ)) hY2
    rw [hfl1] at ha1; rw [hfl2] at ha2
    rw [hsplit_Ioc]
    have hdiff_eq : (∑ k ∈ Finset.Icc 1 (⌊2 * X⌋₊ / (d * e)), (χ₁.zetaMul k).re) -
          (∑ k ∈ Finset.Icc 1 (⌊X⌋₊ / (d * e)), (χ₁.zetaMul k).re) -
          (χ₁.LFunction 1).re * (X / ((d * e : ℕ) : ℝ)) =
        ((∑ k ∈ Finset.Icc 1 (⌊2 * X⌋₊ / (d * e)), (χ₁.zetaMul k).re) -
          (χ₁.LFunction 1).re * ((2 * X) / ((d * e : ℕ) : ℝ))) -
        ((∑ k ∈ Finset.Icc 1 (⌊X⌋₊ / (d * e)), (χ₁.zetaMul k).re) -
          (χ₁.LFunction 1).re * (X / ((d * e : ℕ) : ℝ))) := by ring
    rw [hdiff_eq]
    have htri := abs_sub
      ((∑ k ∈ Finset.Icc 1 (⌊2 * X⌋₊ / (d * e)), (χ₁.zetaMul k).re) -
        (χ₁.LFunction 1).re * ((2 * X) / ((d * e : ℕ) : ℝ)))
      ((∑ k ∈ Finset.Icc 1 (⌊X⌋₊ / (d * e)), (χ₁.zetaMul k).re) -
        (χ₁.LFunction 1).re * (X / ((d * e : ℕ) : ℝ)))
    have hsqrt1 : Real.sqrt ((q₁ : ℝ) * (X / ((d * e : ℕ) : ℝ))) ≤
        Real.sqrt ((q₁ : ℝ) * X / (d : ℝ)) := by
      apply Real.sqrt_le_sqrt
      rw [mul_div_assoc', Nat.cast_mul]
      exact div_le_div_of_nonneg_left (by positivity) hd_pos_r
        (by nlinarith [show (1 : ℝ) ≤ (e : ℝ) from Nat.one_le_cast.mpr he_pos])
    have hsqrt2 : Real.sqrt ((q₁ : ℝ) * ((2 * X) / ((d * e : ℕ) : ℝ))) ≤
        2 * Real.sqrt ((q₁ : ℝ) * X / (d : ℝ)) := by
      calc Real.sqrt ((q₁ : ℝ) * ((2 * X) / ((d * e : ℕ) : ℝ)))
          ≤ Real.sqrt (4 * ((q₁ : ℝ) * X / (d : ℝ))) := by
            apply Real.sqrt_le_sqrt
            rw [Nat.cast_mul]
            have hle_e : (d : ℝ) ≤ (d : ℝ) * (e : ℝ) := by
              nlinarith [show (1 : ℝ) ≤ (e : ℝ) from Nat.one_le_cast.mpr he_pos]
            have := div_le_div_of_nonneg_left (by positivity : 0 ≤
              (q₁ : ℝ) * (2 * X)) hd_pos_r hle_e
            have heq1 : (q₁ : ℝ) * (2 * X / ((d : ℝ) * (e : ℝ))) =
                (q₁ : ℝ) * (2 * X) / ((d : ℝ) * (e : ℝ)) := by ring
            have heq2 : (q₁ : ℝ) * (2 * X) / (d : ℝ) = 2 * ((q₁ : ℝ) * X / (d : ℝ)) := by ring
            have hqxd_nn : 0 ≤ (q₁ : ℝ) * X / (d : ℝ) := by positivity
            linarith only [this, heq1, heq2, hqxd_nn]
        _ = 2 * Real.sqrt ((q₁ : ℝ) * X / (d : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
              rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num]
    have hlogq_nn : 0 ≤ 1 + Real.log (q₁ : ℝ) := by
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (q₁ : ℝ))]
    have hb1 := mul_le_mul_of_nonneg_left hsqrt1 (by positivity : 0 ≤ 8 * (1 + Real.log (q₁ : ℝ)))
    have hb2 := mul_le_mul_of_nonneg_left hsqrt2 (by positivity : 0 ≤ 8 * (1 + Real.log (q₁ : ℝ)))
    have hterm_nn : 0 ≤ (1 + Real.log (q₁ : ℝ)) * Real.sqrt ((q₁ : ℝ) * X / (d : ℝ)) :=
      mul_nonneg hlogq_nn (Real.sqrt_nonneg _)
    have hb2' : 8 * (1 + Real.log (q₁ : ℝ)) * (2 * Real.sqrt ((q₁ : ℝ) * X / (d : ℝ))) =
        16 * (1 + Real.log (q₁ : ℝ)) * Real.sqrt ((q₁ : ℝ) * X / (d : ℝ)) := by ring
    linarith only [htri, ha1, ha2, hb1, hb2, hb2', hterm_nn]
  have hcoeff_bd : ∀ e ∈ d.divisors, |coeff e| ≤ (2 : ℝ) ^ cardDistinctFactors d := fun e he => by
    dsimp only [coeff]
    have hed : e ∣ d := Nat.dvd_of_mem_divisors he
    have hmu_le : |(μ e : ℝ)| ≤ 1 := by
      have hsq : (μ e : ℝ) ^ 2 = 1 := by
        exact_mod_cast moebius_sq_eq_one_of_squarefree (hdsq.squarefree_of_dvd hed)
      nlinarith [sq_abs (μ e : ℝ), abs_nonneg (μ e : ℝ)]
    have hχ_le : |(χ₁ e).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans (χ₁.norm_le_one e)
    have hprod_le : |∏ p ∈ (d / e).primeFactors, (1 + (χ₁ p).re)| ≤
        (2 : ℝ) ^ cardDistinctFactors d := by
      rw [Finset.abs_prod]
      calc ∏ p ∈ (d / e).primeFactors, |1 + (χ₁ p).re|
          ≤ ∏ _p ∈ (d / e).primeFactors, (2 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p _ => ?_
            have hp1 : |(χ₁ p).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (χ₁.norm_le_one p)
            rw [abs_le]; constructor <;> linarith [(abs_le.mp hp1).1, (abs_le.mp hp1).2]
        _ = (2 : ℝ) ^ (d / e).primeFactors.card := Finset.prod_const _
        _ ≤ (2 : ℝ) ^ cardDistinctFactors d := by
            rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
            refine pow_le_pow_right₀ (by norm_num) (Finset.card_le_card ?_)
            exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd hed) hd_pos.ne'
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hmu_le hχ_le (abs_nonneg _) zero_le_one) hprod_le
      (abs_nonneg _) (by norm_num)).trans (by linarith)
  have hcard_div : (d.divisors.card : ℝ) = (2 : ℝ) ^ cardDistinctFactors d := by
    have h1 : d.divisors.card = 2 ^ cardDistinctFactors d := by
      rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
        Nat.card_divisors hd_pos.ne']
      have hprod : ∏ p ∈ d.primeFactors, (d.factorization p + 1) = ∏ _p ∈ d.primeFactors, 2 := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hfp : d.factorization p = 1 := by
          have hle1 : d.factorization p ≤ 1 := by
            by_contra hgt; push Not at hgt
            have hsqp : p * p ∣ d := by
              rw [← sq]; exact (Nat.pow_dvd_pow p hgt).trans (Nat.ordProj_dvd d p)
            exact (Nat.prime_of_mem_primeFactors hp).not_isUnit (hdsq p hsqp)
          have hge1 : 1 ≤ d.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
            rwa [Nat.support_factorization]))
          omega
        omega
      rw [hprod, Finset.prod_const]
    exact_mod_cast h1
  calc |∑ e ∈ d.divisors,
          (coeff e * ∑ k ∈ Finset.Ioc (⌊X⌋₊ / (d * e)) (⌊2 * X⌋₊ / (d * e)), (χ₁.zetaMul k).re -
            coeff e / ((d * e : ℕ) : ℝ) * ((χ₁.LFunction 1).re * X))|
      ≤ ∑ e ∈ d.divisors, |coeff e| *
          |(∑ k ∈ Finset.Ioc (⌊X⌋₊ / (d * e)) (⌊2 * X⌋₊ / (d * e)), (χ₁.zetaMul k).re) -
            (χ₁.LFunction 1).re * (X / ((d * e : ℕ) : ℝ))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
        rw [← abs_mul]; apply le_of_eq; congr 1; ring
    _ ≤ ∑ _e ∈ d.divisors, (2 : ℝ) ^ cardDistinctFactors d *
          (32 * (1 + Real.log (q₁ : ℝ)) * Real.sqrt ((q₁ : ℝ) * X / (d : ℝ))) := by
        refine Finset.sum_le_sum fun e he => ?_
        exact mul_le_mul (hcoeff_bd e he) (hslice_bd e he) (abs_nonneg _) (by positivity)
    _ = (d.divisors.card : ℝ) * ((2 : ℝ) ^ cardDistinctFactors d *
          (32 * (1 + Real.log (q₁ : ℝ)) * Real.sqrt ((q₁ : ℝ) * X / (d : ℝ)))) := by simp
    _ = 32 * (1 + Real.log (q₁ : ℝ)) * (4 : ℝ) ^ cardDistinctFactors d *
          Real.sqrt ((q₁ : ℝ) * X / (d : ℝ)) := by
        rw [hcard_div]
        have h4 : (2 : ℝ) ^ cardDistinctFactors d * (2 : ℝ) ^ cardDistinctFactors d =
            (4 : ℝ) ^ cardDistinctFactors d := by rw [← mul_pow]; norm_num
        linear_combination (32 * (1 +
          Real.log (q₁ : ℝ)) * Real.sqrt ((q₁ : ℝ) * X / (d : ℝ))) * h4

/-- **Selberg sieve prime bound for an exceptional quadratic character**: there is an absolute
constant `C_sel ≥ 1` such that for any primitive nonprincipal quadratic character `χ₁` modulo `q₁`
with a real zero `β₁ ∈ [3/4, 1)` of `L(s, χ₁)`, and any `X ≥ C_sel * q₁ ^ 32`,
`∑_{X < p ≤ 2X} (1 + Re χ₁(p)) ≤ 4 * (1 - β₁) * X`. -/
theorem exists_quad_prime_sum_le_of_real_zero :
    ∃ C_sel : ℝ, 1 ≤ C_sel ∧
      ∀ {q₁ : ℕ} [NeZero q₁] (χ₁ : DirichletCharacter ℂ q₁),
        χ₁.IsPrimitive → χ₁.IsQuadratic → χ₁ ≠ 1 →
        ∀ {β₁ : ℝ}, 3 / 4 ≤ β₁ → β₁ < 1 → χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ {X : ℝ}, C_sel * (q₁ : ℝ) ^ 32 ≤ X →
          ∑ p ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime, (1 + (χ₁ p).re) ≤
            4 * (1 - β₁) * X := by
  obtain ⟨C₁₂, hC₁₂_pos, hC₁₂⟩ := exists_pow_omega_le_rpow (B := (12 : ℝ)) (ε := (1 / 4 : ℝ))
    (by norm_num) (by norm_num)
  set C_sel : ℝ := max (2 ^ 128) ((10 ^ 6 * C₁₂ + 10 ^ 6) ^ 8)
  refine ⟨C_sel, (by norm_num : (1 : ℝ) ≤ 2 ^ 128).trans (le_max_left _ _), ?_⟩
  intro q₁ _ χ₁ hprim hq hne β₁ hβ_lo hβ_hi hβ_zero X hX
  have hq3 : (3 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast χ₁.three_le_level_of_ne_one hne
  have hq_pos : (0 : ℝ) < (q₁ : ℝ) := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hX1 : 1 ≤ X := by
    have hq32 : (1 : ℝ) ≤ (q₁ : ℝ) ^ 32 := one_le_pow₀ (by linarith)
    have hCsel1 : (1 : ℝ) ≤ C_sel := (by norm_num : (1 : ℝ) ≤ 2 ^ 128).trans (le_max_left _ _)
    nlinarith
  set z : ℝ := X ^ (1 / 8 : ℝ)
  have hz_ge : 2 ^ 16 * (q₁ : ℝ) ^ 4 ≤ z := by
    have h1 : (2 ^ 128 * (q₁ : ℝ) ^ 32) ^ (1 / 8 : ℝ) ≤ z :=
      Real.rpow_le_rpow (by positivity) ((mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)).trans hX) (by norm_num)
    have h2 : (2 ^ 128 * (q₁ : ℝ) ^ 32) ^ (1 / 8 : ℝ) = 2 ^ 16 * (q₁ : ℝ) ^ 4 := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hq_pos.le]
      norm_num
    linarith
  have hz1 : 1 ≤ z := by
    have hq4 : (1 : ℝ) ≤ (q₁ : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    nlinarith
  let s : BoundingSieve := quadSieve χ₁ hq X z
  let Pset : Finset ℕ := (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime
  let P : ℕ := s.prodPrimes
  have hprime_le_sifted : ∑ p ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime, (1 + (χ₁ p).re) ≤
      s.siftedSum := by
    rw [BoundingSieve.siftedSum, ← Finset.sum_filter]
    have hsub : (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime ⊆
        s.support.filter (fun n => P.Coprime n) := by
      intro p hp
      obtain ⟨hpI, hp_p⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨hpI, ?_⟩
      change (∏ q ∈ Pset, q).Coprime p
      refine Nat.coprime_prod_left_iff.mpr fun q hq => ?_
      obtain ⟨hqI, hq_p⟩ := Finset.mem_filter.mp hq
      have hq_le : (q : ℝ) ≤ z :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hqI).2).trans (Nat.floor_le (by linarith))
      have hz_lt_X : z < X := by
        have hq32 : (1 : ℝ) ≤ (q₁ : ℝ) ^ 32 := one_le_pow₀ (by linarith)
        have hCsel2 : (2 : ℝ) ≤ C_sel := (by norm_num : (2 : ℝ) ≤ 2 ^ 128).trans (le_max_left _ _)
        have hX2 : (2 : ℝ) ≤ X := by nlinarith
        dsimp only [z]
        exact (Real.rpow_lt_rpow_of_exponent_lt (by linarith)
          (by norm_num : (1 / 8 : ℝ) < 1)).trans_eq (Real.rpow_one X)
      have hp_gt : X < (p : ℝ) := by
        have h1 : ⌊X⌋₊ + 1 ≤ p := (Finset.mem_Ioc.mp hpI).1
        have h2 := Nat.lt_floor_add_one X
        have h3 : (⌊X⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h1
        linarith
      exact (Nat.coprime_primes hq_p hp_p).mpr (fun heq => by linarith [heq ▸ hq_le])
    have hgp : ∀ p ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Nat.Prime,
        1 + (χ₁ p).re = s.weights p := fun p hp => by
      have hp_p := (Finset.mem_filter.mp hp).2
      simp only [s, quadSieve, DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply,
        hp_p.divisors, Finset.sum_pair hp_p.ne_one.symm, Complex.add_re]
      rw [← χ₁.apply_eq_toArithmeticFunction_apply one_ne_zero,
        ← χ₁.apply_eq_toArithmeticFunction_apply hp_p.ne_zero]
      simp
    rw [Finset.sum_congr rfl hgp]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => s.weights_nonneg n
  have hG_ge : ∑ m ∈ Finset.Icc 1 ⌊z⌋₊, (χ₁.zetaMul m).re / (m : ℝ) ≤ s.truncatedSelbergSum z :=
    quadSieve_truncatedSelbergSum_ge χ₁ hq X hz1
  have hrem_bd : ∀ d ∈ P.divisors, (d : ℝ) ≤ z ^ 2 →
      |s.rem d| ≤ 32 * (1 + Real.log (q₁ : ℝ)) * (4 : ℝ) ^ cardDistinctFactors d *
        Real.sqrt ((q₁ : ℝ) * X / (d : ℝ)) :=
    quadSieve_rem_bound χ₁ hq hne hX1
  -- Assemble Selberg sieve main term `≤ 2 * (1 - β₁) * X` and error term `≤ 2 * (1 - β₁) * X`.
  have hsieve := s.siftedSum_le_totalMass_div_truncatedSelbergSum_add_errSum hz1
  have hmain_term : s.totalMass / s.truncatedSelbergSum z ≤ 2 * (1 - β₁) * X := by
    have hL1_lo := χ₁.two_mul_log_goldenRatio_div_sqrt_le_LFunction_one_re hprim hq hne
    have hL1_pos : 0 < (χ₁.LFunction 1).re :=
      lt_of_lt_of_le (div_pos (mul_pos two_pos (Real.log_pos Real.one_lt_goldenRatio))
        (Real.sqrt_pos.mpr hq_pos)) hL1_lo
    have hG_lo := (half_LFunction_one_div_le_sum_zetaMul_div
      χ₁ hprim hq hne hβ_lo hβ_hi hβ_zero hz_ge).trans hG_ge
    calc s.totalMass / s.truncatedSelbergSum z
        = ((χ₁.LFunction 1).re * X) / s.truncatedSelbergSum z := rfl
      _ ≤ ((χ₁.LFunction 1).re * X) / ((χ₁.LFunction 1).re / (2 * (1 - β₁))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hG_lo
      _ = 2 * (1 - β₁) * X := by
          field_simp [hL1_pos.ne', show 1 - β₁ ≠ 0 by linarith]
  have herr_term : s.errSum (BoundingSieve.lambdaSquared (s.selbergWeights z)) ≤
      2 * (1 - β₁) * X := by
    have h1 := BoundingSieve.errSum_lambdaSquared_le_sum_three_pow_cardDistinctFactors s
      (s.selbergWeights z) (z ^ 2)
      (fun d _ => abs_selbergWeights_le_one s hz1 d)
      (fun d _ hgt => s.selbergWeights_eq_zero_of_lt z d (by
        by_contra hle; push Not at hle; exact hgt (by nlinarith)))
    have hz2_eq : z ^ 2 = X ^ (1 / 4 : ℝ) := by
      dsimp only [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    have hsub : P.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z ^ 2) ⊆ Finset.Icc 1 ⌊z ^ 2⌋₊ :=
      fun d hd => Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1,
        Nat.le_floor (Finset.mem_filter.mp hd).2⟩
    have herr1 : s.errSum (BoundingSieve.lambdaSquared (s.selbergWeights z)) ≤
        32 * C₁₂ * (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ) * X ^ (13 / 16 : ℝ) := by
      refine h1.trans ?_
      rw [← Finset.sum_filter]
      calc ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z ^ 2),
              (3 : ℝ) ^ cardDistinctFactors d * |s.rem d|
          ≤ ∑ d ∈ P.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z ^ 2),
              32 * (1 + Real.log (q₁ : ℝ)) * (C₁₂ * (d : ℝ) ^ (1 / 4 : ℝ)) *
                Real.sqrt ((q₁ : ℝ) * X) := by
            refine Finset.sum_le_sum fun d hd => ?_
            obtain ⟨hdP', hdz⟩ := Finset.mem_filter.mp hd
            have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hdP'
            have hrem := hrem_bd d hdP' hdz
            have h12 : (3 : ℝ) ^ cardDistinctFactors d * (4 : ℝ) ^ cardDistinctFactors d =
                (12 : ℝ) ^ cardDistinctFactors d := by rw [← mul_pow]; norm_num
            have hsq_le : Real.sqrt ((q₁ : ℝ) * X / (d : ℝ)) ≤ Real.sqrt ((q₁ : ℝ) * X) :=
              Real.sqrt_le_sqrt (div_le_self (by positivity) (Nat.one_le_cast.mpr hd1))
            have hlog_nn : 0 ≤ 1 + Real.log (q₁ : ℝ) := by
              linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ q₁)]
            calc (3 : ℝ) ^ cardDistinctFactors d * |s.rem d|
                ≤ (3 : ℝ) ^ cardDistinctFactors d * (32 * (1 + Real.log (q₁ : ℝ)) *
                    (4 : ℝ) ^ cardDistinctFactors d *
                    Real.sqrt ((q₁ : ℝ) * X / (d : ℝ))) :=
                  mul_le_mul_of_nonneg_left hrem (by positivity)
              _ = 32 * (1 + Real.log (q₁ : ℝ)) *
                    ((3 : ℝ) ^ cardDistinctFactors d * (4 : ℝ) ^ cardDistinctFactors d) *
                    Real.sqrt ((q₁ : ℝ) * X / (d : ℝ)) := by ring
              _ ≤ 32 * (1 + Real.log (q₁ : ℝ)) * (C₁₂ * (d : ℝ) ^ (1 / 4 : ℝ)) *
                    Real.sqrt ((q₁ : ℝ) * X) := by
                  rw [h12]
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (hC₁₂ d hd1) (by positivity))
                    hsq_le (Real.sqrt_nonneg _) (by positivity)
        _ ≤ ∑ d ∈ Finset.Icc 1 ⌊z ^ 2⌋₊,
              32 * (1 + Real.log (q₁ : ℝ)) * (C₁₂ * (z ^ 2) ^ (1 / 4 : ℝ)) *
                Real.sqrt ((q₁ : ℝ) * X) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
              have : 0 ≤ 1 + Real.log (q₁ : ℝ) := by
                linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ q₁)]
              positivity).trans ?_
            refine Finset.sum_le_sum fun d hd => ?_
            have hd_le : (d : ℝ) ≤ z ^ 2 :=
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans (Nat.floor_le (by positivity))
            have hlog_nn : 0 ≤ 1 + Real.log (q₁ : ℝ) := by
              linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ q₁)]
            gcongr
        _ = (⌊z ^ 2⌋₊ : ℝ) * (32 * (1 + Real.log (q₁ : ℝ)) * (C₁₂ * (z ^ 2) ^ (1 / 4 : ℝ)) *
              Real.sqrt ((q₁ : ℝ) * X)) := by simp
        _ ≤ z ^ 2 * (32 * (1 + Real.log (q₁ : ℝ)) * (C₁₂ * (z ^ 2) ^ (1 / 4 : ℝ)) *
              Real.sqrt ((q₁ : ℝ) * X)) := by
            have hlog_nn : 0 ≤ 1 + Real.log (q₁ : ℝ) := by
              linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ q₁)]
            exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
        _ = 32 * C₁₂ * (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ) * X ^ (13 / 16 : ℝ) := by
            rw [hz2_eq, Real.sqrt_mul hq_pos.le, Real.sqrt_eq_rpow X, ← Real.rpow_mul hX_pos.le]
            have hpow : X ^ (1 / 4 : ℝ) * X ^ ((1 / 4 : ℝ) * (1 / 4 : ℝ)) * X ^ (1 / 2 : ℝ) =
                X ^ (13 / 16 : ℝ) := by
              rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; norm_num
            linear_combination (32 * C₁₂ * (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ)) * hpow
    -- Compare `32 * C₁₂ * (1 + log q₁) * √q₁ * X^(13/16)` with `2 * (1 - β₁) * X`.
    -- Using `DirichletCharacter.div_level_le_one_sub_of_LFunction_eq_zero`: `1 - β₁ ≥ log φ / (648
    -- q₁) ≥ 1 / (2000 q₁)`.
    have hgap := χ₁.div_level_le_one_sub_of_LFunction_eq_zero hprim hq hne hβ_zero
    have hφ_gt : (2 / 5 : ℝ) < Real.log Real.goldenRatio := by
      have hgr : (3 / 2 : ℝ) < Real.goldenRatio := by
        rw [Real.goldenRatio]
        have : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      have h1 : Real.log (3 / 2 : ℝ) < Real.log Real.goldenRatio :=
        Real.log_lt_log (by norm_num) hgr
      have h2 : (2 / 5 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have := Real.exp_bound (x := (2 / 5 : ℝ)) (by norm_num) (n := 4) (by norm_num)
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_zero] at this
        norm_num [Nat.factorial] at this
        linarith [(abs_le.mp this).2]
      linarith
    have h1mβ_ge : 1 / (2000 * (q₁ : ℝ)) ≤ 1 - β₁ := by
      refine le_trans ?_ hgap
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hlogq_le : 1 + Real.log (q₁ : ℝ) ≤ 2 * (q₁ : ℝ) := by
      have := Real.log_le_sub_one_of_pos hq_pos; linarith
    have hX18_ge : (10 ^ 6 * C₁₂ + 10 ^ 6) * (q₁ : ℝ) ^ 4 ≤ X ^ (1 / 8 : ℝ) := by
      have h1 : ((10 ^ 6 * C₁₂ + 10 ^ 6) ^ 8 * (q₁ : ℝ) ^ 32) ^ (1 / 8 : ℝ) ≤ X ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity) ((mul_le_mul_of_nonneg_right (le_max_right _ _)
          (by positivity)).trans hX) (by norm_num)
      have h2 : ((10 ^ 6 * C₁₂ + 10 ^ 6) ^ 8 * (q₁ : ℝ) ^ 32) ^ (1 / 8 : ℝ) =
          (10 ^ 6 * C₁₂ + 10 ^ 6) * (q₁ : ℝ) ^ 4 := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (10 ^ 6 * C₁₂ + 10 ^ 6) 8, ← Real.rpow_natCast (q₁ : ℝ) 32,
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul hq_pos.le]
        norm_num
      linarith
    have hX316_ge : (10 ^ 6 * C₁₂ + 10 ^ 6) * (q₁ : ℝ) ^ 4 ≤ X ^ (3 / 16 : ℝ) :=
      hX18_ge.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
    have hq_sq_le : Real.sqrt (q₁ : ℝ) ≤ (q₁ : ℝ) := by
      rw [Real.sqrt_le_left hq_pos.le]; nlinarith
    have hcoef_le : 32 * C₁₂ * (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ) * (1000 * (q₁ : ℝ)) ≤
        X ^ (3 / 16 : ℝ) := by
      have h1 : 32 * C₁₂ * (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ) * (1000 * (q₁ : ℝ)) ≤
          64000 * C₁₂ * (q₁ : ℝ) ^ 3 := by
        have ha : (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ) ≤ 2 * (q₁ : ℝ) ^ 2 := by
          have : 0 ≤ 1 + Real.log (q₁ : ℝ) := by
            linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ q₁)]
          nlinarith [mul_le_mul hlogq_le hq_sq_le (Real.sqrt_nonneg _) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 32 * C₁₂ * (1000 * (q₁ : ℝ)))
        linarith only [hmul,
          show 32 * C₁₂ * (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ) * (1000 * (q₁ : ℝ)) =
            32 * C₁₂ * (1000 * (q₁ : ℝ)) * ((1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ)) by ring,
          show 32 * C₁₂ * (1000 * (q₁ : ℝ)) * (2 * (q₁ : ℝ) ^ 2) =
            64000 * C₁₂ * (q₁ : ℝ) ^ 3 by ring]
      have h2 : (q₁ : ℝ) ^ 3 ≤ (q₁ : ℝ) ^ 4 := by nlinarith [pow_nonneg hq_pos.le 3]
      have h3 : 64000 * C₁₂ * (q₁ : ℝ) ^ 3 ≤ (10 ^ 6 * C₁₂ + 10 ^ 6) * (q₁ : ℝ) ^ 4 := by
        have hC_le : 64000 * C₁₂ ≤ 10 ^ 6 * C₁₂ + 10 ^ 6 := by linarith only [hC₁₂_pos]
        exact mul_le_mul hC_le h2 (pow_nonneg hq_pos.le 3) (by positivity)
      linarith only [h1, h3, hX316_ge]
    refine herr1.trans ?_
    have hXsplit : X = X ^ (3 / 16 : ℝ) * X ^ (13 / 16 : ℝ) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    conv_rhs => rw [hXsplit]
    have hmul_pos : 0 < 1000 * (q₁ : ℝ) := by positivity
    have hstep1 : 32 * C₁₂ * (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ) ≤
        2 * (1 - β₁) * X ^ (3 / 16 : ℝ) := by
      have hdiv : 32 * C₁₂ * (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ) ≤
          X ^ (3 / 16 : ℝ) / (1000 * (q₁ : ℝ)) :=
        (le_div_iff₀ hmul_pos).mpr hcoef_le
      have h2 : 1 / (1000 * (q₁ : ℝ)) ≤ 2 * (1 - β₁) := by
        have hrew : 2 * (1 / (2000 * (q₁ : ℝ))) = 1 / (1000 * (q₁ : ℝ)) := by ring
        linarith only [h1mβ_ge, hrew]
      calc 32 * C₁₂ * (1 + Real.log (q₁ : ℝ)) * Real.sqrt (q₁ : ℝ)
          ≤ (1 / (1000 * (q₁ : ℝ))) * X ^ (3 / 16 : ℝ) := by
            linarith only [hdiv, show X ^ (3 / 16 : ℝ) / (1000 * (q₁ : ℝ)) =
              (1 / (1000 * (q₁ : ℝ))) * X ^ (3 / 16 : ℝ) by ring]
        _ ≤ (2 * (1 - β₁)) * X ^ (3 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
    have hfin := mul_le_mul_of_nonneg_right hstep1 (Real.rpow_nonneg hX_pos.le (13 / 16 : ℝ))
    linarith only [hfin, show 2 * (1 - β₁) * (X ^ (3 / 16 : ℝ) * X ^ (13 / 16 : ℝ)) =
      2 * (1 - β₁) * X ^ (3 / 16 : ℝ) * X ^ (13 / 16 : ℝ) by ring]
  linarith only [hprime_le_sifted, hsieve, hmain_term, herr_term]


end Papers.arxiv_2202_07961

end
