module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Abhishek, E. George Dharma Prakash
   Raj, "Evaluation of Computational Approaches of Short Weierstrass Elliptic Curves for
   Cryptography", arXiv:2208.01634, https://arxiv.org/abs/2208.01634, DOI:
   https://doi.org/10.2478/cait-2021-0045. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Unramified
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.UnramifiedTorsion
import TauCeti.AlgebraicGeometry.EllipticCurve.DeuringNormalForm
import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Semistable
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Integrality of CM `j`-Invariants

Proves that an elliptic curve `E` over a number field `M` admitting an endomorphism `φ` with
`φ² - t φ + p = 0` (`t² < 4p`) has an algebraically integral `j`-invariant (`IsIntegral ℤ E.j`).

The proof proceeds locally at each height-one prime `v` of `𝓞 M`:
1. If `E.j` had a pole at `v`, passing to the completion `K_v` and a finite extension `L / K_v`
   (via Legendre form when `2` is a unit, or Deuring normal form when `3` is a unit) yields a
   minimal model `W'` with multiplicative reduction.
2. Using quadratic reciprocity for the Jacobi symbol and the Chinese Remainder Theorem, there exist
   arbitrarily large odd primes `ℓ` modulo which `t² - 4p < 0` is a quadratic non-residue.
3. For such `ℓ` exceeding the residue characteristic and the unramified Tamagawa index bound, an
   unramified extension `L' / L` produces a point `P ∈ E₀(L')` of exact order `ℓ`. The subgroup
   `E₀(L') ∩ W'(L')[ℓ]` has order dividing `ℓ` (hence equals `⟨P⟩`), and `φ(P)` also lies in
   `E₀(L') ∩ W'(L')[ℓ]`, forcing `φ(P) = a • P` and hence `(2a - t)² ≡ t² - 4p (mod ℓ)`,
   contradiction.

This forms Step 4 of the unconditional proof of Theorem 2 (Atkin–Morain / Deuring).
-/

public section

namespace Papers.arxiv_2208_01634

open ValuativeRel WeierstrassCurve IsLocalRing IsDedekindDomain
open scoped NumberField NumberTheorySymbols WeierstrassCurve

universe u

/-! ### Section 1: Arbitrarily Large Primes Where a Negative Integer Is a Non-Square -/

section NonSquarePrime

private lemma exists_sq_mul_squarefree (m : ℕ) (hm : 0 < m) :
    ∃ k r : ℕ, 0 < r ∧ Squarefree r ∧ m = k ^ 2 * r := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    by_cases hsq : Squarefree n
    · exact ⟨1, n, hm, hsq, by simp⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push Not at hsq
      obtain ⟨q, hq, hdvd⟩ := hsq
      obtain ⟨m', hm'⟩ := hdvd
      have hq2_gt : 1 < q ^ 2 := by
        have := hq.two_le; nlinarith
      have hm'_pos : 0 < m' := by
        rcases Nat.eq_zero_or_pos m' with rfl | hpos
        · simp at hm'; omega
        · exact hpos
      have hm'_lt : m' < n := by
        rw [hm']; nlinarith
      obtain ⟨k, r, hr_pos, hr_sq, hmr⟩ := ih m' hm'_lt hm'_pos
      refine ⟨q * k, r, hr_pos, hr_sq, ?_⟩
      rw [hm', hmr]; ring

/-- If `J(a | N) = -1` for `N > 0`, then some prime divisor `ℓ ∣ N` satisfies `J(a | ℓ) = -1`. -/
private lemma exists_prime_dvd_jacobiSym_eq_neg_one {a : ℤ} {N : ℕ}
    (hJ : J(a | N) = -1) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ N ∧ J(a | ℓ) = -1 := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hJ
  by_contra hnone
  push Not at hnone
  have hprod : J(a | N) = 1 := by
    rw [jacobiSym]
    apply List.prod_eq_one
    intro z hz
    rcases List.mem_pmap.mp hz with ⟨ℓ, hℓ_mem, rfl⟩
    have hℓ_prime : ℓ.Prime := Nat.prime_of_mem_primeFactorsList hℓ_mem
    have hℓ_dvd : ℓ ∣ N := Nat.dvd_of_mem_primeFactorsList hℓ_mem
    have : Fact ℓ.Prime := ⟨hℓ_prime⟩
    have hleg : legendreSym ℓ a = J(a | ℓ) := jacobiSym.legendreSym.to_jacobiSym ℓ a
    rw [hleg]
    have hne : J(a | ℓ) ≠ -1 := hnone ℓ hℓ_prime hℓ_dvd
    have hne0 : J(a | ℓ) ≠ 0 := by
      intro h0
      have hJ0 : J(a | N) = 0 := by
        obtain ⟨c, hc⟩ := hℓ_dvd
        have hc0 : c ≠ 0 := by rintro rfl; simp only [mul_zero] at hc; exact hN0 hc
        rw [hc, jacobiSym.mul_right' a hℓ_prime.ne_zero hc0, h0, zero_mul]
      rw [hJ0] at hJ
      norm_num at hJ
    rcases jacobiSym.trichotomy a ℓ with h0 | h1 | hm1
    · exact (hne0 h0).elim
    · exact h1
    · exact (hne hm1).elim
  rw [hprod] at hJ
  norm_num at hJ

/-- For any negative integer `d < 0` and any bound `B`, there exists an odd prime `ℓ > B` such
that `(d : ZMod ℓ)` is not a square. -/
theorem exists_prime_gt_not_isSquare_neg {d : ℤ} (hd : d < 0) (B : ℕ) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ B < ℓ ∧ 2 < ℓ ∧ ¬ IsSquare (d : ZMod ℓ) := by
  classical
  let m : ℕ := (-d).toNat
  have hm_pos : 0 < m := by omega
  have hd_eq : d = -(m : ℤ) := by omega
  obtain ⟨k, r, hr_pos, hr_sq, hmr⟩ := exists_sq_mul_squarefree m hm_pos
  have hk_le : k ≤ m := by
    have hk2 : k ^ 2 ≤ m := by
      rw [hmr]
      exact Nat.le_mul_of_pos_right _ hr_pos
    nlinarith
  have hk_ne : k ≠ 0 := by
    rintro rfl
    simp at hmr
    omega
  let M : ℕ := max B (2 * m + 4)
  suffices hN : ∃ N : ℕ, J(-(r : ℤ) | N) = -1 ∧ ∀ q : ℕ, q.Prime → q ≤ M → ¬ q ∣ N by
    obtain ⟨N, hJN, hN_cop⟩ := hN
    obtain ⟨ℓ, hℓ_prime, hℓ_dvd, hJℓ⟩ := exists_prime_dvd_jacobiSym_eq_neg_one hJN
    have hM_lt : M < ℓ := by
      by_contra hle
      exact hN_cop ℓ hℓ_prime (not_lt.mp hle) hℓ_dvd
    have hB_lt : B < ℓ := lt_of_le_of_lt (le_max_left _ _) hM_lt
    have h2_lt : 2 < ℓ := by
      have : 2 * m + 4 < ℓ := lt_of_le_of_lt (le_max_right _ _) hM_lt
      omega
    refine ⟨ℓ, hℓ_prime, hB_lt, h2_lt, ?_⟩
    intro hsq
    have hnsq : ¬ IsSquare ((-(r : ℤ) : ℤ) : ZMod ℓ) :=
      ZMod.nonsquare_of_jacobiSym_eq_neg_one hJℓ
    apply hnsq
    rcases hsq with ⟨w, hw⟩
    have hk_ne_mod : (k : ZMod ℓ) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hk_lt : k < ℓ := lt_of_le_of_lt hk_le (lt_of_le_of_lt (by omega : m ≤ M) hM_lt)
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk_ne) hk_lt hdvd
    have : Fact ℓ.Prime := ⟨hℓ_prime⟩
    refine ⟨w * (k : ZMod ℓ)⁻¹, ?_⟩
    have hd_mod : (d : ZMod ℓ) = ((k : ZMod ℓ) ^ 2) * ((-(r : ℤ) : ℤ) : ZMod ℓ) := by
      rw [hd_eq, hmr]
      push_cast
      ring
    rw [hd_mod] at hw
    have h1 : ((-(r : ℤ) : ℤ) : ZMod ℓ) = (w * (k : ZMod ℓ)⁻¹) * (w * (k : ZMod ℓ)⁻¹) := by
      have hk2 : (k : ZMod ℓ) ^ 2 ≠ 0 := pow_ne_zero 2 hk_ne_mod
      calc ((-(r : ℤ) : ℤ) : ZMod ℓ)
          = (k : ZMod ℓ) ^ 2 * ((-(r : ℤ) : ℤ) : ZMod ℓ) * ((k : ZMod ℓ) ^ 2)⁻¹ := by
            rw [mul_right_comm, mul_inv_cancel₀ hk2, one_mul]
        _ = (w * w) * ((k : ZMod ℓ) ^ 2)⁻¹ := by rw [hw]
        _ = (w * (k : ZMod ℓ)⁻¹) * (w * (k : ZMod ℓ)⁻¹) := by
            rw [sq, mul_inv]; ring
    exact h1
  -- Construct `N` with `J(-r | N) = -1` and all prime factors `> M`.
  by_cases hr1 : r = 1
  · subst hr1
    let P : ℕ := ∏ q ∈ (Finset.range (M + 1)).filter (fun q => q.Prime ∧ q ≠ 2), q
    have hP_pos : 0 < P :=
      Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.1.pos
    have hP_odd : Odd P := by
      refine Finset.prod_induction _ (fun x => Odd x) (fun _ _ ha hb => ha.mul hb) odd_one ?_
      intro q hq
      obtain ⟨hq_prime, hq2⟩ := (Finset.mem_filter.mp hq).2
      exact hq_prime.odd_of_ne_two hq2
    refine ⟨4 * P - 1, ?_, ?_⟩
    · have hmod4 : (4 * P - 1) % 4 = 3 := by omega
      have hodd : Odd (4 * P - 1) := by
        rw [Nat.odd_iff]; omega
      rw [Nat.cast_one, jacobiSym.at_neg_one hodd]
      have hZ4 : ((4 * P - 1 : ℕ) : ZMod 4) = 3 := by
        rw [← ZMod.natCast_mod, hmod4]; rfl
      rw [hZ4]; rfl
    · intro q hq hqM hdvd
      by_cases hq2 : q = 2
      · subst hq2; omega
      · have hqP : q ∣ P :=
          Finset.dvd_prod_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq, hq2⟩)
        have hq4P : q ∣ 4 * P := dvd_mul_of_dvd_right hqP 4
        have hsub : q ∣ 4 * P - (4 * P - 1) := Nat.dvd_sub hq4P hdvd
        have h1 : 4 * P - (4 * P - 1) = 1 := by omega
        rw [h1] at hsub
        exact hq.not_dvd_one hsub
  · by_cases hr2 : r = 2
    · subst hr2
      let P : ℕ := ∏ q ∈ (Finset.range (M + 1)).filter (fun q => q.Prime ∧ q ≠ 2), q
      have hP_pos : 0 < P :=
        Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.1.pos
      have hcop : Nat.Coprime 8 P := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        have hP_odd : Odd P := by
          refine Finset.prod_induction _ (fun x => Odd x) (fun _ _ ha hb => ha.mul hb) odd_one ?_
          intro q hq
          obtain ⟨hq_prime, hq2⟩ := (Finset.mem_filter.mp hq).2
          exact hq_prime.odd_of_ne_two hq2
        exact Nat.not_even_iff_odd.mpr hP_odd ∘ even_iff_two_dvd.mpr
      obtain ⟨N₀, hN₀_8, hN₀_P⟩ := Nat.chineseRemainder hcop 5 1
      let N : ℕ := N₀ + 8 * P
      have hN8 : N % 8 = 5 := by
        change (N₀ + 8 * P) % 8 = 5
        rw [Nat.add_mul_mod_self_left]
        simpa [Nat.ModEq] using hN₀_8
      have hNP : N ≡ 1 [MOD P] := by
        change (N₀ + 8 * P) % P = 1 % P
        rw [Nat.add_mul_mod_self_right]
        exact hN₀_P
      have hNodd : Odd N := by rw [Nat.odd_iff]; omega
      refine ⟨N, ?_, ?_⟩
      · have hmod4 : N % 4 = 1 := by omega
        rw [Nat.cast_ofNat, show (-(2 : ℤ)) = (-1) * 2 by ring, jacobiSym.mul_left,
          jacobiSym.at_neg_one hNodd, jacobiSym.at_two hNodd]
        have hZ4 : ((N : ℕ) : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, hmod4]; rfl
        have hZ8 : ((N : ℕ) : ZMod 8) = 5 := by rw [← ZMod.natCast_mod, hN8]; rfl
        rw [hZ4, hZ8]; rfl
      · intro q hq hqM hdvd
        by_cases hq2 : q = 2
        · subst hq2; omega
        · have hqP : q ∣ P :=
            Finset.dvd_prod_of_mem _
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq, hq2⟩)
          have hqN1 : N ≡ 1 [MOD q] := hNP.of_dvd hqP
          have h0 : N % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
          have h1 : 1 % q = 1 := Nat.mod_eq_of_lt hq.one_lt
          rw [Nat.ModEq, h0, h1] at hqN1
          omega
    · -- `r` has an odd prime factor `q ∣ r`.
      have hex_odd_prime : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ r := by
        by_contra hno
        push Not at hno
        have hall2 : ∀ q ∈ r.primeFactorsList, q = 2 := by
          intro q hq
          by_contra hq2
          exact hno q (Nat.prime_of_mem_primeFactorsList hq) hq2
            (Nat.dvd_of_mem_primeFactorsList hq)
        rcases hfl : r.primeFactorsList with _ | ⟨a, l⟩
        · have hr1' : r = 1 := by
            have hprod := Nat.prod_primeFactorsList hr_pos.ne'
            rw [hfl] at hprod
            simpa using hprod.symm
          exact hr1 hr1'
        · have ha2 : a = 2 := hall2 a (by rw [hfl]; simp)
          rcases l with _ | ⟨b, l'⟩
          · have hr2' : r = 2 := by
              have hprod := Nat.prod_primeFactorsList hr_pos.ne'
              rw [hfl, ha2] at hprod
              simpa using hprod.symm
            exact hr2 hr2'
          · have hb2 : b = 2 := hall2 b (by rw [hfl]; simp)
            have h4 : 4 ∣ r := by
              have hprod := Nat.prod_primeFactorsList hr_pos.ne'
              rw [← hprod, hfl, List.prod_cons, List.prod_cons, ha2, hb2]
              exact ⟨l'.prod, by ring⟩
            exact (Nat.squarefree_iff_prime_squarefree.mp hr_sq 2 Nat.prime_two) h4
      obtain ⟨q, hq_prime, hq2, hq_dvd⟩ := hex_odd_prime
      obtain ⟨r', hr'⟩ := hq_dvd
      have hr'_pos : 0 < r' := by
        rcases Nat.eq_zero_or_pos r' with rfl | hp
        · simp at hr'; omega
        · exact hp
      have hq_not_dvd_r' : ¬ q ∣ r' := by
        intro hqr'
        apply Nat.squarefree_iff_prime_squarefree.mp hr_sq q hq_prime
        rw [hr']
        exact mul_dvd_mul_left q hqr'
      have hcop_q_8r' : Nat.Coprime q (8 * r') := by
        refine Nat.Coprime.mul_right ?_ ((hq_prime.coprime_iff_not_dvd).mpr hq_not_dvd_r')
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
        exact (hq_prime.coprime_iff_not_dvd.mpr fun h =>
          hq2 ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp h)).pow_right 3
      have : Fact q.Prime := ⟨hq_prime⟩
      have hchar_q : ringChar (ZMod q) ≠ 2 := by
        rw [ZMod.ringChar_zmod_n]; exact hq2
      obtain ⟨u, hu_nsq⟩ := FiniteField.exists_nonsquare hchar_q
      have hu0 : u ≠ 0 := by
        rintro rfl
        exact hu_nsq ⟨0, by simp⟩
      let a₀ : ℕ := u.val
      have ha₀_pos : 0 < a₀ := by
        by_contra h0
        have ha0 : a₀ = 0 := by omega
        exact hu0 (by rw [← ZMod.natCast_zmod_val u]; change (a₀ : ZMod q) = 0; rw [ha0]; simp)
      have ha₀_lt : a₀ < q := ZMod.val_lt u
      have hleg_a₀ : legendreSym q (a₀ : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff]
        simpa [a₀, ZMod.natCast_zmod_val] using hu_nsq
      let P : ℕ := ∏ p' ∈ (Finset.range (M + 1)).filter (fun p' => p'.Prime ∧ ¬ p' ∣ (8 * r)), p'
      have hcop_P_q8r' : Nat.Coprime (q * (8 * r')) P := by
        have hmul_eq : q * (8 * r') = 8 * r := by rw [hr']; ring
        rw [hmul_eq]
        refine Nat.Coprime.prod_right fun p' hp' => ?_
        obtain ⟨hp'_prime, hp'_ndvd⟩ := (Finset.mem_filter.mp hp').2
        exact (hp'_prime.coprime_iff_not_dvd.mpr hp'_ndvd).symm
      obtain ⟨N₁, hN₁_q, hN₁_8r'⟩ := Nat.chineseRemainder hcop_q_8r' a₀ 1
      obtain ⟨N₂, hN₂_1, hN₂_P⟩ := Nat.chineseRemainder hcop_P_q8r' N₁ 1
      let N : ℕ := N₂ + q * (8 * r') * P
      have hNq : N ≡ a₀ [MOD q] := by
        have h1 : N ≡ N₂ [MOD q] := by
          change (N₂ + q * (8 * r') * P) % q = N₂ % q
          rw [mul_assoc, Nat.add_mul_mod_self_left]
        have h2 : N₂ ≡ N₁ [MOD q] := hN₂_1.of_dvd (dvd_mul_right q (8 * r'))
        exact h1.trans (h2.trans hN₁_q)
      have hN8r' : N ≡ 1 [MOD 8 * r'] := by
        have h1 : N ≡ N₂ [MOD 8 * r'] := by
          change (N₂ + q * (8 * r') * P) % (8 * r') = N₂ % (8 * r')
          rw [show q * (8 * r') * P = (8 * r') * (q * P) by ring, Nat.add_mul_mod_self_left]
        have h2 : N₂ ≡ N₁ [MOD 8 * r'] := hN₂_1.of_dvd (dvd_mul_left (8 * r') q)
        exact h1.trans (h2.trans hN₁_8r')
      have hNP : N ≡ 1 [MOD P] := by
        have h1 : N ≡ N₂ [MOD P] := by
          change (N₂ + q * (8 * r') * P) % P = N₂ % P
          rw [Nat.add_mul_mod_self_right]
        exact h1.trans hN₂_P
      have hN8 : N % 8 = 1 := by
        have h := hN8r'.of_dvd (dvd_mul_right 8 r')
        simpa [Nat.ModEq] using h
      have hN4 : N % 4 = 1 := by omega
      have hNodd : Odd N := by rw [Nat.odd_iff]; omega
      have hNr' : N ≡ 1 [MOD r'] := hN8r'.of_dvd (dvd_mul_left r' 8)
      refine ⟨N, ?_, ?_⟩
      · have hJ_neg1 : J(-1 | N) = 1 := by
          rw [jacobiSym.at_neg_one hNodd]
          have hZ4 : ((N : ℕ) : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, hN4]; rfl
          rw [hZ4]; rfl
        have hJ_q : J((q : ℤ) | N) = -1 := by
          rw [jacobiSym.quadratic_reciprocity_one_mod_four' (hq_prime.odd_of_ne_two hq2) hN4]
          rw [jacobiSym.mod_left]
          have hmod_eq : (N : ℤ) % (q : ℤ) = (a₀ : ℤ) := by
            have : N % q = a₀ % q := hNq
            rw [Nat.mod_eq_of_lt ha₀_lt] at this
            exact_mod_cast this
          rw [hmod_eq, ← jacobiSym.legendreSym.to_jacobiSym q (a₀ : ℤ), hleg_a₀]
        have hJ_r' : J((r' : ℤ) | N) = 1 := by
          by_cases heven : 2 ∣ r'
          · obtain ⟨r'', hr''⟩ := heven
            have hr''_odd : Odd r'' := by
              rw [Nat.odd_iff]
              by_contra h2
              have h2' : 2 ∣ r'' := Nat.dvd_of_mod_eq_zero (by omega)
              apply Nat.squarefree_iff_prime_squarefree.mp hr_sq 2 Nat.prime_two
              rw [hr', hr'']
              obtain ⟨c, rfl⟩ := h2'
              exact ⟨q * c, by ring⟩
            have hJ2 : J(2 | N) = 1 := by
              rw [jacobiSym.at_two hNodd]
              have hZ8 : ((N : ℕ) : ZMod 8) = 1 := by rw [← ZMod.natCast_mod, hN8]; rfl
              rw [hZ8]; rfl
            have hJr'' : J((r'' : ℤ) | N) = 1 := by
              rw [jacobiSym.quadratic_reciprocity_one_mod_four' hr''_odd hN4]
              rw [jacobiSym.mod_left]
              have hN_r'' : N ≡ 1 [MOD r''] := hNr'.of_dvd ⟨2, by rw [hr'']; ring⟩
              by_cases hr''1 : r'' = 1
              · subst hr''1; simp
              · have h1lt : 1 < r'' := by
                  rcases r'' with _ | _ | _ <;> simp_all
                have hmod : (N : ℤ) % (r'' : ℤ) = 1 := by
                  have : N % r'' = 1 % r'' := hN_r''
                  rw [Nat.mod_eq_of_lt h1lt] at this
                  exact_mod_cast this
                rw [hmod, jacobiSym.one_left]
            rw [hr'', Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, hJ2, hJr'', one_mul]
          · have hr'_odd : Odd r' := Nat.odd_iff.mpr (by omega)
            rw [jacobiSym.quadratic_reciprocity_one_mod_four' hr'_odd hN4]
            rw [jacobiSym.mod_left]
            by_cases hr'1 : r' = 1
            · subst hr'1; simp
            · have h1lt : 1 < r' := by omega
              have hmod : (N : ℤ) % (r' : ℤ) = 1 := by
                have : N % r' = 1 % r' := hNr'
                rw [Nat.mod_eq_of_lt h1lt] at this
                exact_mod_cast this
              rw [hmod, jacobiSym.one_left]
        rw [hr', show -((q * r' : ℕ) : ℤ) = (-1) * (q : ℤ) * (r' : ℤ) by push_cast; ring,
          jacobiSym.mul_left, jacobiSym.mul_left, hJ_neg1, hJ_q, hJ_r']
        ring
      · intro p' hp' hp'M hdvd
        by_cases hdiv8r : p' ∣ 8 * r
        · have hdiv_cases : p' ∣ q ∨ p' ∣ 8 * r' := by
            rw [show 8 * r = q * (8 * r') by rw [hr']; ring] at hdiv8r
            exact hp'.dvd_mul.mp hdiv8r
          rcases hdiv_cases with hp'q | hp'8r'
          · have heq : p' = q := (Nat.prime_dvd_prime_iff_eq hp' hq_prime).mp hp'q
            subst heq
            have h0 : N % p' = 0 := Nat.mod_eq_zero_of_dvd hdvd
            have h1 : N % p' = a₀ % p' := hNq
            rw [h0, Nat.mod_eq_of_lt ha₀_lt] at h1
            omega
          · have h1 : N ≡ 1 [MOD p'] := hN8r'.of_dvd hp'8r'
            have h0 : N % p' = 0 := Nat.mod_eq_zero_of_dvd hdvd
            rw [Nat.ModEq, h0, Nat.mod_eq_of_lt hp'.one_lt] at h1
            omega
        · have hp'P : p' ∣ P :=
            Finset.dvd_prod_of_mem _
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp', hdiv8r⟩)
          have h1 : N ≡ 1 [MOD p'] := hNP.of_dvd hp'P
          have h0 : N % p' = 0 := Nat.mod_eq_zero_of_dvd hdvd
          rw [Nat.ModEq, h0, Nat.mod_eq_of_lt hp'.one_lt] at h1
          omega

end NonSquarePrime

/-! ### Section 2: Potential Multiplicative Reduction for Non-Integral `j` -/

section LocalMultiplicative

private lemma isUnit_of_sub_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    {a b : R} (ha : IsUnit a) (hsub : b - a ∈ maximalIdeal R) : IsUnit b := by
  by_contra hb
  have hb_mem : b ∈ maximalIdeal R := mem_maximalIdeal _ |>.mpr hb
  have ha_mem : a ∈ maximalIdeal R := by
    have : a = b - (b - a) := by ring
    rw [this]
    exact (maximalIdeal R).sub_mem hb_mem hsub
  exact ((mem_maximalIdeal _).mp ha_mem) ha

private lemma j_congr {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve F}
    [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂) : W₁.j = W₂.j := by
  subst h; rfl

private lemma minimal_j_eq {K : Type*} [Field K] [ValuativeRel K]
    [IsDiscreteValuationRing 𝒪[K]] (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.minimal 𝒪[K]).j = W.j := by
  obtain ⟨C, hC⟩ := W.exists_smul_eq_minimal 𝒪[K]
  rw [j_congr hC.symm, variableChange_j]

/-- Over a nonarchimedean local field `K`, an elliptic curve `W` with non-integral `j`-invariant
acquires multiplicative reduction after a finite extension `L / K`. -/
private theorem exists_multiplicativeReduction_of_not_isInteger_j
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (hj : ¬ IsLocalization.IsInteger 𝒪[K] W.j) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : ValuativeRel L) (_ : TopologicalSpace L) (_ : IsNonarchimedeanLocalField L)
      (_ : ValuativeExtension K L),
      ((W⁄L).minimal 𝒪[L]).HasMultiplicativeReduction 𝒪[L] := by
  classical
  have hnot_int_ext : ∀ {L : Type u} [Field L] [Algebra K L] [FiniteDimensional K L]
      [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
      [ValuativeExtension K L],
      ¬ IsLocalization.IsInteger 𝒪[L] (W⁄L).j := by
    intro L _ _ _ _ _ _ _ hjL
    apply hj
    have hjL' : (W⁄L).j = algebraMap K L W.j := WeierstrassCurve.map_j W (algebraMap K L)
    rw [hjL'] at hjL
    obtain ⟨r, hr⟩ := hjL
    have hv : valuation K W.j ≤ 1 := by
      have hvL : valuation L (algebraMap K L W.j) ≤ 1 := by
        rw [← hr]
        exact (Valuation.mem_integer_iff _ _).mp r.2
      exact (Valuation.vle_one_iff (valuation K)).mp
        ((ValuativeExtension.vle_iff_vle (A := K) (B := L) (a := W.j) (b := 1)).mp (by
          simpa [map_one] using (Valuation.vle_one_iff (valuation L)).mpr hvL))
    exact ⟨⟨W.j, (Valuation.mem_integer_iff _ _).mpr hv⟩, rfl⟩
  by_cases h2 : IsUnit (2 : 𝒪[K])
  · have h2K : (2 : K) ≠ 0 := by
      rw [← map_ofNat (algebraMap 𝒪[K] K) 2]
      exact (h2.map _).ne_zero
    obtain ⟨L, _, _, _, _, C, B, hC⟩ :=
      W.exists_variableChange_smul_baseChange_eq_freyCurve_one h2K
    let _ := TauCeti.algebraicExtensionValuativeRel K L
    let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
    have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
    have _ : ValuativeExtension K L := TauCeti.algebraicExtension_valuativeExtension K L
    have hWL_ell : (W⁄L).IsElliptic := inferInstance
    have hFB_ell : (TauCeti.freyCurve 1 B).IsElliptic :=
      hC ▸ (inferInstance : (C • W⁄L).IsElliptic)
    have h2L : IsUnit (2 : 𝒪[L]) := by
      rw [← map_ofNat (algebraMap 𝒪[K] 𝒪[L]) 2]
      exact h2.map _
    have hnot_j : ¬ IsLocalization.IsInteger 𝒪[L] (W⁄L).j := hnot_int_ext
    have hnot_jB : ¬ IsLocalization.IsInteger 𝒪[L] (TauCeti.freyCurve 1 B).j := by
      rw [j_congr hC.symm, variableChange_j]
      exact hnot_j
    by_cases hBint : IsLocalization.IsInteger 𝒪[L] B
    · obtain ⟨β, hβ⟩ := hBint
      have hbase : (TauCeti.freyCurve 1 β).baseChange L = TauCeti.freyCurve 1 B := by
        rw [WeierstrassCurve.baseChange, TauCeti.map_freyCurve, map_one, hβ]
      have hnot_good : ¬ ((W⁄L).minimal 𝒪[L]).HasGoodReduction 𝒪[L] := fun hg =>
        hnot_j (by
          have := hg.isInteger_j
          rwa [minimal_j_eq] at this)
      have hc4_unit : IsUnit (TauCeti.freyCurve 1 β).c₄ := by
        rw [TauCeti.freyCurve_c₄, one_pow, one_mul]
        have h16 : IsUnit (16 : 𝒪[L]) := by
          rw [show (16 : 𝒪[L]) = 2 ^ 4 by norm_num]; exact h2L.pow 4
        refine h16.mul ?_
        by_contra hnotu
        have hmem_sq : 1 + β + β ^ 2 ∈ maximalIdeal 𝒪[L] := (mem_maximalIdeal _).mpr hnotu
        have hβ_or : β ∈ maximalIdeal 𝒪[L] ∨ 1 + β ∈ maximalIdeal 𝒪[L] := by
          by_contra hboth
          push Not at hboth
          have huβ : IsUnit β := notMem_maximalIdeal.mp hboth.1
          have hu1β : IsUnit (1 + β) := notMem_maximalIdeal.mp hboth.2
          have hΔu : IsUnit (TauCeti.freyCurve 1 β).Δ := by
            rw [TauCeti.freyCurve_Δ, one_pow, mul_one]
            exact (h16.mul (huβ.pow 2)).mul (hu1β.pow 2)
          apply hnot_jB
          have _ : (TauCeti.freyCurve 1 β).IsElliptic := ⟨hΔu⟩
          have hbase_ell : ((TauCeti.freyCurve 1 β)⁄L).IsElliptic := hbase.symm ▸ hFB_ell
          have hj_base : ((TauCeti.freyCurve 1 β)⁄L).j =
              algebraMap 𝒪[L] L (TauCeti.freyCurve 1 β).j :=
            WeierstrassCurve.map_j (TauCeti.freyCurve 1 β) (algebraMap 𝒪[L] L)
          rw [j_congr hbase.symm, hj_base]
          exact ⟨(TauCeti.freyCurve 1 β).j, rfl⟩
        have hprod_mem : β * (1 + β) ∈ maximalIdeal 𝒪[L] := by
          rcases hβ_or with h1 | h2'
          · exact (maximalIdeal 𝒪[L]).mul_mem_right _ h1
          · exact (maximalIdeal 𝒪[L]).mul_mem_left _ h2'
        have h1_mem : (1 : 𝒪[L]) ∈ maximalIdeal 𝒪[L] := by
          have : (1 : 𝒪[L]) = (1 + β + β ^ 2) - β * (1 + β) := by ring
          rw [this]
          exact (maximalIdeal 𝒪[L]).sub_mem hmem_sq hprod_mem
        exact (Ideal.IsMaximal.ne_top inferInstance)
          (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
      have hnot_add : ¬ ((W⁄L).minimal 𝒪[L]).HasAdditiveReduction 𝒪[L] :=
        (not_hasAdditiveReduction_minimal_iff_exists_isUnit 𝒪[L] (W⁄L)).mpr
          ⟨TauCeti.freyCurve 1 β, C, Or.inr hc4_unit, hC.trans hbase.symm⟩
      rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction 𝒪[L]
          (W := (W⁄L).minimal 𝒪[L]) with hg | hm | ha
      · exact (hnot_good hg).elim
      · exact ⟨L, _, _, ‹_›, _, _, ‹_›, ‹_›, hm⟩
      · exact (hnot_add ha).elim
    · -- `B ∉ 𝒪[L]`, so `B⁻¹ ∈ maximalIdeal 𝒪[L]`; adjoin `u` with `u² = B`.
      have hB0 : B ≠ 0 := by
        rintro rfl
        exact hBint ⟨0, by simp⟩
      let Ω := AlgebraicClosure L
      have hroot : ∃ u : Ω, u ^ 2 = algebraMap L Ω B := by
        have hdeg :
            (Polynomial.X ^ 2 - Polynomial.C (algebraMap L Ω B) : Polynomial Ω).degree ≠ 0 := by
          rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num
        obtain ⟨u, hu⟩ := IsAlgClosed.exists_root _ hdeg
        refine ⟨u, ?_⟩
        simpa [sub_eq_zero] using hu
      obtain ⟨u, hu⟩ := hroot
      let L' := IntermediateField.adjoin L ({u} : Set Ω)
      have _ : FiniteDimensional L L' :=
        IntermediateField.finiteDimensional_adjoin fun x hx => by
          rw [Set.mem_singleton_iff.mp hx]
          exact Algebra.IsIntegral.isIntegral u
      have _ : FiniteDimensional K L' := Module.Finite.trans L L'
      let _ := TauCeti.finiteIntermediateFieldValuativeRel L Ω L'
      let _ := TauCeti.finiteIntermediateFieldTopology L Ω L'
      have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField L Ω L'
      have _ := TauCeti.finiteIntermediateField_valuativeExtension L Ω L'
      have _ : ValuativeExtension K L' := ValuativeExtension.trans K L L'
      have h2L' : IsUnit (2 : 𝒪[L']) := by
        rw [← map_ofNat (algebraMap 𝒪[L] 𝒪[L']) 2]
        exact h2L.map _
      have hu_mem : u ∈ L' := IntermediateField.subset_adjoin L _ (Set.mem_singleton u)
      let u' : L' := ⟨u, hu_mem⟩
      have hu'_sq : u' ^ 2 = algebraMap L L' B := by
        apply Subtype.ext
        simpa [u'] using hu
      have hu'_ne : u' ≠ 0 := by
        intro h0
        have : algebraMap L L' B = 0 := by rw [← hu'_sq, h0]; simp
        exact hB0 ((algebraMap L L').injective (by simpa using this))
      have hBinv_lt : valuation L B⁻¹ < 1 := by
        have hgt : 1 < valuation L B := by
          by_contra hle
          exact hBint ⟨⟨B, (Valuation.mem_integer_iff _ _).mpr (not_lt.mp hle)⟩, rfl⟩
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
      have hBinv'_lt : valuation L' (algebraMap L L' B⁻¹) < 1 := by
        have := (ValuativeExtension.vlt_iff_vlt (A := L) (B := L') (a := B⁻¹) (b := 1)).mpr
          ((Valuation.vlt_one_iff (valuation L)).mpr hBinv_lt)
        simpa [map_one] using (Valuation.vlt_one_iff (valuation L')).mp this
      let γ : 𝒪[L'] := ⟨algebraMap L L' B⁻¹, (Valuation.mem_integer_iff _ _).mpr hBinv'_lt.le⟩
      have hγ_mem : γ ∈ maximalIdeal 𝒪[L'] := by
        rw [mem_maximalIdeal, mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one]
        exact hBinv'_lt
      have h16 : IsUnit (16 : 𝒪[L']) := by
        rw [show (16 : 𝒪[L']) = 2 ^ 4 by norm_num]; exact h2L'.pow 4
      have hc4_unit : IsUnit (TauCeti.freyCurve γ 1).c₄ := by
        rw [TauCeti.freyCurve_c₄, mul_one, one_pow]
        refine h16.mul (isUnit_of_sub_mem_maximalIdeal isUnit_one ?_)
        have : γ ^ 2 + γ + 1 - 1 = γ * (γ + 1) := by ring
        rw [this]
        exact (maximalIdeal 𝒪[L']).mul_mem_right _ hγ_mem
      let D : VariableChange L' := ⟨Units.mk0 u' hu'_ne, 0, 0, 0⟩
      have hD_smul : D • (TauCeti.freyCurve 1 B).baseChange L' =
          (TauCeti.freyCurve γ 1).baseChange L' := by
        have hB'_ne : algebraMap L L' B ≠ 0 := by rw [← hu'_sq]; exact pow_ne_zero 2 hu'_ne
        have hγ_coe : algebraMap 𝒪[L'] L' γ = (algebraMap L L' B)⁻¹ := by
          change algebraMap L L' B⁻¹ = (algebraMap L L' B)⁻¹
          exact map_inv₀ _ B
        have hF1 : (TauCeti.freyCurve 1 B).baseChange L' =
            TauCeti.freyCurve 1 (algebraMap L L' B) := by
          change (TauCeti.freyCurve 1 B).map (algebraMap L L') = _
          rw [TauCeti.map_freyCurve, map_one]
        have hF2 : (TauCeti.freyCurve γ 1).baseChange L' =
            TauCeti.freyCurve ((algebraMap L L' B)⁻¹) 1 := by
          change (TauCeti.freyCurve γ 1).map (algebraMap 𝒪[L'] L') = _
          rw [TauCeti.map_freyCurve, map_one, hγ_coe]
        rw [hF1, hF2]
        ext
        · simp [D, WeierstrassCurve.variableChange_a₁, TauCeti.freyCurve_a₁]
        · simp only [D, WeierstrassCurve.variableChange_a₂, TauCeti.freyCurve_a₂,
            TauCeti.freyCurve_a₁, Units.val_inv_eq_inv_val, Units.val_mk0, mul_zero,
            sub_zero, zero_pow two_ne_zero]
          rw [inv_pow, hu'_sq, add_zero, mul_sub, inv_mul_cancel₀ hB'_ne, mul_one]
        · simp [D, WeierstrassCurve.variableChange_a₃, TauCeti.freyCurve_a₃, TauCeti.freyCurve_a₁]
        · simp only [D, WeierstrassCurve.variableChange_a₄, TauCeti.freyCurve_a₄,
            TauCeti.freyCurve_a₁, TauCeti.freyCurve_a₂, TauCeti.freyCurve_a₃,
            Units.val_inv_eq_inv_val, Units.val_mk0, mul_zero, zero_mul, sub_zero,
            add_zero, one_mul, mul_one, zero_pow two_ne_zero]
          rw [← hu'_sq]; field_simp
        · simp [D, WeierstrassCurve.variableChange_a₆, TauCeti.freyCurve_a₆,
            TauCeti.freyCurve_a₁, TauCeti.freyCurve_a₂, TauCeti.freyCurve_a₃, TauCeti.freyCurve_a₄]
      have hCD : (D * C.baseChange L') • (W⁄L') = (TauCeti.freyCurve γ 1).baseChange L' := by
        rw [mul_smul]
        have h1 : C.baseChange L' • (W⁄L') = (TauCeti.freyCurve 1 B).baseChange L' := by
          have h2 := WeierstrassCurve.smul_baseChange_eq_baseChange_smul_map
            (L := L') (IsScalarTower.algebraMap_eq K L L').symm C W
          rw [h2]
          exact congrArg (fun V => V.baseChange L') hC
        rw [h1, hD_smul]
      have hWL'_ell : (W⁄L').IsElliptic := inferInstance
      have hnot_add : ¬ ((W⁄L').minimal 𝒪[L']).HasAdditiveReduction 𝒪[L'] :=
        (not_hasAdditiveReduction_minimal_iff_exists_isUnit 𝒪[L'] (W⁄L')).mpr
          ⟨TauCeti.freyCurve γ 1, D * C.baseChange L', Or.inr hc4_unit, hCD⟩
      have hnot_good : ¬ ((W⁄L').minimal 𝒪[L']).HasGoodReduction 𝒪[L'] := fun hg =>
        hnot_int_ext (L := L') (by have := hg.isInteger_j; rwa [minimal_j_eq] at this)
      rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction 𝒪[L']
          (W := (W⁄L').minimal 𝒪[L']) with hg | hm | ha
      · exact (hnot_good hg).elim
      · exact ⟨L', _, _, ‹_›, _, _, ‹_›, ‹_›, hm⟩
      · exact (hnot_add ha).elim
  · -- `2` is not a unit in `𝒪[K]`, so `3` is a unit; use Deuring normal form.
    have h3 : IsUnit (3 : 𝒪[K]) :=
      (IsLocalRing.isUnit_or_isUnit_one_sub_self (3 : 𝒪[K])).resolve_right
        fun h => h2 (by
          rw [show (1 : 𝒪[K]) - 3 = -(2 : 𝒪[K]) by ring, IsUnit.neg_iff] at h; exact h)
    have h3K : (3 : K) ≠ 0 := by
      rw [← map_ofNat (algebraMap 𝒪[K] K) 3]
      exact (h3.map _).ne_zero
    obtain ⟨L, _, _, _, _, C, a, hC⟩ :=
      W.exists_variableChange_smul_baseChange_eq_deuringNormalForm h3K
    let _ := TauCeti.algebraicExtensionValuativeRel K L
    let _ := TauCeti.algebraicExtensionNormedFieldTopology K L
    have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField K L
    have _ : ValuativeExtension K L := TauCeti.algebraicExtension_valuativeExtension K L
    have hWL_ell : (W⁄L).IsElliptic := inferInstance
    have hDa_ell : (deuringNormalForm a).IsElliptic :=
      hC ▸ (inferInstance : (C • W⁄L).IsElliptic)
    have h3L : IsUnit (3 : 𝒪[L]) := by
      rw [← map_ofNat (algebraMap 𝒪[K] 𝒪[L]) 3]
      exact h3.map _
    have hnot_j : ¬ IsLocalization.IsInteger 𝒪[L] (W⁄L).j := hnot_int_ext
    have hnot_ja : ¬ IsLocalization.IsInteger 𝒪[L] (deuringNormalForm a).j := by
      rw [j_congr hC.symm, variableChange_j]
      exact hnot_j
    have hnot_good : ¬ ((W⁄L).minimal 𝒪[L]).HasGoodReduction 𝒪[L] := fun hg =>
      hnot_j (by have := hg.isInteger_j; rwa [minimal_j_eq] at this)
    by_cases haint : IsLocalization.IsInteger 𝒪[L] a
    · obtain ⟨α, hα⟩ := haint
      have hbase : (deuringNormalForm α).baseChange L = deuringNormalForm a := by
        rw [WeierstrassCurve.baseChange, map_deuringNormalForm, hα]
      have hΔ_mem : α ^ 3 - 27 ∈ maximalIdeal 𝒪[L] := by
        rw [mem_maximalIdeal]
        intro hΔu
        apply hnot_ja
        have _ : (deuringNormalForm α).IsElliptic := ⟨by rw [deuringNormalForm_Δ]; exact hΔu⟩
        have hbase_ell : ((deuringNormalForm α)⁄L).IsElliptic := hbase.symm ▸ hDa_ell
        have hj_base : ((deuringNormalForm α)⁄L).j =
            algebraMap 𝒪[L] L (deuringNormalForm α).j :=
          WeierstrassCurve.map_j (deuringNormalForm α) (algebraMap 𝒪[L] L)
        rw [j_congr hbase.symm, hj_base]
        exact ⟨(deuringNormalForm α).j, rfl⟩
      have hα3_unit : IsUnit (α ^ 3) :=
        isUnit_of_sub_mem_maximalIdeal
          (by rw [show (27 : 𝒪[L]) = 3 ^ 3 by norm_num]; exact h3L.pow 3)
          hΔ_mem
      have hα_unit : IsUnit α := (isUnit_pow_iff three_ne_zero).mp hα3_unit
      have hα24_unit : IsUnit (α ^ 3 - 24) :=
        isUnit_of_sub_mem_maximalIdeal h3L (by
          have : (α ^ 3 - 24) - 3 = α ^ 3 - 27 := by ring
          rw [this]; exact hΔ_mem)
      have hc4_unit : IsUnit (deuringNormalForm α).c₄ := by
        rw [deuringNormalForm_c₄]
        exact hα_unit.mul hα24_unit
      have hnot_add : ¬ ((W⁄L).minimal 𝒪[L]).HasAdditiveReduction 𝒪[L] :=
        (not_hasAdditiveReduction_minimal_iff_exists_isUnit 𝒪[L] (W⁄L)).mpr
          ⟨deuringNormalForm α, C, Or.inr hc4_unit, hC.trans hbase.symm⟩
      rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction 𝒪[L]
          (W := (W⁄L).minimal 𝒪[L]) with hg | hm | ha
      · exact (hnot_good hg).elim
      · exact ⟨L, _, _, ‹_›, _, _, ‹_›, ‹_›, hm⟩
      · exact (hnot_add ha).elim
    · -- `a ∉ 𝒪[L]`, so `a⁻¹ ∈ maximalIdeal 𝒪[L]`; rescale by `u = a`.
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact haint ⟨0, by simp⟩
      have hainv_lt : valuation L a⁻¹ < 1 := by
        have hgt : 1 < valuation L a := by
          by_contra hle
          exact haint ⟨⟨a, (Valuation.mem_integer_iff _ _).mpr (not_lt.mp hle)⟩, rfl⟩
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
      let γ : 𝒪[L] := ⟨a⁻¹, (Valuation.mem_integer_iff _ _).mpr hainv_lt.le⟩
      have hγ_mem : γ ∈ maximalIdeal 𝒪[L] := by
        rw [mem_maximalIdeal, mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one]
        exact hainv_lt
      let W₀ : WeierstrassCurve 𝒪[L] := ⟨1, 0, γ ^ 3, 0, 0⟩
      have hc4_unit : IsUnit W₀.c₄ := by
        have hc4_eq : W₀.c₄ = 1 - 24 * γ ^ 3 := by
          simp [W₀, c₄, b₂, b₄]
        rw [hc4_eq]
        refine isUnit_of_sub_mem_maximalIdeal isUnit_one ?_
        have : (1 - 24 * γ ^ 3) - 1 = (-24 * γ ^ 2) * γ := by ring
        rw [this]
        exact (maximalIdeal 𝒪[L]).mul_mem_left _ hγ_mem
      let D : VariableChange L := ⟨Units.mk0 a ha0, 0, 0, 0⟩
      have hD_smul : D • deuringNormalForm a = W₀.baseChange L := by
        have hγ_coe : algebraMap 𝒪[L] L γ = a⁻¹ := rfl
        ext
        · simp [D, W₀, WeierstrassCurve.variableChange_a₁, deuringNormalForm_a₁, ha0]
        · simp [D, W₀, WeierstrassCurve.variableChange_a₂, deuringNormalForm_a₂,
            deuringNormalForm_a₁]
        · simp [D, W₀, WeierstrassCurve.variableChange_a₃, deuringNormalForm_a₃,
            deuringNormalForm_a₁, hγ_coe]
        · simp [D, W₀, WeierstrassCurve.variableChange_a₄, deuringNormalForm_a₄,
            deuringNormalForm_a₁, deuringNormalForm_a₂, deuringNormalForm_a₃]
        · simp [D, W₀, WeierstrassCurve.variableChange_a₆, deuringNormalForm_a₆,
            deuringNormalForm_a₁, deuringNormalForm_a₂, deuringNormalForm_a₃, deuringNormalForm_a₄]
      have hnot_add : ¬ ((W⁄L).minimal 𝒪[L]).HasAdditiveReduction 𝒪[L] :=
        (not_hasAdditiveReduction_minimal_iff_exists_isUnit 𝒪[L] (W⁄L)).mpr
          ⟨W₀, D * C, Or.inr hc4_unit, by rw [mul_smul, hC, hD_smul]⟩
      rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction 𝒪[L]
          (W := (W⁄L).minimal 𝒪[L]) with hg | hm | ha
      · exact (hnot_good hg).elim
      · exact ⟨L, _, _, ‹_›, _, _, ‹_›, ‹_›, hm⟩
      · exact (hnot_add ha).elim

end LocalMultiplicative

/-! ### Section 3: Ruling Out Multiplicative Reduction for CM Curves & Global Integrality -/

section GlobalIntegrality

/-- An elliptic curve with multiplicative reduction over a nonarchimedean local field cannot admit
an endomorphism satisfying `φ² - t φ + p = 0` with `t² < 4p`. -/
private theorem false_of_hasMultiplicativeReduction_of_cm_end
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (W : WeierstrassCurve K) [W.IsElliptic] [IsMinimal 𝒪[K] W]
    (hmult : W.HasMultiplicativeReduction 𝒪[K])
    {p : ℕ} {t : ℤ} (ht : t ^ 2 < 4 * (p : ℤ))
    (φ : TauCeti.Isogeny.Hom W.toAffine W.toAffine)
    (hφ : φ ^ 2 - t • φ + (p : ℤ) • 1 = 0) :
    False := by
  classical
  let d : ℤ := t ^ 2 - 4 * (p : ℤ)
  have hd : d < 0 := by omega
  let B : ℕ := max (max 4 (W.localMinimalDiscriminantValuation 𝒪[K])) (Nat.card 𝓀[K] + 2)
  obtain ⟨ℓ, hℓ_prime, hB_lt, h2_lt, hnsq⟩ := exists_prime_gt_not_isSquare_neg hd B
  have hidx_lt : max 4 (W.localMinimalDiscriminantValuation 𝒪[K]) < ℓ :=
    lt_of_le_of_lt (le_max_left _ _) hB_lt
  have hcard_lt : Nat.card 𝓀[K] < ℓ := by
    have := lt_of_le_of_lt (le_max_right _ _) hB_lt; omega
  have hℓk : (ℓ : 𝓀[K]) ≠ 0 := by
    intro h0
    have hdvd : ringChar 𝓀[K] ∣ ℓ := (ringChar.spec 𝓀[K] ℓ).mp h0
    have hfin : Finite 𝓀[K] := inferInstance
    let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
    have hchar_ne : ringChar 𝓀[K] ≠ 0 := by
      intro hc0
      have _ : CharP 𝓀[K] 0 := hc0 ▸ ringChar.charP 𝓀[K]
      have _ : CharZero 𝓀[K] := CharP.charP_to_charZero 𝓀[K]
      exact not_finite 𝓀[K]
    have hchar_prime : (ringChar 𝓀[K]).Prime :=
      (CharP.char_is_prime_or_zero 𝓀[K] (ringChar 𝓀[K])).resolve_right hchar_ne
    have hchar_le : ringChar 𝓀[K] ≤ Nat.card 𝓀[K] := by
      have hcard_dvd : ringChar 𝓀[K] ∣ Nat.card 𝓀[K] := by
        rw [← ringChar.spec 𝓀[K], Nat.card_eq_fintype_card, Nat.cast_card_eq_zero]
      exact Nat.le_of_dvd Nat.card_pos hcard_dvd
    have heq : ringChar 𝓀[K] = ℓ := (Nat.prime_dvd_prime_iff_eq hchar_prime hℓ_prime).mp hdvd
    omega
  obtain ⟨f_deg, hd_ex⟩ :=
    Affine.Point.exists_addOrderOf_eq_unramifiedExtension hmult hℓ_prime hℓk (AlgebraicClosure K)
  let L := TauCeti.unramifiedExtension K (AlgebraicClosure K) f_deg
  let _ := TauCeti.finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
  let _ := TauCeti.finiteIntermediateFieldTopology K (AlgebraicClosure K) L
  have _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
  have _ := TauCeti.finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L
  have _ : TauCeti.IsUnramified K L := TauCeti.isUnramified_unramifiedExtension
  obtain ⟨P, hP₀, hP_ord⟩ : ∃ P : (W⁄L).toAffine.Point,
      P ∈ (W⁄L).toAffine.nonsingularReduction (valuation L) ∧ addOrderOf P = ℓ := hd_ex
  have hP_tor : ℓ • P = 0 := hP_ord ▸ addOrderOf_nsmul_eq_zero P
  let ψ : TauCeti.Isogeny.Hom (W⁄L).toAffine (W⁄L).toAffine :=
    φ.map (algebraMap K L)
  have hψ_quad : ψ ^ 2 - t • ψ + (p : ℤ) • 1 = 0 := by
    have h := congrArg (TauCeti.Isogeny.Hom.mapRingHom (W₁ := W.toAffine) (algebraMap K L)) hφ
    rw [map_add, map_sub, map_pow, map_zsmul, map_zsmul, map_one, map_zero,
      TauCeti.Isogeny.Hom.mapRingHom_apply] at h
    exact h
  have hQ_tor : ℓ • ψ.pointMap P = 0 := by
    rw [← ψ.pointMap_nsmul, hP_tor, ψ.pointMap_zero]
  have hQ₀ : ψ.pointMap P ∈ (W⁄L).toAffine.nonsingularReduction (valuation L) :=
    Affine.Point.mem_nonsingularReduction_baseChange_of_isUnramified W hℓ_prime hidx_lt hQ_tor
  -- Compare `E₀(L) ⊓ W(L)[ℓ]` with `⟨P⟩` using `natCard_nonsingularReduction_inf_torsionBy_dvd`.
  let uL := TauCeti.maximalPrime L
  have hequiv : (uL.valuation L).IsEquiv (valuation L) := TauCeti.isEquiv_valuation_maximalPrime L
  have hcongr : (W⁄L).toAffine.nonsingularReduction (uL.valuation L) =
      (W⁄L).toAffine.nonsingularReduction (valuation L) :=
    Affine.nonsingularReduction_congr (uL.valuation L) hequiv
  have hmultL : (W⁄L).HasMultiplicativeReduction 𝒪[L] :=
    (W.hasMultiplicativeReduction_baseChange_iff 𝒪[K] 𝒪[L]
      TauCeti.algebraMap_comp_algebraMap_integerRing).mpr hmult
  have hΔ_lt : uL.valuation L (W⁄L).Δ < 1 := by
    have hbad : ¬ (W⁄L).HasGoodReduction 𝒪[L] := hmultL.not_hasGoodReduction 𝒪[L]
    have hvlt : valuation L (W⁄L).Δ < 1 := by
      have hvle : valuation L (W⁄L).Δ ≤ 1 := by
        rw [← integralModel_Δ_eq 𝒪[L] (W⁄L)]
        exact (Valuation.mem_integer_iff _ _).mp ((integralModel 𝒪[L] (W⁄L)).Δ).2
      refine lt_of_le_of_ne hvle fun hv1 => hbad ?_
      rw [hasGoodReduction_iff_isUnit_integralModel_Δ]
      by_contra hnu
      have hlt := Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp hnu
      have heq : valuation L (integralModel 𝒪[L] (W⁄L)).Δ = valuation L (W⁄L).Δ := by
        congr 1
        exact integralModel_Δ_eq 𝒪[L] (W⁄L)
      rw [heq, hv1] at hlt
      exact lt_irrefl 1 hlt
    exact (Valuation.isEquiv_iff_val_lt_one.mp hequiv).mpr hvlt
  have hℓ_notMem : (ℓ : 𝒪[L]) ∉ uL.asIdeal := by
    intro hmem
    have h0 : (ℓ : 𝓀[L]) = 0 := by
      rw [← map_natCast (IsLocalRing.residue 𝒪[L]), IsLocalRing.residue_eq_zero_iff]
      exact hmem
    have : algebraMap 𝓀[K] 𝓀[L] (ℓ : 𝓀[K]) = 0 := by simpa using h0
    exact hℓk ((algebraMap 𝓀[K] 𝓀[L]).injective (by simpa using this))
  have hcard_dvd :
      Nat.card ↥((W⁄L).toAffine.nonsingularReduction (uL.valuation L) ⊓
        AddSubgroup.torsionBy (W⁄L).toAffine.Point ℓ) ∣ ℓ :=
    Affine.Point.natCard_nonsingularReduction_inf_torsionBy_dvd uL hΔ_lt hℓ_notMem
  let H : AddSubgroup (W⁄L).toAffine.Point :=
    (W⁄L).toAffine.nonsingularReduction (valuation L) ⊓ AddSubgroup.torsionBy (W⁄L).toAffine.Point ℓ
  have hH_dvd : Nat.card H ∣ ℓ := by dsimp only [H]; rwa [← hcongr]
  have hP_mem_H : P ∈ H := ⟨hP₀, AddSubgroup.torsionBy.nsmul_iff.mpr hP_tor⟩
  have hQ_mem_H : ψ.pointMap P ∈ H := ⟨hQ₀, AddSubgroup.torsionBy.nsmul_iff.mpr hQ_tor⟩
  have hzP_le : AddSubgroup.zmultiples P ≤ H :=
    AddSubgroup.zmultiples_le.mpr hP_mem_H
  have hcard_zP : Nat.card (AddSubgroup.zmultiples P) = ℓ := by
    rw [Nat.card_zmultiples, hP_ord]
  have _ : Finite H := Nat.finite_of_card_ne_zero fun h0 =>
    hℓ_prime.ne_zero (zero_dvd_iff.mp (h0 ▸ hH_dvd))
  have hcard_H_eq : Nat.card H = ℓ := by
    have hdvd1 : ℓ ∣ Nat.card H := by
      rw [← hcard_zP]
      exact AddSubgroup.card_dvd_of_le hzP_le
    exact Nat.dvd_antisymm hH_dvd hdvd1
  have hzP_eq_H : AddSubgroup.zmultiples P = H := by
    have hsub : (AddSubgroup.zmultiples P : Set (W⁄L).toAffine.Point) ⊆
        (H : Set (W⁄L).toAffine.Point) := hzP_le
    have hle : (H : Set (W⁄L).toAffine.Point).ncard ≤
        (AddSubgroup.zmultiples P : Set (W⁄L).toAffine.Point).ncard := by
      have h1 : (H : Set (W⁄L).toAffine.Point).ncard = Nat.card H := by
        rw [← Nat.card_coe_set_eq]; rfl
      have h2 : (AddSubgroup.zmultiples P : Set (W⁄L).toAffine.Point).ncard =
          Nat.card (AddSubgroup.zmultiples P) := by
        rw [← Nat.card_coe_set_eq]; rfl
      rw [h1, h2, hcard_H_eq, hcard_zP]
    exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hsub hle (Set.toFinite _))
  have hQ_mem_zP : ψ.pointMap P ∈ AddSubgroup.zmultiples P := hzP_eq_H ▸ hQ_mem_H
  obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp hQ_mem_zP
  have hzero_pt : (ψ ^ 2 - t • ψ + (p : ℤ) • 1).pointMap P = 0 := by
    rw [hψ_quad, TauCeti.Isogeny.Hom.zero_pointMap]
  have heval : (a ^ 2 - t * a + (p : ℤ)) • P = 0 := by
    have h1 : (ψ ^ 2).pointMap P = (a ^ 2) • P := by
      rw [sq, TauCeti.Isogeny.Hom.mul_def, TauCeti.Isogeny.Hom.comp_pointMap, ← ha,
        ψ.pointMap_zsmul, ← ha, smul_smul, sq]
    simp only [TauCeti.Isogeny.Hom.add_pointMap, TauCeti.Isogeny.Hom.sub_pointMap,
      TauCeti.Isogeny.Hom.zsmul_pointMap, h1, ← ha] at hzero_pt
    have hid : (1 : TauCeti.Isogeny.Hom (W⁄L).toAffine (W⁄L).toAffine).pointMap P = P :=
      TauCeti.Isogeny.Hom.id_pointMap P
    rw [hid] at hzero_pt
    have hcomb : (a ^ 2 - t * a + (p : ℤ)) • P =
        a ^ 2 • P - t • (a • P) + (p : ℤ) • P := by
      rw [add_zsmul, sub_zsmul, mul_zsmul]
      abel
    rw [hcomb]
    exact hzero_pt
  have hdvd_quad : (ℓ : ℤ) ∣ a ^ 2 - t * a + (p : ℤ) := by
    rw [← hP_ord]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr heval
  apply hnsq
  refine ⟨((2 * a - t : ℤ) : ZMod ℓ), ?_⟩
  have hrel : (2 * a - t) ^ 2 - d = 4 * (a ^ 2 - t * a + (p : ℤ)) := by
    dsimp [d]; ring
  have hdvd_sq : (ℓ : ℤ) ∣ (2 * a - t) ^ 2 - d := by
    rw [hrel]; exact dvd_mul_of_dvd_right hdvd_quad 4
  have hmod0 : (((2 * a - t) ^ 2 - d : ℤ) : ZMod ℓ) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_sq
  push_cast at hmod0 ⊢
  linear_combination -hmod0

/-- **Integrality of CM `j`-invariants**: if an elliptic curve `E` over a number field `M` admits
an endomorphism `φ` satisfying `φ² - t φ + p = 0` with `t² < 4p`, then `E.j` is integral
over `ℤ`. -/
theorem isIntegral_j_of_cm_end
    {M : Type*} [Field M] [NumberField M]
    (E : WeierstrassCurve M) [E.IsElliptic]
    {p : ℕ} {t : ℤ} (ht : t ^ 2 < 4 * (p : ℤ))
    (φ : TauCeti.Isogeny.Hom E.toAffine E.toAffine)
    (hφ : φ ^ 2 - t • φ + (p : ℤ) • 1 = 0) :
    IsIntegral ℤ E.j := by
  have hall : ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M E.j ≤ 1 := by
    intro v
    by_contra hgt
    have hv_gt : 1 < v.valuation M E.j := not_le.mp hgt
    let K := v.adicCompletion M
    have _ : Finite ((𝓞 M) ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    have _ : IsNonarchimedeanLocalField K := v.isNonarchimedeanLocalField_adicCompletion
    have hnot_int : ¬ IsLocalization.IsInteger 𝒪[K] (E⁄K).j := by
      rintro ⟨r, hr⟩
      have hjK : (E⁄K).j = algebraMap M K E.j := WeierstrassCurve.map_j E (algebraMap M K)
      have hvK : Valued.v (E.j : v.adicCompletion M) ≤ 1 := by
        have hmem : (E.j : v.adicCompletion M) ∈ 𝒪[K] := by
          change algebraMap M K E.j ∈ 𝒪[K]
          rw [← hjK, ← hr]; exact r.2
        rw [v.integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring,
          HeightOneSpectrum.mem_adicCompletionIntegers] at hmem
        exact hmem
      rw [v.valuedAdicCompletion_eq_valuation' E.j] at hvK
      exact hv_gt.not_ge hvK
    have _ : (E⁄K).IsElliptic := inferInstance
    obtain ⟨L, _, _, _, _, _, _, _, hmultL⟩ :=
      exists_multiplicativeReduction_of_not_isInteger_j (E⁄K) hnot_int
    let W' := ((E⁄K)⁄L).minimal 𝒪[L]
    obtain ⟨C, hC⟩ := ((E⁄K)⁄L).exists_smul_eq_minimal 𝒪[L]
    have _ : ((E⁄K)⁄L).IsElliptic := inferInstance
    have _ : W'.IsElliptic := by
      change (minimal 𝒪[L] ((E⁄K)⁄L)).IsElliptic
      rw [← hC]
      infer_instance
    let φ₀ : TauCeti.Isogeny.Hom (E⁄K).toAffine (E⁄K).toAffine := φ.map (algebraMap M K)
    have h1 : φ₀ ^ 2 - t • φ₀ + (p : ℤ) • 1 = 0 := by
      have h := congrArg (TauCeti.Isogeny.Hom.mapRingHom (W₁ := E.toAffine) (algebraMap M K)) hφ
      rw [map_add, map_sub, map_pow, map_zsmul, map_zsmul, map_one, map_zero,
        TauCeti.Isogeny.Hom.mapRingHom_apply] at h
      exact h
    let φ₁ : TauCeti.Isogeny.Hom ((E⁄K)⁄L).toAffine ((E⁄K)⁄L).toAffine :=
      φ₀.map (algebraMap K L)
    have hφ₁ : φ₁ ^ 2 - t • φ₁ + (p : ℤ) • 1 = 0 := by
      have h2 := congrArg
        (TauCeti.Isogeny.Hom.mapRingHom (W₁ := (E⁄K).toAffine) (algebraMap K L)) h1
      rw [map_add, map_sub, map_pow, map_zsmul, map_zsmul, map_one, map_zero,
        TauCeti.Isogeny.Hom.mapRingHom_apply] at h2
      exact h2
    have hC_aff : C • ((E⁄K)⁄L).toAffine = W'.toAffine := congrArg WeierstrassCurve.toAffine hC
    have hCinv_aff : C⁻¹ • W'.toAffine = ((E⁄K)⁄L).toAffine := by
      rw [← hC_aff, inv_smul_smul]
    let α : TauCeti.Isogeny.Hom ((E⁄K)⁄L).toAffine W'.toAffine :=
      TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.variableChangeIsogeny C hC_aff)
    let β : TauCeti.Isogeny.Hom W'.toAffine ((E⁄K)⁄L).toAffine :=
      TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.variableChangeIsogeny C⁻¹ hCinv_aff)
    have hαβ : α.comp β = 1 := by
      dsimp only [α, β]
      rw [TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
        TauCeti.Isogeny.variableChangeIsogeny_comp]
      have hmul : C * C⁻¹ = 1 := mul_inv_cancel C
      have hvc : TauCeti.Isogeny.variableChangeIsogeny (C * C⁻¹)
          (by rw [mul_smul, hCinv_aff, hC_aff]) = TauCeti.Isogeny.id W'.toAffine := by
        rw [← TauCeti.Isogeny.variableChangeIsogeny_one (one_smul _ W'.toAffine)]
        exact (TauCeti.Isogeny.variableChangeIsogeny_inj _ _ _ _).mpr hmul
      rw [hvc, ← TauCeti.Isogeny.Hom.id_def, ← TauCeti.Isogeny.Hom.one_def]
    have hβα : β.comp α = 1 := by
      dsimp only [α, β]
      rw [TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny,
        TauCeti.Isogeny.variableChangeIsogeny_comp]
      have hmul : C⁻¹ * C = 1 := inv_mul_cancel C
      have hvc : TauCeti.Isogeny.variableChangeIsogeny (C⁻¹ * C)
          (by rw [mul_smul, hC_aff, hCinv_aff]) = TauCeti.Isogeny.id ((E⁄K)⁄L).toAffine := by
        rw [← TauCeti.Isogeny.variableChangeIsogeny_one (one_smul _ ((E⁄K)⁄L).toAffine)]
        exact (TauCeti.Isogeny.variableChangeIsogeny_inj _ _ _ _).mpr hmul
      rw [hvc, ← TauCeti.Isogeny.Hom.id_def, ← TauCeti.Isogeny.Hom.one_def]
    let φ' : TauCeti.Isogeny.Hom W'.toAffine W'.toAffine := (α.comp φ₁).comp β
    have hφ' : φ' ^ 2 - t • φ' + (p : ℤ) • 1 = 0 := by
      have hsq : φ' ^ 2 = (α.comp (φ₁ ^ 2)).comp β := by
        rw [sq, sq, TauCeti.Isogeny.Hom.mul_def, TauCeti.Isogeny.Hom.mul_def]
        dsimp only [φ']
        simp only [TauCeti.Isogeny.Hom.comp_assoc]
        rw [← TauCeti.Isogeny.Hom.comp_assoc β α, hβα, TauCeti.Isogeny.Hom.one_def,
          TauCeti.Isogeny.Hom.id_comp]
      have hconj : (α.comp (φ₁ ^ 2 - t • φ₁ + (p : ℤ) • 1)).comp β =
          φ' ^ 2 - t • φ' + (p : ℤ) • 1 := by
        rw [TauCeti.Isogeny.Hom.comp_add, TauCeti.Isogeny.Hom.comp_sub,
          TauCeti.Isogeny.Hom.add_comp, TauCeti.Isogeny.Hom.sub_comp,
          TauCeti.Isogeny.Hom.comp_zsmul, TauCeti.Isogeny.Hom.zsmul_comp,
          TauCeti.Isogeny.Hom.comp_zsmul, TauCeti.Isogeny.Hom.zsmul_comp,
          ← hsq, TauCeti.Isogeny.Hom.one_def, TauCeti.Isogeny.Hom.comp_id, hαβ]
      rw [← hconj, hφ₁, TauCeti.Isogeny.Hom.comp_zero, TauCeti.Isogeny.Hom.zero_comp]
    exact false_of_hasMultiplicativeReduction_of_cm_end W' hmultL ht φ' hφ'
  obtain ⟨r, hr⟩ :=
    RingHom.mem_range.mp (HeightOneSpectrum.mem_integers_of_valuation_le_one M E.j hall)
  rw [← hr]
  exact r.2

end GlobalIntegrality

end Papers.arxiv_2208_01634
