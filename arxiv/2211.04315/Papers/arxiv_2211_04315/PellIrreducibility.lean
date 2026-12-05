module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jan Buzek, Junaid Hasan, Jason Liu, Michael Naehrig, and Anthony Vigil, "Finding twin smooth
integers by solving Pell equations", arXiv:2211.04315 (v1), https://arxiv.org/abs/2211.04315.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_04315.PellPolynomials

import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Irreducibility of Pell Polynomials `p_{2^k}(X)`

This module formalizes part `(e)` of Lemma `\label{lem:pnun}` and the characterization of
irreducible Pell polynomials `p_n(X) ∈ ℤ[X]` from Subsection 2.1 of Buzek, Hasan, Liu, Naehrig,
and Vigil, *Finding twin smooth integers by solving Pell equations* (`arXiv:2211.04315v1`).

## Main declarations

* `Papers.arxiv_2211_04315.irreducible_pellPolyP_two_pow`: `p_{2^k}(X)` is irreducible in `ℤ[X]`
  for every `k : ℕ` (rescaled Eisenstein criterion at `p = 2` and Gauss's lemma).
* `Papers.arxiv_2211_04315.irreducible_pellPolyP_iff` and
  `Papers.arxiv_2211_04315.irreducible_pellPolyP_iff_of_two_le`: `p_n(X)` is irreducible in `ℤ[X]`
  if and only if `n = 2^k` (for `k ≥ 0`, and for `k ≥ 1` when `n ≥ 2`).
* `Papers.arxiv_2211_04315.pellPolyP_one_irreducible`,
  `Papers.arxiv_2211_04315.pellPolyP_four_irreducible`, and
  `Papers.arxiv_2211_04315.pellPolyP_six_not_irreducible`: concrete irreducibility and
  reducibility checks at `n = 1, 4, 6`.

## Source correspondence

* `pell-twins.tex`, Subsection 2.1, Lemma `\label{lem:pnun}(e)`
  (line 198) and line 221: `irreducible_pellPolyP_two_pow`, `irreducible_pellPolyP_iff`,
  `irreducible_pellPolyP_iff_of_two_le`.

## Formalization Notes

* In `arXiv:2211.04315v1` (Section 2.1, line 221), the text writes that `p_n(x)` is irreducible
  if and only if `n = 2^k` for some `k ≥ 1`, omitting the `k = 0` case `p_1(x) = x`, which is also
  irreducible in `ℤ[x]` (`pellPolyP_one_irreducible`, `irreducible_pellPolyP_iff`).
-/

public section

namespace Papers.arxiv_2211_04315

open Polynomial

private theorem pellPolyP_two_pow_succ (k : ℕ) :
    pellPolyP (2 ^ (k + 1)) = 2 * pellPolyP (2 ^ k) ^ 2 - 1 := by
  rw [pow_succ, pellPolyP_mul, pellPolyP_two, Polynomial.sub_comp, Polynomial.mul_comp,
    Polynomial.pow_comp, Polynomial.X_comp, Polynomial.ofNat_comp, Polynomial.one_comp]
  norm_num

private theorem pellPolyP_two_pow_coeff_zero_sq {k : ℕ} (hk : 1 ≤ k) :
    ((pellPolyP (2 ^ k)).coeff 0) ^ 2 = 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [pow_one, pellPolyP_two]
      simp
    · rw [pellPolyP_two_pow_succ]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
        AddMonoidAlgebra.coeff_one_zero, sq, Polynomial.mul_coeff_zero]
      have h0 := ih hm
      calc _ = 4 * ((pellPolyP (2 ^ m)).coeff 0 ^ 2) ^ 2 -
          4 * (pellPolyP (2 ^ m)).coeff 0 ^ 2 + 1 := by ring
        _ = 1 := by rw [h0]; norm_num

private theorem pellPolyP_two_pow_coeff_dvd {k : ℕ} (hk : 1 ≤ k) :
    ∀ d < 2 ^ k, (2 ^ d : ℤ) ∣ (pellPolyP (2 ^ k)).coeff d := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · intro d hd
      have h2 : pellPolyP (2 ^ (0 + 1)) = 2 * Polynomial.X ^ 2 - 1 := pellPolyP_two
      rw [h2]
      rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> simp [Polynomial.coeff_one]
    · intro d hd
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · simp
      · set f := pellPolyP (2 ^ m)
        set N := 2 ^ m
        have hdeg : f.natDegree = N := natDegree_pellPolyP N
        have hlead : f.coeff N = 2 ^ (N - 1) := by
          have hl := leadingCoeff_pellPolyP (n := N) Nat.one_le_two_pow
          rw [Polynomial.leadingCoeff, hdeg] at hl
          exact hl
        have hpow : (2 : ℤ) * 2 ^ (N - 1) = 2 ^ N := by
          rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow]
        rw [pellPolyP_two_pow_succ, Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul,
          Polynomial.coeff_one, ite_eq_right hdpos.ne', sub_zero, sq, Polynomial.coeff_mul,
          Finset.mul_sum]
        refine Finset.dvd_sum fun x hx ↦ ?_
        rw [Finset.mem_antidiagonal] at hx
        by_cases hx1 : N < x.1
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < x.1),
            zero_mul, mul_zero]
          exact dvd_zero _
        · by_cases hx2 : N < x.2
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < x.2),
              mul_zero, mul_zero]
            exact dvd_zero _
          · rcases (by omega : x.1 ≤ N).lt_or_eq with hx1lt | hx1eq <;>
              rcases (by omega : x.2 ≤ N).lt_or_eq with hx2lt | hx2eq
            · obtain ⟨c1, hc1⟩ := ih hm x.1 hx1lt
              obtain ⟨c2, hc2⟩ := ih hm x.2 hx2lt
              exact ⟨2 * (c1 * c2), by rw [hc1, hc2, ← hx, pow_add]; ring⟩
            · obtain ⟨c1, hc1⟩ := ih hm x.1 hx1lt
              refine ⟨c1, ?_⟩
              rw [hx2eq, hlead, hc1, ← hx, hx2eq]
              calc
                2 * (2 ^ x.1 * c1 * 2 ^ (N - 1))
                  = 2 ^ x.1 * (2 * 2 ^ (N - 1)) * c1 := by ring
                _ = 2 ^ (x.1 + N) * c1 := by rw [hpow, pow_add]
            · obtain ⟨c2, hc2⟩ := ih hm x.2 hx2lt
              refine ⟨c2, ?_⟩
              rw [hx1eq, hlead, hc2, ← hx, hx1eq]
              calc
                2 * (2 ^ (N - 1) * (2 ^ x.2 * c2))
                  = (2 * 2 ^ (N - 1)) * 2 ^ x.2 * c2 := by ring
                _ = 2 ^ (N + x.2) * c2 := by rw [hpow, pow_add]
            · omega

private theorem pellPolyP_two_pow_isPrimitive {k : ℕ} (hk : 1 ≤ k) :
    (pellPolyP (2 ^ k)).IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  have h0 : r ∣ (pellPolyP (2 ^ k)).coeff 0 := by
    obtain ⟨g, hg⟩ := hr
    exact ⟨g.coeff 0, by rw [hg, Polynomial.coeff_C_mul]⟩
  have hsq : ((pellPolyP (2 ^ k)).coeff 0) ^ 2 = 1 := pellPolyP_two_pow_coeff_zero_sq hk
  have hu : IsUnit ((pellPolyP (2 ^ k)).coeff 0) :=
    Int.isUnit_iff.mpr (sq_eq_one_iff.mp hsq)
  exact isUnit_of_dvd_unit h0 hu

private noncomputable def eisensteinRescaledP (k : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ (2 ^ k) +
    ∑ d ∈ Finset.range (2 ^ k),
      Polynomial.C (2 * ((pellPolyP (2 ^ k)).coeff d / (2 ^ d : ℤ))) * Polynomial.X ^ d

private theorem eisensteinRescaledP_def (k : ℕ) :
    eisensteinRescaledP k =
      Polynomial.X ^ (2 ^ k) +
        ∑ d ∈ Finset.range (2 ^ k),
          Polynomial.C (2 * ((pellPolyP (2 ^ k)).coeff d / (2 ^ d : ℤ))) * Polynomial.X ^ d :=
  rfl

private theorem eisensteinRescaledP_sum_degree_lt (k : ℕ) :
    (∑ d ∈ Finset.range (2 ^ k),
      Polynomial.C (2 * ((pellPolyP (2 ^ k)).coeff d / (2 ^ d : ℤ))) * Polynomial.X ^ d).degree <
      ((2 ^ k : ℕ) : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe (2 ^ k))).mpr fun d hd ↦ ?_)
  exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le d _)
    (Nat.cast_lt.mpr (Finset.mem_range.mp hd))

private theorem eisensteinRescaledP_monic (k : ℕ) :
    (eisensteinRescaledP k).Monic :=
  Polynomial.monic_X_pow_add (eisensteinRescaledP_sum_degree_lt k)

private theorem eisensteinRescaledP_irreducible {k : ℕ} (hk : 1 ≤ k) :
    Irreducible (eisensteinRescaledP k) := by
  set P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have h2prime : Prime (2 : ℤ) := by
    refine ⟨by norm_num, by decide, fun a b ⟨c, hc⟩ ↦ ?_⟩
    rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
      rcases Int.emod_two_eq_zero_or_one b with hb | hb
    · exact Or.inl ⟨a / 2, by omega⟩
    · exact Or.inl ⟨a / 2, by omega⟩
    · exact Or.inr ⟨b / 2, by omega⟩
    · exfalso
      have ha' : a = 2 * (a / 2) + 1 := by omega
      have hb' : b = 2 * (b / 2) + 1 := by omega
      rw [ha', hb'] at hc
      have hmod : (2 * (a / 2) + 1) * (2 * (b / 2) + 1) =
          2 * (2 * (a / 2) * (b / 2) + a / 2 + b / 2) + 1 := by ring
      omega
  have hP : P.IsPrime := (Ideal.span_singleton_prime two_ne_zero).mpr h2prime
  have hmon : (eisensteinRescaledP k).Monic := eisensteinRescaledP_monic k
  have hdeg : (eisensteinRescaledP k).degree = (2 ^ k : ℕ) := by
    rw [eisensteinRescaledP_def, Polynomial.degree_add_eq_left_of_degree_lt]
    · exact Polynomial.degree_X_pow (2 ^ k)
    · rw [Polynomial.degree_X_pow]
      exact eisensteinRescaledP_sum_degree_lt k
  have hlead : (eisensteinRescaledP k).leadingCoeff ∉ P := by
    rw [hmon.leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  have hcoeff : ∀ n : ℕ, (n : WithBot ℕ) < (eisensteinRescaledP k).degree →
      (eisensteinRescaledP k).coeff n ∈ P := by
    intro n hn
    rw [hdeg, Nat.cast_lt] at hn
    rw [eisensteinRescaledP_def, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      ite_eq_right hn.ne, zero_add]
    change (Polynomial.lcoeff ℤ n) (∑ d ∈ Finset.range (2 ^ k), _) ∈ P
    rw [map_sum]
    refine P.sum_mem fun d _ ↦ ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs
    · rw [mul_one, Ideal.mem_span_singleton]
      exact dvd_mul_right 2 _
    · rw [mul_zero]
      exact P.zero_mem
  have hdeg0 : 0 < (eisensteinRescaledP k).degree := by
    rw [hdeg, Nat.cast_pos]
    exact Nat.one_le_two_pow
  have h0 : (eisensteinRescaledP k).coeff 0 ∉ P ^ 2 := by
    have h0pos : 0 < 2 ^ k := Nat.one_le_two_pow
    have hc0 : (eisensteinRescaledP k).coeff 0 = 2 * (pellPolyP (2 ^ k)).coeff 0 := by
      rw [eisensteinRescaledP_def, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        ite_eq_right h0pos.ne, zero_add]
      change (Polynomial.lcoeff ℤ 0) (∑ d ∈ Finset.range (2 ^ k), _) = _
      rw [map_sum, Finset.sum_eq_single 0
        (fun d _ hd ↦ by
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right hd.symm, mul_zero])
        (fun h ↦ absurd (Finset.mem_range.mpr h0pos) h)]
      simp
    rw [hc0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro ⟨m, hm⟩
    have hdvd2 : (2 : ℤ) ∣ (pellPolyP (2 ^ k)).coeff 0 := ⟨m, by linarith⟩
    have hsq := pellPolyP_two_pow_coeff_zero_sq hk
    rcases hdvd2 with ⟨t, ht⟩
    rw [ht] at hsq
    have h1 : (2 * t) = 1 ∨ (2 * t) = -1 := sq_eq_one_iff.mp hsq
    omega
  exact Polynomial.irreducible_of_eisenstein_criterion hP hlead hcoeff hdeg0 h0 hmon.isPrimitive

private theorem eisensteinRescaledP_comp_two_mul_X {k : ℕ} (hk : 1 ≤ k) :
    (eisensteinRescaledP k).comp (2 * Polynomial.X) = 2 * pellPolyP (2 ^ k) := by
  set f := pellPolyP (2 ^ k)
  have hdeg : f.natDegree = 2 ^ k := natDegree_pellPolyP (2 ^ k)
  have hlead : f.coeff (2 ^ k) = 2 ^ (2 ^ k - 1) := by
    have hl := leadingCoeff_pellPolyP (n := 2 ^ k) Nat.one_le_two_pow
    rw [Polynomial.leadingCoeff, hdeg] at hl
    exact hl
  rw [eisensteinRescaledP_def, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.sum_comp]
  have hsum :
      (∑ x ∈ Finset.range (2 ^ k),
        (Polynomial.C (2 * (f.coeff x / (2 ^ x : ℤ))) * Polynomial.X ^ x).comp
          (2 * Polynomial.X)) =
      ∑ x ∈ Finset.range (2 ^ k), 2 * (Polynomial.C (f.coeff x) * Polynomial.X ^ x) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    have hmul : (f.coeff d / (2 ^ d : ℤ)) * 2 ^ d = f.coeff d :=
      Int.ediv_mul_cancel (pellPolyP_two_pow_coeff_dvd hk d (Finset.mem_range.mp hd))
    calc _ = Polynomial.C (2 * ((f.coeff d / (2 ^ d : ℤ)) * 2 ^ d)) * Polynomial.X ^ d := by
          rw [mul_pow, ← Polynomial.C_ofNat, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
          congr 1
          ring_nf
      _ = _ := by rw [hmul, Polynomial.C_mul, Polynomial.C_ofNat]; ring
  have htop : (2 * Polynomial.X : Polynomial ℤ) ^ (2 ^ k) =
      2 * (Polynomial.C (f.coeff (2 ^ k)) * Polynomial.X ^ (2 ^ k)) := by
    rw [hlead, mul_pow, ← Polynomial.C_ofNat, ← Polynomial.C_pow,
      show (2 : ℤ) ^ (2 ^ k) = 2 * 2 ^ (2 ^ k - 1) by
        rw [← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow],
      Polynomial.C_mul, Polynomial.C_ofNat]
    ring
  rw [hsum, ← Finset.mul_sum, htop]
  have hasum : f = ∑ x ∈ Finset.range (2 ^ k + 1), Polynomial.C (f.coeff x) * Polynomial.X ^ x := by
    simpa only [← Polynomial.C_mul_X_pow_eq_monomial] using
      Polynomial.as_sum_range' f (2 ^ k + 1) (by rw [hdeg]; exact Nat.lt_succ_self (2 ^ k))
  conv_rhs => rw [hasum, Finset.sum_range_succ, mul_add]
  ring

/-- For every `k : ℕ`, `p_{2^k}(X)` is irreducible in `ℤ[X]`. -/
theorem irreducible_pellPolyP_two_pow (k : ℕ) : Irreducible (pellPolyP (2 ^ k)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using Polynomial.irreducible_X
  · set f := pellPolyP (2 ^ k)
    have hfprim : f.IsPrimitive := pellPolyP_two_pow_isPrimitive hk
    rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hfprim]
    set φ : ℤ →+* ℚ := Int.castRingHom ℚ
    have hqirr : Irreducible ((eisensteinRescaledP k).map φ) :=
      (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
        (eisensteinRescaledP_monic k).isPrimitive).mp (eisensteinRescaledP_irreducible hk)
    have hcomp : ((eisensteinRescaledP k).map φ).comp (2 * Polynomial.X) = 2 * (f.map φ) := by
      have h := congrArg (Polynomial.map φ) (eisensteinRescaledP_comp_two_mul_X hk)
      simpa [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_X]
        using h
    have hqeq : (eisensteinRescaledP k).map φ =
        2 * (f.map φ).comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X) := by
      have h := congrArg (fun p : Polynomial ℚ ↦
        p.comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X)) hcomp
      have hsub : (2 * Polynomial.X : Polynomial ℚ).comp
          (Polynomial.C (1 / 2 : ℚ) * Polynomial.X) = Polynomial.X := by
        rw [Polynomial.mul_comp, Polynomial.ofNat_comp, Polynomial.X_comp, ← mul_assoc,
          ← map_natCast Polynomial.C, ← Polynomial.C_mul]
        norm_num
      rw [Polynomial.comp_assoc, hsub, Polynomial.comp_X, Polynomial.mul_comp,
        Polynomial.ofNat_comp] at h
      exact h
    have hdegf : (f.map φ).natDegree = 2 ^ k := by
      rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int φ), natDegree_pellPolyP]
    refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · exact pow_ne_zero k two_ne_zero (hdegf ▸ Polynomial.natDegree_eq_zero_of_isUnit hu)
    · have hab' : (eisensteinRescaledP k).map φ =
          (2 * a.comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X)) *
            b.comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X) := by
        rw [hqeq, hab, Polynomial.mul_comp, mul_assoc]
      have hu2 : IsUnit (2 : Polynomial ℚ) := by
        rw [← Polynomial.C_ofNat]
        exact Polynomial.isUnit_C.mpr (by norm_num)
      have hsub2 : (Polynomial.C (1 / 2 : ℚ) * Polynomial.X).comp (2 * Polynomial.X) =
          Polynomial.X := by
        rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc,
          ← Polynomial.C_ofNat, ← Polynomial.C_mul]
        norm_num
      rcases hqirr.isUnit_or_isUnit hab' with ha | hb
      · left
        have ha' : IsUnit (a.comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X)) :=
          (hu2.mul_left_iff).mp ha
        have ha'' := ha'.map (Polynomial.compRingHom (2 * Polynomial.X))
        change (a.comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X)).comp (2 * Polynomial.X) ∈
          IsUnit.submonoid _ at ha''
        rw [Polynomial.comp_assoc, hsub2, Polynomial.comp_X] at ha''
        exact ha''
      · right
        have hb'' := hb.map (Polynomial.compRingHom (2 * Polynomial.X))
        change (b.comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X)).comp (2 * Polynomial.X) ∈
          IsUnit.submonoid _ at hb''
        rw [Polynomial.comp_assoc, hsub2, Polynomial.comp_X] at hb''
        exact hb''

private theorem exists_two_pow_mul_odd {n : ℕ} (hn : 1 ≤ n) :
    ∃ k m : ℕ, Odd m ∧ n = 2 ^ k * m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hn_odd
    · have hm : 1 ≤ m := by omega
      obtain ⟨k, q, hq, rfl⟩ := ih m (by omega) hm
      exact ⟨k + 1, q, hq, by ring⟩
    · exact ⟨0, n, hn_odd, by ring⟩

/-- For any `n : ℕ`, `p_n(X)` is irreducible in `ℤ[X]` if and only if `n = 2 ^ k` for some
`k : ℕ`. -/
theorem irreducible_pellPolyP_iff (n : ℕ) :
    Irreducible (pellPolyP n) ↔ ∃ k : ℕ, n = 2 ^ k := by
  refine ⟨fun hirr ↦ ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact False.elim (hirr.not_isUnit (by simp))
    · obtain ⟨k, m, hm_odd, rfl⟩ := exists_two_pow_mul_odd hn
      by_cases hm1 : m = 1
      · exact ⟨k, by rw [hm1, mul_one]⟩
      · exfalso
        have hm3 : 3 ≤ m := by
          obtain ⟨t, rfl⟩ := hm_odd
          omega
        obtain ⟨g, hg⟩ := X_dvd_pellPolyP_of_odd hm_odd
        have hfac : pellPolyP (2 ^ k * m) = pellPolyP (2 ^ k) * g.comp (pellPolyP (2 ^ k)) := by
          rw [pellPolyP_mul, hg, Polynomial.mul_comp, Polynomial.X_comp]
        have hdeg_p : (pellPolyP (2 ^ k)).natDegree = 2 ^ k := natDegree_pellPolyP (2 ^ k)
        have hdeg_m : (pellPolyP m).natDegree = m := natDegree_pellPolyP m
        have hgne : g ≠ 0 := by
          rintro rfl
          rw [mul_zero] at hg
          exact pellPolyP_ne_zero m hg
        have hdeg_g : g.natDegree = m - 1 := by
          rw [hg, Polynomial.natDegree_X_mul hgne] at hdeg_m
          omega
        have hdeg_comp : (g.comp (pellPolyP (2 ^ k))).natDegree = (m - 1) * 2 ^ k := by
          rw [Polynomial.natDegree_comp, hdeg_g, hdeg_p]
        have h2k_pos : 0 < 2 ^ k := Nat.one_le_two_pow
        rcases hirr.isUnit_or_isUnit hfac with hu1 | hu2
        · have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu1
          omega
        · have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu2
          rw [hdeg_comp] at hd0
          have hm1' : m - 1 = 0 := (mul_eq_zero.mp hd0).resolve_right h2k_pos.ne'
          omega
  · rintro ⟨k, rfl⟩
    exact irreducible_pellPolyP_two_pow k

/-- For `n ≥ 2`, `p_n(X)` is irreducible in `ℤ[X]` if and only if `n = 2 ^ k` for some
`k ≥ 1`. -/
theorem irreducible_pellPolyP_iff_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Irreducible (pellPolyP n) ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k := by
  rw [irreducible_pellPolyP_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_, hk⟩, fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  by_contra! hlt
  have hk0 : k = 0 := by omega
  subst hk0
  omega

/-- Irreducibility of `p_1(X) = X` (`n = 2 ^ 0`) in `ℤ[X]`, while no `k ≥ 1` satisfies
`1 = 2 ^ k`. -/
theorem pellPolyP_one_irreducible :
    Irreducible (pellPolyP 1) ∧ ¬ ∃ k : ℕ, 1 ≤ k ∧ (1 : ℕ) = 2 ^ k := by
  refine ⟨by simpa using Polynomial.irreducible_X, ?_⟩
  rintro ⟨k, hk, hpow⟩
  have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
  omega

/-- Irreducibility of `p_4(X)` in `ℤ[X]` (`4 = 2 ^ 2`). -/
theorem pellPolyP_four_irreducible : Irreducible (pellPolyP 4) :=
  irreducible_pellPolyP_two_pow 2

/-- Reducibility of `p_6(X)` in `ℤ[X]` (`6` is not a power of `2`). -/
theorem pellPolyP_six_not_irreducible : ¬ Irreducible (pellPolyP 6) := by
  rw [irreducible_pellPolyP_iff]
  rintro ⟨k, hk⟩
  have hle : k ≤ 2 := by
    by_contra! hgt
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hgt
    omega
  interval_cases k <;> omega

end Papers.arxiv_2211_04315
