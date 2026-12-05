/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Murakami, Yohei Tachiya, "Linear
   independence of certain numbers in the base-$b$ number system", arXiv:2205.15601,
   https://arxiv.org/abs/2205.15601. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.NumberTheory.Padics.CasselsEmbedding
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import TauCeti.Algebra.Polynomial.Identities

/-!
# Schur Congruence Lifting and Isolated Prime Powers in Arithmetic Progressions

This module formalizes the prime-modulus Hensel lifting lemma and simultaneous congruence
construction used in the proof of linear independence for prime-progression lacunary series:

* **Schur congruence modulo $p^2$**: for integers $k \ge 2$, $u \ge 1$, and $v \neq 0$, there
  exist arbitrarily large primes $p$ (hence infinitely many) such that $u X^k + v \equiv p
  \pmod{p^2}$ admits an integer solution.
* **CRT and Dirichlet lifting**: given an arithmetic progression $h \pmod{d}$ with $\gcd(h, d) = 1$,
  a target exponent $(i_0, j_0)$, a finite set of exponent pairs $A$, any window width $N \ge 2$,
  and any lower bound $M$, there exists a prime $q > M$ with $q \equiv h \pmod{d}$ such that every
  shifted exponent $i_0 q^{j_0} \pm u$ ($1 \le u < N$) avoids all values $i k^j$ with
  $(i, j) \in A$, and moreover any equality $i_0 q^{j_0} = i k^j$ with $(i, j) \in A$ forces
  $i \mid i_0$ and $j \mid j_0$.

## Main declarations

* `Papers.arxiv_2205_15601.exists_prime_gt_and_exists_modEq_sq`: arbitrarily large prime
  solutions to `u * x ^ k + v ≡ p [ZMOD p ^ 2]`.
* `Papers.arxiv_2205_15601.infinite_setOf_prime_exists_modEq_sq`: infinitude of primes `p` for
  which `u * x ^ k + v ≡ p [ZMOD p ^ 2]` has an integer solution.
* `Papers.arxiv_2205_15601.exists_prime_in_ap_isolated_power`: simultaneous CRT and Dirichlet
  prime existence in `h mod d` isolating `i₀ * q ^ j₀` across a window of radius `N - 1` and
  forcing divisor constraints `i ∣ i₀` and `j ∣ j₀` on exact coincidences.
-/

public section

namespace Papers.arxiv_2205_15601

open Polynomial

/-- For integers `k ≥ 2`, `u ≥ 1`, `v ≠ 0`, and any bound `B`, there exist a prime `p > B` and
an integer `x` such that `u * x ^ k + v ≡ p [ZMOD p ^ 2]`. -/
theorem exists_prime_gt_and_exists_modEq_sq {k : ℕ} (hk : 2 ≤ k) {u v : ℤ} (hu : 1 ≤ u)
    (hv : v ≠ 0) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ x : ℤ, u * x ^ k + v ≡ (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  let g : ℤ[X] := C u * X ^ k + C v
  have hu_ne : u ≠ 0 := by omega
  have hk_ne : k ≠ 0 := by omega
  have hdeg_mon : (C u * X ^ k : ℤ[X]).natDegree = k := natDegree_C_mul_X_pow k u hu_ne
  have hg_deg : 0 < g.natDegree := by
    have h1 : g.natDegree = k := by
      dsimp [g]
      rw [natDegree_add_C, hdeg_mon]
    omega
  let bound : ℕ := max B (max k (max u.natAbs v.natAbs))
  obtain ⟨p, hp, hlt, x₀, hp_dvd_g⟩ := Padic.exists_prime_gt_and_dvd_eval g hg_deg bound
  have hBp : B < p := lt_of_le_of_lt (le_max_left _ _) hlt
  have hkp : k < p := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlt
  have hup : u.natAbs < p :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hlt
  have hvp : v.natAbs < p :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hlt
  have hg_eval : ∀ z : ℤ, g.eval z = u * z ^ k + v := fun z ↦ by
    simp [g]
  have hp_dvd_eval : (p : ℤ) ∣ u * x₀ ^ k + v := by simpa [hg_eval] using hp_dvd_g
  have hp_ndvd_x₀ : ¬ (p : ℤ) ∣ x₀ := by
    intro hx₀
    have hp_dvd_mon : (p : ℤ) ∣ u * x₀ ^ k :=
      (hx₀.trans (dvd_pow_self x₀ hk_ne)).mul_left u
    have hp_dvd_v : (p : ℤ) ∣ v := by
      have hsub := dvd_sub hp_dvd_eval hp_dvd_mon
      simpa using hsub
    have hp_dvd_vnat : p ∣ v.natAbs := Int.natCast_dvd.mp hp_dvd_v
    have hv_pos : 0 < v.natAbs := Int.natAbs_pos.mpr hv
    exact (Nat.le_of_dvd hv_pos hp_dvd_vnat).not_gt hvp
  have hg_deriv : g.derivative.eval x₀ = u * (k : ℤ) * x₀ ^ (k - 1) := by
    simp [g, derivative_X_pow]
    ring
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hp_ndvd_u : ¬ p ∣ u.natAbs := Nat.not_dvd_of_pos_of_lt (by omega) hup
  have hp_ndvd_k : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) hkp
  have hderiv_zmod : ((g.derivative.eval x₀ : ℤ) : ZMod p) ≠ 0 := by
    rw [hg_deriv]
    push_cast
    have hu_z : (u : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      intro hdvd
      exact hp_ndvd_u (Int.natCast_dvd.mp hdvd)
    have hk_z : (k : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact hp_ndvd_k
    have hx_z : (x₀ : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hp_ndvd_x₀
    exact mul_ne_zero (mul_ne_zero hu_z hk_z) (pow_ne_zero _ hx_z)
  let q₀ : ℤ := g.eval x₀ / (p : ℤ)
  have hq₀ : (p : ℤ) * q₀ = g.eval x₀ := Int.mul_ediv_cancel' hp_dvd_g
  let y_mod : ZMod p := ((1 - q₀ : ℤ) : ZMod p) * (((g.derivative.eval x₀ : ℤ) : ZMod p))⁻¹
  obtain ⟨y, hy_mod⟩ := ZMod.intCast_surjective y_mod
  have hy_cong_zmod : ((g.derivative.eval x₀ * y + q₀ - 1 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hy_mod]
    simp only [y_mod]
    rw [mul_left_comm, mul_inv_cancel₀ hderiv_zmod, mul_one]
    push_cast
    ring
  have hp_dvd_lin : (p : ℤ) ∣ g.derivative.eval x₀ * y + q₀ - 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hy_cong_zmod
  let x : ℤ := x₀ + (p : ℤ) * y
  have htaylor : (p : ℤ) * (p : ℤ) ∣
      g.eval x - g.eval x₀ - g.derivative.eval x₀ * (x - x₀) := by
    refine g.mul_dvd_eval_sub_eval_sub_mul (d := (p : ℤ)) (e := (p : ℤ)) (t := x₀)
      (by simp) dvd_rfl ?_
    exact ⟨y, by dsimp [x]; ring⟩
  have hlin_sq : (p : ℤ) * (p : ℤ) ∣
      g.eval x₀ + g.derivative.eval x₀ * (x - x₀) - (p : ℤ) := by
    have hEq : g.eval x₀ + g.derivative.eval x₀ * (x - x₀) - (p : ℤ) =
        (p : ℤ) * (g.derivative.eval x₀ * y + q₀ - 1) := by
      have hxx : x - x₀ = (p : ℤ) * y := by dsimp [x]; ring
      rw [hxx, ← hq₀]
      ring
    rw [hEq]
    exact mul_dvd_mul_left (p : ℤ) hp_dvd_lin
  have hdvd_sq : (p : ℤ) ^ 2 ∣ (p : ℤ) - g.eval x := by
    have hsum := dvd_add htaylor hlin_sq
    have hsub : g.eval x - g.eval x₀ - g.derivative.eval x₀ * (x - x₀) +
        (g.eval x₀ + g.derivative.eval x₀ * (x - x₀) - (p : ℤ)) = g.eval x - (p : ℤ) := by
      ring
    rw [hsub, ← sq] at hsum
    exact dvd_neg.mp (by simpa [neg_sub] using hsum)
  refine ⟨p, hp, hBp, x, ?_⟩
  rw [← hg_eval x]
  exact Int.modEq_iff_dvd.mpr hdvd_sq

/-- **Schur-type congruence infinitude**: for `k ≥ 2`, `u ≥ 1`, and `v ≠ 0`, there exist infinitely
many primes `p` such that `u * x ^ k + v ≡ p [ZMOD p ^ 2]` has an integer solution. -/
theorem infinite_setOf_prime_exists_modEq_sq {k : ℕ} (hk : 2 ≤ k) {u v : ℤ} (hu : 1 ≤ u)
    (hv : v ≠ 0) :
    {p : ℕ | p.Prime ∧ ∃ x : ℤ, u * x ^ k + v ≡ (p : ℤ) [ZMOD (p : ℤ) ^ 2]}.Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  obtain ⟨p, hp, hBp, hx⟩ := exists_prime_gt_and_exists_modEq_sq hk hu hv B
  exact absurd (hB ⟨hp, hx⟩) (not_le_of_gt hBp)

private lemma exists_distinct_primes_schur (B i₀ j₀ N : ℕ) (hi₀ : 1 ≤ i₀) (hj₀ : 2 ≤ j₀)
    (t : Finset ℕ) (ht : ∀ ℓ ∈ t, ℓ ≠ N) :
    ∃ (p : ℕ → ℕ) (x : ℕ → ℕ),
      (∀ ℓ ∈ t, (p ℓ).Prime ∧ B < p ℓ ∧
        ((i₀ : ℤ) * (x ℓ : ℤ) ^ j₀ + ((ℓ : ℤ) - (N : ℤ)) ≡
          (p ℓ : ℤ) [ZMOD (p ℓ : ℤ) ^ 2])) ∧
      Set.InjOn p (t : Set ℕ) := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨fun _ ↦ 2, fun _ ↦ 0, by simp, fun _ h ↦ by simp at h⟩
  | @insert a s has ih =>
    have hs : ∀ ℓ ∈ s, ℓ ≠ N := fun ℓ hℓ ↦ ht ℓ (Finset.mem_insert_of_mem hℓ)
    obtain ⟨p, x, hpx, hinj⟩ := ih hs
    have haN : a ≠ N := ht a (Finset.mem_insert_self a s)
    let B' : ℕ := max B (s.sup p)
    obtain ⟨pa, hpa_prime, hpa_gt, za, hza⟩ := exists_prime_gt_and_exists_modEq_sq hj₀
      (by exact_mod_cast hi₀ : (1 : ℤ) ≤ (i₀ : ℤ))
      (by omega : (a : ℤ) - (N : ℤ) ≠ 0) B'
    have hpa_pos : (0 : ℤ) < (pa : ℤ) ^ 2 := by exact_mod_cast pow_pos hpa_prime.pos 2
    let xa : ℕ := (za % (pa : ℤ) ^ 2).toNat
    have hxa_mod : (xa : ℤ) ≡ za [ZMOD (pa : ℤ) ^ 2] := by
      have hnn : 0 ≤ za % (pa : ℤ) ^ 2 := Int.emod_nonneg _ hpa_pos.ne'
      rw [show (xa : ℤ) = za % (pa : ℤ) ^ 2 from Int.toNat_of_nonneg hnn]
      exact Int.mod_modEq _ _
    have hxa_eq :
        (i₀ : ℤ) * (xa : ℤ) ^ j₀ + ((a : ℤ) - (N : ℤ)) ≡
          (pa : ℤ) [ZMOD (pa : ℤ) ^ 2] :=
      ((Int.ModEq.refl (i₀ : ℤ)).mul (hxa_mod.pow j₀) |>.add_right _).trans hza
    let p' : ℕ → ℕ := Function.update p a pa
    let x' : ℕ → ℕ := Function.update x a xa
    refine ⟨p', x', ?_, ?_⟩
    · intro ℓ hℓ
      rcases Finset.mem_insert.mp hℓ with rfl | hℓs
      · refine ⟨?_, ?_, ?_⟩
        · simpa [p'] using hpa_prime
        · simpa [p'] using lt_of_le_of_lt (le_max_left _ _) hpa_gt
        · simpa [p', x'] using hxa_eq
      · have hne : ℓ ≠ a := fun h ↦ has (h ▸ hℓs)
        simpa [p', x', Function.update_of_ne hne] using hpx ℓ hℓs
    · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hp_eq
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hℓ₁) with heq₁ | hℓ₁s <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hℓ₂) with heq₂ | hℓ₂s
      · exact heq₁.trans heq₂.symm
      · have hne : ℓ₂ ≠ a := fun h ↦ has (h ▸ hℓ₂s)
        have hlt : p ℓ₂ < pa :=
          lt_of_le_of_lt ((Finset.le_sup hℓ₂s).trans (le_max_right _ _)) hpa_gt
        have h1 : pa = p ℓ₂ := by simpa [p', heq₁, Function.update_of_ne hne] using hp_eq
        omega
      · have hne : ℓ₁ ≠ a := fun h ↦ has (h ▸ hℓ₁s)
        have hlt : p ℓ₁ < pa :=
          lt_of_le_of_lt ((Finset.le_sup hℓ₁s).trans (le_max_right _ _)) hpa_gt
        have h1 : p ℓ₁ = pa := by simpa [p', heq₂, Function.update_of_ne hne] using hp_eq
        omega
      · have hne₁ : ℓ₁ ≠ a := fun h ↦ has (h ▸ hℓ₁s)
        have hne₂ : ℓ₂ ≠ a := fun h ↦ has (h ▸ hℓ₂s)
        have hp_eq' : p ℓ₁ = p ℓ₂ := by
          simpa [p', Function.update_of_ne hne₁, Function.update_of_ne hne₂] using hp_eq
        exact hinj hℓ₁s hℓ₂s hp_eq'

/-- **CRT and Dirichlet isolated prime power**: given `1 ≤ d`, `Nat.Coprime h d`, `1 ≤ i₀`,
`2 ≤ j₀`, `2 ≤ N`, a finite exponent set `A` with second coordinates `≥ 2`, and any lower bound
`M`, there exists a prime `q > M` with `q ≡ h [MOD d]` such that:
1. `N < i₀ * q ^ j₀` and every shifted exponent `i₀ * q ^ j₀ ± u` (`1 ≤ u < N`) avoids all values
   `i * k ^ j` with `(i, j) ∈ A`;
2. if `1 ≤ i`, `(i, j) ∈ A`, and `i₀ * q ^ j₀ = i * k ^ j`, then `i ∣ i₀` and `j ∣ j₀`. -/
theorem exists_prime_in_ap_isolated_power {d h i₀ j₀ N : ℕ} (hd : 1 ≤ d)
    (hcop : Nat.Coprime h d) (hi₀ : 1 ≤ i₀) (hj₀ : 2 ≤ j₀) (hN : 2 ≤ N)
    (A : Finset (ℕ × ℕ)) (hA₂ : ∀ r ∈ A, 2 ≤ r.2) (M : ℕ) :
    ∃ q : ℕ, q.Prime ∧ M < q ∧ q ≡ h [MOD d] ∧
      (∀ u ∈ Finset.Ico 1 N, u < i₀ * q ^ j₀ ∧
        ∀ r ∈ A, ∀ k : ℕ, r.1 * k ^ r.2 ≠ i₀ * q ^ j₀ - u ∧ r.1 * k ^ r.2 ≠ i₀ * q ^ j₀ + u) ∧
      (∀ r ∈ A, 1 ≤ r.1 → ∀ k : ℕ, i₀ * q ^ j₀ = r.1 * k ^ r.2 → r.1 ∣ i₀ ∧ r.2 ∣ j₀) := by
  let T : Finset ℕ := (Finset.Icc 1 (2 * N - 1)).erase N
  have hT_ne : ∀ ℓ ∈ T, ℓ ≠ N := fun ℓ hℓ ↦ (Finset.mem_erase.mp hℓ).1
  let B : ℕ := max d (max N (A.sup Prod.fst))
  obtain ⟨p, x, hpx, hinj⟩ := exists_distinct_primes_schur B i₀ j₀ N hi₀ hj₀ T hT_ne
  let mods : Option T → ℕ
    | none => d
    | some ℓ => p ℓ.1 ^ 2
  let rems : Option T → ℕ
    | none => h
    | some ℓ => x ℓ.1
  have hmods_ne : ∀ idx ∈ (Finset.univ : Finset (Option T)), mods idx ≠ 0 := by
    intro idx _
    cases idx with
    | none => dsimp [mods]; omega
    | some ℓ =>
      dsimp [mods]
      exact pow_ne_zero 2 (hpx ℓ.1 ℓ.2).1.ne_zero
  have hcop_mods : Set.Pairwise (Finset.univ : Finset (Option T))
      fun i j ↦ Nat.Coprime (mods i) (mods j) := by
    intro idx₁ _ idx₂ _ hne
    cases idx₁ with
    | none =>
      cases idx₂ with
      | none => exact (hne rfl).elim
      | some ℓ₂ =>
        have hp₂ := (hpx ℓ₂.1 ℓ₂.2).1
        have hgt : d < p ℓ₂.1 := lt_of_le_of_lt (le_max_left _ _) (hpx ℓ₂.1 ℓ₂.2).2.1
        have hndvd : ¬ p ℓ₂.1 ∣ d := Nat.not_dvd_of_pos_of_lt hd hgt
        exact (hp₂.coprime_iff_not_dvd.mpr hndvd).symm.pow_right 2
    | some ℓ₁ =>
      cases idx₂ with
      | none =>
        have hp₁ := (hpx ℓ₁.1 ℓ₁.2).1
        have hgt : d < p ℓ₁.1 := lt_of_le_of_lt (le_max_left _ _) (hpx ℓ₁.1 ℓ₁.2).2.1
        have hndvd : ¬ p ℓ₁.1 ∣ d := Nat.not_dvd_of_pos_of_lt hd hgt
        exact (hp₁.coprime_iff_not_dvd.mpr hndvd).pow_left 2
      | some ℓ₂ =>
        have hp₁ := (hpx ℓ₁.1 ℓ₁.2).1
        have hp₂ := (hpx ℓ₂.1 ℓ₂.2).1
        have hval_ne : ℓ₁.1 ≠ ℓ₂.1 := fun hEq ↦ hne (congrArg some (Subtype.ext hEq))
        have hp_ne : p ℓ₁.1 ≠ p ℓ₂.1 := fun hEq ↦ hval_ne (hinj ℓ₁.2 ℓ₂.2 hEq)
        exact ((Nat.coprime_primes hp₁ hp₂).mpr hp_ne).pow 2 2
  obtain ⟨x₀, hx₀⟩ := Nat.chineseRemainderOfFinset rems mods Finset.univ hmods_ne hcop_mods
  have hx₀_d : x₀ ≡ h [MOD d] := hx₀ none (Finset.mem_univ _)
  have hx₀_p : ∀ ℓ ∈ T, x₀ ≡ x ℓ [MOD p ℓ ^ 2] := fun ℓ hℓ ↦
    hx₀ (some ⟨ℓ, hℓ⟩) (Finset.mem_univ _)
  let α : ℕ := ∏ idx ∈ (Finset.univ : Finset (Option T)), mods idx
  have hα_pos : 0 < α := Finset.prod_pos fun idx hidx ↦ Nat.pos_of_ne_zero (hmods_ne idx hidx)
  have hcop_x₀_mods : ∀ idx ∈ (Finset.univ : Finset (Option T)), Nat.Coprime x₀ (mods idx) := by
    intro idx _
    cases idx with
    | none =>
      dsimp [mods]
      refine Nat.coprime_of_dvd fun k hk hkx hkd ↦ hk.not_dvd_one ?_
      have hkh : k ∣ h := (hx₀_d.dvd_iff hkd).mp hkx
      simpa [hcop] using Nat.dvd_gcd hkh hkd
    | some ℓ =>
      have hℓ := ℓ.2
      have hp_prime := (hpx ℓ.1 hℓ).1
      have hp_gt := (hpx ℓ.1 hℓ).2.1
      have hp_cong := (hpx ℓ.1 hℓ).2.2
      have hndvd : ¬ p ℓ.1 ∣ x₀ := by
        intro hdvd_x₀
        have hdvd_xℓ : p ℓ.1 ∣ x ℓ.1 := by
          have hdvd_sq : p ℓ.1 ∣ p ℓ.1 ^ 2 := dvd_pow_self _ (by norm_num)
          exact (hx₀_p ℓ.1 hℓ).dvd_iff hdvd_sq |>.mp hdvd_x₀
        have hp_dvd_cong : (p ℓ.1 : ℤ) ∣
            (i₀ : ℤ) * (x ℓ.1 : ℤ) ^ j₀ + ((ℓ.1 : ℤ) - (N : ℤ)) - (p ℓ.1 : ℤ) :=
          dvd_trans (dvd_pow_self _ (by norm_num)) (Int.modEq_iff_dvd.mp hp_cong.symm)
        have hp_dvd_lhs : (p ℓ.1 : ℤ) ∣
            (i₀ : ℤ) * (x ℓ.1 : ℤ) ^ j₀ + ((ℓ.1 : ℤ) - (N : ℤ)) := by
          simpa using dvd_add hp_dvd_cong (dvd_rfl : (p ℓ.1 : ℤ) ∣ (p ℓ.1 : ℤ))
        have hp_dvd_mon : (p ℓ.1 : ℤ) ∣ (i₀ : ℤ) * (x ℓ.1 : ℤ) ^ j₀ :=
          dvd_mul_of_dvd_right
            ((Int.natCast_dvd_natCast.mpr hdvd_xℓ).trans (dvd_pow_self _ (by omega))) _
        have hp_dvd_diff : (p ℓ.1 : ℤ) ∣ (ℓ.1 : ℤ) - (N : ℤ) := by
          simpa using Int.dvd_sub hp_dvd_lhs hp_dvd_mon
        have hp_dvd_abs : p ℓ.1 ∣ ((ℓ.1 : ℤ) - (N : ℤ)).natAbs :=
          Int.natCast_dvd.mp hp_dvd_diff
        have hIcc := Finset.mem_Icc.mp (Finset.mem_erase.mp hℓ).2
        have hneN : ℓ.1 ≠ N := (Finset.mem_erase.mp hℓ).1
        have habs_pos : 0 < ((ℓ.1 : ℤ) - (N : ℤ)).natAbs := by omega
        have habs_ltN : ((ℓ.1 : ℤ) - (N : ℤ)).natAbs < N := by omega
        have hN_ltp : N < p ℓ.1 := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hp_gt
        exact (Nat.le_of_dvd habs_pos hp_dvd_abs).not_gt (habs_ltN.trans hN_ltp)
      exact (hp_prime.coprime_iff_not_dvd.mpr hndvd).symm.pow_right 2
  have hcop_x₀_α : Nat.Coprime x₀ α := Nat.Coprime.prod_right hcop_x₀_mods
  let thr : ℕ := max M (max N (max i₀ (A.sup Prod.fst)))
  obtain ⟨q, hq_gt, hq_prime, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq thr hα_pos.ne' hcop_x₀_α
  have hMq : M < q := lt_of_le_of_lt (le_max_left _ _) hq_gt
  have hNq : N < q := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hq_gt
  have hi₀q : i₀ < q :=
    lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hq_gt
  have hAq : A.sup Prod.fst < q :=
    lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hq_gt
  have hqd : q ≡ h [MOD d] := by
    have hd_dvd : d ∣ α := Finset.dvd_prod_of_mem mods (Finset.mem_univ none)
    exact (hq_mod.of_dvd hd_dvd).trans hx₀_d
  have hq_exp_lt : N < i₀ * q ^ j₀ := by
    have hq_ge : N ≤ q := hNq.le
    have hpow2 : N ^ 2 ≤ q ^ j₀ :=
      calc N ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge 2
        _ ≤ q ^ j₀ := Nat.pow_le_pow_right hq_prime.pos hj₀
    have hN_lt_sq : N < N ^ 2 := by nlinarith
    exact lt_of_lt_of_le (hN_lt_sq.trans_le hpow2) (Nat.le_mul_of_pos_left _ hi₀)
  have hshift_avoid : ∀ ℓ ∈ T, (i₀ : ℤ) * (q : ℤ) ^ j₀ + ((ℓ : ℤ) - (N : ℤ)) ≡
      (p ℓ : ℤ) [ZMOD (p ℓ : ℤ) ^ 2] ∧
      ∀ r ∈ A, ∀ k : ℕ, (r.1 : ℤ) * (k : ℤ) ^ r.2 ≠
        (i₀ : ℤ) * (q : ℤ) ^ j₀ + ((ℓ : ℤ) - (N : ℤ)) := by
    intro ℓ hℓ
    have hp_dvd_α : p ℓ ^ 2 ∣ α :=
      Finset.dvd_prod_of_mem mods (Finset.mem_univ (some ⟨ℓ, hℓ⟩))
    have hqp : q ≡ x ℓ [MOD p ℓ ^ 2] := (hq_mod.of_dvd hp_dvd_α).trans (hx₀_p ℓ hℓ)
    have hqpZ : (q : ℤ) ≡ (x ℓ : ℤ) [ZMOD (p ℓ : ℤ) ^ 2] := by
      exact_mod_cast hqp
    have hcong : (i₀ : ℤ) * (q : ℤ) ^ j₀ + ((ℓ : ℤ) - (N : ℤ)) ≡
        (p ℓ : ℤ) [ZMOD (p ℓ : ℤ) ^ 2] :=
      (((Int.ModEq.refl (i₀ : ℤ)).mul (hqpZ.pow j₀)).add_right _).trans (hpx ℓ hℓ).2.2
    refine ⟨hcong, fun r hr k hEq ↦ ?_⟩
    have hp_prime := (hpx ℓ hℓ).1
    have hp_gt := (hpx ℓ hℓ).2.1
    have hp_sq_dvd : (p ℓ : ℤ) ∣ (p ℓ : ℤ) ^ 2 := dvd_pow_self _ (by norm_num)
    have hp_dvd_rhs : (p ℓ : ℤ) ∣ (i₀ : ℤ) * (q : ℤ) ^ j₀ + ((ℓ : ℤ) - (N : ℤ)) := by
      have h1 : (p ℓ : ℤ) ^ 2 ∣ (p ℓ : ℤ) -
          ((i₀ : ℤ) * (q : ℤ) ^ j₀ + ((ℓ : ℤ) - (N : ℤ))) := Int.modEq_iff_dvd.mp hcong
      have hd1 : (p ℓ : ℤ) ∣ (p ℓ : ℤ) - ((i₀ : ℤ) * (q : ℤ) ^ j₀ + ((ℓ : ℤ) - (N : ℤ))) :=
        hp_sq_dvd.trans h1
      have hd2 := Int.dvd_sub (dvd_rfl : (p ℓ : ℤ) ∣ (p ℓ : ℤ)) hd1
      simpa [sub_sub_cancel] using hd2
    have hp_ndvd_rhs_sq : ¬ (p ℓ : ℤ) ^ 2 ∣ (i₀ : ℤ) * (q : ℤ) ^ j₀ + ((ℓ : ℤ) - (N : ℤ)) := by
      intro hdvd_sq
      have h1 : (p ℓ : ℤ) ^ 2 ∣ (p ℓ : ℤ) -
          ((i₀ : ℤ) * (q : ℤ) ^ j₀ + ((ℓ : ℤ) - (N : ℤ))) := Int.modEq_iff_dvd.mp hcong
      have hdvd_p : (p ℓ : ℤ) ^ 2 ∣ (p ℓ : ℤ) := by
        simpa using dvd_add h1 hdvd_sq
      have hdvd_nat : p ℓ ^ 2 ∣ p ℓ := Int.natCast_dvd_natCast.mp hdvd_p
      have hle : p ℓ ^ 2 ≤ p ℓ := Nat.le_of_dvd hp_prime.pos hdvd_nat
      nlinarith [hp_prime.two_le]
    rw [← hEq] at hp_dvd_rhs hp_ndvd_rhs_sq
    rcases eq_or_ne r.1 0 with hr0 | hr_pos
    · rw [hr0, Nat.cast_zero, zero_mul] at hEq
      have hIcc := Finset.mem_Icc.mp (Finset.mem_erase.mp hℓ).2
      have hpos : (0 : ℤ) < (i₀ : ℤ) * (q : ℤ) ^ j₀ + ((ℓ : ℤ) - (N : ℤ)) := by
        have hlt : (N : ℤ) < (i₀ : ℤ) * (q : ℤ) ^ j₀ := by exact_mod_cast hq_exp_lt
        omega
      omega
    · have hr1 : 1 ≤ r.1 := Nat.pos_of_ne_zero hr_pos
      have hrp : r.1 < p ℓ := lt_of_le_of_lt
        (((Finset.le_sup hr).trans (le_max_right _ _)).trans (le_max_right _ _)) hp_gt
      have hp_ndvd_r1 : ¬ p ℓ ∣ r.1 := Nat.not_dvd_of_pos_of_lt hr1 hrp
      have hp_dvd_pow : p ℓ ∣ r.1 * k ^ r.2 := Int.natCast_dvd_natCast.mp hp_dvd_rhs
      have hp_dvd_kpow : p ℓ ∣ k ^ r.2 := (hp_prime.dvd_mul.mp hp_dvd_pow).resolve_left hp_ndvd_r1
      have hp_dvd_k : p ℓ ∣ k := hp_prime.dvd_of_dvd_pow hp_dvd_kpow
      have hp_sq_kpow : p ℓ ^ 2 ∣ k ^ r.2 :=
        (pow_dvd_pow_of_dvd hp_dvd_k 2).trans (Nat.pow_dvd_pow k (hA₂ r hr))
      have hp_sq_lhs : (p ℓ : ℤ) ^ 2 ∣ (r.1 : ℤ) * (k : ℤ) ^ r.2 := by
        exact_mod_cast dvd_mul_of_dvd_right hp_sq_kpow r.1
      exact hp_ndvd_rhs_sq hp_sq_lhs
  refine ⟨q, hq_prime, hMq, hqd, fun u hu ↦ ?_, fun r hr hr1 k hEq ↦ ?_⟩
  · have hu_mem := Finset.mem_Ico.mp hu
    have hu_lt : u < i₀ * q ^ j₀ := lt_of_lt_of_le hu_mem.2 hq_exp_lt.le
    have hℓ₁ : N - u ∈ T := Finset.mem_erase.mpr
      ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hℓ₂ : N + u ∈ T := Finset.mem_erase.mpr
      ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    refine ⟨hu_lt, fun r hr k ↦ ⟨?_, ?_⟩⟩
    · intro hEq
      apply (hshift_avoid (N - u) hℓ₁).2 r hr k
      zify [hu_lt.le, hu_mem.2.le] at hEq ⊢
      linarith
    · intro hEq
      apply (hshift_avoid (N + u) hℓ₂).2 r hr k
      zify at hEq ⊢
      linarith
  · have hr2_ne : r.2 ≠ 0 := by have := hA₂ r hr; omega
    have hk_ne : k ≠ 0 := by
      intro hk0
      rw [hk0, zero_pow hr2_ne, mul_zero] at hEq
      have hpos : 0 < i₀ * q ^ j₀ := Nat.mul_pos hi₀ (pow_pos hq_prime.pos j₀)
      omega
    have hndvd_i₀ : ¬ q ∣ i₀ := Nat.not_dvd_of_pos_of_lt hi₀ hi₀q
    have hndvd_r1 : ¬ q ∣ r.1 := Nat.not_dvd_of_pos_of_lt hr1
      (lt_of_le_of_lt (Finset.le_sup hr) hAq)
    have hfac_eq := congrArg (fun m : ℕ ↦ m.factorization q) hEq
    rw [Nat.factorization_mul (by omega : i₀ ≠ 0) (pow_ne_zero j₀ hq_prime.ne_zero),
      Nat.factorization_mul (by omega : r.1 ≠ 0) (pow_ne_zero r.2 hk_ne),
      Nat.factorization_pow, Nat.factorization_pow] at hfac_eq
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hndvd_i₀,
      Nat.factorization_eq_zero_of_not_dvd hndvd_r1, zero_add,
      hq_prime.factorization_self, mul_one] at hfac_eq
    set e := k.factorization q
    obtain ⟨c, hc⟩ : q ^ e ∣ k := Nat.ordProj_dvd k q
    have hj_dvd : r.2 ∣ j₀ := ⟨e, hfac_eq⟩
    have hcancel : i₀ * q ^ j₀ = (r.1 * c ^ r.2) * q ^ j₀ := by
      calc i₀ * q ^ j₀ = r.1 * (q ^ e * c) ^ r.2 := by rw [← hc, hEq]
        _ = r.1 * ((q ^ e) ^ r.2 * c ^ r.2) := by rw [mul_pow]
        _ = (r.1 * c ^ r.2) * q ^ (e * r.2) := by rw [← pow_mul]; ring
        _ = (r.1 * c ^ r.2) * q ^ j₀ := by rw [mul_comm e r.2, ← hfac_eq]
    have hi₀_eq : i₀ = r.1 * c ^ r.2 :=
      Nat.mul_right_cancel (pow_pos hq_prime.pos j₀) hcancel
    exact ⟨⟨c ^ r.2, hi₀_eq⟩, hj_dvd⟩

end Papers.arxiv_2205_15601

end
