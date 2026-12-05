module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James A. Sellers, Nicolas Allen Smoot, "On the Divisibility of 7-Elongated Plane Partition
Diamonds by Powers of 8", arXiv:2207.06712 (v1), https://arxiv.org/abs/2207.06712. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_06712.InitialRelations

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The $2$-Adic Valuation Lemma for $U(x^n)$

Defines the lower-bound exponent function $\pi(n, r)$ from Section 3 of `arXiv:2207.06712v1`
and proves Lemma 3.1 (`mainlemmag`): for every $n \ge 1$, $U(x^n)$ is a polynomial in $x$
supported on $\lceil (n+1)/4 \rceil \le r \le 20 + 4n$ whose $x^r$-coefficient is divisible
by $2^{\pi(n, r)}$.

## Main declarations

- `Papers.arxiv_2207_06712.piExp`: $2$-adic valuation lower bound $\pi(n, r)$.
- `Papers.arxiv_2207_06712.piExp_le_add_phiExp`: transition inequality
  $\pi(n + j - 4, r - k) + \phi(j, k) \ge \pi(n, r)$.
- `Papers.arxiv_2207_06712.UOp_xSeries_pow_induc`: full-range ($n \ge 0$) polynomial
  representation with $2^{\pi(n, r)}$ divisibility.
- `mainlemmag`, `mainlemmag_array`: Lemma 3.1 in per-$n$ polynomial witness and global
  discrete-array forms.

## Source correspondence

- `main.tex` (arXiv:2207.06712v1):
  - Section 3 (`\label{mainlemmasection}`, Eq. `(3.1)`, Lemma 3.1 `\label{mainlemmag}`,
    Eqs. `\label{uxnform}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_06712

open PowerSeries

/-! ### 1. The $2$-Adic Valuation Lower Bound $\pi(n, r)$ -/

/-- Lower bound $\pi(n, r)$ on the $2$-adic valuation of the coefficient of $x^r$ in $U(x^n)$,
extended to $n = 0$ by the uniform formula $\lfloor (4r - 1)/2 \rfloor$ matching the $n \ge 3$
branch. -/
@[expose] def piExp (n r : ℕ) : ℕ :=
  match n with
  | 1 => (8 * r - 5) / 4 + 3
  | 2 => (8 * r - 5) / 4 + 1
  | _ => (4 * r - n - 1) / 2

/-- Explicit defining formula for `Papers.arxiv_2207_06712.piExp`. -/
theorem piExp_def (n r : ℕ) :
    piExp n r =
      match n with
      | 1 => (8 * r - 5) / 4 + 3
      | 2 => (8 * r - 5) / 4 + 1
      | _ => (4 * r - n - 1) / 2 := rfl

@[simp, grind =]
theorem piExp_zero (r : ℕ) : piExp 0 r = (4 * r - 1) / 2 := rfl

@[simp, grind =]
theorem piExp_one (r : ℕ) : piExp 1 r = (8 * r - 5) / 4 + 3 := rfl

@[simp, grind =]
theorem piExp_two (r : ℕ) : piExp 2 r = (8 * r - 5) / 4 + 1 := rfl

/-- Closed-form branch of `piExp` for $n \ge 3$: $\pi(n, r) = \lfloor (4r - n - 1)/2 \rfloor$. -/
theorem piExp_ge_three {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    piExp n r = (4 * r - n - 1) / 2 := by
  rcases n with _ | _ | _ | m
  · omega
  · omega
  · omega
  · rfl

/-- Transition inequality $\pi(n + j - 4, r - k) + \phi(j, k) \ge \pi(n, r)$ for all
$n \ge 4$, $0 \le j \le 3$, $1 \le k \le 4$, and $r \ge \lceil (n + j - 3)/4 \rceil + k$. -/
theorem piExp_le_add_phiExp {n j k r : ℕ}
    (hn : 4 ≤ n) (hj : j ≤ 3) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hr : (n + j) / 4 + k ≤ r) :
    piExp n r ≤ piExp (n + j - 4) (r - k) + phiExp j k := by
  have hphi : (j = 0 ∧ (k = 1 ∧ phiExp j k = 0 ∨ k = 2 ∧ phiExp j k = 2 ∨
      k = 3 ∧ phiExp j k = 7 ∨ k = 4 ∧ phiExp j k = 8)) ∨
      (1 ≤ j ∧ j ≤ 3 ∧ phiExp j k = 2 * k + j) := by
    rcases eq_or_ne j 0 with rfl | hj0
    · left; refine ⟨rfl, ?_⟩
      interval_cases k <;> simp [phiExp_def]
    · right; refine ⟨by omega, hj, ?_⟩
      rw [phiExp_def]
      simp only [hj0, ↓reduceIte]
      omega
  rw [piExp_ge_three (by omega : 3 ≤ n)]
  by_cases hsmall : n + j < 7
  · rcases hm : n + j - 4 with _ | _ | _ | m'
    · rw [piExp_zero]
      rcases hphi with ⟨rfl, hk⟩ | ⟨_, _, hph⟩
      · rcases hk with ⟨rfl, hph⟩ | ⟨rfl, hph⟩ | ⟨rfl, hph⟩ | ⟨rfl, hph⟩ <;> rw [hph] <;> omega
      · rw [hph]; omega
    · rw [piExp_one]
      rcases hphi with ⟨rfl, hk⟩ | ⟨_, _, hph⟩
      · rcases hk with ⟨rfl, hph⟩ | ⟨rfl, hph⟩ | ⟨rfl, hph⟩ | ⟨rfl, hph⟩ <;> rw [hph] <;> omega
      · rw [hph]; omega
    · rw [piExp_two]
      rcases hphi with ⟨rfl, hk⟩ | ⟨_, _, hph⟩
      · rcases hk with ⟨rfl, hph⟩ | ⟨rfl, hph⟩ | ⟨rfl, hph⟩ | ⟨rfl, hph⟩ <;> rw [hph] <;> omega
      · rw [hph]; omega
    · omega
  · rw [piExp_ge_three (by omega : 3 ≤ n + j - 4)]
    rcases hphi with ⟨rfl, hk⟩ | ⟨_, _, hph⟩
    · rcases hk with ⟨rfl, hph⟩ | ⟨rfl, hph⟩ | ⟨rfl, hph⟩ | ⟨rfl, hph⟩ <;> rw [hph] <;> omega
    · rw [hph]; omega

/-! ### 2. Base Cases ($0 \le n \le 3$) and Strong Induction for Lemma 3.1 -/

private lemma evalIntList_eq_Icc_piExp (n : ℕ) (cs : List ℤ)
    (hlen : cs.length = 20 + 4 * n + 1) (hc0 : cs.getD 0 0 = 0) (hmin : (n + 4) / 4 = 1)
    (hdvd : ∀ r ∈ Finset.Icc 1 (20 + 4 * n), (2 : ℤ) ^ piExp n r ∣ cs.getD r 0) :
    ∃ h : ℕ → ℤ,
      evalIntList cs xSeries =
        ∑ r ∈ Finset.Icc ((n + 4) / 4) (20 + 4 * n),
          (h r * (2 : ℤ) ^ piExp n r) • xSeries ^ r := by
  refine ⟨fun r ↦ cs.getD r 0 / (2 : ℤ) ^ piExp n r, ?_⟩
  rw [hmin, evalIntList_eq_sum, hlen, Finset.sum_range_succ', hc0, zero_smul, add_zero]
  have hico : ∑ i ∈ Finset.range (20 + 4 * n), (cs.getD (i + 1) 0) • xSeries ^ (i + 1) =
      ∑ r ∈ Finset.Icc 1 (20 + 4 * n), (cs.getD r 0) • xSeries ^ r := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [add_comm 1]
  rw [hico]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Int.ediv_mul_cancel (hdvd r hr)]

private lemma UOp_xSeries_pow_base_poly (n : ℕ) (hn : n ≤ 3) :
    ∃ h : ℕ → ℤ,
      UOp (xSeries ^ n) =
        ∑ r ∈ Finset.Icc ((n + 4) / 4) (20 + 4 * n),
          (h r * (2 : ℤ) ^ piExp n r) • xSeries ^ r := by
  have hbase := UOp_xSeries_pow_base
  interval_cases n
  · rw [pow_zero, UOp_one_eq]
    refine evalIntList_eq_Icc_piExp 0 u0Coeffs (by decide) (by decide) (by decide) ?_
    simpa [piExp_zero] using hbase.1
  · rw [pow_one, UOp_xSeries_eq]
    refine evalIntList_eq_Icc_piExp 1 u1Coeffs (by decide) (by decide) (by decide) ?_
    simpa [piExp_one] using hbase.2.1
  · rw [UOp_xSeries_sq_eq]
    refine evalIntList_eq_Icc_piExp 2 u2Coeffs (by decide) (by decide) (by decide) ?_
    simpa [piExp_two] using hbase.2.2.1
  · rw [UOp_xSeries_cube_eq]
    refine evalIntList_eq_Icc_piExp 3 u3Coeffs (by decide) (by decide) (by decide) ?_
    simpa [piExp_ge_three (le_refl 3),
      show ∀ r, (4 * r - 3 - 1) / 2 = (4 * r - 4) / 2 from fun r ↦ by omega] using hbase.2.2.2

/-- Polynomial representation of $U(x^n)$ with $2^{\pi(n, r)}$-divisibility for every
$n \in \mathbb{N}$. -/
theorem UOp_xSeries_pow_induc : ∀ n : ℕ, ∃ h : ℕ → ℤ,
    UOp (xSeries ^ n) =
      ∑ r ∈ Finset.Icc ((n + 4) / 4) (20 + 4 * n),
        (h r * (2 : ℤ) ^ piExp n r) • xSeries ^ r := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn4 : n < 4
    · exact UOp_xSeries_pow_base_poly n (by omega)
    · have hn : 4 ≤ n := by omega
      have hih : ∀ j : Fin 4, ∃ h_j : ℕ → ℤ,
          UOp (xSeries ^ (n + j.1 - 4)) =
            ∑ s ∈ Finset.Icc ((n + j.1) / 4) (20 + 4 * (n + j.1 - 4)),
              (h_j s * (2 : ℤ) ^ piExp (n + j.1 - 4) s) • xSeries ^ s := by
        intro j
        have hlt : n + j.1 - 4 < n := by omega
        simpa [show n + j.1 - 4 + 4 = n + j.1 by omega] using ih (n + j.1 - 4) hlt
      choose h_j hh_j using hih
      have hxpow : xSeries ^ n =
          -∑ j : Fin 4, PowerSeries.expand 4 (NeZero.ne 4) (aSeries j) *
            xSeries ^ (n + j.1 - 4) := by
        have hmod : xSeries ^ 4 =
            -∑ j : Fin 4, PowerSeries.expand 4 (NeZero.ne 4) (aSeries j) *
              xSeries ^ (j : ℕ) := by
          have hm := modX_thm
          calc xSeries ^ 4
              = (xSeries ^ 4 + ∑ j : Fin 4,
                  PowerSeries.expand 4 (NeZero.ne 4) (aSeries j) * xSeries ^ (j : ℕ)) -
                  ∑ j : Fin 4,
                    PowerSeries.expand 4 (NeZero.ne 4) (aSeries j) * xSeries ^ (j : ℕ) := by
                ring
            _ = -∑ j : Fin 4,
                  PowerSeries.expand 4 (NeZero.ne 4) (aSeries j) * xSeries ^ (j : ℕ) := by
                rw [hm, zero_sub]
        calc xSeries ^ n
            = xSeries ^ (n - 4 + 4) := by rw [Nat.sub_add_cancel hn]
          _ = xSeries ^ 4 * xSeries ^ (n - 4) := by rw [pow_add, mul_comm]
          _ = (-∑ j : Fin 4, PowerSeries.expand 4 (NeZero.ne 4) (aSeries j) *
                xSeries ^ (j : ℕ)) * xSeries ^ (n - 4) := by rw [hmod]
          _ = -∑ j : Fin 4, PowerSeries.expand 4 (NeZero.ne 4) (aSeries j) *
                xSeries ^ (n + j.1 - 4) := by
              rw [neg_mul, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [mul_assoc, ← pow_add, show (j : ℕ) + (n - 4) = n + j.1 - 4 by omega]
      have hU_eq : UOp (xSeries ^ n) =
          -∑ j : Fin 4, aSeries j * UOp (xSeries ^ (n + j.1 - 4)) := by
        rw [hxpow, map_neg, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [UOp_def, show ASeries * (PowerSeries.expand 4 (NeZero.ne 4) (aSeries j) *
            xSeries ^ (n + j.1 - 4)) =
          PowerSeries.expand 4 (NeZero.ne 4) (aSeries j) *
            (ASeries * xSeries ^ (n + j.1 - 4)) by ring,
          U4Op_expand_four_mul, ← UOp_def]
      refine ⟨fun r ↦ -∑ j : Fin 4, ∑ k ∈ Finset.Icc 1 4,
        ∑ s ∈ Finset.Icc ((n + j.1) / 4) (20 + 4 * (n + j.1 - 4)),
          if s + k = r then
            aCoeff j.1 k * h_j j s *
              (2 : ℤ) ^ (piExp (n + j.1 - 4) s + phiExp j.1 k - piExp n r)
          else 0, ?_⟩
      have hsum_step : ∀ (j : Fin 4),
          aSeries j * UOp (xSeries ^ (n + j.1 - 4)) =
            ∑ k ∈ Finset.Icc 1 4,
              ∑ s ∈ Finset.Icc ((n + j.1) / 4) (20 + 4 * (n + j.1 - 4)),
                (aCoeff j.1 k * h_j j s *
                  (2 : ℤ) ^ (piExp (n + j.1 - 4) s + phiExp j.1 k)) •
                  xSeries ^ (s + k) := by
        intro j
        rw [aSeries_eq_sum j, hh_j j, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        rw [pow_add]
        ring
      have hterm_expand : ∀ (j : Fin 4) (k : ℕ) (hk : k ∈ Finset.Icc 1 4) (s : ℕ)
          (hs : s ∈ Finset.Icc ((n + j.1) / 4) (20 + 4 * (n + j.1 - 4))),
          (aCoeff j.1 k * h_j j s * (2 : ℤ) ^ (piExp (n + j.1 - 4) s + phiExp j.1 k)) •
            xSeries ^ (s + k) =
          ∑ r ∈ Finset.Icc ((n + 4) / 4) (20 + 4 * n),
            ((if s + k = r then
                aCoeff j.1 k * h_j j s *
                  (2 : ℤ) ^ (piExp (n + j.1 - 4) s + phiExp j.1 k - piExp n r)
              else 0) * (2 : ℤ) ^ piExp n r) • xSeries ^ r := by
        intro j k hk s hs
        rw [Finset.mem_Icc] at hk hs
        have hr_mem : s + k ∈ Finset.Icc ((n + 4) / 4) (20 + 4 * n) := by
          rw [Finset.mem_Icc]
          have hlow : (n + 4) / 4 ≤ s + k := by omega
          have hup : s + k ≤ 20 + 4 * n := by omega
          exact ⟨hlow, hup⟩
        have hpi : piExp n (s + k) ≤ piExp (n + j.1 - 4) s + phiExp j.1 k := by
          have hsub : (s + k) - k = s := by omega
          have hle := piExp_le_add_phiExp hn (by omega : j.1 ≤ 3) hk.1 hk.2
            (by omega : (n + j.1) / 4 + k ≤ s + k)
          simpa [hsub] using hle
        have hif : ∀ r ∈ Finset.Icc ((n + 4) / 4) (20 + 4 * n),
            ((if s + k = r then
                aCoeff j.1 k * h_j j s *
                  (2 : ℤ) ^ (piExp (n + j.1 - 4) s + phiExp j.1 k - piExp n r)
              else 0) * (2 : ℤ) ^ piExp n r) • xSeries ^ r =
            if s + k = r then
              (aCoeff j.1 k * h_j j s * (2 : ℤ) ^ (piExp (n + j.1 - 4) s + phiExp j.1 k)) •
                xSeries ^ r
            else 0 := by
          intro r _
          split_ifs with hsr
          · subst hsr
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hpi]
          · simp
        rw [Finset.sum_congr rfl hif, Finset.sum_ite_eq]
        simp only [hr_mem, ↓reduceIte]
      rw [hU_eq]
      simp_rw [hsum_step]
      have hcomm1 : ∑ j : Fin 4, ∑ k ∈ Finset.Icc 1 4,
          ∑ s ∈ Finset.Icc ((n + j.1) / 4) (20 + 4 * (n + j.1 - 4)),
            (aCoeff j.1 k * h_j j s * (2 : ℤ) ^ (piExp (n + j.1 - 4) s + phiExp j.1 k)) •
              xSeries ^ (s + k) =
          ∑ r ∈ Finset.Icc ((n + 4) / 4) (20 + 4 * n),
            (∑ j : Fin 4, ∑ k ∈ Finset.Icc 1 4,
              ∑ s ∈ Finset.Icc ((n + j.1) / 4) (20 + 4 * (n + j.1 - 4)),
                (if s + k = r then
                    aCoeff j.1 k * h_j j s *
                      (2 : ℤ) ^ (piExp (n + j.1 - 4) s + phiExp j.1 k - piExp n r)
                  else 0) * (2 : ℤ) ^ piExp n r) • xSeries ^ r := by
        calc ∑ j : Fin 4, ∑ k ∈ Finset.Icc 1 4,
              ∑ s ∈ Finset.Icc ((n + j.1) / 4) (20 + 4 * (n + j.1 - 4)),
                (aCoeff j.1 k * h_j j s * (2 : ℤ) ^ (piExp (n + j.1 - 4) s + phiExp j.1 k)) •
                  xSeries ^ (s + k)
            = ∑ j : Fin 4, ∑ k ∈ Finset.Icc 1 4,
                ∑ s ∈ Finset.Icc ((n + j.1) / 4) (20 + 4 * (n + j.1 - 4)),
                  ∑ r ∈ Finset.Icc ((n + 4) / 4) (20 + 4 * n),
                    ((if s + k = r then
                        aCoeff j.1 k * h_j j s *
                          (2 : ℤ) ^ (piExp (n + j.1 - 4) s + phiExp j.1 k - piExp n r)
                      else 0) * (2 : ℤ) ^ piExp n r) • xSeries ^ r := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦
                Finset.sum_congr rfl fun s hs ↦ hterm_expand j k hk s hs
          _ = ∑ r ∈ Finset.Icc ((n + 4) / 4) (20 + 4 * n),
                ∑ j : Fin 4, ∑ k ∈ Finset.Icc 1 4,
                  ∑ s ∈ Finset.Icc ((n + j.1) / 4) (20 + 4 * (n + j.1 - 4)),
                    ((if s + k = r then
                        aCoeff j.1 k * h_j j s *
                          (2 : ℤ) ^ (piExp (n + j.1 - 4) s + phiExp j.1 k - piExp n r)
                      else 0) * (2 : ℤ) ^ piExp n r) • xSeries ^ r := by
              simp_rw [Finset.sum_comm (t := Finset.Icc ((n + 4) / 4) (20 + 4 * n))]
          _ = ∑ r ∈ Finset.Icc ((n + 4) / 4) (20 + 4 * n),
                (∑ j : Fin 4, ∑ k ∈ Finset.Icc 1 4,
                  ∑ s ∈ Finset.Icc ((n + j.1) / 4) (20 + 4 * (n + j.1 - 4)),
                    (if s + k = r then
                        aCoeff j.1 k * h_j j s *
                          (2 : ℤ) ^ (piExp (n + j.1 - 4) s + phiExp j.1 k - piExp n r)
                      else 0) * (2 : ℤ) ^ piExp n r) • xSeries ^ r := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              simp only [Finset.sum_smul]
      rw [hcomm1, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← neg_smul, neg_mul]
      simp only [← Finset.sum_mul]

/-- Polynomial representation of $U(x^n)$ with $2^{\pi(n, r)}$-divisibility for all
$n \in \mathbb{N}$ (generalizing the $n \ge 1$ statement in the source paper):
$U(x^n) = \sum_{r=\lceil(n+1)/4\rceil}^{N} h(n, r) 2^{\pi(n, r)} x^r$. -/
theorem mainlemmag (n : ℕ) :
    ∃ (N : ℕ) (h : ℕ → ℤ),
      UOp (xSeries ^ n) =
        ∑ r ∈ Finset.Icc ((n + 4) / 4) N, (h r * (2 : ℤ) ^ piExp n r) • xSeries ^ r :=
  let ⟨h, hh⟩ := UOp_xSeries_pow_induc n
  ⟨20 + 4 * n, h, hh⟩

/-- Global finitely-supported discrete array form of $U(x^n)$ valuation bounds
for all $n \in \mathbb{N}$. -/
theorem mainlemmag_array :
    ∃ h : ℕ → ℕ → ℤ,
      (∀ n r : ℕ, 20 + 4 * n < r → h n r = 0) ∧
      ∀ n : ℕ,
        UOp (xSeries ^ n) =
          ∑ r ∈ Finset.Icc ((n + 4) / 4) (20 + 4 * n),
            (h n r * (2 : ℤ) ^ piExp n r) • xSeries ^ r := by
  choose h_fn hh_fn using UOp_xSeries_pow_induc
  refine ⟨fun n r ↦ if r ≤ 20 + 4 * n then h_fn n r else 0,
    fun n r hr ↦ by dsimp only; simp only [show ¬ r ≤ 20 + 4 * n by omega, ↓reduceIte], ?_⟩
  intro n
  rw [hh_fn n]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  dsimp only
  simp only [hr.2, ↓reduceIte]

end Papers.arxiv_2207_06712
