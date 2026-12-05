module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idir Sadani, "Stability of a new
   generalized reciprocal type functional equation", arXiv:2206.03561,
   https://arxiv.org/abs/2206.03561. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03561.Defs
public import Papers.arxiv_2206_03561.RealStability

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Real Stability Counterexamples and Non-Vacuous Witnesses

This module accompanies `Papers.arxiv_2206_03561.RealStability`, providing the non-degenerate
piecewise quadratic witness and the explicit vanishing-support counterexample documenting the
exact uniqueness hypothesis required for Section 3 (`Theorem \ref{theo1}`, `main.tex` lines
159–170) of Idir Sadani, *"Stability of a new generalized reciprocal type functional equation"*
(`arXiv:2206.03561`).

## Main declarations

- `Papers.arxiv_2206_03561.counterexample_sec3_theo1_vanishing`:
  complete counterexample to unrestricted uniqueness in Section 3 (`Theorem \ref{theo1}`) even
  when $l = 2$ ($\neg (4 \mid 2)$) and $0 < f$: if solutions with zeros are permitted, two
  distinct solutions $g_1 \equiv 0$ and $g_2$ satisfy `IsReciprocalEqReal 2` and the exact series
  bound for a summable control $Q$, while $g_2$ violates $g(3x) = 3^{-2} g(x)$.
- `Papers.arxiv_2206_03561.piecewiseQuadWitness_stability_witness`:
  non-vacuous instantiation invoking `real_stability_general_of_not_four_dvd` on
  `piecewiseQuadWitness` to obtain its unique reciprocal limit $1 / x^2$.

## Source correspondence

- `main.tex` (`arXiv:2206.03561`), Section 3:
  - `Theorem \ref{theo1}` (lines 159–170): `counterexample_sec3_theo1_vanishing` and
    `piecewiseQuadWitness_stability_witness`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2206_03561/README.md` for details on the domain,
sign, and uniqueness conditions in Section 3 `Theorem \ref{theo1}`.
-/

public section

namespace Papers.arxiv_2206_03561

open Finset Filter Topology

/-! ### Piecewise Quadratic and Vanishing-Support Witnesses -/

private theorem scale_two_mul_add_ne_zero (w x y : ℝˣ) (h : 2 * (x : ℝ) + (y : ℝ) ≠ 0) :
    2 * ((w * x : ℝˣ) : ℝ) + ((w * y : ℝˣ) : ℝ) ≠ 0 := by
  have heq : 2 * ((w * x : ℝˣ) : ℝ) + ((w * y : ℝˣ) : ℝ) =
      (w : ℝ) * (2 * (x : ℝ) + (y : ℝ)) := by
    simp only [Units.val_mul]
    ring
  rw [heq]
  exact mul_ne_zero w.ne_zero h

private theorem scale_two_mul_sub_ne_zero (w x y : ℝˣ) (h : 2 * (x : ℝ) - (y : ℝ) ≠ 0) :
    2 * ((w * x : ℝˣ) : ℝ) - ((w * y : ℝˣ) : ℝ) ≠ 0 := by
  have heq : 2 * ((w * x : ℝˣ) : ℝ) - ((w * y : ℝˣ) : ℝ) =
      (w : ℝ) * (2 * (x : ℝ) - (y : ℝ)) := by
    simp only [Units.val_mul]
    ring
  rw [heq]
  exact mul_ne_zero w.ne_zero h

private theorem three_dvd_mul_int {a b : ℤ} (h : (3 : ℤ) ∣ a * b) :
    (3 : ℤ) ∣ a ∨ (3 : ℤ) ∣ b := by
  have hnat : 3 ∣ (a * b).natAbs := Int.ofNat_dvd_left.mp h
  rw [Int.natAbs_mul] at hnat
  exact ((by decide : Nat.Prime 3).dvd_mul.mp hnat).imp
    Int.ofNat_dvd_left.mpr Int.ofNat_dvd_left.mpr

private theorem diffOpReal_sq_mul (c x y : ℝˣ)
    (hplus : 2 * (x : ℝ) + (y : ℝ) ≠ 0) (hminus : 2 * (x : ℝ) - (y : ℝ) ≠ 0) :
    diffOpReal 2 (fun z : ℝˣ ↦ (z : ℝ) ^ 2) (c * x) (c * y) =
      (c : ℝ) ^ 2 * diffOpReal 2 (fun z : ℝˣ ↦ (z : ℝ) ^ 2) x y := by
  have hp_c : 2 * ((c * x : ℝˣ) : ℝ) + ((c * y : ℝˣ) : ℝ) ≠ 0 :=
    scale_two_mul_add_ne_zero c x y hplus
  have hm_c : 2 * ((c * x : ℝˣ) : ℝ) - ((c * y : ℝˣ) : ℝ) ≠ 0 :=
    scale_two_mul_sub_ne_zero c x y hminus
  rw [diffOpReal_eq_of_ne 2 _ hp_c hm_c, diffOpReal_eq_of_ne 2 _ hplus hminus]
  have hev : (Finset.range 3).filter Even = {0, 2} := by decide
  rw [hev, Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  have hsub20 : 2 - 0 = 2 := rfl
  rw [hsub20, Nat.sub_self]
  simp only [realRatPow_two_two, realRatPow_zero_left _ (by decide : 0 < 2),
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, mul_one, one_mul,
    coe_nzReal, Units.val_mul]
  by_cases hden : 4 * (y : ℝ) ^ 2 - (x : ℝ) ^ 2 = 0
  · have hden_c : 4 * ((c : ℝ) * (y : ℝ)) ^ 2 - ((c : ℝ) * (x : ℝ)) ^ 2 = 0 := by
      linear_combination (c : ℝ) ^ 2 * hden
    rw [hden, hden_c]
    norm_num
    ring
  · have hden_c : 4 * ((c : ℝ) * (y : ℝ)) ^ 2 - ((c : ℝ) * (x : ℝ)) ^ 2 ≠ 0 := by
      rw [show 4 * ((c : ℝ) * (y : ℝ)) ^ 2 - ((c : ℝ) * (x : ℝ)) ^ 2 =
        (c : ℝ) ^ 2 * (4 * (y : ℝ) ^ 2 - (x : ℝ) ^ 2) by ring]
      exact mul_ne_zero (sq_pos_of_ne_zero c.ne_zero).ne' hden
    field_simp

/-- Counterexample to unrestricted uniqueness in real Hyers–Ulam–Rassias stability
even when `l = 2` (`¬ 4 ∣ 2`) and `f` is strictly positive everywhere (`f(x) = 1/x^2` on `S` and
`x^2` off `S`, `0 < f x` for all `x : ℝˣ`): if solutions with zeros are permitted, there exist a
summable control `Q` and two distinct solutions `g₁ ≡ 0` and `g₂` of `IsReciprocalEqReal 2`
satisfying the exact domain-guarded functional inequality and series bound, while `g₂` violates
scaling compatibility `g₂ (3 * x) = (1 / 9) * g₂ x`. -/
theorem counterexample_sec3_theo1_vanishing :
    let S : Set ℝˣ := { x : ℝˣ | ∃ (k : ℕ) (a b : ℤ),
      1 ≤ k ∧ b ≠ 0 ∧ ¬ (3 ∣ a) ∧ ¬ (3 ∣ b) ∧ (x : ℝ) = (3 : ℝ) ^ k * ((a : ℝ) / (b : ℝ)) }
    let S₀ : Set ℝˣ := { x : ℝˣ | ∃ (k : ℕ) (a b : ℤ),
      b ≠ 0 ∧ ¬ (3 ∣ a) ∧ ¬ (3 ∣ b) ∧ (x : ℝ) = (3 : ℝ) ^ k * ((a : ℝ) / (b : ℝ)) }
    let g₁ : ℝˣ → ℝ := fun _ ↦ 0
    let g₂ : ℝˣ → ℝ := by
      classical
      exact fun x ↦ if x ∈ S then 1 / (x : ℝ) ^ 2 else 0
    let f : ℝˣ → ℝ := by
      classical
      exact fun x ↦ if x ∈ S then 1 / (x : ℝ) ^ 2 else (x : ℝ) ^ 2
    let Q : ℝˣ → ℝˣ → ℝ := by
      classical
      exact fun x y ↦
        (if x ∈ S₀ then 1 / (9 * (x : ℝ) ^ 2) else 9 * (x : ℝ) ^ 2) +
          (if y ∈ S₀ then 1 / (9 * (y : ℝ) ^ 2) else 9 * (y : ℝ) ^ 2) +
          (if 2 * (x : ℝ) + (y : ℝ) ≠ 0 ∧ 2 * (x : ℝ) - (y : ℝ) ≠ 0 ∧
              4 * realRatPow (f y) 2 2 - realRatPow (f x) 2 2 ≠ 0 then
            |diffOpReal 2 f x y| else 0)
    (∀ x : ℝˣ, 0 < f x) ∧
    (∀ x y : ℝˣ, Summable (fun s : ℕ ↦
      (1 / (3 : ℝ) ^ (2 * s)) *
        Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
          ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * y))) ∧
    (∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 2 - realRatPow (f x) 2 2 ≠ 0 →
      |diffOpReal 2 f x y| ≤ Q x y) ∧
    IsReciprocalEqReal 2 g₁ ∧
    (∀ x : ℝˣ, |f x - g₁ x| ≤ ∑' s : ℕ,
      (1 / (3 : ℝ) ^ (2 * s)) *
        Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
          ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)) ∧
    IsReciprocalEqReal 2 g₂ ∧
    (∀ x : ℝˣ, |f x - g₂ x| ≤ ∑' s : ℕ,
      (1 / (3 : ℝ) ^ (2 * s)) *
        Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
          ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)) ∧
    ¬ (∀ x : ℝˣ, g₂ (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ 2) * g₂ x) ∧
    g₁ ≠ g₂ := by
  intro S S₀ g₁ g₂ f Q
  classical
  set u3 : ℝˣ := nzReal 3 (by norm_num)
  set u : ℝˣ := u3⁻¹
  have hf_pos : ∀ x : ℝˣ, 0 < f x := fun x ↦ by
    dsimp only [f]
    split_ifs
    · exact div_pos one_pos (sq_pos_of_ne_zero x.ne_zero)
    · exact sq_pos_of_ne_zero x.ne_zero
  have hQ_nonneg : ∀ x y : ℝˣ, 0 ≤ Q x y := fun x y ↦ by
    dsimp only [Q]
    refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> split_ifs <;> positivity
  have hu_val : ∀ (n : ℕ) (z : ℝˣ), ((u ^ n * z : ℝˣ) : ℝ) = (z : ℝ) / (3 : ℝ) ^ n := by
    intro n z
    simp only [u, u3, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      coe_nzReal, inv_pow]
    ring
  have hS0_ev : ∀ z : ℝˣ, ∃ N : ℕ, ∀ s : ℕ, N ≤ s → u ^ (s + 1) * z ∉ S₀ := by
    intro z
    by_cases hz : z ∈ S₀
    · obtain ⟨k, a, b, hb, h3a, h3b, hzeq⟩ := hz
      refine ⟨k, fun s hs hmem ↦ ?_⟩
      obtain ⟨k', a', b', hb', _, h3b', hseq⟩ := hmem
      rw [hu_val, hzeq] at hseq
      have hb'R : (b' : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb'
      have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
      have h3R : (3 : ℝ) ^ (s + 1) ≠ 0 := by positivity
      have hreal : (3 : ℝ) ^ k * (a : ℝ) * (b' : ℝ) =
          (3 : ℝ) ^ (s + 1 + k') * (a' : ℝ) * (b : ℝ) := by
        rw [pow_add]
        field_simp at hseq ⊢
        linarith
      have hint : (3 : ℤ) ^ k * (a * b') =
          (3 : ℤ) ^ k * ((3 : ℤ) ^ (s - k + k' + 1) * a' * b) := by
        have hcast : (((3 : ℤ) ^ k * (a * b') : ℤ) : ℝ) =
            (((3 : ℤ) ^ k * ((3 : ℤ) ^ (s - k + k' + 1) * a' * b) : ℤ) : ℝ) := by
          push_cast
          have hexp : s + 1 + k' = k + (s - k + k' + 1) := by omega
          rw [hexp, pow_add] at hreal
          linarith
        exact Int.cast_injective hcast
      have hcancel : a * b' = (3 : ℤ) ^ (s - k + k' + 1) * a' * b :=
        mul_left_cancel₀ (pow_ne_zero k (by norm_num : (3 : ℤ) ≠ 0)) hint
      have h3dvd : (3 : ℤ) ∣ a * b' := by
        rw [hcancel, mul_assoc]
        exact dvd_mul_of_dvd_left (dvd_pow_self (3 : ℤ) (by omega)) _
      exact (three_dvd_mul_int h3dvd).elim h3a h3b'
    · refine ⟨0, fun s _ hmem ↦ hz ?_⟩
      obtain ⟨k', a', b', hb', h3a', h3b', hseq⟩ := hmem
      rw [hu_val] at hseq
      refine ⟨s + 1 + k', a', b', hb', h3a', h3b', ?_⟩
      have h3R : (3 : ℝ) ^ (s + 1) ≠ 0 := by positivity
      rw [pow_add]
      field_simp at hseq ⊢
      linarith
  have hsum_ev : ∀ {F G : ℕ → ℝ} (N : ℕ),
      (∀ s : ℕ, N ≤ s → F s = G s) → Summable G → Summable F := by
    intro F G N hFG hG
    rw [← summable_nat_add_iff N]
    exact ((summable_nat_add_iff N).mpr hG).congr fun s ↦ (hFG (s + N) (by omega)).symm
  have hS_sub : ∀ z : ℝˣ, z ∈ S → z ∈ S₀ := by
    rintro z ⟨k, a, b, _, hb, h3a, h3b, hz⟩
    exact ⟨k, a, b, hb, h3a, h3b, hz⟩
  have hf_not : ∀ z : ℝˣ, z ∉ S → f z = (z : ℝ) ^ 2 := fun z hz ↦ ite_eq_right hz
  have h81 : ∀ s : ℕ, (81 : ℝ) ^ s = (3 : ℝ) ^ (2 * s) * (3 : ℝ) ^ (2 * s) := fun s ↦ by
    rw [show (81 : ℝ) = 3 ^ 4 by norm_num, ← pow_mul,
      show 4 * s = 2 * s + 2 * s by ring, pow_add]
  have hsum_diag : ∀ z : ℝˣ, Summable (fun s : ℕ ↦
      (1 / (3 : ℝ) ^ (2 * s)) *
        (if u ^ (s + 1) * z ∈ S₀ then
          1 / (9 * ((u ^ (s + 1) * z : ℝˣ) : ℝ) ^ 2)
        else 9 * ((u ^ (s + 1) * z : ℝˣ) : ℝ) ^ 2)) := by
    intro z
    obtain ⟨N, hN⟩ := hS0_ev z
    refine hsum_ev N (fun s hs ↦ ?_)
      ((summable_geometric_of_lt_one (r := (1 : ℝ) / 81) (by norm_num) (by norm_num)).mul_left
        ((z : ℝ) ^ 2))
    rw [ite_eq_right (hN s hs), hu_val, pow_succ, one_div_pow, h81]
    have h3s : (3 : ℝ) ^ (2 * s) ≠ 0 := by positivity
    have h3s' : (3 : ℝ) ^ s ≠ 0 := by positivity
    field_simp
    rw [show (3 : ℝ) ^ (2 * s) = ((3 : ℝ) ^ s) ^ 2 from by rw [← pow_mul, mul_comm]]
    ring
  have hQ_sum : ∀ x y : ℝˣ, Summable (fun s : ℕ ↦
      (1 / (3 : ℝ) ^ (2 * s)) * Q (u ^ (s + 1) * x) (u ^ (s + 1) * y)) := by
    intro x y
    have hsum3 : Summable (fun s : ℕ ↦
        (1 / (3 : ℝ) ^ (2 * s)) *
          (if 2 * ((u ^ (s + 1) * x : ℝˣ) : ℝ) + ((u ^ (s + 1) * y : ℝˣ) : ℝ) ≠ 0 ∧
              2 * ((u ^ (s + 1) * x : ℝˣ) : ℝ) - ((u ^ (s + 1) * y : ℝˣ) : ℝ) ≠ 0 ∧
              4 * realRatPow (f (u ^ (s + 1) * y)) 2 2 -
                realRatPow (f (u ^ (s + 1) * x)) 2 2 ≠ 0 then
            |diffOpReal 2 f (u ^ (s + 1) * x) (u ^ (s + 1) * y)| else 0)) := by
      by_cases hxy : 2 * (x : ℝ) + (y : ℝ) ≠ 0 ∧ 2 * (x : ℝ) - (y : ℝ) ≠ 0
      · set zp : ℝˣ := nzReal (2 * (x : ℝ) + (y : ℝ)) hxy.1
        set zm : ℝˣ := nzReal (2 * (x : ℝ) - (y : ℝ)) hxy.2
        obtain ⟨Nx, hNx⟩ := hS0_ev x
        obtain ⟨Ny, hNy⟩ := hS0_ev y
        obtain ⟨Np, hNp⟩ := hS0_ev zp
        obtain ⟨Nm, hNm⟩ := hS0_ev zm
        set N := max (max Nx Ny) (max Np Nm)
        set C : ℝ := if 4 * (y : ℝ) ^ 2 - (x : ℝ) ^ 2 ≠ 0 then
          |diffOpReal 2 (fun z : ℝˣ ↦ (z : ℝ) ^ 2) x y| / 9 else 0
        refine hsum_ev N (fun s hs ↦ ?_)
          ((summable_geometric_of_lt_one (r := (1 : ℝ) / 81) (by norm_num) (by norm_num)).mul_left
            C)
        set xs := u ^ (s + 1) * x
        set ys := u ^ (s + 1) * y
        have hxs_not : xs ∉ S := fun h ↦ hNx s (by omega) (hS_sub xs h)
        have hys_not : ys ∉ S := fun h ↦ hNy s (by omega) (hS_sub ys h)
        have hp_s : 2 * (xs : ℝ) + (ys : ℝ) ≠ 0 :=
          scale_two_mul_add_ne_zero (u ^ (s + 1)) x y hxy.1
        have hm_s : 2 * (xs : ℝ) - (ys : ℝ) ≠ 0 :=
          scale_two_mul_sub_ne_zero (u ^ (s + 1)) x y hxy.2
        have hzps_not : nzReal (2 * (xs : ℝ) + (ys : ℝ)) hp_s ∉ S := by
          have heq : nzReal (2 * (xs : ℝ) + (ys : ℝ)) hp_s = u ^ (s + 1) * zp := by
            ext; simp [xs, ys, zp]; ring
          rw [heq]
          exact fun h ↦ hNp s (by omega) (hS_sub _ h)
        have hzms_not : nzReal (2 * (xs : ℝ) - (ys : ℝ)) hm_s ∉ S := by
          have heq : nzReal (2 * (xs : ℝ) - (ys : ℝ)) hm_s = u ^ (s + 1) * zm := by
            ext; simp [xs, ys, zm]; ring
          rw [heq]
          exact fun h ↦ hNm s (by omega) (hS_sub _ h)
        have hdiff_eq : diffOpReal 2 f xs ys =
            diffOpReal 2 (fun z : ℝˣ ↦ (z : ℝ) ^ 2) xs ys := by
          rw [diffOpReal_eq_of_ne 2 f hp_s hm_s, diffOpReal_eq_of_ne 2 _ hp_s hm_s]
          rw [hf_not _ hxs_not, hf_not _ hys_not, hf_not _ hzps_not, hf_not _ hzms_not]
        have hden_iff : (4 * realRatPow (f ys) 2 2 - realRatPow (f xs) 2 2 ≠ 0) ↔
            (4 * (y : ℝ) ^ 2 - (x : ℝ) ^ 2 ≠ 0) := by
          rw [hf_not _ hxs_not, hf_not _ hys_not, realRatPow_two_two, realRatPow_two_two]
          have heq : 4 * (ys : ℝ) ^ 2 - (xs : ℝ) ^ 2 =
              (1 / (3 : ℝ) ^ (2 * (s + 1))) * (4 * (y : ℝ) ^ 2 - (x : ℝ) ^ 2) := by
            simp only [xs, ys, hu_val]
            have h32 : ((3 : ℝ) ^ (s + 1)) ^ 2 = (3 : ℝ) ^ (2 * (s + 1)) := by
              rw [← pow_mul, mul_comm]
            rw [div_pow, div_pow, h32]
            ring
          rw [heq, ne_eq, mul_eq_zero, or_iff_right (by positivity)]
        dsimp only [C]
        by_cases hden : 4 * (y : ℝ) ^ 2 - (x : ℝ) ^ 2 ≠ 0
        · rw [ite_eq_left ⟨hp_s, hm_s, hden_iff.mpr hden⟩, ite_eq_left hden]
          rw [hdiff_eq, diffOpReal_sq_mul (u ^ (s + 1)) x y hxy.1 hxy.2,
            abs_mul, abs_of_nonneg (sq_nonneg _)]
          have hu_sq : ((u ^ (s + 1) : ℝˣ) : ℝ) ^ 2 = 1 / (9 * (3 : ℝ) ^ (2 * s)) := by
            have h1 : ((u ^ (s + 1) : ℝˣ) : ℝ) = 1 / (3 : ℝ) ^ (s + 1) := by
              simpa using hu_val (s + 1) 1
            rw [h1, div_pow, one_pow, pow_succ]
            have h3s' : (3 : ℝ) ^ s ≠ 0 := by positivity
            field_simp
            rw [show (3 : ℝ) ^ (2 * s) = ((3 : ℝ) ^ s) ^ 2 from by rw [← pow_mul, mul_comm]]
            ring
          have h3s : (3 : ℝ) ^ (2 * s) ≠ 0 := by positivity
          rw [hu_sq, one_div_pow, h81]
          field_simp
        · have hden_s : ¬ (4 * realRatPow (f ys) 2 2 - realRatPow (f xs) 2 2 ≠ 0) :=
            fun h ↦ hden (hden_iff.mp h)
          rw [ite_eq_right (fun h ↦ hden_s h.2.2), ite_eq_right hden, mul_zero, zero_mul]
      · refine summable_zero.congr fun s ↦ ?_
        have hnot : ¬ (2 * ((u ^ (s + 1) * x : ℝˣ) : ℝ) + ((u ^ (s + 1) * y : ℝˣ) : ℝ) ≠ 0 ∧
            2 * ((u ^ (s + 1) * x : ℝˣ) : ℝ) - ((u ^ (s + 1) * y : ℝˣ) : ℝ) ≠ 0 ∧
            4 * realRatPow (f (u ^ (s + 1) * y)) 2 2 -
              realRatPow (f (u ^ (s + 1) * x)) 2 2 ≠ 0) := by
          rintro ⟨hp_s, hm_s, _⟩
          apply hxy
          refine ⟨fun hp ↦ hp_s ?_, fun hm ↦ hm_s ?_⟩
          · have heq : 2 * ((u ^ (s + 1) * x : ℝˣ) : ℝ) + ((u ^ (s + 1) * y : ℝˣ) : ℝ) =
                ((u ^ (s + 1) : ℝˣ) : ℝ) * (2 * (x : ℝ) + (y : ℝ)) := by
              simp only [Units.val_mul]; ring
            rw [heq, hp, mul_zero]
          · have heq : 2 * ((u ^ (s + 1) * x : ℝˣ) : ℝ) - ((u ^ (s + 1) * y : ℝˣ) : ℝ) =
                ((u ^ (s + 1) : ℝˣ) : ℝ) * (2 * (x : ℝ) - (y : ℝ)) := by
              simp only [Units.val_mul]; ring
            rw [heq, hm, mul_zero]
        rw [ite_eq_right hnot, mul_zero]
    exact (((hsum_diag x).add (hsum_diag y)).add hsum3).congr fun s ↦ by
      dsimp only [Q]
      ring
  have hS_closed : ∀ {x y : ℝˣ} (α β : ℤ) (z : ℝˣ),
      x ∈ S → y ∈ S → (z : ℝ) = (α : ℝ) * (x : ℝ) + (β : ℝ) * (y : ℝ) → z ∈ S := by
    rintro x y α β z ⟨kx, ax, bx, hkx, hbx, _, h3bx, hx⟩ ⟨ky, ay, by_, hky, hby, _, h3by, hy⟩ hz
    set k0 : ℕ := min kx ky
    have hk0 : 1 ≤ k0 := le_min hkx hky
    set num : ℤ := α * ax * by_ * (3 : ℤ) ^ (kx - k0) + β * ay * bx * (3 : ℤ) ^ (ky - k0)
    have hmul_num : (z : ℝ) = ((3 : ℝ) ^ k0 * (num : ℝ)) / ((bx : ℝ) * (by_ : ℝ)) := by
      have hkx_eq : kx = (kx - k0) + k0 := (Nat.sub_add_cancel (min_le_left kx ky)).symm
      have hky_eq : ky = (ky - k0) + k0 := (Nat.sub_add_cancel (min_le_right kx ky)).symm
      rw [hz, hx, hy, hkx_eq, hky_eq, pow_add, pow_add]
      simp only [num]
      push_cast
      have hbx' : (bx : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hbx
      have hby' : (by_ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hby
      field_simp
    have hnum_ne : num ≠ 0 := fun h0 ↦ by
      rw [h0, Int.cast_zero, mul_zero, zero_div] at hmul_num
      exact z.ne_zero hmul_num
    set m : ℕ := num.natAbs.factorization 3
    obtain ⟨q_nat, hq_eq⟩ := Nat.ordProj_dvd num.natAbs 3
    have hq_not : ¬ (3 : ℕ) ∣ q_nat := by
      have hdiv : num.natAbs / (3 : ℕ) ^ m = q_nat := by
        rw [hq_eq]
        exact Nat.mul_div_cancel_left q_nat (by positivity)
      rw [← hdiv]
      exact Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) (Int.natAbs_ne_zero.mpr hnum_ne)
    obtain hpos | hneg := Int.natAbs_eq num
    · refine ⟨k0 + m, (q_nat : ℤ), bx * by_, by omega, mul_ne_zero hbx hby,
        mt Int.ofNat_dvd.mp hq_not,
        fun h ↦ (three_dvd_mul_int h).elim h3bx h3by, ?_⟩
      rw [hmul_num, hpos, hq_eq]
      push_cast
      rw [pow_add]
      ring
    · refine ⟨k0 + m, -(q_nat : ℤ), bx * by_, by omega, mul_ne_zero hbx hby,
        fun ⟨t, ht⟩ ↦ hq_not (Int.ofNat_dvd.mp ⟨-t, by linear_combination -ht⟩),
        fun h ↦ (three_dvd_mul_int h).elim h3bx h3by, ?_⟩
      have hnum_eq : num = -(((3 ^ m * q_nat : ℕ) : ℤ)) := by rw [hneg, hq_eq]
      rw [hmul_num, hnum_eq]
      push_cast
      rw [pow_add]
      ring
  have hg1_rec : IsReciprocalEqReal 2 g₁ := by
    rw [isReciprocalEqReal_def]
    intro x y _ _ hden
    simp [g₁, realRatPow_of_nonneg] at hden
  have hg2_rec : IsReciprocalEqReal 2 g₂ := by
    rw [isReciprocalEqReal_def]
    intro x y hplus hminus hden
    set zp : ℝˣ := nzReal (2 * (x : ℝ) + (y : ℝ)) hplus
    set zm : ℝˣ := nzReal (2 * (x : ℝ) - (y : ℝ)) hminus
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · have hzp : zp ∈ S := hS_closed 2 1 zp hx hy (by simp [zp])
      have hzm : zm ∈ S := hS_closed 2 (-1) zm hx hy (by simp [zm]; ring)
      rw [diffOpReal_eq_of_ne 2 g₂ hplus hminus]
      have hx' : g₂ x = 1 / (x : ℝ) ^ 2 := ite_eq_left hx
      have hy' : g₂ y = 1 / (y : ℝ) ^ 2 := ite_eq_left hy
      have hzp' : g₂ zp = 1 / (zp : ℝ) ^ 2 := ite_eq_left hzp
      have hzm' : g₂ zm = 1 / (zm : ℝ) ^ 2 := ite_eq_left hzm
      have hev : (Finset.range 3).filter Even = {0, 2} := by decide
      rw [hev, Finset.sum_pair (by decide)]
      have hsub20 : 2 - 0 = 2 := rfl
      rw [hsub20, Nat.sub_self]
      change g₂ zp + g₂ zm - (2 * g₂ x * g₂ y * ((2 : ℝ) ^ 2 * (Nat.choose 2 0 : ℝ) *
        realRatPow (g₂ x) 0 2 * realRatPow (g₂ y) 2 2 +
        (2 : ℝ) ^ 0 * (Nat.choose 2 2 : ℝ) * realRatPow (g₂ x) 2 2 *
          realRatPow (g₂ y) 0 2)) /
        (4 * realRatPow (g₂ y) 2 2 - realRatPow (g₂ x) 2 2) ^ 2 = 0
      rw [hx', hy', hzp', hzm', realRatPow_two_two, realRatPow_two_two,
        realRatPow_zero_left _ (by norm_num), realRatPow_zero_left _ (by norm_num)]
      have hxne : (x : ℝ) ≠ 0 := x.ne_zero
      have hyne : (y : ℝ) ≠ 0 := y.ne_zero
      have hzpne : (zp : ℝ) ≠ 0 := zp.ne_zero
      have hzmne : (zm : ℝ) ≠ 0 := zm.ne_zero
      have h4 : 4 * (1 / (y : ℝ) ^ 2) - 1 / (x : ℝ) ^ 2 =
          ((zp : ℝ) * (zm : ℝ)) / ((x : ℝ) ^ 2 * (y : ℝ) ^ 2) := by
        have h1 : (zp : ℝ) = 2 * (x : ℝ) + (y : ℝ) := rfl
        have h2 : (zm : ℝ) = 2 * (x : ℝ) - (y : ℝ) := rfl
        rw [h1, h2]
        field_simp
        ring
      rw [h4]
      norm_num
      field_simp
      have h1 : (zp : ℝ) = 2 * (x : ℝ) + (y : ℝ) := rfl
      have h2 : (zm : ℝ) = 2 * (x : ℝ) - (y : ℝ) := rfl
      rw [h1, h2]
      ring
    · have h2x : nzReal (2 : ℝ) (by norm_num) * x ∈ S := by
        obtain ⟨k, a, b, hk, hb, h3a, h3b, hxeq⟩ := hx
        refine ⟨k, 2 * a, b, hk, hb,
          fun h ↦ h3a ((three_dvd_mul_int h).resolve_left (by decide)), h3b,
          by simp [hxeq]; ring⟩
      have hzp' : g₂ zp = 0 := ite_eq_right fun hzp ↦
        hy (hS_closed 1 (-1) y hzp h2x (by simp [zp]))
      have hzm' : g₂ zm = 0 := ite_eq_right fun hzm ↦
        hy (hS_closed 1 (-1) y h2x hzm (by simp [zm]))
      have hy' : g₂ y = 0 := ite_eq_right hy
      rw [diffOpReal_eq_of_ne 2 g₂ hplus hminus]
      change g₂ zp + g₂ zm - (2 * g₂ x * g₂ y * _) / _ = 0
      rw [hzp', hzm', hy']
      simp
    · have h2x_not : nzReal (2 : ℝ) (by norm_num) * x ∉ S := by
        rintro ⟨k, a, b, hk, hb, h3a, h3b, h2xeq⟩
        apply hx
        refine ⟨k, a, 2 * b, hk, mul_ne_zero (by norm_num) hb, h3a,
          fun h ↦ h3b ((three_dvd_mul_int h).resolve_left (by decide)), ?_⟩
        simp only [Units.val_mul, coe_nzReal] at h2xeq
        calc
          (x : ℝ) = (2 * (x : ℝ)) / 2 := by ring
          _ = (3 : ℝ) ^ k * ((a : ℝ) / ((2 * b : ℤ) : ℝ)) := by rw [h2xeq]; push_cast; ring
      have hzp' : g₂ zp = 0 := ite_eq_right fun hzp ↦
        h2x_not (hS_closed 1 (-1) (nzReal (2 : ℝ) (by norm_num) * x) hzp hy (by simp [zp]))
      have hzm' : g₂ zm = 0 := ite_eq_right fun hzm ↦
        h2x_not (hS_closed 1 1 (nzReal (2 : ℝ) (by norm_num) * x) hzm hy (by simp [zm]))
      have hx' : g₂ x = 0 := ite_eq_right hx
      rw [diffOpReal_eq_of_ne 2 g₂ hplus hminus]
      change g₂ zp + g₂ zm - (2 * g₂ x * g₂ y * _) / _ = 0
      rw [hzp', hzm', hx']
      simp
    · have hx' : g₂ x = 0 := ite_eq_right hx
      have hy' : g₂ y = 0 := ite_eq_right hy
      rw [hx', hy', realRatPow_two_two] at hden
      norm_num at hden
  have hf_ineq : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (f y) 2 2 - realRatPow (f x) 2 2 ≠ 0 →
      |diffOpReal 2 f x y| ≤ Q x y := by
    intro x y hplus hminus hden
    dsimp only [Q]
    have hcond : 2 * (x : ℝ) + (y : ℝ) ≠ 0 ∧ 2 * (x : ℝ) - (y : ℝ) ≠ 0 ∧
        4 * realRatPow (f y) 2 2 - realRatPow (f x) 2 2 ≠ 0 := ⟨hplus, hminus, hden⟩
    rw [ite_eq_left hcond]
    have h1 : 0 ≤ if x ∈ S₀ then 1 / (9 * (x : ℝ) ^ 2) else 9 * (x : ℝ) ^ 2 := by
      split_ifs <;> positivity
    have h2 : 0 ≤ if y ∈ S₀ then 1 / (9 * (y : ℝ) ^ 2) else 9 * (y : ℝ) ^ 2 := by
      split_ifs <;> positivity
    linarith
  have htsum_ge : ∀ x : ℝˣ, (if x ∈ S then 1 / (x : ℝ) ^ 2 else (x : ℝ) ^ 2) ≤
      ∑' s : ℕ, (1 / (3 : ℝ) ^ (2 * s)) * Q (u ^ (s + 1) * x) (u ^ (s + 1) * x) := by
    intro x
    have hle_sum : (1 / (3 : ℝ) ^ (2 * 0)) * Q (u ^ (0 + 1) * x) (u ^ (0 + 1) * x) ≤
        ∑' s : ℕ, (1 / (3 : ℝ) ^ (2 * s)) * Q (u ^ (s + 1) * x) (u ^ (s + 1) * x) :=
      (hQ_sum x x).le_tsum 0 fun s _ ↦ mul_nonneg (by positivity) (hQ_nonneg _ _)
    have hrem_nonneg : 0 ≤
        (if 2 * ((u ^ (0 + 1) * x : ℝˣ) : ℝ) + ((u ^ (0 + 1) * x : ℝˣ) : ℝ) ≠ 0 ∧
            2 * ((u ^ (0 + 1) * x : ℝˣ) : ℝ) - ((u ^ (0 + 1) * x : ℝˣ) : ℝ) ≠ 0 ∧
            4 * realRatPow (f (u ^ (0 + 1) * x)) 2 2 -
              realRatPow (f (u ^ (0 + 1) * x)) 2 2 ≠ 0 then
          |diffOpReal 2 f (u ^ (0 + 1) * x) (u ^ (0 + 1) * x)| else 0) := by
      split_ifs <;> positivity
    by_cases hx : x ∈ S
    · obtain ⟨k, a, b, hk, hb, h3a, h3b, hxeq⟩ := hx
      have hux : u ^ (0 + 1) * x ∈ S₀ := by
        refine ⟨k - 1, a, b, hb, h3a, h3b, ?_⟩
        rw [hu_val, hxeq]
        have hk1 : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk1, pow_succ]
        norm_num
        ring
      have hdiag : (if u ^ (0 + 1) * x ∈ S₀ then
          1 / (9 * ((u ^ (0 + 1) * x : ℝˣ) : ℝ) ^ 2) else
          9 * ((u ^ (0 + 1) * x : ℝˣ) : ℝ) ^ 2) = 1 / (x : ℝ) ^ 2 := by
        rw [ite_eq_left hux, hu_val]
        have hxne : (x : ℝ) ≠ 0 := x.ne_zero
        norm_num
        field_simp
        ring
      rw [ite_eq_left ⟨k, a, b, hk, hb, h3a, h3b, hxeq⟩]
      have hpos : (0 : ℝ) ≤ 1 / (x : ℝ) ^ 2 := by positivity
      calc
        1 / (x : ℝ) ^ 2 ≤ 1 / (x : ℝ) ^ 2 + 1 / (x : ℝ) ^ 2 := by linarith
        _ ≤ (1 / (3 : ℝ) ^ (2 * 0)) * Q (u ^ (0 + 1) * x) (u ^ (0 + 1) * x) := by
          dsimp only [Q]
          rw [hdiag]
          have hpow0 : (1 / (3 : ℝ) ^ (2 * 0)) = 1 := by norm_num
          rw [hpow0, one_mul]
          linarith
        _ ≤ ∑' s : ℕ, (1 / (3 : ℝ) ^ (2 * s)) * Q (u ^ (s + 1) * x) (u ^ (s + 1) * x) := hle_sum
    · have hux_not : u ^ (0 + 1) * x ∉ S₀ := by
        rintro ⟨k, a, b, hb, h3a, h3b, hxeq⟩
        apply hx
        refine ⟨k + 1, a, b, by omega, hb, h3a, h3b, ?_⟩
        rw [hu_val] at hxeq
        rw [pow_succ']
        linarith
      have hdiag : (if u ^ (0 + 1) * x ∈ S₀ then
          1 / (9 * ((u ^ (0 + 1) * x : ℝˣ) : ℝ) ^ 2) else
          9 * ((u ^ (0 + 1) * x : ℝˣ) : ℝ) ^ 2) = (x : ℝ) ^ 2 := by
        rw [ite_eq_right hux_not, hu_val]
        norm_num
        ring
      rw [ite_eq_right hx]
      have hpos : (0 : ℝ) ≤ (x : ℝ) ^ 2 := sq_nonneg _
      calc
        (x : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 + (x : ℝ) ^ 2 := by linarith
        _ ≤ (1 / (3 : ℝ) ^ (2 * 0)) * Q (u ^ (0 + 1) * x) (u ^ (0 + 1) * x) := by
          dsimp only [Q]
          rw [hdiag]
          have hpow0 : (1 / (3 : ℝ) ^ (2 * 0)) = 1 := by norm_num
          rw [hpow0, one_mul]
          linarith
        _ ≤ ∑' s : ℕ, (1 / (3 : ℝ) ^ (2 * s)) * Q (u ^ (s + 1) * x) (u ^ (s + 1) * x) := hle_sum
  have hg2_bound : ∀ x : ℝˣ, |f x - g₂ x| ≤ ∑' s : ℕ,
      (1 / (3 : ℝ) ^ (2 * s)) * Q (u ^ (s + 1) * x) (u ^ (s + 1) * x) := fun x ↦ by
    by_cases hx : x ∈ S
    · have hfx : f x = 1 / (x : ℝ) ^ 2 := ite_eq_left hx
      have hg2x : g₂ x = 1 / (x : ℝ) ^ 2 := ite_eq_left hx
      rw [hfx, hg2x, sub_self, abs_zero]
      exact tsum_nonneg fun s ↦ mul_nonneg (by positivity) (hQ_nonneg _ _)
    · have hg2x : g₂ x = 0 := ite_eq_right hx
      rw [hg2x, sub_zero, abs_of_pos (hf_pos x)]
      exact htsum_ge x
  have hg1_bound : ∀ x : ℝˣ, |f x - g₁ x| ≤ ∑' s : ℕ,
      (1 / (3 : ℝ) ^ (2 * s)) * Q (u ^ (s + 1) * x) (u ^ (s + 1) * x) := fun x ↦ by
    rw [show g₁ x = 0 from rfl, sub_zero, abs_of_pos (hf_pos x)]
    exact htsum_ge x
  have h3_in : nzReal 3 (by norm_num) ∈ S :=
    ⟨1, 1, 1, le_rfl, one_ne_zero, by decide, by decide, by norm_num⟩
  have hnot_sc : ¬ (∀ x : ℝˣ, g₂ (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ 2) * g₂ x) := by
    intro hsc
    have h1 := hsc 1
    have h1_not : (1 : ℝˣ) ∉ S := by
      rintro ⟨k, a, b, hk, hb, _, h3b, h1eq⟩
      simp only [Units.val_one] at h1eq
      have hpow_gt : (b : ℝ) = (3 : ℝ) ^ k * (a : ℝ) := by
        have hb' : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
        field_simp at h1eq
        linarith
      have hpow_int : b = (3 : ℤ) ^ k * a :=
        Int.cast_injective (show (b : ℝ) = ((3 : ℤ) ^ k * a : ℤ) by push_cast; exact hpow_gt)
      exact h3b (dvd_mul_of_dvd_left (dvd_pow_self (3 : ℤ) (Nat.ne_of_gt hk)) a |>.trans
        (by rw [← hpow_int]))
    have h31 : nzReal 3 (by norm_num) * (1 : ℝˣ) ∈ S := by simpa only [mul_one] using h3_in
    have h3g : g₂ (nzReal 3 (by norm_num) * (1 : ℝˣ)) =
        1 / ((nzReal 3 (by norm_num) : ℝˣ) : ℝ) ^ 2 := by
      dsimp only [g₂]
      rw [ite_eq_left h31]
      simp only [mul_one]
    have h1g : g₂ 1 = 0 := ite_eq_right h1_not
    rw [h3g, h1g] at h1
    norm_num at h1
  have hne : g₁ ≠ g₂ := fun heq ↦ by
    have h3 := congrFun heq (nzReal 3 (by norm_num))
    have h3g : g₂ (nzReal 3 (by norm_num)) = 1 / ((nzReal 3 (by norm_num) : ℝˣ) : ℝ) ^ 2 :=
      ite_eq_left h3_in
    rw [h3g] at h3
    norm_num [g₁] at h3
  exact ⟨hf_pos, hQ_sum, hf_ineq, hg1_rec, hg1_bound, hg2_rec, hg2_bound, hnot_sc, hne⟩

/-- Non-vacuous stability witness directly instantiating
`real_stability_general_of_not_four_dvd` on `piecewiseQuadWitness` with the domain-guarded
control `Q`: `piecewiseQuadWitness` fails `IsReciprocalEqReal 2`, `Q` is unconditionally
summable for every `x, y : ℝˣ`, and `real_stability_general_of_not_four_dvd` produces the unique
reciprocal limit `g(x) = 1 / x^2`. -/
theorem piecewiseQuadWitness_stability_witness :
    let Q : ℝˣ → ℝˣ → ℝ := by
      classical
      exact fun x y ↦
        if 2 * (x : ℝ) + (y : ℝ) ≠ 0 ∧ 2 * (x : ℝ) - (y : ℝ) ≠ 0 then
          |diffOpReal 2 piecewiseQuadWitness x y|
        else 0
    ¬ IsReciprocalEqReal 2 piecewiseQuadWitness ∧
    (∀ x y : ℝˣ, Summable (fun s : ℕ ↦
      (1 / (3 : ℝ) ^ (2 * s)) *
        Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
          ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * y))) ∧
    ∃ g : ℝˣ → ℝ,
      g = (fun x : ℝˣ ↦ 1 / (x : ℝ) ^ 2) ∧
      (∀ x : ℝˣ, Tendsto (fun m : ℕ ↦
        (1 / (3 : ℝ) ^ (2 * m)) *
          piecewiseQuadWitness ((nzReal 3 (by norm_num))⁻¹ ^ m * x))
        atTop (nhds (g x))) ∧
      IsReciprocalEqReal 2 g ∧
      (∀ x : ℝˣ, g (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ 2) * g x) ∧
      (∀ x : ℝˣ, |piecewiseQuadWitness x - g x| ≤ ∑' s : ℕ,
        (1 / (3 : ℝ) ^ (2 * s)) *
          Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
            ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)) ∧
      (∀ g' : ℝˣ → ℝ,
        IsReciprocalEqReal 2 g' →
        (∀ x : ℝˣ, g' (nzReal 3 (by norm_num) * x) = (1 / (3 : ℝ) ^ 2) * g' x) →
        (∀ x : ℝˣ, |piecewiseQuadWitness x - g' x| ≤ ∑' s : ℕ,
          (1 / (3 : ℝ) ^ (2 * s)) *
            Q ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)
              ((nzReal 3 (by norm_num))⁻¹ ^ (s + 1) * x)) →
        g' = g) := by
  intro Q
  classical
  set u3 : ℝˣ := nzReal 3 (by norm_num)
  set u : ℝˣ := u3⁻¹
  have hu_abs : |(u : ℝ)| = 1 / 3 := by
    simp only [u, u3, Units.val_inv_eq_inv_val, coe_nzReal, abs_inv]
    norm_num
  have hsmall : ∀ z : ℝˣ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → |((u ^ m * z : ℝˣ) : ℝ)| < 1 / 3 := by
    intro z
    have htend : Tendsto (fun m : ℕ ↦ |((u ^ m * z : ℝˣ) : ℝ)|) atTop (nhds 0) := by
      have heq : (fun m : ℕ ↦ |((u ^ m * z : ℝˣ) : ℝ)|) =
          fun m : ℕ ↦ |(z : ℝ)| * (1 / 3 : ℝ) ^ m := by
        ext m
        rw [Units.val_mul, Units.val_pow_eq_pow_val, abs_mul, abs_pow, hu_abs, mul_comm]
      rw [heq]
      simpa only [mul_zero] using
        tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (1 / 3) (by norm_num)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hdist := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hdist
    exact hdist
  have hQ_sum : ∀ x y : ℝˣ, Summable (fun s : ℕ ↦
      (1 / (3 : ℝ) ^ (2 * s)) * Q (u ^ (s + 1) * x) (u ^ (s + 1) * y)) := by
    intro x y
    by_cases hxy : 2 * (x : ℝ) + (y : ℝ) ≠ 0 ∧ 2 * (x : ℝ) - (y : ℝ) ≠ 0
    · obtain ⟨Nx, hNx⟩ := hsmall x
      obtain ⟨Ny, hNy⟩ := hsmall y
      refine summable_of_ne_finset_zero (s := Finset.range (max Nx Ny)) fun s hs ↦ ?_
      rw [Finset.mem_range, not_lt] at hs
      have hx_lt : |((u ^ (s + 1) * x : ℝˣ) : ℝ)| < 1 / 3 := hNx (s + 1) (by omega)
      have hy_lt : |((u ^ (s + 1) * y : ℝˣ) : ℝ)| < 1 / 3 := hNy (s + 1) (by omega)
      have hp_s : 2 * ((u ^ (s + 1) * x : ℝˣ) : ℝ) + ((u ^ (s + 1) * y : ℝˣ) : ℝ) ≠ 0 :=
        scale_two_mul_add_ne_zero (u ^ (s + 1)) x y hxy.1
      have hm_s : 2 * ((u ^ (s + 1) * x : ℝˣ) : ℝ) - ((u ^ (s + 1) * y : ℝˣ) : ℝ) ≠ 0 :=
        scale_two_mul_sub_ne_zero (u ^ (s + 1)) x y hxy.2
      dsimp only [Q]
      rw [ite_eq_left ⟨hp_s, hm_s⟩,
        diffOpReal_piecewiseQuadWitness_eq_zero_of_lt hx_lt hy_lt hp_s hm_s, abs_zero, mul_zero]
    · have hzero : (fun s : ℕ ↦
          (1 / (3 : ℝ) ^ (2 * s)) * Q (u ^ (s + 1) * x) (u ^ (s + 1) * y)) = 0 := by
        ext s
        have hnot : ¬ (2 * ((u ^ (s + 1) * x : ℝˣ) : ℝ) + ((u ^ (s + 1) * y : ℝˣ) : ℝ) ≠ 0 ∧
            2 * ((u ^ (s + 1) * x : ℝˣ) : ℝ) - ((u ^ (s + 1) * y : ℝˣ) : ℝ) ≠ 0) := by
          intro h
          apply hxy
          refine ⟨fun hp ↦ h.1 ?_, fun hm ↦ h.2 ?_⟩
          · have heq : 2 * ((u ^ (s + 1) * x : ℝˣ) : ℝ) + ((u ^ (s + 1) * y : ℝˣ) : ℝ) =
                ((u ^ (s + 1) : ℝˣ) : ℝ) * (2 * (x : ℝ) + (y : ℝ)) := by
              simp only [Units.val_mul]; ring
            rw [heq, hp, mul_zero]
          · have heq : 2 * ((u ^ (s + 1) * x : ℝˣ) : ℝ) - ((u ^ (s + 1) * y : ℝˣ) : ℝ) =
                ((u ^ (s + 1) : ℝˣ) : ℝ) * (2 * (x : ℝ) - (y : ℝ)) := by
              simp only [Units.val_mul]; ring
            rw [heq, hm, mul_zero]
        dsimp only [Q]
        rw [ite_eq_right hnot, mul_zero]
        rfl
      rw [hzero]
      exact summable_zero
  have hf : ∀ x y : ℝˣ,
      2 * (x : ℝ) + (y : ℝ) ≠ 0 →
      2 * (x : ℝ) - (y : ℝ) ≠ 0 →
      4 * realRatPow (piecewiseQuadWitness y) 2 2 -
        realRatPow (piecewiseQuadWitness x) 2 2 ≠ 0 →
      |diffOpReal 2 piecewiseQuadWitness x y| ≤ Q x y := by
    intro x y hplus hminus _
    dsimp only [Q]
    rw [ite_eq_left ⟨hplus, hminus⟩]
  obtain ⟨g, hg_lim, hg_rec, hg_scale, hg_bound, hg_uniq⟩ :=
    real_stability_general_of_not_four_dvd (by norm_num : 0 < 2) (by decide : ¬ 4 ∣ 2) Q hQ_sum
      piecewiseQuadWitness (fun x ↦ (piecewiseQuadWitness_pos x).ne') hf
  have hterm_eventually : ∀ x : ℝˣ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (1 / (3 : ℝ) ^ (2 * m)) * piecewiseQuadWitness (u ^ m * x) = 1 / (x : ℝ) ^ 2 := by
    intro x
    obtain ⟨N, hN⟩ := hsmall x
    refine ⟨N, fun m hm ↦ ?_⟩
    have hlt1 : |((u ^ m * x : ℝˣ) : ℝ)| < 1 := (hN m hm).trans (by norm_num)
    rw [piecewiseQuadWitness_def, ite_eq_left hlt1]
    have hval : ((u ^ m * x : ℝˣ) : ℝ) = (x : ℝ) / (3 : ℝ) ^ m := by
      simp only [u, u3, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
        coe_nzReal, inv_pow]
      ring
    rw [hval]
    have h3ne : (3 : ℝ) ^ m ≠ 0 := by positivity
    have hxne : (x : ℝ) ≠ 0 := x.ne_zero
    have h32 : (3 : ℝ) ^ (2 * m) = ((3 : ℝ) ^ m) ^ 2 := by rw [mul_comm 2 m, pow_mul]
    rw [h32]
    field_simp
  have hg_eq : g = fun x : ℝˣ ↦ 1 / (x : ℝ) ^ 2 := by
    ext x
    obtain ⟨N, hN⟩ := hterm_eventually x
    have hlim_x : Tendsto (fun m : ℕ ↦ (1 / (3 : ℝ) ^ (2 * m)) * piecewiseQuadWitness (u ^ m * x))
        atTop (nhds (1 / (x : ℝ) ^ 2)) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm ↦ (hN m hm).symm⟩)
    exact tendsto_nhds_unique (hg_lim x) hlim_x
  exact ⟨not_isReciprocalEqReal_piecewiseQuadWitness, hQ_sum, g, hg_eq, hg_lim, hg_rec,
    hg_scale, hg_bound, hg_uniq⟩

end Papers.arxiv_2206_03561
