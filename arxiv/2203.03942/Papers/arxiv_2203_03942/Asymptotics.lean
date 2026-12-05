module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Maciej Ulas, "On the
   Diophantine equation $\sigma_{2}(\overline{X}_{n})=\sigma_{n}(\overline{X}_{n})$",
   arXiv:2203.03942, https://arxiv.org/abs/2203.03942. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2203_03942.Defs
public import Papers.arxiv_2203_03942.Boundedness

/-!
# Asymptotic Bounds on $x_{n-2}$ and Infinite Families in $S_3(n)$

This module formalizes the asymptotic upper bounds on the third-last entry $x_{n-2}$ of solutions
$\overline{X}_n = (x_1, \dots, x_n) \in S(n)$ and the explicit polynomial families of solutions in
$S_3(n)$ from Section 2 of arXiv:2203.03942.

## Main declarations

* `rpow_ineq_of_third_last_ge`: the fundamental fractional-power inequality for $C > 0$ when
  $x_{n-2} \geq 1 + C(n-2)^{2/3}$.
* `third_last_le_one_add_floor`, `eq_three_of_third_last_eq_one_add_floor`, and
  `third_last_eq_one_add_floor_iff`: the sharp bound $x_{n-2} \leq 1 + \lfloor 2(n-2)^{2/3} \rfloor$
  with equality occurring only when $n = 3$ (achieved by $(3, 3, 3) \in S(3)$).
* `finite_n_third_last_gt_ceil` and `infinite_n_third_last_gt_ceil_of_lt`: finiteness of the set of
  $n \geq 3$ admitting $\overline{X}_n \in S(n)$ with $x_{n-2} > \lceil C(n-2)^{2/3} \rceil$ for
  $C > 2^{-1/3}$, together with infinitude for every $C < 2^{-1/3}$.
* `infinite_family_one_mem_solutionSetWith_three` and
  `infinite_family_two_mem_solutionSetWith_three`: the two explicit polynomial families of
  solutions in $S_3(n)$ from the Remark after Corollary  (with the second
  family's misprinted $k^5$-coefficient $-150$ corrected to $-160$ and sorted in non-decreasing
  order, alongside `family_two_paper_equation_ne` verifying the unadjusted polynomial identity).

## Source correspondence

* Section 2: Lemma , Corollary , and the following
  Remark in `main.tex` (arXiv:2203.03942).

## Formalization Notes

* In the Remark after Corollary  (`main.tex` lines 450–455, `arXiv:2203.03942`),
  the second polynomial family obtained by substituting $k \mapsto k - 1$ in the first family
  has $-160k^5$ misprinted as $-150k^5$ in $z$ and lists the three non-unit entries out of
  non-decreasing order (`family_two_paper_equation_ne`,
  `infinite_family_two_mem_solutionSetWith_three`).
-/

@[expose] public section

namespace Papers.arxiv_2203_03942

open Finset

/-! ### Fractional-power inequality for $x_{n-2}$ -/

private theorem rpow_cube_root_identities {m : ℝ} (hm : 0 < m) :
    let r : ℝ := m ^ ((1 : ℝ) / 3)
    0 < r ∧ r ^ 3 = m ∧ m ^ ((2 : ℝ) / 3) = r ^ 2 ∧
      m ^ (-(1 : ℝ) / 3) = r⁻¹ ∧ m ^ (-(2 : ℝ) / 3) = (r ^ 2)⁻¹ ∧ m ^ (-1 : ℝ) = (r ^ 3)⁻¹ := by
  intro r
  have hm0 : 0 ≤ m := le_of_lt hm
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hm _
  have hr3 : r ^ 3 = m := by
    dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]; norm_num
  have h23 : m ^ ((2 : ℝ) / 3) = r ^ 2 := by
    dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]; norm_num
  have hm13 : m ^ (-(1 : ℝ) / 3) = r⁻¹ := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hm0]
  have hm23 : m ^ (-(2 : ℝ) / 3) = (r ^ 2)⁻¹ := by
    rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hm0, h23]
  have hm1 : m ^ (-1 : ℝ) = (r ^ 3)⁻¹ := by rw [Real.rpow_neg_one, hr3]
  exact ⟨hr_pos, hr3, h23, hm13, hm23, hm1⟩

private theorem rhsFactor_real_bound {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℕ}
    (hx : x ∈ solutionSet n) :
    let m : ℝ := ((n - 2 : ℕ) : ℝ)
    let p : ℝ := (esymmTuple (initTuple x) (n - 2) : ℝ)
    let s₁ : ℝ := (esymmTuple (initTuple x) 1 : ℝ)
    let f : ℝ := (rhsFactor n (initTuple x) : ℝ)
    1 ≤ m ∧ 2 ≤ p ∧ (x ⟨n - 3, by omega⟩ : ℝ) ≤ p ∧
      (x ⟨n - 2, by omega⟩ : ℝ) * (p - 1) ≤ s₁ + Real.sqrt f ∧
      s₁ ≤ (p - 1) + m ∧
      f ≤ ((p - 1) + m) ^ 2 + ((m - 1) * m / 2 + (m - 1) * (p - 1)) * (p - 1) := by
  intro m p s₁ f
  have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast (show 1 ≤ n - 2 by omega)
  have hp2_nat : 2 ≤ esymmTuple (initTuple x) (n - 2) :=
    two_le_esymmTuple_init_of_mem_solutionSet hn hx
  have hp2 : 2 ≤ p := by dsimp [p]; exact_mod_cast hp2_nat
  have hap : (x ⟨n - 3, by omega⟩ : ℝ) ≤ p := by
    have hnat : x ⟨n - 3, by omega⟩ ≤ esymmTuple (initTuple x) (n - 2) := by
      rw [esymmTuple_self]
      exact Finset.single_le_prod (f := initTuple x) (fun j _ ↦ hx.1 ⟨j.1, by omega⟩)
        (Finset.mem_univ ⟨n - 3, by omega⟩)
    dsimp [p]; exact_mod_cast hnat
  rcases exists_divisors_of_mem_solutionSet hn hx with ⟨d₁, d₂, _, _, hd12, hdprod, heq1, _⟩
  have hd1_sq : (d₁ : ℝ) ^ 2 ≤ f := by
    have hnat : d₁ ^ 2 ≤ rhsFactor n (initTuple x) :=
      calc
        d₁ ^ 2 = d₁ * d₁ := sq d₁
        _ ≤ d₁ * d₂ := Nat.mul_le_mul_left d₁ hd12
        _ = rhsFactor n (initTuple x) := hdprod
    dsimp [f]; exact_mod_cast hnat
  have hd1_sqrt : (d₁ : ℝ) ≤ Real.sqrt f := Real.le_sqrt_of_sq_le hd1_sq
  have hb_mul : (x ⟨n - 2, by omega⟩ : ℝ) * (p - 1) ≤ s₁ + Real.sqrt f := by
    have hcast : ((x ⟨n - 2, by omega⟩ * (esymmTuple (initTuple x) (n - 2) - 1) : ℕ) : ℝ) =
        ((esymmTuple (initTuple x) 1 + d₁ : ℕ) : ℝ) := by exact_mod_cast heq1
    push_cast [Nat.cast_sub (by omega : 1 ≤ esymmTuple (initTuple x) (n - 2))] at hcast
    dsimp [p, s₁]; linarith
  rcases esymm_init_le_of_mem_solutionSet hn hx with ⟨hs1_nat, hs2_nat⟩
  have hm_sub3 : ((n - 3 : ℕ) : ℝ) = m - 1 := by
    have hcast : ((n - 3 + 1 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) := by
      exact_mod_cast (show n - 3 + 1 = n - 2 by omega)
    push_cast at hcast; dsimp [m]; linarith
  have hs1_bound : s₁ ≤ (p - 1) + m := by
    have hcast : s₁ ≤ ((n - 3 : ℕ) : ℝ) + p := by dsimp [s₁, p]; exact_mod_cast hs1_nat
    linarith
  have h2s2_nat : 2 * esymmTuple (initTuple x) 2 ≤
      (n - 3) * (n - 2) + 2 * (n - 3) * (esymmTuple (initTuple x) (n - 2) - 1) := by
    have h2c : 2 * (n - 3).choose 2 = (n - 3) * (n - 4) := by
      rw [Nat.choose_two_right,
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self _)),
        show n - 3 - 1 = n - 4 by omega]
    have hp_eq : esymmTuple (initTuple x) (n - 2) =
        (esymmTuple (initTuple x) (n - 2) - 1) + 1 := by omega
    have hsub_id : (n - 3) * (n - 4) + 2 * (n - 3) = (n - 3) * (n - 2) := by
      rcases eq_or_lt_of_le hn with rfl | hn4
      · norm_num
      · have hsub42 : (n - 4) + 2 = n - 2 := by omega
        calc
          (n - 3) * (n - 4) + 2 * (n - 3) = (n - 3) * ((n - 4) + 2) := by ring
          _ = (n - 3) * (n - 2) := by rw [hsub42]
    calc
      2 * esymmTuple (initTuple x) 2
          ≤ 2 * ((n - 3).choose 2 + (n - 3) * esymmTuple (initTuple x) (n - 2)) :=
            Nat.mul_le_mul_left 2 hs2_nat
      _ = 2 * (n - 3).choose 2 + 2 * (n - 3) * ((esymmTuple (initTuple x) (n - 2) - 1) + 1) := by
            rw [← hp_eq]; ring
      _ = (n - 3) * (n - 2) + 2 * (n - 3) * (esymmTuple (initTuple x) (n - 2) - 1) := by
            rw [h2c, ← hsub_id]; ring
  have hs2_bound : (esymmTuple (initTuple x) 2 : ℝ) ≤ (m - 1) * m / 2 + (m - 1) * (p - 1) := by
    have hcast : (2 : ℝ) * (esymmTuple (initTuple x) 2 : ℝ) ≤
        ((n - 3 : ℕ) : ℝ) * m + 2 * ((n - 3 : ℕ) : ℝ) * (p - 1) := by
      have h' : ((2 * esymmTuple (initTuple x) 2 : ℕ) : ℝ) ≤
          (((n - 3) * (n - 2) + 2 * (n - 3) * (esymmTuple (initTuple x) (n - 2) - 1) : ℕ) : ℝ) := by
        exact_mod_cast h2s2_nat
      push_cast [Nat.cast_sub (by omega : 1 ≤ esymmTuple (initTuple x) (n - 2))] at h'
      exact h'
    rw [hm_sub3] at hcast; linarith
  have hf_eq : f = s₁ ^ 2 + (esymmTuple (initTuple x) 2 : ℝ) * (p - 1) := by
    have hcast : f = ((esymmTuple (initTuple x) 1 ^ 2 +
        esymmTuple (initTuple x) 2 * (esymmTuple (initTuple x) (n - 2) - 1) : ℕ) : ℝ) := by
      dsimp [f]; rw [rhsFactor_def]
    push_cast [Nat.cast_sub (by omega : 1 ≤ esymmTuple (initTuple x) (n - 2))] at hcast
    exact hcast
  have hp1_nonneg : 0 ≤ p - 1 := by linarith
  have hs1_nonneg : 0 ≤ s₁ := Nat.cast_nonneg _
  have hf_bound : f ≤ ((p - 1) + m) ^ 2 + ((m - 1) * m / 2 + (m - 1) * (p - 1)) * (p - 1) := by
    rw [hf_eq]
    have hsq : s₁ ^ 2 ≤ ((p - 1) + m) ^ 2 := by nlinarith
    have hmul : (esymmTuple (initTuple x) 2 : ℝ) * (p - 1) ≤
        ((m - 1) * m / 2 + (m - 1) * (p - 1)) * (p - 1) :=
      mul_le_mul_of_nonneg_right hs2_bound hp1_nonneg
    linarith
  exact ⟨hm1, hp2, hap, hb_mul, hs1_bound, hf_bound⟩

/-- Lemma : for $n \geq 3$, $\overline{X}_n \in S(n)$, and $C > 0$, if
$x_{n-2} \geq 1 + C(n-2)^{2/3}$, then
$C \leq \frac{1}{C}(n-2)^{-1/3} + \sqrt{\frac{3}{2C}(n-2)^{-1} + \frac{1}{C^2}(n-2)^{-2/3} +
(n-2)^{-1/3} + \frac{1}{2C}}$. -/
theorem rpow_ineq_of_third_last_ge {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℕ}
    (hx : x ∈ solutionSet n) {C : ℝ} (hC : 0 < C)
    (hle : 1 + C * ((n - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤ (x ⟨n - 3, by omega⟩ : ℝ)) :
    C ≤ (1 / C) * ((n - 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) +
      Real.sqrt ((3 / (2 * C)) * ((n - 2 : ℕ) : ℝ) ^ (-1 : ℝ) +
        (1 / C ^ 2) * ((n - 2 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3) +
        ((n - 2 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) + 1 / (2 * C)) := by
  set m : ℝ := ((n - 2 : ℕ) : ℝ)
  set p : ℝ := (esymmTuple (initTuple x) (n - 2) : ℝ)
  set s₁ : ℝ := (esymmTuple (initTuple x) 1 : ℝ)
  set f : ℝ := (rhsFactor n (initTuple x) : ℝ)
  set a : ℝ := (x ⟨n - 3, by omega⟩ : ℝ)
  set b : ℝ := (x ⟨n - 2, by omega⟩ : ℝ)
  rcases rhsFactor_real_bound hn hx with ⟨hm1, hp2, hap, hb_mul, hs1_bound, hf_bound⟩
  have hm_pos : 0 < m := by linarith
  rcases rpow_cube_root_identities hm_pos with ⟨hr_pos, hr3, h23, hm13, hm23, hm1'⟩
  set r : ℝ := m ^ ((1 : ℝ) / 3)
  have hab : a ≤ b := by
    have hidx : (⟨n - 3, by omega⟩ : Fin n) ≤ ⟨n - 2, by omega⟩ := by simp only [Fin.le_def]; omega
    exact Nat.cast_le.mpr (hx.2.1 hidx)
  have hp1_pos : 0 < p - 1 := by linarith
  have hb_le : b ≤ (s₁ + Real.sqrt f) / (p - 1) := (le_div_iff₀ hp1_pos).mpr hb_mul
  have hs1_div : s₁ / (p - 1) ≤ 1 + m / (p - 1) := by
    rw [div_le_iff₀ hp1_pos]
    have hring : (1 + m / (p - 1)) * (p - 1) = (p - 1) + m := by field_simp [ne_of_gt hp1_pos]
    linarith
  have hf_div :
      f / (p - 1) ^ 2 ≤ (1 + m / (p - 1)) ^ 2 + ((m - 1) / 2) * (m / (p - 1)) + (m - 1) := by
    rw [div_le_iff₀ (sq_pos_of_pos hp1_pos)]
    have hring : ((1 + m / (p - 1)) ^ 2 + ((m - 1) / 2) * (m / (p - 1)) + (m - 1)) * (p - 1) ^ 2 =
        ((p - 1) + m) ^ 2 + ((m - 1) * m / 2 + (m - 1) * (p - 1)) * (p - 1) := by
      field_simp [ne_of_gt hp1_pos]; ring
    linarith
  have hsqrt_div : Real.sqrt f / (p - 1) ≤
      Real.sqrt ((1 + m / (p - 1)) ^ 2 + ((m - 1) / 2) * (m / (p - 1)) + (m - 1)) := by
    have hsq : p - 1 = Real.sqrt ((p - 1) ^ 2) := (Real.sqrt_sq (le_of_lt hp1_pos)).symm
    calc
      Real.sqrt f / (p - 1) = Real.sqrt f / Real.sqrt ((p - 1) ^ 2) :=
          congrArg (Real.sqrt f / ·) hsq
      _ = Real.sqrt (f / (p - 1) ^ 2) := (Real.sqrt_div (Nat.cast_nonneg _) ((p - 1) ^ 2)).symm
      _ ≤ Real.sqrt ((1 + m / (p - 1)) ^ 2 + ((m - 1) / 2) * (m / (p - 1)) + (m - 1)) :=
          Real.sqrt_le_sqrt hf_div
  have hCr2_pos : 0 < C * r ^ 2 := by positivity
  have hCr2_le_p1 : C * r ^ 2 ≤ p - 1 := by rw [h23] at hle; linarith
  have hmp1_le : m / (p - 1) ≤ r / C := by
    calc
      m / (p - 1) ≤ m / (C * r ^ 2) :=
          div_le_div_of_nonneg_left (le_of_lt hm_pos) hCr2_pos hCr2_le_p1
      _ = r ^ 3 / (C * r ^ 2) := by rw [hr3]
      _ = r / C := by field_simp [ne_of_gt hC, ne_of_gt hr_pos]
  have hrad_le : (1 + m / (p - 1)) ^ 2 + ((m - 1) / 2) * (m / (p - 1)) + (m - 1) ≤
      (3 / (2 * C)) * r + (1 / C ^ 2) * r ^ 2 + r ^ 3 + (1 / (2 * C)) * r ^ 4 := by
    have hm1_nonneg : 0 ≤ (m - 1) / 2 := by linarith
    have hmp1_nonneg : 0 ≤ m / (p - 1) := div_nonneg (le_of_lt hm_pos) (le_of_lt hp1_pos)
    have hsq : (1 + m / (p - 1)) ^ 2 ≤ (1 + r / C) ^ 2 := by nlinarith
    have hmid : ((m - 1) / 2) * (m / (p - 1)) ≤ ((m - 1) / 2) * (r / C) :=
      mul_le_mul_of_nonneg_left hmp1_le hm1_nonneg
    have hstep : (1 + m / (p - 1)) ^ 2 + ((m - 1) / 2) * (m / (p - 1)) + (m - 1) ≤
        (1 + r / C) ^ 2 + ((m - 1) / 2) * (r / C) + (m - 1) := by linarith
    have hid : (1 + r / C) ^ 2 + ((r ^ 3 - 1) / 2) * (r / C) + (r ^ 3 - 1) =
        (3 / (2 * C)) * r + (1 / C ^ 2) * r ^ 2 + r ^ 3 + (1 / (2 * C)) * r ^ 4 := by
      field_simp [ne_of_gt hC]; ring
    rw [← hr3] at hstep ⊢
    linarith
  have ha_ub : a ≤ 1 + r / C +
      Real.sqrt ((3 / (2 * C)) * r + (1 / C ^ 2) * r ^ 2 + r ^ 3 + (1 / (2 * C)) * r ^ 4) := by
    have hsplit : (s₁ + Real.sqrt f) / (p - 1) = s₁ / (p - 1) + Real.sqrt f / (p - 1) :=
      add_div _ _ _
    have hsqrt2 := Real.sqrt_le_sqrt hrad_le
    linarith
  have hCr2_ub : C * r ^ 2 ≤ r / C +
      Real.sqrt ((3 / (2 * C)) * r + (1 / C ^ 2) * r ^ 2 + r ^ 3 + (1 / (2 * C)) * r ^ 4) := by
    rw [h23] at hle; linarith
  have hdiv_r2 : C ≤ (r / C +
      Real.sqrt ((3 / (2 * C)) * r + (1 / C ^ 2) * r ^ 2 + r ^ 3 +
        (1 / (2 * C)) * r ^ 4)) / r ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hr_pos)).mpr hCr2_ub
  have hterm1 : (r / C) / r ^ 2 = (1 / C) * r⁻¹ := by
    field_simp [ne_of_gt hC, ne_of_gt hr_pos]
  have hterm2 :
      Real.sqrt ((3 / (2 * C)) * r + (1 / C ^ 2) * r ^ 2 + r ^ 3 + (1 / (2 * C)) * r ^ 4) / r ^ 2 =
      Real.sqrt ((3 / (2 * C)) * (r ^ 3)⁻¹ + (1 / C ^ 2) * (r ^ 2)⁻¹ + r⁻¹ + 1 / (2 * C)) := by
    set Q : ℝ := (3 / (2 * C)) * r + (1 / C ^ 2) * r ^ 2 + r ^ 3 + (1 / (2 * C)) * r ^ 4
    have hr4 : r ^ 2 = Real.sqrt (r ^ 4) := by
      have : r ^ 4 = (r ^ 2) ^ 2 := by ring
      rw [this, Real.sqrt_sq (sq_nonneg r)]
    have hnonneg : 0 ≤ Q := by dsimp [Q]; positivity
    calc
      Real.sqrt Q / r ^ 2 = Real.sqrt Q / Real.sqrt (r ^ 4) := congrArg (Real.sqrt Q / ·) hr4
      _ = Real.sqrt (Q / r ^ 4) := (Real.sqrt_div hnonneg (r ^ 4)).symm
      _ = Real.sqrt ((3 / (2 * C)) * (r ^ 3)⁻¹ + (1 / C ^ 2) * (r ^ 2)⁻¹ + r⁻¹ + 1 / (2 * C)) := by
          congr 1; dsimp [Q]; field_simp [ne_of_gt hC, ne_of_gt hr_pos]
  rw [add_div, hterm1, hterm2, ← hm13, ← hm23, ← hm1'] at hdiv_r2
  exact hdiv_r2

/-! ### Sharp upper bound $x_{n-2} \leq 1 + \lfloor 2(n-2)^{2/3} \rfloor$ and equality case -/

private theorem not_rpow_ineq_of_lower_bounds {m C c₀ r₀ : ℝ} (hm : 0 < m) (hc₀ : 0 < c₀)
    (hr₀ : 0 < r₀) (hC : c₀ ≤ C) (hr : r₀ ≤ m ^ ((1 : ℝ) / 3))
    (hstrict : (1 / c₀) * r₀⁻¹ + Real.sqrt ((3 / (2 * c₀)) * (r₀ ^ 3)⁻¹ +
        (1 / c₀ ^ 2) * (r₀ ^ 2)⁻¹ + r₀⁻¹ + 1 / (2 * c₀)) < c₀) :
    ¬ (C ≤ (1 / C) * m ^ (-(1 : ℝ) / 3) +
      Real.sqrt ((3 / (2 * C)) * m ^ (-1 : ℝ) + (1 / C ^ 2) * m ^ (-(2 : ℝ) / 3) +
        m ^ (-(1 : ℝ) / 3) + 1 / (2 * C))) := by
  intro hineq
  rcases rpow_cube_root_identities hm with ⟨hr_pos, _, _, hm13, hm23, hm1'⟩
  set r : ℝ := m ^ ((1 : ℝ) / 3)
  have hC_pos : 0 < C := lt_of_lt_of_le hc₀ hC
  have hrinv : r⁻¹ ≤ r₀⁻¹ := inv_anti₀ hr₀ hr
  have hr2inv : (r ^ 2)⁻¹ ≤ (r₀ ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hr₀) (pow_le_pow_left₀ (le_of_lt hr₀) hr 2)
  have hr3inv : (r ^ 3)⁻¹ ≤ (r₀ ^ 3)⁻¹ :=
    inv_anti₀ (pow_pos hr₀ 3) (pow_le_pow_left₀ (le_of_lt hr₀) hr 3)
  have h1C : 1 / C ≤ 1 / c₀ := one_div_le_one_div_of_le hc₀ hC
  have h1C2 : 1 / C ^ 2 ≤ 1 / c₀ ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hc₀) (pow_le_pow_left₀ (le_of_lt hc₀) hC 2)
  have h32C : 3 / (2 * C) ≤ 3 / (2 * c₀) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have h12C : 1 / (2 * C) ≤ 1 / (2 * c₀) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have ht1 : (1 / C) * r⁻¹ ≤ (1 / c₀) * r₀⁻¹ :=
    mul_le_mul h1C hrinv (inv_nonneg.mpr (le_of_lt hr_pos)) (by positivity)
  have hrad : (3 / (2 * C)) * (r ^ 3)⁻¹ + (1 / C ^ 2) * (r ^ 2)⁻¹ + r⁻¹ + 1 / (2 * C) ≤
      (3 / (2 * c₀)) * (r₀ ^ 3)⁻¹ + (1 / c₀ ^ 2) * (r₀ ^ 2)⁻¹ + r₀⁻¹ + 1 / (2 * c₀) := by
    have ha : (3 / (2 * C)) * (r ^ 3)⁻¹ ≤ (3 / (2 * c₀)) * (r₀ ^ 3)⁻¹ :=
      mul_le_mul h32C hr3inv (inv_nonneg.mpr (pow_nonneg (le_of_lt hr_pos) 3)) (by positivity)
    have hb : (1 / C ^ 2) * (r ^ 2)⁻¹ ≤ (1 / c₀ ^ 2) * (r₀ ^ 2)⁻¹ :=
      mul_le_mul h1C2 hr2inv (inv_nonneg.mpr (sq_nonneg r)) (by positivity)
    linarith
  have ht2 := Real.sqrt_le_sqrt hrad
  rw [hm13, hm23, hm1'] at hineq
  linarith

private theorem le_rpow_one_third (m q : ℝ) (hq : 0 ≤ q) (hq3 : q ^ 3 ≤ m) :
    q ≤ m ^ ((1 : ℝ) / 3) := by
  have hpow := Real.rpow_le_rpow (pow_nonneg hq 3) hq3 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
  rw [← Real.rpow_natCast q 3, ← Real.rpow_mul hq] at hpow
  norm_num at hpow
  exact hpow

private theorem rpow_one_third_le (m q : ℝ) (hm : 0 ≤ m) (hq : 0 ≤ q) (hm3 : m ≤ q ^ 3) :
    m ^ ((1 : ℝ) / 3) ≤ q := by
  have hpow := Real.rpow_le_rpow hm hm3 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
  rw [← Real.rpow_natCast q 3, ← Real.rpow_mul hq] at hpow
  norm_num at hpow
  exact hpow

private theorem floor_two_mul_one_rpow :
    ⌊2 * ((3 - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)⌋₊ = 2 := by
  have h1 : ((3 - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = 1 := by norm_num
  rw [h1, mul_one, ← Nat.cast_two, Nat.floor_natCast]

/-- Corollary  (upper bound): for $n \geq 3$ and $\overline{X}_n \in S(n)$,
$x_{n-2} \leq 1 + \lfloor 2(n-2)^{2/3} \rfloor$. -/
theorem third_last_le_one_add_floor {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℕ}
    (hx : x ∈ solutionSet n) :
    x ⟨n - 3, by omega⟩ ≤ 1 + ⌊2 * ((n - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)⌋₊ := by
  by_contra hlt
  push Not at hlt
  set m : ℝ := ((n - 2 : ℕ) : ℝ)
  have hm_pos : 0 < m := by dsimp [m]; exact_mod_cast (show 1 ≤ n - 2 by omega)
  rcases eq_or_lt_of_le hn with rfl | hn4
  · have hfl := floor_two_mul_one_rpow
    have hm1 : m = 1 := by dsimp [m]; norm_num
    have hge4 : 1 + (3 : ℝ) * m ^ ((2 : ℝ) / 3) ≤ (x ⟨0, by omega⟩ : ℝ) := by
      have hx_gt : 3 < x ⟨0, by omega⟩ := by
        change 1 + ⌊2 * ((3 - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)⌋₊ < x ⟨0, by omega⟩ at hlt
        omega
      have hx4 : (4 : ℝ) ≤ (x ⟨0, by omega⟩ : ℝ) := by
        exact_mod_cast (show 4 ≤ x ⟨0, by omega⟩ by omega)
      rw [hm1, Real.one_rpow]; linarith
    have hineq := rpow_ineq_of_third_last_ge (by omega : 3 ≤ 3) hx (by norm_num : (0 : ℝ) < 3) hge4
    exact not_rpow_ineq_of_lower_bounds hm_pos (by norm_num) (by norm_num) (le_refl 3)
      (le_rpow_one_third m 1 (by norm_num) (by rw [hm1]; norm_num))
      (by
        have hsq : Real.sqrt ((3 / (2 * (3 : ℝ))) * ((1 : ℝ) ^ 3)⁻¹ +
            (1 / 3 ^ 2) * ((1 : ℝ) ^ 2)⁻¹ + (1 : ℝ)⁻¹ + 1 / (2 * 3)) < 3 - 1 / 3 := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith) hineq
  · have hge2 : 1 + (2 : ℝ) * m ^ ((2 : ℝ) / 3) ≤ (x ⟨n - 3, by omega⟩ : ℝ) := by
      have hnat : (2 + ⌊2 * m ^ ((2 : ℝ) / 3)⌋₊ : ℝ) ≤ (x ⟨n - 3, by omega⟩ : ℝ) := by
        exact_mod_cast (show 2 + ⌊2 * m ^ ((2 : ℝ) / 3)⌋₊ ≤ x ⟨n - 3, by omega⟩ by omega)
      have hfl := Nat.lt_floor_add_one (2 * m ^ ((2 : ℝ) / 3))
      linarith
    have hineq := rpow_ineq_of_third_last_ge hn hx (by norm_num : (0 : ℝ) < 2) hge2
    have hm2 : (2 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast (show 2 ≤ n - 2 by omega)
    exact not_rpow_ineq_of_lower_bounds hm_pos (by norm_num) (by norm_num) (le_refl 2)
      (le_rpow_one_third m (5 / 4) (by norm_num) (by norm_num; linarith))
      (by
        have hsq : Real.sqrt ((3 / (2 * (2 : ℝ))) * ((5 / 4 : ℝ) ^ 3)⁻¹ +
            (1 / 2 ^ 2) * ((5 / 4 : ℝ) ^ 2)⁻¹ + (5 / 4 : ℝ)⁻¹ + 1 / (2 * 2)) < 3 / 2 := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith) hineq

/-- Corollary  (equality case): for $n \geq 3$ and $\overline{X}_n \in S(n)$,
equality $x_{n-2} = 1 + \lfloor 2(n-2)^{2/3} \rfloor$ holds only if $n = 3$. -/
theorem eq_three_of_third_last_eq_one_add_floor {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℕ}
    (hx : x ∈ solutionSet n)
    (heq : x ⟨n - 3, by omega⟩ = 1 + ⌊2 * ((n - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)⌋₊) :
    n = 3 := by
  by_contra hne
  set m : ℝ := ((n - 2 : ℕ) : ℝ)
  have hm_pos : 0 < m := by dsimp [m]; exact_mod_cast (show 1 ≤ n - 2 by omega)
  rcases rpow_cube_root_identities hm_pos with ⟨hr_pos, hr3, h23, _, _, _⟩
  set r : ℝ := m ^ ((1 : ℝ) / 3)
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
  set C : ℝ := (⌊2 * m ^ ((2 : ℝ) / 3)⌋₊ : ℝ) / r ^ 2
  have hx_eq_C : 1 + C * m ^ ((2 : ℝ) / 3) = (x ⟨n - 3, by omega⟩ : ℝ) := by
    have hcast : (x ⟨n - 3, by omega⟩ : ℝ) = 1 + (⌊2 * m ^ ((2 : ℝ) / 3)⌋₊ : ℝ) := by
      exact_mod_cast heq
    dsimp [C]
    rw [hcast, h23, div_mul_cancel₀ _ (ne_of_gt hr2_pos)]
  rcases eq_or_lt_of_le (show 4 ≤ n by omega) with rfl | hn5
  · have hm2 : m = 2 := by dsimp [m]
    have hr_lo : (5 / 4 : ℝ) ≤ r :=
      le_rpow_one_third m (5 / 4) (by norm_num) (by rw [hm2]; norm_num)
    have hr_hi : r ≤ (63 / 50 : ℝ) :=
      rpow_one_third_le m (63 / 50) (le_of_lt hm_pos) (by norm_num) (by rw [hm2]; norm_num)
    have hfl3 : (3 : ℝ) ≤ (⌊2 * m ^ ((2 : ℝ) / 3)⌋₊ : ℝ) := by
      have h3le : (3 : ℝ) ≤ 2 * m ^ ((2 : ℝ) / 3) := by rw [h23]; nlinarith
      exact_mod_cast Nat.le_floor h3le
    have hC_lo : (47 / 25 : ℝ) ≤ C := by
      dsimp [C]
      calc
        (47 / 25 : ℝ) ≤ 3 / (63 / 50 : ℝ) ^ 2 := by norm_num
        _ ≤ 3 / r ^ 2 := div_le_div_of_nonneg_left (by norm_num) hr2_pos
            (pow_le_pow_left₀ (le_of_lt hr_pos) hr_hi 2)
        _ ≤ (⌊2 * m ^ ((2 : ℝ) / 3)⌋₊ : ℝ) / r ^ 2 :=
            div_le_div_of_nonneg_right hfl3 (le_of_lt hr2_pos)
    have hineq := rpow_ineq_of_third_last_ge (by omega : 3 ≤ 4) hx
      (lt_of_lt_of_le (by norm_num) hC_lo) (le_of_eq hx_eq_C)
    exact not_rpow_ineq_of_lower_bounds hm_pos (by norm_num) (by norm_num) hC_lo hr_lo
      (by
        have hsq : Real.sqrt ((3 / (2 * (47 / 25 : ℝ))) * ((5 / 4 : ℝ) ^ 3)⁻¹ +
            (1 / (47 / 25 : ℝ) ^ 2) * ((5 / 4 : ℝ) ^ 2)⁻¹ + (5 / 4 : ℝ)⁻¹ +
            1 / (2 * (47 / 25))) < 14 / 10 := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith) hineq
  · rcases eq_or_lt_of_le (show 5 ≤ n by omega) with rfl | hn6
    · have hm3 : m = 3 := by dsimp [m]
      have hr_lo : (36 / 25 : ℝ) ≤ r :=
        le_rpow_one_third m (36 / 25) (by norm_num) (by rw [hm3]; norm_num)
      have hr_hi : r ≤ (29 / 20 : ℝ) :=
        rpow_one_third_le m (29 / 20) (le_of_lt hm_pos) (by norm_num) (by rw [hm3]; norm_num)
      have hfl4 : (4 : ℝ) ≤ (⌊2 * m ^ ((2 : ℝ) / 3)⌋₊ : ℝ) := by
        have h4le : (4 : ℝ) ≤ 2 * m ^ ((2 : ℝ) / 3) := by rw [h23]; nlinarith
        exact_mod_cast Nat.le_floor h4le
      have hC_lo : (19 / 10 : ℝ) ≤ C := by
        dsimp [C]
        calc
          (19 / 10 : ℝ) ≤ 4 / (29 / 20 : ℝ) ^ 2 := by norm_num
          _ ≤ 4 / r ^ 2 := div_le_div_of_nonneg_left (by norm_num) hr2_pos
              (pow_le_pow_left₀ (le_of_lt hr_pos) hr_hi 2)
          _ ≤ (⌊2 * m ^ ((2 : ℝ) / 3)⌋₊ : ℝ) / r ^ 2 :=
              div_le_div_of_nonneg_right hfl4 (le_of_lt hr2_pos)
      have hineq := rpow_ineq_of_third_last_ge (by omega : 3 ≤ 5) hx
        (lt_of_lt_of_le (by norm_num) hC_lo) (le_of_eq hx_eq_C)
      exact not_rpow_ineq_of_lower_bounds hm_pos (by norm_num) (by norm_num) hC_lo hr_lo
        (by
          have hsq : Real.sqrt ((3 / (2 * (19 / 10 : ℝ))) * ((36 / 25 : ℝ) ^ 3)⁻¹ +
              (1 / (19 / 10 : ℝ) ^ 2) * ((36 / 25 : ℝ) ^ 2)⁻¹ + (36 / 25 : ℝ)⁻¹ +
              1 / (2 * (19 / 10))) < 14 / 10 := by
            rw [Real.sqrt_lt' (by norm_num)]; norm_num
          linarith) hineq
    · have hm4 : (4 : ℝ) ≤ m := by dsimp [m]; exact_mod_cast (show 4 ≤ n - 2 by omega)
      have hr_lo : (19 / 12 : ℝ) ≤ r :=
        le_rpow_one_third m (19 / 12) (by norm_num) (by norm_num; linarith)
      have hfl_gt : 2 * r ^ 2 - 1 ≤ (⌊2 * m ^ ((2 : ℝ) / 3)⌋₊ : ℝ) := by
        rw [h23]; linarith [Nat.lt_floor_add_one (2 * r ^ 2)]
      have hC_lo : (8 / 5 : ℝ) ≤ C := by
        dsimp [C]
        have hr2_ge : (19 / 12 : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr_lo 2
        have hr2_inv : (r ^ 2)⁻¹ ≤ ((19 / 12 : ℝ) ^ 2)⁻¹ := inv_anti₀ (by norm_num) hr2_ge
        have hsub_div : (2 * r ^ 2 - 1) / r ^ 2 = 2 - (r ^ 2)⁻¹ := by
          field_simp [ne_of_gt hr2_pos]
        calc
          (8 / 5 : ℝ) ≤ 2 - ((19 / 12 : ℝ) ^ 2)⁻¹ := by norm_num
          _ ≤ 2 - (r ^ 2)⁻¹ := sub_le_sub_left hr2_inv 2
          _ = (2 * r ^ 2 - 1) / r ^ 2 := hsub_div.symm
          _ ≤ (⌊2 * m ^ ((2 : ℝ) / 3)⌋₊ : ℝ) / r ^ 2 :=
              div_le_div_of_nonneg_right hfl_gt (le_of_lt hr2_pos)
      have hineq := rpow_ineq_of_third_last_ge hn hx
        (lt_of_lt_of_le (by norm_num) hC_lo) (le_of_eq hx_eq_C)
      exact not_rpow_ineq_of_lower_bounds hm_pos (by norm_num) (by norm_num) hC_lo hr_lo
        (by
          have hsq : Real.sqrt ((3 / (2 * (8 / 5 : ℝ))) * ((19 / 12 : ℝ) ^ 3)⁻¹ +
              (1 / (8 / 5 : ℝ) ^ 2) * ((19 / 12 : ℝ) ^ 2)⁻¹ + (19 / 12 : ℝ)⁻¹ +
              1 / (2 * (8 / 5))) < 12 / 10 := by
            rw [Real.sqrt_lt' (by norm_num)]; norm_num
          linarith) hineq

/-- Equivalence characterizing equality in `third_last_le_one_add_floor`: for $n \geq 3$ and
$\overline{X}_n \in S(n)$, $x_{n-2} = 1 + \lfloor 2(n-2)^{2/3} \rfloor$ if and only if
$n = 3$ and $x_1 = 3$. -/
theorem third_last_eq_one_add_floor_iff {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℕ}
    (hx : x ∈ solutionSet n) :
    x ⟨n - 3, by omega⟩ = 1 + ⌊2 * ((n - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)⌋₊ ↔
      n = 3 ∧ x ⟨0, by omega⟩ = 3 := by
  constructor
  · intro heq
    have hn3 := eq_three_of_third_last_eq_one_add_floor hn hx heq
    subst hn3
    have hfl := floor_two_mul_one_rpow
    have hx0 : x ⟨3 - 3, by omega⟩ = x ⟨0, by omega⟩ := rfl
    refine ⟨rfl, by omega⟩
  · rintro ⟨rfl, hx0⟩
    have hfl := floor_two_mul_one_rpow
    have hx0' : x ⟨3 - 3, by omega⟩ = x ⟨0, by omega⟩ := rfl
    omega

/-- Sharpness witness at $n = 3$: the tuple $(3, 3, 3)$ belongs to $S(3)$ and attains equality
$x_{n-2} = 1 + \lfloor 2(n-2)^{2/3} \rfloor = 3$. -/
theorem tuple3_three_mem_solutionSet :
    tuple3 3 3 3 3 ∈ solutionSet 3 ∧
      (tuple3 3 3 3 3) ⟨3 - 3, by omega⟩ = 1 + ⌊2 * ((3 - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)⌋₊ := by
  have h0 : tuple3 3 3 3 3 0 = 3 := tuple3_apply_third_last (by omega)
  have h1 : tuple3 3 3 3 3 1 = 3 := tuple3_apply_second_last (by omega)
  have h2 : tuple3 3 3 3 3 2 = 3 := tuple3_apply_last (by omega)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro j; fin_cases j <;> simp [h0, h1, h2]
  · intro j k hjk; fin_cases j <;> fin_cases k <;> simp_all
  · rw [esymmTuple_tuple3_two (by omega), esymmTuple_tuple3_self (by omega)]; norm_num
  · rw [tuple3_apply_third_last (by omega), floor_two_mul_one_rpow]

/-! ### Finiteness of $n$ with $x_{n-2} > \lceil C(n-2)^{2/3} \rceil$ for $C > 2^{-1/3}$ -/

/-- Corollary  (finiteness): for every real number $C > 2^{-1/3}$, there are only
finitely many $n \geq 3$ admitting a solution $\overline{X}_n \in S(n)$ with
$x_{n-2} > \lceil C(n-2)^{2/3} \rceil$. -/
theorem finite_n_third_last_gt_ceil {C : ℝ} (hC : (2 : ℝ) ^ (-(1 : ℝ) / 3) < C) :
    {n : ℕ | ∃ (hn : 3 ≤ n), ∃ x ∈ solutionSet n,
      ⌈C * ((n - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)⌉₊ < x ⟨n - 3, by omega⟩}.Finite := by
  have h2m13_pos : (0 : ℝ) < (2 : ℝ) ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hC_pos : 0 < C := lt_trans h2m13_pos hC
  have h2C_lt : 1 / (2 * C) < C ^ 2 := by
    have hpow : ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3 < C ^ 3 :=
      pow_lt_pow_left₀ hC (le_of_lt h2m13_pos) (by omega)
    have h2cube : ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ 3 = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [Real.rpow_neg_one]
    rw [h2cube] at hpow
    have hmul : (1 / 2 : ℝ) < 2 * C * C ^ 2 := by linarith [show C ^ 3 = C * C ^ 2 by ring]
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * C)).mpr (by linarith)
  set s : ℝ := Real.sqrt (1 / (2 * C))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_lt_C : s < C := (Real.sqrt_lt' hC_pos).mpr h2C_lt
  set δ : ℝ := C - s
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  set A : ℝ := 3 / (2 * C) + 1 / C ^ 2 + 1
  have hA_pos : 0 < A := by dsimp [A]; positivity
  set R : ℝ := max 1 (max (2 / (C * δ) + 1) (A / (δ * s) + 1))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR_t1 : (1 / C) * R⁻¹ < δ / 2 := by
    have hgt : 2 / (C * δ) < R :=
      lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
    have h1 : 2 < R * (C * δ) := (div_lt_iff₀ (by positivity)).mp hgt
    have h2 : 2 / δ < C * R :=
      (div_lt_iff₀ hδ_pos).mpr (by linarith [show (C * R) * δ = R * (C * δ) by ring])
    have h3 : (C * R)⁻¹ < δ / 2 :=
      inv_lt_of_inv_lt₀ (by positivity : (0 : ℝ) < δ / 2) (by rw [inv_div]; exact h2)
    rw [one_div, ← mul_inv]
    exact h3
  have hR_rad : A * R⁻¹ < δ * s := by
    have hgt : A / (δ * s) < R :=
      lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h1 : A < R * (δ * s) := (div_lt_iff₀ (by positivity)).mp hgt
    rw [← div_eq_mul_inv, div_lt_iff₀ hR_pos]
    linarith [show (δ * s) * R = R * (δ * s) by ring]
  have hR_strict : (1 / C) * R⁻¹ + Real.sqrt ((3 / (2 * C)) * (R ^ 3)⁻¹ +
      (1 / C ^ 2) * (R ^ 2)⁻¹ + R⁻¹ + 1 / (2 * C)) < C := by
    have hRinv_le1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
    have hR2inv : (R ^ 2)⁻¹ ≤ R⁻¹ := inv_anti₀ hR_pos (by nlinarith)
    have hR3inv : (R ^ 3)⁻¹ ≤ R⁻¹ := inv_anti₀ hR_pos (by nlinarith)
    have hrad_le : (3 / (2 * C)) * (R ^ 3)⁻¹ + (1 / C ^ 2) * (R ^ 2)⁻¹ + R⁻¹ + 1 / (2 * C) ≤
        A * R⁻¹ + s ^ 2 := by
      have hs2 : s ^ 2 = 1 / (2 * C) := Real.sq_sqrt (by positivity)
      dsimp [A]
      have ha : (3 / (2 * C)) * (R ^ 3)⁻¹ ≤ (3 / (2 * C)) * R⁻¹ :=
        mul_le_mul_of_nonneg_left hR3inv (by positivity)
      have hb : (1 / C ^ 2) * (R ^ 2)⁻¹ ≤ (1 / C ^ 2) * R⁻¹ :=
        mul_le_mul_of_nonneg_left hR2inv (by positivity)
      linarith
    have hsqrt_lt : Real.sqrt ((3 / (2 * C)) * (R ^ 3)⁻¹ +
        (1 / C ^ 2) * (R ^ 2)⁻¹ + R⁻¹ + 1 / (2 * C)) < s + δ / 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      have hsq : s ^ 2 + δ * s < (s + δ / 2) ^ 2 := by nlinarith
      linarith
    dsimp [δ] at hR_t1 hsqrt_lt
    linarith
  refine (Set.finite_Iic (⌈R ^ 3⌉₊ + 2)).subset ?_
  rintro n ⟨hn, x, hx, hgt⟩
  rw [Set.mem_Iic]
  by_contra hbig
  push Not at hbig
  set m : ℝ := ((n - 2 : ℕ) : ℝ)
  have hm_pos : 0 < m := by dsimp [m]; exact_mod_cast (show 1 ≤ n - 2 by omega)
  have hge_rpow : 1 + C * m ^ ((2 : ℝ) / 3) ≤ (x ⟨n - 3, by omega⟩ : ℝ) := by
    have hceil : C * m ^ ((2 : ℝ) / 3) ≤ (⌈C * m ^ ((2 : ℝ) / 3)⌉₊ : ℝ) := Nat.le_ceil _
    have hnat : (1 + ⌈C * m ^ ((2 : ℝ) / 3)⌉₊ : ℝ) ≤ (x ⟨n - 3, by omega⟩ : ℝ) := by
      exact_mod_cast (show 1 + ⌈C * m ^ ((2 : ℝ) / 3)⌉₊ ≤ x ⟨n - 3, by omega⟩ by omega)
    exact (add_le_add_right hceil 1).trans hnat
  have hm_ge_R3 : R ^ 3 ≤ m := by
    have hnat : (⌈R ^ 3⌉₊ : ℝ) ≤ m := by dsimp [m]; exact_mod_cast (show ⌈R ^ 3⌉₊ ≤ n - 2 by omega)
    exact (Nat.le_ceil (R ^ 3)).trans hnat
  have hr_ge_R : R ≤ m ^ ((1 : ℝ) / 3) := le_rpow_one_third m R (le_of_lt hR_pos) hm_ge_R3
  exact not_rpow_ineq_of_lower_bounds hm_pos hC_pos hR_pos (le_refl C) hr_ge_R hR_strict
    (rpow_ineq_of_third_last_ge hn hx hC_pos hge_rpow)

/-! ### Explicit infinite families in $S_3(n)$ achieving $2^{-1/3}(n-2)^{2/3}$ -/

private theorem two_mul_pow_le_pow_succ {k : ℕ} (hk : 2 ≤ k) (m : ℕ) : 2 * k ^ m ≤ k ^ (m + 1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ hk

private theorem tuple3_mem_solutionSetWith_three_of_int {n x y z : ℕ} (hn : 3 ≤ n) (hx2 : 2 ≤ x)
    (hxy : x ≤ y) (hyz : y ≤ z)
    (heq : (((n - 3) * (n - 4) + 2 * (n - 3) * (x + y + z) +
        2 * (x * y + x * z + y * z) : ℕ) : ℤ) = ((2 * (x * y * z) : ℕ) : ℤ)) :
    tuple3 n x y z ∈ solutionSetWith n 3 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j
    by_cases hj : j.1 < n - 3
    · rw [tuple3_apply_of_lt hj]; omega
    · have hj' : j = ⟨n - 3, by omega⟩ ∨ j = ⟨n - 2, by omega⟩ ∨ j = ⟨n - 1, by omega⟩ := by
        have : j.1 = n - 3 ∨ j.1 = n - 2 ∨ j.1 = n - 1 := by omega
        rcases this with h0 | h1 | h2
        · left; ext; exact h0
        · right; left; ext; exact h1
        · right; right; ext; exact h2
      rcases hj' with h0 | h1 | h2
      · rw [h0, tuple3_apply_third_last hn]; omega
      · rw [h1, tuple3_apply_second_last hn]; omega
      · rw [h2, tuple3_apply_last hn]; omega
  · intro j k hjk
    have hval : ∀ l : Fin n, tuple3 n x y z l =
        if l.1 < n - 3 then 1 else if l.1 = n - 3 then x else if l.1 = n - 2 then y else z := by
      intro l
      split_ifs with h1 h2 h3
      · exact tuple3_apply_of_lt h1
      · have hl : l = ⟨n - 3, by omega⟩ := by ext; exact h2
        rw [hl, tuple3_apply_third_last hn]
      · have hl : l = ⟨n - 2, by omega⟩ := by ext; exact h3
        rw [hl, tuple3_apply_second_last hn]
      · have hl : l = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
        rw [hl, tuple3_apply_last hn]
    rw [hval j, hval k]
    have hjk' : j.1 ≤ k.1 := hjk
    split_ifs <;> omega
  · rw [esymmTuple_tuple3_two hn, esymmTuple_tuple3_self hn]
    have h2c : 2 * (n - 3).choose 2 = (n - 3) * (n - 4) := by
      rw [Nat.choose_two_right,
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self _)),
        show n - 3 - 1 = n - 4 by omega]
    have heq_nat : (n - 3) * (n - 4) + 2 * (n - 3) * (x + y + z) +
        2 * (x * y + x * z + y * z) = 2 * (x * y * z) := by exact_mod_cast heq
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2)
    calc
      2 * ((n - 3).choose 2 + (n - 3) * (x + y + z) + (x * y + x * z + y * z))
          = 2 * (n - 3).choose 2 + 2 * (n - 3) * (x + y + z) +
              2 * (x * y + x * z + y * z) := by ring
      _ = (n - 3) * (n - 4) + 2 * (n - 3) * (x + y + z) +
            2 * (x * y + x * z + y * z) := by rw [h2c]
      _ = 2 * (x * y * z) := heq_nat
  · intro j hj; exact tuple3_apply_of_lt hj
  · intro j hj
    have hj' : j = ⟨n - 3, by omega⟩ ∨ j = ⟨n - 2, by omega⟩ ∨ j = ⟨n - 1, by omega⟩ := by
      have : j.1 = n - 3 ∨ j.1 = n - 2 ∨ j.1 = n - 1 := by omega
      rcases this with h0 | h1 | h2
      · left; ext; exact h0
      · right; left; ext; exact h1
      · right; right; ext; exact h2
    rcases hj' with h0 | h1 | h2
    · rw [h0, tuple3_apply_third_last hn]; omega
    · rw [h1, tuple3_apply_second_last hn]; omega
    · rw [h2, tuple3_apply_last hn]; omega

/-- First polynomial family (Remark after Corollary ): for every $k \geq 2$,
with $t = 4k^3 + 2k^2 + 2k - 2$, $n = 4t^3 + 2$,
$x = 2t + 32k^6 + 32k^5 + 32k^4 - 16k^3 - 8k^2 - 10k + 8$, $y = 2t^2 + 1$, and
$z = t(8k^3 + 4k^2 + 6k - 1) + 1$, the tuple $(\overline{1}_{n-3}, x, y, z)$ lies in $S_3(n)$. -/
theorem infinite_family_one_mem_solutionSetWith_three {k : ℕ} (hk : 2 ≤ k) :
    let t : ℕ := 4 * k ^ 3 + 2 * k ^ 2 + 2 * k - 2
    let n : ℕ := 4 * t ^ 3 + 2
    let x : ℕ := 2 * t + 32 * k ^ 6 + 32 * k ^ 5 + 32 * k ^ 4 -
      16 * k ^ 3 - 8 * k ^ 2 - 10 * k + 8
    let y : ℕ := 2 * t ^ 2 + 1
    let z : ℕ := t * (8 * k ^ 3 + 4 * k ^ 2 + 6 * k - 1) + 1
    tuple3 n x y z ∈ solutionSetWith n 3 := by
  intro t n x y z
  have hk2z : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hp1 : 2 * k ≤ k ^ 2 := by simpa using two_mul_pow_le_pow_succ hk 1
  have hp2 : 2 * k ^ 2 ≤ k ^ 3 := two_mul_pow_le_pow_succ hk 2
  have hp3 : 2 * k ^ 3 ≤ k ^ 4 := two_mul_pow_le_pow_succ hk 3
  have ht_ge : 42 ≤ t := by dsimp [t]; omega
  have htz : (t : ℤ) = 4 * (k : ℤ) ^ 3 + 2 * (k : ℤ) ^ 2 + 2 * (k : ℤ) - 2 := by
    dsimp [t]; zify [show 2 ≤ 4 * k ^ 3 + 2 * k ^ 2 + 2 * k by omega]
  have hnz : (n : ℤ) = 4 * (t : ℤ) ^ 3 + 2 := by dsimp [n]
  have hxz : (x : ℤ) = 32 * (k : ℤ) ^ 6 + 32 * (k : ℤ) ^ 5 + 32 * (k : ℤ) ^ 4 -
      8 * (k : ℤ) ^ 3 - 4 * (k : ℤ) ^ 2 - 6 * (k : ℤ) + 4 := by
    dsimp [x]
    zify [show 16 * k ^ 3 ≤ 2 * t + 32 * k ^ 6 + 32 * k ^ 5 + 32 * k ^ 4 by omega,
      show 8 * k ^ 2 ≤ 2 * t + 32 * k ^ 6 + 32 * k ^ 5 + 32 * k ^ 4 - 16 * k ^ 3 by omega,
      show 10 * k ≤ 2 * t + 32 * k ^ 6 + 32 * k ^ 5 + 32 * k ^ 4 - 16 * k ^ 3 - 8 * k ^ 2 by omega]
    rw [htz]; ring
  have hyz : (y : ℤ) = 2 * (t : ℤ) ^ 2 + 1 := by dsimp [y]
  have hzz : (z : ℤ) = (t : ℤ) * (8 * (k : ℤ) ^ 3 + 4 * (k : ℤ) ^ 2 + 6 * (k : ℤ) - 1) + 1 := by
    dsimp [z]; zify [show 1 ≤ 8 * k ^ 3 + 4 * k ^ 2 + 6 * k by omega]
  have hx2 : 2 ≤ x := by
    have : (2 : ℤ) ≤ (x : ℤ) := by
      rw [hxz]
      have : (0 : ℤ) ≤ (k : ℤ) - 2 := by linarith
      have hid : 32 * (k : ℤ) ^ 6 + 32 * (k : ℤ) ^ 5 + 32 * (k : ℤ) ^ 4 -
          8 * (k : ℤ) ^ 3 - 4 * (k : ℤ) ^ 2 - 6 * (k : ℤ) + 4 - 2 =
          32 * ((k : ℤ) - 2) ^ 6 + 416 * ((k : ℤ) - 2) ^ 5 + 2272 * ((k : ℤ) - 2) ^ 4 +
            6648 * ((k : ℤ) - 2) ^ 3 + 10956 * ((k : ℤ) - 2) ^ 2 + 9610 * ((k : ℤ) - 2) + 3494 := by
        ring
      nlinarith [pow_nonneg this 2, pow_nonneg this 3, pow_nonneg this 4,
        pow_nonneg this 5, pow_nonneg this 6]
    exact_mod_cast this
  have hxy : x ≤ y := by
    have : (x : ℤ) ≤ (y : ℤ) := by
      rw [hyz, hxz, htz]
      have : (0 : ℤ) ≤ (k : ℤ) - 2 := by linarith
      have hid : 2 * (4 * (k : ℤ) ^ 3 + 2 * (k : ℤ) ^ 2 + 2 * (k : ℤ) - 2) ^ 2 + 1 -
          (32 * (k : ℤ) ^ 6 + 32 * (k : ℤ) ^ 5 + 32 * (k : ℤ) ^ 4 -
            8 * (k : ℤ) ^ 3 - 4 * (k : ℤ) ^ 2 - 6 * (k : ℤ) + 4) =
          8 * ((k : ℤ) - 2) ^ 4 + 56 * ((k : ℤ) - 2) ^ 3 + 140 * ((k : ℤ) - 2) ^ 2 +
            134 * ((k : ℤ) - 2) + 33 := by ring
      nlinarith [pow_nonneg this 2, pow_nonneg this 3, pow_nonneg this 4]
    exact_mod_cast this
  have hyz_le : y ≤ z := by
    have : (y : ℤ) ≤ (z : ℤ) := by
      rw [hzz, hyz, htz]
      have hid : (4 * (k : ℤ) ^ 3 + 2 * (k : ℤ) ^ 2 + 2 * (k : ℤ) - 2) *
          (8 * (k : ℤ) ^ 3 + 4 * (k : ℤ) ^ 2 + 6 * (k : ℤ) - 1) + 1 -
          (2 * (4 * (k : ℤ) ^ 3 + 2 * (k : ℤ) ^ 2 + 2 * (k : ℤ) - 2) ^ 2 + 1) =
          (4 * (k : ℤ) ^ 3 + 2 * (k : ℤ) ^ 2 + 2 * (k : ℤ) - 2) * (2 * (k : ℤ) + 3) := by ring
      have ht_pos : (0 : ℤ) ≤ 4 * (k : ℤ) ^ 3 + 2 * (k : ℤ) ^ 2 + 2 * (k : ℤ) - 2 := by
        rw [← htz]; exact Nat.cast_nonneg t
      nlinarith
    exact_mod_cast this
  have hn3 : 3 ≤ n := by
    have h1 : 4 ≤ 4 * t ^ 3 := Nat.mul_le_mul_left 4 (Nat.one_le_pow 3 t (by omega))
    dsimp [n]; linarith
  refine tuple3_mem_solutionSetWith_three_of_int hn3 hx2 hxy hyz_le ?_
  zify [show 3 ≤ n by omega, show 4 ≤ n by omega]
  rw [hnz, hxz, hyz, hzz, htz]
  ring

/-- Second-last entry identity for the first polynomial family (Remark after Corollary
): $y = 1 + 2^{-1/3}(n-2)^{2/3}$. -/
theorem second_last_eq_one_add_rpow_family_one (k : ℕ) :
    let t : ℕ := 4 * k ^ 3 + 2 * k ^ 2 + 2 * k - 2
    let n : ℕ := 4 * t ^ 3 + 2
    let y : ℕ := 2 * t ^ 2 + 1
    (y : ℝ) = 1 + (2 : ℝ) ^ (-(1 : ℝ) / 3) * ((n - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
  intro t n y
  have hn_sub : ((n - 2 : ℕ) : ℝ) = 4 * (t : ℝ) ^ 3 := by
    exact_mod_cast (show n - 2 = 4 * t ^ 3 by dsimp [n]; omega)
  have hy_cast : (y : ℝ) = 2 * (t : ℝ) ^ 2 + 1 := by dsimp [y]; push_cast; rfl
  have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  rw [hy_cast, hn_sub, Real.mul_rpow (by norm_num) (pow_nonneg ht_nonneg 3),
    ← Real.rpow_natCast (t : ℝ) 3, ← Real.rpow_mul ht_nonneg]
  norm_num
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num), ← mul_assoc, ← Real.rpow_add (by norm_num)]
  norm_num
  ring

private theorem five_mul_pow_le_pow_succ {k : ℕ} (hk : 5 ≤ k) (m : ℕ) :
    5 * k ^ m ≤ k ^ (m + 1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ hk

private theorem family_two_t_bounds {k : ℕ} (hk : 5 ≤ k) :
    let t : ℕ := 4 * k ^ 3 - 10 * k ^ 2 + 10 * k - 6
    (t : ℤ) = 4 * (k : ℤ) ^ 3 - 10 * (k : ℤ) ^ 2 + 10 * (k : ℤ) - 6 ∧ 6 ≤ t := by
  intro t
  have hk5z : (5 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hp1 : 5 * k ≤ k ^ 2 := by simpa using five_mul_pow_le_pow_succ hk 1
  have hp2 : 5 * k ^ 2 ≤ k ^ 3 := five_mul_pow_le_pow_succ hk 2
  have ht_int : (t : ℤ) = 4 * (k : ℤ) ^ 3 - 10 * (k : ℤ) ^ 2 + 10 * (k : ℤ) - 6 := by
    dsimp [t]; zify [show 10 * k ^ 2 ≤ 4 * k ^ 3 by omega,
      show 6 ≤ 4 * k ^ 3 - 10 * k ^ 2 + 10 * k by omega]
  have ht_ge : 6 ≤ t := by
    have : (6 : ℤ) ≤ (t : ℤ) := by
      rw [ht_int]
      have : (0 : ℤ) ≤ (k : ℤ) - 2 := by linarith
      have hid : 4 * (k : ℤ) ^ 3 - 10 * (k : ℤ) ^ 2 + 10 * (k : ℤ) - 6 =
          4 * ((k : ℤ) - 2) ^ 3 + 14 * ((k : ℤ) - 2) ^ 2 + 18 * ((k : ℤ) - 2) + 6 := by ring
      nlinarith [pow_nonneg this 2, pow_nonneg this 3]
    exact_mod_cast this
  exact ⟨ht_int, ht_ge⟩

/-- Second polynomial family (Remark after Corollary , with the misprinted
$k^5$-coefficient $-150$ corrected to $-160$ and sorted in non-decreasing order): for every
$k \geq 5$, with $t = 4k^3 - 10k^2 + 10k - 6$, $n = 4t^3 + 2$,
$x = 2t + 32k^6 - 160k^5 + 352k^4 - 464k^3 + 392k^2 - 202k + 58$, $y = 2t^2 + 1$, and
$z = t(8k^3 - 20k^2 + 22k - 11) + 1$, the tuple $(\overline{1}_{n-3}, x, y, z)$ lies in
$S_3(n)$ (and coincides with the first polynomial family evaluated at $k - 1$). -/
theorem infinite_family_two_mem_solutionSetWith_three {k : ℕ} (hk : 5 ≤ k) :
    let t : ℕ := 4 * k ^ 3 - 10 * k ^ 2 + 10 * k - 6
    let n : ℕ := 4 * t ^ 3 + 2
    let x : ℕ := 2 * t + 32 * k ^ 6 - 160 * k ^ 5 + 352 * k ^ 4 -
      464 * k ^ 3 + 392 * k ^ 2 - 202 * k + 58
    let y : ℕ := 2 * t ^ 2 + 1
    let z : ℕ := t * (8 * k ^ 3 - 20 * k ^ 2 + 22 * k - 11) + 1
    tuple3 n x y z ∈ solutionSetWith n 3 := by
  intro t n x y z
  rcases family_two_t_bounds hk with ⟨ht_int_raw, ht_ge⟩
  have ht_int : (t : ℤ) = 4 * (k : ℤ) ^ 3 - 10 * (k : ℤ) ^ 2 + 10 * (k : ℤ) - 6 := ht_int_raw
  have hk5z : (5 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hp1 : 5 * k ≤ k ^ 2 := by simpa using five_mul_pow_le_pow_succ hk 1
  have hp2 : 5 * k ^ 2 ≤ k ^ 3 := five_mul_pow_le_pow_succ hk 2
  have hp3 : 5 * k ^ 3 ≤ k ^ 4 := five_mul_pow_le_pow_succ hk 3
  have hp5 : 5 * k ^ 5 ≤ k ^ 6 := five_mul_pow_le_pow_succ hk 5
  have hnz : (n : ℤ) = 4 * (t : ℤ) ^ 3 + 2 := by dsimp [n]
  have hxz :
      (x : ℤ) = 2 * (t : ℤ) + 32 * (k : ℤ) ^ 6 - 160 * (k : ℤ) ^ 5 + 352 * (k : ℤ) ^ 4 -
        464 * (k : ℤ) ^ 3 + 392 * (k : ℤ) ^ 2 - 202 * (k : ℤ) + 58 := by
    dsimp [x]
    zify [show 160 * k ^ 5 ≤ 2 * t + 32 * k ^ 6 by omega,
      show 464 * k ^ 3 ≤ 2 * t + 32 * k ^ 6 - 160 * k ^ 5 + 352 * k ^ 4 by omega,
      show 202 * k ≤ 2 * t + 32 * k ^ 6 - 160 * k ^ 5 + 352 * k ^ 4 - 464 * k ^ 3 + 392 * k ^ 2 by
        omega]
  have hyz : (y : ℤ) = 2 * (t : ℤ) ^ 2 + 1 := by dsimp [y]
  have hzz :
      (z : ℤ) = (t : ℤ) * (8 * (k : ℤ) ^ 3 - 20 * (k : ℤ) ^ 2 + 22 * (k : ℤ) - 11) + 1 := by
    dsimp [z]
    zify [show 20 * k ^ 2 ≤ 8 * k ^ 3 by omega,
      show 11 ≤ 8 * k ^ 3 - 20 * k ^ 2 + 22 * k by omega]
  have hx2 : 2 ≤ x := by
    have : (2 : ℤ) ≤ (x : ℤ) := by
      rw [hxz, ht_int]
      have : (0 : ℤ) ≤ (k : ℤ) - 2 := by linarith
      have hid : 2 * (4 * (k : ℤ) ^ 3 - 10 * (k : ℤ) ^ 2 + 10 * (k : ℤ) - 6) +
          32 * (k : ℤ) ^ 6 - 160 * (k : ℤ) ^ 5 + 352 * (k : ℤ) ^ 4 - 464 * (k : ℤ) ^ 3 +
          392 * (k : ℤ) ^ 2 - 202 * (k : ℤ) + 58 - 2 =
          32 * ((k : ℤ) - 2) ^ 6 + 224 * ((k : ℤ) - 2) ^ 5 + 672 * ((k : ℤ) - 2) ^ 4 +
            1080 * ((k : ℤ) - 2) ^ 3 + 964 * ((k : ℤ) - 2) ^ 2 + 442 * ((k : ℤ) - 2) + 80 := by
        ring
      nlinarith [pow_nonneg this 2, pow_nonneg this 3, pow_nonneg this 4,
        pow_nonneg this 5, pow_nonneg this 6]
    exact_mod_cast this
  have hxy : x ≤ y := by
    have : (x : ℤ) ≤ (y : ℤ) := by
      rw [hyz, hxz, ht_int]
      have : (0 : ℤ) ≤ (k : ℤ) - 2 := by linarith
      have hid : 2 * (4 * (k : ℤ) ^ 3 - 10 * (k : ℤ) ^ 2 + 10 * (k : ℤ) - 6) ^ 2 + 1 -
          (2 * (4 * (k : ℤ) ^ 3 - 10 * (k : ℤ) ^ 2 + 10 * (k : ℤ) - 6) +
            32 * (k : ℤ) ^ 6 - 160 * (k : ℤ) ^ 5 + 352 * (k : ℤ) ^ 4 - 464 * (k : ℤ) ^ 3 +
            392 * (k : ℤ) ^ 2 - 202 * (k : ℤ) + 58) =
          8 * ((k : ℤ) - 2) ^ 4 + 24 * ((k : ℤ) - 2) ^ 3 + 20 * ((k : ℤ) - 2) ^ 2 -
            10 * ((k : ℤ) - 2) - 9 := by ring
      have hk3 : (3 : ℤ) ≤ (k : ℤ) - 2 := by linarith
      nlinarith [pow_nonneg this 2, pow_nonneg this 3, pow_nonneg this 4]
    exact_mod_cast this
  have hyz_le : y ≤ z := by
    have : (y : ℤ) ≤ (z : ℤ) := by
      rw [hzz, hyz, ht_int]
      have hid : (4 * (k : ℤ) ^ 3 - 10 * (k : ℤ) ^ 2 + 10 * (k : ℤ) - 6) *
          (8 * (k : ℤ) ^ 3 - 20 * (k : ℤ) ^ 2 + 22 * (k : ℤ) - 11) + 1 -
          (2 * (4 * (k : ℤ) ^ 3 - 10 * (k : ℤ) ^ 2 + 10 * (k : ℤ) - 6) ^ 2 + 1) =
          (4 * (k : ℤ) ^ 3 - 10 * (k : ℤ) ^ 2 + 10 * (k : ℤ) - 6) * (2 * (k : ℤ) + 1) := by ring
      have ht_pos : (0 : ℤ) ≤ 4 * (k : ℤ) ^ 3 - 10 * (k : ℤ) ^ 2 + 10 * (k : ℤ) - 6 := by
        rw [← ht_int]; exact Nat.cast_nonneg t
      nlinarith
    exact_mod_cast this
  have hn3 : 3 ≤ n := by
    have h1 : 4 ≤ 4 * t ^ 3 := Nat.mul_le_mul_left 4 (Nat.one_le_pow 3 t (by omega))
    dsimp [n]; linarith
  refine tuple3_mem_solutionSetWith_three_of_int hn3 hx2 hxy hyz_le ?_
  zify [show 3 ≤ n by omega, show 4 ≤ n by omega]
  rw [hnz, hxz, hyz, hzz, ht_int]
  ring

/-- Erratum witness for the unadjusted second polynomial family in `main.tex` lines 450–455
(`arXiv:2203.03942`): with the printed coefficient `-150 * k ^ 5` instead of `-160 * k ^ 5`,
the tuple fails $\sigma_2(\overline{X}_n) = \sigma_n(\overline{X}_n)$ for every $k \geq 5$. -/
theorem family_two_paper_equation_ne {k : ℕ} (hk : 5 ≤ k) :
    let t : ℕ := 4 * k ^ 3 - 10 * k ^ 2 + 10 * k - 6
    let n : ℕ := 4 * t ^ 3 + 2
    let xPaper : ℕ := 2 * t ^ 2 + 1
    let yPaper : ℕ := t * (8 * k ^ 3 - 20 * k ^ 2 + 22 * k - 11) + 1
    let zPaper : ℕ := 2 * t + 32 * k ^ 6 - 150 * k ^ 5 + 352 * k ^ 4 -
      464 * k ^ 3 + 392 * k ^ 2 - 202 * k + 58
    esymmTuple (tuple3 n xPaper yPaper zPaper) 2 ≠
      esymmTuple (tuple3 n xPaper yPaper zPaper) n := by
  intro t n xPaper yPaper zPaper heq
  rcases family_two_t_bounds hk with ⟨ht_int_raw, ht_ge⟩
  have ht_int : (t : ℤ) = 4 * (k : ℤ) ^ 3 - 10 * (k : ℤ) ^ 2 + 10 * (k : ℤ) - 6 := ht_int_raw
  have hp1 : 5 * k ≤ k ^ 2 := by simpa using five_mul_pow_le_pow_succ hk 1
  have hp2 : 5 * k ^ 2 ≤ k ^ 3 := five_mul_pow_le_pow_succ hk 2
  have hp3 : 5 * k ^ 3 ≤ k ^ 4 := five_mul_pow_le_pow_succ hk 3
  have hp5 : 5 * k ^ 5 ≤ k ^ 6 := five_mul_pow_le_pow_succ hk 5
  have hn3 : 3 ≤ n := by
    have h1 : 4 ≤ 4 * t ^ 3 := Nat.mul_le_mul_left 4 (Nat.one_le_pow 3 t (by omega))
    dsimp [n]; linarith
  rw [esymmTuple_tuple3_two hn3, esymmTuple_tuple3_self hn3] at heq
  have h2c : 2 * (n - 3).choose 2 = (n - 3) * (n - 4) := by
    rw [Nat.choose_two_right,
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self _)),
      show n - 3 - 1 = n - 4 by omega]
  have hnat : (n - 3) * (n - 4) + 2 * (n - 3) * (xPaper + yPaper + zPaper) +
      2 * (xPaper * yPaper + xPaper * zPaper + yPaper * zPaper) =
      2 * (xPaper * yPaper * zPaper) := by
    calc
      (n - 3) * (n - 4) + 2 * (n - 3) * (xPaper + yPaper + zPaper) +
          2 * (xPaper * yPaper + xPaper * zPaper + yPaper * zPaper)
          = 2 * ((n - 3).choose 2 + (n - 3) * (xPaper + yPaper + zPaper) +
              (xPaper * yPaper + xPaper * zPaper + yPaper * zPaper)) := by rw [← h2c]; ring
      _ = 2 * (xPaper * yPaper * zPaper) := congrArg (2 * ·) heq
  have hint : (((n - 3) * (n - 4) + 2 * (n - 3) * (xPaper + yPaper + zPaper) +
      2 * (xPaper * yPaper + xPaper * zPaper + yPaper * zPaper) : ℕ) : ℤ) =
      ((2 * (xPaper * yPaper * zPaper) : ℕ) : ℤ) := by exact_mod_cast hnat
  zify [show 3 ≤ n by omega, show 4 ≤ n by omega] at hint
  have hnz : (n : ℤ) = 4 * (t : ℤ) ^ 3 + 2 := by dsimp [n]
  have hxz : (xPaper : ℤ) = 2 * (t : ℤ) ^ 2 + 1 := by dsimp [xPaper]
  have hyz :
      (yPaper : ℤ) = (t : ℤ) * (2 * (t : ℤ) + 2 * (k : ℤ) + 1) + 1 := by
    have hy0 :
        (yPaper : ℤ) = (t : ℤ) * (8 * (k : ℤ) ^ 3 - 20 * (k : ℤ) ^ 2 + 22 * (k : ℤ) - 11) + 1 := by
      dsimp [yPaper]
      zify [show 20 * k ^ 2 ≤ 8 * k ^ 3 by omega,
        show 11 ≤ 8 * k ^ 3 - 20 * k ^ 2 + 22 * k by omega]
    rw [hy0, ht_int]; ring
  set Z : ℤ := 2 * (t : ℤ) + 32 * (k : ℤ) ^ 6 - 160 * (k : ℤ) ^ 5 + 352 * (k : ℤ) ^ 4 -
    464 * (k : ℤ) ^ 3 + 392 * (k : ℤ) ^ 2 - 202 * (k : ℤ) + 58
  have hzz : (zPaper : ℤ) = Z + 10 * (k : ℤ) ^ 5 := by
    have hz0 :
        (zPaper : ℤ) = 2 * (t : ℤ) + 32 * (k : ℤ) ^ 6 - 150 * (k : ℤ) ^ 5 + 352 * (k : ℤ) ^ 4 -
          464 * (k : ℤ) ^ 3 + 392 * (k : ℤ) ^ 2 - 202 * (k : ℤ) + 58 := by
      dsimp [zPaper]
      zify [show 150 * k ^ 5 ≤ 2 * t + 32 * k ^ 6 by omega,
        show 464 * k ^ 3 ≤ 2 * t + 32 * k ^ 6 - 150 * k ^ 5 + 352 * k ^ 4 by omega,
        show 202 * k ≤ 2 * t + 32 * k ^ 6 - 150 * k ^ 5 + 352 * k ^ 4 - 464 * k ^ 3 + 392 * k ^ 2 by
          omega]
    rw [hz0]; dsimp [Z]; ring
  have hZ_sol :
      (4 * (t : ℤ) ^ 3 - 1) * (4 * (t : ℤ) ^ 3 - 2) +
        2 * (4 * (t : ℤ) ^ 3 - 1) *
          ((2 * (t : ℤ) ^ 2 + 1) + ((t : ℤ) * (2 * (t : ℤ) + 2 * (k : ℤ) + 1) + 1) + Z) +
        2 * ((2 * (t : ℤ) ^ 2 + 1) * ((t : ℤ) * (2 * (t : ℤ) + 2 * (k : ℤ) + 1) + 1) +
          (2 * (t : ℤ) ^ 2 + 1) * Z +
          ((t : ℤ) * (2 * (t : ℤ) + 2 * (k : ℤ) + 1) + 1) * Z) =
      2 * ((2 * (t : ℤ) ^ 2 + 1) * ((t : ℤ) * (2 * (t : ℤ) + 2 * (k : ℤ) + 1) + 1) * Z) := by
    dsimp [Z]; rw [ht_int]; ring
  rw [hnz, hxz, hyz, hzz] at hint
  have hdiff :
      40 * (k : ℤ) ^ 5 * (t : ℤ) ^ 3 * (2 * (t : ℤ) + 2 * (k : ℤ) - 1) = 0 := by
    linear_combination hZ_sol - hint
  have hk_pos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast (show 0 < k by omega)
  have ht_pos : (0 : ℤ) < (t : ℤ) := by exact_mod_cast (show 0 < t by omega)
  have hk5_pos : (0 : ℤ) < (k : ℤ) ^ 5 := pow_pos hk_pos 5
  have ht3_pos : (0 : ℤ) < (t : ℤ) ^ 3 := pow_pos ht_pos 3
  have htk_pos : (0 : ℤ) < 2 * (t : ℤ) + 2 * (k : ℤ) - 1 := by linarith
  have hprod_pos :
      (0 : ℤ) < 40 * (k : ℤ) ^ 5 * (t : ℤ) ^ 3 * (2 * (t : ℤ) + 2 * (k : ℤ) - 1) := by
    positivity
  linarith

/-- Sharpness of the threshold $2^{-1/3}$ in `finite_n_third_last_gt_ceil` (Remark after Corollary
): for every $C < 2^{-1/3}$, there are infinitely many $n \geq 3$ admitting
$\overline{X}_n \in S(n)$ with $\lceil C(n-2)^{2/3} \rceil < x_{n-2}$. -/
theorem infinite_n_third_last_gt_ceil_of_lt {C : ℝ} (hC : C < (2 : ℝ) ^ (-(1 : ℝ) / 3)) :
    {n : ℕ | ∃ (hn : 3 ≤ n), ∃ x ∈ solutionSet n,
      ⌈C * ((n - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)⌉₊ < x ⟨n - 3, by omega⟩}.Infinite := by
  let tSeq : ℕ → ℕ := fun k ↦ 4 * (k + 2) ^ 3 + 2 * (k + 2) ^ 2 + 2 * (k + 2) - 2
  let nSeq : ℕ → ℕ := fun k ↦ 4 * (tSeq k) ^ 3 + 2
  have ht_strict : StrictMono tSeq := by
    intro a b hab
    have ha_sub : 2 ≤ 4 * (a + 2) ^ 3 + 2 * (a + 2) ^ 2 + 2 * (a + 2) := by omega
    have hb_sub : 2 ≤ 4 * (b + 2) ^ 3 + 2 * (b + 2) ^ 2 + 2 * (b + 2) := by omega
    have hltz : (tSeq a : ℤ) < (tSeq b : ℤ) := by
      dsimp [tSeq]; zify [ha_sub, hb_sub]
      have habz : (a : ℤ) < (b : ℤ) := by exact_mod_cast hab
      have ha0 : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
      have hpos : (0 : ℤ) < ((b : ℤ) - (a : ℤ)) *
          (4 * ((b : ℤ) ^ 2 + (b : ℤ) * (a : ℤ) + (a : ℤ) ^ 2) +
            26 * ((b : ℤ) + (a : ℤ)) + 58) := mul_pos (by linarith) (by nlinarith)
      have hid : (4 * ((b : ℤ) + 2) ^ 3 + 2 * ((b : ℤ) + 2) ^ 2 + 2 * ((b : ℤ) + 2) - 2) -
          (4 * ((a : ℤ) + 2) ^ 3 + 2 * ((a : ℤ) + 2) ^ 2 + 2 * ((a : ℤ) + 2) - 2) =
          ((b : ℤ) - (a : ℤ)) *
            (4 * ((b : ℤ) ^ 2 + (b : ℤ) * (a : ℤ) + (a : ℤ) ^ 2) +
              26 * ((b : ℤ) + (a : ℤ)) + 58) := by ring
      linarith
    exact_mod_cast hltz
  have hn_inj : Function.Injective nSeq := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have := Nat.pow_lt_pow_left (ht_strict hlt) (by omega : 3 ≠ 0)
      dsimp [nSeq] at hab; omega
    · rfl
    · have := Nat.pow_lt_pow_left (ht_strict hgt) (by omega : 3 ≠ 0)
      dsimp [nSeq] at hab; omega
  set α : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 3)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (by norm_num) _
  set δ : ℝ := α - max C 0
  have hδ_pos : 0 < δ := by
    dsimp [δ]; rw [sub_pos]; exact max_lt hC hα_pos
  have hα3 : α ^ 3 = 1 / 2 := by
    dsimp [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg_one]
  set K : ℕ := ⌈(8 / δ + 2) ^ 3⌉₊
  have hinj_shift : Function.Injective (fun k ↦ nSeq (k + K)) :=
    hn_inj.comp (add_left_injective K)
  refine (Set.infinite_range_of_injective hinj_shift).mono ?_
  rintro _ ⟨k, rfl⟩
  let m : ℕ := k + K + 2
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hmem := infinite_family_one_mem_solutionSetWith_three hm2
  have heq_y := second_last_eq_one_add_rpow_family_one m
  set t : ℕ := 4 * m ^ 3 + 2 * m ^ 2 + 2 * m - 2
  set n : ℕ := 4 * t ^ 3 + 2
  set x : ℕ := 2 * t + 32 * m ^ 6 + 32 * m ^ 5 + 32 * m ^ 4 - 16 * m ^ 3 - 8 * m ^ 2 - 10 * m + 8
  set y : ℕ := 2 * t ^ 2 + 1
  set z : ℕ := t * (8 * m ^ 3 + 4 * m ^ 2 + 6 * m - 1) + 1
  have hn3 : 3 ≤ n := by
    have h1 : 4 ≤ 4 * t ^ 3 := Nat.mul_le_mul_left 4 (Nat.one_le_pow 3 t (by omega))
    dsimp [n]; linarith
  refine ⟨hn3, tuple3 n x y z, hmem.1, ?_⟩
  rw [tuple3_apply_third_last hn3]
  have hn_sub : ((n - 2 : ℕ) : ℝ) = 4 * (t : ℝ) ^ 3 := by
    exact_mod_cast (show n - 2 = 4 * t ^ 3 by dsimp [n]; omega)
  have hm_ge_K : ((K : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show K ≤ m by dsimp [m]; omega)
  have ht_ge_m3 : (m : ℝ) ^ 3 ≤ (t : ℝ) := by
    have hnat : m ^ 3 ≤ t := by
      have hp1 : 2 * m ≤ m ^ 2 := by simpa using two_mul_pow_le_pow_succ hm2 1
      have hp2 : 2 * m ^ 2 ≤ m ^ 3 := two_mul_pow_le_pow_succ hm2 2
      dsimp [t]; omega
    exact_mod_cast hnat
  have hm_gt_8d : 8 / δ < (m : ℝ) := by
    have hK : (8 / δ + 2) ^ 3 ≤ (K : ℝ) := Nat.le_ceil _
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hK_le : 8 / δ + 2 ≤ (m : ℝ) := by
      have hpos1 : 0 ≤ 8 / δ + 2 := by positivity
      have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      by_contra hlt
      push Not at hlt
      have hcube : (m : ℝ) ^ 3 < (8 / δ + 2) ^ 3 := pow_lt_pow_left₀ hlt hm0 (by omega)
      nlinarith [sq_nonneg (m : ℝ)]
    linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) := by positivity
    have : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos this 3
    linarith
  have hxy_diff : (y : ℝ) - (x : ℝ) ≤ 8 * (m : ℝ) ^ 4 := by
    have hxy_nat : y - x ≤ 8 * m ^ 4 := by
      have hy_ge_x : x ≤ y := by
        have hidx : (⟨n - 3, by omega⟩ : Fin n) ≤ ⟨n - 2, by omega⟩ := by
          simp only [Fin.le_def]; omega
        have hmono := hmem.1.2.1 hidx
        rw [tuple3_apply_third_last hn3, tuple3_apply_second_last hn3] at hmono
        exact hmono
      have hp1 : 2 * m ≤ m ^ 2 := by simpa using two_mul_pow_le_pow_succ hm2 1
      have hp2 : 2 * m ^ 2 ≤ m ^ 3 := two_mul_pow_le_pow_succ hm2 2
      have hp3 : 2 * m ^ 3 ≤ m ^ 4 := two_mul_pow_le_pow_succ hm2 3
      have hy_int : (y : ℤ) = 2 * (t : ℤ) ^ 2 + 1 := by dsimp [y]
      have ht_int : (t : ℤ) = 4 * (m : ℤ) ^ 3 + 2 * (m : ℤ) ^ 2 + 2 * (m : ℤ) - 2 := by
        dsimp [t]; zify [show 2 ≤ 4 * m ^ 3 + 2 * m ^ 2 + 2 * m by omega]
      have hx_int : (x : ℤ) = 32 * (m : ℤ) ^ 6 + 32 * (m : ℤ) ^ 5 + 32 * (m : ℤ) ^ 4 -
          8 * (m : ℤ) ^ 3 - 4 * (m : ℤ) ^ 2 - 6 * (m : ℤ) + 4 := by
        dsimp [x]
        zify [show 16 * m ^ 3 ≤ 2 * t + 32 * m ^ 6 + 32 * m ^ 5 + 32 * m ^ 4 by omega,
          show 8 * m ^ 2 ≤ 2 * t + 32 * m ^ 6 + 32 * m ^ 5 + 32 * m ^ 4 - 16 * m ^ 3 by omega,
          show 10 * m ≤ 2 * t + 32 * m ^ 6 + 32 * m ^ 5 + 32 * m ^ 4 - 16 * m ^ 3 - 8 * m ^ 2 by
            omega]
        rw [ht_int]; ring
      have hdiffz : (y : ℤ) - (x : ℤ) ≤ 8 * (m : ℤ) ^ 4 := by
        rw [hy_int, hx_int, ht_int]
        have hm0 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
        have hid : 2 * (4 * (m : ℤ) ^ 3 + 2 * (m : ℤ) ^ 2 + 2 * (m : ℤ) - 2) ^ 2 + 1 -
            (32 * (m : ℤ) ^ 6 + 32 * (m : ℤ) ^ 5 + 32 * (m : ℤ) ^ 4 -
              8 * (m : ℤ) ^ 3 - 4 * (m : ℤ) ^ 2 - 6 * (m : ℤ) + 4) =
            8 * (m : ℤ) ^ 4 - (8 * (m : ℤ) ^ 3 + 4 * (m : ℤ) ^ 2 + 10 * (m : ℤ) - 5) := by ring
        have hpos2 : (0 : ℤ) ≤ 8 * (m : ℤ) ^ 3 + 4 * (m : ℤ) ^ 2 + 10 * (m : ℤ) - 5 := by
          have : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm2
          nlinarith
        linarith
      have hcast : ((y - x : ℕ) : ℤ) ≤ ((8 * m ^ 4 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hy_ge_x]; push_cast; exact hdiffz
      exact_mod_cast hcast
    have hcast : ((y - x : ℕ) : ℝ) ≤ ((8 * m ^ 4 : ℕ) : ℝ) := by exact_mod_cast hxy_nat
    have hy_ge_x : x ≤ y := by
      have hidx : (⟨n - 3, by omega⟩ : Fin n) ≤ ⟨n - 2, by omega⟩ := by
        simp only [Fin.le_def]; omega
      have hmono := hmem.1.2.1 hidx
      rw [tuple3_apply_third_last hn3, tuple3_apply_second_last hn3] at hmono
      exact hmono
    rw [Nat.cast_sub hy_ge_x] at hcast
    push_cast at hcast
    exact hcast
  have hrpow_val : ((n - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = 2 * α⁻¹ * (t : ℝ) ^ 2 := by
    rw [hn_sub, Real.mul_rpow (by norm_num) (pow_nonneg (le_of_lt ht_pos) 3),
      ← Real.rpow_natCast (t : ℝ) 3, ← Real.rpow_mul (le_of_lt ht_pos)]
    norm_num
    left
    have h4_lhs : (4 : ℝ) ^ ((2 : ℝ) / 3) = (2 : ℝ) ^ ((4 : ℝ) / 3) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h4_rhs : 2 * α⁻¹ = (2 : ℝ) ^ ((4 : ℝ) / 3) := by
      dsimp [α]
      rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_one_add' (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)]
      norm_num
    rw [h4_lhs, h4_rhs]
  have hgap : 8 * (m : ℝ) ^ 4 < δ * ((n - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hrpow_val]
    have hα_lt1 : α < 1 := by
      have : α ^ 3 < 1 ^ 3 := by linarith
      by_contra hge
      push Not at hge
      have : (1 : ℝ) ^ 3 ≤ α ^ 3 := pow_le_pow_left₀ zero_le_one hge 3
      linarith
    have h2α : 1 < 2 * α⁻¹ := by
      rw [← div_eq_mul_inv, one_lt_div hα_pos]
      linarith
    have ht2_ge : (m : ℝ) ^ 6 ≤ (t : ℝ) ^ 2 := by
      have hsq : ((m : ℝ) ^ 3) ^ 2 ≤ (t : ℝ) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg m) 3) ht_ge_m3 2
      linarith [show ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 6 by ring]
    have hm4_pos : 0 < (m : ℝ) ^ 4 := pow_pos (by positivity) 4
    have h8_lt : 8 * (m : ℝ) ^ 4 < δ * (m : ℝ) ^ 5 := by
      have hmul : 8 < δ * (m : ℝ) := (div_lt_iff₀' hδ_pos).mp hm_gt_8d
      calc
        8 * (m : ℝ) ^ 4 < (δ * (m : ℝ)) * (m : ℝ) ^ 4 :=
            mul_lt_mul_of_pos_right hmul hm4_pos
        _ = δ * (m : ℝ) ^ 5 := by ring
    have hm5_le : δ * (m : ℝ) ^ 5 ≤ δ * (m : ℝ) ^ 6 := by
      have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have hm5_pos : 0 < (m : ℝ) ^ 5 := pow_pos (by positivity) 5
      exact mul_le_mul_of_nonneg_left (by nlinarith) (le_of_lt hδ_pos)
    have ht2_mul : δ * (t : ℝ) ^ 2 < δ * (2 * α⁻¹ * (t : ℝ) ^ 2) :=
      mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left (sq_pos_of_pos ht_pos) h2α) hδ_pos
    nlinarith
  have hreal_gt : C * ((n - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) + 1 < (x : ℝ) := by
    have hC_le : C ≤ α - δ := by
      dsimp [δ]; linarith [le_max_left C 0]
    have hr_nonneg : 0 ≤ ((n - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hmul_le : C * ((n - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤
        (α - δ) * ((n - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) :=
      mul_le_mul_of_nonneg_right hC_le hr_nonneg
    dsimp [α] at heq_y hmul_le
    linarith
  have hceil_lt : (⌈C * ((n - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)⌉₊ : ℝ) < (x : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (a := C * ((n - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
    by_cases hnonneg : 0 ≤ C * ((n - 2 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
    · linarith [hceil hnonneg]
    · push Not at hnonneg
      rw [Nat.ceil_eq_zero.mpr (le_of_lt hnonneg)]
      simp only [Nat.cast_zero]
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by
        have := hmem.1.1 ⟨n - 3, by omega⟩
        rw [tuple3_apply_third_last hn3] at this
        exact this)
      exact hx_pos
  exact_mod_cast hceil_lt

end Papers.arxiv_2203_03942
