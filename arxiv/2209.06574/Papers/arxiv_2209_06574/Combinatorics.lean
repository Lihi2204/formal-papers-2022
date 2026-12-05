module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. A. Penson, K. Górska, A. Horzela, G. H.
   E. Duchamp, "Hausdorff moment problem for combinatorial numbers of Brown and Tutte: exact
   solution", arXiv:2209.06574, https://arxiv.org/abs/2209.06574, DOI:
   https://doi.org/10.54550/ECA2023V3S2R15. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06574.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Combinatorial Integrality and Asymptotic Growth Radius of Brown--Tutte Numbers

Properties of the Brown--Tutte combinatorial numbers
$$A(M, n) = \frac{2 (2M + 3)!}{(M + 2)! M!} \, \frac{(4n + 2M + 1)!}{n! (3n + 2M + 3)!}$$
from Section 1 of Penson, Górska, Horzela, and Duchamp (`arXiv:2209.06574`,
*Enumerative Combinatorics and Applications* 3:2 (2023) #S2R15):

1. **Integrality (`Tutte-arXiv-cor.tex`, line 83)**:
   `brownTutte_eq_natCast`, `brownTutteNat`, and `natCast_brownTutteNat`: $A(M, n) \in \mathbb{N}$
   (with $1 \le A(M, n)$) for all $M, n \in \mathbb{N}$, proved via $p$-adic valuations and
   Legendre's factorial valuation formula.
2. **Asymptotic root limit (`Tutte-arXiv-cor.tex`, line 100)**:
   `brownTutte_succ_div`, `tendsto_brownTutte_ratio`, and `tendsto_brownTutte_rpow_inv`:
   $$\lim_{n \to \infty} \frac{A(M, n + 1)}{A(M, n)} = R = \frac{4^4}{3^3}
   \qquad\text{and}\qquad
   \lim_{n \to \infty} [A(M, n)]^{1/n} = R.$$

## Main declarations

* `Papers.arxiv_2209_06574.brownTutte_eq_natCast`
* `Papers.arxiv_2209_06574.brownTutteNat`
* `Papers.arxiv_2209_06574.brownTutteNat_pos`
* `Papers.arxiv_2209_06574.natCast_brownTutteNat`
* `Papers.arxiv_2209_06574.brownTutte_succ_div`
* `Papers.arxiv_2209_06574.tendsto_brownTutte_ratio`
* `Papers.arxiv_2209_06574.tendsto_brownTutte_rpow_inv`

## Source correspondence

* `Tutte-arXiv-cor.tex`:
  - Section 1 (line 83, "$A(M, n)$ are integers for all $M$ and $n$"):
    `brownTutte_eq_natCast`, `brownTutteNat`, `natCast_brownTutteNat`.
  - Section 1 (line 100, "$R = \lim_{n \to \infty} [A(M, n)]^{1/n} = 4^4 / 3^3$"):
    `brownTutte_succ_div`, `tendsto_brownTutte_ratio`, `tendsto_brownTutte_rpow_inv`.
-/

public section

namespace Papers.arxiv_2209_06574

open Filter Finset Nat Real
open scoped Topology

/-! ### 1. Integrality of the Brown--Tutte Numbers $A(M, n)$ -/

private lemma floor_add_div_eq {q a b : ℕ} (hq : 0 < q) :
    (q * a + b) / q = a + b / q := by
  rw [add_comm (q * a) b, Nat.add_mul_div_left b a hq, add_comm]

private lemma tut_step_ineq_odd_of_lt {q r₀ s₀ : ℕ} (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1)
    (hr₀ : r₀ < q) (hs₀ : s₀ < q) :
    (r₀ + 2) / q + r₀ / q + s₀ / q + (3 * s₀ + 2 * r₀ + 3) / q ≤
      (2 * r₀ + 3) / q + (4 * s₀ + 2 * r₀ + 1) / q := by
  rw [Nat.div_eq_of_lt hr₀, Nat.div_eq_of_lt hs₀, add_zero, add_zero]
  rcases lt_or_ge s₀ 2 with hs2 | hs_ge2
  · interval_cases s₀
    · simp only [mul_zero, zero_add]
      have hle : (r₀ + 2) / q ≤ (2 * r₀ + 1) / q := by
        rcases eq_or_ne r₀ 0 with rfl | hr0
        · rw [Nat.div_eq_of_lt (by omega)]
          exact Nat.zero_le _
        · exact Nat.div_le_div_right (by omega)
      omega
    · rw [show 3 * 1 + 2 * r₀ + 3 = 2 * r₀ + 6 by omega,
        show 4 * 1 + 2 * r₀ + 1 = 2 * r₀ + 5 by omega]
      have hle1 : (r₀ + 2) / q ≤ (2 * r₀ + 3) / q := Nat.div_le_div_right (by omega)
      by_cases hmod : (2 * r₀ + 6) % q = 0
      · obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod
        have hm_pos : 1 ≤ m := by
          by_contra hm0
          have : m = 0 := by omega
          subst this; omega
        have hm_lt4 : m < 4 := by
          by_contra hm4
          have : q * 4 ≤ q * m := Nat.mul_le_mul_left q (by omega)
          omega
        interval_cases m
        · omega
        · have hr₀_eq : r₀ + 3 = q := by omega
          have ha0 : (r₀ + 2) / q = 0 := Nat.div_eq_of_lt (by omega)
          have hX : 1 ≤ (2 * r₀ + 3) / q :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have hY : (2 * r₀ + 6) / q ≤ (2 * r₀ + 5) / q + 1 := by
            calc (2 * r₀ + 6) / q
                ≤ ((2 * r₀ + 5) + q) / q := Nat.div_le_div_right (by omega)
              _ = (2 * r₀ + 5) / q + 1 := Nat.add_div_right _ (by omega)
          omega
        · omega
      · have hdiv_mod := Nat.div_add_mod (2 * r₀ + 6) q
        have hmod1 : 1 ≤ (2 * r₀ + 6) % q := Nat.pos_of_ne_zero hmod
        have hY : (2 * r₀ + 6) / q ≤ (2 * r₀ + 5) / q :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
        omega
  · have hle1 : (r₀ + 2) / q ≤ (2 * r₀ + 3) / q := Nat.div_le_div_right (by omega)
    have hle2 : (3 * s₀ + 2 * r₀ + 3) / q ≤ (4 * s₀ + 2 * r₀ + 1) / q :=
      Nat.div_le_div_right (by omega)
    omega

private lemma tut_step_ineq_odd (q M n : ℕ) (hq3 : 3 ≤ q) (hq_odd : q % 2 = 1) :
    (M + 2) / q + M / q + n / q + (3 * n + 2 * M + 3) / q ≤
      (2 * M + 3) / q + (4 * n + 2 * M + 1) / q := by
  have hq : 0 < q := by omega
  set M₁ := M / q
  set M₀ := M % q
  set n₁ := n / q
  set n₀ := n % q
  have hM : M = q * M₁ + M₀ := (Nat.div_add_mod M q).symm
  have hn : n = q * n₁ + n₀ := (Nat.div_add_mod n q).symm
  have hM₀ : M₀ < q := Nat.mod_lt M hq
  have hn₀ : n₀ < q := Nat.mod_lt n hq
  have h1 : (M + 2) / q = M₁ + (M₀ + 2) / q := by
    rw [show M + 2 = q * M₁ + (M₀ + 2) by omega, floor_add_div_eq hq]
  have h2 : M₁ = M₁ + M₀ / q := by
    calc M₁ = M / q := rfl
      _ = (q * M₁ + M₀) / q := by rw [← hM]
      _ = M₁ + M₀ / q := floor_add_div_eq hq
  have h3 : n₁ = n₁ + n₀ / q := by
    calc n₁ = n / q := rfl
      _ = (q * n₁ + n₀) / q := by rw [← hn]
      _ = n₁ + n₀ / q := floor_add_div_eq hq
  have h4 : (3 * n + 2 * M + 3) / q = (3 * n₁ + 2 * M₁) + (3 * n₀ + 2 * M₀ + 3) / q := by
    have h4eq : 3 * n + 2 * M + 3 = q * (3 * n₁ + 2 * M₁) + (3 * n₀ + 2 * M₀ + 3) := by
      calc 3 * n + 2 * M + 3
          = 3 * (q * n₁ + n₀) + 2 * (q * M₁ + M₀) + 3 := by rw [← hM, ← hn]
        _ = q * (3 * n₁ + 2 * M₁) + (3 * n₀ + 2 * M₀ + 3) := by ring
    rw [h4eq, floor_add_div_eq hq]
  have h5 : (2 * M + 3) / q = 2 * M₁ + (2 * M₀ + 3) / q := by
    have h5eq : 2 * M + 3 = q * (2 * M₁) + (2 * M₀ + 3) := by
      calc 2 * M + 3
          = 2 * (q * M₁ + M₀) + 3 := by rw [← hM]
        _ = q * (2 * M₁) + (2 * M₀ + 3) := by ring
    rw [h5eq, floor_add_div_eq hq]
  have h6 : (4 * n + 2 * M + 1) / q = (4 * n₁ + 2 * M₁) + (4 * n₀ + 2 * M₀ + 1) / q := by
    have h6eq : 4 * n + 2 * M + 1 = q * (4 * n₁ + 2 * M₁) + (4 * n₀ + 2 * M₀ + 1) := by
      calc 4 * n + 2 * M + 1
          = 4 * (q * n₁ + n₀) + 2 * (q * M₁ + M₀) + 1 := by rw [← hM, ← hn]
        _ = q * (4 * n₁ + 2 * M₁) + (4 * n₀ + 2 * M₀ + 1) := by ring
    rw [h6eq, floor_add_div_eq hq]
  change (M + 2) / q + M₁ + n₁ + (3 * n + 2 * M + 3) / q ≤
    (2 * M + 3) / q + (4 * n + 2 * M + 1) / q
  rw [h1, h4, h5, h6]
  have hbase := tut_step_ineq_odd_of_lt hq3 hq_odd hM₀ hn₀
  set a := (M₀ + 2) / q
  set b := M₀ / q
  set c := n₀ / q
  set d := (3 * n₀ + 2 * M₀ + 3) / q
  set e := (2 * M₀ + 3) / q
  set f := (4 * n₀ + 2 * M₀ + 1) / q
  omega

private lemma tut_step_ineq_two (M n : ℕ) :
    (M + 2) / 2 + M / 2 + n / 2 + (3 * n + 2 * M + 3) / 2 ≤
      (2 * M + 3) / 2 + (4 * n + 2 * M + 1) / 2 + (if M % 2 = 0 then 1 else 0) := by
  set M₁ := M / 2
  set M₀ := M % 2
  set n₁ := n / 2
  set n₀ := n % 2
  have hM : M = 2 * M₁ + M₀ := (Nat.div_add_mod M 2).symm
  have hn : n = 2 * n₁ + n₀ := (Nat.div_add_mod n 2).symm
  have hM₀ : M₀ < 2 := Nat.mod_lt M (by decide)
  have hn₀ : n₀ < 2 := Nat.mod_lt n (by decide)
  have h1 : (M + 2) / 2 = M₁ + (M₀ + 2) / 2 := by
    rw [show M + 2 = 2 * M₁ + (M₀ + 2) by omega, floor_add_div_eq (by decide)]
  have h2 : M₁ = M₁ + M₀ / 2 := by
    calc M₁ = M / 2 := rfl
      _ = (2 * M₁ + M₀) / 2 := by rw [← hM]
      _ = M₁ + M₀ / 2 := floor_add_div_eq (by decide)
  have h3 : n₁ = n₁ + n₀ / 2 := by
    calc n₁ = n / 2 := rfl
      _ = (2 * n₁ + n₀) / 2 := by rw [← hn]
      _ = n₁ + n₀ / 2 := floor_add_div_eq (by decide)
  have h4 : (3 * n + 2 * M + 3) / 2 = (3 * n₁ + 2 * M₁) + (3 * n₀ + 2 * M₀ + 3) / 2 := by
    rw [show 3 * n + 2 * M + 3 = 2 * (3 * n₁ + 2 * M₁) + (3 * n₀ + 2 * M₀ + 3) by omega,
      floor_add_div_eq (by decide)]
  have h5 : (2 * M + 3) / 2 = 2 * M₁ + (2 * M₀ + 3) / 2 := by
    rw [show 2 * M + 3 = 2 * (2 * M₁) + (2 * M₀ + 3) by omega, floor_add_div_eq (by decide)]
  have h6 : (4 * n + 2 * M + 1) / 2 = (4 * n₁ + 2 * M₁) + (4 * n₀ + 2 * M₀ + 1) / 2 := by
    rw [show 4 * n + 2 * M + 1 = 2 * (4 * n₁ + 2 * M₁) + (4 * n₀ + 2 * M₀ + 1) by omega,
      floor_add_div_eq (by decide)]
  change (M + 2) / 2 + M₁ + n₁ + (3 * n + 2 * M + 3) / 2 ≤
    (2 * M + 3) / 2 + (4 * n + 2 * M + 1) / 2 + (if M₀ = 0 then 1 else 0)
  rw [h1, h4, h5, h6]
  have hbase :
      (M₀ + 2) / 2 + M₀ / 2 + n₀ / 2 + (3 * n₀ + 2 * M₀ + 3) / 2 ≤
        (2 * M₀ + 3) / 2 + (4 * n₀ + 2 * M₀ + 1) / 2 + (if M₀ = 0 then 1 else 0) := by
    interval_cases M₀ <;> interval_cases n₀ <;> decide
  set a := (M₀ + 2) / 2
  set b := M₀ / 2
  set c := n₀ / 2
  set d := (3 * n₀ + 2 * M₀ + 3) / 2
  set e := (2 * M₀ + 3) / 2
  set f := (4 * n₀ + 2 * M₀ + 1) / 2
  omega

private lemma tut_step_ineq_two_pow_of_lt {k r₀ s₀ : ℕ} (hk2 : 2 ≤ k)
    (hr₀ : r₀ < 2 ^ k) (hs₀ : s₀ < 2 ^ k) :
    (r₀ + 2) / 2 ^ k + r₀ / 2 ^ k + s₀ / 2 ^ k + (3 * s₀ + 2 * r₀ + 3) / 2 ^ k ≤
      (2 * r₀ + 3) / 2 ^ k + (4 * s₀ + 2 * r₀ + 1) / 2 ^ k +
        (if r₀ + 3 = 2 ^ (k - 1) ∧ s₀ = 1 then 1 else 0) := by
  set q := 2 ^ k
  set h := 2 ^ (k - 1)
  have hq_eq : q = 2 * h := by
    have hk_sub : k = (k - 1) + 1 := by omega
    calc q = 2 ^ ((k - 1) + 1) := by rw [← hk_sub]
      _ = 2 * 2 ^ (k - 1) := by rw [pow_succ, mul_comm]
  have hh2 : 2 ≤ h := by
    have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [h] using this
  have hq4 : 4 ≤ q := by omega
  rw [Nat.div_eq_of_lt hr₀, Nat.div_eq_of_lt hs₀, add_zero, add_zero]
  by_cases hcrit : r₀ + 3 = h ∧ s₀ = 1
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcrit hn)]
    rcases hcrit with ⟨hr₀_eq, rfl⟩
    have ha0 : (r₀ + 2) / q = 0 := Nat.div_eq_of_lt (by omega)
    have hb1 : (3 * 1 + 2 * r₀ + 3) / q = 1 := by
      rw [show 3 * 1 + 2 * r₀ + 3 = q by omega, Nat.div_self (by omega)]
    rw [ha0, hb1]
    exact Nat.le_add_left 1 _
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hcrit), add_zero]
    rcases lt_or_ge s₀ 2 with hs2 | hs_ge2
    · interval_cases s₀
      · simp only [mul_zero, zero_add]
        have hle : (r₀ + 2) / q ≤ (2 * r₀ + 1) / q := by
          rcases eq_or_ne r₀ 0 with rfl | hr0
          · rw [Nat.div_eq_of_lt (by omega)]
            exact Nat.zero_le _
          · exact Nat.div_le_div_right (by omega)
        omega
      · rw [show 3 * 1 + 2 * r₀ + 3 = 2 * r₀ + 6 by omega,
          show 4 * 1 + 2 * r₀ + 1 = 2 * r₀ + 5 by omega]
        have hle1 : (r₀ + 2) / q ≤ (2 * r₀ + 3) / q := Nat.div_le_div_right (by omega)
        by_cases hmod : (2 * r₀ + 6) % q = 0
        · obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hmod
          have hm_pos : 1 ≤ m := by
            by_contra hm0
            have : m = 0 := by omega
            subst this; omega
          have hm_lt4 : m < 4 := by
            by_contra hm4
            have : q * 4 ≤ q * m := Nat.mul_le_mul_left q (by omega)
            omega
          interval_cases m
          · rw [hq_eq] at hm
            have hr₀_eq : r₀ + 3 = h := by
              generalize hh_var : h = H at hm ⊢
              omega
            exact False.elim (hcrit ⟨hr₀_eq, rfl⟩)
          · have hr₀_eq : r₀ + 3 = q := by
              generalize hq_var : q = Q at hm
              omega
            have ha0 : (r₀ + 2) / q = 0 := Nat.div_eq_of_lt (by omega)
            have hX : 1 ≤ (2 * r₀ + 3) / q :=
              (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
            have hY : (2 * r₀ + 6) / q ≤ (2 * r₀ + 5) / q + 1 := by
              calc (2 * r₀ + 6) / q
                  ≤ ((2 * r₀ + 5) + q) / q := Nat.div_le_div_right (by omega)
                _ = (2 * r₀ + 5) / q + 1 := Nat.add_div_right _ (by omega)
            omega
          · have hm3 : 2 * r₀ + 6 = 3 * q := by
              generalize hq_var : q = Q at hm
              omega
            have ha1 : (r₀ + 2) / q ≤ 1 :=
              Nat.lt_succ_iff.mp
                ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; omega))
            have hX : 2 ≤ (2 * r₀ + 3) / q :=
              (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
            have hY : (2 * r₀ + 6) / q ≤ (2 * r₀ + 5) / q + 1 := by
              calc (2 * r₀ + 6) / q
                  ≤ ((2 * r₀ + 5) + q) / q := Nat.div_le_div_right (by omega)
                _ = (2 * r₀ + 5) / q + 1 := Nat.add_div_right _ (by omega)
            omega
        · have hdiv_mod := Nat.div_add_mod (2 * r₀ + 6) q
          have hmod1 : 1 ≤ (2 * r₀ + 6) % q := Nat.pos_of_ne_zero hmod
          have hY : (2 * r₀ + 6) / q ≤ (2 * r₀ + 5) / q :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
          omega
    · have hle1 : (r₀ + 2) / q ≤ (2 * r₀ + 3) / q := Nat.div_le_div_right (by omega)
      have hle2 : (3 * s₀ + 2 * r₀ + 3) / q ≤ (4 * s₀ + 2 * r₀ + 1) / q :=
        Nat.div_le_div_right (by omega)
      omega

private lemma tut_step_ineq_two_pow (k M n : ℕ) (hk2 : 2 ≤ k) :
    (M + 2) / 2 ^ k + M / 2 ^ k + n / 2 ^ k + (3 * n + 2 * M + 3) / 2 ^ k ≤
      (2 * M + 3) / 2 ^ k + (4 * n + 2 * M + 1) / 2 ^ k +
        (if M % 2 ^ k + 3 = 2 ^ (k - 1) ∧ n % 2 ^ k = 1 then 1 else 0) := by
  set q := 2 ^ k
  have hq : 0 < q := pow_pos (by decide) k
  set M₁ := M / q
  set M₀ := M % q
  set n₁ := n / q
  set n₀ := n % q
  have hM : M = q * M₁ + M₀ := (Nat.div_add_mod M q).symm
  have hn : n = q * n₁ + n₀ := (Nat.div_add_mod n q).symm
  have hM₀ : M₀ < q := Nat.mod_lt M hq
  have hn₀ : n₀ < q := Nat.mod_lt n hq
  have h1 : (M + 2) / q = M₁ + (M₀ + 2) / q := by
    rw [show M + 2 = q * M₁ + (M₀ + 2) by omega, floor_add_div_eq hq]
  have h2 : M₁ = M₁ + M₀ / q := by
    calc M₁ = M / q := rfl
      _ = (q * M₁ + M₀) / q := by rw [← hM]
      _ = M₁ + M₀ / q := floor_add_div_eq hq
  have h3 : n₁ = n₁ + n₀ / q := by
    calc n₁ = n / q := rfl
      _ = (q * n₁ + n₀) / q := by rw [← hn]
      _ = n₁ + n₀ / q := floor_add_div_eq hq
  have h4 : (3 * n + 2 * M + 3) / q = (3 * n₁ + 2 * M₁) + (3 * n₀ + 2 * M₀ + 3) / q := by
    have h4eq : 3 * n + 2 * M + 3 = q * (3 * n₁ + 2 * M₁) + (3 * n₀ + 2 * M₀ + 3) := by
      calc 3 * n + 2 * M + 3
          = 3 * (q * n₁ + n₀) + 2 * (q * M₁ + M₀) + 3 := by rw [← hM, ← hn]
        _ = q * (3 * n₁ + 2 * M₁) + (3 * n₀ + 2 * M₀ + 3) := by ring
    rw [h4eq, floor_add_div_eq hq]
  have h5 : (2 * M + 3) / q = 2 * M₁ + (2 * M₀ + 3) / q := by
    have h5eq : 2 * M + 3 = q * (2 * M₁) + (2 * M₀ + 3) := by
      calc 2 * M + 3
          = 2 * (q * M₁ + M₀) + 3 := by rw [← hM]
        _ = q * (2 * M₁) + (2 * M₀ + 3) := by ring
    rw [h5eq, floor_add_div_eq hq]
  have h6 : (4 * n + 2 * M + 1) / q = (4 * n₁ + 2 * M₁) + (4 * n₀ + 2 * M₀ + 1) / q := by
    have h6eq : 4 * n + 2 * M + 1 = q * (4 * n₁ + 2 * M₁) + (4 * n₀ + 2 * M₀ + 1) := by
      calc 4 * n + 2 * M + 1
          = 4 * (q * n₁ + n₀) + 2 * (q * M₁ + M₀) + 1 := by rw [← hM, ← hn]
        _ = q * (4 * n₁ + 2 * M₁) + (4 * n₀ + 2 * M₀ + 1) := by ring
    rw [h6eq, floor_add_div_eq hq]
  change (M + 2) / q + M₁ + n₁ + (3 * n + 2 * M + 3) / q ≤
    (2 * M + 3) / q + (4 * n + 2 * M + 1) / q +
      (if M₀ + 3 = 2 ^ (k - 1) ∧ n₀ = 1 then 1 else 0)
  rw [h1, h4, h5, h6]
  have hbase := tut_step_ineq_two_pow_of_lt hk2 hM₀ hn₀
  set a := (M₀ + 2) / q
  set b := M₀ / q
  set c := n₀ / q
  set d := (3 * n₀ + 2 * M₀ + 3) / q
  set e := (2 * M₀ + 3) / q
  set f := (4 * n₀ + 2 * M₀ + 1) / q
  omega

private lemma tut_two_pow_excess_sum_le_one (M n B : ℕ) :
    (if M % 2 = 0 then 1 else 0) +
      ∑ k ∈ Finset.Ico 2 B, (if M % 2 ^ k + 3 = 2 ^ (k - 1) ∧ n % 2 ^ k = 1 then 1 else 0) ≤ 1 := by
  by_cases hM_even : M % 2 = 0
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hM_even hn)]
    have hzero :
        (∑ k ∈ Finset.Ico 2 B,
          if M % 2 ^ k + 3 = 2 ^ (k - 1) ∧ n % 2 ^ k = 1 then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have hnot : ¬ (M % 2 ^ k + 3 = 2 ^ (k - 1) ∧ n % 2 ^ k = 1) := by
        intro ⟨hM_eq, _⟩
        have hdvd2_k : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
        have hdvd2_k1 : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (by omega)
        have hM_mod2 : (M % 2 ^ k) % 2 = 0 := by
          rw [Nat.mod_mod_of_dvd M hdvd2_k, hM_even]
        omega
      simp [hnot]
    rw [hzero]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hM_even), zero_add]
    set S := (Finset.Ico 2 B).filter (fun k ↦ M % 2 ^ k + 3 = 2 ^ (k - 1) ∧ n % 2 ^ k = 1)
    have hsum_eq :
        (∑ k ∈ Finset.Ico 2 B,
          if M % 2 ^ k + 3 = 2 ^ (k - 1) ∧ n % 2 ^ k = 1 then 1 else 0) = S.card := by
      simp [S, Finset.sum_boole]
    rw [hsum_eq]
    refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_
    obtain ⟨hk₁_ico, hM₁, _⟩ := Finset.mem_filter.mp hk₁
    obtain ⟨hk₂_ico, hM₂, _⟩ := Finset.mem_filter.mp hk₂
    have hk₁_2 : 2 ≤ k₁ := (Finset.mem_Ico.mp hk₁_ico).1
    have hk₂_2 : 2 ≤ k₂ := (Finset.mem_Ico.mp hk₂_ico).1
    have hmod_eq : ∀ k : ℕ, 2 ≤ k → M % 2 ^ k + 3 = 2 ^ (k - 1) →
        (M + 3) % 2 ^ k = 2 ^ (k - 1) := by
      intro k hk2 hMk
      have hk_sub : k = (k - 1) + 1 := by omega
      have hq_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
        calc 2 ^ k = 2 ^ ((k - 1) + 1) := by rw [← hk_sub]
          _ = 2 * 2 ^ (k - 1) := by rw [pow_succ, mul_comm]
      have hh_pos : 0 < 2 ^ (k - 1) := pow_pos (by decide) (k - 1)
      calc (M + 3) % 2 ^ k
          = (2 ^ k * (M / 2 ^ k) + (M % 2 ^ k + 3)) % 2 ^ k := by
              rw [← add_assoc, Nat.div_add_mod]
        _ = (M % 2 ^ k + 3) % 2 ^ k := Nat.mul_add_mod _ _ _
        _ = 2 ^ (k - 1) % 2 ^ k := by rw [hMk]
        _ = 2 ^ (k - 1) := Nat.mod_eq_of_lt (by omega)
    have hm₁ := hmod_eq k₁ hk₁_2 hM₁
    have hm₂ := hmod_eq k₂ hk₂_2 hM₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd1_k2 : 2 ^ k₁ ∣ 2 ^ k₂ := Nat.pow_dvd_pow 2 (by omega)
      have hdvd1 : 2 ^ k₁ ∣ 2 ^ (k₂ - 1) := Nat.pow_dvd_pow 2 (by omega)
      have h0 : (M + 3) % 2 ^ k₁ = 0 := by
        rw [← Nat.mod_mod_of_dvd (M + 3) hdvd1_k2, hm₂, Nat.mod_eq_zero_of_dvd hdvd1]
      have hpos : 0 < 2 ^ (k₁ - 1) := pow_pos (by decide) (k₁ - 1)
      omega
    · have hdvd2_k1 : 2 ^ k₂ ∣ 2 ^ k₁ := Nat.pow_dvd_pow 2 (by omega)
      have hdvd2 : 2 ^ k₂ ∣ 2 ^ (k₁ - 1) := Nat.pow_dvd_pow 2 (by omega)
      have h0 : (M + 3) % 2 ^ k₂ = 0 := by
        rw [← Nat.mod_mod_of_dvd (M + 3) hdvd2_k1, hm₁, Nat.mod_eq_zero_of_dvd hdvd2]
      have hpos : 0 < 2 ^ (k₂ - 1) := pow_pos (by decide) (k₂ - 1)
      omega

private lemma factorization_factorial_eq_sum (p k B : ℕ) (hp : p.Prime) (hkB : k < p ^ B) :
    (k !).factorization p = ∑ i ∈ Finset.Ico 1 B, k / p ^ i := by
  rcases eq_or_ne B 0 with rfl | hB0
  · have hk0 : k = 0 := by simpa using hkB
    subst hk0; simp
  · have hlog : Nat.log p k < B := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp; omega
      · exact (Nat.log_lt_iff_lt_pow hp.one_lt hk0).mpr hkB
    exact Nat.factorization_factorial hp hlog

private lemma factorization_tut_denom_le_num (p M n : ℕ) (hp : p.Prime) :
    ((M + 2)! * M ! * n ! * (3 * n + 2 * M + 3)!).factorization p ≤
      (2 * (2 * M + 3)! * (4 * n + 2 * M + 1)!).factorization p := by
  have hp_gt1 : 1 < p := hp.one_lt
  set B : ℕ := 4 * n + 2 * M + 4
  have hB1 : M + 2 < p ^ B := lt_of_lt_of_le (by omega) (Nat.lt_pow_self hp_gt1).le
  have hB2 : M < p ^ B := lt_of_lt_of_le (by omega) (Nat.lt_pow_self hp_gt1).le
  have hB3 : n < p ^ B := lt_of_lt_of_le (by omega) (Nat.lt_pow_self hp_gt1).le
  have hB4 : 3 * n + 2 * M + 3 < p ^ B := lt_of_lt_of_le (by omega) (Nat.lt_pow_self hp_gt1).le
  have hB5 : 2 * M + 3 < p ^ B := lt_of_lt_of_le (by omega) (Nat.lt_pow_self hp_gt1).le
  have hB6 : 4 * n + 2 * M + 1 < p ^ B := lt_of_lt_of_le (by omega) (Nat.lt_pow_self hp_gt1).le
  have hne1 : (M + 2)! ≠ 0 := Nat.factorial_ne_zero _
  have hne2 : M ! ≠ 0 := Nat.factorial_ne_zero _
  have hne3 : n ! ≠ 0 := Nat.factorial_ne_zero _
  have hne4 : (3 * n + 2 * M + 3)! ≠ 0 := Nat.factorial_ne_zero _
  have hne5 : (2 * M + 3)! ≠ 0 := Nat.factorial_ne_zero _
  have hne6 : (4 * n + 2 * M + 1)! ≠ 0 := Nat.factorial_ne_zero _
  rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero hne1 hne2) hne3) hne4,
    Nat.factorization_mul (mul_ne_zero hne1 hne2) hne3,
    Nat.factorization_mul hne1 hne2,
    Nat.factorization_mul (mul_ne_zero (by decide) hne5) hne6,
    Nat.factorization_mul (by decide) hne5]
  simp only [Finsupp.coe_add, Pi.add_apply]
  rw [factorization_factorial_eq_sum p (M + 2) B hp hB1,
    factorization_factorial_eq_sum p M B hp hB2,
    factorization_factorial_eq_sum p n B hp hB3,
    factorization_factorial_eq_sum p (3 * n + 2 * M + 3) B hp hB4,
    factorization_factorial_eq_sum p (2 * M + 3) B hp hB5,
    factorization_factorial_eq_sum p (4 * n + 2 * M + 1) B hp hB6]
  simp only [← Finset.sum_add_distrib]
  rcases eq_or_ne p 2 with rfl | hp_ne
  · have hp2_val : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self (by decide)
    rw [hp2_val]
    have hsub : Finset.Ico 1 B = insert 1 (Finset.Ico 2 B) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsub, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp)]
    simp only [pow_one]
    have h1 := tut_step_ineq_two M n
    have hrest :
        ∑ x ∈ Finset.Ico 2 B,
          ((M + 2) / 2 ^ x + M / 2 ^ x + n / 2 ^ x + (3 * n + 2 * M + 3) / 2 ^ x) ≤
        ∑ x ∈ Finset.Ico 2 B,
          ((2 * M + 3) / 2 ^ x + (4 * n + 2 * M + 1) / 2 ^ x +
            (if M % 2 ^ x + 3 = 2 ^ (x - 1) ∧ n % 2 ^ x = 1 then 1 else 0)) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      exact tut_step_ineq_two_pow k M n (Finset.mem_Ico.mp hk).1
    simp only [Finset.sum_add_distrib] at hrest ⊢
    have hexcess := tut_two_pow_excess_sum_le_one M n B
    omega
  · rcases Nat.Prime.odd_of_ne_two hp hp_ne with ⟨m, rfl⟩
    have hodd : (2 * m + 1) % 2 = 1 := by omega
    have hp3 : 3 ≤ 2 * m + 1 := by have := hp.two_le; omega
    have hsum_step :
        ∑ k ∈ Finset.Ico 1 B,
          ((M + 2) / (2 * m + 1) ^ k + M / (2 * m + 1) ^ k +
            n / (2 * m + 1) ^ k + (3 * n + 2 * M + 3) / (2 * m + 1) ^ k) ≤
        ∑ k ∈ Finset.Ico 1 B,
          ((2 * M + 3) / (2 * m + 1) ^ k + (4 * n + 2 * M + 1) / (2 * m + 1) ^ k) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hpk3 : 3 ≤ (2 * m + 1) ^ k :=
        le_trans hp3 (Nat.le_self_pow (by omega) (2 * m + 1))
      have hpk_odd : ((2 * m + 1) ^ k) % 2 = 1 := by
        rw [Nat.pow_mod, hodd, one_pow, Nat.one_mod]
      exact tut_step_ineq_odd ((2 * m + 1) ^ k) M n hpk3 hpk_odd
    simp only [Finset.sum_add_distrib] at hsum_step ⊢
    omega

private lemma tut_denom_dvd_num (M n : ℕ) :
    (M + 2)! * M ! * n ! * (3 * n + 2 * M + 3)! ∣
      2 * (2 * M + 3)! * (4 * n + 2 * M + 1)! := by
  set D := (M + 2)! * M ! * n ! * (3 * n + 2 * M + 3)!
  set N := 2 * (2 * M + 3)! * (4 * n + 2 * M + 1)!
  have hD_pos : 0 < D := by positivity
  have hN_pos : 0 < N := by positivity
  rw [← Nat.factorization_le_iff_dvd hD_pos.ne' hN_pos.ne']
  intro p
  by_cases hp : p.Prime
  · exact factorization_tut_denom_le_num p M n hp
  · simp [Nat.factorization_eq_zero_of_not_prime, hp]

/-- **Integrality of the Brown--Tutte numbers** (`Tutte-arXiv-cor.tex`, line 83):
for all $M, n \in \mathbb{N}$, $A(M, n)$ is a positive integer ($1 \le A(M, n)$). -/
theorem brownTutte_eq_natCast (M n : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ brownTutte M n = (k : ℚ) := by
  have hdvd := tut_denom_dvd_num M n
  set D := (M + 2)! * M ! * n ! * (3 * n + 2 * M + 3)!
  set N := 2 * (2 * M + 3)! * (4 * n + 2 * M + 1)!
  have hD_pos : (0 : ℚ) < (D : ℚ) := by positivity
  have hcast : brownTutte M n = ((N / D : ℕ) : ℚ) := by
    rw [brownTutte_def, tuttePrefactor_def, Nat.cast_div hdvd hD_pos.ne']
    dsimp only [N, D]
    push_cast
    ring
  refine ⟨N / D, ?_, hcast⟩
  by_contra hlt
  have hz : N / D = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hlt)
  rw [hz, Nat.cast_zero] at hcast
  linarith [brownTutte_pos M n]

/-- Positive natural-number value of the Brown--Tutte number $A(M, n) \in \mathbb{N}$. -/
noncomputable def brownTutteNat (M n : ℕ) : ℕ :=
  (brownTutte_eq_natCast M n).choose

/-- Positivity `1 ≤ brownTutteNat M n`. -/
theorem brownTutteNat_pos (M n : ℕ) : 1 ≤ brownTutteNat M n :=
  (brownTutte_eq_natCast M n).choose_spec.1

/-- Rational cast identity `(brownTutteNat M n : ℚ) = brownTutte M n`. -/
theorem natCast_brownTutteNat (M n : ℕ) : (brownTutteNat M n : ℚ) = brownTutte M n :=
  (brownTutte_eq_natCast M n).choose_spec.2.symm

/-! ### 2. Asymptotic Ratio and Growth Radius Limit -/

/-- Exact rational recursion ratio $A(M, n + 1) / A(M, n)$ for $M, n \in \mathbb{N}$. -/
theorem brownTutte_succ_div (M n : ℕ) :
    (brownTutte M (n + 1) : ℝ) / (brownTutte M n : ℝ) =
      (((4 * (n : ℝ) + 2 * (M : ℝ) + 5) * (4 * (n : ℝ) + 2 * (M : ℝ) + 4) *
        (4 * (n : ℝ) + 2 * (M : ℝ) + 3) * (4 * (n : ℝ) + 2 * (M : ℝ) + 2)) /
       (((n : ℝ) + 1) * (3 * (n : ℝ) + 2 * (M : ℝ) + 6) *
        (3 * (n : ℝ) + 2 * (M : ℝ) + 5) * (3 * (n : ℝ) + 2 * (M : ℝ) + 4))) := by
  have hnum : (4 * (n + 1) + 2 * M + 1)! =
      ((4 * n + 2 * M + 5) * (4 * n + 2 * M + 4) * (4 * n + 2 * M + 3) * (4 * n + 2 * M + 2)) *
        (4 * n + 2 * M + 1)! := by
    rw [show 4 * (n + 1) + 2 * M + 1 = (4 * n + 2 * M + 4) + 1 by omega, Nat.factorial_succ,
      show 4 * n + 2 * M + 4 = (4 * n + 2 * M + 3) + 1 by omega, Nat.factorial_succ,
      show 4 * n + 2 * M + 3 = (4 * n + 2 * M + 2) + 1 by omega, Nat.factorial_succ,
      show 4 * n + 2 * M + 2 = (4 * n + 2 * M + 1) + 1 by omega, Nat.factorial_succ]
    ring
  have hden : (3 * (n + 1) + 2 * M + 3)! =
      ((3 * n + 2 * M + 6) * (3 * n + 2 * M + 5) * (3 * n + 2 * M + 4)) *
        (3 * n + 2 * M + 3)! := by
    rw [show 3 * (n + 1) + 2 * M + 3 = (3 * n + 2 * M + 5) + 1 by omega, Nat.factorial_succ,
      show 3 * n + 2 * M + 5 = (3 * n + 2 * M + 4) + 1 by omega, Nat.factorial_succ,
      show 3 * n + 2 * M + 4 = (3 * n + 2 * M + 3) + 1 by omega, Nat.factorial_succ]
    ring
  rw [brownTutte_def, brownTutte_def]
  push_cast
  have hnumR : ((4 * (n + 1) + 2 * M + 1)! : ℝ) =
      (((4 * (n : ℝ) + 2 * (M : ℝ) + 5) * (4 * (n : ℝ) + 2 * (M : ℝ) + 4) *
        (4 * (n : ℝ) + 2 * (M : ℝ) + 3) * (4 * (n : ℝ) + 2 * (M : ℝ) + 2))) *
        ((4 * n + 2 * M + 1)! : ℝ) := by
    exact_mod_cast hnum
  have hdenR : ((3 * (n + 1) + 2 * M + 3)! : ℝ) =
      (((3 * (n : ℝ) + 2 * (M : ℝ) + 6) * (3 * (n : ℝ) + 2 * (M : ℝ) + 5) *
        (3 * (n : ℝ) + 2 * (M : ℝ) + 4))) *
        ((3 * n + 2 * M + 3)! : ℝ) := by
    exact_mod_cast hden
  have hfnR : ((n + 1)! : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hP : (tuttePrefactor M : ℝ) ≠ 0 := by exact_mod_cast (tuttePrefactor_pos M).ne'
  have hf1 : ((4 * n + 2 * M + 1)! : ℝ) ≠ 0 := by positivity
  have hf2 : ((3 * n + 2 * M + 3)! : ℝ) ≠ 0 := by positivity
  have hfn : (n ! : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hd1 : 3 * (n : ℝ) + 2 * (M : ℝ) + 6 ≠ 0 := by positivity
  have hd2 : 3 * (n : ℝ) + 2 * (M : ℝ) + 5 ≠ 0 := by positivity
  have hd3 : 3 * (n : ℝ) + 2 * (M : ℝ) + 4 ≠ 0 := by positivity
  rw [hnumR, hdenR, hfnR]
  field_simp [hP, hf1, hf2, hfn, hn1, hd1, hd2, hd3]

private lemma tendsto_four_add_div (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ (4 * (n : ℝ) + a) / ((n : ℝ) + b)) atTop (𝓝 4) := by
  have hcongr :
      ∀ᶠ n : ℕ in atTop,
        (4 * (n : ℝ) + a) / ((n : ℝ) + b) = (4 + a * (n : ℝ)⁻¹) / (1 + b * (n : ℝ)⁻¹) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn0]
  rw [tendsto_congr' hcongr]
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa [Pi.div_def] using ((tendsto_const_nhds.add (hinv.const_mul a)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul b)) (by norm_num))

private lemma tendsto_four_add_div_three (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ (4 * (n : ℝ) + a) / (3 * (n : ℝ) + b)) atTop (𝓝 (4 / 3)) := by
  have hcongr :
      ∀ᶠ n : ℕ in atTop,
        (4 * (n : ℝ) + a) / (3 * (n : ℝ) + b) = (4 + a * (n : ℝ)⁻¹) / (3 + b * (n : ℝ)⁻¹) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn0]
  rw [tendsto_congr' hcongr]
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa [Pi.div_def] using (((tendsto_const_nhds (x := (4 : ℝ))).add (hinv.const_mul a)).div
    ((tendsto_const_nhds (x := (3 : ℝ))).add (hinv.const_mul b)) (by norm_num))

/-- Asymptotic ratio limit $\lim_{n \to \infty} A(M, n + 1) / A(M, n) = R = 4^4 / 3^3$. -/
theorem tendsto_brownTutte_ratio (M : ℕ) :
    Tendsto (fun n : ℕ ↦ (brownTutte M (n + 1) : ℝ) / (brownTutte M n : ℝ))
      atTop (𝓝 tutteRadius) := by
  simp_rw [brownTutte_succ_div]
  have hfac :
      (fun n : ℕ ↦
        (((4 * (n : ℝ) + 2 * (M : ℝ) + 5) * (4 * (n : ℝ) + 2 * (M : ℝ) + 4) *
          (4 * (n : ℝ) + 2 * (M : ℝ) + 3) * (4 * (n : ℝ) + 2 * (M : ℝ) + 2)) /
         (((n : ℝ) + 1) * (3 * (n : ℝ) + 2 * (M : ℝ) + 6) *
          (3 * (n : ℝ) + 2 * (M : ℝ) + 5) * (3 * (n : ℝ) + 2 * (M : ℝ) + 4)))) =
      fun n : ℕ ↦
        ((4 * (n : ℝ) + (2 * (M : ℝ) + 5)) / ((n : ℝ) + 1)) *
        ((4 * (n : ℝ) + (2 * (M : ℝ) + 4)) / (3 * (n : ℝ) + (2 * (M : ℝ) + 6))) *
        ((4 * (n : ℝ) + (2 * (M : ℝ) + 3)) / (3 * (n : ℝ) + (2 * (M : ℝ) + 5))) *
        ((4 * (n : ℝ) + (2 * (M : ℝ) + 2)) / (3 * (n : ℝ) + (2 * (M : ℝ) + 4))) := by
    ext n
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hd1 : 3 * (n : ℝ) + (2 * (M : ℝ) + 6) ≠ 0 := by positivity
    have hd2 : 3 * (n : ℝ) + (2 * (M : ℝ) + 5) ≠ 0 := by positivity
    have hd3 : 3 * (n : ℝ) + (2 * (M : ℝ) + 4) ≠ 0 := by positivity
    field_simp [hn1, hd1, hd2, hd3]
    ring
  rw [hfac, tutteRadius_eq]
  have h1 := tendsto_four_add_div (2 * (M : ℝ) + 5) 1
  have h2 := tendsto_four_add_div_three (2 * (M : ℝ) + 4) (2 * (M : ℝ) + 6)
  have h3 := tendsto_four_add_div_three (2 * (M : ℝ) + 3) (2 * (M : ℝ) + 5)
  have h4 := tendsto_four_add_div_three (2 * (M : ℝ) + 2) (2 * (M : ℝ) + 4)
  convert ((h1.mul h2).mul h3).mul h4 using 1
  norm_num

private lemma rpow_inv_tendsto_one_of_pos {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
  have hexp : (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹)) = fun n : ℕ ↦ Real.exp (Real.log C * (n : ℝ)⁻¹) := by
    ext n; rw [Real.rpow_def_of_pos hC]
  rw [hexp, ← Real.exp_zero]
  refine (Real.continuous_exp.tendsto 0).comp ?_
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa using hinv.const_mul (Real.log C)

/-- **Growth radius root limit** (`Tutte-arXiv-cor.tex`, line 100):
for every $M \in \mathbb{N}$,
$$\lim_{n \to \infty} [A(M, n)]^{1 / n} = R = \frac{4^4}{3^3}.$$ -/
theorem tendsto_brownTutte_rpow_inv (M : ℕ) :
    Tendsto (fun n : ℕ ↦ (brownTutte M n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 tutteRadius) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (ε / 2) (tutteRadius / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos tutteRadius_pos)
  have hR_sub_pos : 0 < tutteRadius - δ := by
    have : δ ≤ tutteRadius / 2 := min_le_right _ _
    linarith [tutteRadius_pos]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_brownTutte_ratio M) δ hδ
  have hbounds : ∀ k : ℕ,
      (brownTutte M N : ℝ) * (tutteRadius - δ) ^ k ≤ (brownTutte M (N + k) : ℝ) ∧
      (brownTutte M (N + k) : ℝ) ≤ (brownTutte M N : ℝ) * (tutteRadius + δ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hNk := hN (N + k) (by omega)
      rw [Real.dist_eq, abs_sub_lt_iff] at hNk
      have ha_pos : 0 < (brownTutte M (N + k) : ℝ) := by
        exact_mod_cast brownTutte_pos M (N + k)
      have hratio_lo : tutteRadius - δ ≤
          (brownTutte M (N + k + 1) : ℝ) / (brownTutte M (N + k) : ℝ) := by linarith
      have hratio_hi :
          (brownTutte M (N + k + 1) : ℝ) / (brownTutte M (N + k) : ℝ) ≤ tutteRadius + δ := by
        linarith
      have hstep_lo : (brownTutte M (N + k) : ℝ) * (tutteRadius - δ) ≤
          (brownTutte M (N + k + 1) : ℝ) := by
        rw [mul_comm]; exact (le_div_iff₀ ha_pos).mp hratio_lo
      have hstep_hi : (brownTutte M (N + k + 1) : ℝ) ≤
          (brownTutte M (N + k) : ℝ) * (tutteRadius + δ) := by
        rw [mul_comm]; exact (div_le_iff₀ ha_pos).mp hratio_hi
      rw [show N + (k + 1) = N + k + 1 by omega, pow_succ, pow_succ]
      refine ⟨?_, ?_⟩
      · calc (brownTutte M N : ℝ) * ((tutteRadius - δ) ^ k * (tutteRadius - δ))
            = ((brownTutte M N : ℝ) * (tutteRadius - δ) ^ k) * (tutteRadius - δ) := by ring
          _ ≤ (brownTutte M (N + k) : ℝ) * (tutteRadius - δ) :=
              mul_le_mul_of_nonneg_right ih.1 hR_sub_pos.le
          _ ≤ (brownTutte M (N + k + 1) : ℝ) := hstep_lo
      · calc (brownTutte M (N + k + 1) : ℝ)
            ≤ (brownTutte M (N + k) : ℝ) * (tutteRadius + δ) := hstep_hi
          _ ≤ ((brownTutte M N : ℝ) * (tutteRadius + δ) ^ k) * (tutteRadius + δ) :=
              mul_le_mul_of_nonneg_right ih.2 (by linarith [tutteRadius_pos])
          _ = (brownTutte M N : ℝ) * ((tutteRadius + δ) ^ k * (tutteRadius + δ)) := by ring
  set C₁ : ℝ := (brownTutte M N : ℝ) * (tutteRadius - δ) ^ (-((N : ℕ) : ℝ))
  set C₂ : ℝ := (brownTutte M N : ℝ) * (tutteRadius + δ) ^ (-((N : ℕ) : ℝ))
  have haN_pos : 0 < (brownTutte M N : ℝ) := by exact_mod_cast brownTutte_pos M N
  have hC₁ : 0 < C₁ := mul_pos haN_pos (Real.rpow_pos_of_pos hR_sub_pos _)
  have hC₂ : 0 < C₂ := mul_pos haN_pos (Real.rpow_pos_of_pos (by linarith [tutteRadius_pos]) _)
  have ht1 : Tendsto (fun n : ℕ ↦ C₁ ^ ((n : ℝ)⁻¹) * (tutteRadius - δ))
      atTop (𝓝 (1 * (tutteRadius - δ))) :=
    (rpow_inv_tendsto_one_of_pos hC₁).mul tendsto_const_nhds
  have ht2 : Tendsto (fun n : ℕ ↦ C₂ ^ ((n : ℝ)⁻¹) * (tutteRadius + δ))
      atTop (𝓝 (1 * (tutteRadius + δ))) :=
    (rpow_inv_tendsto_one_of_pos hC₂).mul tendsto_const_nhds
  rw [one_mul] at ht1 ht2
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp ht1 (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ht2 (ε / 2) (half_pos hε)
  refine ⟨max 1 (max N (max N₁ N₂)), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN₁ : N₁ ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hnN₂ : N₂ ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnN
  obtain ⟨hk_lo, hk_hi⟩ := hbounds k
  have hR_add_pos : 0 < tutteRadius + δ := by linarith [tutteRadius_pos]
  have hlo_eq : C₁ * (tutteRadius - δ) ^ (N + k) =
      (brownTutte M N : ℝ) * (tutteRadius - δ) ^ k := by
    dsimp only [C₁]
    rw [← Real.rpow_natCast (tutteRadius - δ) (N + k), ← Real.rpow_natCast (tutteRadius - δ) k,
      mul_assoc, ← Real.rpow_add hR_sub_pos]
    congr 2; push_cast; ring
  have hhi_eq : C₂ * (tutteRadius + δ) ^ (N + k) =
      (brownTutte M N : ℝ) * (tutteRadius + δ) ^ k := by
    dsimp only [C₂]
    rw [← Real.rpow_natCast (tutteRadius + δ) (N + k), ← Real.rpow_natCast (tutteRadius + δ) k,
      mul_assoc, ← Real.rpow_add hR_add_pos]
    congr 2; push_cast; ring
  have hpow_lo :
      C₁ ^ (((N + k : ℕ) : ℝ)⁻¹) * (tutteRadius - δ) ≤
        (brownTutte M (N + k) : ℝ) ^ (((N + k : ℕ) : ℝ)⁻¹) := by
    have hpow : (C₁ * (tutteRadius - δ) ^ (N + k)) ^ (((N + k : ℕ) : ℝ)⁻¹) ≤
        (brownTutte M (N + k) : ℝ) ^ (((N + k : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow (mul_nonneg hC₁.le (pow_nonneg hR_sub_pos.le _))
        (hlo_eq ▸ hk_lo) (inv_nonneg.mpr hn_pos.le)
    rw [Real.mul_rpow hC₁.le (pow_nonneg hR_sub_pos.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul hR_sub_pos.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one] at hpow
    exact hpow
  have hpow_hi :
      (brownTutte M (N + k) : ℝ) ^ (((N + k : ℕ) : ℝ)⁻¹) ≤
        C₂ ^ (((N + k : ℕ) : ℝ)⁻¹) * (tutteRadius + δ) := by
    have hpow : (brownTutte M (N + k) : ℝ) ^ (((N + k : ℕ) : ℝ)⁻¹) ≤
        (C₂ * (tutteRadius + δ) ^ (N + k)) ^ (((N + k : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by exact_mod_cast (brownTutte_pos M (N + k)).le)
        (hhi_eq ▸ hk_hi) (inv_nonneg.mpr hn_pos.le)
    rw [Real.mul_rpow hC₂.le (pow_nonneg hR_add_pos.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul hR_add_pos.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one] at hpow
    exact hpow
  have h1 := abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hN₁ (N + k) hnN₁)
  have h2 := abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hN₂ (N + k) hnN₂)
  have hδ_half : δ ≤ ε / 2 := min_le_left _ _
  have hcast : ((N + k : ℕ) : ℝ) = (N : ℝ) + (k : ℝ) := by push_cast; rfl
  rw [Real.dist_eq, abs_sub_lt_iff, hcast]
  rw [hcast] at hpow_lo hpow_hi
  constructor <;> linarith

end Papers.arxiv_2209_06574
