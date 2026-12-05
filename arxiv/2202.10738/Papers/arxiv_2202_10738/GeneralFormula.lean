module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Duverney, Iekata Shiokawa,
   "Irrationality exponents of semi-regular continued fractions", arXiv:2202.10738,
   https://arxiv.org/abs/2202.10738. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10738.Convergence
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# General Irrationality Exponent Formula for Semi-Regular Continued Fractions

Formalizes Sections 5 and 6 together with
`Theorem \ref{Th1}` and `Corollary \ref{Cor1.1}` of Daniel Duverney and Iekata Shiokawa,
*"Irrationality exponents of semi-regular continued fractions"* (`arXiv:2202.10738`):

1. General irrationality exponent criterion (`Theorem \ref{ThIrratGen}`, `(\ref{Daniel1})`–
   `(\ref{Daniel2})`) from coprime rational approximations `p_n / q_n` satisfying
   `ρ * q_n ≤ q_{n+1}` and `σ / (q_n q_{n+1}) ≤ |α - p_n / q_n| ≤ τ / (q_n q_{n+1})`.
2. Section 6 run-length denominator bounds (`Lemma \ref{LemNegative}` with `(\ref{Help3.2})`,
   `(\ref{Help4.3})` and `Lemma \ref{Lemb_n}` with `(\ref{Rec_A})`).
3. The four structural conditions `(A)`–`(D)` (`HasBoundedNegRuns`, `HasBoundedTwoRuns`,
   `IsTailSCF`, `IsTailNICF`) and unified step bounds `srcf_th1_step_bounds`.
4. Exact irrationality exponent formulas for SRCFs (`Theorem \ref{Th1}`, `(\ref{Form})`),
   the bounded partial denominator consequence (`\mu(\alpha) = 2`), two-sided product
   enclosure `(\ref{Encad})`, and the product formula (`Corollary \ref{Cor1.1}`, `(\ref{Form1})`).

## Main declarations

- `Papers.arxiv_2202_10738.irrational_and_irrationalityExponent_of_approx`:
  general irrationality and irrationality exponent formula from rational approximations.
- `Papers.arxiv_2202_10738.srcfDen_neg_run_step`,
  `Papers.arxiv_2202_10738.srcfDen_two_run_step`: run-length denominator growth bounds.
- `Papers.arxiv_2202_10738.HasBoundedNegRuns`,
  `Papers.arxiv_2202_10738.HasBoundedTwoRuns`,
  `Papers.arxiv_2202_10738.IsTailSCF`, `Papers.arxiv_2202_10738.IsTailNICF`,
  `Papers.arxiv_2202_10738.IsTh1Hyp`: conditions `(A)`–`(D)` and special-class bridges.
- `Papers.arxiv_2202_10738.srcf_th1_step_bounds`,
  `Papers.arxiv_2202_10738.irrationalityExponent_srcfVal_eq_of_th1`,
  `Papers.arxiv_2202_10738.irrationalityExponent_srcfVal_eq_two_of_bdd`:
  step bounds, denominator/partial-quotient irrationality exponent formulas, and bounded case.
- `Papers.arxiv_2202_10738.srcfDen_between_pow_prod_and_fib`,
  `Papers.arxiv_2202_10738.irrationalityExponent_srcfVal_eq_prod_of_cor1`:
  two-sided product enclosure and product-logarithmic irrationality exponent formula.

## Source correspondence

- `main.tex`:
  - `main.tex:221-266`: `Theorem \ref{Th1}`, conditions `(A)`–`(D)`, `(\ref{Form})`,
    bounded-`b_n` consequence (`main.tex:239-240`), and `Corollary \ref{Cor1.1}` (`(\ref{Form1})`).
  - `main.tex:1225-1345`: `Theorem \ref{ThIrratGen}`, `(\ref{Daniel1})`–
    `(\ref{Daniel6})`.
  - `main.tex:1347-1590`: `Lemma \ref{LemNegative}` (`(\ref{Help3.2})`,
    `(\ref{Help4.3})`), `Lemma \ref{Lemb_n}` (`(\ref{Rec_A})`), proofs of `Theorem \ref{Th1}`
    and `Corollary \ref{Cor1.1}` (`(\ref{Encad})`).

## Formalization Notes

None in the statements of `Theorem \ref{ThIrratGen}`, `Lemma \ref{LemNegative}`,
`Lemma \ref{Lemb_n}`, `Theorem \ref{Th1}`, or `Corollary \ref{Cor1.1}`.
-/

public section

namespace Papers.arxiv_2202_10738

open Filter Finset
open scoped ENNReal Topology

/-! ### General irrationality exponent formula from rational approximations -/

private lemma irrational_of_approx {α : ℝ} {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hq : ∀ n : ℕ, 1 ≤ q n) (htend : Tendsto q atTop atTop)
    {ρ σ τ : ℝ} (hσ : 0 < σ)
    (hev : ∀ᶠ n in atTop,
      ρ * (q n : ℝ) ≤ (q (n + 1) : ℝ) ∧
      σ / ((q n : ℝ) * (q (n + 1) : ℝ)) ≤ |α - (p n : ℝ) / (q n : ℝ)| ∧
      |α - (p n : ℝ) / (q n : ℝ)| ≤ τ / ((q n : ℝ) * (q (n + 1) : ℝ))) :
    Irrational α := by
  rintro ⟨r, hr⟩
  have hq1 : Tendsto (fun n : ℕ ↦ (q (n + 1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (htend.comp (tendsto_add_atTop_nat 1))
  obtain ⟨n, happrox, hgt⟩ := (hev.and (hq1.eventually_gt_atTop ((r.den : ℝ) * τ))).exists
  have hqn : (0 : ℝ) < (q n : ℝ) := by exact_mod_cast hq n
  have hqn1 : (0 : ℝ) < (q (n + 1) : ℝ) := by exact_mod_cast hq (n + 1)
  have hrpos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have hpos : 0 < |α - (p n : ℝ) / (q n : ℝ)| :=
    lt_of_lt_of_le (div_pos hσ (mul_pos hqn hqn1)) happrox.2.1
  have hneZ : r.num * (q n : ℤ) - (r.den : ℤ) * p n ≠ 0 := fun heq ↦ by
    have heqR : (r.num : ℝ) * (q n : ℝ) - (r.den : ℝ) * (p n : ℝ) = 0 := by exact_mod_cast heq
    have hreq : (r : ℝ) = (p n : ℝ) / (q n : ℝ) := by
      rw [Rat.cast_def]; field_simp [hrpos.ne', hqn.ne']; linarith
    rw [← hr, hreq, sub_self, abs_zero] at hpos; exact lt_irrefl 0 hpos
  have hge1 : (1 : ℝ) ≤ |(r.num : ℝ) * (q n : ℝ) - (r.den : ℝ) * (p n : ℝ)| := by
    exact_mod_cast Int.one_le_abs hneZ
  have hmul : |(r.num : ℝ) * (q n : ℝ) - (r.den : ℝ) * (p n : ℝ)| =
      (r.den : ℝ) * (q n : ℝ) * |α - (p n : ℝ) / (q n : ℝ)| := by
    rw [← hr, Rat.cast_def, ← abs_of_pos (mul_pos hrpos hqn), ← abs_mul]
    congr 1; field_simp [hrpos.ne', hqn.ne']
  have hle : (1 : ℝ) ≤ (r.den : ℝ) * τ / (q (n + 1) : ℝ) := calc
    (1 : ℝ) ≤ (r.den : ℝ) * (q n : ℝ) * |α - (p n : ℝ) / (q n : ℝ)| := hmul ▸ hge1
    _ ≤ (r.den : ℝ) * (q n : ℝ) * (τ / ((q n : ℝ) * (q (n + 1) : ℝ))) :=
        mul_le_mul_of_nonneg_left happrox.2.2 (mul_pos hrpos hqn).le
    _ = (r.den : ℝ) * τ / (q (n + 1) : ℝ) := by field_simp [hqn.ne', hqn1.ne']
  exact absurd ((div_lt_one hqn1).mpr hgt) (not_lt.mpr hle)

private lemma lower_bound_irrationalityExponent_of_approx {α : ℝ} {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hq : ∀ n : ℕ, 1 ≤ q n) (hcop : ∀ n : ℕ, IsCoprime (p n) (q n : ℤ))
    (htend : Tendsto q atTop atTop) {τ : ℝ} (hτ : 0 < τ)
    (hev_upp : ∀ᶠ n in atTop,
      |α - (p n : ℝ) / (q n : ℝ)| ≤ τ / ((q n : ℝ) * (q (n + 1) : ℝ))) :
    1 + limsup (fun n : ℕ ↦
      ENNReal.ofReal (Real.log (q (n + 1) : ℝ) / Real.log (q n : ℝ))) atTop ≤
      TauCeti.irrationalityExponent α := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  rcases le_or_gt c 1 with hc1 | hc1
  · exact hc1.trans (TauCeti.one_le_irrationalityExponent α)
  obtain ⟨d, hcd, hd_lt⟩ := exists_between hc
  have hdt : d ≠ ⊤ := ne_top_of_lt hd_lt
  have hct : c ≠ ⊤ := (hcd.trans hd_lt).ne_top
  set t : ℝ := c.toReal - 1
  set s : ℝ := d.toReal - 1
  have ht0 : 0 < t := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hct).mpr hc1
    simp only [ENNReal.toReal_one] at this; linarith
  have hts : t < s := by
    have := (ENNReal.toReal_lt_toReal hct hdt).mpr hcd; linarith
  have hs0 : 0 < s := ht0.trans hts
  have hds : d = 1 + ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hs0.le]
    simp [s, ENNReal.ofReal_toReal hdt]
  have hcs : c = ENNReal.ofReal (1 + t) := by
    rw [show 1 + t = c.toReal by simp [t], ENNReal.ofReal_toReal hct]
  rw [hds] at hd_lt
  have hsL : ENNReal.ofReal s <
      limsup (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (q (n + 1) : ℝ) / Real.log (q n : ℝ))) atTop :=
    (ENNReal.add_lt_add_iff_left ENNReal.one_ne_top).mp hd_lt
  have hfreq : ∃ᶠ n in atTop, s < Real.log (q (n + 1) : ℝ) / Real.log (q n : ℝ) :=
    (frequently_lt_of_lt_limsup (by isBoundedDefault) hsL).mono fun _ hn ↦
      (ENNReal.ofReal_lt_ofReal_iff'.mp hn).1
  have hinf : {r : ℚ | |α - r| < (r.den : ℝ) ^ (-(1 + t))}.Infinite := by
    intro hfin
    obtain ⟨N, hN⟩ := (hfin.image Rat.den).bddAbove
    have hrpow : ∀ᶠ n in atTop, τ < (q n : ℝ) ^ (s - t) :=
      ((tendsto_rpow_atTop (sub_pos.mpr hts)).comp
        (tendsto_natCast_atTop_atTop.comp htend)).eventually_gt_atTop τ
    have hev_all := (htend.eventually_gt_atTop N).and
      ((htend.eventually_ge_atTop 2).and (hrpow.and hev_upp))
    obtain ⟨n, hlog_gt, hnN, hn2, hτ_lt, hupp⟩ := (hfreq.and_eventually hev_all).exists
    have hqn_pos : (0 : ℝ) < (q n : ℝ) := by exact_mod_cast hq n
    have hqn2 : (2 : ℝ) ≤ (q n : ℝ) := by exact_mod_cast hn2
    have hlog_pos : 0 < Real.log (q n : ℝ) := Real.log_pos (by linarith)
    have hqn1_pos : (0 : ℝ) < (q (n + 1) : ℝ) := by exact_mod_cast hq (n + 1)
    have hqs_lt : (q n : ℝ) ^ s < (q (n + 1) : ℝ) := by
      rw [lt_div_iff₀ hlog_pos] at hlog_gt
      rw [← Real.exp_log hqn1_pos, Real.rpow_def_of_pos hqn_pos, mul_comm]
      exact Real.exp_lt_exp.mpr hlog_gt
    set r : ℚ := (p n : ℚ) / (q n : ℚ)
    have hr_cast : (r : ℝ) = (p n : ℝ) / (q n : ℝ) := by simp [r]
    have hr_den : r.den = q n := by
      have hqZ : (0 : ℤ) < (q n : ℤ) := by exact_mod_cast hq n
      simpa [r] using Rat.den_div_eq_of_coprime hqZ (Int.isCoprime_iff_nat_coprime.mp (hcop n))
    have hbound : |α - r| < (r.den : ℝ) ^ (-(1 + t)) := by
      rw [hr_cast, hr_den]
      calc |α - (p n : ℝ) / (q n : ℝ)|
          ≤ τ / ((q n : ℝ) * (q (n + 1) : ℝ)) := hupp
        _ < (q n : ℝ) ^ (s - t) / ((q n : ℝ) * (q n : ℝ) ^ s) := by
            have h1 : τ * ((q n : ℝ) * (q n : ℝ) ^ s) ≤ τ * ((q n : ℝ) * (q (n + 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hqs_lt.le hqn_pos.le) hτ.le
            have h2 : τ * ((q n : ℝ) * (q (n + 1) : ℝ)) <
                (q n : ℝ) ^ (s - t) * ((q n : ℝ) * (q (n + 1) : ℝ)) :=
              mul_lt_mul_of_pos_right hτ_lt (mul_pos hqn_pos hqn1_pos)
            exact (div_lt_div_iff₀ (mul_pos hqn_pos hqn1_pos)
              (mul_pos hqn_pos (Real.rpow_pos_of_pos hqn_pos s))).mpr (h1.trans_lt h2)
        _ = (q n : ℝ) ^ (-(1 + t)) := by
            rw [show (q n : ℝ) * (q n : ℝ) ^ s = (q n : ℝ) ^ (1 + s) by
              rw [Real.rpow_add hqn_pos, Real.rpow_one], ← Real.rpow_sub hqn_pos]
            congr 1; ring
    exact hnN.not_ge (hN ⟨r, hbound, hr_den⟩)
  rw [TauCeti.irrationalityExponent_eq_iSup_infinite, hcs]
  exact le_iSup₂_of_le (1 + t) hinf le_rfl

private lemma upper_bound_nonmatch {α : ℝ} {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hq : ∀ n : ℕ, 1 ≤ q n) (htend : Tendsto q atTop atTop) {ρ τ lam ε μ : ℝ}
    (hρ : 0 < ρ) (hτ : 0 < τ) (hμ_eq : -μ = -(lam + 1 + ε / 2) + -(ε / 2)) {N₀ : ℕ}
    (hN₀_2 : ∀ n, N₀ ≤ n → 2 ≤ q n)
    (hN₀_upp : ∀ n, N₀ ≤ n →
      ρ * (q n : ℝ) ≤ (q (n + 1) : ℝ) ∧
      |α - (p n : ℝ) / (q n : ℝ)| ≤ τ / ((q n : ℝ) * (q (n + 1) : ℝ)))
    (hlam_bound : ∀ n, N₀ ≤ n →
      0 < Real.log (q (n + 1) : ℝ) / Real.log (q n : ℝ) ∧
      Real.log (q (n + 1) : ℝ) / Real.log (q n : ℝ) < lam + ε / 2)
    {r : ℚ} (hQ_rpow2 : 2 * max 1 ((2 * τ / ρ) ^ (lam + ε / 2)) ≤ (r.den : ℝ) ^ (ε / 2))
    (hQ_base : ρ * (q N₀ : ℝ) ≤ 2 * τ * (r.den : ℝ))
    (hcase : ¬ ∃ n : ℕ, N₀ ≤ n ∧ (r : ℚ) = (p n : ℚ) / (q n : ℚ)) :
    (r.den : ℝ) ^ (-μ) < |α - r| := by
  classical
  let A : ℝ := 2 * τ / ρ
  have hA : 0 < A := div_pos (mul_pos two_pos hτ) hρ
  let M : ℝ := max 1 (A ^ (lam + ε / 2))
  have hM : 0 < M := lt_max_of_lt_left zero_lt_one
  have hne_any : ∀ n ≥ N₀, r.num * (q n : ℤ) - (r.den : ℤ) * p n ≠ 0 := fun n hn heq ↦ by
    apply hcase ⟨n, hn, ?_⟩
    have hqZ : (q n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq n; omega)
    have hdZ : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    rw [← Rat.num_div_den r, div_eq_div_iff hdZ hqZ]
    exact_mod_cast (by linarith : r.num * (q n : ℤ) = p n * (r.den : ℤ))
  have hS_ne : ∃ n : ℕ, N₀ ≤ n ∧ ∀ k ≥ n + 1, τ / (ρ * (q k : ℝ)) * (r.den : ℝ) < 1 / 2 := by
    have ht_lim : Tendsto (fun k : ℕ ↦ τ / (ρ * (q k : ℝ)) * (r.den : ℝ)) atTop (𝓝 0) := by
      have hqR : Tendsto (fun k : ℕ ↦ ρ * (q k : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp htend).const_mul_atTop hρ
      simpa using (hqR.const_div_atTop τ).mul_const (r.den : ℝ)
    obtain ⟨N₁, hN₁⟩ :=
      eventually_atTop.mp (ht_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    exact ⟨max N₀ N₁, le_max_left _ _, fun k hk ↦ hN₁ k (by omega)⟩
  let n : ℕ := Nat.find hS_ne
  have hn_spec := Nat.find_spec hS_ne
  have hn_N₀ : N₀ ≤ n := hn_spec.1
  have hqn_le : (q n : ℝ) ≤ A * (r.den : ℝ) := by
    by_cases hne : n = N₀
    · rw [hne, div_mul_eq_mul_div, le_div_iff₀ hρ]; linarith
    · have hnot := Nat.find_min hS_ne (show n - 1 < n by omega)
      simp only [not_and, not_forall, not_lt] at hnot
      obtain ⟨k, hk_ge, hk_le⟩ := hnot (by omega)
      have hkeq : k = n := by by_contra hkne; exact (hn_spec.2 k (by omega)).not_ge hk_le
      rw [hkeq] at hk_le
      have hqn_pos : (0 : ℝ) < (q n : ℝ) := by exact_mod_cast hq n
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hρ hqn_pos)] at hk_le
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ]; linarith
  obtain ⟨hρ_step, hupp1⟩ := hN₀_upp (n + 1) (by omega)
  have hdet1 : (1 : ℝ) ≤ |(r.num : ℝ) * (q (n + 1) : ℝ) - (r.den : ℝ) * (p (n + 1) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (hne_any (n + 1) (by omega))
  have hrpos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  have hqn1_pos : (0 : ℝ) < (q (n + 1) : ℝ) := by exact_mod_cast hq (n + 1)
  have hqn2_pos : (0 : ℝ) < (q (n + 2) : ℝ) := by exact_mod_cast hq (n + 2)
  have htri : |(r.num : ℝ) * (q (n + 1) : ℝ) - (r.den : ℝ) * (p (n + 1) : ℝ)| ≤
      (r.den : ℝ) * (q (n + 1) : ℝ) * |α - (p (n + 1) : ℝ) / (q (n + 1) : ℝ)| +
        (q (n + 1) : ℝ) * (r.den : ℝ) * |α - r| := by
    have hid : (r.num : ℝ) * (q (n + 1) : ℝ) - (r.den : ℝ) * (p (n + 1) : ℝ) =
        (r.den : ℝ) * (q (n + 1) : ℝ) * (α - (p (n + 1) : ℝ) / (q (n + 1) : ℝ)) -
          (q (n + 1) : ℝ) * (r.den : ℝ) * (α - (r : ℝ)) := by
      rw [Rat.cast_def]; field_simp [hrpos.ne', hqn1_pos.ne']; ring
    rw [hid]
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_mul, abs_of_pos (mul_pos hrpos hqn1_pos), abs_mul, abs_of_pos (mul_pos hqn1_pos hrpos)]
  have hterm1 :
      (r.den : ℝ) * (q (n + 1) : ℝ) * |α - (p (n + 1) : ℝ) / (q (n + 1) : ℝ)| < 1 / 2 := calc
    (r.den : ℝ) * (q (n + 1) : ℝ) * |α - (p (n + 1) : ℝ) / (q (n + 1) : ℝ)|
      ≤ (r.den : ℝ) * (q (n + 1) : ℝ) * (τ / ((q (n + 1) : ℝ) * (q (n + 2) : ℝ))) :=
        mul_le_mul_of_nonneg_left hupp1 (mul_pos hrpos hqn1_pos).le
    _ = τ / (q (n + 2) : ℝ) * (r.den : ℝ) := by field_simp [hqn1_pos.ne', hqn2_pos.ne']
    _ ≤ τ / (ρ * (q (n + 1) : ℝ)) * (r.den : ℝ) := by gcongr
    _ < 1 / 2 := hn_spec.2 (n + 1) le_rfl
  have hlow_rat : 1 / (2 * (r.den : ℝ) * (q (n + 1) : ℝ)) < |α - r| := by
    rw [div_lt_iff₀ (mul_pos (mul_pos two_pos hrpos) hqn1_pos)]; linarith
  have hqn_pos : (0 : ℝ) < (q n : ℝ) := by exact_mod_cast hq n
  have hqnR2 : (2 : ℝ) ≤ (q n : ℝ) := by exact_mod_cast hN₀_2 n hn_N₀
  have hlog_pos : 0 < Real.log (q n : ℝ) := Real.log_pos (by linarith)
  set lam_n : ℝ := Real.log (q (n + 1) : ℝ) / Real.log (q n : ℝ)
  have hlam_n := hlam_bound n hn_N₀
  have hq_rpow : (q (n + 1) : ℝ) = (q n : ℝ) ^ lam_n := by
    rw [Real.rpow_def_of_pos hqn_pos, mul_comm, div_mul_cancel₀ _ hlog_pos.ne',
      Real.exp_log hqn1_pos]
  have hA_bound : A ^ lam_n ≤ M := by
    rcases le_or_gt A 1 with hA1 | hA1
    · exact (Real.rpow_le_one hA.le hA1 hlam_n.1.le).trans (le_max_left _ _)
    · exact le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le hA1.le hlam_n.2.le)
  have hden_ge1 : (1 : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast r.pos
  have hqn1_bound : (q (n + 1) : ℝ) ≤ M * (r.den : ℝ) ^ (lam + ε / 2) := calc
    (q (n + 1) : ℝ) = (q n : ℝ) ^ lam_n := hq_rpow
    _ ≤ (A * (r.den : ℝ)) ^ lam_n := Real.rpow_le_rpow hqn_pos.le hqn_le hlam_n.1.le
    _ = A ^ lam_n * (r.den : ℝ) ^ lam_n := Real.mul_rpow hA.le hrpos.le
    _ ≤ M * (r.den : ℝ) ^ (lam + ε / 2) :=
        mul_le_mul hA_bound (Real.rpow_le_rpow_of_exponent_le hden_ge1 hlam_n.2.le)
          (Real.rpow_nonneg hrpos.le _) hM.le
  calc (r.den : ℝ) ^ (-μ)
      = (r.den : ℝ) ^ (-(lam + 1 + ε / 2)) * (r.den : ℝ) ^ (-(ε / 2)) := by
        rw [← Real.rpow_add hrpos, ← hμ_eq]
    _ ≤ (r.den : ℝ) ^ (-(lam + 1 + ε / 2)) * (2 * M)⁻¹ := by
        gcongr; rw [Real.rpow_neg hrpos.le, inv_le_inv₀ (by positivity) (by positivity)]
        exact hQ_rpow2
    _ = 1 / (2 * (r.den : ℝ) * (M * (r.den : ℝ) ^ (lam + ε / 2))) := by
        rw [Real.rpow_neg hrpos.le, show lam + 1 + ε / 2 = 1 + (lam + ε / 2) by ring,
          Real.rpow_add hrpos, Real.rpow_one]
        field_simp [hrpos.ne', hM.ne']
    _ ≤ 1 / (2 * (r.den : ℝ) * (q (n + 1) : ℝ)) := by gcongr
    _ < |α - r| := hlow_rat

private lemma upper_bound_irrationalityExponent_of_approx {α : ℝ} {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hq : ∀ n : ℕ, 1 ≤ q n) (hcop : ∀ n : ℕ, IsCoprime (p n) (q n : ℤ))
    (htend : Tendsto q atTop atTop) {ρ σ τ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hτ : 0 < τ)
    (hev : ∀ᶠ n in atTop,
      ρ * (q n : ℝ) ≤ (q (n + 1) : ℝ) ∧
      σ / ((q n : ℝ) * (q (n + 1) : ℝ)) ≤ |α - (p n : ℝ) / (q n : ℝ)| ∧
      |α - (p n : ℝ) / (q n : ℝ)| ≤ τ / ((q n : ℝ) * (q (n + 1) : ℝ))) :
    TauCeti.irrationalityExponent α ≤
      1 + limsup (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (q (n + 1) : ℝ) / Real.log (q n : ℝ))) atTop := by
  classical
  set L := limsup (fun n : ℕ ↦
    ENNReal.ofReal (Real.log (q (n + 1) : ℝ) / Real.log (q n : ℝ))) atTop
  by_cases hL : L = ⊤
  · rw [hL, add_top]; exact le_top
  set lam : ℝ := L.toReal
  have hlam_nn : 0 ≤ lam := ENNReal.toReal_nonneg
  have hL_eq : L = ENNReal.ofReal lam := (ENNReal.ofReal_toReal hL).symm
  rw [TauCeti.irrationalityExponent_eq_iSup_infinite]
  refine iSup₂_le fun μ hμ ↦ ?_
  by_contra! hgt
  have hμ_gt : 1 + lam < μ := by
    have h1 : ENNReal.ofReal (1 + lam) = 1 + L := by
      rw [hL_eq, ENNReal.ofReal_add zero_le_one hlam_nn, ENNReal.ofReal_one]
    rw [← h1] at hgt; exact (ENNReal.ofReal_lt_ofReal_iff'.mp hgt).1
  set ε : ℝ := μ - (1 + lam)
  have hε : 0 < ε := sub_pos.mpr hμ_gt
  have hev_lam : ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.log (q (n + 1) : ℝ) / Real.log (q n : ℝ)) <
        ENNReal.ofReal (lam + ε / 2) :=
    eventually_lt_of_limsup_lt (show L < ENNReal.ofReal (lam + ε / 2) by
      rw [hL_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  have hev_all := (htend.eventually_ge_atTop 2).and
    (((htend.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop 2).and (hev_lam.and hev))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_all
  let M : ℝ := max 1 ((2 * τ / ρ) ^ (lam + ε / 2))
  have hrpow_tend : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and ((hrpow_tend.eventually_gt_atTop (1 / σ)).and
      ((hrpow_tend.eventually_ge_atTop (2 * M)).and
        (eventually_ge_atTop (Nat.ceil (ρ * (q N₀ : ℝ) / (2 * τ)) + 1)))))
  have hbad_fin : {r : ℚ | r.den ≤ Q₀ ∧ (r : ℝ) ∈ Metric.closedBall α 1}.Finite :=
    (Metric.isBounded_closedBall (x := α) (r := 1)).finite_setOf_rat_den_le Q₀
  refine hμ (hbad_fin.subset fun r hr ↦ ?_)
  have hr_le1 : |α - r| ≤ 1 := by
    have hr1 : (1 : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast r.pos
    exact (Set.mem_ofPred_eq.mp hr).le.trans
      (Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith))
  refine ⟨?_, by rwa [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm]⟩
  by_contra! hQ_lt
  have hQr : Q₀ ≤ r.den := hQ_lt.le
  have hQ_rpow1 : 1 < σ * (r.den : ℝ) ^ (ε / 2) := (div_lt_iff₀' hσ).mp (hQ₀ r.den hQr).2.1
  have hQ_rpow2 : 2 * M ≤ (r.den : ℝ) ^ (ε / 2) := (hQ₀ r.den hQr).2.2.1
  have hQ_base : ρ * (q N₀ : ℝ) ≤ 2 * τ * (r.den : ℝ) := by
    have hceil : (Nat.ceil (ρ * (q N₀ : ℝ) / (2 * τ)) : ℝ) ≤ (r.den : ℝ) := by
      exact_mod_cast (by have := (hQ₀ r.den hQr).2.2.2; omega :
        Nat.ceil (ρ * (q N₀ : ℝ) / (2 * τ)) ≤ r.den)
    exact (div_le_iff₀' (mul_pos two_pos hτ)).mp ((Nat.le_ceil _).trans hceil)
  have hlam_bound : ∀ n, N₀ ≤ n →
      0 < Real.log (q (n + 1) : ℝ) / Real.log (q n : ℝ) ∧
      Real.log (q (n + 1) : ℝ) / Real.log (q n : ℝ) < lam + ε / 2 := fun n hn ↦ by
    obtain ⟨hn2, hn1_2, hlt_lam, _⟩ := hN₀ n hn
    have hqR : (2 : ℝ) ≤ (q n : ℝ) := by exact_mod_cast hn2
    have hq1R : (2 : ℝ) ≤ (q (n + 1) : ℝ) := by exact_mod_cast hn1_2
    exact ⟨div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith)),
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hlt_lam⟩
  have hContra : (r.den : ℝ) ^ (-μ) < |α - r| := by
    by_cases hcase : ∃ n : ℕ, N₀ ≤ n ∧ (r : ℚ) = (p n : ℚ) / (q n : ℚ)
    · obtain ⟨n, hn, hr_eq⟩ := hcase
      have hden_eq : r.den = q n := by
        have hqZ : (0 : ℤ) < (q n : ℤ) := by exact_mod_cast hq n
        simpa [← hr_eq] using
          Rat.den_div_eq_of_coprime hqZ (Int.isCoprime_iff_nat_coprime.mp (hcop n))
      have hr_real : (r : ℝ) = (p n : ℝ) / (q n : ℝ) := by
        simpa using congrArg ((↑) : ℚ → ℝ) hr_eq
      obtain ⟨hn2, _, _, _, hlow, _⟩ := hN₀ n hn
      have hqn_pos : (0 : ℝ) < (q n : ℝ) := by exact_mod_cast hq n
      have hqn1_pos : (0 : ℝ) < (q (n + 1) : ℝ) := by exact_mod_cast hq (n + 1)
      have hqnR2 : (2 : ℝ) ≤ (q n : ℝ) := by exact_mod_cast hn2
      have hlog_pos : 0 < Real.log (q n : ℝ) := Real.log_pos (by linarith)
      set lam_n : ℝ := Real.log (q (n + 1) : ℝ) / Real.log (q n : ℝ)
      have hlam_n := hlam_bound n hn
      have hq_rpow : (q (n + 1) : ℝ) = (q n : ℝ) ^ lam_n := by
        rw [Real.rpow_def_of_pos hqn_pos, mul_comm, div_mul_cancel₀ _ hlog_pos.ne',
          Real.exp_log hqn1_pos]
      have hden_ge1 : (1 : ℝ) ≤ (r.den : ℝ) := by exact_mod_cast r.pos
      have hpow_le : (r.den : ℝ) ^ (lam_n + 1) ≤ (r.den : ℝ) ^ (lam + 1 + ε / 2) :=
        Real.rpow_le_rpow_of_exponent_le hden_ge1 (by linarith [hlam_n.2])
      have hμ_eq : -μ = -(lam + 1 + ε / 2) + -(ε / 2) := by simp only [ε]; ring
      rw [hr_real]
      calc (r.den : ℝ) ^ (-μ)
          = 1 * (r.den : ℝ) ^ (-(lam + 1 + ε / 2)) * (r.den : ℝ) ^ (-(ε / 2)) := by
            rw [one_mul, ← Real.rpow_add (by positivity : (0 : ℝ) < r.den), ← hμ_eq]
        _ < (σ * (r.den : ℝ) ^ (ε / 2)) * (r.den : ℝ) ^ (-(lam + 1 + ε / 2)) *
              (r.den : ℝ) ^ (-(ε / 2)) := by
            have hp1 : 0 < (r.den : ℝ) ^ (-(lam + 1 + ε / 2)) := by positivity
            exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hQ_rpow1 hp1) (by positivity)
        _ = σ / (r.den : ℝ) ^ (lam + 1 + ε / 2) := by
            rw [mul_assoc _ _ ((r.den : ℝ) ^ (-(ε / 2))),
              show σ * (r.den : ℝ) ^ (ε / 2) *
                ((r.den : ℝ) ^ (-(lam + 1 + ε / 2)) * (r.den : ℝ) ^ (-(ε / 2))) =
                σ * ((r.den : ℝ) ^ (ε / 2) * (r.den : ℝ) ^ (-(ε / 2))) *
                  (r.den : ℝ) ^ (-(lam + 1 + ε / 2)) by ring,
              ← Real.rpow_add (by positivity : (0 : ℝ) < r.den), add_neg_cancel, Real.rpow_zero,
              mul_one, Real.rpow_neg (by positivity : (0 : ℝ) ≤ r.den), ← div_eq_mul_inv]
        _ ≤ σ / (r.den : ℝ) ^ (lam_n + 1) :=
            div_le_div_of_nonneg_left hσ.le (Real.rpow_pos_of_pos (by positivity) _) hpow_le
        _ = σ / ((q n : ℝ) * (q (n + 1) : ℝ)) := by
            rw [hden_eq, hq_rpow, Real.rpow_add hqn_pos, Real.rpow_one, mul_comm (q n : ℝ)]
        _ ≤ |α - (p n : ℝ) / (q n : ℝ)| := hlow
    · exact upper_bound_nonmatch hq htend hρ hτ (by simp only [ε]; ring)
        (fun n hn ↦ (hN₀ n hn).1)
        (fun n hn ↦ ⟨(hN₀ n hn).2.2.2.1, (hN₀ n hn).2.2.2.2.2⟩)
        hlam_bound hQ_rpow2 hQ_base hcase
  exact not_lt.mpr (Set.mem_ofPred_eq.mp hr).le hContra

/-- General irrationality and irrationality exponent criterion for a real number `α` approximated
by coprime fractions `p n / q n` with `q n → ∞`, `ρ * q n ≤ q (n + 1)`, and two-sided error
bounds `σ / (q n * q (n + 1)) ≤ |α - p n / q n| ≤ τ / (q n * q (n + 1))` for all large `n`. -/
theorem irrational_and_irrationalityExponent_of_approx (α : ℝ) (p : ℕ → ℤ) (q : ℕ → ℕ)
    (hq : ∀ n : ℕ, 1 ≤ q n) (hcop : ∀ n : ℕ, IsCoprime (p n) (q n : ℤ))
    (htend : Tendsto q atTop atTop)
    (happrox : ∃ ρ σ τ : ℝ, 0 < ρ ∧ 0 < σ ∧ 0 < τ ∧
      ∀ᶠ n in atTop,
        ρ * (q n : ℝ) ≤ (q (n + 1) : ℝ) ∧
        σ / ((q n : ℝ) * (q (n + 1) : ℝ)) ≤ |α - (p n : ℝ) / (q n : ℝ)| ∧
        |α - (p n : ℝ) / (q n : ℝ)| ≤ τ / ((q n : ℝ) * (q (n + 1) : ℝ))) :
    Irrational α ∧
      TauCeti.irrationalityExponent α =
        1 + limsup (fun n : ℕ ↦
          ENNReal.ofReal (Real.log (q (n + 1) : ℝ) / Real.log (q n : ℝ))) atTop := by
  obtain ⟨ρ, σ, τ, hρ, hσ, hτ, hev⟩ := happrox
  refine ⟨irrational_of_approx hq htend hσ hev, le_antisymm ?_ ?_⟩
  · exact upper_bound_irrationalityExponent_of_approx hq hcop htend hρ hσ hτ hev
  · exact lower_bound_irrationalityExponent_of_approx hq hcop htend hτ
      (hev.mono fun _ h ↦ h.2.2)

/-! ### Run-length denominator growth bounds -/

/-- Along a run of `h` consecutive `-1` partial numerators following `a m₀ = 1` under
`IsSRCFBase a b`, the continuant denominators satisfy
`(k + 2) * q_{m₀ + k} ≤ (k + 1) * q_{m₀ + k + 1}` for `k < h`, and
`b_{m₀ + h} * q_{m₀ + h} ≤ (h + 1) * q_{m₀ + h + 1}` at the end of the run. -/
theorem srcfDen_neg_run_step {a : ℕ → ℤ} {b : ℕ → ℕ} (hbase : IsSRCFBase a b)
    {m₀ h : ℕ} (hh : 1 ≤ h) (hm₀ : a m₀ = 1)
    (hneg : ∀ k : ℕ, 1 ≤ k → k ≤ h → a (m₀ + k) = -1) :
    (∀ k : ℕ, k < h →
      ((k : ℤ) + 2) * srcfDen a b (m₀ + k) ≤
        ((k : ℤ) + 1) * srcfDen a b (m₀ + k + 1)) ∧
    ((b (m₀ + h) : ℤ) * srcfDen a b (m₀ + h) ≤
      ((h : ℤ) + 1) * srcfDen a b (m₀ + h + 1)) := by
  have hstep : ∀ k : ℕ, k < h →
      ((k : ℤ) + 2) * srcfDen a b (m₀ + k) ≤
        ((k : ℤ) + 1) * srcfDen a b (m₀ + k + 1) := by
    intro k hk
    induction k with
    | zero =>
      have ha1 : a (m₀ + 1) = -1 := hneg 1 le_rfl hh
      have hba : (2 : ℤ) ≤ (b m₀ : ℤ) := by have := hbase.one_le_add m₀; omega
      have hpred : 0 ≤ srcfPredDen a b m₀ := by
        cases m₀ with
        | zero => simp
        | succ m => rw [srcfPredDen_succ]; have := one_le_srcfDen hbase m; omega
      have hqm₀ := one_le_srcfDen hbase m₀
      have hrec := srcfDen_succ_eq a b m₀
      rw [hm₀, one_mul] at hrec
      simp only [Nat.add_zero, Nat.cast_zero, zero_add, one_mul]; nlinarith
    | succ k ih =>
      have hih := ih (by omega)
      have ha1 : a (m₀ + k + 1) = -1 := by
        simpa [Nat.add_assoc] using hneg (k + 1) (by omega) (by omega)
      have ha2 : a (m₀ + k + 2) = -1 := by
        simpa [Nat.add_assoc] using hneg (k + 2) (by omega) (by omega)
      have hba : (2 : ℤ) ≤ (b (m₀ + k + 1) : ℤ) := by
        have := hbase.one_le_add (m₀ + k + 1)
        rw [show m₀ + k + 1 + 1 = m₀ + k + 2 by omega, ha2] at this; omega
      have hq1 := one_le_srcfDen hbase (m₀ + k + 1)
      have hbq : 2 * srcfDen a b (m₀ + k + 1) ≤
          (b (m₀ + k + 1) : ℤ) * srcfDen a b (m₀ + k + 1) := by nlinarith
      have hrec := srcfDen_add_two a b (m₀ + k)
      rw [ha1] at hrec
      rw [show m₀ + (k + 1) + 1 = m₀ + k + 2 by omega,
        show m₀ + (k + 1) = m₀ + k + 1 by omega]
      push_cast; nlinarith
  refine ⟨hstep, ?_⟩
  have hprev := hstep (h - 1) (by omega)
  rw [show m₀ + (h - 1) + 1 = m₀ + h by omega, show m₀ + (h - 1) = m₀ + h - 1 by omega,
    show ((h - 1 : ℕ) : ℤ) + 2 = (h : ℤ) + 1 by omega,
    show ((h - 1 : ℕ) : ℤ) + 1 = (h : ℤ) by omega] at hprev
  have hah : a (m₀ + h) = -1 := hneg h hh le_rfl
  have hrec := srcfDen_add_two a b (m₀ + h - 1)
  rw [show m₀ + h - 1 + 2 = m₀ + h + 1 by omega,
    show m₀ + h - 1 + 1 = m₀ + h by omega, hah] at hrec
  have hbh : (1 : ℤ) ≤ (b (m₀ + h) : ℤ) := by exact_mod_cast hbase.one_le (m₀ + h)
  have hqh := one_le_srcfDen hbase (m₀ + h)
  have hprod : 0 ≤ (h : ℤ) * ((b (m₀ + h) : ℤ) - 1) := mul_nonneg (by omega) (by omega)
  nlinarith

/-- Along a run of `h` consecutive `2` partial denominators following `b m₀ ≥ 3` (with
`2 ≤ b (m₀ - 1)` when `m₀ ≥ 1`) under `IsSRCFBase a b`, the continuant denominators satisfy
`(k + 2) * q_{m₀ + k} ≤ (k + 1) * q_{m₀ + k + 1}` for all `k ≤ h`. -/
theorem srcfDen_two_run_step {a : ℕ → ℤ} {b : ℕ → ℕ} (hbase : IsSRCFBase a b)
    {m₀ h : ℕ} (hh : 1 ≤ h) (hm₀ : 3 ≤ b m₀)
    (htwo : ∀ k : ℕ, 1 ≤ k → k ≤ h → b (m₀ + k) = 2)
    (hprev : 1 ≤ m₀ → 2 ≤ b (m₀ - 1)) :
    ∀ k : ℕ, k ≤ h →
      ((k : ℤ) + 2) * srcfDen a b (m₀ + k) ≤
        ((k : ℤ) + 1) * srcfDen a b (m₀ + k + 1) := by
  rcases h with _ | h'
  · omega
  intro k hk
  induction k with
  | zero =>
    simp only [Nat.add_zero, Nat.cast_zero, zero_add, one_mul]
    cases m₀ with
    | zero => simp only [Nat.zero_add, srcfDen_zero, srcfDen_one, mul_one]; omega
    | succ m =>
      have hlt := srcfDen_lt_succ_of_two_le hbase m (hprev (Nat.succ_pos m))
      have hrec := srcfDen_add_two a b m
      have ha : -1 ≤ a (m + 1) := by rcases hbase.pm (m + 1) with ha1 | ha1 <;> omega
      have hqm := one_le_srcfDen hbase m
      have hb3 : (3 : ℤ) ≤ (b (m + 1) : ℤ) := by exact_mod_cast hm₀
      have hqm1 := one_le_srcfDen hbase (m + 1)
      have hmul_a : -srcfDen a b m ≤ a (m + 1) * srcfDen a b m := by nlinarith
      nlinarith
  | succ k ih =>
    have hih := ih (by omega)
    have hbk : b (m₀ + k + 1) = 2 := by simpa [Nat.add_assoc] using htwo (k + 1) (by omega) hk
    have ha : -1 ≤ a (m₀ + k + 1) := by rcases hbase.pm (m₀ + k + 1) with ha1 | ha1 <;> omega
    have hqk := one_le_srcfDen hbase (m₀ + k)
    have hrec := srcfDen_add_two a b (m₀ + k)
    rw [hbk] at hrec; push_cast at hrec
    have hmul_a : -srcfDen a b (m₀ + k) ≤ a (m₀ + k + 1) * srcfDen a b (m₀ + k) := by nlinarith
    rw [show m₀ + (k + 1) + 1 = m₀ + k + 2 by omega,
      show m₀ + (k + 1) = m₀ + k + 1 by omega]
    push_cast; nlinarith

/-! ### Conditions `(A)`–`(D)` and special-class bridges -/

/-- Condition `(A)`: the lengths of consecutive runs where `a n = -1` are uniformly bounded. -/
def HasBoundedNegRuns (a : ℕ → ℤ) : Prop :=
  ∃ L : ℕ, ∀ m : ℕ, ∃ j < L, a (m + j) ≠ -1

/-- Definitional characterization of `HasBoundedNegRuns`. -/
theorem hasBoundedNegRuns_def (a : ℕ → ℤ) :
    HasBoundedNegRuns a ↔ ∃ L : ℕ, ∀ m : ℕ, ∃ j < L, a (m + j) ≠ -1 :=
  Iff.rfl

/-- Condition `(B)`: eventually `b n ≥ 2`, and the lengths of consecutive runs where `b n = 2`
are uniformly bounded. -/
def HasBoundedTwoRuns (b : ℕ → ℕ) : Prop :=
  (∃ N : ℕ, ∀ n ≥ N, 2 ≤ b n) ∧ (∃ M : ℕ, ∀ m : ℕ, ∃ j < M, b (m + j) ≠ 2)

/-- Definitional characterization of `HasBoundedTwoRuns`. -/
theorem hasBoundedTwoRuns_def (b : ℕ → ℕ) :
    HasBoundedTwoRuns b ↔
      (∃ N : ℕ, ∀ n ≥ N, 2 ≤ b n) ∧ (∃ M : ℕ, ∀ m : ℕ, ∃ j < M, b (m + j) ≠ 2) :=
  Iff.rfl

/-- Condition `(C)` (tail singular continued fraction): eventually `b n + a n ≥ 2`. -/
def IsTailSCF (a : ℕ → ℤ) (b : ℕ → ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, (2 : ℤ) ≤ (b n : ℤ) + a n

/-- Definitional characterization of `IsTailSCF`. -/
theorem isTailSCF_def (a : ℕ → ℤ) (b : ℕ → ℕ) :
    IsTailSCF a b ↔ ∃ N : ℕ, ∀ n ≥ N, (2 : ℤ) ≤ (b n : ℤ) + a n :=
  Iff.rfl

/-- Condition `(D)` (tail nearest-integer continued fraction): eventually `b n ≥ 2` and
`b n + a (n + 1) ≥ 2`. -/
def IsTailNICF (a : ℕ → ℤ) (b : ℕ → ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, 2 ≤ b n ∧ (2 : ℤ) ≤ (b n : ℤ) + a (n + 1)

/-- Definitional characterization of `IsTailNICF`. -/
theorem isTailNICF_def (a : ℕ → ℤ) (b : ℕ → ℕ) :
    IsTailNICF a b ↔ ∃ N : ℕ, ∀ n ≥ N, 2 ≤ b n ∧ (2 : ℤ) ≤ (b n : ℤ) + a (n + 1) :=
  Iff.rfl

/-- Disjunction of the four sufficient structural conditions `(A)`–`(D)` for the general
semi-regular irrationality exponent formula. -/
def IsTh1Hyp (a : ℕ → ℤ) (b : ℕ → ℕ) : Prop :=
  HasBoundedNegRuns a ∨ HasBoundedTwoRuns b ∨ IsTailSCF a b ∨ IsTailNICF a b

/-- Definitional characterization of `IsTh1Hyp`. -/
theorem isTh1Hyp_def (a : ℕ → ℤ) (b : ℕ → ℕ) :
    IsTh1Hyp a b ↔
      HasBoundedNegRuns a ∨ HasBoundedTwoRuns b ∨ IsTailSCF a b ∨ IsTailNICF a b :=
  Iff.rfl

/-- Every regular continued fraction satisfies `HasBoundedNegRuns`. -/
theorem IsRCF.hasBoundedNegRuns {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsRCF a b) :
    HasBoundedNegRuns a :=
  ⟨1, fun m ↦ ⟨0, Nat.zero_lt_one, by rw [((isRCF_def a b).mp h).1 (m + 0)]; decide⟩⟩

/-- Every singular continued fraction satisfies `IsTailSCF`. -/
theorem IsSCF.isTailSCF {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsSCF a b) :
    IsTailSCF a b :=
  ⟨0, fun n _ ↦ (((isSCF_def a b).mp h).2 n).2⟩

/-- Every nearest-integer continued fraction satisfies `IsTailNICF`. -/
theorem IsNICF.isTailNICF {a : ℕ → ℤ} {b : ℕ → ℕ} (h : IsNICF a b) :
    IsTailNICF a b :=
  ⟨0, fun n _ ↦ ((isNICF_def a b).mp h).2 n⟩

/-! ### Unified step bounds and main irrationality exponent theorems -/

private lemma xi_le_two_mul_of_den_le {a : ℕ → ℤ} {b : ℕ → ℕ} (hbase : IsSRCFBase a b)
    {n : ℕ} (hle : srcfDen a b n ≤ srcfDen a b (n + 1)) :
    (srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ) ≤
      2 * (srcfDen a b (n + 1) : ℝ) := by
  have hleR : (srcfDen a b n : ℝ) ≤ (srcfDen a b (n + 1) : ℝ) := by exact_mod_cast hle
  have hqn_pos : (0 : ℝ) < (srcfDen a b n : ℝ) := Int.cast_pos.mpr (srcfDen_pos hbase n)
  rcases hbase.pm (n + 1) with ha2 | ha2
  · have hmul : srcfTail a b (n + 1) * (srcfDen a b n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (srcfTail_neg_ge_neg_one hbase ha2).2.le hqn_pos.le
    linarith
  · have hx := (srcfTail_pos_le_one hbase ha2).2
    have hmul : srcfTail a b (n + 1) * (srcfDen a b n : ℝ) ≤ (srcfDen a b n : ℝ) := by nlinarith
    linarith

private lemma half_mul_le_xi_of_two_mul_le {a : ℕ → ℤ} {b : ℕ → ℕ} (hbase : IsSRCFBase a b)
    {n : ℕ} (h2 : a (n + 1) = -1 → 2 * srcfDen a b n ≤ srcfDen a b (n + 1)) :
    (1 / 2 : ℝ) * (srcfDen a b (n + 1) : ℝ) ≤
      (srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ) := by
  have hqn_pos : (0 : ℝ) < (srcfDen a b n : ℝ) := Int.cast_pos.mpr (srcfDen_pos hbase n)
  have hqn1_pos : (0 : ℝ) < (srcfDen a b (n + 1) : ℝ) :=
    Int.cast_pos.mpr (srcfDen_pos hbase (n + 1))
  rcases hbase.pm (n + 1) with ha2 | ha2
  · have hx := (srcfTail_neg_ge_neg_one hbase ha2).1
    have hmul : -(srcfDen a b n : ℝ) ≤ srcfTail a b (n + 1) * (srcfDen a b n : ℝ) := by nlinarith
    have h2R : 2 * (srcfDen a b n : ℝ) ≤ (srcfDen a b (n + 1) : ℝ) := by exact_mod_cast h2 ha2
    linarith
  · have hx := (srcfTail_pos_le_one hbase ha2).1
    have hmul : 0 ≤ srcfTail a b (n + 1) * (srcfDen a b n : ℝ) := by nlinarith
    linarith

private lemma exists_last_run_start (P : ℕ → Prop) {N M n : ℕ}
    (hM : ∀ m ≥ N, ∃ j < M, P (m + j)) (hn : N + M ≤ n) :
    ∃ m₀, N ≤ m₀ ∧ m₀ ≤ n ∧ P m₀ ∧ (∀ k : ℕ, m₀ < k → k ≤ n → ¬ P k) ∧ n - m₀ < M := by
  classical
  obtain ⟨j, hjM, hjP⟩ := hM (n + 1 - M) (by omega)
  let s := (Finset.Icc N n).filter P
  have hj_mem : n + 1 - M + j ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hjP⟩
  have hne : s.Nonempty := ⟨_, hj_mem⟩
  let m₀ := s.max' hne
  have hm₀_mem := Finset.mem_filter.mp (Finset.max'_mem s hne)
  have hm₀_Icc := Finset.mem_Icc.mp hm₀_mem.1
  have hnot_after : ∀ k : ℕ, m₀ < k → k ≤ n → ¬ P k := fun k hk1 hk2 hkP ↦
    absurd (Finset.le_max' s k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hk2⟩, hkP⟩))
      (not_le_of_gt hk1)
  obtain ⟨j', hj', hj'P⟩ := hM (m₀ + 1) (by omega)
  have hgap : n - m₀ < M := by
    by_contra! hge
    exact hnot_after (m₀ + 1 + j') (by omega) (by omega) hj'P
  exact ⟨m₀, hm₀_Icc.1, hm₀_Icc.2, hm₀_mem.2, hnot_after, hgap⟩

private lemma srcfDen_succ_le_mul {a : ℕ → ℤ} {b : ℕ → ℕ} (hbase : IsSRCFBase a b)
    {n : ℕ} {C : ℤ} (hn : 1 ≤ n) (hC : 1 ≤ C)
    (hprev : srcfDen a b (n - 1) ≤ C * srcfDen a b n) :
    srcfDen a b (n + 1) ≤ (C + 1) * (b n : ℤ) * srcfDen a b n := by
  have hrec := srcfDen_add_two a b (n - 1)
  rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at hrec
  have ha_le : a n * srcfDen a b (n - 1) ≤ srcfDen a b (n - 1) := by
    rcases hbase.pm n with han | han <;> nlinarith [one_le_srcfDen hbase (n - 1)]
  have hb : (1 : ℤ) ≤ (b n : ℤ) := by exact_mod_cast hbase.one_le n
  have hqn := one_le_srcfDen hbase n
  have hCq : 0 ≤ C * srcfDen a b n := mul_nonneg (by omega) (by omega)
  have hCbm : C * srcfDen a b n ≤ C * (b n : ℤ) * srcfDen a b n := calc
    C * srcfDen a b n = C * srcfDen a b n * 1 := (mul_one _).symm
    _ ≤ C * srcfDen a b n * (b n : ℤ) := mul_le_mul_of_nonneg_left hb hCq
    _ = C * (b n : ℤ) * srcfDen a b n := by ring
  linarith

private lemma srcf_step_bounds_condA {a : ℕ → ℤ} {b : ℕ → ℕ} (hbase : IsSRCFBase a b)
    (hA : HasBoundedNegRuns a) :
    ∃ κ₁ κ₂ ρ σ τ : ℝ, 0 < κ₁ ∧ 0 < κ₂ ∧ 0 < ρ ∧ 0 < σ ∧ 0 < τ ∧
      ∀ᶠ n in atTop,
        ρ * (srcfDen a b n : ℝ) ≤ (srcfDen a b (n + 1) : ℝ) ∧
        σ * (srcfDen a b (n + 1) : ℝ) ≤
          (srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ) ∧
        (srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ) ≤
          τ * (srcfDen a b (n + 1) : ℝ) ∧
        κ₁ * (b n : ℝ) * (srcfDen a b n : ℝ) ≤ (srcfDen a b (n + 1) : ℝ) ∧
        (srcfDen a b (n + 1) : ℝ) ≤ κ₂ * (b n : ℝ) * (srcfDen a b n : ℝ) := by
  classical
  obtain ⟨L, hL⟩ := hA
  have hL1 : 1 ≤ L := by obtain ⟨j, hj, _⟩ := hL 0; omega
  have hP : ∀ m ≥ 0, ∃ j < L, a (m + j) = 1 := fun m _ ↦
    let ⟨j, hj, haj⟩ := hL m; ⟨j, hj, (hbase.pm _).resolve_left haj⟩
  have hstep : ∀ n : ℕ, L ≤ n →
      (b n : ℤ) * srcfDen a b n ≤ (L : ℤ) * srcfDen a b (n + 1) := by
    intro n hn
    rcases hbase.pm n with han | han
    · obtain ⟨m₀, _, hm₀_le, ham₀, hnot_after, hgap⟩ :=
        exists_last_run_start (fun m ↦ a m = 1) hP (by omega : 0 + L ≤ n)
      have hlt : m₀ < n := lt_of_le_of_ne hm₀_le fun heq ↦ by rw [heq] at ham₀; omega
      let h := n - m₀
      have hneg_run : ∀ k : ℕ, 1 ≤ k → k ≤ h → a (m₀ + k) = -1 := fun k hk1 hk2 ↦
        (hbase.pm _).resolve_right (hnot_after (m₀ + k) (by omega) (by omega))
      have hres := (srcfDen_neg_run_step hbase (by omega : 1 ≤ h) ham₀ hneg_run).2
      rw [show m₀ + h = n by omega] at hres
      have hq1 := one_le_srcfDen hbase (n + 1)
      have hhL : (h : ℤ) + 1 ≤ (L : ℤ) := by exact_mod_cast hgap
      exact hres.trans (mul_le_mul_of_nonneg_right hhL (by omega))
    · have hrec := srcfDen_add_two a b (n - 1)
      rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega, han, one_mul] at hrec
      have hqp := one_le_srcfDen hbase (n - 1)
      have hq1 := one_le_srcfDen hbase (n + 1)
      have hLZ : (1 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL1
      nlinarith only [hrec, hqp, hq1, hLZ]
  have hneg_ratio : ∀ n : ℕ, L ≤ n → a (n + 1) = -1 →
      ((L : ℤ) + 1) * srcfDen a b n ≤ (L : ℤ) * srcfDen a b (n + 1) := by
    intro n hn ha2
    obtain ⟨m₀, _, hm₀_le, ham₀, hnot_after, hgap⟩ :=
      exists_last_run_start (fun m ↦ a m = 1) hP (by omega : 0 + L ≤ n + 1)
    have hlt : m₀ < n + 1 := lt_of_le_of_ne hm₀_le fun heq ↦ by rw [heq] at ham₀; omega
    let h := n + 1 - m₀
    have hh : 1 ≤ h := by omega
    have hneg_run : ∀ k : ℕ, 1 ≤ k → k ≤ h → a (m₀ + k) = -1 := fun k hk1 hk2 ↦
      (hbase.pm _).resolve_right (hnot_after (m₀ + k) (by omega) (by omega))
    have hres := (srcfDen_neg_run_step hbase hh ham₀ hneg_run).1 (h - 1) (by omega)
    rw [show m₀ + (h - 1) = n by omega, show ((h - 1 : ℕ) : ℤ) + 2 = (h : ℤ) + 1 by omega,
      show ((h - 1 : ℕ) : ℤ) + 1 = (h : ℤ) by omega] at hres
    have hqn := one_le_srcfDen hbase n
    have hh1 : (1 : ℤ) ≤ (h : ℤ) := by exact_mod_cast hh
    have hhL : (h : ℤ) ≤ (L : ℤ) := by exact_mod_cast hgap.le
    have hdiff : 0 ≤ srcfDen a b (n + 1) - srcfDen a b n := by
      nlinarith only [hres, hqn, hh1]
    nlinarith only [hres, hdiff, hhL]
  refine ⟨1 / (L : ℝ), (L : ℝ) + 1, 1 / (L : ℝ), 1 / ((L : ℝ) + 1), (L : ℝ) + 1,
    by positivity, by positivity, by positivity, by positivity, by positivity, ?_⟩
  refine eventually_atTop.mpr ⟨L + 1, fun n hn ↦ ?_⟩
  have h1 := hstep n (by omega)
  have h1_prev := hstep (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at h1_prev
  have hq_prev_le : srcfDen a b (n - 1) ≤ (L : ℤ) * srcfDen a b n :=
    (le_mul_of_one_le_left (by have := one_le_srcfDen hbase (n - 1); omega)
      (by exact_mod_cast hbase.one_le (n - 1))).trans h1_prev
  have hq_lowZ : srcfDen a b n ≤ (L : ℤ) * srcfDen a b (n + 1) :=
    (le_mul_of_one_le_left (by have := one_le_srcfDen hbase n; omega)
      (by exact_mod_cast hbase.one_le n)).trans h1
  have hq_uppZ := srcfDen_succ_le_mul hbase (by omega) (by exact_mod_cast hL1) hq_prev_le
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hLp1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have h1R : (b n : ℝ) * (srcfDen a b n : ℝ) ≤ (L : ℝ) * (srcfDen a b (n + 1) : ℝ) := by
    exact_mod_cast h1
  have hq_lowR : (srcfDen a b n : ℝ) ≤ (L : ℝ) * (srcfDen a b (n + 1) : ℝ) := by
    exact_mod_cast hq_lowZ
  have hq_uppR : (srcfDen a b (n + 1) : ℝ) ≤ ((L : ℝ) + 1) * (b n : ℝ) * (srcfDen a b n : ℝ) := by
    exact_mod_cast hq_uppZ
  have hqn_pos : (0 : ℝ) < (srcfDen a b n : ℝ) := Int.cast_pos.mpr (srcfDen_pos hbase n)
  have hqn1_pos : (0 : ℝ) < (srcfDen a b (n + 1) : ℝ) :=
    Int.cast_pos.mpr (srcfDen_pos hbase (n + 1))
  have hxi : (1 / ((L : ℝ) + 1)) * (srcfDen a b (n + 1) : ℝ) ≤
      (srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ) ∧
      (srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ) ≤
        ((L : ℝ) + 1) * (srcfDen a b (n + 1) : ℝ) := by
    rcases hbase.pm (n + 1) with ha2 | ha2
    · have hx := srcfTail_neg_ge_neg_one hbase ha2
      have hmul_le0 : srcfTail a b (n + 1) * (srcfDen a b n : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hx.2.le hqn_pos.le
      have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      have hratR : ((L : ℝ) + 1) * (srcfDen a b n : ℝ) ≤ (L : ℝ) * (srcfDen a b (n + 1) : ℝ) := by
        exact_mod_cast hneg_ratio n (by omega) ha2
      have hqn_le :
          (srcfDen a b n : ℝ) ≤ ((L : ℝ) / ((L : ℝ) + 1)) * (srcfDen a b (n + 1) : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hLp1_pos]; linarith
      have htail : -(srcfDen a b n : ℝ) ≤ srcfTail a b (n + 1) * (srcfDen a b n : ℝ) := by
        nlinarith only [hx.1, hqn_pos]
      have hcancel : (srcfDen a b (n + 1) : ℝ) -
          ((L : ℝ) / ((L : ℝ) + 1)) * (srcfDen a b (n + 1) : ℝ) =
          (1 / ((L : ℝ) + 1)) * (srcfDen a b (n + 1) : ℝ) := by
        field_simp [hLp1_pos.ne']; ring
      have hupp_mul : (srcfDen a b (n + 1) : ℝ) ≤ ((L : ℝ) + 1) * (srcfDen a b (n + 1) : ℝ) :=
        le_mul_of_one_le_left hqn1_pos.le (by linarith)
      exact ⟨by linarith, by linarith⟩
    · have hx := srcfTail_pos_le_one hbase ha2
      have hpos_t : 0 ≤ srcfTail a b (n + 1) * (srcfDen a b n : ℝ) :=
        mul_nonneg hx.1.le hqn_pos.le
      have h1_le : 1 / ((L : ℝ) + 1) ≤ 1 := (div_le_one hLp1_pos).mpr (by linarith)
      have hlow_mul :
          (1 / ((L : ℝ) + 1)) * (srcfDen a b (n + 1) : ℝ) ≤ (srcfDen a b (n + 1) : ℝ) :=
        mul_le_of_le_one_left hqn1_pos.le h1_le
      have hmul : srcfTail a b (n + 1) * (srcfDen a b n : ℝ) ≤ (srcfDen a b n : ℝ) := by
        nlinarith only [hx.2, hqn_pos]
      exact ⟨by linarith, by linarith⟩
  refine ⟨?_, hxi.1, hxi.2, ?_, hq_uppR⟩
  · rw [one_div, inv_mul_le_iff₀ hL_pos]; exact hq_lowR
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hL_pos]; linarith

private lemma srcf_step_bounds_condB {a : ℕ → ℤ} {b : ℕ → ℕ} (hbase : IsSRCFBase a b)
    (hB : HasBoundedTwoRuns b) :
    ∃ κ₁ κ₂ ρ σ τ : ℝ, 0 < κ₁ ∧ 0 < κ₂ ∧ 0 < ρ ∧ 0 < σ ∧ 0 < τ ∧
      ∀ᶠ n in atTop,
        ρ * (srcfDen a b n : ℝ) ≤ (srcfDen a b (n + 1) : ℝ) ∧
        σ * (srcfDen a b (n + 1) : ℝ) ≤
          (srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ) ∧
        (srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ) ≤
          τ * (srcfDen a b (n + 1) : ℝ) ∧
        κ₁ * (b n : ℝ) * (srcfDen a b n : ℝ) ≤ (srcfDen a b (n + 1) : ℝ) ∧
        (srcfDen a b (n + 1) : ℝ) ≤ κ₂ * (b n : ℝ) * (srcfDen a b n : ℝ) := by
  classical
  obtain ⟨⟨N, hN⟩, ⟨M, hM⟩⟩ := hB
  have hM1 : 1 ≤ M := by obtain ⟨j, hj, _⟩ := hM 0; omega
  have hP : ∀ m ≥ N + 1, ∃ j < M, 3 ≤ b (m + j) := fun m hm ↦ by
    obtain ⟨j, hjM, hbj⟩ := hM m
    exact ⟨j, hjM, by have := hN (m + j) (by omega); omega⟩
  have hratio : ∀ n : ℕ, N + 1 + M ≤ n →
      ((M : ℤ) + 1) * srcfDen a b n ≤ (M : ℤ) * srcfDen a b (n + 1) := by
    intro n hn
    by_cases hb3 : 3 ≤ b n
    · have hlt : srcfDen a b (n - 1) < srcfDen a b n := by
        simpa [show n - 1 + 1 = n by omega] using
          srcfDen_lt_succ_of_two_le hbase (n - 1) (hN (n - 1) (by omega))
      have hrec := srcfDen_add_two a b (n - 1)
      rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at hrec
      have ha : -1 ≤ a n := by rcases hbase.pm n with han | han <;> omega
      have hqp := one_le_srcfDen hbase (n - 1)
      have hb3Z : (3 : ℤ) ≤ (b n : ℤ) := by exact_mod_cast hb3
      have hqn := one_le_srcfDen hbase n
      have h2q : 2 * srcfDen a b n ≤ srcfDen a b (n + 1) := by
        nlinarith only [hrec, hlt, ha, hqp, hb3Z, hqn]
      have hMZ : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM1
      nlinarith only [h2q, hMZ, hqn]
    · obtain ⟨m₀, hm₀_ge, hm₀_le, hm₀_3, hnot_after, hgap⟩ :=
        exists_last_run_start (fun m ↦ 3 ≤ b m) hP hn
      have hlt : m₀ < n := lt_of_le_of_ne hm₀_le fun heq ↦ by rw [heq] at hm₀_3; exact hb3 hm₀_3
      let h := n - m₀
      have htwo_after : ∀ k : ℕ, 1 ≤ k → k ≤ h → b (m₀ + k) = 2 := fun k hk1 hk2 ↦ by
        have h2 := hN (m₀ + k) (by omega)
        have hnot3 := hnot_after (m₀ + k) (by omega) (by omega)
        omega
      have hres := srcfDen_two_run_step hbase (by omega : 1 ≤ h) hm₀_3 htwo_after
        (fun _ ↦ hN (m₀ - 1) (by omega)) h le_rfl
      rw [show m₀ + h = n by omega] at hres
      have hqn := one_le_srcfDen hbase n
      have hh1 : (1 : ℤ) ≤ (h : ℤ) := by exact_mod_cast show 1 ≤ h by omega
      have hdiff : 0 ≤ srcfDen a b (n + 1) - srcfDen a b n := by
        nlinarith only [hres, hqn, hh1]
      have hhM : (h : ℤ) + 1 ≤ (M : ℤ) := by exact_mod_cast hgap
      nlinarith only [hres, hdiff, hhM]
  refine ⟨1 / ((M : ℝ) + 1), 2, 1, 1 / ((M : ℝ) + 1), 2,
    by positivity, by positivity, by positivity, by positivity, by positivity, ?_⟩
  refine eventually_atTop.mpr ⟨N + M + 2, fun n hn ↦ ?_⟩
  have hr_n := hratio n (by omega)
  have hr_prev : ((M : ℤ) + 1) * srcfDen a b (n - 1) ≤ (M : ℤ) * srcfDen a b n := by
    simpa [show n - 1 + 1 = n by omega] using hratio (n - 1) (by omega)
  have hqn_lt := srcfDen_lt_succ_of_two_le hbase n (hN n (by omega))
  have hqprev_lt : srcfDen a b (n - 1) < srcfDen a b n := by
    simpa [show n - 1 + 1 = n by omega] using
      srcfDen_lt_succ_of_two_le hbase (n - 1) (hN (n - 1) (by omega))
  have hqn_ltR : (srcfDen a b n : ℝ) < (srcfDen a b (n + 1) : ℝ) := by exact_mod_cast hqn_lt
  have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hr_nR : ((M : ℝ) + 1) * (srcfDen a b n : ℝ) ≤ (M : ℝ) * (srcfDen a b (n + 1) : ℝ) := by
    exact_mod_cast hr_n
  have hqn_pos : (0 : ℝ) < (srcfDen a b n : ℝ) := Int.cast_pos.mpr (srcfDen_pos hbase n)
  have hxi_low : (1 / ((M : ℝ) + 1)) * (srcfDen a b (n + 1) : ℝ) ≤
      (srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ) := by
    have hx_ge : -(1 : ℝ) ≤ srcfTail a b (n + 1) := by
      rcases hbase.pm (n + 1) with ha2 | ha2
      · exact (srcfTail_neg_ge_neg_one hbase ha2).1
      · linarith [(srcfTail_pos_le_one hbase ha2).1]
    have hqn_le : (srcfDen a b n : ℝ) ≤ ((M : ℝ) / ((M : ℝ) + 1)) * (srcfDen a b (n + 1) : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hM_pos]; linarith
    have hid : (srcfDen a b (n + 1) : ℝ) -
        ((M : ℝ) / ((M : ℝ) + 1)) * (srcfDen a b (n + 1) : ℝ) =
        (1 / ((M : ℝ) + 1)) * (srcfDen a b (n + 1) : ℝ) := by
      field_simp [hM_pos.ne']; ring
    have htail : -(srcfDen a b n : ℝ) ≤ srcfTail a b (n + 1) * (srcfDen a b n : ℝ) := by
      nlinarith only [hx_ge, hqn_pos]
    linarith
  have hq_lowZ : (b n : ℤ) * srcfDen a b n ≤ ((M : ℤ) + 1) * srcfDen a b (n + 1) := by
    have hrec := srcfDen_add_two a b (n - 1)
    rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at hrec
    have ha_ge : -srcfDen a b (n - 1) ≤ a n * srcfDen a b (n - 1) := by
      rcases hbase.pm n with han | han
      · rw [han, neg_one_mul]
      · rw [han, one_mul]; have := one_le_srcfDen hbase (n - 1); omega
    have hqp := one_le_srcfDen hbase (n - 1)
    have hstep1 : (b n : ℤ) * (srcfDen a b n - srcfDen a b (n - 1)) ≤
        (b n : ℤ) * srcfDen a b n - srcfDen a b (n - 1) := by
      have hmul := le_mul_of_one_le_left (by omega : 0 ≤ srcfDen a b (n - 1))
        (by exact_mod_cast hbase.one_le n : (1 : ℤ) ≤ (b n : ℤ))
      linarith only [hmul, show (b n : ℤ) * (srcfDen a b n - srcfDen a b (n - 1)) =
        (b n : ℤ) * srcfDen a b n - (b n : ℤ) * srcfDen a b (n - 1) by ring]
    have hstep2 : srcfDen a b n ≤ ((M : ℤ) + 1) * (srcfDen a b n - srcfDen a b (n - 1)) := by
      linarith only [hr_prev, show ((M : ℤ) + 1) * (srcfDen a b n - srcfDen a b (n - 1)) =
        (M : ℤ) * srcfDen a b n + srcfDen a b n - ((M : ℤ) + 1) * srcfDen a b (n - 1) by ring]
    have h1 := mul_le_mul_of_nonneg_left hstep2 (Int.natCast_nonneg (b n))
    have h2 := mul_le_mul_of_nonneg_left hstep1 (by omega : (0 : ℤ) ≤ (M : ℤ) + 1)
    have h3 := mul_le_mul_of_nonneg_left
      (by linarith only [hrec, ha_ge] :
        (b n : ℤ) * srcfDen a b n - srcfDen a b (n - 1) ≤ srcfDen a b (n + 1))
      (by omega : (0 : ℤ) ≤ (M : ℤ) + 1)
    have hid : (b n : ℤ) * (((M : ℤ) + 1) * (srcfDen a b n - srcfDen a b (n - 1))) =
        ((M : ℤ) + 1) * ((b n : ℤ) * (srcfDen a b n - srcfDen a b (n - 1))) := by ring
    linarith only [h1, h2, h3, hid]
  have hq_uppZ := srcfDen_succ_le_mul hbase (n := n) (C := 1) (by omega) le_rfl
    (by simpa using hqprev_lt.le)
  have hq_lowR : (b n : ℝ) * (srcfDen a b n : ℝ) ≤
      ((M : ℝ) + 1) * (srcfDen a b (n + 1) : ℝ) := by exact_mod_cast hq_lowZ
  have hq_uppR : (srcfDen a b (n + 1) : ℝ) ≤ 2 * (b n : ℝ) * (srcfDen a b n : ℝ) := by
    exact_mod_cast hq_uppZ
  refine ⟨by linarith, hxi_low, xi_le_two_mul_of_den_le hbase hqn_lt.le, ?_, hq_uppR⟩
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hM_pos]; linarith

private lemma srcf_step_bounds_condCD {a : ℕ → ℤ} {b : ℕ → ℕ} (hbase : IsSRCFBase a b)
    (hCD : IsTailSCF a b ∨ IsTailNICF a b) :
    ∃ κ₁ κ₂ ρ σ τ : ℝ, 0 < κ₁ ∧ 0 < κ₂ ∧ 0 < ρ ∧ 0 < σ ∧ 0 < τ ∧
      ∀ᶠ n in atTop,
        ρ * (srcfDen a b n : ℝ) ≤ (srcfDen a b (n + 1) : ℝ) ∧
        σ * (srcfDen a b (n + 1) : ℝ) ≤
          (srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ) ∧
        (srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ) ≤
          τ * (srcfDen a b (n + 1) : ℝ) ∧
        κ₁ * (b n : ℝ) * (srcfDen a b n : ℝ) ≤ (srcfDen a b (n + 1) : ℝ) ∧
        (srcfDen a b (n + 1) : ℝ) ≤ κ₂ * (b n : ℝ) * (srcfDen a b n : ℝ) := by
  have hstep : ∃ N : ℕ, ∀ n ≥ N,
      srcfDen a b n < srcfDen a b (n + 1) ∧ srcfDen a b (n - 1) < srcfDen a b n ∧
      (a (n + 1) = -1 → 2 * srcfDen a b n ≤ srcfDen a b (n + 1)) ∧
      (b n : ℤ) * srcfDen a b n ≤ 2 * srcfDen a b (n + 1) := by
    rcases hCD with ⟨N, hN⟩ | ⟨N, hN⟩
    · refine ⟨N + 2, fun n hn ↦ ?_⟩
      have hcond : ∀ m, N ≤ m → 2 ≤ b m ∨ a m = 1 := fun m hm ↦ by
        have := hN m hm
        rcases hbase.pm m with ham | ham <;> [exact Or.inl (by omega); exact Or.inr ham]
      have hlt : srcfDen a b (n - 1) < srcfDen a b n := by
        simpa [show n - 1 + 1 = n by omega] using
          srcfDen_lt_succ_of_pos hbase (by omega) (hcond (n - 1) (by omega))
      refine ⟨srcfDen_lt_succ_of_pos hbase (by omega) (hcond n (by omega)), hlt, ?_, ?_⟩
      · intro _
        have hrec := srcfDen_add_two a b (n - 1)
        rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at hrec
        have hqp := one_le_srcfDen hbase (n - 1)
        have hqn := one_le_srcfDen hbase n
        rcases hbase.pm n with han | han
        · have hb3 : (3 : ℤ) ≤ (b n : ℤ) := by have := hN n (by omega); omega
          nlinarith only [hrec, hlt, hqp, hqn, han, hb3]
        · have hb2 : (2 : ℤ) ≤ (b n : ℤ) := by have := hbase.one_le_add n; omega
          nlinarith only [hrec, hlt, hqp, hqn, han, hb2]
      · have hrec := srcfDen_add_two a b (n - 1)
        rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at hrec
        have hqp := one_le_srcfDen hbase (n - 1)
        have hqn := one_le_srcfDen hbase n
        rcases hbase.pm n with han | han
        · have hb3 : (3 : ℤ) ≤ (b n : ℤ) := by have := hN n (by omega); omega
          nlinarith only [hrec, hlt, hqp, hqn, han, hb3]
        · rw [han, one_mul] at hrec
          have hq1 := one_le_srcfDen hbase (n + 1)
          linarith only [hrec, hqp, hq1]
    · refine ⟨N + 1, fun n hn ↦ ?_⟩
      have hlt : srcfDen a b (n - 1) < srcfDen a b n := by
        simpa [show n - 1 + 1 = n by omega] using
          srcfDen_lt_succ_of_two_le hbase (n - 1) (hN (n - 1) (by omega)).1
      refine ⟨srcfDen_lt_succ_of_two_le hbase n (hN n (by omega)).1, hlt, ?_, ?_⟩
      · intro _
        have hrec := srcfDen_add_two a b (n - 1)
        rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at hrec
        have hb3 : (3 : ℤ) ≤ (b n : ℤ) := by have := (hN n (by omega)).2; omega
        have ha : -srcfDen a b (n - 1) ≤ a n * srcfDen a b (n - 1) := by
          rcases hbase.pm n with han | han <;> nlinarith only [han, one_le_srcfDen hbase (n - 1)]
        have hqn := one_le_srcfDen hbase n
        nlinarith only [hrec, hlt, hb3, ha, hqn]
      · have hrec := srcfDen_add_two a b (n - 1)
        rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at hrec
        have hqp := one_le_srcfDen hbase (n - 1)
        have hqn := one_le_srcfDen hbase n
        have hb2 : (2 : ℤ) ≤ (b n : ℤ) := by exact_mod_cast (hN n (by omega)).1
        rcases hbase.pm n with han | han <;> nlinarith only [hrec, hlt, hqp, hqn, hb2, han]
  obtain ⟨N, hN⟩ := hstep
  refine ⟨1 / 2, 2, 1, 1 / 2, 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  refine eventually_atTop.mpr ⟨N + 1, fun n hn ↦ ?_⟩
  obtain ⟨hqn_lt, hqp_lt, h2q, hq_lowZ⟩ := hN n (by omega)
  have hqn_ltR : (srcfDen a b n : ℝ) < (srcfDen a b (n + 1) : ℝ) := by exact_mod_cast hqn_lt
  have hq_uppZ := srcfDen_succ_le_mul hbase (n := n) (C := 1) (by omega) le_rfl
    (by simpa using hqp_lt.le)
  have hq_lowR : (1 / 2 : ℝ) * (b n : ℝ) * (srcfDen a b n : ℝ) ≤ (srcfDen a b (n + 1) : ℝ) := by
    have : (b n : ℝ) * (srcfDen a b n : ℝ) ≤ 2 * (srcfDen a b (n + 1) : ℝ) := by
      exact_mod_cast hq_lowZ
    linarith
  have hq_uppR : (srcfDen a b (n + 1) : ℝ) ≤ 2 * (b n : ℝ) * (srcfDen a b n : ℝ) := by
    exact_mod_cast hq_uppZ
  refine ⟨by linarith, half_mul_le_xi_of_two_mul_le hbase h2q,
    xi_le_two_mul_of_den_le hbase hqn_lt.le, hq_lowR, hq_uppR⟩

/-- Unified asymptotic step bounds for SRCF continuant denominators and remainder terms
`q_{n+1} + x_{n+1} q_n` under any of the four structural conditions `(A)`–`(D)`. -/
theorem srcf_th1_step_bounds {a : ℕ → ℤ} {b : ℕ → ℕ}
    (hsrcf : IsSRCF a b) (hhyp : IsTh1Hyp a b) :
    ∃ κ₁ κ₂ ρ σ τ : ℝ, 0 < κ₁ ∧ 0 < κ₂ ∧ 0 < ρ ∧ 0 < σ ∧ 0 < τ ∧
      ∀ᶠ n in atTop,
        ρ * (srcfDen a b n : ℝ) ≤ (srcfDen a b (n + 1) : ℝ) ∧
        σ * (srcfDen a b (n + 1) : ℝ) ≤
          (srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ) ∧
        (srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ) ≤
          τ * (srcfDen a b (n + 1) : ℝ) ∧
        κ₁ * (b n : ℝ) * (srcfDen a b n : ℝ) ≤ (srcfDen a b (n + 1) : ℝ) ∧
        (srcfDen a b (n + 1) : ℝ) ≤ κ₂ * (b n : ℝ) * (srcfDen a b n : ℝ) := by
  have hbase := hsrcf.base
  rcases hhyp with hA | hB | hC | hD
  · exact srcf_step_bounds_condA hbase hA
  · exact srcf_step_bounds_condB hbase hB
  · exact srcf_step_bounds_condCD hbase (Or.inl hC)
  · exact srcf_step_bounds_condCD hbase (Or.inr hD)

private lemma tendsto_srcfDen_real_atTop {a : ℕ → ℤ} {b : ℕ → ℕ} (hbase : IsSRCFBase a b) :
    Tendsto (fun n : ℕ ↦ (srcfDen a b n : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun R ↦
    let ⟨N, hN⟩ := tendsto_atTop_atTop.mp (tendsto_srcfDen_atTop hbase) (⌈R⌉)
    ⟨N, fun n hn ↦ (Int.le_ceil R).trans (by exact_mod_cast hN n hn)⟩

/-- Irrationality exponent formulas for an infinite semi-regular continued fraction satisfying one
of the four structural conditions `(A)`–`(D)`, expressed both in terms of consecutive continuant
denominators and in terms of the partial denominators `b n`. -/
theorem irrationalityExponent_srcfVal_eq_of_th1 (b₀ : ℤ) {a : ℕ → ℤ} {b : ℕ → ℕ}
    (hsrcf : IsSRCF a b) (hhyp : IsTh1Hyp a b) :
    TauCeti.irrationalityExponent (srcfVal b₀ a b) =
      1 + limsup (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (srcfDen a b (n + 1) : ℝ) /
          Real.log (srcfDen a b n : ℝ))) atTop ∧
    TauCeti.irrationalityExponent (srcfVal b₀ a b) =
      2 + limsup (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (b n : ℝ) /
          Real.log (srcfDen a b n : ℝ))) atTop := by
  have hbase := hsrcf.base
  obtain ⟨κ₁, κ₂, ρ, σ, τ, hκ₁, hκ₂, hρ, hσ, hτ, hev⟩ := srcf_th1_step_bounds hsrcf hhyp
  let q : ℕ → ℕ := fun n ↦ (srcfDen a b n).toNat
  have hq_cast : ∀ n : ℕ, (q n : ℤ) = srcfDen a b n := fun n ↦
    Int.toNat_of_nonneg (by have := one_le_srcfDen hbase n; omega)
  have hq_castR : ∀ n : ℕ, (q n : ℝ) = (srcfDen a b n : ℝ) := fun n ↦ by
    exact_mod_cast hq_cast n
  have hq1 : ∀ n : ℕ, 1 ≤ q n := fun n ↦ by
    rw [← Int.ofNat_le, hq_cast n]; exact one_le_srcfDen hbase n
  have hcop : ∀ n : ℕ, IsCoprime (srcfNum b₀ a b n) (q n : ℤ) := fun n ↦ by
    rw [hq_cast n]; exact isCoprime_srcfNum_srcfDen b₀ hbase.pm b n
  have htend : Tendsto q atTop atTop := tendsto_atTop_atTop.mpr fun M ↦
    let ⟨N, hN⟩ := tendsto_atTop_atTop.mp (tendsto_srcfDen_atTop hbase) (M : ℤ)
    ⟨N, fun n hn ↦ by rw [← Int.ofNat_le, hq_cast n]; exact hN n hn⟩
  have happrox : ∃ ρ' σ' τ' : ℝ, 0 < ρ' ∧ 0 < σ' ∧ 0 < τ' ∧
      ∀ᶠ n in atTop,
        ρ' * (q n : ℝ) ≤ (q (n + 1) : ℝ) ∧
        σ' / ((q n : ℝ) * (q (n + 1) : ℝ)) ≤
          |srcfVal b₀ a b - (srcfNum b₀ a b n : ℝ) / (q n : ℝ)| ∧
        |srcfVal b₀ a b - (srcfNum b₀ a b n : ℝ) / (q n : ℝ)| ≤
          τ' / ((q n : ℝ) * (q (n + 1) : ℝ)) := by
    refine ⟨ρ, 1 / τ, 1 / σ, hρ, one_div_pos.mpr hτ, one_div_pos.mpr hσ, ?_⟩
    filter_upwards [hev] with n ⟨hρ_n, hσ_n, hτ_n, _, _⟩
    have hqn_pos : (0 : ℝ) < (srcfDen a b n : ℝ) := Int.cast_pos.mpr (srcfDen_pos hbase n)
    have hqn1_pos : (0 : ℝ) < (srcfDen a b (n + 1) : ℝ) :=
      Int.cast_pos.mpr (srcfDen_pos hbase (n + 1))
    have hxi_pos := srcfDen_add_mul_srcfTail_pos hbase n
    have herr := abs_srcfVal_sub_convergent hbase b₀ n
    rw [abs_of_pos hxi_pos] at herr
    rw [hq_castR n, hq_castR (n + 1), herr]
    refine ⟨hρ_n, ?_, ?_⟩
    · calc (1 / τ) / ((srcfDen a b n : ℝ) * (srcfDen a b (n + 1) : ℝ))
          = 1 / ((srcfDen a b n : ℝ) * (τ * (srcfDen a b (n + 1) : ℝ))) := by ring
        _ ≤ 1 / ((srcfDen a b n : ℝ) *
              ((srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ))) :=
            one_div_le_one_div_of_le (mul_pos hqn_pos hxi_pos) (by gcongr)
    · calc 1 / ((srcfDen a b n : ℝ) *
              ((srcfDen a b (n + 1) : ℝ) + srcfTail a b (n + 1) * (srcfDen a b n : ℝ)))
          ≤ 1 / ((srcfDen a b n : ℝ) * (σ * (srcfDen a b (n + 1) : ℝ))) :=
            one_div_le_one_div_of_le (mul_pos hqn_pos (mul_pos hσ hqn1_pos)) (by gcongr)
        _ = (1 / σ) / ((srcfDen a b n : ℝ) * (srcfDen a b (n + 1) : ℝ)) := by ring
  have hmain := (irrational_and_irrationalityExponent_of_approx (srcfVal b₀ a b)
    (srcfNum b₀ a b) q hq1 hcop htend happrox).2
  simp_rw [hq_castR] at hmain
  refine ⟨hmain, ?_⟩
  let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal
    (Real.log (srcfDen a b (n + 1) : ℝ) / Real.log (srcfDen a b n : ℝ))
  let s : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal
    (Real.log (b n : ℝ) / Real.log (srcfDen a b n : ℝ))
  let c₁ : ℝ := max 0 (-Real.log κ₁)
  let c₂ : ℝ := max 0 (Real.log κ₂)
  let e₁ : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (c₁ / Real.log (srcfDen a b n : ℝ))
  let e₂ : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (c₂ / Real.log (srcfDen a b n : ℝ))
  have htend_q := tendsto_srcfDen_real_atTop hbase
  have htend_log : Tendsto (fun n : ℕ ↦ Real.log (srcfDen a b n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp htend_q
  have he₁ : Tendsto e₁ atTop (𝓝 0) := by
    simpa only [e₁, Function.comp_apply, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (htend_log.const_div_atTop c₁)
  have he₂ : Tendsto e₂ atTop (𝓝 0) := by
    simpa only [e₂, Function.comp_apply, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (htend_log.const_div_atTop c₂)
  have hbounds : ∀ᶠ n in atTop, 1 + s n ≤ r n + e₁ n ∧ r n ≤ (1 + s n) + e₂ n := by
    have hq_ge2 := (htend_q.eventually_ge_atTop 2).and
      ((htend_q.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop 2)
    filter_upwards [hev, hq_ge2] with n ⟨_, _, _, hlow_b, hupp_b⟩ ⟨hqn2, hqn1_2⟩
    dsimp only [Function.comp_apply] at hqn1_2
    have hqn_pos : (0 : ℝ) < (srcfDen a b n : ℝ) := by linarith
    have hqn1_pos : (0 : ℝ) < (srcfDen a b (n + 1) : ℝ) := by linarith
    have hb_ge1 : (1 : ℝ) ≤ (b n : ℝ) := by exact_mod_cast hbase.one_le n
    have hb_pos : (0 : ℝ) < (b n : ℝ) := by linarith
    have hlq : 0 < Real.log (srcfDen a b n : ℝ) := Real.log_pos (by linarith)
    have hlq1 : 0 < Real.log (srcfDen a b (n + 1) : ℝ) := Real.log_pos (by linarith)
    have hlb : 0 ≤ Real.log (b n : ℝ) := Real.log_nonneg hb_ge1
    have hlog_low := Real.log_le_log (by positivity) hlow_b
    rw [Real.log_mul (by positivity) hqn_pos.ne', Real.log_mul hκ₁.ne' hb_pos.ne'] at hlog_low
    have hlog_upp := Real.log_le_log hqn1_pos hupp_b
    rw [Real.log_mul (by positivity) hqn_pos.ne', Real.log_mul hκ₂.ne' hb_pos.ne'] at hlog_upp
    have hc1_ge : -Real.log κ₁ ≤ c₁ := le_max_right _ _
    have hc2_ge : Real.log κ₂ ≤ c₂ := le_max_right _ _
    have hc1_nn : 0 ≤ c₁ := le_max_left _ _
    have hc2_nn : 0 ≤ c₂ := le_max_left _ _
    have hr1 : 1 + Real.log (b n : ℝ) / Real.log (srcfDen a b n : ℝ) ≤
        Real.log (srcfDen a b (n + 1) : ℝ) / Real.log (srcfDen a b n : ℝ) +
          c₁ / Real.log (srcfDen a b n : ℝ) := by
      rw [← div_self hlq.ne', ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hlq.le
    have hr2 : Real.log (srcfDen a b (n + 1) : ℝ) / Real.log (srcfDen a b n : ℝ) ≤
        1 + Real.log (b n : ℝ) / Real.log (srcfDen a b n : ℝ) +
          c₂ / Real.log (srcfDen a b n : ℝ) := by
      rw [← div_self hlq.ne', ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hlq.le
    constructor
    · have hof := ENNReal.ofReal_le_ofReal hr1
      rwa [ENNReal.ofReal_add zero_le_one (div_nonneg hlb hlq.le), ENNReal.ofReal_one,
        ENNReal.ofReal_add (div_nonneg hlq1.le hlq.le) (div_nonneg hc1_nn hlq.le)] at hof
    · have hof := ENNReal.ofReal_le_ofReal hr2
      rwa [ENNReal.ofReal_add (add_nonneg zero_le_one (div_nonneg hlb hlq.le))
          (div_nonneg hc2_nn hlq.le),
        ENNReal.ofReal_add zero_le_one (div_nonneg hlb hlq.le), ENNReal.ofReal_one] at hof
  have hlim : limsup r atTop = limsup (fun n ↦ 1 + s n) atTop := le_antisymm
    ((limsup_le_limsup (hbounds.mono fun _ h ↦ h.2)).trans_eq
      (ENNReal.limsup_add_of_right_tendsto_zero he₂ (fun n ↦ 1 + s n)))
    ((limsup_le_limsup (hbounds.mono fun _ h ↦ h.1)).trans_eq
      (ENNReal.limsup_add_of_right_tendsto_zero he₁ r))
  rw [hmain, hlim, limsup_const_add atTop s 1 (by isBoundedDefault) (by isBoundedDefault),
    ← add_assoc]
  norm_num [s]

/-- If an infinite semi-regular continued fraction satisfies one of `(A)`–`(D)` and has
bounded partial denominators `b n`, then its irrationality exponent equals `2`. -/
theorem irrationalityExponent_srcfVal_eq_two_of_bdd (b₀ : ℤ) {a : ℕ → ℤ} {b : ℕ → ℕ}
    (hsrcf : IsSRCF a b) (hhyp : IsTh1Hyp a b) (hbdd : ∃ B : ℕ, ∀ n : ℕ, b n ≤ B) :
    TauCeti.irrationalityExponent (srcfVal b₀ a b) = 2 := by
  obtain ⟨B, hB⟩ := hbdd
  rw [(irrationalityExponent_srcfVal_eq_of_th1 b₀ hsrcf hhyp).2]
  have htend_q := tendsto_srcfDen_real_atTop hsrcf.base
  have htend_upp : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (Real.log (B : ℝ) / Real.log (srcfDen a b n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((Real.tendsto_log_atTop.comp htend_q).const_div_atTop (Real.log B))
  have h0 : limsup (fun n : ℕ ↦
      ENNReal.ofReal (Real.log (b n : ℝ) / Real.log (srcfDen a b n : ℝ))) atTop = 0 := by
    refine le_antisymm ?_ bot_le
    refine (limsup_le_limsup ?_).trans_eq htend_upp.limsup_eq
    filter_upwards [htend_q.eventually_ge_atTop 2] with n hn2
    have hlq : 0 < Real.log (srcfDen a b n : ℝ) := Real.log_pos (by linarith)
    have hb_pos : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast hsrcf.base.one_le n
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (Real.log_le_log hb_pos (by exact_mod_cast hB n)) hlq.le)
  rw [h0, add_zero]

/-! ### Product enclosure and product-logarithmic formula -/

private lemma fib_succ_le_two_pow : ∀ n : ℕ, Nat.fib (n + 1) ≤ 2 ^ n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have h1 := fib_succ_le_two_pow (n + 1)
    have h0 := fib_succ_le_two_pow n
    rw [show n + 2 + 1 = (n + 1) + 2 by omega, Nat.fib_add_two,
      show n + 2 = (n + 1) + 1 by omega, pow_succ (2 : ℕ) (n + 1)]
    rw [pow_succ (2 : ℕ) n] at h1 ⊢; omega

/-- Two-sided product enclosure for SRCF continuant denominators under `(A)`–`(D)`:
there exists `K > 0` such that `K ^ n * ∏_{k < n} b k ≤ q_n ≤ F_{n+1} * ∏_{k < n} b k`
for every `n : ℕ`. -/
theorem srcfDen_between_pow_prod_and_fib {a : ℕ → ℤ} {b : ℕ → ℕ}
    (hsrcf : IsSRCF a b) (hhyp : IsTh1Hyp a b) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
      K ^ n * (∏ k ∈ Finset.range n, (b k : ℝ)) ≤ (srcfDen a b n : ℝ) ∧
      (srcfDen a b n : ℝ) ≤ (Nat.fib (n + 1) : ℝ) * ∏ k ∈ Finset.range n, (b k : ℝ) := by
  have hbase := hsrcf.base
  obtain ⟨κ₁, _, _, _, _, hκ₁, _, _, _, _, hev⟩ := srcf_th1_step_bounds hsrcf hhyp
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hmin : ∀ M : ℕ, ∃ K : ℝ, 0 < K ∧ K ≤ κ₁ ∧ ∀ k : ℕ, k < M →
      K ≤ (srcfDen a b (k + 1) : ℝ) / ((b k : ℝ) * (srcfDen a b k : ℝ)) := by
    intro M
    induction M with
    | zero => exact ⟨κ₁, hκ₁, le_rfl, fun k hk ↦ by omega⟩
    | succ m ih =>
      obtain ⟨K, hK0, hKκ, hKm⟩ := ih
      have hqm_pos : (0 : ℝ) < (srcfDen a b m : ℝ) := Int.cast_pos.mpr (srcfDen_pos hbase m)
      have hqm1_pos : (0 : ℝ) < (srcfDen a b (m + 1) : ℝ) :=
        Int.cast_pos.mpr (srcfDen_pos hbase (m + 1))
      have hbm_pos : (0 : ℝ) < (b m : ℝ) := by exact_mod_cast hbase.one_le m
      let r : ℝ := (srcfDen a b (m + 1) : ℝ) / ((b m : ℝ) * (srcfDen a b m : ℝ))
      refine ⟨min K r, lt_min hK0 (div_pos hqm1_pos (mul_pos hbm_pos hqm_pos)),
        (min_le_left _ _).trans hKκ, fun k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact (min_le_left _ _).trans (hKm k hlt)
      · exact min_le_right _ _
  obtain ⟨K, hK0, hKκ, hKlt⟩ := hmin N
  have hstep_K : ∀ k : ℕ, K * (b k : ℝ) * (srcfDen a b k : ℝ) ≤ (srcfDen a b (k + 1) : ℝ) := by
    intro k
    by_cases hk : k < N
    · have hqk_pos : (0 : ℝ) < (srcfDen a b k : ℝ) := Int.cast_pos.mpr (srcfDen_pos hbase k)
      have hbk_pos : (0 : ℝ) < (b k : ℝ) := by exact_mod_cast hbase.one_le k
      linarith [(le_div_iff₀ (mul_pos hbk_pos hqk_pos)).mp (hKlt k hk)]
    · have hqk_nn : (0 : ℝ) ≤ (srcfDen a b k : ℝ) := (Int.cast_pos.mpr (srcfDen_pos hbase k)).le
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKκ (Nat.cast_nonneg _)) hqk_nn).trans
        (hN k (not_lt.mp hk)).2.2.2.1
  have hlow : ∀ n : ℕ, K ^ n * (∏ k ∈ Finset.range n, (b k : ℝ)) ≤ (srcfDen a b n : ℝ) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Finset.prod_range_succ, mul_assoc]
      calc K * (K ^ n * ((∏ x ∈ Finset.range n, (b x : ℝ)) * (b n : ℝ)))
          = K * (b n : ℝ) * (K ^ n * ∏ x ∈ Finset.range n, (b x : ℝ)) := by ring
        _ ≤ K * (b n : ℝ) * (srcfDen a b n : ℝ) :=
            mul_le_mul_of_nonneg_left ih (mul_nonneg hK0.le (Nat.cast_nonneg _))
        _ ≤ (srcfDen a b (n + 1) : ℝ) := hstep_K n
  have hupp : ∀ n : ℕ,
      (srcfDen a b n : ℝ) ≤ (Nat.fib (n + 1) : ℝ) * ∏ k ∈ Finset.range n, (b k : ℝ) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | k
      · simp
      · simp
      · have ih1 := ih (k + 1) (by omega)
        have ih0 := ih k (by omega)
        have hrec := srcfDen_add_two a b k
        have ha_le : a (k + 1) * srcfDen a b k ≤ srcfDen a b k := by
          rcases hbase.pm (k + 1) with ha1 | ha1 <;> nlinarith [one_le_srcfDen hbase k]
        have hq_leR : (srcfDen a b (k + 2) : ℝ) ≤
            (b (k + 1) : ℝ) * (srcfDen a b (k + 1) : ℝ) + (srcfDen a b k : ℝ) := by
          exact_mod_cast (by linarith : srcfDen a b (k + 2) ≤
            (b (k + 1) : ℤ) * srcfDen a b (k + 1) + srcfDen a b k)
        have hprod_ge : ∏ j ∈ Finset.range k, (b j : ℝ) ≤
            ∏ j ∈ Finset.range (k + 2), (b j : ℝ) := by
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          have hP_nn : 0 ≤ ∏ j ∈ Finset.range k, (b j : ℝ) :=
            Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
          have hbk : (1 : ℝ) ≤ (b k : ℝ) := by exact_mod_cast hbase.one_le k
          have hbk1 : (1 : ℝ) ≤ (b (k + 1) : ℝ) := by exact_mod_cast hbase.one_le (k + 1)
          exact (le_mul_of_one_le_right hP_nn hbk).trans
            (le_mul_of_one_le_right (mul_nonneg hP_nn (by linarith)) hbk1)
        have hprod_eq : (b (k + 1) : ℝ) * ∏ j ∈ Finset.range (k + 1), (b j : ℝ) =
            ∏ j ∈ Finset.range (k + 2), (b j : ℝ) := by
          rw [Finset.prod_range_succ (fun j ↦ (b j : ℝ)) (k + 1), mul_comm]
        have hfib : (Nat.fib (k + 2 + 1) : ℝ) =
            (Nat.fib (k + 1 + 1) : ℝ) + (Nat.fib (k + 1) : ℝ) := by
          rw [show k + 2 + 1 = (k + 1) + 2 by omega, Nat.fib_add_two]; push_cast; ring
        calc (srcfDen a b (k + 2) : ℝ)
            ≤ (b (k + 1) : ℝ) * (srcfDen a b (k + 1) : ℝ) + (srcfDen a b k : ℝ) := hq_leR
          _ ≤ (b (k + 1) : ℝ) * ((Nat.fib (k + 1 + 1) : ℝ) *
                ∏ j ∈ Finset.range (k + 1), (b j : ℝ)) +
              (Nat.fib (k + 1) : ℝ) * ∏ j ∈ Finset.range k, (b j : ℝ) := by gcongr
          _ = (Nat.fib (k + 1 + 1) : ℝ) * ∏ j ∈ Finset.range (k + 2), (b j : ℝ) +
              (Nat.fib (k + 1) : ℝ) * ∏ j ∈ Finset.range k, (b j : ℝ) := by
              rw [← hprod_eq]; ring
          _ ≤ (Nat.fib (k + 1 + 1) : ℝ) * ∏ j ∈ Finset.range (k + 2), (b j : ℝ) +
              (Nat.fib (k + 1) : ℝ) * ∏ j ∈ Finset.range (k + 2), (b j : ℝ) := by gcongr
          _ = (Nat.fib (k + 2 + 1) : ℝ) * ∏ j ∈ Finset.range (k + 2), (b j : ℝ) := by
              rw [hfib]; ring
  exact ⟨K, hK0, fun n ↦ ⟨hlow n, hupp n⟩⟩

private lemma ennreal_limsup_const_mul {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (v : ℕ → ℝ≥0∞) :
    limsup (fun n : ℕ ↦ a * v n) atTop = a * limsup v atTop := by
  apply le_antisymm
  · by_cases hv : limsup v atTop = ⊤
    · rw [hv, ENNReal.mul_top ha0]; exact le_top
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    have hlt : limsup v atTop < c / a := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl ha0) (Or.inl hat), mul_comm]; exact hc
    refine limsup_le_of_le (by isBoundedDefault)
      ((eventually_lt_of_limsup_lt hlt).mono fun n hn ↦ ?_)
    have hle := mul_le_mul_right hn.le a
    rwa [mul_comm a (c / a), ENNReal.div_mul_cancel ha0 hat] at hle
  · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    have hlt : c / a < limsup v atTop := by
      rw [ENNReal.div_lt_iff (Or.inl ha0) (Or.inl hat), mul_comm]; exact hc
    refine le_limsup_of_frequently_le
      ((frequently_lt_of_lt_limsup (by isBoundedDefault) hlt).mono fun n hn ↦ ?_)
    have hle := mul_le_mul_right hn.le a
    rwa [mul_comm a (c / a), ENNReal.div_mul_cancel ha0 hat] at hle

private lemma ennreal_eq_of_sand {u v : ℕ → ℝ≥0∞}
    (hsand : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ENNReal.ofReal (1 - ε) * limsup v atTop ≤ limsup u atTop ∧
      limsup u atTop ≤ ENNReal.ofReal (1 + ε) * limsup v atTop) :
    limsup u atTop = limsup v atTop := by
  by_cases hv : limsup v atTop = ⊤
  · obtain ⟨h1, _⟩ := hsand (1 / 2) (by norm_num) (by norm_num)
    have hne0 : ENNReal.ofReal (1 - (1 / 2 : ℝ)) ≠ 0 := by norm_num
    rw [hv, ENNReal.mul_top hne0] at h1
    rw [hv]; exact top_unique h1
  · obtain ⟨_, h2⟩ := hsand (1 / 2) (by norm_num) (by norm_num)
    have hu : limsup u atTop ≠ ⊤ := fun hu_top ↦ by
      rw [hu_top, top_le_iff] at h2
      exact absurd (ENNReal.mul_eq_top.mp h2) (by simp [hv])
    have hR : (limsup u atTop).toReal = (limsup v atTop).toReal := by
      have hdiff : ∀ δ : ℝ, 0 < δ →
          (limsup u atTop).toReal < (limsup v atTop).toReal + δ ∧
          (limsup v atTop).toReal < (limsup u atTop).toReal + δ := fun δ hδ ↦ by
        set V : ℝ := max 1 (limsup v atTop).toReal
        have hV : 0 < V := lt_max_of_lt_left zero_lt_one
        set ε : ℝ := min (1 / 2 : ℝ) (δ / (2 * V))
        have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ (by positivity))
        have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
        obtain ⟨hlo, hhi⟩ := hsand ε hε0 hε1
        have hmul_ne : ENNReal.ofReal (1 - ε) * limsup v atTop ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv
        have hmul_ne' : ENNReal.ofReal (1 + ε) * limsup v atTop ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv
        have hloR := (ENNReal.toReal_le_toReal hmul_ne hu).mpr hlo
        have hhiR := (ENNReal.toReal_le_toReal hu hmul_ne').mpr hhi
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hloR hhiR
        have hε_mul : ε * (limsup v atTop).toReal ≤ δ / 2 := calc
          ε * (limsup v atTop).toReal ≤ (δ / (2 * V)) * V :=
            mul_le_mul (min_le_right _ _) (le_max_right _ _) ENNReal.toReal_nonneg (by positivity)
          _ = δ / 2 := by field_simp [hV.ne']
        exact ⟨by linarith, by linarith⟩
      exact le_antisymm
        (le_of_forall_pos_lt_add fun δ hδ ↦ (hdiff δ hδ).1)
        (le_of_forall_pos_lt_add fun δ hδ ↦ (hdiff δ hδ).2)
    rw [← ENNReal.ofReal_toReal hu, ← ENNReal.ofReal_toReal hv, hR]

/-- Product-logarithmic irrationality exponent formula for an infinite SRCF satisfying one of
`(A)`–`(D)` under the growth condition `n / log (b 0 * ... * b (n - 1)) → 0`. -/
theorem irrationalityExponent_srcfVal_eq_prod_of_cor1 (b₀ : ℤ) {a : ℕ → ℤ} {b : ℕ → ℕ}
    (hsrcf : IsSRCF a b) (hhyp : IsTh1Hyp a b)
    (hlim : Tendsto (fun n : ℕ ↦
      (n : ℝ) / Real.log (∏ k ∈ Finset.range n, (b k : ℝ))) atTop (𝓝 0)) :
    TauCeti.irrationalityExponent (srcfVal b₀ a b) =
      2 + limsup (fun n : ℕ ↦
        ENNReal.ofReal (Real.log (b n : ℝ) /
          Real.log (∏ k ∈ Finset.range n, (b k : ℝ)))) atTop := by
  by_cases h1 : ∀ k : ℕ, b k = 1
  · have htwo := irrationalityExponent_srcfVal_eq_two_of_bdd b₀ hsrcf hhyp ⟨1, fun n ↦ (h1 n).le⟩
    have hzero : (fun n : ℕ ↦ ENNReal.ofReal (Real.log (b n : ℝ) /
        Real.log (∏ k ∈ Finset.range n, (b k : ℝ)))) = fun _ ↦ 0 := by
      funext n; simp [h1 n, Real.log_one]
    rw [htwo, hzero, tendsto_const_nhds.limsup_eq, add_zero]
  · push Not at h1
    obtain ⟨k₀, hk₀⟩ := h1
    have hk₀2 : 2 ≤ b k₀ := by have := hsrcf.base.one_le k₀; omega
    let P : ℕ → ℝ := fun n ↦ ∏ k ∈ Finset.range n, (b k : ℝ)
    have hP_ge2 : ∀ n : ℕ, k₀ + 1 ≤ n → 2 ≤ P n := fun n hn ↦ by
      have hsingle : (b k₀ : ℝ) ≤ P n := by
        dsimp only [P]
        exact_mod_cast Finset.single_le_prod (fun k _ ↦ hsrcf.base.one_le k)
          (Finset.mem_range.mpr (by omega))
      exact (by exact_mod_cast hk₀2 : (2 : ℝ) ≤ (b k₀ : ℝ)).trans hsingle
    obtain ⟨K, hK0, hEncad⟩ := srcfDen_between_pow_prod_and_fib hsrcf hhyp
    have hratio_tend : Tendsto (fun n : ℕ ↦ Real.log (srcfDen a b n : ℝ) / Real.log (P n))
        atTop (𝓝 1) := by
      have hlo_tend : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) / Real.log (P n)) * Real.log K)
          atTop (𝓝 (1 + 0 * Real.log K)) :=
        tendsto_const_nhds.add (hlim.mul_const (Real.log K))
      have hhi_tend : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) / Real.log (P n)) * Real.log 2)
          atTop (𝓝 (1 + 0 * Real.log 2)) :=
        tendsto_const_nhds.add (hlim.mul_const (Real.log 2))
      rw [zero_mul, add_zero] at hlo_tend hhi_tend
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend ?_ ?_
      · filter_upwards [eventually_ge_atTop (k₀ + 1)] with n hn
        have hP2 : 2 ≤ P n := hP_ge2 n hn
        have hlP : 0 < Real.log (P n) := Real.log_pos (by linarith)
        have hlog_low : Real.log (P n) + (n : ℝ) * Real.log K ≤ Real.log (srcfDen a b n : ℝ) := by
          have h := Real.log_le_log (by positivity) (hEncad n).1
          rw [Real.log_mul (by positivity) (by linarith), Real.log_pow] at h; linarith
        rw [← div_self hlP.ne', div_mul_eq_mul_div, ← add_div]
        exact div_le_div_of_nonneg_right hlog_low hlP.le
      · filter_upwards [eventually_ge_atTop (k₀ + 1)] with n hn
        have hP2 : 2 ≤ P n := hP_ge2 n hn
        have hlP : 0 < Real.log (P n) := Real.log_pos (by linarith)
        have hqn_pos : (0 : ℝ) < (srcfDen a b n : ℝ) :=
          Int.cast_pos.mpr (srcfDen_pos hsrcf.base n)
        have hfib2 : (Nat.fib (n + 1) : ℝ) ≤ (2 : ℝ) ^ n := by
          exact_mod_cast fib_succ_le_two_pow n
        have hupp : (srcfDen a b n : ℝ) ≤ (2 : ℝ) ^ n * P n :=
          (hEncad n).2.trans (mul_le_mul_of_nonneg_right hfib2 (by linarith))
        have hlog_upp : Real.log (srcfDen a b n : ℝ) ≤ Real.log (P n) + (n : ℝ) * Real.log 2 := by
          have h := Real.log_le_log hqn_pos hupp
          rw [Real.log_mul (by positivity) (by linarith), Real.log_pow] at h; linarith
        rw [← div_self hlP.ne', div_mul_eq_mul_div, ← add_div]
        exact div_le_div_of_nonneg_right hlog_upp hlP.le
    have hinv_tend : Tendsto (fun n : ℕ ↦ Real.log (P n) / Real.log (srcfDen a b n : ℝ))
        atTop (𝓝 1) := by
      have h := hratio_tend.inv₀ one_ne_zero
      rw [inv_one] at h; exact h.congr fun n ↦ inv_div _ _
    have htend_q := tendsto_srcfDen_real_atTop hsrcf.base
    let u : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal
      (Real.log (b n : ℝ) / Real.log (srcfDen a b n : ℝ))
    let v : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Real.log (b n : ℝ) / Real.log (P n))
    have huv_eq : limsup u atTop = limsup v atTop := by
      refine ennreal_eq_of_sand fun ε hε0 hε1 ↦ ?_
      have hev_band : ∀ᶠ n in atTop,
          ENNReal.ofReal (1 - ε) * v n ≤ u n ∧ u n ≤ ENNReal.ofReal (1 + ε) * v n := by
        filter_upwards [hinv_tend.eventually (Metric.ball_mem_nhds 1 hε0),
          eventually_ge_atTop (k₀ + 1), htend_q.eventually_ge_atTop 2] with n hdist hn hqn2
        have hP2 : 2 ≤ P n := hP_ge2 n hn
        have hlP : 0 < Real.log (P n) := Real.log_pos (by linarith)
        have hlq : 0 < Real.log (srcfDen a b n : ℝ) := Real.log_pos (by linarith)
        have hlb : 0 ≤ Real.log (b n : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hsrcf.base.one_le n)
        have habs := abs_lt.mp (by simpa [Real.dist_eq] using hdist)
        have hmul_eq : Real.log (b n : ℝ) / Real.log (srcfDen a b n : ℝ) =
            (Real.log (P n) / Real.log (srcfDen a b n : ℝ)) *
              (Real.log (b n : ℝ) / Real.log (P n)) := by field_simp [hlP.ne', hlq.ne']
        have hlow := ENNReal.ofReal_le_ofReal
          (show (1 - ε) * (Real.log (b n : ℝ) / Real.log (P n)) ≤
              Real.log (b n : ℝ) / Real.log (srcfDen a b n : ℝ) by
            rw [hmul_eq]; exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hlb hlP.le))
        have hupp := ENNReal.ofReal_le_ofReal
          (show Real.log (b n : ℝ) / Real.log (srcfDen a b n : ℝ) ≤
              (1 + ε) * (Real.log (b n : ℝ) / Real.log (P n)) by
            rw [hmul_eq]; exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hlb hlP.le))
        rw [ENNReal.ofReal_mul (by linarith)] at hlow hupp
        exact ⟨hlow, hupp⟩
      have hne0_lo : ENNReal.ofReal (1 - ε) ≠ 0 := by
        simpa [ENNReal.ofReal_eq_zero] using show 0 < 1 - ε by linarith
      have hne0_hi : ENNReal.ofReal (1 + ε) ≠ 0 := by
        simpa [ENNReal.ofReal_eq_zero] using show 0 < 1 + ε by linarith
      exact ⟨(ennreal_limsup_const_mul hne0_lo ENNReal.ofReal_ne_top v).symm.trans_le
          (limsup_le_limsup (hev_band.mono fun _ h ↦ h.1)),
        (limsup_le_limsup (hev_band.mono fun _ h ↦ h.2)).trans_eq
          (ennreal_limsup_const_mul hne0_hi ENNReal.ofReal_ne_top v)⟩
    rw [(irrationalityExponent_srcfVal_eq_of_th1 b₀ hsrcf hhyp).2]
    change 2 + limsup u atTop = 2 + limsup v atTop
    rw [huv_eq]

end Papers.arxiv_2202_10738
