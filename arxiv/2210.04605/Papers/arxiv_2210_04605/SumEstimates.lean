module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehdi Hassani, Mohammadreza Esfandiari, "On
   the geometric mean of the values of positive multiplicative arithmetical functions",
   arXiv:2210.04605, https://arxiv.org/abs/2210.04605, DOI: https://doi.org/10.46298/cm.10133.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.OmegaAsymptotic
public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import PaperLib.NumberTheory.EulerProduct.MertensFirst
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2210_04605.Defs

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Asymptotic Summatory Estimates and Theorem 1.3 (`arXiv:2210.04605`)

Asymptotic expansions for the auxiliary sums $S_1(n)$, $S_2(n)$, and $S_3(n)$ (Section 2) and the
full asymptotic formula for $\sum_{p \le n} \lfloor n / p \rfloor \log Q(p)$ (Theorem 1.3).

## Main declarations

* `Papers.arxiv_2210_04605.sumS1_asymptotic_expansion`: Saffari's asymptotic expansion for
  $S_1(n)$ (`\eqref{S1(n)-expan}`).
* `Papers.arxiv_2210_04605.avg_omega_asymptotic_expansion`: Saffari's asymptotic expansion for
  $\frac{1}{n} \sum_{k \le n} \omega(k)$ (`\eqref{Ro-approx-Diac}`).
* `Papers.arxiv_2210_04605.saffariCoeff_one_eq`: $a_1 = \gamma - 1$ (`\eqref{aj}`).
* `Papers.arxiv_2210_04605.sumS2_sub_asymptotic`: sharp $O(\sqrt{n} \log n)$ asymptotic for
  $S_2(n)$.
* `Papers.arxiv_2210_04605.prop_S2_expansion`: Proposition 2.1.
* `Papers.arxiv_2210_04605.summable_constCQ`: absolute convergence of the series defining
  $C_Q$ (`\eqref{CQ}`).
* `Papers.arxiv_2210_04605.prop_S3_expansion`: Proposition 2.2.
* `Papers.arxiv_2210_04605.theorem_sum_Q`: Theorem 1.3 (, `\eqref{eta-0}`).

## Source correspondence

* `CiM-728-Hassani_Esfandiari.tex`:
  * Section 1 (`sum-Q-thm`, `eta-0`, `CQ`, lines 112–126): `summable_constCQ`, `theorem_sum_Q`.
  * Section 2 (`Ro-approx-Diac`, `aj`, `S1(n)-expan`, lines 153–164):
    `avg_omega_asymptotic_expansion`, `saffariCoeff_one_eq`, `sumS1_asymptotic_expansion`.
  * Section 2 (`S2(n)-expan-prop`, lines 167–171, 181–303): `sumS2_sub_asymptotic`,
    `prop_S2_expansion`.
  * Section 2 (`S3(n)-expan-prop`, lines 173–177, 306–340): `prop_S3_expansion`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Finset
open scoped ArithmeticFunction ArithmeticFunction.omega Topology

namespace Papers.arxiv_2210_04605

/-! ### Elementary analytic helpers -/

private lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x := by
  have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  exact Real.lt_log_iff_exp_lt (by linarith) |>.mpr (hexp.trans_le hx)

private lemma abs_log_one_add_le_two_mul {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hu
  have hpos : 0 < 1 + u := by linarith
  have h12 : 1 / 2 ≤ 1 + u := by linarith
  have hup : Real.log (1 + u) ≤ 2 * |u| := by
    have h := Real.log_le_sub_one_of_pos hpos
    linarith [le_abs_self u, abs_nonneg u]
  have hdn : -(2 * |u|) ≤ Real.log (1 + u) := by
    have hinv : Real.log ((1 + u)⁻¹) ≤ (1 + u)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hinv
    have hfrac : (1 + u)⁻¹ - 1 = (-u) / (1 + u) := by
      have : 1 + u ≠ 0 := hpos.ne'
      field_simp
      ring
    have hle : (-u) / (1 + u) ≤ 2 * |u| := by
      calc (-u) / (1 + u) ≤ |u| / (1 + u) :=
            div_le_div_of_nonneg_right (neg_le_abs u) hpos.le
        _ ≤ |u| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg u) (by norm_num) h12
        _ = 2 * |u| := by ring
    linarith
  exact abs_le.mpr ⟨hdn, hup⟩

private lemma exists_prime_log_div_bound (Q : ℝ → ℝ) (d α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ)
    (hQpos : ∀ p : ℕ, p.Prime → 0 < Q (p : ℝ))
    (hE : (fun x : ℝ ↦ Q x - α * x ^ d) =O[atTop] (fun x : ℝ ↦ x ^ (d - δ))) :
    ∃ C > 0, ∀ p : ℕ, p.Prime →
      |Real.log (Q (p : ℝ) / (α * (p : ℝ) ^ d))| ≤ C * (p : ℝ) ^ (-δ) := by
  obtain ⟨C₀, hCE⟩ := isBigO_iff.mp hE
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hCE
  set C₁ : ℝ := max C₀ 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right _ _
  have hlim : Tendsto (fun p : ℕ ↦ (C₁ / α) * (p : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
    simpa using hpow.const_mul (C₁ / α)
  obtain ⟨P₀, hP₀⟩ :=
    eventually_atTop.mp (hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge X₀
  set P : ℕ := max (max P₀ N₀) 2
  have hP_ge_P₀ : P₀ ≤ P := le_trans (le_max_left _ _) (le_max_left _ _)
  have hP_ge_N₀ : N₀ ≤ P := le_trans (le_max_right _ _) (le_max_left _ _)
  set F : ℝ := ∑ p ∈ (Finset.range P).filter Nat.Prime,
    (Q (p : ℝ) / (α * (p : ℝ) ^ d) + (α * (p : ℝ) ^ d) / Q (p : ℝ)) * (p : ℝ) ^ δ
  have hF_nn : 0 ≤ F := Finset.sum_nonneg fun q hq ↦ by
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqp.pos
    have hQp : 0 < Q (q : ℝ) := hQpos q hqp
    have hqd : 0 < α * (q : ℝ) ^ d := mul_pos hα (Real.rpow_pos_of_pos hq_pos d)
    positivity
  refine ⟨1 + max (2 * C₁ / α) F, by positivity, fun p hp ↦ ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpd_pos : 0 < (p : ℝ) ^ d := Real.rpow_pos_of_pos hp_pos d
  by_cases hpP : P ≤ p
  · have hp_ge_X₀ : X₀ ≤ (p : ℝ) := hN₀.trans (Nat.cast_le.mpr (hP_ge_N₀.trans hpP))
    have hbound := hX₀ (p : ℝ) hp_ge_X₀
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hp_pos (d - δ))] at hbound
    have hbound' : |Q (p : ℝ) - α * (p : ℝ) ^ d| ≤ C₁ * (p : ℝ) ^ (d - δ) :=
      hbound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    set u : ℝ := (Q (p : ℝ) - α * (p : ℝ) ^ d) / (α * (p : ℝ) ^ d)
    have h1u : 1 + u = Q (p : ℝ) / (α * (p : ℝ) ^ d) := by
      have hden : α * (p : ℝ) ^ d ≠ 0 := (mul_pos hα hpd_pos).ne'
      dsimp [u]
      field_simp
      ring
    have hu_le : |u| ≤ (C₁ / α) * (p : ℝ) ^ (-δ) := by
      dsimp [u]
      rw [abs_div, abs_of_pos (mul_pos hα hpd_pos)]
      calc |Q (p : ℝ) - α * (p : ℝ) ^ d| / (α * (p : ℝ) ^ d)
          ≤ (C₁ * (p : ℝ) ^ (d - δ)) / (α * (p : ℝ) ^ d) :=
            div_le_div_of_nonneg_right hbound' (mul_pos hα hpd_pos).le
        _ = (C₁ / α) * ((p : ℝ) ^ (d - δ) / (p : ℝ) ^ d) := by ring
        _ = (C₁ / α) * (p : ℝ) ^ (-δ) := by
            rw [← Real.rpow_sub hp_pos, show d - δ - d = -δ by ring]
    have hu_half : |u| ≤ 1 / 2 := by
      have hsmall := hP₀ p (hP_ge_P₀.trans hpP)
      exact hu_le.trans hsmall
    rw [← h1u]
    calc |Real.log (1 + u)| ≤ 2 * |u| := abs_log_one_add_le_two_mul hu_half
      _ ≤ 2 * ((C₁ / α) * (p : ℝ) ^ (-δ)) := mul_le_mul_of_nonneg_left hu_le (by norm_num)
      _ = (2 * C₁ / α) * (p : ℝ) ^ (-δ) := by ring
      _ ≤ (1 + max (2 * C₁ / α) F) * (p : ℝ) ^ (-δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith [le_max_left (2 * C₁ / α) F]
  · have hp_lt : p < P := Nat.lt_of_not_ge hpP
    have hmem : p ∈ (Finset.range P).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, hp⟩
    set x : ℝ := Q (p : ℝ) / (α * (p : ℝ) ^ d)
    have hx_pos : 0 < x := div_pos (hQpos p hp) (mul_pos hα hpd_pos)
    have hx_inv : x⁻¹ = (α * (p : ℝ) ^ d) / Q (p : ℝ) := inv_div _ _
    have hlog_ub : Real.log x ≤ x + x⁻¹ := by
      linarith [Real.log_le_sub_one_of_pos hx_pos, inv_pos.mpr hx_pos]
    have hlog_lb : -(x + x⁻¹) ≤ Real.log x := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
      rw [Real.log_inv] at hinv
      linarith
    have hlog_abs : |Real.log x| ≤ x + (α * (p : ℝ) ^ d) / Q (p : ℝ) :=
      hx_inv ▸ abs_le.mpr ⟨hlog_lb, hlog_ub⟩
    have hle_F : (x + (α * (p : ℝ) ^ d) / Q (p : ℝ)) * (p : ℝ) ^ δ ≤ F :=
      Finset.single_le_sum
        (f := fun q : ℕ ↦ (Q (q : ℝ) / (α * (q : ℝ) ^ d) +
          (α * (q : ℝ) ^ d) / Q (q : ℝ)) * (q : ℝ) ^ δ)
        (fun q hq ↦ by
          have hqp : q.Prime := (Finset.mem_filter.mp hq).2
          have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqp.pos
          have hQp : 0 < Q (q : ℝ) := hQpos q hqp
          have hqd : 0 < α * (q : ℝ) ^ d := mul_pos hα (Real.rpow_pos_of_pos hq_pos d)
          positivity)
        hmem
    have hpow_mul : (p : ℝ) ^ δ * (p : ℝ) ^ (-δ) = 1 := by
      rw [← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero]
    calc |Real.log (Q (p : ℝ) / (α * (p : ℝ) ^ d))|
        ≤ x + (α * (p : ℝ) ^ d) / Q (p : ℝ) := hlog_abs
      _ = ((x + (α * (p : ℝ) ^ d) / Q (p : ℝ)) * (p : ℝ) ^ δ) * (p : ℝ) ^ (-δ) := by
          rw [mul_assoc, hpow_mul, mul_one]
      _ ≤ F * (p : ℝ) ^ (-δ) := mul_le_mul_of_nonneg_right hle_F (by positivity)
      _ ≤ (1 + max (2 * C₁ / α) F) * (p : ℝ) ^ (-δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith [le_max_right (2 * C₁ / α) F]

private lemma tsum_tail_rpow_neg_one_sub_le {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) :
    (∑' k : ℕ, ((k + (n + 1) : ℕ) : ℝ) ^ (-(1 + δ))) ≤ (n : ℝ) ^ (-δ) / δ := by
  have hs_all : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(1 + δ))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hs_shift : Summable (fun k : ℕ ↦ ((k + (n + 1) : ℕ) : ℝ) ^ (-(1 + δ))) :=
    (summable_nat_add_iff (n + 1)).mpr hs_all
  refine le_of_tendsto hs_shift.hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
  have hsum_eq :
      (∑ k ∈ Finset.range N, ((k + (n + 1) : ℕ) : ℝ) ^ (-(1 + δ))) =
        ∑ k ∈ Finset.Ico n (n + N), ((k + 1 : ℕ) : ℝ) ^ (-(1 + δ)) := by
    refine Finset.sum_bij (fun k _ ↦ k + n) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Ico]
      omega
    · intro k₁ _ k₂ _ h
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact ⟨j - n, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      have hidx : k + (n + 1) = k + n + 1 := by omega
      rw [hidx]
  have hanti : AntitoneOn (fun t : ℝ ↦ t ^ (-(1 + δ))) (Set.Icc (n : ℝ) ((n + N : ℕ) : ℝ)) := by
    intro a ha b hb hab
    have ha_pos : 0 < a := (Nat.cast_pos.mpr hn).trans_le ha.1
    exact Real.rpow_le_rpow_of_nonpos ha_pos hab (by linarith)
  have hint_le := hanti.sum_le_integral_Ico (by omega : n ≤ n + N)
  have h0_notin : (0 : ℝ) ∉ Set.uIcc (n : ℝ) ((n + N : ℕ) : ℝ) := by
    rw [Set.uIcc_of_le (by exact_mod_cast (by omega : n ≤ n + N))]
    intro h0
    linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn, h0.1]
  have hint_val :
      (∫ t in (n : ℝ)..((n + N : ℕ) : ℝ), t ^ (-(1 + δ))) =
        (((n + N : ℕ) : ℝ) ^ (-δ) - (n : ℝ) ^ (-δ)) / (-δ) := by
    simpa [show -(1 + δ) + 1 = -δ by ring] using
      integral_rpow (r := -(1 + δ)) (a := (n : ℝ)) (b := ((n + N : ℕ) : ℝ))
        (Or.inr ⟨by linarith, h0_notin⟩)
  have hfrac : (((n + N : ℕ) : ℝ) ^ (-δ) - (n : ℝ) ^ (-δ)) / (-δ) ≤ (n : ℝ) ^ (-δ) / δ := by
    have hneg : (((n + N : ℕ) : ℝ) ^ (-δ) - (n : ℝ) ^ (-δ)) / (-δ) =
        ((n : ℝ) ^ (-δ) - ((n + N : ℕ) : ℝ) ^ (-δ)) / δ := by ring
    rw [hneg]
    have hnN_nn : 0 ≤ ((n + N : ℕ) : ℝ) ^ (-δ) := by positivity
    exact div_le_div_of_nonneg_right (by linarith) hδ.le
  rw [hsum_eq]
  exact hint_le.trans (hint_val ▸ hfrac)

private lemma sum_primesLE_rpow_neg_le_of_lt_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ p ∈ Nat.primesLE n, (p : ℝ) ^ (-δ)) ≤ (1 / (1 - δ)) * (n : ℝ) ^ (1 - δ) + 1 := by
  have hsub : Nat.primesLE n ⊆ Finset.Icc 1 n := fun p hp ↦ by
    rw [Finset.mem_Icc]
    exact ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩
  have hle_Icc : (∑ p ∈ Nat.primesLE n, (p : ℝ) ^ (-δ)) ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-δ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hsplit : (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-δ)) =
      1 + ∑ k ∈ Finset.Ico 1 n, ((k + 1 : ℕ) : ℝ) ^ (-δ) := by
    have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
    congr 1
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_Ico]
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [show k - 1 + 1 = k by omega]
  have hanti : AntitoneOn (fun t : ℝ ↦ t ^ (-δ)) (Set.Icc ((1 : ℕ) : ℝ) (n : ℝ)) := by
    intro a ha b hb hab
    rw [Nat.cast_one] at ha
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ha.1) hab (by linarith)
  have hint_le := hanti.sum_le_integral_Ico hn
  have h0_notin : (0 : ℝ) ∉ Set.uIcc ((1 : ℕ) : ℝ) (n : ℝ) := by
    rw [Nat.cast_one, Set.uIcc_of_le (by exact_mod_cast hn)]
    intro h0
    linarith [h0.1]
  have hint_val :
      (∫ t in ((1 : ℕ) : ℝ)..(n : ℝ), t ^ (-δ)) = ((n : ℝ) ^ (1 - δ) - 1) / (1 - δ) := by
    simpa [Nat.cast_one, Real.one_rpow, show -δ + 1 = 1 - δ by ring] using
      integral_rpow (r := -δ) (a := ((1 : ℕ) : ℝ)) (b := (n : ℝ))
        (Or.inr ⟨by linarith, h0_notin⟩)
  have h1d : 0 < 1 - δ := sub_pos.mpr hδ1
  have hfinal : 1 + ((n : ℝ) ^ (1 - δ) - 1) / (1 - δ) ≤ (1 / (1 - δ)) * (n : ℝ) ^ (1 - δ) + 1 := by
    have hpos : 0 ≤ 1 / (1 - δ) := by positivity
    linarith [show ((n : ℝ) ^ (1 - δ) - 1) / (1 - δ) =
        (1 / (1 - δ)) * (n : ℝ) ^ (1 - δ) - 1 / (1 - δ) by ring]
  refine hle_Icc.trans ?_
  rw [hsplit]
  exact (add_le_add le_rfl (hint_le.trans hint_val.le)).trans hfinal

private lemma sqrt_mul_log_isLittleO_div_log_pow (r : ℕ) :
    (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) := by
  have hlog_o : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (r + 2)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2)) := by
    have h := (isLittleO_log_rpow_rpow_atTop ((r + 2 : ℕ) : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.rpow_natCast] using h
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [isLittleO_iff.mp hlog_o hc, eventually_ge_atTop 3] with n hn h3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le (by exact_mod_cast h3)
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog1
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog_pos.le _),
    abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hsqrt_pos.le hlog_pos.le),
    abs_of_nonneg (div_nonneg hn_pos.le (pow_nonneg hlog_pos.le _))]
  have hmul : (Real.log (n : ℝ)) ^ (r + 2) * (Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) ≤
      (c * (n : ℝ) ^ ((1 : ℝ) / 2)) * (Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) :=
    mul_le_mul_of_nonneg_right hn (div_nonneg hsqrt_pos.le (pow_nonneg hlog_pos.le _))
  have hlhs : (Real.log (n : ℝ)) ^ (r + 2) * (Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) =
      Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
    have hlog_pow : (Real.log (n : ℝ)) ^ (r + 1) ≠ 0 := (pow_pos hlog_pos _).ne'
    rw [show r + 2 = (r + 1) + 1 by omega, pow_succ]
    field_simp
  have hrhs : (c * (n : ℝ) ^ ((1 : ℝ) / 2)) * (Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) =
      c * ((n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc (c * Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1))
        = c * ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) / (Real.log (n : ℝ)) ^ (r + 1)) := by ring
      _ = c * ((n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) := by rw [hsq]
  linarith

private lemma s3_error_isBigO_div_log_pow (δ : ℝ) (hδ : 0 < δ) (r : ℕ) :
    (fun n : ℕ ↦
      (n : ℝ) ^ (1 - δ) + 1 + (Nat.floor (δ⁻¹) : ℝ) * Real.log (Real.log (n : ℝ))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) := by
  have ho1 : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (r + 1)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ δ) := by
    have h := (isLittleO_log_rpow_rpow_atTop ((r + 1 : ℕ) : ℝ) hδ).comp_tendsto
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.rpow_natCast] using h
  have ho2 : (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (r + 2)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    have h := (isLittleO_log_rpow_rpow_atTop ((r + 2 : ℕ) : ℝ) zero_lt_one).comp_tendsto
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.rpow_natCast, Real.rpow_one] using h
  refine IsBigO.of_bound (2 + (Nat.floor (δ⁻¹) : ℝ)) ?_
  filter_upwards [isLittleO_iff.mp ho1 zero_lt_one, isLittleO_iff.mp ho2 zero_lt_one,
    eventually_ge_atTop 3] with n hn1 hn2 h3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le (by exact_mod_cast h3)
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog1
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog_pos.le _),
    abs_of_nonneg (Real.rpow_nonneg hn_pos.le _), one_mul] at hn1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog_pos.le _),
    abs_of_nonneg hn_pos.le, one_mul] at hn2
  have hterm1 : (n : ℝ) ^ (1 - δ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1) := by
    rw [le_div_iff₀ (pow_pos hlog_pos _)]
    calc (n : ℝ) ^ (1 - δ) * (Real.log (n : ℝ)) ^ (r + 1)
        ≤ (n : ℝ) ^ (1 - δ) * (n : ℝ) ^ δ :=
          mul_le_mul_of_nonneg_left hn1 (by positivity)
      _ = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
  have hterm2 : (1 : ℝ) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1) := by
    rw [le_div_iff₀ (pow_pos hlog_pos _), one_mul]
    calc (Real.log (n : ℝ)) ^ (r + 1) ≤ (Real.log (n : ℝ)) ^ (r + 1) * Real.log (n : ℝ) :=
          le_mul_of_one_le_right (pow_nonneg hlog_pos.le _) hlog1.le
      _ = (Real.log (n : ℝ)) ^ (r + 2) := (pow_succ _ _).symm
      _ ≤ (n : ℝ) := hn2
  have hterm3 : Real.log (Real.log (n : ℝ)) ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1) := by
    rw [le_div_iff₀ (pow_pos hlog_pos _)]
    calc Real.log (Real.log (n : ℝ)) * (Real.log (n : ℝ)) ^ (r + 1)
        ≤ Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (r + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlog_pos.le _)
          linarith [Real.log_le_sub_one_of_pos hlog_pos]
      _ = (Real.log (n : ℝ)) ^ (r + 2) := by rw [← pow_succ']
      _ ≤ (n : ℝ) := hn2
  have hsum_nn : 0 ≤ (n : ℝ) ^ (1 - δ) + 1 + (Nat.floor (δ⁻¹) : ℝ) * Real.log (Real.log (n : ℝ)) :=
    by positivity
  have hden_nn : 0 ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1) :=
    div_nonneg hn_pos.le (pow_nonneg hlog_pos.le _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsum_nn, abs_of_nonneg hden_nn]
  have hfl : (Nat.floor (δ⁻¹) : ℝ) * Real.log (Real.log (n : ℝ)) ≤
      (Nat.floor (δ⁻¹) : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) :=
    mul_le_mul_of_nonneg_left hterm3 (Nat.cast_nonneg _)
  linarith

/-! ### Asymptotics for `S₁(n)` and `S₂(n)` (Section 2) -/

/-- Saffari's asymptotic expansion `\eqref{S1(n)-expan}` for `S₁(n) = ∑_{p ≤ n} ⌊n / p⌋`. -/
theorem sumS1_asymptotic_expansion (r : ℕ) :
    (fun n : ℕ ↦
      sumS1 n -
        ((n : ℝ) * Real.log (Real.log (n : ℝ)) +
          EulerProduct.meisselMertensConstant * (n : ℝ) +
          ∑ j ∈ Finset.Icc 1 r,
            ArithmeticFunction.saffariCoeff j * ((n : ℝ) / (Real.log (n : ℝ)) ^ j))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) := by
  simpa only [sumS1_def] using ArithmeticFunction.sum_primesLE_div_asymptotic_expansion r

/-- Saffari's asymptotic expansion `\eqref{Ro-approx-Diac}` for the average order of `ω`. -/
theorem avg_omega_asymptotic_expansion (r : ℕ) :
    (fun n : ℕ ↦
      (∑ k ∈ Finset.Icc 1 n, (ω k : ℝ)) / (n : ℝ) -
        (Real.log (Real.log (n : ℝ)) + EulerProduct.meisselMertensConstant +
          ∑ j ∈ Finset.Icc 1 r,
            ArithmeticFunction.saffariCoeff j / (Real.log (n : ℝ)) ^ j)) =O[atTop]
      (fun n : ℕ ↦ 1 / (Real.log (n : ℝ)) ^ (r + 1)) :=
  ArithmeticFunction.avg_cardDistinctFactors_asymptotic_expansion r

/-- Saffari's first expansion coefficient `a₁ = γ - 1` (`\eqref{aj}`, Section 2). -/
theorem saffariCoeff_one_eq :
    ArithmeticFunction.saffariCoeff 1 = Real.eulerMascheroniConstant - 1 :=
  ArithmeticFunction.saffariCoeff_one

/-- Sharp `O(√n log n)` asymptotic for `S₂(n) = ∑_{p ≤ n} ⌊n / p⌋ log p`. -/
theorem sumS2_sub_asymptotic :
    (fun n : ℕ ↦
      sumS2 n -
        ((n : ℝ) * Real.log (n : ℝ) +
          (Real.eulerMascheroniConstant + EulerProduct.mertensFirstConstant - 1) * (n : ℝ)))
      =O[atTop] (fun n : ℕ ↦ Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
  simpa only [sumS2_def] using EulerProduct.sum_primesLE_div_mul_log_sub_asymptotic

/-- **Proposition 2.1**: for any `r : ℕ`, there exist computable
constants `c₁, ..., cᵣ` (here `0`) such that
`S₂(n) = n log n + (γ + E - 1) n + ∑_{j=1}^r cⱼ n / (log n)^j + O(n / (log n)^(r + 1))`. -/
theorem prop_S2_expansion (r : ℕ) :
    ∃ c : ℕ → ℝ,
      (fun n : ℕ ↦
        sumS2 n -
          ((n : ℝ) * Real.log (n : ℝ) +
            (Real.eulerMascheroniConstant + EulerProduct.mertensFirstConstant - 1) * (n : ℝ) +
            ∑ j ∈ Finset.Icc 1 r, c j * ((n : ℝ) / (Real.log (n : ℝ)) ^ j))) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) := by
  refine ⟨fun _ ↦ 0, ?_⟩
  simpa only [zero_mul, Finset.sum_const_zero, add_zero] using
    sumS2_sub_asymptotic.trans (sqrt_mul_log_isLittleO_div_log_pow r).isBigO

/-! ### Absolute convergence of `C_Q`, Proposition 2.2 (`S₃(n)`), and Theorem 1.3 -/

/-- Absolute convergence of the series defining `C_Q = ∑_p (1 / p) log (Q(p) / (α p^d))`
from Theorem 1.3 (`\eqref{CQ}`). -/
theorem summable_constCQ (Q : ℝ → ℝ) (d α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ)
    (hQpos : ∀ p : ℕ, p.Prime → 0 < Q (p : ℝ))
    (hE : (fun x : ℝ ↦ Q x - α * x ^ d) =O[atTop] (fun x : ℝ ↦ x ^ (d - δ))) :
    Summable (fun p : Nat.Primes ↦
      (1 / ((p : ℕ) : ℝ)) * Real.log (Q ((p : ℕ) : ℝ) / (α * ((p : ℕ) : ℝ) ^ d))) := by
  obtain ⟨C, _, hC⟩ := exists_prime_log_div_bound Q d α δ hα hδ hQpos hE
  have hs : Summable (fun p : Nat.Primes ↦ C * ((p : ℕ) : ℝ) ^ (-(1 + δ))) :=
    (Nat.Primes.summable_rpow.mpr (by linarith)).mul_left C
  refine Summable.of_norm_bounded hs fun p ↦ ?_
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := Nat.cast_pos.mpr p.prop.pos
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hp_pos)]
  calc (1 / ((p : ℕ) : ℝ)) * |Real.log (Q ((p : ℕ) : ℝ) / (α * ((p : ℕ) : ℝ) ^ d))|
      ≤ (1 / ((p : ℕ) : ℝ)) * (C * ((p : ℕ) : ℝ) ^ (-δ)) :=
        mul_le_mul_of_nonneg_left (hC (p : ℕ) p.prop) (by positivity)
    _ = C * (((p : ℕ) : ℝ) ^ (-1 : ℝ) * ((p : ℕ) : ℝ) ^ (-δ)) := by
        rw [Real.rpow_neg_one, one_div]; ring
    _ = C * ((p : ℕ) : ℝ) ^ (-(1 + δ)) := by
        rw [← Real.rpow_add hp_pos, show -1 + -δ = -(1 + δ) by ring]

/-- **Proposition 2.2**: for any fixed `δ > 0`,
`S₃(n) = C_Q n + O(n ^ (1 - δ) + 1 + ⌊δ⁻¹⌋₊ log (log n))`. -/
theorem prop_S3_expansion (Q : ℝ → ℝ) (d α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ)
    (hQpos : ∀ p : ℕ, p.Prime → 0 < Q (p : ℝ))
    (hE : (fun x : ℝ ↦ Q x - α * x ^ d) =O[atTop] (fun x : ℝ ↦ x ^ (d - δ))) :
    (fun n : ℕ ↦ sumS3 Q d α n - constCQ Q d α * (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦
        (n : ℝ) ^ (1 - δ) + 1 + (Nat.floor (δ⁻¹) : ℝ) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_prime_log_div_bound Q d α δ hα hδ hQpos hE
  let g : ℕ → ℝ := fun p ↦ (1 / (p : ℝ)) * Real.log (Q (p : ℝ) / (α * (p : ℝ) ^ d))
  let h : ℕ → ℝ := fun p ↦ if p.Prime then g p else 0
  have hs_nat : Summable h := by
    rw [← Nat.Primes.summable_iff_summable_ite (f := g)]
    exact summable_constCQ Q d α δ hα hδ hQpos hE
  have htail_bound : ∀ n : ℕ, 1 ≤ n →
      |∑' k : ℕ, h (k + (n + 1))| ≤ (C / δ) * (n : ℝ) ^ (-δ) := by
    intro n hn
    have hs_tail : Summable (fun k : ℕ ↦ h (k + (n + 1))) :=
      (summable_nat_add_iff (n + 1)).mpr hs_nat
    have hs_dom : Summable (fun k : ℕ ↦ C * ((k + (n + 1) : ℕ) : ℝ) ^ (-(1 + δ))) :=
      ((summable_nat_add_iff (n + 1)).mpr (Real.summable_nat_rpow.mpr (by linarith))).mul_left C
    have hpt : ∀ k : ℕ, ‖h (k + (n + 1))‖ ≤ C * ((k + (n + 1) : ℕ) : ℝ) ^ (-(1 + δ)) := fun k ↦ by
      dsimp only [h, g]
      split_ifs with hpk
      · have hk_pos : (0 : ℝ) < ((k + (n + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hpk.pos
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hk_pos)]
        calc (1 / ((k + (n + 1) : ℕ) : ℝ)) *
              |Real.log (Q ((k + (n + 1) : ℕ) : ℝ) / (α * ((k + (n + 1) : ℕ) : ℝ) ^ d))|
            ≤ (1 / ((k + (n + 1) : ℕ) : ℝ)) * (C * ((k + (n + 1) : ℕ) : ℝ) ^ (-δ)) :=
              mul_le_mul_of_nonneg_left (hC _ hpk) (by positivity)
          _ = C * (((k + (n + 1) : ℕ) : ℝ) ^ (-1 : ℝ) * ((k + (n + 1) : ℕ) : ℝ) ^ (-δ)) := by
              rw [Real.rpow_neg_one, one_div]; ring
          _ = C * ((k + (n + 1) : ℕ) : ℝ) ^ (-(1 + δ)) := by
              rw [← Real.rpow_add hk_pos, show -1 + -δ = -(1 + δ) by ring]
      · rw [norm_zero]
        positivity
    calc |∑' k : ℕ, h (k + (n + 1))| = ‖∑' k : ℕ, h (k + (n + 1))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖h (k + (n + 1))‖ := norm_tsum_le_tsum_norm hs_tail.norm
      _ ≤ ∑' k : ℕ, C * ((k + (n + 1) : ℕ) : ℝ) ^ (-(1 + δ)) :=
          hs_tail.norm.tsum_le_tsum hpt hs_dom
      _ = C * ∑' k : ℕ, ((k + (n + 1) : ℕ) : ℝ) ^ (-(1 + δ)) := tsum_mul_left
      _ ≤ C * ((n : ℝ) ^ (-δ) / δ) :=
          mul_le_mul_of_nonneg_left (tsum_tail_rpow_neg_one_sub_le hδ hn) hC_pos.le
      _ = (C / δ) * (n : ℝ) ^ (-δ) := by ring
  have hrem_bound : ∀ n : ℕ, 3 ≤ n →
      ∃ M > 0, ∀ m : ℕ, 3 ≤ m →
        (∑ p ∈ Nat.primesLE m, (p : ℝ) ^ (-δ)) ≤
          M * ((m : ℝ) ^ (1 - δ) + 1 + (Nat.floor (δ⁻¹) : ℝ) * Real.log (Real.log (m : ℝ))) := by
    intro _ _
    rcases lt_trichotomy δ 1 with hlt | rfl | hgt
    · refine ⟨1 / (1 - δ) + 1, by positivity, fun m hm ↦ ?_⟩
      have h1 : 1 ≤ m := by omega
      have hlog1 : 1 < Real.log (m : ℝ) := one_lt_log_of_three_le (by exact_mod_cast hm)
      have hll_nn : 0 ≤ Real.log (Real.log (m : ℝ)) := (Real.log_pos hlog1).le
      have hle := sum_primesLE_rpow_neg_le_of_lt_one hδ hlt h1
      have h1d_pos : 0 < 1 - δ := sub_pos.mpr hlt
      calc (∑ p ∈ Nat.primesLE m, (p : ℝ) ^ (-δ))
          ≤ (1 / (1 - δ)) * (m : ℝ) ^ (1 - δ) + 1 := hle
        _ ≤ (1 / (1 - δ) + 1) * ((m : ℝ) ^ (1 - δ) + 1) := by
            have hpow_nn : 0 ≤ (m : ℝ) ^ (1 - δ) := by positivity
            have hinv_nn : 0 ≤ 1 / (1 - δ) := by positivity
            nlinarith
        _ ≤ (1 / (1 - δ) + 1) *
              ((m : ℝ) ^ (1 - δ) + 1 + (Nat.floor (δ⁻¹) : ℝ) * Real.log (Real.log (m : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [mul_nonneg (Nat.cast_nonneg (Nat.floor (δ⁻¹))) hll_nn]
    · set B : ℝ := 1 + |EulerProduct.meisselMertensConstant| + 15
      refine ⟨B, by positivity, fun m hm ↦ ?_⟩
      have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
      have hlog1 : 1 < Real.log (m : ℝ) := one_lt_log_of_three_le (by exact_mod_cast hm)
      have hM := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le h2
      have hm2_eq : (∑ p ∈ Nat.primesLE m, (p : ℝ) ^ (-1 : ℝ)) =
          EulerProduct.mertensSecondSum (m : ℝ) := by
        simp only [EulerProduct.mertensSecondSum_def, Nat.floor_natCast]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Real.rpow_neg_one, one_div]
      have hM_le : EulerProduct.mertensSecondSum (m : ℝ) ≤
          Real.log (Real.log (m : ℝ)) + |EulerProduct.meisselMertensConstant| + 15 := by
        have habs := (abs_le.mp hM).2
        have h15 : 15 / Real.log (m : ℝ) ≤ 15 := div_le_self (by norm_num) hlog1.le
        linarith [le_abs_self EulerProduct.meisselMertensConstant]
      have hfl1 : (Nat.floor ((1 : ℝ)⁻¹) : ℝ) = 1 := by norm_num
      have hpow_nn : 0 ≤ (m : ℝ) ^ (1 - (1 : ℝ)) := by positivity
      have hll_nn : 0 ≤ Real.log (Real.log (m : ℝ)) := (Real.log_pos hlog1).le
      rw [hm2_eq, hfl1, one_mul]
      calc EulerProduct.mertensSecondSum (m : ℝ)
          ≤ Real.log (Real.log (m : ℝ)) + |EulerProduct.meisselMertensConstant| + 15 := hM_le
        _ ≤ B * (1 + Real.log (Real.log (m : ℝ))) := by
            dsimp only [B]
            nlinarith [abs_nonneg EulerProduct.meisselMertensConstant]
        _ ≤ B * ((m : ℝ) ^ (1 - (1 : ℝ)) + 1 + Real.log (Real.log (m : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [B]; positivity)
            linarith
    · set T : ℝ := 1 + ∑' k : ℕ, (k : ℝ) ^ (-δ)
      refine ⟨T, ?_, fun m hm ↦ ?_⟩
      · have hs : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-δ)) :=
          Real.summable_nat_rpow.mpr (by linarith)
        have htsum_nn : 0 ≤ ∑' k : ℕ, (k : ℝ) ^ (-δ) := tsum_nonneg fun _ ↦ by positivity
        dsimp only [T]
        linarith
      · have hs : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-δ)) :=
          Real.summable_nat_rpow.mpr (by linarith)
        have htsum_le := sum_le_hasSum (Nat.primesLE m) (fun _ _ ↦ by positivity) hs.hasSum
        have hlog1 : 1 < Real.log (m : ℝ) := one_lt_log_of_three_le (by exact_mod_cast hm)
        have hll_nn : 0 ≤ Real.log (Real.log (m : ℝ)) := (Real.log_pos hlog1).le
        have hpow_nn : 0 ≤ (m : ℝ) ^ (1 - δ) := by positivity
        have hT_pos : 0 < T := by
          have htsum_nn : 0 ≤ ∑' k : ℕ, (k : ℝ) ^ (-δ) := tsum_nonneg fun _ ↦ by positivity
          dsimp only [T]
          linarith
        calc (∑ p ∈ Nat.primesLE m, (p : ℝ) ^ (-δ))
            ≤ ∑' k : ℕ, (k : ℝ) ^ (-δ) := htsum_le
          _ ≤ T := by dsimp only [T]; linarith
          _ = T * 1 := (mul_one T).symm
          _ ≤ T * ((m : ℝ) ^ (1 - δ) + 1 + (Nat.floor (δ⁻¹) : ℝ) * Real.log (Real.log (m : ℝ))) :=
              mul_le_mul_of_nonneg_left (by
                linarith [mul_nonneg (Nat.cast_nonneg (Nat.floor (δ⁻¹))) hll_nn]) hT_pos.le
  obtain ⟨M, hM_pos, hM⟩ := hrem_bound 3 le_rfl
  refine IsBigO.of_bound (C / δ + C * M) ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le (by exact_mod_cast hn)
  have hll_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := (Real.log_pos hlog1).le
  have hCQ_split : constCQ Q d α =
      (∑ p ∈ Nat.primesLE n, g p) + ∑' k : ℕ, h (k + (n + 1)) := by
    rw [constCQ_eq_tsum_nat]
    have hsum_add := hs_nat.sum_add_tsum_nat_add (n + 1)
    rw [← hsum_add]
    congr 1
    rw [Nat.primesLE_eq_filter_Icc_zero, ← Finset.sum_filter]
    have hflt : Finset.Icc 0 n = Finset.range (n + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_range]
      omega
    rw [hflt, Finset.sum_filter]
  have hS3_decomp : sumS3 Q d α n - constCQ Q d α * (n : ℝ) =
      -((n : ℝ) * ∑' k : ℕ, h (k + (n + 1))) -
        ∑ p ∈ Nat.primesLE n,
          Int.fract ((n : ℝ) / (p : ℝ)) * Real.log (Q (p : ℝ) / (α * (p : ℝ) ^ d)) := by
    rw [sumS3_eq_sum_log_div Q d hα.ne' n, hCQ_split, add_mul, Finset.sum_mul]
    have hfl_diff :
        (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (Q (p : ℝ) / (α * (p : ℝ) ^ d))) -
          (∑ p ∈ Nat.primesLE n, g p * (n : ℝ)) =
        - ∑ p ∈ Nat.primesLE n,
            Int.fract ((n : ℝ) / (p : ℝ)) * Real.log (Q (p : ℝ) / (α * (p : ℝ) ^ d)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp).pos
      have hdiv_nn : 0 ≤ (n : ℝ) / (p : ℝ) := div_nonneg hn_pos.le hp_pos.le
      have hfloor_nat : ⌊(n : ℝ) / (p : ℝ)⌋ = ((n / p : ℕ) : ℤ) := by
        have heq : ⌊(n : ℝ) / (p : ℝ)⌋₊ = n / p := by
          exact_mod_cast Nat.floor_div_eq_div n p
        rw [← Int.natCast_floor_eq_floor hdiv_nn, heq]
      have hfract : ((n / p : ℕ) : ℝ) = (n : ℝ) / (p : ℝ) - Int.fract ((n : ℝ) / (p : ℝ)) := by
        rw [Int.fract, hfloor_nat]
        norm_cast
        ring
      dsimp only [g]
      rw [hfract]
      ring
    linarith
  have hterm_tail : |(n : ℝ) * ∑' k : ℕ, h (k + (n + 1))| ≤ (C / δ) * (n : ℝ) ^ (1 - δ) := by
    rw [abs_mul, abs_of_pos hn_pos]
    calc (n : ℝ) * |∑' k : ℕ, h (k + (n + 1))|
        ≤ (n : ℝ) * ((C / δ) * (n : ℝ) ^ (-δ)) :=
          mul_le_mul_of_nonneg_left (htail_bound n hn1) hn_pos.le
      _ = (C / δ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-δ)) := by rw [Real.rpow_one]; ring
      _ = (C / δ) * (n : ℝ) ^ (1 - δ) := by
          rw [← Real.rpow_add hn_pos, show (1 : ℝ) + -δ = 1 - δ by ring]
  have hterm_rem :
      |∑ p ∈ Nat.primesLE n,
          Int.fract ((n : ℝ) / (p : ℝ)) * Real.log (Q (p : ℝ) / (α * (p : ℝ) ^ d))| ≤
        (C * M) * ((n : ℝ) ^ (1 - δ) + 1 +
          (Nat.floor (δ⁻¹) : ℝ) * Real.log (Real.log (n : ℝ))) := by
    calc |∑ p ∈ Nat.primesLE n,
            Int.fract ((n : ℝ) / (p : ℝ)) * Real.log (Q (p : ℝ) / (α * (p : ℝ) ^ d))|
        ≤ ∑ p ∈ Nat.primesLE n,
            |Int.fract ((n : ℝ) / (p : ℝ)) * Real.log (Q (p : ℝ) / (α * (p : ℝ) ^ d))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Nat.primesLE n, C * (p : ℝ) ^ (-δ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rw [abs_mul, abs_of_nonneg (Int.fract_nonneg _)]
          calc Int.fract ((n : ℝ) / (p : ℝ)) * |Real.log (Q (p : ℝ) / (α * (p : ℝ) ^ d))|
              ≤ 1 * (C * (p : ℝ) ^ (-δ)) :=
                mul_le_mul (Int.fract_lt_one _).le (hC p (Nat.prime_of_mem_primesLE hp))
                  (abs_nonneg _) zero_le_one
            _ = C * (p : ℝ) ^ (-δ) := one_mul _
      _ = C * ∑ p ∈ Nat.primesLE n, (p : ℝ) ^ (-δ) := (Finset.mul_sum _ _ _).symm
      _ ≤ C * (M * ((n : ℝ) ^ (1 - δ) + 1 +
            (Nat.floor (δ⁻¹) : ℝ) * Real.log (Real.log (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hM n hn) hC_pos.le
      _ = (C * M) * ((n : ℝ) ^ (1 - δ) + 1 +
            (Nat.floor (δ⁻¹) : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
  have hsum_nn : 0 ≤ (n : ℝ) ^ (1 - δ) + 1 + (Nat.floor (δ⁻¹) : ℝ) * Real.log (Real.log (n : ℝ)) :=
    by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsum_nn, hS3_decomp]
  calc |-((n : ℝ) * ∑' k : ℕ, h (k + (n + 1))) -
          ∑ p ∈ Nat.primesLE n,
            Int.fract ((n : ℝ) / (p : ℝ)) * Real.log (Q (p : ℝ) / (α * (p : ℝ) ^ d))|
      ≤ |-((n : ℝ) * ∑' k : ℕ, h (k + (n + 1)))| +
          |∑ p ∈ Nat.primesLE n,
            Int.fract ((n : ℝ) / (p : ℝ)) * Real.log (Q (p : ℝ) / (α * (p : ℝ) ^ d))| :=
        abs_sub _ _
    _ = |(n : ℝ) * ∑' k : ℕ, h (k + (n + 1))| +
          |∑ p ∈ Nat.primesLE n,
            Int.fract ((n : ℝ) / (p : ℝ)) * Real.log (Q (p : ℝ) / (α * (p : ℝ) ^ d))| := by
        rw [abs_neg]
    _ ≤ (C / δ) * (n : ℝ) ^ (1 - δ) +
          (C * M) * ((n : ℝ) ^ (1 - δ) + 1 + (Nat.floor (δ⁻¹) : ℝ) * Real.log (Real.log (n : ℝ))) :=
        add_le_add hterm_tail hterm_rem
    _ ≤ (C / δ) * ((n : ℝ) ^ (1 - δ) + 1 + (Nat.floor (δ⁻¹) : ℝ) * Real.log (Real.log (n : ℝ))) +
          (C * M) * ((n : ℝ) ^ (1 - δ) + 1 +
            (Nat.floor (δ⁻¹) : ℝ) * Real.log (Real.log (n : ℝ))) := by
        refine add_le_add (mul_le_mul_of_nonneg_left ?_ (div_nonneg hC_pos.le hδ.le)) le_rfl
        linarith [mul_nonneg (Nat.cast_nonneg (Nat.floor (δ⁻¹))) hll_nn]
    _ = (C / δ + C * M) *
          ((n : ℝ) ^ (1 - δ) + 1 + (Nat.floor (δ⁻¹) : ℝ) * Real.log (Real.log (n : ℝ))) := by ring

/-- **Theorem 1.3**: for `Q(x) = α x^d + E(x)` with `α, δ > 0`,
`E(x) = O(x ^ (d - δ))`, and `Q(n) > 0` for all `n ≥ 1`, and for any `r : ℕ`, there exist
computable constants `η₀, η₁, ..., ηᵣ` with `η₀ = M log α + d (γ + E - 1) + C_Q` (`\eqref{eta-0}`)
such that `∑_{p ≤ n} ⌊n / p⌋ log Q(p) = d n log n + (log α) n log log n + η₀ n +
∑_{j=1}^r ηⱼ n / (log n)^j + O(n / (log n)^(r + 1))`. -/
theorem theorem_sum_Q (Q : ℝ → ℝ) (d α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ)
    (hQpos : ∀ n : ℕ, n ≠ 0 → 0 < Q (n : ℝ))
    (hE : (fun x : ℝ ↦ Q x - α * x ^ d) =O[atTop] (fun x : ℝ ↦ x ^ (d - δ))) (r : ℕ) :
    ∃ η : ℕ → ℝ, η 0 = constEta0 Q d α ∧
      (fun n : ℕ ↦
        (∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log (Q (p : ℝ))) -
          (d * (n : ℝ) * Real.log (n : ℝ) +
            Real.log α * (n : ℝ) * Real.log (Real.log (n : ℝ)) +
            η 0 * (n : ℝ) +
            ∑ j ∈ Finset.Icc 1 r, η j * ((n : ℝ) / (Real.log (n : ℝ)) ^ j))) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) := by
  obtain ⟨c, hc⟩ := prop_S2_expansion r
  let η : ℕ → ℝ := fun j ↦
    if j = 0 then constEta0 Q d α else Real.log α * ArithmeticFunction.saffariCoeff j + d * c j
  refine ⟨η, by simp [η], ?_⟩
  have hQprime : ∀ p : ℕ, p.Prime → 0 < Q (p : ℝ) := fun p hp ↦ hQpos p hp.ne_zero
  have h1 : (fun n : ℕ ↦ Real.log α * (sumS1 n - ((n : ℝ) * Real.log (Real.log (n : ℝ)) +
      EulerProduct.meisselMertensConstant * (n : ℝ) +
      ∑ j ∈ Finset.Icc 1 r,
        ArithmeticFunction.saffariCoeff j * ((n : ℝ) / (Real.log (n : ℝ)) ^ j)))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) :=
    (sumS1_asymptotic_expansion r).const_mul_left (Real.log α)
  have h2 : (fun n : ℕ ↦ d * (sumS2 n - ((n : ℝ) * Real.log (n : ℝ) +
      (Real.eulerMascheroniConstant + EulerProduct.mertensFirstConstant - 1) * (n : ℝ) +
      ∑ j ∈ Finset.Icc 1 r, c j * ((n : ℝ) / (Real.log (n : ℝ)) ^ j)))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) :=
    hc.const_mul_left d
  have h3 : (fun n : ℕ ↦ sumS3 Q d α n - constCQ Q d α * (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) / (Real.log (n : ℝ)) ^ (r + 1)) :=
    (prop_S3_expansion Q d α δ hα hδ hQprime hE).trans (s3_error_isBigO_div_log_pow δ hδ r)
  have hcomb := (h1.add h2).add h3
  refine hcomb.congr' (Eventually.of_forall fun n ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [sum_primesLE_div_mul_log_Q_eq Q d hα hQprime n]
  have hη0 : η 0 = constEta0 Q d α := by simp [η]
  have hηsum : (∑ j ∈ Finset.Icc 1 r, η j * ((n : ℝ) / (Real.log (n : ℝ)) ^ j)) =
      Real.log α * (∑ j ∈ Finset.Icc 1 r,
        ArithmeticFunction.saffariCoeff j * ((n : ℝ) / (Real.log (n : ℝ)) ^ j)) +
        d * (∑ j ∈ Finset.Icc 1 r, c j * ((n : ℝ) / (Real.log (n : ℝ)) ^ j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by
      have := (Finset.mem_Icc.mp hj).1
      omega
    have hηj : η j = Real.log α * ArithmeticFunction.saffariCoeff j + d * c j := by
      simp [η, hj0]
    rw [hηj]
    ring
  rw [hη0, hηsum, constEta0_def]
  ring

end Papers.arxiv_2210_04605
