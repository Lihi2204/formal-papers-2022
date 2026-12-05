module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Chuaqui, Rodrigo Hernández,
   "Families of Homomorphic Mappings in the Polydisk", arXiv:2208.06934,
   https://arxiv.org/abs/2208.06934. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Scalar Growth Comparison on `[0, 1)` (Lemma 3.2)

This module formalizes the scalar ordinary differential inequality growth bounds from Lemma 3.2 of
*Families of Homomorphic Mappings in the Polydisk* (Martin Chuaqui and Rodrigo Hernández,
`arXiv:2208.06934`), proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_06934.antitoneOn_mul_hasDerivWithinAt_le`: integration-by-parts
  inequality for continuous antitone functions against nonnegative `C¹` weights.
* `Papers.arxiv_2208_06934.ode_growth_comparison_integral`,
  `Papers.arxiv_2208_06934.ode_growth_comparison_hasDerivWithinAt`,
  `Papers.arxiv_2208_06934.ode_growth_comparison_deriv`: growth bounds on `[0, 1)` for
  nonnegative functions satisfying `h'' ≤ 2 a / (1 - x^2) * h' + b / (1 - x^2)^2 * h`
  (both classical and integral/first-order forms).

## Source correspondence

* Lemma 3.2:
  `ode_growth_comparison_integral`, `ode_growth_comparison_hasDerivWithinAt`,
  `ode_growth_comparison_deriv` (extended to `0 ≤ a, b`).

## Formalization Notes

None in Lemma 3.2.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2208_06934

open Filter MeasureTheory Metric Set
open scoped NNReal Topology intervalIntegral

/-! ### 1. Growth Comparison on `[0, 1)` -/

section GrowthComparison

/-- Elementary derivative of `Real.artanh` on `Ioo (-1) 1`. -/
private lemma hasDerivAt_artanh {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt Real.artanh (1 / (1 - t ^ 2)) t := by
  have h1p : 0 < 1 + t := by linarith [ht.1]
  have h1m : 0 < 1 - t := by linarith [ht.2]
  have h1sq : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hlog : HasDerivAt (fun s ↦ 1 / 2 * (Real.log (1 + s) - Real.log (1 - s)))
      (1 / (1 - t ^ 2)) t := by
    have hd1 : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1p.ne'
    have hd2 : HasDerivAt (fun s ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      exact (hsub.log h1m.ne').congr_deriv (by ring)
    refine ((hd1.fun_sub hd2).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    field_simp [h1p.ne', h1m.ne', h1sq]
    ring
  have hev : (fun s ↦ 1 / 2 * (Real.log (1 + s) - Real.log (1 - s))) =ᶠ[𝓝 t] Real.artanh := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hs1p : 0 < 1 + s := by linarith [hs.1]
    have hs1m : 0 < 1 - s := by linarith [hs.2]
    rw [Real.artanh_eq_half_log (Ioo_subset_Icc_self hs), Real.log_div hs1p.ne' hs1m.ne']
  exact hlog.congr_of_eventuallyEq hev.symm

/-- Continuity of `Real.artanh` on `Ioo (-1) 1`. -/
private lemma continuousOn_artanh : ContinuousOn Real.artanh (Ioo (-1 : ℝ) 1) :=
  fun _ ht ↦ (hasDerivAt_artanh ht).continuousAt.continuousWithinAt

/-- Integration-by-parts inequality for a continuous antitone function `F` multiplied by a
nonnegative `C¹` function `ψ` on `[a, b]`. -/
lemma antitoneOn_mul_hasDerivWithinAt_le
    {a b : ℝ} (hab : a ≤ b) {F ψ ψ' : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Icc a b)) (hF_anti : AntitoneOn F (Icc a b))
    (hψ_cont : ContinuousOn ψ (Icc a b))
    (hψ_nonneg : ∀ t ∈ Icc a b, 0 ≤ ψ t)
    (hψ_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (ψ' t) (Icc a b) t)
    (hψ'_cont : ContinuousOn ψ' (Icc a b)) :
    ψ b * F b - ψ a * F a ≤ ∫ t in a..b, ψ' t * F t := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩
    (continuous_abs.comp_continuousOn hψ'_cont)
  set M : ℝ := |ψ' tM| + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have hM_bound : ∀ t ∈ Icc a b, |ψ' t| ≤ M := fun t ht ↦
    (htM ht).trans (le_add_of_nonneg_right zero_le_one)
  set ε' : ℝ := ε / (M * (b - a))
  have hε'_pos : 0 < ε' := div_pos hε (mul_pos hM_pos (sub_pos.mpr hlt))
  have hF_unif := (isCompact_Icc.uniformContinuousOn_of_continuous hF_cont)
  rw [Metric.uniformContinuousOn_iff] at hF_unif
  obtain ⟨δ, hδ_pos, hδ⟩ := hF_unif ε' hε'_pos
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hstep_lt : (b - a) / (n + 1 : ℕ) < δ := by
    rw [div_lt_iff₀ hn1_pos]
    calc b - a = (b - a) / δ * δ := by field_simp [hδ_pos.ne']
      _ < (n : ℝ) * δ := mul_lt_mul_of_pos_right hn hδ_pos
      _ ≤ ((n + 1 : ℕ) : ℝ) * δ := by gcongr; exact_mod_cast Nat.le_succ n
      _ = δ * ((n + 1 : ℕ) : ℝ) := mul_comm _ _
  let x : ℕ → ℝ := fun k ↦ a + k * ((b - a) / (n + 1 : ℕ))
  have hx0 : x 0 = a := by simp [x]
  have hxn : x (n + 1) = b := by
    simp only [x]
    field_simp [hn1_pos.ne']
    ring
  have hx_mem : ∀ k ≤ n + 1, x k ∈ Icc a b := by
    intro k hk
    have hk' : (k : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hk
    have h0 : 0 ≤ (k : ℝ) * ((b - a) / (n + 1 : ℕ)) :=
      mul_nonneg (Nat.cast_nonneg k) (div_nonneg (sub_nonneg.mpr hab) hn1_pos.le)
    have h1 : (k : ℝ) * ((b - a) / (n + 1 : ℕ)) ≤ b - a := by
      calc (k : ℝ) * ((b - a) / (n + 1 : ℕ))
          ≤ ((n + 1 : ℕ) : ℝ) * ((b - a) / (n + 1 : ℕ)) :=
            mul_le_mul_of_nonneg_right hk' (div_nonneg (sub_nonneg.mpr hab) hn1_pos.le)
        _ = b - a := by field_simp [hn1_pos.ne']
    exact ⟨by linarith, by linarith⟩
  have hx_mono : ∀ k, x k ≤ x (k + 1) := by
    intro k
    have hnonneg : 0 ≤ (b - a) / (n + 1 : ℕ) := div_nonneg (sub_nonneg.mpr hab) hn1_pos.le
    dsimp only [x]
    have hle : (k : ℝ) * ((b - a) / (n + 1 : ℕ)) ≤
        ((k + 1 : ℕ) : ℝ) * ((b - a) / (n + 1 : ℕ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hnonneg
    linarith
  have htele : ψ b * F b - ψ a * F a =
      ∑ k ∈ Finset.range (n + 1), (ψ (x (k + 1)) * F (x (k + 1)) - ψ (x k) * F (x k)) := by
    rw [← hx0, ← hxn, Finset.sum_range_sub (fun k ↦ ψ (x k) * F (x k)) (n + 1)]
  have hint_sum : ∫ t in a..b, ψ' t * F t =
      ∑ k ∈ Finset.range (n + 1), ∫ t in x k..x (k + 1), ψ' t * F t := by
    have hint_k : ∀ k < n + 1,
        IntervalIntegrable (fun t ↦ ψ' t * F t) volume (x k) (x (k + 1)) := by
      intro k hk
      have hsub : uIcc (x k) (x (k + 1)) ⊆ Icc a b :=
        uIcc_subset_Icc (hx_mem k (Nat.le_of_succ_le hk)) (hx_mem (k + 1) hk)
      exact ((hψ'_cont.mul hF_cont).mono hsub).intervalIntegrable
    rw [← hx0, ← hxn]
    exact (intervalIntegral.sum_integral_adjacent_intervals hint_k).symm
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ψ (x (k + 1)) * F (x (k + 1)) - ψ (x k) * F (x k) ≤
        (∫ t in x k..x (k + 1), ψ' t * F t) + ε' * M * (x (k + 1) - x k) := by
    intro k hk
    have hk1 : k + 1 ≤ n + 1 := Finset.mem_range.mp hk
    have hxk_mem := hx_mem k (Nat.le_of_succ_le hk1)
    have hxk1_mem := hx_mem (k + 1) hk1
    have hsub : Icc (x k) (x (k + 1)) ⊆ Icc a b := Icc_subset_Icc hxk_mem.1 hxk1_mem.2
    have hanti_step : F (x (k + 1)) - F (x k) ≤ 0 :=
      sub_nonpos.mpr (hF_anti hxk_mem hxk1_mem (hx_mono k))
    have hdrop : ψ (x (k + 1)) * (F (x (k + 1)) - F (x k)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hψ_nonneg _ hxk1_mem) hanti_step
    have hftc : ψ (x (k + 1)) - ψ (x k) = ∫ t in x k..x (k + 1), ψ' t := by
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (hx_mono k)
        (hψ_cont.mono hsub) (fun t ht ↦ ?_)
        ((hψ'_cont.mono (by rw [uIcc_of_le (hx_mono k)]; exact hsub)).intervalIntegrable)
      have ht_mem : t ∈ Icc a b := hsub (Ioo_subset_Icc_self ht)
      exact ((hψ_deriv t ht_mem).mono hsub).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2))
    have hdiff_eq : (ψ (x (k + 1)) - ψ (x k)) * F (x k) - ∫ t in x k..x (k + 1), ψ' t * F t =
        ∫ t in x k..x (k + 1), ψ' t * (F (x k) - F t) := by
      have hcc : uIcc (x k) (x (k + 1)) ⊆ Icc a b := by
        rw [uIcc_of_le (hx_mono k)]; exact hsub
      have hi1 : IntervalIntegrable (fun t ↦ ψ' t * F (x k)) volume (x k) (x (k + 1)) :=
        ((hψ'_cont.mono hcc).mul continuousOn_const).intervalIntegrable
      have hi2 : IntervalIntegrable (fun t ↦ ψ' t * F t) volume (x k) (x (k + 1)) :=
        ((hψ'_cont.mono hcc).mul (hF_cont.mono hcc)).intervalIntegrable
      rw [hftc, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    have hbound_int : ∫ t in x k..x (k + 1), ψ' t * (F (x k) - F t) ≤
        ε' * M * (x (k + 1) - x k) := by
      have hcc : uIcc (x k) (x (k + 1)) ⊆ Icc a b := by
        rw [uIcc_of_le (hx_mono k)]; exact hsub
      have hi_lhs : IntervalIntegrable (fun t ↦ ψ' t * (F (x k) - F t))
          volume (x k) (x (k + 1)) :=
        ((hψ'_cont.mono hcc).mul (continuousOn_const.sub (hF_cont.mono hcc))).intervalIntegrable
      calc ∫ t in x k..x (k + 1), ψ' t * (F (x k) - F t)
          ≤ ∫ _ in x k..x (k + 1), ε' * M := by
            refine intervalIntegral.integral_mono_on (hx_mono k) hi_lhs
              intervalIntegrable_const fun t ht ↦ ?_
            have ht_ab : t ∈ Icc a b := hsub ht
            have hdist : dist (x k) t < δ := by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.1), neg_sub]
              calc t - x k ≤ x (k + 1) - x k := sub_le_sub_right ht.2 _
                _ = (b - a) / (n + 1 : ℕ) := by dsimp only [x]; push_cast; ring
                _ < δ := hstep_lt
            have hF_bd : |F (x k) - F t| < ε' := by
              simpa [Real.dist_eq] using hδ (x k) hxk_mem t ht_ab hdist
            calc ψ' t * (F (x k) - F t)
                ≤ |ψ' t| * |F (x k) - F t| := by
                  simpa [abs_mul] using le_abs_self (ψ' t * (F (x k) - F t))
              _ ≤ M * ε' := mul_le_mul (hM_bound t ht_ab) hF_bd.le (abs_nonneg _) hM_pos.le
              _ = ε' * M := mul_comm M ε'
        _ = ε' * M * (x (k + 1) - x k) := by simp; ring
    calc ψ (x (k + 1)) * F (x (k + 1)) - ψ (x k) * F (x k)
        = ψ (x (k + 1)) * (F (x (k + 1)) - F (x k)) +
            (ψ (x (k + 1)) - ψ (x k)) * F (x k) := by ring
      _ ≤ (ψ (x (k + 1)) - ψ (x k)) * F (x k) := by linarith
      _ = (∫ t in x k..x (k + 1), ψ' t * F t) +
            ∫ t in x k..x (k + 1), ψ' t * (F (x k) - F t) := by linarith [hdiff_eq]
      _ ≤ (∫ t in x k..x (k + 1), ψ' t * F t) + ε' * M * (x (k + 1) - x k) := by linarith
  calc ψ b * F b - ψ a * F a
      = ∑ k ∈ Finset.range (n + 1), (ψ (x (k + 1)) * F (x (k + 1)) - ψ (x k) * F (x k)) := htele
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          ((∫ t in x k..x (k + 1), ψ' t * F t) + ε' * M * (x (k + 1) - x k)) :=
        Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.range (n + 1), ∫ t in x k..x (k + 1), ψ' t * F t) +
          ε' * M * ∑ k ∈ Finset.range (n + 1), (x (k + 1) - x k) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (∫ t in a..b, ψ' t * F t) + ε' * M * (b - a) := by
        rw [← hint_sum, Finset.sum_range_sub x (n + 1), hx0, hxn]
    _ = (∫ t in a..b, ψ' t * F t) + ε := by
        dsimp only [ε']
        field_simp [hM_pos.ne', (sub_pos.mpr hlt).ne']

/-- **Growth comparison on `[0, 1)` (integral/first-order form)**: if `phi, phi'` are
continuous with `phi' = (phi)'` on `[0, 1)`, `0 ≤ phi`, `phi 0 = 1`, `phi' 0 = 0`, and
`phi' t₂ - phi' t₁ ≤ ∫ τ in t₁..t₂, (2 * a / (1 - τ ^ 2) * phi' τ + b / (1 - τ ^ 2) ^ 2 * phi τ)`
for all `0 ≤ t₁ ≤ t₂ < 1` (`0 ≤ a`, `0 ≤ b`), then for `c = √(1 + b + a^2)` and all
`x ∈ [0, 1)`:
`phi' x ≤ (a + c) / (1 - x ^ 2) * phi x`,
`phi x ≤ (1 + x) * ((1 + x) / (1 - x)) ^ ((a + c - 1) / 2)`,
`phi x ≤ 2 * ((1 + x) / (1 - x)) ^ ((a + c - 1) / 2)`, and
`phi' x ≤ 2 * (a + c) / (1 - x ^ 2) * ((1 + x) / (1 - x)) ^ ((a + c - 1) / 2)`. -/
theorem ode_growth_comparison_integral {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {phi phi' : ℝ → ℝ}
    (hphi' : ContinuousOn phi' (Set.Ico 0 1))
    (hderiv : ∀ t ∈ Set.Ico 0 1, HasDerivWithinAt phi (phi' t) (Set.Ico 0 1) t)
    (hnonneg : ∀ t ∈ Set.Ico 0 1, 0 ≤ phi t)
    (hphi0 : phi 0 = 1) (hphi'0 : phi' 0 = 0)
    (hineq : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ < 1 →
      phi' t₂ - phi' t₁ ≤
        ∫ τ in t₁..t₂, (2 * a / (1 - τ ^ 2) * phi' τ + b / (1 - τ ^ 2) ^ 2 * phi τ))
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    let c := Real.sqrt (1 + b + a ^ 2)
    phi' x ≤ (a + c) / (1 - x ^ 2) * phi x ∧
      phi x ≤ (1 + x) * ((1 + x) / (1 - x)) ^ ((a + c - 1) / 2) ∧
      phi x ≤ 2 * ((1 + x) / (1 - x)) ^ ((a + c - 1) / 2) ∧
      phi' x ≤ 2 * (a + c) / (1 - x ^ 2) * ((1 + x) / (1 - x)) ^ ((a + c - 1) / 2) := by
  intro c
  have hphi_cont : ContinuousOn phi (Ico 0 1) := fun t ht ↦ (hderiv t ht).continuousWithinAt
  have h1pb_pos : 0 < 1 + b + a ^ 2 := by positivity
  have hc_sq : c ^ 2 = 1 + b + a ^ 2 := Real.sq_sqrt h1pb_pos.le
  have hc_pos : 0 < c := Real.sqrt_pos.mpr h1pb_pos
  let l1 : ℝ := -a + c
  let l2 : ℝ := -a - c
  have hl2_neg : l2 < 0 := by dsimp [l2]; linarith
  have hl12_sum : l1 + l2 + 2 * a = 0 := by dsimp [l1, l2]; ring
  have hl12_prod : 1 + b + l1 * l2 = 0 := by
    dsimp [l1, l2]
    linear_combination -hc_sq
  have h1_sub_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < 1 - t ^ 2 := fun t ht ↦ by nlinarith [ht.1, ht.2]
  have hsqrt_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < Real.sqrt (1 - t ^ 2) := fun t ht ↦
    Real.sqrt_pos.mpr (h1_sub_pos t ht)
  let R : ℝ → ℝ := fun τ ↦ 2 * a / (1 - τ ^ 2) * phi' τ + b / (1 - τ ^ 2) ^ 2 * phi τ
  have hR_cont : ContinuousOn R (Ico 0 1) := by
    refine ((continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
      fun t ht ↦ (h1_sub_pos t ht).ne').mul hphi').add ?_
    exact (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
      fun t ht ↦ pow_ne_zero 2 (h1_sub_pos t ht).ne').mul hphi_cont
  let IR : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, R τ
  have hR_int : ∀ {T : ℝ}, T ∈ Ico (0 : ℝ) 1 → IntervalIntegrable R volume 0 T := fun {T} hT ↦
    (hR_cont.mono (by rw [uIcc_of_le hT.1]; exact Icc_subset_Ico_right hT.2)).intervalIntegrable
  have hIR_deriv : ∀ {T : ℝ}, T ∈ Ico (0 : ℝ) 1 →
      ∀ t ∈ Icc 0 T, HasDerivWithinAt IR (R t) (Icc 0 T) t := by
    intro T hT t ht
    have hsub : Icc 0 T ⊆ Ico 0 1 := Icc_subset_Ico_right hT.2
    have hcont_T : ContinuousOn R (Icc 0 T) := hR_cont.mono hsub
    have hint : IntervalIntegrable R volume 0 t :=
      (hcont_T.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hfact : Fact (t ∈ Icc 0 T) := ⟨ht⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right hint
      (hcont_T.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hcont_T t ht)
  let F : ℝ → ℝ := fun t ↦ phi' t - IR t
  have hF_anti : AntitoneOn F (Ico 0 1) := by
    intro t₁ ht₁ t₂ ht₂ h12
    have h12_int : IR t₂ - IR t₁ = ∫ τ in t₁..t₂, R τ := by
      have hi1 := hR_int ht₁
      have hi12 : IntervalIntegrable R volume t₁ t₂ :=
        (hR_cont.mono (by
          rw [uIcc_of_le h12]
          exact Icc_subset_Ico ht₁.1 ht₂.2)).intervalIntegrable
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi12]
    have hineq' := hineq ht₁.1 h12 ht₂.2
    dsimp only [F]
    linarith
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (l1 * Real.artanh t) * Real.sqrt (1 - t ^ 2)
  let ψ' : ℝ → ℝ := fun t ↦
    Real.exp (l1 * Real.artanh t) * ((l1 - t) / Real.sqrt (1 - t ^ 2))
  have h_artanh_deriv : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivAt (fun s ↦ Real.exp (l1 * Real.artanh s))
        (l1 / (1 - t ^ 2) * Real.exp (l1 * Real.artanh t)) t := by
    intro t ht
    have hmem : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    refine (((hasDerivAt_artanh hmem).const_mul l1).exp).congr_deriv ?_
    ring
  have h_sqrt_deriv : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivAt (fun s ↦ Real.sqrt (1 - s ^ 2)) (-t / Real.sqrt (1 - t ^ 2)) t := by
    intro t ht
    have hpos := h1_sub_pos t ht
    have hinner : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).pow 2)
    refine (hinner.sqrt hpos.ne').congr_deriv ?_
    ring
  have hψ_deriv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hpos := h1_sub_pos t ht
    have hs := hsqrt_pos t ht
    refine ((h_artanh_deriv t ht).fun_mul (h_sqrt_deriv t ht)).congr_deriv ?_
    dsimp only [ψ']
    have hsq : Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) = 1 - t ^ 2 :=
      Real.mul_self_sqrt hpos.le
    field_simp [hpos.ne', hs.ne']
    nlinarith [hsq]
  have hψ_cont : ContinuousOn ψ (Ico 0 1) := fun t ht ↦
    (hψ_deriv t ht).continuousAt.continuousWithinAt
  have hψ'_cont : ContinuousOn ψ' (Ico 0 1) := by
    have h_art : ContinuousOn Real.artanh (Ico 0 1) :=
      continuousOn_artanh.mono fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
    refine (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul h_art)).mul ?_
    refine (continuousOn_const.sub continuousOn_id).div ?_ fun t ht ↦ (hsqrt_pos t ht).ne'
    exact (continuousOn_const.sub (continuousOn_id.pow 2)).sqrt
  have hE_le : ∀ {T : ℝ}, T ∈ Ico (0 : ℝ) 1 →
      Real.exp (l1 * Real.artanh T) *
        (Real.sqrt (1 - T ^ 2) * phi' T + (T + l2) / Real.sqrt (1 - T ^ 2) * phi T) ≤ l2 := by
    intro T hT
    have hsub : Icc 0 T ⊆ Ico 0 1 := Icc_subset_Ico_right hT.2
    have hF_cont_T : ContinuousOn F (Icc 0 T) := by
      refine (hphi'.mono hsub).sub ?_
      intro t ht
      exact (hIR_deriv hT t ht).continuousWithinAt
    have hIBP := antitoneOn_mul_hasDerivWithinAt_le hT.1 hF_cont_T (hF_anti.mono hsub)
      (hψ_cont.mono hsub)
      (fun t ht ↦ mul_nonneg (Real.exp_pos _).le (hsqrt_pos t (hsub ht)).le)
      (fun t ht ↦ (hψ_deriv t (hsub ht)).hasDerivWithinAt)
      (hψ'_cont.mono hsub)
    let G : ℝ → ℝ := fun t ↦
      ψ t * IR t + Real.exp (l1 * Real.artanh t) * ((t + l2) / Real.sqrt (1 - t ^ 2) * phi t)
    let G' : ℝ → ℝ := fun t ↦
      ψ' t * IR t + ψ t * R t +
        Real.exp (l1 * Real.artanh t) *
          (l1 * (t + l2) / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) * phi t +
            (1 + l2 * t) / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) * phi t +
            (t + l2) / Real.sqrt (1 - t ^ 2) * phi' t)
    have hG_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt G (G' t) (Icc 0 T) t := by
      intro t ht
      have ht_ico := hsub ht
      have hpos := h1_sub_pos t ht_ico
      have hs := hsqrt_pos t ht_ico
      have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hpos.le
      have h1 : HasDerivWithinAt (fun s ↦ ψ s * IR s) (ψ' t * IR t + ψ t * R t) (Icc 0 T) t :=
        (hψ_deriv t ht_ico).hasDerivWithinAt.fun_mul (hIR_deriv hT t ht)
      have hquot : HasDerivWithinAt (fun s ↦ (s + l2) / Real.sqrt (1 - s ^ 2))
          ((1 + l2 * t) / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2))) (Icc 0 T) t := by
        have hnum : HasDerivAt (fun s : ℝ ↦ s + l2) 1 t := (hasDerivAt_id t).add_const l2
        have hq := (hnum.fun_div (h_sqrt_deriv t ht_ico) hs.ne').hasDerivWithinAt (s := Icc 0 T)
        refine hq.congr_deriv ?_
        field_simp [hs.ne']
        rw [hsq]
        field_simp [hpos.ne', hs.ne']
        ring
      have h2_left : HasDerivWithinAt
          (fun s ↦ Real.exp (l1 * Real.artanh s) * ((s + l2) / Real.sqrt (1 - s ^ 2)))
          (Real.exp (l1 * Real.artanh t) *
            (l1 * (t + l2) / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) +
              (1 + l2 * t) / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2)))) (Icc 0 T) t := by
        refine ((h_artanh_deriv t ht_ico).hasDerivWithinAt.fun_mul hquot).congr_deriv ?_
        field_simp [hpos.ne', hs.ne']
      have hphi_within : HasDerivWithinAt phi (phi' t) (Icc 0 T) t :=
        (hderiv t ht_ico).mono hsub
      have h2 : HasDerivWithinAt
          (fun s ↦ Real.exp (l1 * Real.artanh s) * ((s + l2) / Real.sqrt (1 - s ^ 2) * phi s))
          (Real.exp (l1 * Real.artanh t) *
            (l1 * (t + l2) / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) * phi t +
              (1 + l2 * t) / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) * phi t +
              (t + l2) / Real.sqrt (1 - t ^ 2) * phi' t)) (Icc 0 T) t := by
        have hmul := h2_left.fun_mul hphi_within
        refine (hmul.congr (fun s _ ↦ by ring) (by ring)).congr_deriv ?_
        ring
      exact (h1.fun_add h2).congr_deriv rfl
    have hG_cont : ContinuousOn G (Icc 0 T) := fun t ht ↦ (hG_deriv t ht).continuousWithinAt
    have hG'_cont : ContinuousOn G' (Icc 0 T) := by
      have h_art_T : ContinuousOn Real.artanh (Icc 0 T) :=
        continuousOn_artanh.mono fun t ht ↦ ⟨by linarith [(hsub ht).1], (hsub ht).2⟩
      have h_exp : ContinuousOn (fun t ↦ Real.exp (l1 * Real.artanh t)) (Icc 0 T) :=
        Real.continuous_exp.comp_continuousOn (continuousOn_const.mul h_art_T)
      have h_sqrt : ContinuousOn (fun t ↦ Real.sqrt (1 - t ^ 2)) (Icc 0 T) :=
        (continuousOn_const.sub (continuousOn_id.pow 2)).sqrt
      have h_den : ContinuousOn (fun t ↦ (1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) (Icc 0 T) :=
        (continuousOn_const.sub (continuousOn_id.pow 2)).mul h_sqrt
      have hIR_T : ContinuousOn IR (Icc 0 T) := fun t ht ↦ (hIR_deriv hT t ht).continuousWithinAt
      have hR_T : ContinuousOn R (Icc 0 T) := hR_cont.mono hsub
      have hphi_T : ContinuousOn phi (Icc 0 T) := hphi_cont.mono hsub
      have hphi'_T : ContinuousOn phi' (Icc 0 T) := hphi'.mono hsub
      have h1_c : ContinuousOn (fun t ↦ ψ' t * IR t + ψ t * R t) (Icc 0 T) :=
        ((hψ'_cont.mono hsub).mul hIR_T).add ((hψ_cont.mono hsub).mul hR_T)
      have h_t1 : ContinuousOn
          (fun t ↦ l1 * (t + l2) / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) * phi t) (Icc 0 T) :=
        ((ContinuousOn.mul continuousOn_const
          (continuousOn_id.add continuousOn_const)).div h_den
            fun t ht ↦ mul_ne_zero (h1_sub_pos t (hsub ht)).ne' (hsqrt_pos t (hsub ht)).ne').mul
          hphi_T
      have h_t2 : ContinuousOn
          (fun t ↦ (1 + l2 * t) / ((1 - t ^ 2) * Real.sqrt (1 - t ^ 2)) * phi t) (Icc 0 T) :=
        ((ContinuousOn.add continuousOn_const
          (ContinuousOn.mul continuousOn_const continuousOn_id)).div h_den
            fun t ht ↦ mul_ne_zero (h1_sub_pos t (hsub ht)).ne' (hsqrt_pos t (hsub ht)).ne').mul
          hphi_T
      have h_t3 : ContinuousOn
          (fun t ↦ (t + l2) / Real.sqrt (1 - t ^ 2) * phi' t) (Icc 0 T) :=
        ((continuousOn_id.add continuousOn_const).div h_sqrt
          fun t ht ↦ (hsqrt_pos t (hsub ht)).ne').mul hphi'_T
      exact h1_c.add (h_exp.mul ((h_t1.add h_t2).add h_t3))
    have hG_ftc : G T - G 0 = ∫ t in (0 : ℝ)..T, G' t := by
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT.1 hG_cont
        (fun t ht ↦ ?_) ((hG'_cont.mono (by rw [uIcc_of_le hT.1])).intervalIntegrable)
      exact (hG_deriv t (Ioo_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2))
    have hsum_int : (∫ t in (0 : ℝ)..T, ψ' t * F t) + (∫ t in (0 : ℝ)..T, G' t) =
        ∫ t in (0 : ℝ)..T, (ψ' t * F t + G' t) := by
      have hi1 : IntervalIntegrable (fun t ↦ ψ' t * F t) volume 0 T :=
        (((hψ'_cont.mono hsub).mul hF_cont_T).mono (by rw [uIcc_of_le hT.1])).intervalIntegrable
      have hi2 : IntervalIntegrable G' volume 0 T :=
        (hG'_cont.mono (by rw [uIcc_of_le hT.1])).intervalIntegrable
      exact (intervalIntegral.integral_add hi1 hi2).symm
    have hint_nonpos : ∫ t in (0 : ℝ)..T, (ψ' t * F t + G' t) ≤ 0 := by
      have hi_sum : IntervalIntegrable (fun t ↦ ψ' t * F t + G' t) volume 0 T :=
        ((((hψ'_cont.mono hsub).mul hF_cont_T).add hG'_cont).mono
          (by rw [uIcc_of_le hT.1])).intervalIntegrable
      calc ∫ t in (0 : ℝ)..T, (ψ' t * F t + G' t)
          ≤ ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
            refine intervalIntegral.integral_mono_on hT.1 hi_sum intervalIntegrable_const ?_
            intro t ht
            have ht_ico : t ∈ Ico 0 1 := hsub ht
            have hpos := h1_sub_pos t ht_ico
            have hs := hsqrt_pos t ht_ico
            have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hpos.le
            have hid : ψ' t * F t + G' t =
                Real.exp (l1 * Real.artanh t) / Real.sqrt (1 - t ^ 2) *
                  (-(2 * a * t * phi t / (1 - t ^ 2))) := by
              dsimp only [F, ψ', ψ, G', R]
              field_simp [hpos.ne', hs.ne']
              rw [hsq]
              linear_combination (phi' t * (1 - t ^ 2) + t * phi t) * hl12_sum +
                (1 - t ^ 2) * phi t * hl12_prod
            rw [hid]
            refine mul_nonpos_of_nonneg_of_nonpos
              (div_nonneg (Real.exp_pos _).le hs.le) ?_
            rw [neg_nonpos]
            exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ha) ht.1)
              (hnonneg t ht_ico)) hpos.le
        _ = 0 := by simp
    have h0_eq : ψ 0 * F 0 + G 0 = l2 := by
      simp [ψ, F, G, IR, hphi0, hphi'0]
    have hT_eq : ψ T * F T + G T =
        Real.exp (l1 * Real.artanh T) *
          (Real.sqrt (1 - T ^ 2) * phi' T + (T + l2) / Real.sqrt (1 - T ^ 2) * phi T) := by
      dsimp only [F, ψ, G]
      ring
    linarith [hIBP, hG_ftc, hsum_int, hint_nonpos]
  have h_deriv_bound : phi' x ≤ (a + c) / (1 - x ^ 2) * phi x := by
    have hE := hE_le hx
    have hle0 : Real.sqrt (1 - x ^ 2) * phi' x + (x + l2) / Real.sqrt (1 - x ^ 2) * phi x ≤ 0 := by
      have h1 : Real.exp (l1 * Real.artanh x) *
          (Real.sqrt (1 - x ^ 2) * phi' x + (x + l2) / Real.sqrt (1 - x ^ 2) * phi x) ≤ 0 :=
        hE.trans hl2_neg.le
      by_contra hlt
      push Not at hlt
      exact absurd (mul_pos (Real.exp_pos (l1 * Real.artanh x)) hlt) (not_lt.mpr h1)
    have hpos := h1_sub_pos x hx
    have hs := hsqrt_pos x hx
    have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hpos.le
    have hdrop : x * phi x ≥ 0 := mul_nonneg hx.1 (hnonneg x hx)
    have hmul := mul_le_mul_of_nonneg_left hle0 hs.le
    rw [mul_zero] at hmul
    have hexpand : Real.sqrt (1 - x ^ 2) *
        (Real.sqrt (1 - x ^ 2) * phi' x + (x + l2) / Real.sqrt (1 - x ^ 2) * phi x) =
        (1 - x ^ 2) * phi' x + (x - (a + c)) * phi x := by
      field_simp [hs.ne']
      rw [hsq]
      dsimp only [l2]
      ring
    rw [hexpand] at hmul
    have hle1 : (1 - x ^ 2) * phi' x ≤ (a + c) * phi x := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith
  have h_phi_bound : phi x ≤ (1 + x) * ((1 + x) / (1 - x)) ^ ((a + c - 1) / 2) := by
    let Q : ℝ → ℝ := fun t ↦ Real.exp (l2 * Real.artanh t) * (phi t / Real.sqrt (1 - t ^ 2))
    let Q' : ℝ → ℝ := fun t ↦
      Real.exp (l2 * Real.artanh t) / (1 - t ^ 2) *
        (Real.sqrt (1 - t ^ 2) * phi' t + (t + l2) / Real.sqrt (1 - t ^ 2) * phi t)
    have hsub : Icc 0 x ⊆ Ico 0 1 := Icc_subset_Ico_right hx.2
    have hQ_deriv : ∀ t ∈ Icc 0 x, HasDerivWithinAt Q (Q' t) (Icc 0 x) t := by
      intro t ht
      have ht_ico := hsub ht
      have hpos := h1_sub_pos t ht_ico
      have hs := hsqrt_pos t ht_ico
      have hmem : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht_ico.1], ht_ico.2⟩
      have hexp : HasDerivAt (fun s ↦ Real.exp (l2 * Real.artanh s))
          (l2 / (1 - t ^ 2) * Real.exp (l2 * Real.artanh t)) t := by
        refine (((hasDerivAt_artanh hmem).const_mul l2).exp).congr_deriv ?_
        ring
      have hdiv : HasDerivWithinAt (fun s ↦ phi s / Real.sqrt (1 - s ^ 2))
          ((phi' t * Real.sqrt (1 - t ^ 2) - phi t * (-t / Real.sqrt (1 - t ^ 2))) /
            Real.sqrt (1 - t ^ 2) ^ 2) (Icc 0 x) t :=
        ((hderiv t ht_ico).mono hsub).fun_div
          (h_sqrt_deriv t ht_ico).hasDerivWithinAt hs.ne'
      refine (hexp.hasDerivWithinAt.fun_mul hdiv).congr_deriv ?_
      dsimp only [Q']
      have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hpos.le
      field_simp [hs.ne']
      rw [hsq]
      field_simp [hpos.ne', hs.ne']
      ring
    have hQ_cont : ContinuousOn Q (Icc 0 x) := fun t ht ↦ (hQ_deriv t ht).continuousWithinAt
    let B : ℝ → ℝ := fun t ↦ l2 / (l2 - l1) * Real.exp ((l2 - l1) * Real.artanh t)
    let B' : ℝ → ℝ := fun t ↦ l2 / (1 - t ^ 2) * Real.exp ((l2 - l1) * Real.artanh t)
    have hB_deriv : ∀ t ∈ Ico 0 1, HasDerivAt B (B' t) t := by
      intro t ht
      have hpos := h1_sub_pos t ht
      have hmem : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
      have hl21_ne : l2 - l1 ≠ 0 := by dsimp [l1, l2]; linarith
      refine ((((hasDerivAt_artanh hmem).const_mul (l2 - l1)).exp).const_mul
        (l2 / (l2 - l1))).congr_deriv ?_
      dsimp only [B']
      field_simp [hl21_ne, hpos.ne']
    have hdiff_anti : AntitoneOn (fun t ↦ Q t - B t) (Icc 0 x) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 x)
        (hQ_cont.sub (fun t ht ↦ (hB_deriv t (hsub ht)).continuousAt.continuousWithinAt))
      · intro t ht
        have ht_ico := hsub (interior_subset ht)
        exact ((hQ_deriv t (interior_subset ht)).fun_sub
          (hB_deriv t ht_ico).hasDerivWithinAt).mono interior_subset
      · intro t ht
        have ht_ico := hsub (interior_subset ht)
        have hpos := h1_sub_pos t ht_ico
        have hE := hE_le ht_ico
        have hE' : Real.sqrt (1 - t ^ 2) * phi' t + (t + l2) / Real.sqrt (1 - t ^ 2) * phi t ≤
            l2 * Real.exp (-l1 * Real.artanh t) := by
          have := mul_le_mul_of_nonneg_left hE (Real.exp_pos (-(l1 * Real.artanh t))).le
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
            ← neg_mul, mul_comm _ l2] at this
          exact this
        have hfac_pos : 0 ≤ Real.exp (l2 * Real.artanh t) / (1 - t ^ 2) :=
          div_nonneg (Real.exp_pos _).le hpos.le
        have hQ'_le : Q' t ≤ B' t := by
          calc Q' t ≤ Real.exp (l2 * Real.artanh t) / (1 - t ^ 2) *
                (l2 * Real.exp (-l1 * Real.artanh t)) :=
                mul_le_mul_of_nonneg_left hE' hfac_pos
            _ = l2 / (1 - t ^ 2) * (Real.exp (l2 * Real.artanh t) *
                  Real.exp (-l1 * Real.artanh t)) := by ring
            _ = B' t := by
                dsimp only [B']
                rw [← Real.exp_add]
                congr 2
                ring
        linarith
    have hQB : Q x - B x ≤ Q 0 - B 0 :=
      hdiff_anti (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1) hx.1
    have hQ0 : Q 0 = 1 := by simp [Q, hphi0]
    have hB0 : B 0 = l2 / (l2 - l1) := by simp [B]
    have hl21 : l2 - l1 = -2 * c := by dsimp [l1, l2]; ring
    have hl2_neg_div : l2 / (l2 - l1) = (c + a) / (2 * c) := by
      rw [hl21]; dsimp [l2]; field_simp [hc_pos.ne']; ring
    have hBx : B x = (c + a) / (2 * c) * Real.exp (-2 * c * Real.artanh x) := by
      dsimp only [B]; rw [hl2_neg_div, hl21]
    have h_artanh_nn : 0 ≤ Real.artanh x := Real.artanh_nonneg hx.1
    have hexp_le_one : Real.exp (-2 * c * Real.artanh x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hc_pos, h_artanh_nn])
    have hca_nn : 0 ≤ (c + a) / (2 * c) := by positivity
    have hQ_le_one : Q x ≤ 1 := by
      calc Q x ≤ 1 - B 0 + B x := by linarith [hQB, hQ0]
        _ = (c - a) / (2 * c) + (c + a) / (2 * c) * Real.exp (-2 * c * Real.artanh x) := by
            rw [hB0, hl2_neg_div, hBx]; field_simp [hc_pos.ne']; ring
        _ ≤ (c - a) / (2 * c) + (c + a) / (2 * c) * 1 := by gcongr
        _ = 1 := by field_simp [hc_pos.ne']; ring
    have hs := hsqrt_pos x hx
    have hphi_le_exp : phi x ≤ Real.sqrt (1 - x ^ 2) * Real.exp ((a + c) * Real.artanh x) := by
      have hmul := mul_le_mul_of_nonneg_left hQ_le_one (Real.exp_pos (-(l2 * Real.artanh x))).le
      have h1 : Real.exp (-(l2 * Real.artanh x)) * Q x = phi x / Real.sqrt (1 - x ^ 2) := by
        dsimp only [Q]
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [h1, mul_one] at hmul
      have h2 : -(l2 * Real.artanh x) = (a + c) * Real.artanh x := by dsimp [l2]; ring
      rw [h2] at hmul
      rw [div_le_iff₀ hs] at hmul
      linarith [mul_comm (Real.exp ((a + c) * Real.artanh x)) (Real.sqrt (1 - x ^ 2))]
    have hx_ioo : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have h1px_pos : 0 < 1 + x := by linarith [hx.1]
    have h1mx_pos : 0 < 1 - x := by linarith [hx.2]
    set p : ℝ := (1 + x) / (1 - x)
    have hp_pos : 0 < p := div_pos h1px_pos h1mx_pos
    have hexp_rpow : Real.exp ((a + c) * Real.artanh x) = p ^ ((a + c) / 2) := by
      have h_ea : Real.exp (Real.artanh x) = Real.sqrt p := Real.exp_artanh hx_ioo
      rw [Real.sqrt_eq_rpow] at h_ea
      calc Real.exp ((a + c) * Real.artanh x)
          = (Real.exp (Real.artanh x)) ^ (a + c) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
        _ = (p ^ (1 / 2 : ℝ)) ^ (a + c) := by rw [h_ea]
        _ = p ^ ((a + c) / 2) := by
            rw [← Real.rpow_mul hp_pos.le]; congr 1; ring
    have hsqrt_rpow : Real.sqrt (1 - x ^ 2) = (1 + x) * p ^ (-(1 / 2 : ℝ)) := by
      have hsq_eq : ((1 + x) * p ^ (-(1 / 2 : ℝ))) ^ 2 = 1 - x ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (p ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hp_pos.le]
        norm_num
        rw [Real.rpow_neg_one]
        dsimp only [p]
        field_simp [h1px_pos.ne']
        ring
      have h_nn : 0 ≤ (1 + x) * p ^ (-(1 / 2 : ℝ)) := by positivity
      rw [← hsq_eq, Real.sqrt_sq h_nn]
    calc phi x ≤ Real.sqrt (1 - x ^ 2) * Real.exp ((a + c) * Real.artanh x) := hphi_le_exp
      _ = ((1 + x) * p ^ (-(1 / 2 : ℝ))) * p ^ ((a + c) / 2) := by
          rw [hexp_rpow, hsqrt_rpow]
      _ = (1 + x) * (p ^ (-(1 / 2 : ℝ)) * p ^ ((a + c) / 2)) := by ring
      _ = (1 + x) * p ^ ((a + c - 1) / 2) := by
          rw [← Real.rpow_add hp_pos]; congr 2; ring
  have h_phi_bound2 : phi x ≤ 2 * ((1 + x) / (1 - x)) ^ ((a + c - 1) / 2) :=
    h_phi_bound.trans (mul_le_mul_of_nonneg_right (by linarith [hx.2])
      (Real.rpow_nonneg (div_nonneg (by linarith [hx.1]) (by linarith [hx.2])) _))
  refine ⟨h_deriv_bound, h_phi_bound, h_phi_bound2, ?_⟩
  have hpos := h1_sub_pos x hx
  have hac_nn : 0 ≤ (a + c) / (1 - x ^ 2) := div_nonneg (by positivity) hpos.le
  calc phi' x ≤ (a + c) / (1 - x ^ 2) * phi x := h_deriv_bound
    _ ≤ (a + c) / (1 - x ^ 2) * (2 * ((1 + x) / (1 - x)) ^ ((a + c - 1) / 2)) :=
        mul_le_mul_of_nonneg_left h_phi_bound2 hac_nn
    _ = 2 * (a + c) / (1 - x ^ 2) * ((1 + x) / (1 - x)) ^ ((a + c - 1) / 2) := by ring

/-- **Growth comparison on `[0, 1)` (classical twice-differentiable within `[0, 1)` form)**: if
`h` is nonnegative on `[0, 1)` with `h 0 = 1`, `h' 0 = 0`, and
`h'' x ≤ 2 * a / (1 - x ^ 2) * h' x + b / (1 - x ^ 2) ^ 2 * h x` on `[0, 1)` for `0 ≤ a, b`,
then for `c = √(1 + b + a^2)` and all `x ∈ [0, 1)`, the gradient and growth bounds hold. -/
theorem ode_growth_comparison_hasDerivWithinAt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {h h' h'' : ℝ → ℝ}
    (hd1 : ∀ x ∈ Set.Ico 0 1, HasDerivWithinAt h (h' x) (Set.Ico 0 1) x)
    (hd2 : ∀ x ∈ Set.Ico 0 1, HasDerivWithinAt h' (h'' x) (Set.Ico 0 1) x)
    (hnonneg : ∀ x ∈ Set.Ico 0 1, 0 ≤ h x)
    (hh0 : h 0 = 1) (hh'0 : h' 0 = 0)
    (hineq : ∀ x ∈ Set.Ico 0 1,
      h'' x ≤ 2 * a / (1 - x ^ 2) * h' x + b / (1 - x ^ 2) ^ 2 * h x)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    let c := Real.sqrt (1 + b + a ^ 2)
    h' x ≤ (a + c) / (1 - x ^ 2) * h x ∧
      h x ≤ (1 + x) * ((1 + x) / (1 - x)) ^ ((a + c - 1) / 2) ∧
      h x ≤ 2 * ((1 + x) / (1 - x)) ^ ((a + c - 1) / 2) ∧
      h' x ≤ 2 * (a + c) / (1 - x ^ 2) * ((1 + x) / (1 - x)) ^ ((a + c - 1) / 2) := by
  have hh_cont : ContinuousOn h (Ico 0 1) := fun t ht ↦ (hd1 t ht).continuousWithinAt
  have hh'_cont : ContinuousOn h' (Ico 0 1) := fun t ht ↦ (hd2 t ht).continuousWithinAt
  let R : ℝ → ℝ := fun τ ↦ 2 * a / (1 - τ ^ 2) * h' τ + b / (1 - τ ^ 2) ^ 2 * h τ
  have h1_sub_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < 1 - t ^ 2 := fun t ht ↦ by nlinarith [ht.1, ht.2]
  have hR_cont : ContinuousOn R (Ico 0 1) := by
    refine ((continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
      fun t ht ↦ (h1_sub_pos t ht).ne').mul hh'_cont).add ?_
    exact (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
      fun t ht ↦ pow_ne_zero 2 (h1_sub_pos t ht).ne').mul hh_cont
  refine ode_growth_comparison_integral ha hb hh'_cont hd1 hnonneg hh0 hh'0 ?_ hx
  intro t₁ t₂ ht₁ h12 ht₂
  have hsub : Icc t₁ t₂ ⊆ Ico 0 1 := fun s hs ↦ ⟨ht₁.trans hs.1, hs.2.trans_lt ht₂⟩
  have hR_sub : ContinuousOn R (Icc t₁ t₂) := hR_cont.mono hsub
  let IR : ℝ → ℝ := fun t ↦ ∫ τ in t₁..t, R τ
  have hIR_deriv : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt IR (R t) (Icc t₁ t₂) t := by
    intro t ht
    have hint : IntervalIntegrable R volume t₁ t :=
      (hR_sub.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hfact : Fact (t ∈ Icc t₁ t₂) := ⟨ht⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right hint
      (hR_sub.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hR_sub t ht)
  have hdiff_anti : AntitoneOn (fun t ↦ h' t - IR t) (Icc t₁ t₂) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂)
      ((hh'_cont.mono hsub).sub fun t ht ↦ (hIR_deriv t ht).continuousWithinAt)
    · intro t ht
      exact (((hd2 t (hsub (interior_subset ht))).mono hsub).mono interior_subset).fun_sub
        ((hIR_deriv t (interior_subset ht)).mono interior_subset)
    · intro t ht
      have ht_ico := hsub (interior_subset ht)
      exact sub_nonpos.mpr (hineq t ht_ico)
  have hstep := hdiff_anti (left_mem_Icc.mpr h12) (right_mem_Icc.mpr h12) h12
  dsimp only [IR] at hstep
  rw [intervalIntegral.integral_same] at hstep
  linarith

/-- **Growth comparison on `[0, 1)` (`deriv` form)**: if `h : ℝ → ℝ` is twice differentiable on
`[0, 1)`, nonnegative on `[0, 1)`, satisfies `h 0 = 1`, `deriv h 0 = 0`, and
`deriv (deriv h) x ≤ 2 * a / (1 - x ^ 2) * deriv h x + b / (1 - x ^ 2) ^ 2 * h x` on `[0, 1)`
for `0 ≤ a, b`, then the gradient and growth bounds hold for all `x ∈ [0, 1)`. -/
theorem ode_growth_comparison_deriv {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {h : ℝ → ℝ}
    (hd1 : ∀ x ∈ Set.Ico 0 1, DifferentiableAt ℝ h x)
    (hd2 : ∀ x ∈ Set.Ico 0 1, DifferentiableAt ℝ (deriv h) x)
    (hnonneg : ∀ x ∈ Set.Ico 0 1, 0 ≤ h x)
    (hh0 : h 0 = 1) (hh'0 : deriv h 0 = 0)
    (hineq : ∀ x ∈ Set.Ico 0 1,
      deriv (deriv h) x ≤ 2 * a / (1 - x ^ 2) * deriv h x + b / (1 - x ^ 2) ^ 2 * h x)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    let c := Real.sqrt (1 + b + a ^ 2)
    deriv h x ≤ (a + c) / (1 - x ^ 2) * h x ∧
      h x ≤ (1 + x) * ((1 + x) / (1 - x)) ^ ((a + c - 1) / 2) ∧
      h x ≤ 2 * ((1 + x) / (1 - x)) ^ ((a + c - 1) / 2) ∧
      deriv h x ≤ 2 * (a + c) / (1 - x ^ 2) * ((1 + x) / (1 - x)) ^ ((a + c - 1) / 2) :=
  ode_growth_comparison_hasDerivWithinAt ha hb
    (fun t ht ↦ (hd1 t ht).hasDerivAt.hasDerivWithinAt)
    (fun t ht ↦ (hd2 t ht).hasDerivAt.hasDerivWithinAt)
    hnonneg hh0 hh'0 hineq hx

end GrowthComparison

end Papers.arxiv_2208_06934

end
