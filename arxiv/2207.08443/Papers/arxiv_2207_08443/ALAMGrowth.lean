module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Arnold, C. Coine, "Growth rate of
   eventually positive Kreiss bounded $C_0$-semigroups on $L^p$ and $\mathcal{C}(K)$",
   arXiv:2207.08443, https://arxiv.org/abs/2207.08443, DOI:
   https://doi.org/10.1007/s00028-022-00860-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08443.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_2207_08443.ResolventIntegral
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Normed.Module.Dual.Complexification
import TauCeti.Analysis.Normed.Module.Dual.Functoriality

/-!
# Growth Rate of Eventually Positive Kreiss Bounded Semigroups on `AL`- and `AM`-Spaces

This module formalizes Section 4 of `arXiv:2207.08443` (L. Arnold and C. Coine, *Growth rate of
eventually positive Kreiss bounded $C_0$-semigroups on $L^p$ and $\mathcal{C}(K)$*, J. Evol. Equ.
2022), proved under standard Lean axioms:

1. **General integral-to-norm semigroup estimate**:
   `norm_semigroup_isBigO_mul_exp_neg_integral`.
2. **Continuous and discrete `(AL)`-space and $L^1$ polynomial-improvement bounds**:
   `real_al_growth_of_cesaroBounded`, `real_al_discrete_growth_of_cesaroBounded`,
   `maintheorem_al_growth_of_cesaroBounded`, `maintheorem_al_growth`, `maintheorem_l1_growth`,
   `maintheorem_al_discrete_growth_of_cesaroBounded`, `maintheorem_al_discrete_growth`,
   `maintheorem_l1_discrete_growth`.
3. **Continuous `(AM)`-space and $\mathcal{C}(K)$ bounds via duality**:
   `maintheorem_am_growth_of_cesaroBounded`, `maintheorem_am_growth`,
   `maintheorem_continuousMap_growth`.

## Main declarations

- `Papers.arxiv_2207_08443.norm_semigroup_isBigO_mul_exp_neg_integral`
- `Papers.arxiv_2207_08443.real_al_growth_of_cesaroBounded`
- `Papers.arxiv_2207_08443.real_al_discrete_growth_of_cesaroBounded`
- `Papers.arxiv_2207_08443.maintheorem_al_growth_of_cesaroBounded`
- `Papers.arxiv_2207_08443.maintheorem_al_growth`
- `Papers.arxiv_2207_08443.maintheorem_l1_growth`
- `Papers.arxiv_2207_08443.maintheorem_al_discrete_growth_of_cesaroBounded`
- `Papers.arxiv_2207_08443.maintheorem_al_discrete_growth`
- `Papers.arxiv_2207_08443.maintheorem_l1_discrete_growth`
- `Papers.arxiv_2207_08443.maintheorem_am_growth_of_cesaroBounded`
- `Papers.arxiv_2207_08443.maintheorem_am_growth`
- `Papers.arxiv_2207_08443.maintheorem_continuousMap_growth`

## Source correspondence

In `main.tex` (`arXiv:2207.08443`):
-  (`main.tex:618-656`): `norm_semigroup_isBigO_mul_exp_neg_integral`.
-  (`main.tex:607-614`, `658-678`):
  `maintheorem_al_growth_of_cesaroBounded`, `maintheorem_al_growth`, `maintheorem_l1_growth`.
-  (`main.tex:688-694`):
  `maintheorem_al_discrete_growth_of_cesaroBounded`, `maintheorem_al_discrete_growth`,
  `maintheorem_l1_discrete_growth`.
-  (`main.tex:697-702`):
  `real_al_growth_of_cesaroBounded`, `real_al_discrete_growth_of_cesaroBounded`.
-  (`main.tex:710-752`):
  `maintheorem_am_growth_of_cesaroBounded`, `maintheorem_am_growth`,
  `maintheorem_continuousMap_growth`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08443

open Asymptotics Filter MeasureTheory Set Topology
open scoped ENNReal NNReal
open TauCeti.Semigroups

/-! ### 1. Cuny Discrete Sequence Lemma and General Semigroup Growth Estimate -/

section GeneralEstimate

private lemma inv_intervalIntegrable {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Ici 1))
    (hf_pos : ∀ t : ℝ, 1 ≤ t → 0 < f t) {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ ↦ (f s)⁻¹) volume a b := by
  have hanti : AntitoneOn (fun s : ℝ ↦ (f s)⁻¹) (Ici 1) := fun x hx y hy hxy ↦
    inv_anti₀ (hf_pos x hx) (hf_mono hx hy hxy)
  exact (hanti.mono (by rw [uIcc_of_le hab]; exact fun x hx ↦ ha.trans hx.1)).intervalIntegrable

private lemma cuny_discrete_sequence_bound {a : ℕ → ℝ} {f : ℝ → ℝ} {C₀ : ℝ}
    (ha_pos : ∀ k : ℕ, 1 ≤ k → 0 < a k) (hf_mono : MonotoneOn f (Ici 1))
    (hf_pos : ∀ t : ℝ, 1 ≤ t → 0 < f t)
    (hbound : ∀ n : ℕ, 1 ≤ n →
      a (n + 1) * ∑ i ∈ Finset.Icc 1 (n + 1), (a i)⁻¹ ≤ C₀ * f n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
      a n ≤ (C * a 1) * f ((n - 1 : ℕ) : ℝ) *
        Real.exp (-(∫ s in (2 : ℝ)..(n : ℝ), (f s)⁻¹) / C) := by
  let C : ℝ := max C₀ (max (2 / f 1) 1)
  have hC1 : 1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  have hC₀_le : C₀ ≤ C := le_max_left _ _
  let S : ℕ → ℝ := fun m ↦ ∑ i ∈ Finset.Icc 1 m, (a i)⁻¹
  have hS_pos : ∀ m : ℕ, 1 ≤ m → 0 < S m := fun m hm ↦
    Finset.sum_pos (fun i hi ↦ inv_pos.mpr (ha_pos i (Finset.mem_Icc.mp hi).1))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  have hS1 : S 1 = (a 1)⁻¹ := by simp [S]
  have hstep : ∀ m : ℕ, 1 ≤ m → S m * Real.exp ((f (m : ℝ))⁻¹ / C) ≤ S (m + 1) := fun m hm ↦ by
    have hfm_pos : 0 < f (m : ℝ) := hf_pos (m : ℝ) (by exact_mod_cast hm)
    have hSm_diff : S (m + 1) - S m = (a (m + 1))⁻¹ := by
      dsimp [S]; rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), add_sub_cancel_left]
    have ha_inv_ge : S (m + 1) / (C * f (m : ℝ)) ≤ (a (m + 1))⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (ha_pos (m + 1) (by omega)), div_mul_eq_mul_div,
        div_le_one (mul_pos hC_pos hfm_pos), mul_comm]
      exact (hbound m hm).trans (mul_le_mul_of_nonneg_right hC₀_le hfm_pos.le)
    have h1 : S m ≤ S (m + 1) * (-(1 / (C * f (m : ℝ))) + 1) := by
      linarith [hSm_diff ▸ ha_inv_ge, show S (m + 1) * (-(1 / (C * f (m : ℝ))) + 1) =
        S (m + 1) - S (m + 1) / (C * f (m : ℝ)) by ring]
    have hSm_le := h1.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
      (hS_pos (m + 1) (by omega)).le)
    rw [show -(1 / (C * f (m : ℝ))) = -((f (m : ℝ))⁻¹ / C) by field_simp, Real.exp_neg] at hSm_le
    have h2 := mul_le_mul_of_nonneg_right hSm_le (Real.exp_pos ((f (m : ℝ))⁻¹ / C)).le
    rwa [mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one] at h2
  have hS_lower : ∀ n : ℕ, 1 ≤ n →
      S 1 * Real.exp ((∑ k ∈ Finset.Icc 1 (n - 1), (f (k : ℝ))⁻¹) / C) ≤ S n := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
        have hsum_split : ∑ k ∈ Finset.Icc 1 ((n + 1) - 1), (f (k : ℝ))⁻¹ =
            (∑ k ∈ Finset.Icc 1 (n - 1), (f (k : ℝ))⁻¹) + (f (n : ℝ))⁻¹ := by
          have heq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
          rw [Nat.add_sub_cancel]
          conv_lhs => rw [heq, Finset.sum_Icc_succ_top (by omega : 1 ≤ (n - 1) + 1), ← heq]
        rw [hsum_split, add_div, Real.exp_add, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le).trans (hstep n hn)
  have hint_le_sum : ∀ m : ℕ, ∫ s in (2 : ℝ)..((m + 2 : ℕ) : ℝ), (f s)⁻¹ ≤
      ∑ k ∈ Finset.Icc 2 (m + 1), (f (k : ℝ))⁻¹ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
        have hm2_ge1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 2)
        have hm2_le : ((m + 2 : ℕ) : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m + 2 ≤ m + 3)
        have hstep_int : ∫ s in ((m + 2 : ℕ) : ℝ)..((m + 3 : ℕ) : ℝ), (f s)⁻¹ ≤
            (f (((m + 2 : ℕ) : ℝ)))⁻¹ := by
          have h1 := intervalIntegral.integral_mono_on hm2_le
            (inv_intervalIntegrable hf_mono hf_pos hm2_ge1 hm2_le) intervalIntegrable_const
            fun s hs ↦ inv_anti₀ (hf_pos _ hm2_ge1) (hf_mono hm2_ge1 (hm2_ge1.trans hs.1) hs.1)
          rwa [intervalIntegral.integral_const, smul_eq_mul,
            show ((m + 3 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) = 1 by push_cast; ring, one_mul] at h1
        rw [show m + 1 + 2 = m + 3 by omega, (intervalIntegral.integral_add_adjacent_intervals
          (inv_intervalIntegrable hf_mono hf_pos (by norm_num)
            (by exact_mod_cast (by omega : 2 ≤ m + 2)))
          (inv_intervalIntegrable hf_mono hf_pos hm2_ge1 hm2_le)).symm,
          Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 2)]
        exact add_le_add ih hstep_int
  refine ⟨C, hC1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hS_upper : a n * S n ≤ C * f ((n - 1 : ℕ) : ℝ) := by
    have hf_nm1 : 0 < f ((n - 1 : ℕ) : ℝ) := hf_pos _ (by exact_mod_cast (by omega : 1 ≤ n - 1))
    simpa only [Nat.sub_add_cancel hn1] using
      (hbound (n - 1) (by omega)).trans (mul_le_mul_of_nonneg_right hC₀_le hf_nm1.le)
  have hint_n_le : ∫ s in (2 : ℝ)..(n : ℝ), (f s)⁻¹ ≤
      ∑ k ∈ Finset.Icc 1 (n - 1), (f (k : ℝ))⁻¹ := by
    have h1 := hint_le_sum (n - 2)
    rw [show (n - 2) + 1 = n - 1 by omega, show (n - 2) + 2 = n by omega] at h1
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_left (by omega)) fun k hk _ ↦
        inv_nonneg.mpr (hf_pos _ (by exact_mod_cast (Finset.mem_Icc.mp hk).1)).le)
  have hS_exp_le : S 1 * Real.exp ((∫ s in (2 : ℝ)..(n : ℝ), (f s)⁻¹) / C) ≤ S n :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hint_n_le
      hC_pos.le)) (hS_pos 1 le_rfl).le).trans (hS_lower n hn1)
  have hdiv : a n ≤ (C * f ((n - 1 : ℕ) : ℝ)) /
      (S 1 * Real.exp ((∫ s in (2 : ℝ)..(n : ℝ), (f s)⁻¹) / C)) :=
    (le_div_iff₀ (mul_pos (hS_pos 1 le_rfl) (Real.exp_pos _))).mpr
      ((mul_le_mul_of_nonneg_left hS_exp_le (ha_pos n hn1).le).trans hS_upper)
  refine hdiv.trans_eq ?_
  rw [hS1, neg_div, Real.exp_neg]; field_simp

/-- General integral-to-norm growth rate estimate for $C_0$-semigroups:
if a $C_0$-semigroup `S` on a real Banach space `X` satisfies
$\int_0^t \|S_s x\|\,\mathrm{d}s \le K_x f(t) \|x\|$ for all $t \ge 1$ with an increasing
positive function $f \colon [1, \infty) \to (0, \infty)$, then there exists $C \ge 1$ such that
$\|S_t\| = O\bigl(f(t) \exp(-\int_2^t f(s)^{-1}\,\mathrm{d}s / C)\bigr)$ as $t \to \infty$. -/
theorem norm_semigroup_isBigO_mul_exp_neg_integral {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : StronglyContinuousSemigroup X) (f : ℝ → ℝ)
    (hf_mono : MonotoneOn f (Ici 1)) (hf_pos : ∀ t : ℝ, 1 ≤ t → 0 < f t)
    (hint : ∀ x : X, ∃ Kx : ℝ, 0 < Kx ∧ ∀ t : ℝ, 1 ≤ t →
      ∫ s in (0 : ℝ)..t, ‖S.realOperator s x‖ ≤ Kx * f t * ‖x‖) :
    ∃ C : ℝ, 1 ≤ C ∧
      (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop]
        (fun t : ℝ ↦ f t * Real.exp (-(∫ s in (2 : ℝ)..t, (f s)⁻¹) / C)) := by
  by_cases hzero : ∃ k : ℕ, ‖S.realOperator (k : ℝ)‖ = 0
  · obtain ⟨k, hk⟩ := hzero
    refine ⟨1, le_rfl, IsBigO.of_bound 1 (eventually_atTop.mpr ⟨max (k : ℝ) 2, fun t ht ↦ ?_⟩)⟩
    have hkt : (k : ℝ) ≤ t := (le_max_left _ _).trans ht
    have hSt : ‖S.realOperator t‖ = 0 := by
      have hdecomp : S.realOperator t =
          (S.realOperator (t - k)).comp (S.realOperator (k : ℝ)) := by
        rw [← S.realOperator_add (t - k) k (sub_nonneg.mpr hkt) (Nat.cast_nonneg k), sub_add_cancel]
      simp [hdecomp, norm_eq_zero.mp hk]
    have hrhs_pos : 0 ≤ f t * Real.exp (-(∫ s in (2 : ℝ)..t, (f s)⁻¹) / 1) :=
      mul_nonneg (hf_pos t (by linarith [le_max_right (k : ℝ) 2])).le (Real.exp_pos _).le
    rw [hSt, norm_zero, one_mul, Real.norm_of_nonneg hrhs_pos]
    exact hrhs_pos
  · push Not at hzero
    have ha_pos : ∀ k : ℕ, 0 < ‖S.realOperator (k : ℝ)‖ := fun k ↦
      (norm_nonneg _).lt_of_ne' (hzero k)
    obtain ⟨ω, M₀, hb⟩ := S.existsGrowthBound
    let M : ℝ := max (M₀ * Real.exp (max ω 0 * 2)) 1
    have hM1 : 1 ≤ M := le_max_right _ _
    have hM_pos : 0 < M := zero_lt_one.trans_le hM1
    have hM_bound : ∀ u : ℝ, 0 ≤ u → u ≤ 2 → ‖S.realOperator u‖ ≤ M := fun u hu0 hu2 ↦
      (hb.norm_le_mul_exp_max_zero_mul_of_le hu0 hu2).trans (le_max_left _ _)
    let A_op : {n : ℕ // 1 ≤ n} → X →L[ℝ] X := fun n ↦
      ((f (n.1 : ℝ))⁻¹ * ∑ i ∈ Finset.range n.1, ‖S.realOperator (i : ℝ)‖⁻¹) •
        S.realOperator ((n.1 + 1 : ℕ) : ℝ)
    have hpoint : ∀ x : X, ∃ Mx : ℝ, ∀ n : {n : ℕ // 1 ≤ n}, ‖A_op n x‖ ≤ Mx := by
      intro x
      obtain ⟨Kx, _, hKx⟩ := hint x
      refine ⟨M * Kx * ‖x‖, fun ⟨n, hn⟩ ↦ ?_⟩
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hfn_pos : 0 < f (n : ℝ) := hf_pos (n : ℝ) hn1
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range n, ‖S.realOperator (i : ℝ)‖⁻¹ :=
        Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)
      have hmin : ∀ k : ℕ, ∃ t_k ∈ Icc (k : ℝ) ((k : ℝ) + 1),
          IsMinOn (fun s : ℝ ↦ ‖S.realOperator s x‖) (Icc (k : ℝ) ((k : ℝ) + 1)) t_k :=
        fun k ↦ isCompact_Icc.exists_isMinOn ⟨(k : ℝ), le_rfl, by linarith⟩
          ((S.continuous_realOperator_apply x).norm.continuousOn)
      choose t_min ht_min_mem ht_min_isMin using hmin
      have hterm_le : ∀ i ∈ Finset.range n,
          ‖S.realOperator (i : ℝ)‖⁻¹ * ‖S.realOperator ((n + 1 : ℕ) : ℝ) x‖ ≤
            M * ‖S.realOperator (t_min (n - 1 - i)) x‖ := fun i hi ↦ by
        let k : ℕ := n - 1 - i
        have htk_mem := ht_min_mem k
        have hki : (k : ℝ) + (i : ℝ) = (n : ℝ) - 1 := by
          exact_mod_cast (show k + i = n - 1 by have := Finset.mem_range.mp hi; omega)
        have hdiff_ge0 : 0 ≤ ((n + 1 : ℕ) : ℝ) - t_min k - (i : ℝ) := by
          push_cast; linarith [htk_mem.2]
        have hdiff_le2 : ((n + 1 : ℕ) : ℝ) - t_min k - (i : ℝ) ≤ 2 := by
          push_cast; linarith [htk_mem.1]
        have htk_nn : 0 ≤ t_min k := (Nat.cast_nonneg k).trans htk_mem.1
        have hdecomp : S.realOperator ((n + 1 : ℕ) : ℝ) x =
            S.realOperator (((n + 1 : ℕ) : ℝ) - t_min k - (i : ℝ))
              (S.realOperator (i : ℝ) (S.realOperator (t_min k) x)) := by
          rw [← S.realOperator_add_apply (i : ℝ) (t_min k) (Nat.cast_nonneg i) htk_nn,
            ← S.realOperator_add_apply _ ((i : ℝ) + t_min k) hdiff_ge0
              (add_nonneg (Nat.cast_nonneg i) htk_nn)]; ring_nf
        have hnorm_n1 : ‖S.realOperator ((n + 1 : ℕ) : ℝ) x‖ ≤
            M * (‖S.realOperator (i : ℝ)‖ * ‖S.realOperator (t_min k) x‖) := by
          rw [hdecomp]; exact ((S.realOperator _).le_opNorm _).trans
            (mul_le_mul (hM_bound _ hdiff_ge0 hdiff_le2)
              ((S.realOperator (i : ℝ)).le_opNorm _) (norm_nonneg _) hM_pos.le)
        exact (mul_le_mul_of_nonneg_left hnorm_n1 (inv_nonneg.mpr (ha_pos i).le)).trans_eq
          (by field_simp [(ha_pos i).ne']; rfl)
      have hmin_int : ∀ k : ℕ, ‖S.realOperator (t_min k) x‖ ≤
          ∫ s in (k : ℝ)..((k + 1 : ℕ) : ℝ), ‖S.realOperator s x‖ := fun k ↦ by
        have h1 : ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), ‖S.realOperator (t_min k) x‖ ≤
            ∫ s in (k : ℝ)..((k + 1 : ℕ) : ℝ), ‖S.realOperator s x‖ :=
          intervalIntegral.integral_mono_on (by push_cast; linarith) intervalIntegrable_const
            ((S.continuous_realOperator_apply x).norm.intervalIntegrable _ _)
            fun s hs ↦ ht_min_isMin k (by rw [Nat.cast_add, Nat.cast_one] at hs; exact hs)
        rwa [intervalIntegral.integral_const, smul_eq_mul,
          show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, one_mul] at h1
      have hsum_int : ∀ m : ℕ, ∑ k ∈ Finset.range m,
          ∫ s in (k : ℝ)..((k + 1 : ℕ) : ℝ), ‖S.realOperator s x‖ =
          ∫ s in (0 : ℝ)..(m : ℝ), ‖S.realOperator s x‖ := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
            rw [Finset.sum_range_succ, ihm, intervalIntegral.integral_add_adjacent_intervals
              ((S.continuous_realOperator_apply x).norm.intervalIntegrable _ _)
              ((S.continuous_realOperator_apply x).norm.intervalIntegrable _ _)]
      have hsum_bound : ∑ i ∈ Finset.range n,
          ‖S.realOperator (i : ℝ)‖⁻¹ * ‖S.realOperator ((n + 1 : ℕ) : ℝ) x‖ ≤
          M * (Kx * f (n : ℝ) * ‖x‖) :=
        (Finset.sum_le_sum hterm_le).trans <| (by
          rw [← Finset.mul_sum, Finset.sum_range_reflect (fun k ↦ ‖S.realOperator (t_min k) x‖) n]
          exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k _ ↦ hmin_int k).trans_eq
            (hsum_int n)) hM_pos.le).trans (mul_le_mul_of_nonneg_left (hKx (n : ℝ) hn1) hM_pos.le))
      change ‖((f (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, ‖S.realOperator (i : ℝ)‖⁻¹) •
        S.realOperator ((n + 1 : ℕ) : ℝ) x‖ ≤ M * Kx * ‖x‖
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hfn_pos.le) hsum_nn),
        mul_assoc, Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_left hsum_bound (inv_nonneg.mpr hfn_pos.le)).trans_eq
        (by field_simp [hfn_pos.ne'])
    obtain ⟨K', hK'⟩ := banach_steinhaus hpoint
    let K₀ : ℝ := max K' 1
    let C₀ : ℝ := K₀ + 2 * M / f 1
    have hf1_pos : 0 < f 1 := hf_pos 1 le_rfl
    have hIcc_bound : ∀ n : ℕ, 1 ≤ n →
        ‖S.realOperator ((n + 1 : ℕ) : ℝ)‖ *
          ∑ i ∈ Finset.Icc 1 (n + 1), ‖S.realOperator (i : ℝ)‖⁻¹ ≤ C₀ * f (n : ℝ) := fun n hn ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hfn_pos : 0 < f (n : ℝ) := hf_pos (n : ℝ) hn1
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range n, ‖S.realOperator (i : ℝ)‖⁻¹ :=
        Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)
      have hA_op : ‖S.realOperator ((n + 1 : ℕ) : ℝ)‖ *
          ∑ i ∈ Finset.range n, ‖S.realOperator (i : ℝ)‖⁻¹ ≤ f (n : ℝ) * K₀ := by
        have h1 := (hK' ⟨n, hn⟩).trans (le_max_left K' 1)
        change ‖((f (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, ‖S.realOperator (i : ℝ)‖⁻¹) •
          S.realOperator ((n + 1 : ℕ) : ℝ)‖ ≤ K₀ at h1
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hfn_pos.le) hsum_nn),
          mul_assoc, inv_mul_le_iff₀ hfn_pos] at h1; linarith
      have hsplit_sum : ∑ i ∈ Finset.Icc 1 (n + 1), ‖S.realOperator (i : ℝ)‖⁻¹ =
          (∑ i ∈ Finset.Icc 1 (n - 1), ‖S.realOperator (i : ℝ)‖⁻¹) +
            ‖S.realOperator (n : ℝ)‖⁻¹ + ‖S.realOperator ((n + 1 : ℕ) : ℝ)‖⁻¹ := by
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
        have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
        conv_lhs => rw [← hn_eq, Finset.sum_Icc_succ_top (by omega : 1 ≤ (n - 1) + 1), hn_eq]
      have hsub_range : ∑ i ∈ Finset.Icc 1 (n - 1), ‖S.realOperator (i : ℝ)‖⁻¹ ≤
          ∑ i ∈ Finset.range n, ‖S.realOperator (i : ℝ)‖⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hi).2; omega))
          fun _ _ _ ↦ by positivity
      have hterm_n : ‖S.realOperator ((n + 1 : ℕ) : ℝ)‖ * ‖S.realOperator (n : ℝ)‖⁻¹ ≤ M := by
        refine (mul_inv_le_iff₀ (ha_pos n)).mpr ?_
        rw [show S.realOperator ((n + 1 : ℕ) : ℝ) =
            (S.realOperator 1).comp (S.realOperator (n : ℝ)) by
          rw [← S.realOperator_add 1 n zero_le_one (Nat.cast_nonneg n)]; push_cast; ring_nf]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hM_bound 1 zero_le_one (by norm_num)) (norm_nonneg _))
      have hterm_n1 : ‖S.realOperator ((n + 1 : ℕ) : ℝ)‖ *
          ‖S.realOperator ((n + 1 : ℕ) : ℝ)‖⁻¹ ≤ M := by
        rw [mul_inv_cancel₀ (ha_pos (n + 1)).ne']; exact hM1
      have h2M_le : 2 * M ≤ (2 * M / f 1) * f (n : ℝ) :=
        (by field_simp [hf1_pos.ne'] : 2 * M = (2 * M / f 1) * f 1).trans_le
          (mul_le_mul_of_nonneg_left (hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hn1) hn1)
            (by positivity))
      have hmul_sub := mul_le_mul_of_nonneg_left hsub_range
        (norm_nonneg (S.realOperator ((n + 1 : ℕ) : ℝ)))
      rw [hsplit_sum, mul_add, mul_add]; dsimp [C₀]; linarith
    obtain ⟨C, hC1, hcuny⟩ := cuny_discrete_sequence_bound (a := fun k ↦ ‖S.realOperator (k : ℝ)‖)
      (fun k _ ↦ ha_pos k) hf_mono hf_pos hIcc_bound
    have hC_pos : 0 < C := zero_lt_one.trans_le hC1
    refine ⟨C, hC1, IsBigO.of_bound
      (M * (C * ‖S.realOperator ((1 : ℕ) : ℝ)‖) * Real.exp ((f 1)⁻¹ / C))
      (eventually_atTop.mpr ⟨2, fun t ht ↦ ?_⟩)⟩
    let n : ℕ := ⌊t⌋₊
    have hn2 : 2 ≤ n := Nat.le_floor (by exact_mod_cast ht)
    have hnt : (n : ℝ) ≤ t := Nat.floor_le (by linarith)
    have htn1 : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
    have hSn : ‖S.realOperator t‖ ≤ M * ‖S.realOperator (n : ℝ)‖ := by
      rw [show S.realOperator t = (S.realOperator (t - n)).comp (S.realOperator (n : ℝ)) by
        rw [← S.realOperator_add (t - n) n (sub_nonneg.mpr hnt) (Nat.cast_nonneg n),
          sub_add_cancel]]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hM_bound _ (sub_nonneg.mpr hnt) (by linarith)) (norm_nonneg _))
    have ht1 : (1 : ℝ) ≤ t := by linarith
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hfn_le : f ((n - 1 : ℕ) : ℝ) ≤ f t := hf_mono
      (Set.mem_Ici.mpr (by exact_mod_cast (by omega : 1 ≤ n - 1))) (Set.mem_Ici.mpr ht1)
      ((by exact_mod_cast (Nat.sub_le n 1) : ((n - 1 : ℕ) : ℝ) ≤ n).trans hnt)
    have hint_tail : ∫ s in (n : ℝ)..t, (f s)⁻¹ ≤ (f 1)⁻¹ := by
      have h1 := intervalIntegral.integral_mono_on hnt
        (inv_intervalIntegrable hf_mono hf_pos hn1_r hnt) intervalIntegrable_const
        fun s hs ↦ inv_anti₀ hf1_pos (hf_mono (Set.mem_Ici.mpr le_rfl)
          (Set.mem_Ici.mpr (hn1_r.trans hs.1)) (hn1_r.trans hs.1))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      exact h1.trans (mul_le_of_le_one_left (inv_nonneg.mpr hf1_pos.le) (by linarith))
    have hexp_le : Real.exp (-(∫ s in (2 : ℝ)..(n : ℝ), (f s)⁻¹) / C) ≤
        Real.exp ((f 1)⁻¹ / C) * Real.exp (-(∫ s in (2 : ℝ)..t, (f s)⁻¹) / C) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [(intervalIntegral.integral_add_adjacent_intervals
        (inv_intervalIntegrable hf_mono hf_pos (by norm_num) (by exact_mod_cast hn2))
        (inv_intervalIntegrable hf_mono hf_pos hn1_r hnt)).symm]
      linarith [div_le_div_of_nonneg_right hint_tail hC_pos.le,
        show -((∫ s in (2 : ℝ)..(n : ℝ), (f s)⁻¹) + ∫ s in (n : ℝ)..t, (f s)⁻¹) / C =
          -(∫ s in (2 : ℝ)..(n : ℝ), (f s)⁻¹) / C - (∫ s in (n : ℝ)..t, (f s)⁻¹) / C by ring]
    have hft_pos : 0 ≤ f t * Real.exp (-(∫ s in (2 : ℝ)..t, (f s)⁻¹) / C) :=
      mul_nonneg (hf_pos t ht1).le (Real.exp_pos _).le
    have hc1_nn : 0 ≤ C * ‖S.realOperator ((1 : ℕ) : ℝ)‖ := mul_nonneg hC_pos.le (norm_nonneg _)
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hft_pos]
    calc ‖S.realOperator t‖
        ≤ M * ‖S.realOperator (n : ℝ)‖ := hSn
      _ ≤ M * ((C * ‖S.realOperator ((1 : ℕ) : ℝ)‖) * f ((n - 1 : ℕ) : ℝ) *
            Real.exp (-(∫ s in (2 : ℝ)..(n : ℝ), (f s)⁻¹) / C)) :=
          mul_le_mul_of_nonneg_left (hcuny n hn2) hM_pos.le
      _ ≤ M * ((C * ‖S.realOperator ((1 : ℕ) : ℝ)‖) * f t *
            (Real.exp ((f 1)⁻¹ / C) * Real.exp (-(∫ s in (2 : ℝ)..t, (f s)⁻¹) / C))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hfn_le hc1_nn)
            hexp_le (Real.exp_pos _).le (mul_nonneg hc1_nn (hf_pos t ht1).le)) hM_pos.le
      _ = (M * (C * ‖S.realOperator ((1 : ℕ) : ℝ)‖) * Real.exp ((f 1)⁻¹ / C)) *
            (f t * Real.exp (-(∫ s in (2 : ℝ)..t, (f s)⁻¹) / C)) := by ring

private lemma mul_exp_neg_integral_inv_le_rpow {C : ℝ} (hC1 : 1 ≤ C) {t : ℝ} (ht : 2 ≤ t) :
    t * Real.exp (-(∫ s in (2 : ℝ)..t, s⁻¹) / C) ≤ (2 : ℝ) ^ (1 / C) * t ^ (1 - 1 / (C + 1)) := by
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  have ht_pos : 0 < t := by linarith
  have hexp_eq : t * Real.exp (-(∫ s in (2 : ℝ)..t, s⁻¹) / C) =
      (2 : ℝ) ^ (1 / C) * t ^ (1 - 1 / C) := by
    rw [integral_inv_of_pos (by norm_num) ht_pos, Real.log_div ht_pos.ne' (by norm_num),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos ht_pos]
    conv_lhs => arg 1; rw [← Real.exp_log ht_pos]
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hle_exp : 1 / (C + 1) ≤ 1 / C := one_div_le_one_div_of_le hC_pos (by linarith)
  rw [hexp_eq]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    (Real.rpow_nonneg (by norm_num) _)

private lemma isBigO_rpow_of_integral_bound {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (S : StronglyContinuousSemigroup X)
    (hint : ∀ x : X, ∃ Kx : ℝ, 0 < Kx ∧ ∀ t : ℝ, 1 ≤ t →
      ∫ s in (0 : ℝ)..t, ‖S.realOperator s x‖ ≤ Kx * t * ‖x‖) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t ^ (1 - ε)) := by
  obtain ⟨C, hC1, hbigO⟩ := norm_semigroup_isBigO_mul_exp_neg_integral S (fun t ↦ t)
    monotoneOn_id (fun _ ht ↦ zero_lt_one.trans_le ht) hint
  refine ⟨1 / (C + 1), by positivity, (div_lt_one (by linarith)).mpr (by linarith),
    hbigO.trans <| IsBigO.of_bound ((2 : ℝ) ^ (1 / C)) (eventually_atTop.mpr ⟨2, fun t ht ↦ ?_⟩)⟩
  rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact mul_exp_neg_integral_inv_le_rpow hC1 ht

private lemma discrete_isBigO_rpow_of_sum_bound {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] (T : X →L[𝕜] X)
    (hsum : ∀ x : X, ∃ Kx : ℝ, 0 < Kx ∧ ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range n, ‖(T ^ k) x‖ ≤ Kx * (n : ℝ) * ‖x‖) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (fun n : ℕ ↦ ‖T ^ n‖) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε)) := by
  by_cases hzero : ∃ k : ℕ, ‖T ^ k‖ = 0
  · obtain ⟨k, hk⟩ := hzero
    refine ⟨1 / 2, by norm_num, by norm_num, IsBigO.of_bound 1
      (eventually_atTop.mpr ⟨max k 1, fun n hn ↦ ?_⟩)⟩
    have hTn0 : T ^ n = 0 := by
      have h1 : T ^ n = T ^ (n - k) * T ^ k := by
        rw [← pow_add, Nat.sub_add_cancel ((le_max_left _ _).trans hn)]
      rw [h1, norm_eq_zero.mp hk, mul_zero]
    rw [hTn0, norm_zero, norm_zero, one_mul]; exact norm_nonneg _
  · push Not at hzero
    have ha_pos : ∀ k : ℕ, 0 < ‖T ^ k‖ := fun k ↦ (norm_nonneg _).lt_of_ne' (hzero k)
    let A_op : {n : ℕ // 1 ≤ n} → X →L[𝕜] X := fun n ↦
      ((((n.1 : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (n.1 + 1), ‖T ^ i‖⁻¹ : ℝ)) : 𝕜) • T ^ (n.1 + 1)
    have hpoint : ∀ x : X, ∃ Mx : ℝ, ∀ n : {n : ℕ // 1 ≤ n}, ‖A_op n x‖ ≤ Mx := by
      intro x
      obtain ⟨Kx, hKx_pos, hKx⟩ := hsum x
      refine ⟨2 * Kx * ‖x‖, fun ⟨n, hn⟩ ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 (n + 1), ‖T ^ i‖⁻¹ :=
        Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)
      have hterm_le : ∀ i ∈ Finset.Icc 1 (n + 1),
          ‖T ^ i‖⁻¹ * ‖(T ^ (n + 1)) x‖ ≤ ‖(T ^ (n + 1 - i)) x‖ := fun i hi ↦ by
        have hdecomp : (T ^ (n + 1)) x = (T ^ i) ((T ^ (n + 1 - i)) x) := by
          have hpow : T ^ (n + 1) = T ^ i * T ^ (n + 1 - i) := by
            rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Icc.mp hi).2]
          rw [hpow]; rfl
        exact (inv_mul_le_iff₀ (ha_pos i)).mpr (by rw [hdecomp]; exact (T ^ i).le_opNorm _)
      have hbij : ∑ i ∈ Finset.Icc 1 (n + 1), ‖(T ^ (n + 1 - i)) x‖ =
          ∑ k ∈ Finset.range (n + 1), ‖(T ^ k) x‖ :=
        Finset.sum_bij (fun i _ ↦ n + 1 - i)
          (fun _ hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
          (fun _ hi₁ _ hi₂ heq ↦ by
            have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega)
          (fun k hk ↦ ⟨n + 1 - k, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hk; omega,
            by have := Finset.mem_range.mp hk; omega⟩, by have := Finset.mem_range.mp hk; omega⟩)
          (fun _ _ ↦ rfl)
      have hsum_bd : ∑ i ∈ Finset.Icc 1 (n + 1), ‖T ^ i‖⁻¹ * ‖(T ^ (n + 1)) x‖ ≤
          2 * Kx * (n : ℝ) * ‖x‖ := by
        have hle2n : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
          push_cast; linarith [(by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ))]
        calc ∑ i ∈ Finset.Icc 1 (n + 1), ‖T ^ i‖⁻¹ * ‖(T ^ (n + 1)) x‖
            ≤ ∑ k ∈ Finset.range (n + 1), ‖(T ^ k) x‖ :=
              (Finset.sum_le_sum hterm_le).trans_eq hbij
          _ ≤ Kx * ((n + 1 : ℕ) : ℝ) * ‖x‖ := hKx (n + 1) (by omega)
          _ ≤ Kx * (2 * (n : ℝ)) * ‖x‖ := by gcongr
          _ = 2 * Kx * (n : ℝ) * ‖x‖ := by ring
      change ‖((((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (n + 1), ‖T ^ i‖⁻¹ : ℝ) : 𝕜)) •
        (T ^ (n + 1)) x‖ ≤ 2 * Kx * ‖x‖
      rw [norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le) hsum_nn), mul_assoc, Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hn_pos.le)).trans_eq
        (by field_simp [hn_pos.ne'])
    obtain ⟨K', hK'⟩ := banach_steinhaus hpoint
    let C₀ : ℝ := max K' 1
    have hIcc_bd : ∀ n : ℕ, 1 ≤ n →
        ‖T ^ (n + 1)‖ * ∑ i ∈ Finset.Icc 1 (n + 1), ‖T ^ i‖⁻¹ ≤ C₀ * (n : ℝ) := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 (n + 1), ‖T ^ i‖⁻¹ :=
        Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)
      have hA := (hK' ⟨n, hn⟩).trans (le_max_left K' 1)
      change ‖((((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (n + 1), ‖T ^ i‖⁻¹ : ℝ) : 𝕜)) •
        (T ^ (n + 1))‖ ≤ C₀ at hA
      rw [norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hn_pos.le) hsum_nn),
        mul_assoc, inv_mul_le_iff₀ hn_pos] at hA
      linarith
    obtain ⟨C, hC1, hcuny⟩ := cuny_discrete_sequence_bound (a := fun k ↦ ‖T ^ k‖)
      (fun k _ ↦ ha_pos k) (f := fun t ↦ t) monotoneOn_id (fun _ ht ↦ zero_lt_one.trans_le ht)
      hIcc_bd
    have hC_pos : 0 < C := zero_lt_one.trans_le hC1
    refine ⟨1 / (C + 1), by positivity, (div_lt_one (by linarith)).mpr (by linarith),
      IsBigO.of_bound (C * ‖T ^ 1‖ * (2 : ℝ) ^ (1 / C)) (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)⟩
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnm1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    calc ‖T ^ n‖
        ≤ C * ‖T ^ 1‖ * ((n - 1 : ℕ) : ℝ) *
            Real.exp (-(∫ s in (2 : ℝ)..(n : ℝ), s⁻¹) / C) := hcuny n hn
      _ ≤ (C * ‖T ^ 1‖) * ((n : ℝ) * Real.exp (-(∫ s in (2 : ℝ)..(n : ℝ), s⁻¹) / C)) := by
          rw [mul_assoc (C * ‖T ^ 1‖)]; gcongr
      _ ≤ (C * ‖T ^ 1‖) * ((2 : ℝ) ^ (1 / C) * (n : ℝ) ^ (1 - 1 / (C + 1))) :=
          mul_le_mul_of_nonneg_left (mul_exp_neg_integral_inv_le_rpow hC1 hn2)
            (mul_nonneg hC_pos.le (norm_nonneg _))
      _ = (C * ‖T ^ 1‖ * (2 : ℝ) ^ (1 / C)) * (n : ℝ) ^ (1 - 1 / (C + 1)) := by ring

end GeneralEstimate

/-! ### 2. Growth Rate on Real and Complex `(AL)`-Spaces and $L^1$ -/

section ALGrowth

private lemma norm_posPart_le_of_hasSolidNorm {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] (x : E) : ‖x⁺‖ ≤ ‖x‖ :=
  (_root_.norm_le_norm_of_nonneg_of_le (posPart_nonneg x)
    (posPart_def x ▸ sup_le (le_abs_self x) (abs_nonneg x))).trans_eq (norm_abs_eq_norm x)

private lemma norm_negPart_le_of_hasSolidNorm {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] (x : E) : ‖x⁻‖ ≤ ‖x‖ :=
  (_root_.norm_le_norm_of_nonneg_of_le (negPart_nonneg x)
    (negPart_def x ▸ sup_le (neg_le_abs x) (abs_nonneg x))).trans_eq (norm_abs_eq_norm x)

private lemma norm_reCLM_le (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖TauCeti.Complexification.reCLM E‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    rw [TauCeti.Complexification.reCLM_apply, one_mul]
    exact TauCeti.Complexification.norm_re_le z

private noncomputable def reALNormFunctional (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasALNorm E] :
    StrongDual ℝ (TauCeti.Complexification E) :=
  NormedSpace.alNormFunctional.comp (TauCeti.Complexification.reCLM E)

private lemma norm_reALNormFunctional_le_one (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasALNorm E] :
    ‖reALNormFunctional E‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
    simpa only [mul_one] using mul_le_mul NormedSpace.norm_alNormFunctional_le_one
      (norm_reCLM_le E) (norm_nonneg _) zero_le_one

private lemma reALNormFunctional_apply_of_mem_nonnegCone {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasALNorm E]
    {z : TauCeti.Complexification E} (hz : z ∈ BanachLattice.nonnegCone E) :
    ‖z‖ = reALNormFunctional E z := by
  have hcz := BanachLattice.mem_nonnegCone_iff.mp hz
  have hofReal : z = TauCeti.Complexification.ofReal z.re := by ext <;> simp [hcz.1]
  conv_lhs => rw [hofReal, TauCeti.Complexification.norm_ofReal]
  dsimp [reALNormFunctional]
  rw [TauCeti.Complexification.reCLM_apply, NormedSpace.alNormFunctional_apply_of_nonneg hcz.2]

private lemma complexification_re_im_pos_decomp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    (z : TauCeti.Complexification E) :
    z = (TauCeti.Complexification.ofReal z.re⁺ - TauCeti.Complexification.ofReal z.re⁻) +
        Complex.I • (TauCeti.Complexification.ofReal z.im⁺ -
          TauCeti.Complexification.ofReal z.im⁻) ∧
      ‖z.re⁺‖ ≤ ‖z‖ ∧ ‖z.re⁻‖ ≤ ‖z‖ ∧ ‖z.im⁺‖ ≤ ‖z‖ ∧ ‖z.im⁻‖ ≤ ‖z‖ := by
  refine ⟨?_, (norm_posPart_le_of_hasSolidNorm z.re).trans (TauCeti.Complexification.norm_re_le z),
    (norm_negPart_le_of_hasSolidNorm z.re).trans (TauCeti.Complexification.norm_re_le z),
    (norm_posPart_le_of_hasSolidNorm z.im).trans (TauCeti.Complexification.norm_im_le z),
    (norm_negPart_le_of_hasSolidNorm z.im).trans (TauCeti.Complexification.norm_im_le z)⟩
  have hre : TauCeti.Complexification.ofReal z.re⁺ - TauCeti.Complexification.ofReal z.re⁻ =
      TauCeti.Complexification.ofReal z.re := by ext <;> simp [posPart_sub_negPart]
  have him : TauCeti.Complexification.ofReal z.im⁺ - TauCeti.Complexification.ofReal z.im⁻ =
      TauCeti.Complexification.ofReal z.im := by ext <;> simp [posPart_sub_negPart]
  rw [hre, him, TauCeti.Complexification.re_add_I_smul_im]

private lemma integral_norm_realOperator_le_of_cesaro_functional {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (S : StronglyContinuousSemigroup Y) (hces : IsCesaroBounded S) (ψ : StrongDual ℝ Y)
    (hψ : ‖ψ‖ ≤ 1) (z : Y) (t₀ : ℝ≥0)
    (heq : ∀ s : ℝ, (t₀ : ℝ) ≤ s → ‖S.realOperator s z‖ = ψ (S.realOperator s z)) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 1 ≤ t →
      ∫ s in (0 : ℝ)..t, ‖S.realOperator s z‖ ≤ K * t * ‖z‖ := by
  obtain ⟨C_ces, hC_ces, hces_bd⟩ := isCesaroBounded_iff_norm_integral_le.mp hces
  obtain ⟨ω, M₀, hb⟩ := S.existsGrowthBound
  let M_z : ℝ := max (M₀ * Real.exp (max ω 0 * (t₀ : ℝ))) 1
  have hMx_pos : 0 < M_z := zero_lt_one.trans_le (le_max_right _ _)
  have hnorm_le : ∀ s : ℝ, 0 ≤ s → s ≤ (t₀ : ℝ) → ‖S.realOperator s z‖ ≤ M_z * ‖z‖ :=
    fun s hs0 hst ↦ ((S.realOperator s).le_opNorm z).trans <|
      mul_le_mul_of_nonneg_right ((hb.norm_le_mul_exp_max_zero_mul_of_le hs0 hst).trans
        (le_max_left _ _)) (norm_nonneg z)
  refine ⟨C_ces + 2 * M_z, by positivity, fun t ht ↦ ?_⟩
  rcases le_or_gt t (t₀ : ℝ) with hle | hlt
  · have h1 : ∫ s in (0 : ℝ)..t, ‖S.realOperator s z‖ ≤ ∫ _ in (0 : ℝ)..t, M_z * ‖z‖ :=
      intervalIntegral.integral_mono_on (by linarith)
        ((S.continuous_realOperator_apply z).norm.intervalIntegrable 0 t) intervalIntegrable_const
        fun s hs ↦ hnorm_le s hs.1 (hs.2.trans hle)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← mul_assoc,
      mul_comm t M_z] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (by linarith)) (norm_nonneg z))
  · have hsplit : ∫ s in (0 : ℝ)..t, ‖S.realOperator s z‖ =
        (∫ s in (0 : ℝ)..(t₀ : ℝ), ‖S.realOperator s z‖) +
          ∫ s in (t₀ : ℝ)..t, ‖S.realOperator s z‖ :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((S.continuous_realOperator_apply z).norm.intervalIntegrable 0 (t₀ : ℝ))
        ((S.continuous_realOperator_apply z).norm.intervalIntegrable (t₀ : ℝ) t)).symm
    have hpart1 : ∫ s in (0 : ℝ)..(t₀ : ℝ), ‖S.realOperator s z‖ ≤ M_z * (t₀ : ℝ) * ‖z‖ := by
      have h1 : ∫ s in (0 : ℝ)..(t₀ : ℝ), ‖S.realOperator s z‖ ≤
          ∫ _ in (0 : ℝ)..(t₀ : ℝ), M_z * ‖z‖ :=
        intervalIntegral.integral_mono_on t₀.coe_nonneg
          ((S.continuous_realOperator_apply z).norm.intervalIntegrable 0 (t₀ : ℝ))
          intervalIntegrable_const fun s hs ↦ hnorm_le s hs.1 hs.2
      rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← mul_assoc,
        mul_comm (t₀ : ℝ) M_z] at h1
    have hcongr_tail : EqOn (fun s : ℝ ↦ ‖S.realOperator s z‖)
        (fun s : ℝ ↦ ψ (S.realOperator s z)) (uIcc (t₀ : ℝ) t) := fun s hs ↦ by
      rw [uIcc_of_le hlt.le] at hs; exact heq s hs.1
    have hint_sub : ∫ s in (t₀ : ℝ)..t, S.realOperator s z =
        (∫ s in (0 : ℝ)..t, S.realOperator s z) -
          ∫ s in (0 : ℝ)..(t₀ : ℝ), S.realOperator s z := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals
        ((S.continuous_realOperator_apply z).intervalIntegrable 0 (t₀ : ℝ))
        ((S.continuous_realOperator_apply z).intervalIntegrable (t₀ : ℝ) t)
    have hhead_norm := (intervalIntegral.norm_integral_le_integral_norm t₀.coe_nonneg).trans hpart1
    have hpart2 : ∫ s in (t₀ : ℝ)..t, ‖S.realOperator s z‖ ≤ (C_ces + M_z) * t * ‖z‖ := by
      rw [intervalIntegral.integral_congr hcongr_tail,
        ψ.intervalIntegral_comp_comm ((S.continuous_realOperator_apply z).intervalIntegrable _ _)]
      refine ((Real.le_norm_self _).trans ((ψ.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hψ))).trans ?_
      rw [hint_sub]
      exact (norm_sub_le _ _).trans ((add_le_add (hces_bd t (by linarith) z) hhead_norm).trans
        (by rw [show (C_ces + M_z) * t * ‖z‖ = C_ces * t * ‖z‖ + M_z * t * ‖z‖ by ring]; gcongr))
    rw [hsplit]
    exact (add_le_add hpart1 hpart2).trans (by
      rw [show (C_ces + 2 * M_z) * t * ‖z‖ = M_z * t * ‖z‖ + (C_ces + M_z) * t * ‖z‖ by ring]
      gcongr)

private lemma sum_norm_pow_le_of_discreteCesaro_functional {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace 𝕜 Y]
    (T : Y →L[𝕜] Y) (hces : IsDiscreteCesaroBounded T) (ψ : StrongDual ℝ Y) (hψ : ‖ψ‖ ≤ 1)
    (z : Y) (n₀ : ℕ) (heq : ∀ k : ℕ, n₀ ≤ k → ‖(T ^ k) z‖ = ψ ((T ^ k) z)) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range n, ‖(T ^ k) z‖ ≤ K * (n : ℝ) * ‖z‖ := by
  obtain ⟨C_ces, hC_ces, hces_bd⟩ := isDiscreteCesaroBounded_iff_forall_apply.mp hces
  let M_z : ℝ := ∑ k ∈ Finset.range n₀, ‖T ^ k‖
  have hMz_nn : 0 ≤ M_z := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨C_ces + 2 * M_z + 1, by positivity, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hnn₀ : n ≤ n₀
  · have hle : ∑ k ∈ Finset.range n, ‖(T ^ k) z‖ ≤ M_z * ‖z‖ :=
      (Finset.sum_le_sum fun k _ ↦ (T ^ k).le_opNorm z).trans <|
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnn₀)
          fun _ _ _ ↦ by positivity).trans (Finset.sum_mul _ _ _).symm.le
    exact hle.trans (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg z))
  · push Not at hnn₀
    have hsplit : ∑ k ∈ Finset.range n, ‖(T ^ k) z‖ =
        (∑ k ∈ Finset.range n₀, ‖(T ^ k) z‖) + ∑ k ∈ Finset.Ico n₀ n, ‖(T ^ k) z‖ :=
      (Finset.sum_range_add_sum_Ico _ hnn₀.le).symm
    have hhead : ∑ k ∈ Finset.range n₀, ‖(T ^ k) z‖ ≤ M_z * ‖z‖ :=
      (Finset.sum_le_sum fun k _ ↦ (T ^ k).le_opNorm z).trans (Finset.sum_mul _ _ _).symm.le
    have hcongr : ∑ k ∈ Finset.Ico n₀ n, ‖(T ^ k) z‖ =
        ψ (∑ k ∈ Finset.Ico n₀ n, (T ^ k) z) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun k hk ↦ heq k (Finset.mem_Ico.mp hk).1
    have hhead_n : M_z * ‖z‖ ≤ M_z * (n : ℝ) * ‖z‖ :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hMz_nn hn1) (norm_nonneg z)
    have htail : ∑ k ∈ Finset.Ico n₀ n, ‖(T ^ k) z‖ ≤ (C_ces + M_z) * (n : ℝ) * ‖z‖ := by
      rw [hcongr]
      refine ((Real.le_norm_self _).trans ((ψ.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hψ))).trans ?_
      rw [eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico (fun k ↦ (T ^ k) z) hnn₀.le)]
      exact (norm_sub_le _ _).trans ((add_le_add (hces_bd n hn z)
        ((norm_sum_le _ _).trans (hhead.trans hhead_n))).trans_eq (by ring))
    rw [hsplit]
    exact (add_le_add (hhead.trans hhead_n) htail).trans
      (by have : 0 ≤ (n : ℝ) * ‖z‖ := by positivity
          nlinarith)

private lemma isBigO_realOperator_similar {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (S : StronglyContinuousSemigroup Y) (e : X ≃L[ℂ] Y)
    {f : ℝ → ℝ}
    (hbigO : (fun t : ℝ ↦ ‖(S.similar (e.symm.restrictScalars' ℝ)).realOperator t‖) =O[atTop] f) :
    (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] f := by
  let eR : X ≃L[ℝ] Y := e.restrictScalars' ℝ
  refine IsBigO.trans (IsBigO.of_bound
    (‖eR.toContinuousLinearMap‖ * ‖eR.symm.toContinuousLinearMap‖)
    (Eventually.of_forall fun t ↦ ?_)) hbigO
  have hconj : S.realOperator t = eR.toContinuousLinearMap.comp
      (((S.similar (e.symm.restrictScalars' ℝ)).realOperator t).comp
        eR.symm.toContinuousLinearMap) := ContinuousLinearMap.ext fun y ↦ by
    simp [eR, StronglyContinuousSemigroup.similar_realOperator_apply]
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _), hconj]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans_eq
      (by ring)

private lemma isBigO_pow_conj {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : Y →L[𝕜] Y) (e : X ≃L[𝕜] Y) {f : ℕ → ℝ}
    (hbigO : (fun n : ℕ ↦ ‖(e.symm.conjContinuousAlgEquiv T) ^ n‖) =O[atTop] f) :
    (fun n : ℕ ↦ ‖T ^ n‖) =O[atTop] f := by
  refine IsBigO.trans (IsBigO.of_bound (‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖)
    (Eventually.of_forall fun n ↦ ?_)) hbigO
  have hconj : T ^ n = e.toContinuousLinearMap.comp
      (((e.symm.conjContinuousAlgEquiv T) ^ n).comp e.symm.toContinuousLinearMap) :=
    ContinuousLinearMap.ext fun y ↦ by
      change (T ^ n) y = e (((e.symm.conjContinuousAlgEquiv T ^ n) (e.symm y)))
      rw [← map_pow (e.symm.conjContinuousAlgEquiv) T n,
        e.symm.conjContinuousAlgEquiv_apply_apply, ContinuousLinearEquiv.symm_symm,
        e.apply_symm_apply, e.apply_symm_apply]
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _), hconj]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans_eq
      (by ring)

/-- Growth rate of an individually eventually positive Cesàro-bounded $C_0$-semigroup on a real
`(AL)`-Banach lattice: $\|S_t\| = O(t^{1 - \varepsilon})$ for some
$\varepsilon \in (0, 1)$. -/
theorem real_al_growth_of_cesaroBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasALNorm E] {S : StronglyContinuousSemigroup E}
    (hpos : IsRealIndividuallyEventuallyPositive S) (hcesaro : IsCesaroBounded S) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t ^ (1 - ε)) := by
  have hcone : ∀ {x : E}, 0 ≤ x → ∃ Kx : ℝ, 0 < Kx ∧ ∀ t : ℝ, 1 ≤ t →
      ∫ s in (0 : ℝ)..t, ‖S.realOperator s x‖ ≤ Kx * t * ‖x‖ := fun {x} hx ↦ by
    obtain ⟨t₀, ht₀⟩ := isRealIndividuallyEventuallyPositive_iff.mp hpos x hx
    refine integral_norm_realOperator_le_of_cesaro_functional S hcesaro
      NormedSpace.alNormFunctional NormedSpace.norm_alNormFunctional_le_one x t₀ fun s hs ↦ ?_
    rw [S.realOperator_def]
    exact (NormedSpace.alNormFunctional_apply_of_nonneg
      (ht₀ s.toNNReal ((Real.le_toNNReal_iff_coe_le (t₀.coe_nonneg.trans hs)).mpr hs))).symm
  refine isBigO_rpow_of_integral_bound S fun x ↦ ?_
  obtain ⟨Kp, _, hbp⟩ := hcone (posPart_nonneg x)
  obtain ⟨Kn, _, hbn⟩ := hcone (negPart_nonneg x)
  refine ⟨Kp + Kn, by positivity, fun t ht ↦ ?_⟩
  have hint_le : ∫ s in (0 : ℝ)..t, ‖S.realOperator s x‖ ≤
      (∫ s in (0 : ℝ)..t, ‖S.realOperator s x⁺‖) + ∫ s in (0 : ℝ)..t, ‖S.realOperator s x⁻‖ := by
    rw [← intervalIntegral.integral_add
      ((S.continuous_realOperator_apply x⁺).norm.intervalIntegrable 0 t)
      ((S.continuous_realOperator_apply x⁻).norm.intervalIntegrable 0 t)]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((S.continuous_realOperator_apply x).norm.intervalIntegrable 0 t)
      (((S.continuous_realOperator_apply x⁺).norm.add
        (S.continuous_realOperator_apply x⁻).norm).intervalIntegrable 0 t) fun s _ ↦ ?_
    conv_lhs => rw [← posPart_sub_negPart x, (S.realOperator s).map_sub]
    exact norm_sub_le _ _
  have hnp := norm_posPart_le_of_hasSolidNorm x
  have hnn := norm_negPart_le_of_hasSolidNorm x
  exact (hint_le.trans (add_le_add (hbp t ht) (hbn t ht))).trans (by
    rw [show (Kp + Kn) * t * ‖x‖ = Kp * t * ‖x‖ + Kn * t * ‖x‖ by ring]; gcongr)

/-- Discrete growth rate of an individually eventually positive Cesàro-bounded operator on a real
`(AL)`-Banach lattice: $\|T^n\| = O(n^{1 - \varepsilon})$ for some
$\varepsilon \in (0, 1)$. -/
theorem real_al_discrete_growth_of_cesaroBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    [HasSolidNorm E] [HasALNorm E] {T : E →L[ℝ] E}
    (hpos : IsRealDiscreteIndividuallyEventuallyPositive T)
    (hcesaro : IsDiscreteCesaroBounded T) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (fun n : ℕ ↦ ‖T ^ n‖) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε)) := by
  have hcone : ∀ {x : E}, 0 ≤ x → ∃ Kx : ℝ, 0 < Kx ∧ ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range n, ‖(T ^ k) x‖ ≤ Kx * (n : ℝ) * ‖x‖ := fun {x} hx ↦ by
    obtain ⟨n₀, hn₀⟩ := isRealDiscreteIndividuallyEventuallyPositive_iff.mp hpos x hx
    exact sum_norm_pow_le_of_discreteCesaro_functional T hcesaro NormedSpace.alNormFunctional
      NormedSpace.norm_alNormFunctional_le_one x n₀ fun k hk ↦
        (NormedSpace.alNormFunctional_apply_of_nonneg (hn₀ k hk)).symm
  refine discrete_isBigO_rpow_of_sum_bound T fun x ↦ ?_
  obtain ⟨Kp, _, hbp⟩ := hcone (posPart_nonneg x)
  obtain ⟨Kn, _, hbn⟩ := hcone (negPart_nonneg x)
  refine ⟨Kp + Kn, by positivity, fun n hn ↦ ?_⟩
  have hsum_le : ∑ k ∈ Finset.range n, ‖(T ^ k) x‖ ≤
      (∑ k ∈ Finset.range n, ‖(T ^ k) x⁺‖) + ∑ k ∈ Finset.range n, ‖(T ^ k) x⁻‖ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    conv_lhs => rw [← posPart_sub_negPart x, (T ^ k).map_sub]
    exact norm_sub_le _ _
  have hnp := norm_posPart_le_of_hasSolidNorm x
  have hnn := norm_negPart_le_of_hasSolidNorm x
  exact (hsum_le.trans (add_le_add (hbp n hn) (hbn n hn))).trans (by
    rw [show (Kp + Kn) * (n : ℝ) * ‖x‖ = Kp * (n : ℝ) * ‖x‖ + Kn * (n : ℝ) * ‖x‖ by ring]
    gcongr)

/-- Growth rate of an individually eventually positive Cesàro-bounded complex-linear $C_0$-semigroup
on the complexification of an `(AL)`-Banach lattice:
$\|S_t\| = O(t^{1 - \varepsilon})$ for some $\varepsilon \in (0, 1)$. -/
theorem maintheorem_al_growth_of_cesaroBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    [HasSolidNorm E] [HasALNorm E]
    {S : StronglyContinuousSemigroup (TauCeti.Complexification E)} (hS : S.IsComplexLinear)
    (hpos : IsIndividuallyEventuallyPositive S) (hcesaro : IsCesaroBounded S) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t ^ (1 - ε)) := by
  have hcone : ∀ {x : E}, 0 ≤ x → ∃ Kx : ℝ, 0 < Kx ∧ ∀ t : ℝ, 1 ≤ t →
      ∫ s in (0 : ℝ)..t, ‖S.realOperator s (TauCeti.Complexification.ofReal x)‖ ≤
        Kx * t * ‖x‖ := fun {x} hx ↦ by
    let z₀ := TauCeti.Complexification.ofReal x
    obtain ⟨t₀, ht₀⟩ := isIndividuallyEventuallyPositive_iff.mp hpos z₀
      (BanachLattice.ofReal_mem_nonnegCone_iff.mpr hx)
    have hbd := integral_norm_realOperator_le_of_cesaro_functional S hcesaro
      (reALNormFunctional E) (norm_reALNormFunctional_le_one E) z₀ t₀ fun s hs ↦ by
        refine reALNormFunctional_apply_of_mem_nonnegCone ?_
        rw [S.realOperator_def]
        exact ht₀ s.toNNReal ((Real.le_toNNReal_iff_coe_le (t₀.coe_nonneg.trans hs)).mpr hs)
    simpa only [z₀, TauCeti.Complexification.norm_ofReal] using hbd
  refine isBigO_rpow_of_integral_bound S fun z ↦ ?_
  obtain ⟨Ka, _, hba⟩ := hcone (posPart_nonneg z.re)
  obtain ⟨Kb, _, hbb⟩ := hcone (negPart_nonneg z.re)
  obtain ⟨Kc, _, hbc⟩ := hcone (posPart_nonneg z.im)
  obtain ⟨Kd, _, hbd⟩ := hcone (negPart_nonneg z.im)
  obtain ⟨hz_eq, hna, hnb, hnc, hnd⟩ := complexification_re_im_pos_decomp z
  refine ⟨Ka + Kb + Kc + Kd, by positivity, fun t ht ↦ ?_⟩
  set za := TauCeti.Complexification.ofReal z.re⁺
  set zb := TauCeti.Complexification.ofReal z.re⁻
  set zc := TauCeti.Complexification.ofReal z.im⁺
  set zd := TauCeti.Complexification.ofReal z.im⁻
  have hint_z : ∀ w, IntervalIntegrable (fun s : ℝ ↦ ‖S.realOperator s w‖) volume 0 t :=
    fun w ↦ (S.continuous_realOperator_apply w).norm.intervalIntegrable 0 t
  have hint_le : ∫ s in (0 : ℝ)..t, ‖S.realOperator s z‖ ≤
      ((∫ s in (0 : ℝ)..t, ‖S.realOperator s za‖) + ∫ s in (0 : ℝ)..t, ‖S.realOperator s zb‖) +
      ((∫ s in (0 : ℝ)..t, ‖S.realOperator s zc‖) + ∫ s in (0 : ℝ)..t, ‖S.realOperator s zd‖) := by
    rw [← intervalIntegral.integral_add (hint_z za) (hint_z zb),
      ← intervalIntegral.integral_add (hint_z zc) (hint_z zd),
      ← intervalIntegral.integral_add ((hint_z za).add (hint_z zb)) ((hint_z zc).add (hint_z zd))]
    refine intervalIntegral.integral_mono_on (by linarith) (hint_z z)
      (((hint_z za).add (hint_z zb)).add ((hint_z zc).add (hint_z zd))) fun s _ ↦ ?_
    conv_lhs => rw [hz_eq]
    rw [(S.realOperator s).map_add, (S.realOperator s).map_sub,
      hS.realOperator_map_smul s Complex.I, (S.realOperator s).map_sub]
    have h1 := norm_add_le (S.realOperator s za - S.realOperator s zb)
      (Complex.I • (S.realOperator s zc - S.realOperator s zd))
    rw [norm_smul, Complex.norm_I, one_mul] at h1
    exact h1.trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
  exact (hint_le.trans (add_le_add (add_le_add (hba t ht) (hbb t ht))
    (add_le_add (hbc t ht) (hbd t ht)))).trans (by
      rw [show (Ka + Kb + Kc + Kd) * t * ‖z‖ =
        (Ka * t * ‖z‖ + Kb * t * ‖z‖) + (Kc * t * ‖z‖ + Kd * t * ‖z‖) by ring]
      gcongr)

/-- Growth rate of an individually eventually positive Kreiss-bounded $C_0$-semigroup on the
complexification of an `(AL)`-Banach lattice:
$\|S_t\| = O(t^{1 - \varepsilon})$ for some $\varepsilon \in (0, 1)$. -/
theorem maintheorem_al_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasALNorm E] {S : StronglyContinuousSemigroup (TauCeti.Complexification E)}
    (hS : S.IsComplexLinear) (hpos : IsIndividuallyEventuallyPositive S)
    (hkreiss : IsKreissBounded S hS) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t ^ (1 - ε)) :=
  maintheorem_al_growth_of_cesaroBounded hS hpos
    (hkreiss.isCesaroBounded_of_individuallyEventuallyPositive hpos)

private lemma lp_posSMulMono {Ω : Type*} [MeasurableSpace Ω] (p : ℝ≥0∞) (μ : Measure Ω) :
    PosSMulMono ℝ (Lp ℝ p μ) :=
  PosSMulMono.of_smul_nonneg fun a ha f hf ↦ by
    rw [← MeasureTheory.Lp.coeFn_nonneg] at hf ⊢
    filter_upwards [MeasureTheory.Lp.coeFn_smul a f, hf] with ω hsmul hω
    rw [hsmul, Pi.smul_apply, smul_eq_mul]; exact mul_nonneg ha hω

/-- Growth rate of an individually eventually positive Kreiss-bounded $C_0$-semigroup on
`Lp ℂ 1 μ`: $\|S_t\| = O(t^{1 - \varepsilon})$ for some
$\varepsilon \in (0, 1)$. -/
theorem maintheorem_l1_growth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : StronglyContinuousSemigroup (Lp ℂ 1 μ)} (hS : S.IsComplexLinear)
    (hpos : IsLpIndividuallyEventuallyPositive S) (hkreiss : IsKreissBounded S hS) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t ^ (1 - ε)) := by
  have : PosSMulMono ℝ (Lp ℝ 1 μ) := lp_posSMulMono 1 μ
  let e := MeasureTheory.Lp.complexificationEquiv 1 μ
  obtain ⟨ε, hε0, hε1, hbigO⟩ := maintheorem_al_growth (isComplexLinear_similar hS e.symm)
    ((isLpIndividuallyEventuallyPositive_iff_similar S).mp hpos) (hkreiss.similar e.symm)
  exact ⟨ε, hε0, hε1, isBigO_realOperator_similar S e hbigO⟩

/-- Discrete growth rate of an individually eventually positive Cesàro-bounded operator on the
complexification of an `(AL)`-Banach lattice:
$\|T^n\| = O(n^{1 - \varepsilon})$ for some $\varepsilon \in (0, 1)$. -/
theorem maintheorem_al_discrete_growth_of_cesaroBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    [HasSolidNorm E] [HasALNorm E]
    {T : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E}
    (hpos : IsDiscreteIndividuallyEventuallyPositive T)
    (hcesaro : IsDiscreteCesaroBounded T) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (fun n : ℕ ↦ ‖T ^ n‖) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε)) := by
  have hcone : ∀ {x : E}, 0 ≤ x → ∃ Kx : ℝ, 0 < Kx ∧ ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range n, ‖(T ^ k) (TauCeti.Complexification.ofReal x)‖ ≤
        Kx * (n : ℝ) * ‖x‖ := fun {x} hx ↦ by
    let z₀ := TauCeti.Complexification.ofReal x
    obtain ⟨n₀, hn₀⟩ := isDiscreteIndividuallyEventuallyPositive_iff.mp hpos z₀
      (BanachLattice.ofReal_mem_nonnegCone_iff.mpr hx)
    have hbd := sum_norm_pow_le_of_discreteCesaro_functional T hcesaro
      (reALNormFunctional E) (norm_reALNormFunctional_le_one E) z₀ n₀
      fun k hk ↦ reALNormFunctional_apply_of_mem_nonnegCone (hn₀ k hk)
    simpa only [z₀, TauCeti.Complexification.norm_ofReal] using hbd
  refine discrete_isBigO_rpow_of_sum_bound T fun z ↦ ?_
  obtain ⟨Ka, _, hba⟩ := hcone (posPart_nonneg z.re)
  obtain ⟨Kb, _, hbb⟩ := hcone (negPart_nonneg z.re)
  obtain ⟨Kc, _, hbc⟩ := hcone (posPart_nonneg z.im)
  obtain ⟨Kd, _, hbd⟩ := hcone (negPart_nonneg z.im)
  obtain ⟨hz_eq, hna, hnb, hnc, hnd⟩ := complexification_re_im_pos_decomp z
  refine ⟨Ka + Kb + Kc + Kd, by positivity, fun n hn ↦ ?_⟩
  set za := TauCeti.Complexification.ofReal z.re⁺
  set zb := TauCeti.Complexification.ofReal z.re⁻
  set zc := TauCeti.Complexification.ofReal z.im⁺
  set zd := TauCeti.Complexification.ofReal z.im⁻
  have hsum_le : ∑ k ∈ Finset.range n, ‖(T ^ k) z‖ ≤
      ((∑ k ∈ Finset.range n, ‖(T ^ k) za‖) + ∑ k ∈ Finset.range n, ‖(T ^ k) zb‖) +
      ((∑ k ∈ Finset.range n, ‖(T ^ k) zc‖) + ∑ k ∈ Finset.range n, ‖(T ^ k) zd‖) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    conv_lhs => rw [hz_eq]
    rw [(T ^ k).map_add, (T ^ k).map_sub, (T ^ k).map_smul, (T ^ k).map_sub]
    have h1 := norm_add_le ((T ^ k) za - (T ^ k) zb) (Complex.I • ((T ^ k) zc - (T ^ k) zd))
    rw [norm_smul, Complex.norm_I, one_mul] at h1
    exact h1.trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
  exact (hsum_le.trans (add_le_add (add_le_add (hba n hn) (hbb n hn))
    (add_le_add (hbc n hn) (hbd n hn)))).trans (by
      rw [show (Ka + Kb + Kc + Kd) * (n : ℝ) * ‖z‖ =
        (Ka * (n : ℝ) * ‖z‖ + Kb * (n : ℝ) * ‖z‖) +
          (Kc * (n : ℝ) * ‖z‖ + Kd * (n : ℝ) * ‖z‖) by ring]
      gcongr)

/-- Discrete growth rate of an individually eventually positive Kreiss-bounded operator on the
complexification of an `(AL)`-Banach lattice:
$\|T^n\| = O(n^{1 - \varepsilon})$ for some $\varepsilon \in (0, 1)$. -/
theorem maintheorem_al_discrete_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasALNorm E] {T : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E}
    (hpos : IsDiscreteIndividuallyEventuallyPositive T) (hkreiss : IsDiscreteKreissBounded T) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (fun n : ℕ ↦ ‖T ^ n‖) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε)) :=
  maintheorem_al_discrete_growth_of_cesaroBounded hpos
    (hkreiss.isDiscreteCesaroBounded_of_individuallyEventuallyPositive hpos)

/-- Discrete growth rate of an individually eventually positive Kreiss-bounded operator on
`Lp ℂ 1 μ`: $\|T^n\| = O(n^{1 - \varepsilon})$ for some
$\varepsilon \in (0, 1)$. -/
theorem maintheorem_l1_discrete_growth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ} (hpos : IsLpDiscreteIndividuallyEventuallyPositive T)
    (hkreiss : IsDiscreteKreissBounded T) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (fun n : ℕ ↦ ‖T ^ n‖) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε)) := by
  have : PosSMulMono ℝ (Lp ℝ 1 μ) := lp_posSMulMono 1 μ
  let e := MeasureTheory.Lp.complexificationEquiv 1 μ
  obtain ⟨ε, hε0, hε1, hbigO⟩ := maintheorem_al_discrete_growth
    ((isLpDiscreteIndividuallyEventuallyPositive_iff_conj T).mp hpos) (hkreiss.conj e.symm)
  exact ⟨ε, hε0, hε1, isBigO_pow_conj T e hbigO⟩

end ALGrowth

/-! ### 3. Growth Rate on `(AM)`-Spaces via Duality and $\mathcal{C}(K)$ -/

section AMGrowth

private lemma nonneg_intervalIntegral_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    [HasSolidNorm E] {u : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hcont : Continuous u)
    (hnn : ∀ s ∈ Icc a b, 0 ≤ u s) : 0 ≤ ∫ s in a..b, u s := by
  by_contra hnot
  obtain ⟨f, c, hfc, hcx⟩ := geometric_hahn_banach_closed_point
    (fun x hx y hy r₁ r₂ hr₁ hr₂ _ ↦ add_nonneg (smul_nonneg hr₁ hx) (smul_nonneg hr₂ hy))
    isClosed_Ici hnot
  have hf_le : ∀ y : E, 0 ≤ y → f y ≤ 0 := fun y hy ↦ by
    by_contra hp; push Not at hp
    have hlt := hfc (((max c 0 + 1) / f y) • y) (smul_nonneg (by positivity) hy)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne'] at hlt
    linarith [le_max_left c 0]
  have h0c : (0 : ℝ) < c := by simpa using hfc 0 le_rfl
  have hf_int : f (∫ s in a..b, u s) = ∫ s in a..b, f (u s) :=
    (f.intervalIntegral_comp_comm (hcont.intervalIntegrable a b)).symm
  have hint_le : ∫ s in a..b, f (u s) ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hab fun s hs ↦ neg_nonneg.mpr (hf_le _ (hnn s hs))
  linarith

private lemma sum_Ico_intervalIntegral_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Continuous g) (t₀ : ℝ) {N₀ n : ℕ} (hn : N₀ ≤ n) :
    ∑ k ∈ Finset.Ico N₀ n, ∫ s in ((k : ℝ) - t₀ - 1)..((k : ℝ) - t₀), g s =
      ∫ s in ((N₀ : ℝ) - t₀ - 1)..((n : ℝ) - t₀ - 1), g s := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih,
        show (m : ℝ) - t₀ = ((m + 1 : ℕ) : ℝ) - t₀ - 1 by push_cast; ring]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

private lemma complexLinearOperator_pow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (k : ℕ) :
    S.complexLinearOperator hS 1 ^ k = S.complexLinearOperator hS (k : ℝ≥0) := by
  ext z
  have h1 : ((S.complexLinearOperator hS 1 ^ k) : X →L[ℂ] X) z = ((S 1) ^ k) z := by
    induction k with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ m ih =>
        rw [pow_succ', pow_succ']
        change S.complexLinearOperator hS 1 ((S.complexLinearOperator hS 1 ^ m) z) =
          (S 1) ((S 1 ^ m) z)
        rw [ih, S.complexLinearOperator_apply]
  rw [h1, ← S.map_nsmul 1 k, nsmul_eq_mul, mul_one, S.complexLinearOperator_apply]

private lemma discrete_cesaroBounded_unitStep_of_uniformlyEventuallyPositive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [HasAMNorm E]
    {S : StronglyContinuousSemigroup (TauCeti.Complexification E)} (hS : S.IsComplexLinear)
    (hpos : IsUniformlyEventuallyPositive S) (hcesaro : IsCesaroBounded S) :
    IsDiscreteCesaroBounded (S.complexLinearOperator hS 1) := by
  let T := S.complexLinearOperator hS 1
  obtain ⟨C_ces, hC_ces, hces_bd⟩ := isCesaroBounded_iff_norm_integral_le.mp hcesaro
  obtain ⟨t₀, ht₀⟩ := isUniformlyEventuallyPositive_iff.mp hpos
  have hcone_s : ∀ s : ℝ, (t₀ : ℝ) ≤ s → ∀ ⦃z : TauCeti.Complexification E⦄,
      z ∈ BanachLattice.nonnegCone E → S.realOperator s z ∈ BanachLattice.nonnegCone E :=
    fun s hs z hz ↦ by
      rw [S.realOperator_def]
      exact ht₀ s.toNNReal ((Real.le_toNNReal_iff_coe_le (t₀.coe_nonneg.trans hs)).mpr hs) hz
  have hpt : ∀ z : TauCeti.Complexification E, ∃ Kz : ℝ, 0 ≤ Kz ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, (T ^ k) z‖ ≤ Kz := by
    have hcone : ∀ {x : E}, 0 ≤ x → ∃ Kx : ℝ, 0 ≤ Kx ∧ ∀ n : ℕ, 1 ≤ n →
        (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, (T ^ k) (TauCeti.Complexification.ofReal x)‖ ≤ Kx :=
      fun {x} hx ↦ by
        let z₀ := TauCeti.Complexification.ofReal x
        let orb_re : ℝ → E := fun s ↦ (S.realOperator s z₀).re
        have horb_cont : Continuous orb_re := ((TauCeti.Complexification.reCLM E).continuous.comp
          (S.continuous_realOperator_apply z₀)).congr fun _ ↦ TauCeti.Complexification.reCLM_apply _
        obtain ⟨y, _, hyLUB, _⟩ := (isCompact_Icc.image_of_continuousOn
          horb_cont.continuousOn).exists_isLUB_of_hasAMNorm_nonneg
          ⟨orb_re (t₀ : ℝ), (t₀ : ℝ), ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩, rfl⟩
          (by rintro _ ⟨s, hs, rfl⟩; exact (BanachLattice.mem_nonnegCone_iff.mp
            (hcone_s s hs.1 (BanachLattice.ofReal_mem_nonnegCone_iff.mpr hx))).2)
        let N₀ : ℕ := ⌈2 * (t₀ : ℝ) + 1⌉₊
        let M_head : ℝ := ∑ k ∈ Finset.range N₀, ‖T ^ k‖
        have hMhead_nn : 0 ≤ M_head := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        refine ⟨M_head * ‖x‖ + 2 * C_ces * ‖y‖, by positivity, fun n hn ↦ ?_⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        by_cases hnN₀ : n ≤ N₀
        · have hle : ‖∑ k ∈ Finset.range n, (T ^ k) z₀‖ ≤ M_head * ‖x‖ :=
            (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun k _ ↦ (T ^ k).le_opNorm z₀).trans <|
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnN₀)
                fun _ _ _ ↦ by positivity).trans
                (by rw [← Finset.sum_mul, TauCeti.Complexification.norm_ofReal])
          exact (mul_le_mul (inv_le_one_of_one_le₀ (by exact_mod_cast hn)) hle (norm_nonneg _)
            zero_le_one).trans (by linarith [show 0 ≤ 2 * C_ces * ‖y‖ by positivity])
        · push Not at hnN₀
          have hN₀_ge : 2 * (t₀ : ℝ) + 1 ≤ (N₀ : ℝ) := Nat.le_ceil _
          let g_y : ℝ → E := fun s ↦ (S.realOperator s (TauCeti.Complexification.ofReal y)).re
          have hgy_cont : Continuous g_y := ((TauCeti.Complexification.reCLM E).continuous.comp
            (S.continuous_realOperator_apply _)).congr fun _ ↦
              TauCeti.Complexification.reCLM_apply _
          have hk_prop : ∀ k : ℕ, N₀ ≤ k → ((T ^ k) z₀).im = 0 ∧ 0 ≤ ((T ^ k) z₀).re ∧
              ((T ^ k) z₀).re ≤ ∫ s in ((k : ℝ) - (t₀ : ℝ) - 1)..((k : ℝ) - (t₀ : ℝ)), g_y s :=
            fun k hk ↦ by
              have hk_ge : 2 * (t₀ : ℝ) + 1 ≤ (k : ℝ) := hN₀_ge.trans (by exact_mod_cast hk)
              have hT_eq : (T ^ k) z₀ = S.realOperator (k : ℝ) z₀ := by
                rw [complexLinearOperator_pow, S.complexLinearOperator_apply, S.realOperator_def,
                  Real.toNNReal_natCast]
              have hk_cone := BanachLattice.mem_nonnegCone_iff.mp (hcone_s (k : ℝ)
                (by linarith [t₀.coe_nonneg]) (BanachLattice.ofReal_mem_nonnegCone_iff.mpr hx))
              rw [← hT_eq] at hk_cone
              refine ⟨hk_cone.1, hk_cone.2, ?_⟩
              have hdiff_nn : ∀ s ∈ Icc ((k : ℝ) - (t₀ : ℝ) - 1) ((k : ℝ) - (t₀ : ℝ)),
                  0 ≤ g_y s - ((T ^ k) z₀).re := fun s hs ↦ by
                have hs_ge_t₀ : (t₀ : ℝ) ≤ s := by linarith [hs.1]
                have hks_mem : (k : ℝ) - s ∈ Icc (t₀ : ℝ) ((t₀ : ℝ) + 1) :=
                  ⟨by linarith [hs.2], by linarith [hs.1]⟩
                have hks_im := (BanachLattice.mem_nonnegCone_iff.mp (hcone_s ((k : ℝ) - s)
                  hks_mem.1 (BanachLattice.ofReal_mem_nonnegCone_iff.mpr hx))).1
                have hdiff_cone := hcone_s s hs_ge_t₀ (BanachLattice.ofReal_mem_nonnegCone_iff.mpr
                  (sub_nonneg.mpr (hyLUB.1 ⟨(k : ℝ) - s, hks_mem, rfl⟩)))
                have hof_sub : TauCeti.Complexification.ofReal
                    (y - (S.realOperator ((k : ℝ) - s) z₀).re) =
                    TauCeti.Complexification.ofReal y - S.realOperator ((k : ℝ) - s) z₀ := by
                  ext
                  · simp
                  · rw [TauCeti.Complexification.ofReal_im, TauCeti.Complexification.sub_im,
                      TauCeti.Complexification.ofReal_im,
                      show (S.realOperator ((k : ℝ) - s) z₀).im = 0 from hks_im, sub_zero]
                have hdecomp : S.realOperator s (TauCeti.Complexification.ofReal
                    (y - (S.realOperator ((k : ℝ) - s) z₀).re)) =
                    S.realOperator s (TauCeti.Complexification.ofReal y) - (T ^ k) z₀ := by
                  rw [hof_sub, (S.realOperator s).map_sub, hT_eq,
                    ← S.realOperator_add_apply s ((k : ℝ) - s) (t₀.coe_nonneg.trans hs_ge_t₀)
                      (t₀.coe_nonneg.trans hks_mem.1), add_sub_cancel]
                rw [hdecomp] at hdiff_cone
                exact (BanachLattice.mem_nonnegCone_iff.mp hdiff_cone).2
              have hint_diff : 0 ≤ ∫ s in ((k : ℝ) - (t₀ : ℝ) - 1)..((k : ℝ) - (t₀ : ℝ)),
                  (g_y s - ((T ^ k) z₀).re) :=
                nonneg_intervalIntegral_of_nonneg (by linarith) (hgy_cont.sub continuous_const)
                  hdiff_nn
              rwa [intervalIntegral.integral_sub (hgy_cont.intervalIntegrable _ _)
                  intervalIntegrable_const, intervalIntegral.integral_const,
                show ((k : ℝ) - (t₀ : ℝ)) - ((k : ℝ) - (t₀ : ℝ) - 1) = 1 by ring,
                one_smul, sub_nonneg] at hint_diff
          let u_sum : E := ∑ k ∈ Finset.Ico N₀ n, ((T ^ k) z₀).re
          have hu_nn : 0 ≤ u_sum :=
            Finset.sum_nonneg fun k hk ↦ (hk_prop k (Finset.mem_Ico.mp hk).1).2.1
          have h_ofReal_sum : ∑ k ∈ Finset.Ico N₀ n, (T ^ k) z₀ =
              TauCeti.Complexification.ofReal u_sum := by
            dsimp [u_sum]; rw [← TauCeti.Complexification.ofRealLI_apply, map_sum]
            exact Finset.sum_congr rfl fun k hk ↦ by
              rw [TauCeti.Complexification.ofRealLI_apply]
              ext <;> simp [(hk_prop k (Finset.mem_Ico.mp hk).1).1]
          have hu_le_int : u_sum ≤ (∫ s in ((N₀ : ℝ) - (t₀ : ℝ) - 1)..((n : ℝ) - (t₀ : ℝ) - 1),
              S.realOperator s (TauCeti.Complexification.ofReal y)).re := by
            have h1 := (Finset.sum_le_sum fun k hk ↦
              (hk_prop k (Finset.mem_Ico.mp hk).1).2.2).trans_eq
              (sum_Ico_intervalIntegral_sub hgy_cont (t₀ : ℝ) hnN₀.le)
            refine h1.trans_eq ?_
            dsimp only [g_y]; simp_rw [← TauCeti.Complexification.reCLM_apply]
            rw [(TauCeti.Complexification.reCLM E).intervalIntegral_comp_comm
              ((S.continuous_realOperator_apply _).intervalIntegrable _ _)]
          have hnorm_u : ‖u_sum‖ ≤ 2 * C_ces * (n : ℝ) * ‖y‖ := by
            refine (_root_.norm_le_norm_of_nonneg_of_le hu_nn hu_le_int).trans
              ((TauCeti.Complexification.norm_re_le _).trans ?_)
            have hsub_int : ∫ s in ((N₀ : ℝ) - (t₀ : ℝ) - 1)..((n : ℝ) - (t₀ : ℝ) - 1),
                S.realOperator s (TauCeti.Complexification.ofReal y) =
                (∫ s in (0 : ℝ)..((n : ℝ) - (t₀ : ℝ) - 1),
                  S.realOperator s (TauCeti.Complexification.ofReal y)) -
                ∫ s in (0 : ℝ)..((N₀ : ℝ) - (t₀ : ℝ) - 1),
                  S.realOperator s (TauCeti.Complexification.ofReal y) := by
              rw [eq_sub_iff_add_eq, add_comm]
              exact intervalIntegral.integral_add_adjacent_intervals
                ((S.continuous_realOperator_apply _).intervalIntegrable _ _)
                ((S.continuous_realOperator_apply _).intervalIntegrable _ _)
            have hb_pos : 0 < (n : ℝ) - (t₀ : ℝ) - 1 := by
              have : (N₀ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnN₀
              linarith [t₀.coe_nonneg]
            have hbd_int : ∀ u : ℝ, 0 ≤ u → u ≤ (n : ℝ) →
                ‖∫ s in (0 : ℝ)..u, S.realOperator s (TauCeti.Complexification.ofReal y)‖ ≤
                  C_ces * (n : ℝ) * ‖y‖ := fun u hu0 hun ↦ by
              rcases hu0.eq_or_lt with rfl | hu_pos
              · rw [intervalIntegral.integral_same, norm_zero]; positivity
              · have h1 := hces_bd u hu_pos (TauCeti.Complexification.ofReal y)
                rw [TauCeti.Complexification.norm_ofReal] at h1
                exact h1.trans (by gcongr)
            rw [hsub_int]
            exact (norm_sub_le _ _).trans ((add_le_add
              (hbd_int _ hb_pos.le (by linarith [t₀.coe_nonneg]))
              (hbd_int _ (by linarith [t₀.coe_nonneg])
                (by have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN₀.le
                    linarith [t₀.coe_nonneg]))).trans_eq (by ring))
          have hhead_le : ‖∑ k ∈ Finset.range N₀, (T ^ k) z₀‖ ≤ M_head * ‖x‖ :=
            (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun k _ ↦ (T ^ k).le_opNorm z₀).trans
              (by rw [← Finset.sum_mul, TauCeti.Complexification.norm_ofReal])
          rw [← Finset.sum_range_add_sum_Ico _ hnN₀.le, h_ofReal_sum]
          have htot : ‖(∑ k ∈ Finset.range N₀, (T ^ k) z₀) +
              TauCeti.Complexification.ofReal u_sum‖ ≤
              M_head * (n : ℝ) * ‖x‖ + 2 * C_ces * (n : ℝ) * ‖y‖ := by
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            refine (norm_add_le _ _).trans (add_le_add ?_
              (by rwa [TauCeti.Complexification.norm_ofReal]))
            calc ‖∑ k ∈ Finset.range N₀, (T ^ k) z₀‖ ≤ M_head * 1 * ‖x‖ := by linarith
              _ ≤ M_head * (n : ℝ) * ‖x‖ := by gcongr
          exact (mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hn_pos.le)).trans_eq
            (by field_simp [hn_pos.ne'])
    intro z
    obtain ⟨a, b, c, d, ha, hb0, hc, hd, rfl⟩ := BanachLattice.nonnegCone_spans z
    obtain ⟨Ka, _, hKa⟩ := hcone ha; obtain ⟨Kb, _, hKb⟩ := hcone hb0
    obtain ⟨Kc, _, hKc⟩ := hcone hc; obtain ⟨Kd, _, hKd⟩ := hcone hd
    refine ⟨Ka + Kb + Kc + Kd, by positivity, fun n hn ↦ ?_⟩
    set Sa := ∑ k ∈ Finset.range n, (T ^ k) (TauCeti.Complexification.ofReal a)
    set Sb := ∑ k ∈ Finset.range n, (T ^ k) (TauCeti.Complexification.ofReal b)
    set Sc := ∑ k ∈ Finset.range n, (T ^ k) (TauCeti.Complexification.ofReal c)
    set Sd := ∑ k ∈ Finset.range n, (T ^ k) (TauCeti.Complexification.ofReal d)
    have hlin : ∑ k ∈ Finset.range n, (T ^ k) ((TauCeti.Complexification.ofReal a -
        TauCeti.Complexification.ofReal b) + Complex.I • (TauCeti.Complexification.ofReal c -
          TauCeti.Complexification.ofReal d)) = Sa - Sb + Complex.I • (Sc - Sd) := by
      simp only [map_add, map_sub, map_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.smul_sum]; rfl
    have htri : ‖Sa - Sb + Complex.I • (Sc - Sd)‖ ≤ ‖Sa‖ + ‖Sb‖ + ‖Sc‖ + ‖Sd‖ := by
      have h1 := norm_add_le (Sa - Sb) (Complex.I • (Sc - Sd))
      rw [norm_smul, Complex.norm_I, one_mul] at h1
      linarith [norm_sub_le Sa Sb, norm_sub_le Sc Sd]
    rw [hlin]
    exact (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (Nat.cast_nonneg n))).trans
      (by linarith [hKa n hn, hKb n hn, hKc n hn, hKd n hn])
  let A_op : {n : ℕ // 1 ≤ n} → TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E :=
    fun n ↦ (n.1 : ℂ)⁻¹ • ∑ k ∈ Finset.range n.1, T ^ k
  obtain ⟨C', hC'⟩ := banach_steinhaus (g := A_op) fun z ↦ by
    obtain ⟨Kz, _, hKz⟩ := hpt z
    refine ⟨Kz, fun n ↦ ?_⟩
    change ‖((n.1 : ℂ)⁻¹ • ∑ k ∈ Finset.range n.1, T ^ k) z‖ ≤ Kz
    rw [smul_apply, sum_apply, norm_smul, norm_inv, Complex.norm_natCast]; exact hKz n.1 n.2
  refine isDiscreteCesaroBounded_iff.mpr
    ⟨max C' 1, zero_lt_one.trans_le (le_max_right _ _), fun n hn ↦ ?_⟩
  rw [← show ‖A_op ⟨n, hn⟩‖ = (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, T ^ k‖ by
    dsimp [A_op]; rw [norm_smul, norm_inv, Complex.norm_natCast]]
  exact (hC' ⟨n, hn⟩).trans (le_max_left _ _)

/-- Growth rate of a uniformly eventually positive Cesàro-bounded complex-linear $C_0$-semigroup
on the complexification of an `(AM)`-Banach lattice:
$\|S_t\| = O(t^{1 - \varepsilon})$ for some $\varepsilon \in (0, 1)$. -/
theorem maintheorem_am_growth_of_cesaroBounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    [HasSolidNorm E] [HasAMNorm E]
    {S : StronglyContinuousSemigroup (TauCeti.Complexification E)} (hS : S.IsComplexLinear)
    (hpos : IsUniformlyEventuallyPositive S) (hcesaro : IsCesaroBounded S) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t ^ (1 - ε)) := by
  let T := S.complexLinearOperator hS 1
  have hT_ces : IsDiscreteCesaroBounded T :=
    discrete_cesaroBounded_unitStep_of_uniformlyEventuallyPositive hS hpos hcesaro
  let T' : StrongDual ℂ (TauCeti.Complexification E) →L[ℂ]
      StrongDual ℂ (TauCeti.Complexification E) := ContinuousLinearMap.precomp ℂ T
  have hT'_pow : ∀ n : ℕ, T' ^ n = ContinuousLinearMap.precomp ℂ (T ^ n) := fun n ↦ by
    induction n with
    | zero =>
        change (1 : StrongDual ℂ (TauCeti.Complexification E) →L[ℂ]
            StrongDual ℂ (TauCeti.Complexification E)) =
          ContinuousLinearMap.precomp ℂ
            (1 : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E)
        rw [ContinuousLinearMap.one_def, ContinuousLinearMap.one_def,
          ContinuousLinearMap.precomp_id]
    | succ m ihm =>
        rw [pow_succ', pow_succ, ihm, ContinuousLinearMap.mul_def,
          ← ContinuousLinearMap.precomp_comp]; rfl
  have hT'_ces : IsDiscreteCesaroBounded T' := by
    obtain ⟨C, hC, hbd⟩ := isDiscreteCesaroBounded_iff.mp hT_ces
    refine isDiscreteCesaroBounded_iff.mpr ⟨C, hC, fun n hn ↦ ?_⟩
    have hsum_precomp : ∑ k ∈ Finset.range n, T' ^ k =
        ContinuousLinearMap.precomp ℂ (∑ k ∈ Finset.range n, T ^ k) := by
      ext φ x
      simp only [sum_apply, hT'_pow, ContinuousLinearMap.precomp_apply,
        ContinuousLinearMap.comp_apply, map_sum]
    rw [hsum_precomp, ContinuousLinearMap.norm_precomp]
    exact hbd n hn
  let e_ord : StrongDual ℝ E ≃L[ℝ] OrderedDual E :=
    OrderedDual.toOrderedDual.toContinuousLinearEquiv
  let e_dual : StrongDual ℂ (TauCeti.Complexification E) ≃L[ℂ]
      TauCeti.Complexification (OrderedDual E) :=
    (TauCeti.Complexification.strongDualEquiv E).symm.trans e_ord.complexify
  let T_dual := e_dual.conjContinuousAlgEquiv T'
  have hTdual_ces : IsDiscreteCesaroBounded T_dual := hT'_ces.conj e_dual
  obtain ⟨t₀, ht₀⟩ := isUniformlyEventuallyPositive_iff.mp hpos
  have he_re : ∀ (φ : StrongDual ℂ (TauCeti.Complexification E)) (v : E),
      OrderedDual.ofOrderedDual (e_dual φ).re v = (φ (TauCeti.Complexification.ofReal v)).re :=
    fun φ v ↦ by
      dsimp only [e_dual, e_ord]
      rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.complexify_apply_re,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, OrderedDual.ofOrderedDual_toOrderedDual,
        TauCeti.Complexification.strongDualEquiv_symm_apply_re]
  have he_im : ∀ (φ : StrongDual ℂ (TauCeti.Complexification E)) (v : E),
      OrderedDual.ofOrderedDual (e_dual φ).im v = (φ (TauCeti.Complexification.ofReal v)).im :=
    fun φ v ↦ by
      dsimp only [e_dual, e_ord]
      rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.complexify_apply_im,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, OrderedDual.ofOrderedDual_toOrderedDual,
        TauCeti.Complexification.strongDualEquiv_symm_apply_im]
  have hTdual_pos : IsDiscreteIndividuallyEventuallyPositive T_dual := by
    refine IsDiscreteUniformlyEventuallyPositive.isDiscreteIndividuallyEventuallyPositive ?_
    refine isDiscreteUniformlyEventuallyPositive_iff.mpr ⟨⌈(t₀ : ℝ)⌉₊, fun n hn q hq ↦ ?_⟩
    have htn : t₀ ≤ (n : ℝ≥0) := by exact_mod_cast (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hTn_cone : ∀ {x : E}, 0 ≤ x →
        (T ^ n) (TauCeti.Complexification.ofReal x) ∈ BanachLattice.nonnegCone E :=
      fun {x} hx ↦ by
        rw [show (T ^ n) (TauCeti.Complexification.ofReal x) =
            S (n : ℝ≥0) (TauCeti.Complexification.ofReal x) by
          dsimp [T]; rw [complexLinearOperator_pow, S.complexLinearOperator_apply]]
        exact ht₀ (n : ℝ≥0) htn (BanachLattice.ofReal_mem_nonnegCone_iff.mpr hx)
    have hq_cone := BanachLattice.mem_nonnegCone_iff.mp hq
    have hpow_conj : (T_dual ^ n) q = e_dual ((e_dual.symm q).comp (T ^ n)) := by
      rw [← map_pow _ T' n, e_dual.conjContinuousAlgEquiv_apply_apply, hT'_pow]; rfl
    have he_symm_ofReal : ∀ v : E,
        e_dual.symm q (TauCeti.Complexification.ofReal v) =
          ((OrderedDual.ofOrderedDual q.re v : ℝ) : ℂ) := fun v ↦ Complex.ext
      (by rw [← he_re, e_dual.apply_symm_apply, Complex.ofReal_re])
      (by rw [← he_im, e_dual.apply_symm_apply, hq_cone.1, map_zero, zero_apply,
        Complex.ofReal_im])
    rw [BanachLattice.mem_nonnegCone_iff, hpow_conj]
    refine ⟨?_, ?_⟩
    · apply OrderedDual.ofOrderedDual.injective; ext x
      rw [map_zero, zero_apply, he_im, ContinuousLinearMap.comp_apply]
      have hx_eq : TauCeti.Complexification.ofReal x =
          TauCeti.Complexification.ofReal x⁺ - TauCeti.Complexification.ofReal x⁻ := by
        ext <;> simp [posPart_sub_negPart]
      have hp := BanachLattice.mem_nonnegCone_iff.mp (hTn_cone (posPart_nonneg x))
      have hm := BanachLattice.mem_nonnegCone_iff.mp (hTn_cone (negPart_nonneg x))
      have hTn_x : (T ^ n) (TauCeti.Complexification.ofReal x) = TauCeti.Complexification.ofReal
          (((T ^ n) (TauCeti.Complexification.ofReal x⁺)).re -
           ((T ^ n) (TauCeti.Complexification.ofReal x⁻)).re) := by
        rw [hx_eq, (T ^ n).map_sub]; ext <;> simp [hp.1, hm.1]
      rw [hTn_x, he_symm_ofReal, Complex.ofReal_im]
    · rw [OrderedDual.nonneg_iff]; intro x hx
      rw [he_re, ContinuousLinearMap.comp_apply]
      have hx_cone := BanachLattice.mem_nonnegCone_iff.mp (hTn_cone hx)
      have hTn_x : (T ^ n) (TauCeti.Complexification.ofReal x) =
          TauCeti.Complexification.ofReal ((T ^ n) (TauCeti.Complexification.ofReal x)).re := by
        ext <;> simp [hx_cone.1]
      rw [hTn_x, he_symm_ofReal, Complex.ofReal_re]
      exact OrderedDual.nonneg_iff.mp hq_cone.2 _ hx_cone.2
  obtain ⟨ε, hε0, hε1, hbigO_dual⟩ :=
    maintheorem_al_discrete_growth_of_cesaroBounded hTdual_pos hTdual_ces
  have hbigO_T : (fun n : ℕ ↦ ‖T ^ n‖) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε)) := by
    refine IsBigO.trans (IsBigO.of_bound
      (‖e_dual.symm.toContinuousLinearMap‖ * ‖e_dual.toContinuousLinearMap‖)
      (Eventually.of_forall fun n ↦ ?_)) hbigO_dual
    have hnorm_eq : ‖T ^ n‖ = ‖e_dual.symm.toContinuousLinearMap.comp
        ((T_dual ^ n).comp e_dual.toContinuousLinearMap)‖ := by
      have h1 : T_dual ^ n = e_dual.conjContinuousAlgEquiv (T' ^ n) := (map_pow _ T' n).symm
      have hconj : e_dual.symm.conjContinuousAlgEquiv (T_dual ^ n) = T' ^ n := by
        rw [h1, ← ContinuousLinearEquiv.symm_conjContinuousAlgEquiv,
          ContinuousAlgEquiv.symm_apply_apply]
      rw [← show e_dual.symm.conjContinuousAlgEquiv (T_dual ^ n) =
        e_dual.symm.toContinuousLinearMap.comp ((T_dual ^ n).comp e_dual.toContinuousLinearMap)
        from rfl, hconj, hT'_pow, ContinuousLinearMap.norm_precomp]
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _), hnorm_eq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans_eq
        (by ring)
  obtain ⟨M, hM1, hM_unit⟩ := S.exists_norm_realOperator_le_on_unitInterval
  obtain ⟨C₁, hC₁_bd⟩ := hbigO_T.bound
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hC₁_bd
  let C₂ : ℝ := max C₁ 1
  refine ⟨ε, hε0, hε1, IsBigO.of_bound (M * C₂)
    (eventually_atTop.mpr ⟨max (N₁ : ℝ) (1 : ℝ), fun t ht ↦ ?_⟩)⟩
  let n : ℕ := ⌊t⌋₊
  have hn_ge : N₁ ≤ n := Nat.le_floor ((le_max_left (N₁ : ℝ) (1 : ℝ)).trans ht)
  have ht_pos : 0 ≤ t := by linarith [(le_max_right (N₁ : ℝ) (1 : ℝ)).trans ht]
  have hnt : (n : ℝ) ≤ t := Nat.floor_le ht_pos
  have htn1 : t - (n : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one t]
  have hSn_eq : ‖S.realOperator (n : ℝ)‖ = ‖T ^ n‖ := by
    rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ) (T ^ n),
      show ((T ^ n).restrictScalars ℝ) = S.realOperator (n : ℝ) by
        dsimp [T]; rw [complexLinearOperator_pow, S.complexLinearOperator_restrictScalars,
          S.realOperator_def, Real.toNNReal_natCast]]
  have hTn_bd : ‖T ^ n‖ ≤ C₂ * (n : ℝ) ^ (1 - ε) := by
    have h1 := hN₁ n hn_ge
    rw [Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at h1
    exact h1.trans (by gcongr; exact le_max_left _ _)
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg ht_pos _)]
  calc ‖S.realOperator t‖
      ≤ ‖S.realOperator (t - n)‖ * ‖S.realOperator (n : ℝ)‖ := by
        rw [show S.realOperator t = (S.realOperator (t - n)).comp (S.realOperator (n : ℝ)) by
          rw [← S.realOperator_add (t - n) n (sub_nonneg.mpr hnt) (Nat.cast_nonneg n),
            sub_add_cancel]]
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ M * ‖T ^ n‖ := by
        rw [hSn_eq]
        exact mul_le_mul_of_nonneg_right (hM_unit _ (sub_nonneg.mpr hnt) htn1) (norm_nonneg _)
    _ ≤ M * (C₂ * (n : ℝ) ^ (1 - ε)) := mul_le_mul_of_nonneg_left hTn_bd (by linarith)
    _ ≤ (M * C₂) * t ^ (1 - ε) := by
        rw [← mul_assoc]; gcongr

/-- Growth rate of a uniformly eventually positive Kreiss-bounded $C_0$-semigroup on the
complexification of an `(AM)`-Banach lattice:
$\|S_t\| = O(t^{1 - \varepsilon})$ for some $\varepsilon \in (0, 1)$. -/
theorem maintheorem_am_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasAMNorm E] {S : StronglyContinuousSemigroup (TauCeti.Complexification E)}
    (hS : S.IsComplexLinear) (hpos : IsUniformlyEventuallyPositive S)
    (hkreiss : IsKreissBounded S hS) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t ^ (1 - ε)) :=
  maintheorem_am_growth_of_cesaroBounded hS hpos
    (hkreiss.isCesaroBounded_of_individuallyEventuallyPositive
      hpos.isIndividuallyEventuallyPositive)

section ContinuousMapAux
open scoped BanachLattice

private lemma continuousMap_growth_aux {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {S : StronglyContinuousSemigroup C(K, ℂ)} (hS : S.IsComplexLinear)
    (hpos : IsContinuousMapUniformlyEventuallyPositive S) (hkreiss : IsKreissBounded S hS) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t ^ (1 - ε)) := by
  let e : TauCeti.Complexification C(K, ℝ) ≃L[ℂ] C(K, ℂ) :=
    (ContinuousMap.complexificationEquiv K).toContinuousLinearEquiv
  obtain ⟨ε, hε0, hε1, hbigO⟩ := maintheorem_am_growth (isComplexLinear_similar hS e.symm)
    ((isContinuousMapUniformlyEventuallyPositive_iff_similar S).mp hpos) (hkreiss.similar e.symm)
  exact ⟨ε, hε0, hε1, isBigO_realOperator_similar S e hbigO⟩

end ContinuousMapAux

/-- Growth rate of a uniformly eventually positive Kreiss-bounded $C_0$-semigroup on
$\mathcal{C}(K, \mathbb{C})$ for a compact space $K$:
$\|S_t\| = O(t^{1 - \varepsilon})$ for some $\varepsilon \in (0, 1)$. -/
theorem maintheorem_continuousMap_growth {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {S : StronglyContinuousSemigroup C(K, ℂ)} (hS : S.IsComplexLinear)
    (hpos : IsContinuousMapUniformlyEventuallyPositive S) (hkreiss : IsKreissBounded S hS) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (fun t : ℝ ↦ ‖S.realOperator t‖) =O[atTop] (fun t : ℝ ↦ t ^ (1 - ε)) :=
  continuousMap_growth_aux hS hpos hkreiss

end AMGrowth

end Papers.arxiv_2207_08443

end
