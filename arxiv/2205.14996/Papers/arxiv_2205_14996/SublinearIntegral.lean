module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Recurrence and transience of Rademacher series", arXiv:2205.14996,
   https://arxiv.org/abs/2205.14996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_14996.Basic
public import Papers.arxiv_2205_14996.SublinearHelpers

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Asymptotic Cosine-Product Integral for Sublinear Polynomial-Floor Walks

This module formalizes Appendix 2 (`lemSUL`) of Bhattacharya and Volkov (`arXiv:2205.14996`),
proving that for every $\beta \in (0, 1)$ and
$F_n(t) = \prod_{k=1}^n |\cos(t \lfloor k^\beta \rfloor)|$,
$$n^{\beta + 1/2} \int_{-\pi}^\pi F_n(t)\,dt \longrightarrow \sqrt{8\pi(1 + 2\beta)}
  \quad \text{as } n \to \infty.$$

## Main declarations

- `Papers.arxiv_2205_14996.tendsto_integral_abs_prod_cos_floor_rpow`: Lemma 6 (`lemSUL`).

## Source correspondence

- `main.tex` (`arXiv:2205.14996`, Appendix 2 ).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2205_14996

section SublinearCases

private noncomputable def sublinearCosProd (β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∏ k ∈ Finset.range n, |Real.cos (t * (floorRpowSeq β k : ℝ))|

private lemma continuous_sublinearCosProd (β : ℝ) (n : ℕ) :
    Continuous (sublinearCosProd β n) :=
  continuous_prod_finset_sub (Finset.range n) _ fun _ _ ↦
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).abs

private lemma sublinearCosProd_nonneg (β : ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ sublinearCosProd β n t :=
  Finset.prod_nonneg fun _ _ ↦ abs_nonneg _

private lemma sublinearCosProd_anti (β : ℝ) {m n : ℕ} (hmn : m ≤ n) (t : ℝ) :
    sublinearCosProd β n t ≤ sublinearCosProd β m t := by
  dsimp [sublinearCosProd]
  rw [← Finset.prod_range_mul_prod_Ico _ hmn]
  have hrest : ∏ k ∈ Finset.Ico m n, |Real.cos (t * (floorRpowSeq β k : ℝ))| ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Real.abs_cos_le_one _)
  nlinarith [Finset.prod_nonneg (s := Finset.range m)
    (f := fun k ↦ |Real.cos (t * (floorRpowSeq β k : ℝ))|) fun _ _ ↦ abs_nonneg _]

private noncomputable def sublinearSqSum (β : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ((floorRpowSeq β k : ℝ)) ^ 2

private lemma prod_range_le_prod_range {f g : ℕ → ℝ} (n : ℕ)
    (hf : ∀ k < n, 0 ≤ f k) (hfg : ∀ k < n, f k ≤ g k) :
    ∏ k ∈ Finset.range n, f k ≤ ∏ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ m ihm =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact mul_le_mul
        (ihm (fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hfg k (Nat.lt_succ_of_lt hk)))
        (hfg m (Nat.lt_succ_self m))
        (hf m (Nat.lt_succ_self m))
        (Finset.prod_nonneg fun k hk ↦
          le_trans (hf k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
            (hfg k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))))

private lemma sum_neg_mul_sq_div_two (β : ℝ) (n : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range n, -(t * (floorRpowSeq β k : ℝ)) ^ 2 / 2 =
      -(sublinearSqSum β n / 2) * t ^ 2 := by
  dsimp [sublinearSqSum]
  induction n with
  | zero => simp
  | succ m ihm =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ihm]
      ring

private lemma eventually_sublinearSqSum_bounds {β : ℝ} (hβ0 : 0 < β) :
    ∀ᶠ n : ℕ in atTop,
      (1 / (4 * β + 2)) * (n : ℝ) ^ (2 * β + 1) ≤ sublinearSqSum β n ∧
      sublinearSqSum β n ≤ (1 / (β + 1 / 2)) * (n : ℝ) ^ (2 * β + 1) := by
  have h2β_pos : 0 < 2 * β + 1 := by linarith
  have hS₂_asymp := tendsto_sum_sq_floorRpowSeq hβ0
  have hlo : (1 / (4 * β + 2)) < 1 / (2 * β + 1) := by
    rw [div_lt_div_iff₀ (by linarith) h2β_pos]; linarith
  have hhi : 1 / (2 * β + 1) < 1 / (β + 1 / 2) := by
    rw [div_lt_div_iff₀ h2β_pos (by linarith)]; linarith
  filter_upwards [tendsto_order.mp hS₂_asymp |>.1 _ hlo,
    tendsto_order.mp hS₂_asymp |>.2 _ hhi, eventually_ge_atTop 1] with n h1 h2 hn
  have hden_pos : 0 < (n : ℝ) ^ (2 * β + 1) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  exact ⟨(le_div_iff₀ hden_pos).mp h1.le, (div_le_iff₀ hden_pos).mp h2.le⟩

private lemma sublinear_case0_tendsto {β ε : ℝ} (hβ0 : 0 < β) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (β + 1 / 2) *
        ∫ t in (0 : ℝ)..((n : ℝ) ^ (-(β + 1 / 2 - ε))), sublinearCosProd β n t)
      atTop (𝓝 (Real.sqrt (Real.pi * (1 + 2 * β) / 2))) := by
  let S₂ : ℕ → ℝ := sublinearSqSum β
  let b₀ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(β + 1 / 2 - ε))
  let α_n : ℕ → ℝ := fun n ↦ Real.sqrt (S₂ n / 2)
  have hS₂_asymp := tendsto_sum_sq_floorRpowSeq hβ0
  have hS₂_ev := eventually_sublinearSqSum_bounds hβ0
  have hα_lim : Tendsto (fun n : ℕ ↦ α_n n / (n : ℝ) ^ (β + 1 / 2))
      atTop (𝓝 (Real.sqrt (1 / (2 * (2 * β + 1))))) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt ((S₂ n / (n : ℝ) ^ (2 * β + 1)) / 2))
        atTop (𝓝 (Real.sqrt ((1 / (2 * β + 1)) / 2))) :=
      (hS₂_asymp.div_const 2).sqrt
    have harg_eq : (1 / (2 * β + 1)) / 2 = 1 / (2 * (2 * β + 1)) := by
      have : 2 * β + 1 ≠ 0 := by linarith
      field_simp
    rw [harg_eq] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow_sq : ((n : ℝ) ^ (β + 1 / 2)) ^ 2 = (n : ℝ) ^ (2 * β + 1) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (β + 1 / 2)) 2, ← Real.rpow_mul hn_pos.le]
      congr 1; ring
    have hS2_nonneg : 0 ≤ S₂ n / 2 :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_two
    dsimp [α_n]
    symm
    rw [← Real.sqrt_sq (Real.rpow_nonneg hn_pos.le _),
      ← Real.sqrt_div hS2_nonneg (((n : ℝ) ^ (β + 1 / 2)) ^ 2),
      hpow_sq]
    congr 1; ring
  have h_upper_int : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (β + 1 / 2) * ∫ t in (0 : ℝ)..(b₀ n), Real.exp (-(S₂ n / 2) * t ^ 2))
      atTop (𝓝 (Real.sqrt (Real.pi * (1 + 2 * β) / 2))) := by
    have h_gauss_limit : Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..(α_n n * b₀ n), Real.exp (-s ^ 2))
        atTop (𝓝 (Real.sqrt Real.pi / 2)) := by
      refine tendsto_integral_exp_neg_sq.comp ?_
      have h_prod_eq : ∀ᶠ n : ℕ in atTop,
          α_n n * b₀ n = (α_n n / (n : ℝ) ^ (β + 1 / 2)) * (n : ℝ) ^ ε := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hne : (n : ℝ) ^ (β + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        dsimp [b₀]
        have hsub : -(β + 1 / 2 - ε) = ε - (β + 1 / 2) := by ring
        rw [hsub, Real.rpow_sub hn_pos]
        field_simp
      refine Tendsto.congr' (Eventually.mono h_prod_eq fun _ h ↦ h.symm) ?_
      exact Tendsto.pos_mul_atTop (Real.sqrt_pos.mpr (by positivity)) hα_lim
        ((tendsto_rpow_atTop hε0).comp tendsto_natCast_atTop_atTop)
    have h_scale_limit : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (β + 1 / 2) / α_n n)
        atTop (𝓝 (Real.sqrt (2 * (2 * β + 1)))) := by
      have hinv := hα_lim.inv₀ (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsqrt_inv : (Real.sqrt (1 / (2 * (2 * β + 1))))⁻¹ =
          Real.sqrt (2 * (2 * β + 1)) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_inv]
      rw [hsqrt_inv] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      rw [inv_div]
    have hmul := h_scale_limit.mul h_gauss_limit
    have h_prod_val : Real.sqrt (2 * (2 * β + 1)) * (Real.sqrt Real.pi / 2) =
        Real.sqrt (Real.pi * (1 + 2 * β) / 2) := by
      have h1 : Real.sqrt (2 * (2 * β + 1)) * Real.sqrt Real.pi =
          Real.sqrt (2 * (2 * β + 1) * Real.pi) :=
        (Real.sqrt_mul (by positivity) Real.pi).symm
      have h2 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [mul_div_assoc', h1, ← h2, ← Real.sqrt_div (by positivity)]
      congr 1; rw [h2]; field_simp; ring
    rw [h_prod_val] at hmul
    refine hmul.congr' ?_
    filter_upwards [hS₂_ev, eventually_ge_atTop 1] with n hS2 hn
    have hS2_nonneg : 0 ≤ S₂ n / 2 :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_two
    have hα_pos : 0 < α_n n := by
      dsimp [α_n]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have h4β : 0 < 4 * β + 2 := by linarith
      exact Real.sqrt_pos.mpr (div_pos (lt_of_lt_of_le (by positivity) hS2.1) zero_lt_two)
    have hsubst : ∫ s in (0 : ℝ)..(α_n n * b₀ n), Real.exp (-s ^ 2) =
        α_n n * ∫ t in (0 : ℝ)..(b₀ n), Real.exp (-(S₂ n / 2) * t ^ 2) := by
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun s : ℝ ↦ Real.exp (-s ^ 2)) hα_pos.ne' (a := 0) (b := b₀ n)
      rw [mul_zero, smul_eq_mul] at hcomp
      have hcomp' : ∫ s in (0 : ℝ)..(α_n n * b₀ n), Real.exp (-s ^ 2) =
          α_n n * ∫ t in (0 : ℝ)..(b₀ n), Real.exp (-(α_n n * t) ^ 2) := by
        rw [hcomp, mul_inv_cancel_left₀ hα_pos.ne']
      rw [hcomp']
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hsq : (α_n n * t) ^ 2 = (S₂ n / 2) * t ^ 2 := by
        dsimp [α_n]
        rw [mul_pow, Real.sq_sqrt hS2_nonneg]
      rw [hsq]
      congr 1; ring
    rw [hsubst]
    field_simp
  let err₄ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 - 4 * ε))
  have herr₄_lim : Tendsto (fun n : ℕ ↦ Real.exp (-err₄ n)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ -err₄ n) atTop (𝓝 0) := by
      simpa [err₄] using ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - 4 * ε)).comp
        tendsto_natCast_atTop_atTop).neg
    have hcomp : Tendsto (fun n : ℕ ↦ Real.exp (-err₄ n)) atTop (𝓝 (Real.exp 0)) :=
      Real.continuous_exp.continuousAt.tendsto.comp h0
    rwa [Real.exp_zero] at hcomp
  have h_lower_int : Tendsto (fun n : ℕ ↦
      Real.exp (-err₄ n) *
        ((n : ℝ) ^ (β + 1 / 2) * ∫ t in (0 : ℝ)..(b₀ n), Real.exp (-(S₂ n / 2) * t ^ 2)))
      atTop (𝓝 (Real.sqrt (Real.pi * (1 + 2 * β) / 2))) := by
    simpa using herr₄_lim.mul h_upper_int
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower_int h_upper_int ?_ ?_
  · filter_upwards [tendsto_order.mp ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 - ε)).comp
      tendsto_natCast_atTop_atTop) |>.2 (1 / 2 : ℝ) (by norm_num),
      eventually_ge_atTop 1] with n hn_half hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hb₀_nonneg : 0 ≤ b₀ n := Real.rpow_nonneg hn_pos.le _
    have h_pointwise : ∀ t ∈ Set.Icc (0 : ℝ) (b₀ n),
        Real.exp (-err₄ n) * Real.exp (-(S₂ n / 2) * t ^ 2) ≤ sublinearCosProd β n t := by
      intro t ht
      have h_term : ∀ k < n,
          Real.exp (-(t * (floorRpowSeq β k : ℝ)) ^ 2 / 2 -
            (t * (floorRpowSeq β k : ℝ)) ^ 4) ≤ |Real.cos (t * (floorRpowSeq β k : ℝ))| := by
        intro k hk
        have ha_nonneg : 0 ≤ (floorRpowSeq β k : ℝ) := by
          exact_mod_cast le_trans zero_le_one (one_le_floorRpowSeq hβ0.le k)
        have ha_le : (floorRpowSeq β k : ℝ) ≤ (n : ℝ) ^ β :=
          le_trans (floorRpowSeq_bounds hβ0.le k).2
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) hβ0.le)
        have hta_le : |t * (floorRpowSeq β k : ℝ)| ≤ 1 / 2 := by
          rw [abs_of_nonneg (mul_nonneg ht.1 ha_nonneg)]
          calc t * (floorRpowSeq β k : ℝ) ≤ b₀ n * (n : ℝ) ^ β :=
                mul_le_mul ht.2 ha_le ha_nonneg hb₀_nonneg
            _ = (n : ℝ) ^ (-(1 / 2 - ε)) := by
                dsimp [b₀]; rw [← Real.rpow_add hn_pos]; congr 1; ring
            _ ≤ 1 / 2 := hn_half.le
        exact le_trans (exp_neg_half_sq_sub_quartic_le_cos hta_le) (le_abs_self _)
      have hS4_le : ∑ k ∈ Finset.range n, ((floorRpowSeq β k : ℝ)) ^ 4 ≤
          (n : ℝ) ^ (4 * β + 1) := by
        calc ∑ k ∈ Finset.range n, ((floorRpowSeq β k : ℝ)) ^ 4
            ≤ ∑ _k ∈ Finset.range n, (n : ℝ) ^ (4 * β) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [Finset.mem_range] at hk
              have ha_nonneg : 0 ≤ (floorRpowSeq β k : ℝ) := by
                exact_mod_cast le_trans zero_le_one (one_le_floorRpowSeq hβ0.le k)
              have ha_le : (floorRpowSeq β k : ℝ) ≤ (n : ℝ) ^ β :=
                le_trans (floorRpowSeq_bounds hβ0.le k).2
                  (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) hβ0.le)
              calc ((floorRpowSeq β k : ℝ)) ^ 4 ≤ ((n : ℝ) ^ β) ^ 4 :=
                    pow_le_pow_left₀ ha_nonneg ha_le 4
                _ = (n : ℝ) ^ (4 * β) := by
                    rw [← Real.rpow_natCast ((n : ℝ) ^ β) 4, ← Real.rpow_mul hn_pos.le]
                    congr 1; ring
          _ = (n : ℝ) * (n : ℝ) ^ (4 * β) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = (n : ℝ) ^ (4 * β + 1) := by
              have heq : 4 * β + 1 = 1 + 4 * β := by ring
              rw [heq, Real.rpow_add hn_pos, Real.rpow_one]
      have ht4_le : t ^ 4 * ∑ k ∈ Finset.range n, ((floorRpowSeq β k : ℝ)) ^ 4 ≤ err₄ n := by
        calc t ^ 4 * ∑ k ∈ Finset.range n, ((floorRpowSeq β k : ℝ)) ^ 4
            ≤ (b₀ n) ^ 4 * (n : ℝ) ^ (4 * β + 1) :=
              mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 4) hS4_le
                (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          _ = err₄ n := by
              dsimp [b₀, err₄]
              rw [← Real.rpow_natCast ((n : ℝ) ^ (-(β + 1 / 2 - ε))) 4,
                ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
              congr 1; ring
      calc Real.exp (-err₄ n) * Real.exp (-(S₂ n / 2) * t ^ 2)
          = Real.exp (-(S₂ n / 2) * t ^ 2 - err₄ n) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (∑ k ∈ Finset.range n,
              (-(t * (floorRpowSeq β k : ℝ)) ^ 2 / 2 -
                (t * (floorRpowSeq β k : ℝ)) ^ 4)) := by
            refine Real.exp_le_exp.mpr ?_
            have hsum_eq : ∑ k ∈ Finset.range n,
                (-(t * (floorRpowSeq β k : ℝ)) ^ 2 / 2 -
                  (t * (floorRpowSeq β k : ℝ)) ^ 4) =
                -(S₂ n / 2) * t ^ 2 -
                  t ^ 4 * ∑ k ∈ Finset.range n, ((floorRpowSeq β k : ℝ)) ^ 4 := by
              simp only [sub_eq_add_neg, Finset.sum_add_distrib]
              rw [sum_neg_mul_sq_div_two β n t]
              congr 1
              rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
            rw [hsum_eq]; linarith
        _ = ∏ k ∈ Finset.range n,
              Real.exp (-(t * (floorRpowSeq β k : ℝ)) ^ 2 / 2 -
                (t * (floorRpowSeq β k : ℝ)) ^ 4) := Real.exp_sum _ _
        _ ≤ sublinearCosProd β n t :=
            prod_range_le_prod_range n (fun _ _ ↦ Real.exp_nonneg _) h_term
    have hint_mono := intervalIntegral.integral_mono_on (μ := volume) hb₀_nonneg
      (((Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2))).const_mul _).intervalIntegrable _ _)
      ((continuous_sublinearCosProd β n).intervalIntegrable _ _) h_pointwise
    rw [intervalIntegral.integral_const_mul] at hint_mono
    change Real.exp (-err₄ n) * ∫ t in (0 : ℝ)..(b₀ n), Real.exp (-(S₂ n / 2) * t ^ 2) ≤
      ∫ t in (0 : ℝ)..(b₀ n), sublinearCosProd β n t at hint_mono
    dsimp [b₀] at hint_mono
    have h_mul_pos : 0 ≤ (n : ℝ) ^ (β + 1 / 2) := Real.rpow_nonneg hn_pos.le _
    have hmul_mono := mul_le_mul_of_nonneg_left hint_mono h_mul_pos
    linarith only [hmul_mono]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hb₀_nonneg : 0 ≤ b₀ n := Real.rpow_nonneg hn_pos.le _
    have h_pointwise : ∀ t ∈ Set.Icc (0 : ℝ) (b₀ n),
        sublinearCosProd β n t ≤ Real.exp (-(S₂ n / 2) * t ^ 2) := by
      intro t ht
      have h_term : ∀ k < n,
          |Real.cos (t * (floorRpowSeq β k : ℝ))| ≤
            Real.exp (-(t * (floorRpowSeq β k : ℝ)) ^ 2 / 2) := by
        intro k hk
        have ha_nonneg : 0 ≤ (floorRpowSeq β k : ℝ) := by
          exact_mod_cast le_trans zero_le_one (one_le_floorRpowSeq hβ0.le k)
        have ha_le : (floorRpowSeq β k : ℝ) ≤ (n : ℝ) ^ β :=
          le_trans (floorRpowSeq_bounds hβ0.le k).2
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) hβ0.le)
        have hta_le : |t * (floorRpowSeq β k : ℝ)| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg ht.1 ha_nonneg)]
          have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          calc t * (floorRpowSeq β k : ℝ) ≤ b₀ n * (n : ℝ) ^ β :=
                mul_le_mul ht.2 ha_le ha_nonneg hb₀_nonneg
            _ = (n : ℝ) ^ (-(1 / 2 - ε)) := by
                dsimp [b₀]; rw [← Real.rpow_add hn_pos]; congr 1; ring
            _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith)
        exact abs_cos_le_exp_neg_half_sq hta_le
      calc sublinearCosProd β n t
          ≤ ∏ k ∈ Finset.range n, Real.exp (-(t * (floorRpowSeq β k : ℝ)) ^ 2 / 2) :=
            prod_range_le_prod_range n (fun _ _ ↦ abs_nonneg _) h_term
        _ = Real.exp (∑ k ∈ Finset.range n, -(t * (floorRpowSeq β k : ℝ)) ^ 2 / 2) :=
            (Real.exp_sum _ _).symm
        _ = Real.exp (-(S₂ n / 2) * t ^ 2) := by
            rw [sum_neg_mul_sq_div_two β n t]
    have hint_mono := intervalIntegral.integral_mono_on (μ := volume) hb₀_nonneg
      ((continuous_sublinearCosProd β n).intervalIntegrable _ _)
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_pow 2))).intervalIntegrable _ _) h_pointwise
    exact mul_le_mul_of_nonneg_left hint_mono (Real.rpow_nonneg hn_pos.le _)

private lemma sublinear_case1_tendsto {β ε : ℝ} (hβ0 : 0 < β) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (β + 1 / 2) *
        ∫ t in ((n : ℝ) ^ (-(β + 1 / 2 - ε)))..((n : ℝ) ^ (-β)), sublinearCosProd β n t)
      atTop (𝓝 0) := by
  let S₂ : ℕ → ℝ := sublinearSqSum β
  let b₀ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(β + 1 / 2 - ε))
  let b₁ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-β)
  let c₂ : ℝ := 1 / (8 * β + 4)
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (exp_neg_pow_mul_rpow_tendsto_zero hc₂_pos (show 0 < 2 * ε by positivity)
      (A := β + 1 / 2))
    ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hb₀_le_b₁ : b₀ n ≤ b₁ n := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    exact mul_nonneg (Real.rpow_nonneg hn_pos.le _)
      (intervalIntegral.integral_nonneg hb₀_le_b₁ fun t _ ↦ sublinearCosProd_nonneg β n t)
  · filter_upwards [eventually_sublinearSqSum_bounds hβ0, eventually_ge_atTop 1] with n hS2 hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hb₀_le_b₁ : b₀ n ≤ b₁ n := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hb₁_le1 : b₁ n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith)
    have h_pw : ∀ t ∈ Set.Icc (b₀ n) (b₁ n),
        sublinearCosProd β n t ≤ Real.exp (-c₂ * (n : ℝ) ^ (2 * ε)) := by
      intro t ht
      have ht_nonneg : 0 ≤ t := le_trans (Real.rpow_nonneg hn_pos.le _) ht.1
      have h_term : ∀ k < n,
          |Real.cos (t * (floorRpowSeq β k : ℝ))| ≤
            Real.exp (-(t * (floorRpowSeq β k : ℝ)) ^ 2 / 2) := by
        intro k hk
        have ha_nonneg : 0 ≤ (floorRpowSeq β k : ℝ) := by
          exact_mod_cast le_trans zero_le_one (one_le_floorRpowSeq hβ0.le k)
        have ha_le : (floorRpowSeq β k : ℝ) ≤ (n : ℝ) ^ β :=
          le_trans (floorRpowSeq_bounds hβ0.le k).2
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) hβ0.le)
        have hta_le : |t * (floorRpowSeq β k : ℝ)| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg ht_nonneg ha_nonneg)]
          calc t * (floorRpowSeq β k : ℝ) ≤ b₁ n * (n : ℝ) ^ β :=
                mul_le_mul ht.2 ha_le ha_nonneg (Real.rpow_nonneg hn_pos.le _)
            _ = 1 := by dsimp [b₁]; rw [← Real.rpow_add hn_pos]; simp
        exact abs_cos_le_exp_neg_half_sq hta_le
      have hexp_bound : -(S₂ n / 2) * t ^ 2 ≤ -c₂ * (n : ℝ) ^ (2 * ε) := by
        have ht2 : (b₀ n) ^ 2 ≤ t ^ 2 :=
          pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) ht.1 2
        have hb0_sq : (b₀ n) ^ 2 = (n : ℝ) ^ (-(2 * β + 1 - 2 * ε)) := by
          dsimp [b₀]; rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le]
          congr 1; ring
        have hpow_id : (n : ℝ) ^ (2 * β + 1) * (n : ℝ) ^ (-(2 * β + 1 - 2 * ε)) =
            (n : ℝ) ^ (2 * ε) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        have hprod1 : c₂ * (n : ℝ) ^ (2 * ε) ≤ (S₂ n / 2) * (b₀ n) ^ 2 := by
          rw [hb0_sq, ← hpow_id]
          have h1 := mul_le_mul_of_nonneg_right hS2.1
            (Real.rpow_nonneg hn_pos.le (-(2 * β + 1 - 2 * ε)))
          have h2 : 1 / (4 * β + 2) * (n : ℝ) ^ (2 * β + 1) *
              (n : ℝ) ^ (-(2 * β + 1 - 2 * ε)) / 2 =
              c₂ * ((n : ℝ) ^ (2 * β + 1) * (n : ℝ) ^ (-(2 * β + 1 - 2 * ε))) := by
            dsimp [c₂]; field_simp; ring
          linarith
        have hprod2 : (S₂ n / 2) * (b₀ n) ^ 2 ≤ (S₂ n / 2) * t ^ 2 :=
          mul_le_mul_of_nonneg_left ht2
            (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_two)
        linarith
      calc sublinearCosProd β n t
          ≤ ∏ k ∈ Finset.range n, Real.exp (-(t * (floorRpowSeq β k : ℝ)) ^ 2 / 2) :=
            prod_range_le_prod_range n (fun _ _ ↦ abs_nonneg _) h_term
        _ = Real.exp (-(S₂ n / 2) * t ^ 2) := by
            rw [← Real.exp_sum, sum_neg_mul_sq_div_two β n t]
        _ ≤ Real.exp (-c₂ * (n : ℝ) ^ (2 * ε)) := Real.exp_le_exp.mpr hexp_bound
    have hint_le : ∫ t in (b₀ n)..(b₁ n), sublinearCosProd β n t ≤
        Real.exp (-c₂ * (n : ℝ) ^ (2 * ε)) := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) hb₀_le_b₁
        ((continuous_sublinearCosProd β n).intervalIntegrable _ _)
        ((continuous_const (y := Real.exp (-c₂ * (n : ℝ) ^ (2 * ε)))).intervalIntegrable _ _) h_pw
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
      have hlen : b₁ n - b₀ n ≤ 1 := by
        have : 0 ≤ b₀ n := Real.rpow_nonneg hn_pos.le _; linarith
      nlinarith [Real.exp_pos (-c₂ * (n : ℝ) ^ (2 * ε))]
    exact mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hn_pos.le _)

private lemma sublinear_case2_tendsto {β c₁ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hc₁ : 2 ≤ c₁) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (β + 1 / 2) *
        ∫ t in ((n : ℝ) ^ (-β))..(c₁ * (n : ℝ) ^ (-β)), sublinearCosProd β n t)
      atTop (𝓝 0) := by
  let S₂ : ℕ → ℝ := sublinearSqSum β
  let b₁ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-β)
  let b₂ : ℕ → ℝ := fun n ↦ c₁ * (n : ℝ) ^ (-β)
  have hc₁_pos : 0 < c₁ := by linarith
  have h2β_pos : 0 < 2 * β + 1 := by linarith
  let r : ℝ := c₁ ^ (-(1 / β))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hc₁_pos _
  have hr_lt1 : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_lt_zero.mpr (one_div_pos.mpr hβ0))
  let c₃ : ℝ := r ^ (2 * β + 1) / (64 * β + 32)
  have hc₃_pos : 0 < c₃ := by dsimp [c₃]; positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (exp_neg_pow_mul_rpow_tendsto_zero hc₃_pos zero_lt_one (A := β + 1 / 2))
    ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hb₁_le_b₂ : b₁ n ≤ b₂ n := by
      dsimp [b₁, b₂]; nlinarith [Real.rpow_pos_of_pos hn_pos (-β)]
    exact mul_nonneg (Real.rpow_nonneg hn_pos.le _)
      (intervalIntegral.integral_nonneg hb₁_le_b₂ fun t _ ↦ sublinearCosProd_nonneg β n t)
  · have hm_tendsto : Tendsto (fun n : ℕ ↦ Nat.floor (r * (n : ℝ))) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr_pos)
    filter_upwards [hm_tendsto.eventually (eventually_sublinearSqSum_bounds hβ0),
      tendsto_order.mp ((tendsto_rpow_neg_atTop hβ0).comp
        tendsto_natCast_atTop_atTop) |>.2 (1 / c₁) (by positivity),
      tendsto_atTop.mp hm_tendsto 1,
      eventually_ge_atTop (Nat.ceil (2 / r) + 1)] with n hS2m hb_small hm1 hn_big
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb₁_le_b₂ : b₁ n ≤ b₂ n := by
      dsimp [b₁, b₂]; nlinarith [Real.rpow_pos_of_pos hn_pos (-β)]
    have hb₂_le1 : b₂ n ≤ 1 := by
      dsimp [b₂] at hb_small ⊢
      have := (le_div_iff₀' hc₁_pos).mp hb_small.le
      linarith
    let m : ℕ := Nat.floor (r * (n : ℝ))
    have hm_le_n : m ≤ n := by
      have h1 : (m : ℝ) ≤ r * (n : ℝ) := Nat.floor_le (by positivity)
      have h2 : (m : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast h2
    have hm_ge_half : (r / 2) * (n : ℝ) ≤ (m : ℝ) := by
      have h1 : r * (n : ℝ) - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one (r * (n : ℝ))]
      have h2 : (2 / r) ≤ (n : ℝ) := by
        have := Nat.le_ceil (2 / r)
        have : (Nat.ceil (2 / r) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil _ ≤ n)
        linarith
      have h3 : 1 ≤ (r / 2) * (n : ℝ) := by
        have := (div_le_iff₀' hr_pos).mp h2
        linarith
      linarith
    have h_pw : ∀ t ∈ Set.Icc (b₁ n) (b₂ n),
        sublinearCosProd β n t ≤ Real.exp (-c₃ * (n : ℝ) ^ (1 : ℝ)) := by
      intro t ht
      have ht_nonneg : 0 ≤ t := le_trans (Real.rpow_nonneg hn_pos.le _) ht.1
      have h_term : ∀ k < m,
          |Real.cos (t * (floorRpowSeq β k : ℝ))| ≤
            Real.exp (-(t * (floorRpowSeq β k : ℝ)) ^ 2 / 2) := by
        intro k hk
        have ha_nonneg : 0 ≤ (floorRpowSeq β k : ℝ) := by
          exact_mod_cast le_trans zero_le_one (one_le_floorRpowSeq hβ0.le k)
        have ha_le : (floorRpowSeq β k : ℝ) ≤ (m : ℝ) ^ β :=
          le_trans (floorRpowSeq_bounds hβ0.le k).2
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) hβ0.le)
        have hm_rpow : (m : ℝ) ^ β ≤ (r * (n : ℝ)) ^ β :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) hβ0.le
        have hr_pow : c₁ * r ^ β = 1 := by
          dsimp [r]
          rw [← Real.rpow_mul hc₁_pos.le, neg_mul, one_div_mul_cancel hβ0.ne',
            Real.rpow_neg hc₁_pos.le, Real.rpow_one, mul_inv_cancel₀ hc₁_pos.ne']
        have hta_le : |t * (floorRpowSeq β k : ℝ)| ≤ 1 := by
          rw [abs_of_nonneg (mul_nonneg ht_nonneg ha_nonneg)]
          calc t * (floorRpowSeq β k : ℝ) ≤ b₂ n * (r * (n : ℝ)) ^ β :=
                mul_le_mul ht.2 (le_trans ha_le hm_rpow) ha_nonneg
                  (mul_nonneg hc₁_pos.le (Real.rpow_nonneg hn_pos.le _))
            _ = (c₁ * r ^ β) * ((n : ℝ) ^ (-β) * (n : ℝ) ^ β) := by
                dsimp [b₂]; rw [Real.mul_rpow hr_pos.le hn_pos.le]; ring
            _ = 1 := by rw [hr_pow, ← Real.rpow_add hn_pos]; simp
        exact abs_cos_le_exp_neg_half_sq hta_le
      have hexp_bound : -(S₂ m / 2) * t ^ 2 ≤ -c₃ * (n : ℝ) ^ (1 : ℝ) := by
        have ht2 : (b₁ n) ^ 2 ≤ t ^ 2 :=
          pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) ht.1 2
        have hS2_lo : (1 / (4 * β + 2)) * ((r / 2) * (n : ℝ)) ^ (2 * β + 1) ≤ S₂ m :=
          le_trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hm_ge_half h2β_pos.le) (by positivity)) hS2m.1
        have hb1_sq : (b₁ n) ^ 2 = (n : ℝ) ^ (-(2 * β)) := by
          dsimp [b₁]; rw [← Real.rpow_natCast ((n : ℝ) ^ (-β)) 2, ← Real.rpow_mul hn_pos.le]
          congr 1; ring
        have hhalf_pow : (1 / 8 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * β + 1) := by
          have h1 : (1 / 2 : ℝ) ^ (3 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * β + 1) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
          have h2 : (1 / 2 : ℝ) ^ (3 : ℝ) = 1 / 8 := by norm_num
          linarith
        have hS2_half : c₃ * (n : ℝ) ^ (2 * β + 1) ≤ S₂ m / 2 := by
          have hr_div : (r / 2) ^ (2 * β + 1) = r ^ (2 * β + 1) * (1 / 2 : ℝ) ^ (2 * β + 1) := by
            rw [div_eq_mul_one_div, Real.mul_rpow hr_pos.le (by norm_num)]
          rw [Real.mul_rpow (by positivity) hn_pos.le, hr_div] at hS2_lo
          dsimp [c₃]
          have hcoeff : r ^ (2 * β + 1) / (64 * β + 32) =
              ((1 / (4 * β + 2)) * (r ^ (2 * β + 1) * (1 / 8))) / 2 := by field_simp; ring
          rw [hcoeff]
          have h1 : (1 / (4 * β + 2)) * (r ^ (2 * β + 1) * (1 / 8)) * (n : ℝ) ^ (2 * β + 1) ≤
              (1 / (4 * β + 2)) * (r ^ (2 * β + 1) * (1 / 2 : ℝ) ^ (2 * β + 1)) *
                (n : ℝ) ^ (2 * β + 1) := by gcongr
          linarith
        have hpow_id : (n : ℝ) ^ (2 * β + 1) * (n : ℝ) ^ (-(2 * β)) = (n : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        have hprod1 : c₃ * (n : ℝ) ^ (1 : ℝ) ≤ (S₂ m / 2) * (b₁ n) ^ 2 := by
          rw [hb1_sq, ← hpow_id, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hS2_half (Real.rpow_nonneg hn_pos.le _)
        have hprod2 : (S₂ m / 2) * (b₁ n) ^ 2 ≤ (S₂ m / 2) * t ^ 2 :=
          mul_le_mul_of_nonneg_left ht2
            (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_two)
        linarith
      calc sublinearCosProd β n t
          ≤ sublinearCosProd β m t := sublinearCosProd_anti β hm_le_n t
        _ ≤ ∏ k ∈ Finset.range m, Real.exp (-(t * (floorRpowSeq β k : ℝ)) ^ 2 / 2) :=
            prod_range_le_prod_range m (fun _ _ ↦ abs_nonneg _) h_term
        _ = Real.exp (-(S₂ m / 2) * t ^ 2) := by
            rw [← Real.exp_sum, sum_neg_mul_sq_div_two β m t]
        _ ≤ Real.exp (-c₃ * (n : ℝ) ^ (1 : ℝ)) := Real.exp_le_exp.mpr hexp_bound
    have hint_le : ∫ t in (b₁ n)..(b₂ n), sublinearCosProd β n t ≤
        Real.exp (-c₃ * (n : ℝ) ^ (1 : ℝ)) := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) hb₁_le_b₂
        ((continuous_sublinearCosProd β n).intervalIntegrable _ _)
        ((continuous_const (y := Real.exp (-c₃ * (n : ℝ) ^ (1 : ℝ)))).intervalIntegrable _ _) h_pw
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
      have hlen : b₂ n - b₁ n ≤ 1 := by
        have : 0 ≤ b₁ n := Real.rpow_nonneg hn_pos.le _; linarith
      nlinarith [Real.exp_pos (-c₃ * (n : ℝ) ^ (1 : ℝ))]
    exact mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hn_pos.le _)

private lemma sublinear_case3_part2 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {n M_n m₀ : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ)) (hn1 : 1 ≤ n)
    (hMn_ge1 : 1 ≤ M_n) (hMn_le_nβ : (M_n : ℝ) ≤ (n : ℝ) ^ β)
    (hMn_ge_half : (n : ℝ) ^ β / 2 ≤ (M_n : ℝ))
    (hm₀_ge1 : 1 ≤ m₀) (hm₀_lt_Mn : m₀ + 1 ≤ M_n)
    (hm₀_floor : m₀ = Nat.floor ((1 - β) * (M_n : ℝ)))
    (hb_nβ : (n : ℝ) ^ (-β) < β ^ 2 / (384 * max 1 ((2 : ℝ) ^ (1 / β - 1)) * max 1 (1 / β)))
    (hb_n1β : (n : ℝ) ^ (-(1 - β)) < β / 192)
    {t : ℝ} (ht_lo : max 2 (48 * Real.pi / β ^ 2) * (n : ℝ) ^ (-β) ≤ t)
    (ht_hi : t ≤ Real.pi / 2) :
    ∑ m ∈ Finset.Icc (m₀ + 1) (M_n - 1),
      (((Nat.ceil (((m + 1 : ℕ) : ℝ) ^ (1 / β)) - 1) -
        (Nat.ceil ((m : ℝ) ^ (1 / β)) - 1) : ℕ) : ℝ) * Real.cos (2 * t * (m : ℝ)) ≤
      (((1 - (1 - β)) * (1 - (1 - β) ^ (1 / β - 1))) / β) * (n : ℝ) + (β / 16) * (n : ℝ) := by
  let s : ℕ → ℕ := fun m ↦ Nat.ceil ((m : ℝ) ^ (1 / β)) - 1
  let c₁ : ℝ := max 2 (48 * Real.pi / β ^ 2)
  let b₂ : ℕ → ℝ := fun n ↦ c₁ * (n : ℝ) ^ (-β)
  let r : ℝ := 1 - β
  have hr_pos : 0 < r := by dsimp [r]; linarith only [hβ1]
  have hr_lt1 : r < 1 := by dsimp [r]; linarith only [hβ0]
  have hinv_gt1 : 1 < 1 / β := one_lt_one_div hβ0 hβ1
  let K_err : ℝ := β ^ 2 / (384 * max 1 ((2 : ℝ) ^ (1 / β - 1)) * max 1 (1 / β))
  have hnβ_le_K : (n : ℝ) ^ (-β) ≤ K_err := hb_nβ.le
  have hm₀_eq : m₀ = Nat.floor (r * (M_n : ℝ)) := hm₀_floor
  have hm₀_le_floor : (m₀ : ℝ) ≤ r * (M_n : ℝ) := hm₀_eq ▸ Nat.floor_le (by positivity)
  have hfloor_lt_m₀ : r * (M_n : ℝ) < (m₀ : ℝ) + 1 := hm₀_eq ▸ Nat.lt_floor_add_one (r * (M_n : ℝ))
  have ht : t ∈ Set.Icc (b₂ n) (Real.pi / 2) := ⟨ht_lo, ht_hi⟩
  let A_lo : ℝ := (1 / β) * (m₀ : ℝ) ^ (1 / β - 1) - 1
  let A_hi : ℝ := (1 / β) * (M_n : ℝ) ^ (1 / β - 1) + 1
  have h_diff_A : ∀ m ∈ Finset.Icc (m₀ + 1) (M_n - 1),
      A_lo ≤ ((s (m + 1) - s m : ℕ) : ℝ) ∧ ((s (m + 1) - s m : ℕ) : ℝ) ≤ A_hi := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hdiff_s : ((s (m + 1) - s m : ℕ) : ℝ) =
        ((Nat.ceil (((m + 1 : ℕ) : ℝ) ^ (1 / β)) -
          Nat.ceil ((m : ℝ) ^ (1 / β)) : ℕ) : ℝ) := by
      have hc1 : 1 ≤ Nat.ceil (((m + 1 : ℕ) : ℝ) ^ (1 / β)) :=
        Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
      have hc0 : 1 ≤ Nat.ceil ((m : ℝ) ^ (1 / β)) :=
        Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
      dsimp [s]; congr 1; omega
    rw [hdiff_s]
    have hb := rpow_plateau_diff_bounds hβ0 hβ1 m (by omega)
    have hlo : A_lo ≤ (1 / β) * (m : ℝ) ^ (1 / β - 1) - 1 := by
      dsimp [A_lo]
      have : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
      gcongr
    have hhi : (1 / β) * ((m + 1 : ℕ) : ℝ) ^ (1 / β - 1) + 1 ≤ A_hi := by
      dsimp [A_hi]
      have : ((m + 1 : ℕ) : ℝ) ≤ (M_n : ℝ) := Nat.cast_le.mpr (by omega)
      gcongr
    exact ⟨le_trans hlo hb.1, le_trans hb.2 hhi⟩
  have hA_lo_le_hi : A_lo ≤ A_hi := by
    dsimp [A_lo, A_hi]
    have hm₀_le_Mn : (m₀ : ℝ) ≤ (M_n : ℝ) := Nat.cast_le.mpr (by omega)
    have hrpow : (m₀ : ℝ) ^ (1 / β - 1) ≤ (M_n : ℝ) ^ (1 / β - 1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hm₀_le_Mn (by linarith only [hinv_gt1])
    have h1β : 0 < 1 / β := by positivity
    nlinarith only [hrpow, h1β]
  have h_term_le : ∀ m ∈ Finset.Icc (m₀ + 1) (M_n - 1),
      ((s (m + 1) - s m : ℕ) : ℝ) * Real.cos (2 * t * (m : ℝ)) ≤
        (A_hi - A_lo) + A_lo * Real.cos (2 * t * (m : ℝ)) := by
    intro m hm
    obtain ⟨hlo, hhi⟩ := h_diff_A m hm
    rcases le_or_gt 0 (Real.cos (2 * t * (m : ℝ))) with hc_ge | hc_lt
    · have h1 : ((s (m + 1) - s m : ℕ) : ℝ) * Real.cos (2 * t * (m : ℝ)) ≤
          A_hi * Real.cos (2 * t * (m : ℝ)) := mul_le_mul_of_nonneg_right hhi hc_ge
      have h2 : (A_hi - A_lo) * Real.cos (2 * t * (m : ℝ)) ≤ (A_hi - A_lo) * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by linarith)
      linarith
    · have h1 : ((s (m + 1) - s m : ℕ) : ℝ) * Real.cos (2 * t * (m : ℝ)) ≤
          A_lo * Real.cos (2 * t * (m : ℝ)) :=
        mul_le_mul_of_nonpos_right hlo hc_lt.le
      linarith
  have hsum_step :
      ∑ m ∈ Finset.Icc (m₀ + 1) (M_n - 1),
        ((s (m + 1) - s m : ℕ) : ℝ) * Real.cos (2 * t * (m : ℝ)) ≤
        ((M_n - 1 - m₀ : ℕ) : ℝ) * (A_hi - A_lo) +
          |A_lo| * |∑ m ∈ Finset.Icc (m₀ + 1) (M_n - 1), Real.cos (2 * t * (m : ℝ))| := by
    have hcard_eq : (Finset.Icc (m₀ + 1) (M_n - 1)).card = M_n - 1 - m₀ := by
      generalize M_n = M at hm₀_lt_Mn ⊢
      generalize m₀ = m at hm₀_lt_Mn ⊢
      rw [Nat.card_Icc]; omega
    calc ∑ m ∈ Finset.Icc (m₀ + 1) (M_n - 1),
            ((s (m + 1) - s m : ℕ) : ℝ) * Real.cos (2 * t * (m : ℝ))
        ≤ ∑ m ∈ Finset.Icc (m₀ + 1) (M_n - 1),
            ((A_hi - A_lo) + A_lo * Real.cos (2 * t * (m : ℝ))) :=
          Finset.sum_le_sum h_term_le
      _ = ((M_n - 1 - m₀ : ℕ) : ℝ) * (A_hi - A_lo) +
            A_lo * ∑ m ∈ Finset.Icc (m₀ + 1) (M_n - 1), Real.cos (2 * t * (m : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard_eq,
            nsmul_eq_mul]
      _ ≤ ((M_n - 1 - m₀ : ℕ) : ℝ) * (A_hi - A_lo) +
            |A_lo| * |∑ m ∈ Finset.Icc (m₀ + 1) (M_n - 1), Real.cos (2 * t * (m : ℝ))| := by
          linarith [le_abs_self (A_lo *
            ∑ m ∈ Finset.Icc (m₀ + 1) (M_n - 1), Real.cos (2 * t * (m : ℝ))),
            abs_mul A_lo (∑ m ∈ Finset.Icc (m₀ + 1) (M_n - 1), Real.cos (2 * t * (m : ℝ)))]
  have hm₀_ge_rMn : r * (M_n : ℝ) - 1 ≤ (m₀ : ℝ) := by
    linarith [hfloor_lt_m₀]
  have hlen_le : ((M_n - 1 - m₀ : ℕ) : ℝ) ≤ (1 - r) * (M_n : ℝ) := by
    have hcast : ((M_n - 1 - m₀ : ℕ) : ℝ) = (M_n : ℝ) - 1 - (m₀ : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hrMn_sub_m0 : (r * (M_n : ℝ)) ^ (1 / β - 1) - (m₀ : ℝ) ^ (1 / β - 1) ≤
      max ((1 / β) * (M_n : ℝ) ^ (1 / β - 1) * (n : ℝ) ^ (-β) * 2) 1 := by
    rcases le_or_gt (r * (M_n : ℝ)) (m₀ : ℝ) with hle | hlt
    · have h1 : (r * (M_n : ℝ)) ^ (1 / β - 1) ≤ (m₀ : ℝ) ^ (1 / β - 1) :=
        Real.rpow_le_rpow (by positivity) hle (by linarith)
      exact le_trans (by linarith only [h1]) (le_max_right _ _)
    · have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀_ge1
      rcases le_or_gt (1 / β - 1) 1 with hexp_le1 | hexp_gt1
      · have hdiff_le1 : r * (M_n : ℝ) - (m₀ : ℝ) ≤ 1 := by linarith
        have h1 : (r * (M_n : ℝ)) ^ (1 / β - 1) ≤ ((m₀ : ℝ) + 1) ^ (1 / β - 1) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        have h_slope : ∃ ξ ∈ Set.Ioo (m₀ : ℝ) ((m₀ : ℝ) + 1),
            ((m₀ : ℝ) + 1) ^ (1 / β - 1) - (m₀ : ℝ) ^ (1 / β - 1) =
              (1 / β - 1) * ξ ^ (1 / β - 2) * (((m₀ : ℝ) + 1) - (m₀ : ℝ)) := by
          have hlt_m0 : (m₀ : ℝ) < (m₀ : ℝ) + 1 := lt_add_one _
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 / β - 1))
            (fun x : ℝ ↦ (1 / β - 1) * x ^ (1 / β - 2)) hlt_m0
            (fun x hx ↦ (Real.continuousAt_rpow_const x _
              (Or.inl (lt_of_lt_of_le hm₀_pos hx.1).ne')).continuousWithinAt)
            (fun x hx ↦ by
              have hd := Real.hasDerivAt_rpow_const (p := 1 / β - 1)
                (Or.inl (lt_trans hm₀_pos hx.1).ne')
              have heq_p : 1 / β - 1 - 1 = 1 / β - 2 := by ring
              rwa [heq_p] at hd)
          have hsub_ne : ((m₀ : ℝ) + 1) - (m₀ : ℝ) ≠ 0 := by ring_nf; exact one_ne_zero
          exact ⟨ξ, hξ, ((eq_div_iff hsub_ne).mp hslope).symm⟩
        obtain ⟨ξ, hξ, hξ_eq⟩ := h_slope
        have hξ_ge1 : 1 ≤ ξ := by
          have : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_ge1
          linarith [hξ.1]
        have hξ_pow_le1 : ξ ^ (1 / β - 2) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hξ_ge1 (by linarith)
        have h_le1 : (r * (M_n : ℝ)) ^ (1 / β - 1) - (m₀ : ℝ) ^ (1 / β - 1) ≤ 1 := by
          have hsub1 : ((m₀ : ℝ) + 1) - (m₀ : ℝ) = 1 := by ring
          rw [hsub1, mul_one] at hξ_eq
          have hexp_nonneg : 0 ≤ 1 / β - 1 := by linarith only [hinv_gt1]
          have hξ_pow_nonneg : 0 ≤ ξ ^ (1 / β - 2) :=
            Real.rpow_nonneg (lt_trans hm₀_pos hξ.1).le _
          nlinarith only [h1, hξ_eq, hξ_pow_le1, hexp_le1, hexp_nonneg, hξ_pow_nonneg]
        exact le_trans h_le1 (le_max_right _ _)
      · have h_slope : ∃ ξ ∈ Set.Ioo (m₀ : ℝ) (r * (M_n : ℝ)),
            (r * (M_n : ℝ)) ^ (1 / β - 1) - (m₀ : ℝ) ^ (1 / β - 1) =
              (1 / β - 1) * ξ ^ (1 / β - 2) * (r * (M_n : ℝ) - (m₀ : ℝ)) := by
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 / β - 1))
            (fun x : ℝ ↦ (1 / β - 1) * x ^ (1 / β - 2)) hlt
            (fun x hx ↦ (Real.continuousAt_rpow_const x _
              (Or.inl (lt_of_lt_of_le hm₀_pos hx.1).ne')).continuousWithinAt)
            (fun x hx ↦ by
              have hd := Real.hasDerivAt_rpow_const (p := 1 / β - 1)
                (Or.inl (lt_trans hm₀_pos hx.1).ne')
              have heq_p : 1 / β - 1 - 1 = 1 / β - 2 := by ring
              rwa [heq_p] at hd)
          exact ⟨ξ, hξ, ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope).symm⟩
        obtain ⟨ξ, hξ, hξ_eq⟩ := h_slope
        have hξ_le : ξ ≤ (M_n : ℝ) := by
          have : r * (M_n : ℝ) ≤ 1 * (M_n : ℝ) :=
            mul_le_mul_of_nonneg_right hr_lt1.le (Nat.cast_nonneg _)
          linarith [hξ.2]
        have hξ_pow : ξ ^ (1 / β - 2) ≤ (M_n : ℝ) ^ (1 / β - 2) :=
          Real.rpow_le_rpow (lt_trans hm₀_pos hξ.1).le hξ_le (by linarith)
        have hMn_split : (M_n : ℝ) ^ (1 / β - 2) =
            (M_n : ℝ) ^ (1 / β - 1) * (M_n : ℝ) ^ (-1 : ℝ) := by
          have hMn_pos : (0 : ℝ) < (M_n : ℝ) := Nat.cast_pos.mpr hMn_ge1
          rw [← Real.rpow_add hMn_pos]; congr 1; ring
        have hMn_inv : (M_n : ℝ) ^ (-1 : ℝ) ≤ 2 * (n : ℝ) ^ (-β) := by
          have hMn_pos : (0 : ℝ) < (M_n : ℝ) := Nat.cast_pos.mpr hMn_ge1
          rw [Real.rpow_neg_one, inv_eq_one_div, div_le_iff₀ hMn_pos]
          have h1 : (n : ℝ) ^ β * (n : ℝ) ^ (-β) = 1 := by
            rw [← Real.rpow_add hn_pos]; simp
          have hnβ_pos := Real.rpow_pos_of_pos hn_pos (-β)
          nlinarith only [h1, hMn_ge_half, hnβ_pos]
        rw [hξ_eq]
        have hdiff_le1 : r * (M_n : ℝ) - (m₀ : ℝ) ≤ 1 := by linarith
        have h1 : (1 / β - 1) * ξ ^ (1 / β - 2) * (r * (M_n : ℝ) - (m₀ : ℝ)) ≤
            (1 / β) * ((M_n : ℝ) ^ (1 / β - 1) * (2 * (n : ℝ) ^ (-β))) * 1 := by
          have hpos_a : 0 ≤ 1 / β - 1 := by linarith only [hexp_gt1]
          have hpos_b : 0 ≤ ξ ^ (1 / β - 2) :=
            Real.rpow_nonneg (lt_trans hm₀_pos hξ.1).le _
          have hpos_c : 0 ≤ r * (M_n : ℝ) - (m₀ : ℝ) := by linarith only [hlt]
          have h_ξ_bound : ξ ^ (1 / β - 2) ≤ (M_n : ℝ) ^ (1 / β - 1) * (2 * (n : ℝ) ^ (-β)) := by
            calc ξ ^ (1 / β - 2) ≤ (M_n : ℝ) ^ (1 / β - 2) := hξ_pow
              _ = (M_n : ℝ) ^ (1 / β - 1) * (M_n : ℝ) ^ (-1 : ℝ) := hMn_split
              _ ≤ (M_n : ℝ) ^ (1 / β - 1) * (2 * (n : ℝ) ^ (-β)) :=
                  mul_le_mul_of_nonneg_left hMn_inv (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          have hstep1 : (1 / β - 1) * ξ ^ (1 / β - 2) ≤
              (1 / β) * ((M_n : ℝ) ^ (1 / β - 1) * (2 * (n : ℝ) ^ (-β))) :=
            mul_le_mul (by linarith only) h_ξ_bound hpos_b (by positivity)
          exact mul_le_mul hstep1 hdiff_le1 hpos_c (by positivity)
        exact le_trans (by linarith only [h1]) (le_max_left _ _)
  have h_Adiff_bound :
      ((M_n - 1 - m₀ : ℕ) : ℝ) * (A_hi - A_lo) ≤
        (((1 - r) * (1 - r ^ (1 / β - 1))) / β) * (n : ℝ) + (β / 24) * (n : ℝ) := by
    have hMn_rpow : (M_n : ℝ) ^ (1 / β) ≤ (n : ℝ) := by
      calc (M_n : ℝ) ^ (1 / β) ≤ ((n : ℝ) ^ β) ^ (1 / β) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hMn_le_nβ (by positivity)
        _ = (n : ℝ) := by
            rw [← Real.rpow_mul hn_pos.le, mul_one_div_cancel hβ0.ne', Real.rpow_one]
    have hMn_prod : (M_n : ℝ) * (M_n : ℝ) ^ (1 / β - 1) = (M_n : ℝ) ^ (1 / β) := by
      have hMn_pos : (0 : ℝ) < (M_n : ℝ) := Nat.cast_pos.mpr hMn_ge1
      have heq : 1 + (1 / β - 1) = 1 / β := by ring
      calc (M_n : ℝ) * (M_n : ℝ) ^ (1 / β - 1)
          = (M_n : ℝ) ^ (1 : ℝ) * (M_n : ℝ) ^ (1 / β - 1) := by rw [Real.rpow_one]
        _ = (M_n : ℝ) ^ (1 + (1 / β - 1)) := (Real.rpow_add hMn_pos _ _).symm
        _ = (M_n : ℝ) ^ (1 / β) := by rw [heq]
    have hAdiff_eq : A_hi - A_lo =
        (1 / β) * (1 - r ^ (1 / β - 1)) * (M_n : ℝ) ^ (1 / β - 1) +
        (1 / β) * ((r * (M_n : ℝ)) ^ (1 / β - 1) - (m₀ : ℝ) ^ (1 / β - 1)) + 2 := by
      dsimp [A_hi, A_lo]
      rw [Real.mul_rpow hr_pos.le (Nat.cast_nonneg _)]
      ring
    have hmain_term :
        ((1 - r) * (M_n : ℝ)) * ((1 / β) * (1 - r ^ (1 / β - 1)) * (M_n : ℝ) ^ (1 / β - 1)) ≤
          (((1 - r) * (1 - r ^ (1 / β - 1))) / β) * (n : ℝ) := by
      have hid : ((1 - r) * (M_n : ℝ)) *
          ((1 / β) * (1 - r ^ (1 / β - 1)) * (M_n : ℝ) ^ (1 / β - 1)) =
          (((1 - r) * (1 - r ^ (1 / β - 1))) / β) *
            ((M_n : ℝ) * (M_n : ℝ) ^ (1 / β - 1)) := by ring
      rw [hid, hMn_prod]
      refine mul_le_mul_of_nonneg_left hMn_rpow ?_
      have h1 : 0 ≤ 1 - r := by linarith only [hr_lt1]
      have hr_pow_le1 :=
        Real.rpow_le_one hr_pos.le hr_lt1.le (by linarith only [hinv_gt1] : 0 ≤ 1 / β - 1)
      have h2 : 0 ≤ 1 - r ^ (1 / β - 1) := by linarith only [hr_pow_le1]
      positivity
    have herr_term1 :
        ((1 - r) * (M_n : ℝ)) *
          ((1 / β) * ((r * (M_n : ℝ)) ^ (1 / β - 1) - (m₀ : ℝ) ^ (1 / β - 1))) ≤
          (β / 48) * (n : ℝ) := by
      rcases le_max_iff.mp hrMn_sub_m0 with hcaseA | hcaseB
      · have h1 : ((1 - r) * (M_n : ℝ)) *
            ((1 / β) * ((r * (M_n : ℝ)) ^ (1 / β - 1) - (m₀ : ℝ) ^ (1 / β - 1))) ≤
            (M_n : ℝ) * ((1 / β) * ((1 / β) * (M_n : ℝ) ^ (1 / β - 1) * (n : ℝ) ^ (-β) * 2)) := by
          have h1r_le1 : (1 - r) * (M_n : ℝ) ≤ (M_n : ℝ) := by
            nlinarith only [hr_pos, Nat.cast_nonneg (α := ℝ) M_n]
          have hnonneg_f :
              0 ≤ (1 / β) * ((r * (M_n : ℝ)) ^ (1 / β - 1) - (m₀ : ℝ) ^ (1 / β - 1)) := by
            have hm0_le : (m₀ : ℝ) ≤ r * (M_n : ℝ) := hm₀_le_floor
            have hrp := Real.rpow_le_rpow (Nat.cast_nonneg m₀) hm0_le
              (by linarith only [hinv_gt1] : 0 ≤ 1 / β - 1)
            positivity
          exact le_trans (mul_le_mul_of_nonneg_right h1r_le1 hnonneg_f)
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hcaseA (by positivity)) (Nat.cast_nonneg _))
        have h2 : (M_n : ℝ) * ((1 / β) * ((1 / β) * (M_n : ℝ) ^ (1 / β - 1) * (n : ℝ) ^ (-β) * 2)) =
            (2 / β ^ 2) * ((M_n : ℝ) * (M_n : ℝ) ^ (1 / β - 1)) * (n : ℝ) ^ (-β) := by ring
        rw [h2, hMn_prod] at h1
        have hK3 : K_err ≤ β ^ 3 / 96 := by
          dsimp [K_err]
          have h1' : (1 : ℝ) ≤ max 1 ((2 : ℝ) ^ (1 / β - 1)) := le_max_left _ _
          have h2' : 1 / β ≤ max 1 (1 / β) := le_max_right _ _
          have hinv_pos : (0 : ℝ) < 1 / β := by positivity
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hprod_ge : 1 / β ≤ max 1 ((2 : ℝ) ^ (1 / β - 1)) * max 1 (1 / β) := by
            nlinarith only [h1', h2', hinv_pos]
          have hid3 : β ^ 2 * 96 = β ^ 3 * (96 * (1 / β)) := by field_simp
          calc β ^ 2 * 96 = β ^ 3 * (96 * (1 / β)) := hid3
            _ ≤ β ^ 3 * (384 * (1 / β)) :=
                mul_le_mul_of_nonneg_left (by linarith only [hinv_pos]) (by positivity)
            _ ≤ β ^ 3 * (384 * (max 1 ((2 : ℝ) ^ (1 / β - 1)) * max 1 (1 / β))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hprod_ge (by norm_num)) (by positivity)
            _ = β ^ 3 * (384 * max 1 ((2 : ℝ) ^ (1 / β - 1)) * max 1 (1 / β)) := by ring
        have h3 : (2 / β ^ 2) * (n : ℝ) * (n : ℝ) ^ (-β) ≤ (β / 48) * (n : ℝ) := by
          have hmul_k : (2 / β ^ 2) * (n : ℝ) ^ (-β) ≤ β / 48 := by
            have hmul := mul_le_mul_of_nonneg_left (le_trans hnβ_le_K hK3)
              (show 0 ≤ 2 / β ^ 2 by positivity)
            have hid4 : (2 / β ^ 2) * (β ^ 3 / 96) = β / 48 := by field_simp; ring
            linarith only [hmul, hid4]
          nlinarith only [hmul_k, hn_pos]
        have h4 : (2 / β ^ 2) * (M_n : ℝ) ^ (1 / β) * (n : ℝ) ^ (-β) ≤
            (2 / β ^ 2) * (n : ℝ) * (n : ℝ) ^ (-β) := by
          gcongr
        linarith only [h1, h3, h4]
      · have h1r_eq : 1 - r = β := by dsimp [r]; ring
        have h_mul_le : ((1 - r) * (M_n : ℝ)) *
            ((1 / β) * ((r * (M_n : ℝ)) ^ (1 / β - 1) - (m₀ : ℝ) ^ (1 / β - 1))) ≤
            ((1 - r) * (M_n : ℝ)) * ((1 / β) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcaseB (by positivity))
            (by positivity)
        have h_eq_Mn : ((1 - r) * (M_n : ℝ)) * ((1 / β) * 1) = (M_n : ℝ) := by
          rw [h1r_eq]; field_simp
        have hpow_1m : (n : ℝ) ^ β = (n : ℝ) ^ (-(1 - β)) * (n : ℝ) := by
          calc (n : ℝ) ^ β = (n : ℝ) ^ (-(1 - β) + 1) := by congr 1; ring
            _ = (n : ℝ) ^ (-(1 - β)) * (n : ℝ) := by rw [Real.rpow_add hn_pos, Real.rpow_one]
        have hMn_small : (M_n : ℝ) ≤ (β / 192) * (n : ℝ) := by
          nlinarith only [hMn_le_nβ, hpow_1m, hb_n1β.le, hn_pos]
        linarith only [h_mul_le, h_eq_Mn, hMn_small, hn_pos, hβ0]
    have herr_term2 : ((1 - r) * (M_n : ℝ)) * 2 ≤ (β / 48) * (n : ℝ) := by
      have hpow_1m : (n : ℝ) ^ β = (n : ℝ) ^ (-(1 - β)) * (n : ℝ) := by
        calc (n : ℝ) ^ β = (n : ℝ) ^ (-(1 - β) + 1) := by congr 1; ring
          _ = (n : ℝ) ^ (-(1 - β)) * (n : ℝ) := by rw [Real.rpow_add hn_pos, Real.rpow_one]
      have h1 : (M_n : ℝ) ≤ (β / 192) * (n : ℝ) := by
        nlinarith only [hMn_le_nβ, hpow_1m, hb_n1β.le, hn_pos]
      have h1r0 : 0 ≤ 1 - r := by linarith only [hr_lt1]
      have h1r1 : 1 - r ≤ 1 := by linarith only [hr_pos]
      nlinarith only [h1, h1r0, h1r1, hn_pos, hβ0]
    have h_expand : ((1 - r) * (M_n : ℝ)) * (A_hi - A_lo) =
        ((1 - r) * (M_n : ℝ)) * ((1 / β) * (1 - r ^ (1 / β - 1)) * (M_n : ℝ) ^ (1 / β - 1)) +
        ((1 - r) * (M_n : ℝ)) *
          ((1 / β) * ((r * (M_n : ℝ)) ^ (1 / β - 1) - (m₀ : ℝ) ^ (1 / β - 1))) +
        ((1 - r) * (M_n : ℝ)) * 2 := by
      rw [hAdiff_eq]; ring
    have h_nonneg_diff : 0 ≤ A_hi - A_lo := by linarith only [hA_lo_le_hi]
    calc ((M_n - 1 - m₀ : ℕ) : ℝ) * (A_hi - A_lo)
        ≤ ((1 - r) * (M_n : ℝ)) * (A_hi - A_lo) :=
          mul_le_mul_of_nonneg_right hlen_le h_nonneg_diff
      _ ≤ (((1 - r) * (1 - r ^ (1 / β - 1))) / β) * (n : ℝ) + (β / 24) * (n : ℝ) := by
          linarith only [h_expand, hmain_term, herr_term1, herr_term2, hn_pos, hβ0]
  have h_trig_bound :
      |A_lo| * |∑ m ∈ Finset.Icc (m₀ + 1) (M_n - 1), Real.cos (2 * t * (m : ℝ))| ≤
        (β / 48) * (n : ℝ) := by
    have ht_pos : 0 < t := lt_of_lt_of_le (by dsimp [b₂]; positivity) ht.1
    have hcos_sum : |∑ m ∈ Finset.Icc (m₀ + 1) (M_n - 1), Real.cos (2 * t * (m : ℝ))| ≤
        Real.pi / (2 * t) := by
      rcases eq_or_lt_of_le hm₀_lt_Mn with heq_m | hlt_m
      · have hemp : Finset.Icc (m₀ + 1) (M_n - 1) = ∅ := by
          ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty, abs_zero]; positivity
      · exact abs_sum_cos_two_mul_le ht_pos ht.2 (m₀ + 1) (M_n - 1) (by omega)
    have hAlo_le : |A_lo| ≤ (1 / β) * (n : ℝ) ^ (1 - β) + 1 := by
      have hm₀_le_nβ : (m₀ : ℝ) ≤ (n : ℝ) ^ β := by
        have h1 : (m₀ : ℝ) ≤ r * (M_n : ℝ) := hm₀_le_floor
        have hMn_nn : (0 : ℝ) ≤ (M_n : ℝ) := Nat.cast_nonneg M_n
        nlinarith only [h1, hMn_le_nβ, hr_lt1, hMn_nn]
      have hrpow_le : (m₀ : ℝ) ^ (1 / β - 1) ≤ (n : ℝ) ^ (1 - β) := by
        calc (m₀ : ℝ) ^ (1 / β - 1) ≤ ((n : ℝ) ^ β) ^ (1 / β - 1) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hm₀_le_nβ (by linarith only [hinv_gt1])
          _ = (n : ℝ) ^ (1 - β) := by
              rw [← Real.rpow_mul hn_pos.le]; congr 1; field_simp
      dsimp [A_lo]
      rw [abs_le]
      have hpos_m0 : 0 ≤ (1 / β) * (m₀ : ℝ) ^ (1 / β - 1) := by positivity
      have hpos_n : 0 ≤ (1 / β) * (n : ℝ) ^ (1 - β) := by positivity
      have h1β_pos : 0 < 1 / β := by positivity
      constructor
      · linarith only [hpos_m0, hpos_n]
      · nlinarith only [hrpow_le, h1β_pos]
    have hpi_div_t : Real.pi / (2 * t) ≤ (β ^ 2 / 96) * (n : ℝ) ^ β := by
      have ht_ge : (48 * Real.pi / β ^ 2) * (n : ℝ) ^ (-β) ≤ t := by
        have hc : 48 * Real.pi / β ^ 2 ≤ c₁ := le_max_right _ _
        have hmul_c : (48 * Real.pi / β ^ 2) * (n : ℝ) ^ (-β) ≤ c₁ * (n : ℝ) ^ (-β) :=
          mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hn_pos.le _)
        have hht1 : b₂ n ≤ t := ht.1
        dsimp [b₂] at hht1
        linarith only [hmul_c, hht1]
      rw [div_le_iff₀ (by positivity)]
      have h1 : (β ^ 2 / 96) * (n : ℝ) ^ β * (2 * ((48 * Real.pi / β ^ 2) * (n : ℝ) ^ (-β))) =
          Real.pi * ((n : ℝ) ^ β * (n : ℝ) ^ (-β)) := by field_simp; ring
      have h2 : (n : ℝ) ^ β * (n : ℝ) ^ (-β) = 1 := by
        rw [← Real.rpow_add hn_pos]; simp
      rw [h2, mul_one] at h1
      have hnonneg_c : 0 ≤ (β ^ 2 / 96) * (n : ℝ) ^ β := by positivity
      have hmul_t :
          (β ^ 2 / 96) * (n : ℝ) ^ β * (2 * ((48 * Real.pi / β ^ 2) * (n : ℝ) ^ (-β))) ≤
            (β ^ 2 / 96) * (n : ℝ) ^ β * (2 * t) :=
        mul_le_mul_of_nonneg_left (by linarith only [ht_ge]) hnonneg_c
      linarith only [h1, hmul_t]
    have hprod_le : ((1 / β) * (n : ℝ) ^ (1 - β) + 1) * ((β ^ 2 / 96) * (n : ℝ) ^ β) ≤
        (β / 48) * (n : ℝ) := by
      have h1 : (n : ℝ) ^ (1 - β) * (n : ℝ) ^ β = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
      have h2 : (n : ℝ) ^ β ≤ (n : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast hn1) hβ1.le
      have h3 : β ^ 2 / 96 ≤ β / 96 := by
        nlinarith only [hβ0, hβ1]
      have h_expand : ((1 / β) * (n : ℝ) ^ (1 - β) + 1) * ((β ^ 2 / 96) * (n : ℝ) ^ β) =
          (β / 96) * ((n : ℝ) ^ (1 - β) * (n : ℝ) ^ β) + (β ^ 2 / 96) * (n : ℝ) ^ β := by
        field_simp
      rw [h_expand, h1]
      have hnβ_nn := Real.rpow_nonneg hn_pos.le β
      nlinarith only [h2, h3, h_expand, hnβ_nn, hn_pos]
    exact le_trans (mul_le_mul hAlo_le hcos_sum (abs_nonneg _) (by positivity))
      (le_trans (mul_le_mul_of_nonneg_left hpi_div_t (by positivity)) hprod_le)
  linarith only [hsum_step, h_Adiff_bound, h_trig_bound]

private lemma sublinear_case3_unif_exp {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ᶠ n : ℕ in atTop,
      max 2 (48 * Real.pi / β ^ 2) * (n : ℝ) ^ (-β) ≤ Real.pi / 2 ∧
      ∀ t ∈ Set.Icc (max 2 (48 * Real.pi / β ^ 2) * (n : ℝ) ^ (-β)) (Real.pi / 2),
        sublinearCosProd β n t ≤ Real.exp (-(-(Real.log (1 - β / 8) / 2)) * (n : ℝ) ^ (1 : ℝ)) := by
  let a : ℕ → ℤ := floorRpowSeq β
  let c₁ : ℝ := max 2 (48 * Real.pi / β ^ 2)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let b₂ : ℕ → ℝ := fun n ↦ c₁ * (n : ℝ) ^ (-β)
  let r : ℝ := 1 - β
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have hinv_gt1 : 1 < 1 / β := one_lt_one_div hβ0 hβ1
  have hh_bound : r ^ (1 / β) + ((1 - r) * (1 - r ^ (1 / β - 1))) / β ≤ 1 - β / 3 := by
    have hsplit : r ^ (1 / β) = r ^ (1 / β - 1) * r := by
      have heq : 1 / β = (1 / β - 1) + 1 := by ring
      conv_lhs => rw [heq]
      rw [Real.rpow_add hr_pos, Real.rpow_one]
    have h1r : 1 - r = β := by dsimp [r]; ring
    have hid : r ^ (1 / β) + ((1 - r) * (1 - r ^ (1 / β - 1))) / β =
        1 - β * r ^ (1 / β - 1) := by
      rw [hsplit, h1r]; field_simp; ring
    rw [hid]
    have hthird := one_sub_beta_rpow_ge_third hβ0 hβ1
    nlinarith
  let c₄ : ℝ := -(Real.log (1 - β / 8) / 2)
  have hc₄_pos : 0 < c₄ := by
    have h1 : 0 < 1 - β / 8 := by linarith
    have h2 : 1 - β / 8 < 1 := by linarith
    dsimp [c₄]; linarith [Real.log_neg h1 h2]
  have h_n_rpow_small : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-β)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hβ0).comp tendsto_natCast_atTop_atTop
  have h_n_1m_rpow_small : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 - β))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - β)).comp tendsto_natCast_atTop_atTop
  let K_err : ℝ := β ^ 2 / (384 * max 1 ((2 : ℝ) ^ (1 / β - 1)) * max 1 (1 / β))
  have hK_err_pos : 0 < K_err := by dsimp [K_err]; positivity
  filter_upwards [tendsto_order.mp h_n_rpow_small |>.2 (Real.pi / (2 * c₁)) (by positivity),
    tendsto_order.mp h_n_rpow_small |>.2 K_err hK_err_pos,
    tendsto_order.mp h_n_1m_rpow_small |>.2 (β / 192) (by positivity),
    eventually_ge_atTop (Nat.ceil ((4 / r) ^ (1 / β)) + 10)] with n hb_pi hb_nβ hb_n1β hn_big
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb₂_le_pi : b₂ n ≤ Real.pi / 2 := by
    dsimp [b₂]
    have h1 : (n : ℝ) ^ (-β) ≤ Real.pi / (2 * c₁) := hb_pi.le
    have h2 : (n : ℝ) ^ (-β) * (2 * c₁) ≤ Real.pi := (le_div_iff₀ (by positivity)).mp h1
    linarith only [h2]
  refine ⟨hb₂_le_pi, fun t ht ↦ ?_⟩
  let s : ℕ → ℕ := fun m ↦ Nat.ceil ((m : ℝ) ^ (1 / β)) - 1
  have hs_char : ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, (m : ℤ) ≤ a k ↔ s m ≤ k := by
    intro m hm k
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hceil_pos : 1 ≤ Nat.ceil ((m : ℝ) ^ (1 / β)) :=
      Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hm_pos _)
    dsimp [a, s]; rw [floorRpowSeq_def]
    rw [Int.le_floor, Int.cast_natCast]
    constructor
    · intro hmk
      have h1 : (m : ℝ) ^ (1 / β) ≤ (((k + 1 : ℕ) : ℝ) ^ β) ^ (1 / β) :=
        Real.rpow_le_rpow hm_pos.le hmk (by positivity)
      rw [← Real.rpow_mul hk1_pos.le, mul_one_div_cancel hβ0.ne', Real.rpow_one] at h1
      have h2 : Nat.ceil ((m : ℝ) ^ (1 / β)) ≤ k + 1 := Nat.ceil_le.mpr h1
      omega
    · intro hsk
      have h2 : Nat.ceil ((m : ℝ) ^ (1 / β)) ≤ k + 1 := by omega
      have h1 : (m : ℝ) ^ (1 / β) ≤ ((k + 1 : ℕ) : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h2)
      have h3 : ((m : ℝ) ^ (1 / β)) ^ β ≤ ((k + 1 : ℕ) : ℝ) ^ β :=
        Real.rpow_le_rpow (Real.rpow_nonneg hm_pos.le _) h1 hβ0.le
      rwa [← Real.rpow_mul hm_pos.le, one_div_mul_cancel hβ0.ne', Real.rpow_one] at h3
  have hs_mono : Monotone s := fun _ _ h12 ↦
    Nat.sub_le_sub_right (Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr h12) (by positivity))) 1
  let M_n : ℕ := Int.toNat (a (n - 1))
  have ha_n1_pos : 1 ≤ a (n - 1) := one_le_floorRpowSeq hβ0.le (n - 1)
  have hMn_cast : (M_n : ℤ) = a (n - 1) := Int.toNat_of_nonneg (by omega)
  have hMn_ge1 : 1 ≤ M_n := by exact_mod_cast (hMn_cast ▸ ha_n1_pos)
  have hMn_le_nβ : (M_n : ℝ) ≤ (n : ℝ) ^ β := by
    have h1 := (floorRpowSeq_bounds hβ0.le (n - 1)).2
    have h2 : n - 1 + 1 = n := by omega
    rw [h2] at h1
    have hcast : (M_n : ℝ) = (a (n - 1) : ℝ) := by exact_mod_cast hMn_cast
    linarith
  have hMn_gt_nβ : (n : ℝ) ^ β - 1 < (M_n : ℝ) := by
    have h1 := (floorRpowSeq_bounds hβ0.le (n - 1)).1
    have h2 : n - 1 + 1 = n := by omega
    rw [h2] at h1
    have hcast : (M_n : ℝ) = (a (n - 1) : ℝ) := by exact_mod_cast hMn_cast
    linarith
  have hnβ_ge_four_div_r : 4 / r ≤ (n : ℝ) ^ β := by
    have : (4 / r) ^ (1 / β) ≤ (n : ℝ) := by
      have := Nat.le_ceil ((4 / r) ^ (1 / β))
      have : (Nat.ceil ((4 / r) ^ (1 / β)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil _ ≤ n)
      linarith
    have h2 : ((4 / r) ^ (1 / β)) ^ β ≤ (n : ℝ) ^ β :=
      Real.rpow_le_rpow (by positivity) this hβ0.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ0.ne', Real.rpow_one] at h2
  have hMn_ge_half : (n : ℝ) ^ β / 2 ≤ (M_n : ℝ) := by
    have h3 : (2 : ℝ) ≤ 4 / r := by rw [le_div_iff₀ hr_pos]; linarith
    linarith
  have hs_Mn_le : s M_n ≤ n - 1 := (hs_char M_n hMn_ge1 (n - 1)).mp (by omega)
  have hn_le_sMn1 : n ≤ s (M_n + 1) := by
    by_contra hlt
    have h1 : ((M_n + 1 : ℕ) : ℤ) ≤ a (n - 1) :=
      (hs_char (M_n + 1) (by omega) (n - 1)).mpr (by omega)
    omega
  let m₀ : ℕ := Nat.floor (r * (M_n : ℝ))
  have hm₀_ge1 : 1 ≤ m₀ := by
    have h4 : 2 ≤ r * (M_n : ℝ) := by
      have := (div_le_iff₀' hr_pos).mp hnβ_ge_four_div_r
      nlinarith
    exact Nat.floor_pos.mpr (by linarith)
  have hm₀_lt_Mn : m₀ + 1 ≤ M_n := by
    have h1 : (m₀ : ℝ) ≤ r * (M_n : ℝ) := Nat.floor_le (by positivity)
    have h2 : (m₀ : ℝ) < (M_n : ℝ) := by
      have : 0 < (M_n : ℝ) := Nat.cast_pos.mpr hMn_ge1
      nlinarith
    exact_mod_cast h2
  let U : ℝ := ∑ k ∈ Finset.range n, Real.cos (2 * t * (a k : ℝ))
  have hU_split : U =
      (∑ k ∈ Finset.range (s (m₀ + 1)), Real.cos (2 * t * (a k : ℝ))) +
      (∑ m ∈ Finset.Icc (m₀ + 1) (M_n - 1),
        ((s (m + 1) - s m : ℕ) : ℝ) * Real.cos (2 * t * (m : ℝ))) +
      (∑ k ∈ Finset.Ico (s M_n) n, Real.cos (2 * t * (a k : ℝ))) := by
    have hs_m0_le_Mn : s (m₀ + 1) ≤ s M_n := hs_mono hm₀_lt_Mn
    have hs_Mn_le_n : s M_n ≤ n := by omega
    dsimp [U]
    rw [← Finset.sum_range_add_sum_Ico _ hs_Mn_le_n,
      ← Finset.sum_range_add_sum_Ico _ hs_m0_le_Mn]
    congr 1; congr 1
    have h_ico_part :
        ∑ k ∈ Finset.Ico (s (m₀ + 1)) (s M_n), Real.cos (2 * t * (a k : ℝ)) =
          ∑ m ∈ Finset.Icc (m₀ + 1) (M_n - 1),
            ∑ k ∈ Finset.Ico (s m) (s (m + 1)), Real.cos (2 * t * (a k : ℝ)) := by
      have hgen : ∀ M : ℕ, m₀ + 1 ≤ M →
          ∑ k ∈ Finset.Ico (s (m₀ + 1)) (s M), Real.cos (2 * t * (a k : ℝ)) =
            ∑ m ∈ Finset.Icc (m₀ + 1) (M - 1),
              ∑ k ∈ Finset.Ico (s m) (s (m + 1)), Real.cos (2 * t * (a k : ℝ)) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ M hM ih =>
            have hM_sub : M + 1 - 1 = M := by omega
            rw [hM_sub]
            conv_rhs =>
              rw [show M = (M - 1) + 1 by omega,
                Finset.sum_Icc_succ_top (by omega : m₀ + 1 ≤ (M - 1) + 1),
                show (M - 1) + 1 = M by omega]
            rw [← ih, Finset.sum_Ico_consecutive _ (hs_mono (by omega)) (hs_mono (Nat.le_succ M))]
      exact hgen M_n hm₀_lt_Mn
    rw [h_ico_part]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_Icc] at hm
    have hconst_m : ∀ k ∈ Finset.Ico (s m) (s (m + 1)),
        Real.cos (2 * t * (a k : ℝ)) = Real.cos (2 * t * (m : ℝ)) := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      have hge : (m : ℤ) ≤ a k := (hs_char m (by omega) k).mpr hk.1
      have hlt : ¬ (((m + 1 : ℕ) : ℤ) ≤ a k) := fun h ↦ by
        have := (hs_char (m + 1) (by omega) k).mp h; omega
      have hak_eq : (a k : ℝ) = (m : ℝ) := by exact_mod_cast (show a k = (m : ℤ) by omega)
      rw [hak_eq]
    rw [Finset.sum_congr rfl hconst_m, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hnβ_le_K : (n : ℝ) ^ (-β) ≤ K_err := hb_nβ.le
  have h_part1 : ∑ k ∈ Finset.range (s (m₀ + 1)), Real.cos (2 * t * (a k : ℝ)) ≤
      r ^ (1 / β) * (n : ℝ) + (β / 96) * (n : ℝ) := by
    have hsum_le : ∑ k ∈ Finset.range (s (m₀ + 1)), Real.cos (2 * t * (a k : ℝ)) ≤
        (s (m₀ + 1) : ℝ) := by
      calc ∑ k ∈ Finset.range (s (m₀ + 1)), Real.cos (2 * t * (a k : ℝ))
          ≤ ∑ _k ∈ Finset.range (s (m₀ + 1)), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ Real.cos_le_one _
        _ = (s (m₀ + 1) : ℝ) := by simp
    have hs_le : (s (m₀ + 1) : ℝ) ≤ (((m₀ + 1 : ℕ) : ℝ)) ^ (1 / β) := by
      have hm1_pos : (0 : ℝ) < ((m₀ + 1 : ℕ) : ℝ) := by positivity
      have hceil_pos : 1 ≤ Nat.ceil (((m₀ + 1 : ℕ) : ℝ) ^ (1 / β)) :=
        Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hm1_pos _)
      dsimp [s]
      rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      linarith [(Nat.ceil_lt_add_one (Real.rpow_nonneg hm1_pos.le (1 / β))).le]
    have hm1_le : ((m₀ + 1 : ℕ) : ℝ) ≤ r * (n : ℝ) ^ β + 1 := by
      have h1 : (m₀ : ℝ) ≤ r * (M_n : ℝ) := Nat.floor_le (by positivity)
      push_cast; nlinarith only [h1, hMn_le_nβ, hr_pos]
    have h_mvt : (((m₀ + 1 : ℕ) : ℝ)) ^ (1 / β) ≤
        (r * (n : ℝ) ^ β) ^ (1 / β) + (1 / β) * (n : ℝ) ^ (1 - β) := by
      have h1 : (((m₀ + 1 : ℕ) : ℝ)) ^ (1 / β) ≤ (r * (n : ℝ) ^ β + 1) ^ (1 / β) :=
        Real.rpow_le_rpow (by positivity) hm1_le (by positivity)
      have h_slope : ∃ ξ ∈ Set.Ioo (r * (n : ℝ) ^ β) (r * (n : ℝ) ^ β + 1),
          (r * (n : ℝ) ^ β + 1) ^ (1 / β) - (r * (n : ℝ) ^ β) ^ (1 / β) =
            (1 / β) * ξ ^ (1 / β - 1) * ((r * (n : ℝ) ^ β + 1) - r * (n : ℝ) ^ β) := by
        have h_lt_r : r * (n : ℝ) ^ β < r * (n : ℝ) ^ β + 1 := lt_add_one _
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 / β))
          (fun x : ℝ ↦ (1 / β) * x ^ (1 / β - 1)) h_lt_r
          (fun x hx ↦ (Real.continuousAt_rpow_const x (1 / β)
            (Or.inl (lt_of_lt_of_le (by positivity) hx.1).ne')).continuousWithinAt)
          (fun x hx ↦ Real.hasDerivAt_rpow_const
            (Or.inl (lt_trans (by positivity) hx.1).ne'))
        have hsub_ne : (r * (n : ℝ) ^ β + 1) - r * (n : ℝ) ^ β ≠ 0 := by
          ring_nf; exact one_ne_zero
        exact ⟨ξ, hξ, ((eq_div_iff hsub_ne).mp hslope).symm⟩
      obtain ⟨ξ, hξ, hξ_eq⟩ := h_slope
      have hξ_le : ξ ≤ (n : ℝ) ^ β := by
        have h1r : 1 - r = β := by dsimp [r]; ring
        have hK_le_β : K_err ≤ β := by
          dsimp [K_err]
          have hm1 : (1 : ℝ) ≤ max 1 ((2 : ℝ) ^ (1 / β - 1)) := le_max_left _ _
          have hm2 : (1 : ℝ) ≤ max 1 (1 / β) := le_max_left _ _
          have hden : (1 : ℝ) ≤ 384 * max 1 ((2 : ℝ) ^ (1 / β - 1)) * max 1 (1 / β) := by
            nlinarith only [hm1, hm2]
          calc β ^ 2 / (384 * max 1 ((2 : ℝ) ^ (1 / β - 1)) * max 1 (1 / β))
              ≤ β ^ 2 / 1 := div_le_div_of_nonneg_left (sq_nonneg β) zero_lt_one hden
            _ = β ^ 2 := div_one _
            _ ≤ β := by nlinarith only [hβ0, hβ1]
        have h1_eq : (1 : ℝ) = (n : ℝ) ^ β * (n : ℝ) ^ (-β) := by
          rw [← Real.rpow_add hn_pos]; simp
        have hβn : (1 : ℝ) ≤ β * (n : ℝ) ^ β := by
          nlinarith only [h1_eq, hnβ_le_K, hK_le_β, Real.rpow_nonneg hn_pos.le β]
        linarith only [hξ.2, h1r, hβn]
      have hderiv_le : (1 / β) * ξ ^ (1 / β - 1) ≤ (1 / β) * ((n : ℝ) ^ β) ^ (1 / β - 1) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (lt_trans (by positivity) hξ.1).le hξ_le (by linarith))
          (by positivity)
      have hpow_n : ((n : ℝ) ^ β) ^ (1 / β - 1) = (n : ℝ) ^ (1 - β) := by
        rw [← Real.rpow_mul hn_pos.le]; congr 1; field_simp
      rw [hpow_n] at hderiv_le
      have hdiff1 : (r * (n : ℝ) ^ β + 1) - r * (n : ℝ) ^ β = 1 := by ring
      rw [hdiff1, mul_one] at hξ_eq
      linarith
    have hmain : (r * (n : ℝ) ^ β) ^ (1 / β) = r ^ (1 / β) * (n : ℝ) := by
      rw [Real.mul_rpow hr_pos.le (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le, mul_one_div_cancel hβ0.ne', Real.rpow_one]
    have herr1 : (1 / β) * (n : ℝ) ^ (1 - β) ≤ (β / 96) * (n : ℝ) := by
      have hpow1 : (n : ℝ) ^ (1 - β) = (n : ℝ) ^ (-β) * (n : ℝ) := by
        rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one, mul_comm]
      rw [hpow1, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hn_pos.le
      have hK_le : K_err ≤ β ^ 2 / 96 := by
        dsimp [K_err]
        refine div_le_div_of_nonneg_left (sq_nonneg β) (by norm_num) ?_
        have h1 : (1 : ℝ) ≤ max 1 ((2 : ℝ) ^ (1 / β - 1)) := le_max_left _ _
        have h2 : (1 : ℝ) ≤ max 1 (1 / β) := le_max_left _ _
        nlinarith
      have : (1 / β) * (n : ℝ) ^ (-β) ≤ (1 / β) * (β ^ 2 / 96) :=
        mul_le_mul_of_nonneg_left (le_trans hnβ_le_K hK_le) (by positivity)
      have hid : (1 / β) * (β ^ 2 / 96) = β / 96 := by field_simp
      linarith
    linarith
  have h_part3 : ∑ k ∈ Finset.Ico (s M_n) n, Real.cos (2 * t * (a k : ℝ)) ≤
      (β / 96) * (n : ℝ) := by
    have hsum_le : ∑ k ∈ Finset.Ico (s M_n) n, Real.cos (2 * t * (a k : ℝ)) ≤
        ((s (M_n + 1) - s M_n : ℕ) : ℝ) := by
      calc ∑ k ∈ Finset.Ico (s M_n) n, Real.cos (2 * t * (a k : ℝ))
          ≤ ∑ _k ∈ Finset.Ico (s M_n) n, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ Real.cos_le_one _
        _ = ((n - s M_n : ℕ) : ℝ) := by simp
        _ ≤ ((s (M_n + 1) - s M_n : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    have hdiff_s : ((s (M_n + 1) - s M_n : ℕ) : ℝ) =
        ((Nat.ceil (((M_n + 1 : ℕ) : ℝ) ^ (1 / β)) -
          Nat.ceil ((M_n : ℝ) ^ (1 / β)) : ℕ) : ℝ) := by
      have hc1 : 1 ≤ Nat.ceil (((M_n + 1 : ℕ) : ℝ) ^ (1 / β)) :=
        Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
      have hc0 : 1 ≤ Nat.ceil ((M_n : ℝ) ^ (1 / β)) :=
        Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hMn_ge1) _)
      dsimp [s]; congr 1; omega
    rw [hdiff_s] at hsum_le
    have hbounds := (rpow_plateau_diff_bounds hβ0 hβ1 M_n hMn_ge1).2
    have hMn1_le : ((M_n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ β := by
      have : (2 : ℝ) ≤ (n : ℝ) ^ β := by
        have : (2 : ℝ) ≤ 4 / r := by rw [le_div_iff₀ hr_pos]; linarith
        linarith
      push_cast; linarith
    have hpow_le : ((M_n + 1 : ℕ) : ℝ) ^ (1 / β - 1) ≤
        (2 : ℝ) ^ (1 / β - 1) * (n : ℝ) ^ (1 - β) := by
      calc ((M_n + 1 : ℕ) : ℝ) ^ (1 / β - 1)
          ≤ (2 * (n : ℝ) ^ β) ^ (1 / β - 1) :=
            Real.rpow_le_rpow (by positivity) hMn1_le (by linarith)
        _ = (2 : ℝ) ^ (1 / β - 1) * ((n : ℝ) ^ β) ^ (1 / β - 1) :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _)
        _ = (2 : ℝ) ^ (1 / β - 1) * (n : ℝ) ^ (1 - β) := by
            congr 1; rw [← Real.rpow_mul hn_pos.le]; congr 1; field_simp
    have hpow1 : (n : ℝ) ^ (1 - β) = (n : ℝ) ^ (-β) * (n : ℝ) := by
      rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one, mul_comm]
    have hK_le : K_err ≤ β ^ 2 / (192 * (2 : ℝ) ^ (1 / β - 1)) := by
      dsimp [K_err]
      refine div_le_div_of_nonneg_left (sq_nonneg β) (by positivity) ?_
      have h1 : (2 : ℝ) ^ (1 / β - 1) ≤ max 1 ((2 : ℝ) ^ (1 / β - 1)) := le_max_right _ _
      have h2 : (1 : ℝ) ≤ max 1 (1 / β) := le_max_left _ _
      have h2pos := Real.rpow_pos_of_pos (two_pos : (0 : ℝ) < 2) (1 / β - 1)
      nlinarith only [h1, h2, h2pos]
    have hterm1 : (1 / β) * ((M_n + 1 : ℕ) : ℝ) ^ (1 / β - 1) ≤ (β / 192) * (n : ℝ) := by
      have hstep1 : (1 / β) * ((M_n + 1 : ℕ) : ℝ) ^ (1 / β - 1) ≤
          (1 / β) * ((2 : ℝ) ^ (1 / β - 1) * ((n : ℝ) ^ (-β) * (n : ℝ))) := by
        rw [← hpow1]
        exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have hstep2 : (1 / β) * ((2 : ℝ) ^ (1 / β - 1) * ((n : ℝ) ^ (-β) * (n : ℝ))) ≤
          (1 / β) * ((2 : ℝ) ^ (1 / β - 1) *
            ((β ^ 2 / (192 * (2 : ℝ) ^ (1 / β - 1))) * (n : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (by positivity)
        exact mul_le_mul_of_nonneg_right (le_trans hnβ_le_K hK_le) hn_pos.le
      have hstep3 : (1 / β) * ((2 : ℝ) ^ (1 / β - 1) *
            ((β ^ 2 / (192 * (2 : ℝ) ^ (1 / β - 1))) * (n : ℝ))) = (β / 192) * (n : ℝ) := by
        have h2ne : (2 : ℝ) ^ (1 / β - 1) ≠ 0 :=
          (Real.rpow_pos_of_pos two_pos _).ne'
        field_simp
      linarith only [hstep1, hstep2, hstep3]
    have hterm2 : (1 : ℝ) ≤ (β / 192) * (n : ℝ) := by
      have h_192_le : 192 / β ≤ (n : ℝ) := by
        have hnβ_le_n : (n : ℝ) ^ β ≤ (n : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (show 1 ≤ n by omega)) hβ1.le
        have h1_eq : (1 : ℝ) = (n : ℝ) ^ β * (n : ℝ) ^ (-β) := by
          rw [← Real.rpow_add hn_pos]; simp
        have hK2 : K_err ≤ β / 192 := by
          dsimp [K_err]
          have h1 : (1 : ℝ) ≤ max 1 ((2 : ℝ) ^ (1 / β - 1)) := le_max_left _ _
          have h2 : (1 : ℝ) ≤ max 1 (1 / β) := le_max_left _ _
          have hmax : (1 : ℝ) ≤ max 1 ((2 : ℝ) ^ (1 / β - 1)) * max 1 (1 / β) := by
            simpa using mul_le_mul h1 h2 zero_le_one (by positivity)
          have hβsq : β ^ 2 ≤ β := by nlinarith only [hβ0, hβ1]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hmax, hβ0, hβsq]
        have hnβ_nonneg := Real.rpow_nonneg hn_pos.le (-β)
        have hprod : (n : ℝ) ^ β * (n : ℝ) ^ (-β) ≤ (n : ℝ) * (β / 192) :=
          mul_le_mul hnβ_le_n (le_trans hnβ_le_K hK2) hnβ_nonneg (by positivity)
        have h1_le_mul : 1 ≤ (n : ℝ) * (β / 192) := by linarith only [h1_eq, hprod]
        rw [div_le_iff₀ hβ0]
        linarith only [h1_le_mul]
      have hmul := (div_le_iff₀' hβ0).mp h_192_le
      linarith only [hmul]
    linarith only [hsum_le, hbounds, hterm1, hterm2]
  have h_part2 :
      ∑ m ∈ Finset.Icc (m₀ + 1) (M_n - 1),
        ((s (m + 1) - s m : ℕ) : ℝ) * Real.cos (2 * t * (m : ℝ)) ≤
        (((1 - r) * (1 - r ^ (1 / β - 1))) / β) * (n : ℝ) + (β / 16) * (n : ℝ) :=
    sublinear_case3_part2 hβ0 hβ1 hn_pos (by omega) hMn_ge1 hMn_le_nβ hMn_ge_half
      hm₀_ge1 hm₀_lt_Mn rfl hb_nβ hb_n1β ht.1 ht.2
  have hU_le : U ≤ (1 - β / 4) * (n : ℝ) := by
    rw [hU_split]
    nlinarith only [h_part1, h_part2, h_part3, hh_bound, hn_pos]
  have h_sq_prod : (sublinearCosProd β n t) ^ 2 ≤
      ((1 - β / 8) ^ (n : ℝ)) := by
    have h_eq_sq : (sublinearCosProd β n t) ^ 2 =
        ∏ k ∈ Finset.range n, (Real.cos (t * (a k : ℝ))) ^ 2 := by
      dsimp [sublinearCosProd]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k _ ↦ by rw [sq_abs]
    rw [h_eq_sq]
    have h_amgm := prod_le_mean_pow (show 1 ≤ n by omega)
      (y := fun k ↦ (Real.cos (t * (a k : ℝ))) ^ 2) (fun k _ ↦ sq_nonneg _)
    have h_mean_id :
        (∑ k ∈ Finset.range n, (Real.cos (t * (a k : ℝ))) ^ 2) / (n : ℝ) =
          1 / 2 + U / (2 * (n : ℝ)) := by
      have hcos2 : ∀ k ∈ Finset.range n,
          (Real.cos (t * (a k : ℝ))) ^ 2 = (1 + Real.cos (2 * t * (a k : ℝ))) / 2 := by
        intro k _
        have h2 := Real.cos_two_mul (t * (a k : ℝ))
        have ha : 2 * (t * (a k : ℝ)) = 2 * t * (a k : ℝ) := by ring
        rw [ha] at h2; linarith only [h2]
      rw [Finset.sum_congr rfl hcos2, ← Finset.sum_div, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      dsimp [U]; field_simp
    have h_mean_le : 1 / 2 + U / (2 * (n : ℝ)) ≤ 1 - β / 8 := by
      have hdiv : U / (2 * (n : ℝ)) ≤ (1 - β / 4) / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        linarith only [hU_le, hn_pos]
      linarith only [hdiv]
    have h_mean_nonneg : 0 ≤ (∑ k ∈ Finset.range n, (Real.cos (t * (a k : ℝ))) ^ 2) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn_pos.le
    have h_mean_le' :
        (∑ k ∈ Finset.range n, (Real.cos (t * (a k : ℝ))) ^ 2) / (n : ℝ) ≤ 1 - β / 8 := by
      linarith only [h_mean_id, h_mean_le]
    rw [Real.rpow_natCast]
    exact le_trans h_amgm (pow_le_pow_left₀ h_mean_nonneg h_mean_le' n)
  have h_sqrt_le : sublinearCosProd β n t ≤ Real.exp (-c₄ * (n : ℝ) ^ (1 : ℝ)) := by
    have h1 : sublinearCosProd β n t ≤ Real.sqrt ((1 - β / 8) ^ (n : ℝ)) := by
      calc sublinearCosProd β n t
          = Real.sqrt ((sublinearCosProd β n t) ^ 2) :=
            (Real.sqrt_sq (sublinearCosProd_nonneg β n t)).symm
        _ ≤ Real.sqrt ((1 - β / 8) ^ (n : ℝ)) := Real.sqrt_le_sqrt h_sq_prod
    have h2 : Real.sqrt ((1 - β / 8) ^ (n : ℝ)) = Real.exp (-c₄ * (n : ℝ) ^ (1 : ℝ)) := by
      have hbase_pos : 0 < 1 - β / 8 := by linarith only [hβ1]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hbase_pos.le,
        Real.rpow_def_of_pos hbase_pos, Real.rpow_one]
      dsimp [c₄]; congr 1; ring
    linarith only [h1, h2]
  exact h_sqrt_le

private lemma sublinear_case3_tendsto {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (β + 1 / 2) *
        ∫ t in (max 2 (48 * Real.pi / β ^ 2) * (n : ℝ) ^ (-β))..(Real.pi / 2),
          sublinearCosProd β n t)
      atTop (𝓝 0) := by
  let c₁ : ℝ := max 2 (48 * Real.pi / β ^ 2)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let b₂ : ℕ → ℝ := fun n ↦ c₁ * (n : ℝ) ^ (-β)
  let c₄ : ℝ := -(Real.log (1 - β / 8) / 2)
  have hc₄_pos : 0 < c₄ := by
    have h1 : 0 < 1 - β / 8 := by linarith only [hβ1]
    have h2 : 1 - β / 8 < 1 := by linarith only [hβ0]
    dsimp [c₄]; linarith only [Real.log_neg h1 h2]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (mul_zero (Real.pi / 2) ▸
      ((exp_neg_pow_mul_rpow_tendsto_zero hc₄_pos zero_lt_one (A := β + 1 / 2)).const_mul
        (Real.pi / 2)).congr fun n ↦ by dsimp)
    ?_ ?_
  · filter_upwards [tendsto_order.mp ((tendsto_rpow_neg_atTop hβ0).comp
      tendsto_natCast_atTop_atTop) |>.2 (Real.pi / (2 * c₁)) (by positivity),
      eventually_ge_atTop 1] with n hb_small hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hb₂_le_pi : b₂ n ≤ Real.pi / 2 := by
      dsimp [b₂]
      have h1 : (n : ℝ) ^ (-β) ≤ Real.pi / (2 * c₁) := hb_small.le
      have h2 : (n : ℝ) ^ (-β) * (2 * c₁) ≤ Real.pi := (le_div_iff₀ (by positivity)).mp h1
      linarith only [h2]
    exact mul_nonneg (Real.rpow_nonneg hn_pos.le _)
      (intervalIntegral.integral_nonneg hb₂_le_pi fun t _ ↦ sublinearCosProd_nonneg β n t)
  · filter_upwards [sublinear_case3_unif_exp hβ0 hβ1, eventually_ge_atTop 1]
      with n ⟨hb₂_le_pi, h_pw⟩ hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hint_le : ∫ t in (b₂ n)..(Real.pi / 2), sublinearCosProd β n t ≤
        (Real.pi / 2) * Real.exp (-c₄ * (n : ℝ) ^ (1 : ℝ)) := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) hb₂_le_pi
        ((continuous_sublinearCosProd β n).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) h_pw
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
      have hb₂_nonneg : 0 ≤ b₂ n := by dsimp [b₂]; positivity
      have hexp_pos := Real.exp_pos (-c₄ * (n : ℝ) ^ (1 : ℝ))
      nlinarith only [hm, hb₂_nonneg, hexp_pos]
    have hmul := mul_le_mul_of_nonneg_left hint_le (Real.rpow_nonneg hn_pos.le (β + 1 / 2))
    have hring : (n : ℝ) ^ (β + 1 / 2) * ((Real.pi / 2) * Real.exp (-c₄ * (n : ℝ) ^ (1 : ℝ))) =
        (Real.pi / 2) * ((n : ℝ) ^ (β + 1 / 2) * Real.exp (-c₄ * (n : ℝ) ^ (1 : ℝ))) := by ring
    linarith only [hmul, hring]

end SublinearCases

/-- **Lemma 6 (`lemSUL`, Appendix 2)**: for $a_k = \lfloor k^\beta \rfloor$ with $0 < \beta < 1$
and $F_n(t) = \prod_{k=1}^n |\cos(t a_k)|$,
$$n^{\beta + 1/2} \int_{-\pi}^\pi F_n(t)\,dt \longrightarrow \sqrt{8\pi(1 + 2\beta)}
  \quad \text{as } n \to \infty.$$ -/
theorem tendsto_integral_abs_prod_cos_floor_rpow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (β + 1 / 2) *
        ∫ t in (-Real.pi)..Real.pi, ∏ k ∈ Finset.range n,
          |Real.cos (t * (floorRpowSeq β k : ℝ))|)
      atTop (𝓝 (Real.sqrt (8 * Real.pi * (1 + 2 * β)))) := by
  let ε : ℝ := min (β / 4) ((1 - β) / 4)
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hε4 : ε < 1 / 4 := by have : ε ≤ β / 4 := min_le_left _ _; linarith
  let b₀ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(β + 1 / 2 - ε))
  let b₁ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-β)
  let c₁ : ℝ := max 2 (48 * Real.pi / β ^ 2)
  let b₂ : ℕ → ℝ := fun n ↦ c₁ * (n : ℝ) ^ (-β)
  have h_sum_lim :
      Tendsto (fun n : ℕ ↦
        ((n : ℝ) ^ (β + 1 / 2) * ∫ t in (0 : ℝ)..(b₀ n), sublinearCosProd β n t) +
        ((n : ℝ) ^ (β + 1 / 2) * ∫ t in (b₀ n)..(b₁ n), sublinearCosProd β n t) +
        ((n : ℝ) ^ (β + 1 / 2) * ∫ t in (b₁ n)..(b₂ n), sublinearCosProd β n t) +
        ((n : ℝ) ^ (β + 1 / 2) * ∫ t in (b₂ n)..(Real.pi / 2), sublinearCosProd β n t))
      atTop (𝓝 (Real.sqrt (Real.pi * (1 + 2 * β) / 2) + 0 + 0 + 0)) :=
    (((sublinear_case0_tendsto hβ0 hε0 hε4).add (sublinear_case1_tendsto hβ0 hε0 hε4)).add
      (sublinear_case2_tendsto hβ0 hβ1 (le_max_left 2 (48 * Real.pi / β ^ 2)))).add
      (sublinear_case3_tendsto hβ0 hβ1)
  have h_const_eq :
      Real.sqrt (Real.pi * (1 + 2 * β) / 2) + 0 + 0 + 0 =
        Real.sqrt (8 * Real.pi * (1 + 2 * β)) / 4 := by
    simp only [add_zero]
    have h4 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h4, ← Real.sqrt_div (by positivity)]
    congr 1; ring
  rw [h_const_eq] at h_sum_lim
  have h_mul4 := h_sum_lim.const_mul 4
  have h_four : 4 * (Real.sqrt (8 * Real.pi * (1 + 2 * β)) / 4) =
      Real.sqrt (8 * Real.pi * (1 + 2 * β)) := by ring
  rw [h_four] at h_mul4
  refine h_mul4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hcont := continuous_sublinearCosProd β n
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 (b₀ n)) (hcont.intervalIntegrable (b₀ n) (b₁ n))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 (b₁ n)) (hcont.intervalIntegrable (b₁ n) (b₂ n))
  have h3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 (b₂ n)) (hcont.intervalIntegrable (b₂ n) (Real.pi / 2))
  have hsym := intervalIntegral_abs_prod_cos_symm (floorRpowSeq β) n
  change ∫ t in (-Real.pi)..Real.pi, sublinearCosProd β n t =
    4 * ∫ t in (0 : ℝ)..(Real.pi / 2), sublinearCosProd β n t at hsym
  have hrhs : ∫ t in (-Real.pi)..Real.pi,
      ∏ k ∈ Finset.range n, |Real.cos (t * (floorRpowSeq β k : ℝ))| =
      ∫ t in (-Real.pi)..Real.pi, sublinearCosProd β n t := rfl
  have hsum_int :
      (∫ t in (0 : ℝ)..(b₀ n), sublinearCosProd β n t) +
      (∫ t in (b₀ n)..(b₁ n), sublinearCosProd β n t) +
      (∫ t in (b₁ n)..(b₂ n), sublinearCosProd β n t) +
      (∫ t in (b₂ n)..(Real.pi / 2), sublinearCosProd β n t) =
      ∫ t in (0 : ℝ)..(Real.pi / 2), sublinearCosProd β n t := by
    linarith only [h1, h2, h3]
  rw [hrhs, hsym]
  calc 4 *
        ((((n : ℝ) ^ (β + 1 / 2) * (∫ t in (0 : ℝ)..(b₀ n), sublinearCosProd β n t)) +
          ((n : ℝ) ^ (β + 1 / 2) * (∫ t in (b₀ n)..(b₁ n), sublinearCosProd β n t))) +
         ((n : ℝ) ^ (β + 1 / 2) * (∫ t in (b₁ n)..(b₂ n), sublinearCosProd β n t)) +
         ((n : ℝ) ^ (β + 1 / 2) * (∫ t in (b₂ n)..(Real.pi / 2), sublinearCosProd β n t)))
      = 4 * ((n : ℝ) ^ (β + 1 / 2) *
          ((∫ t in (0 : ℝ)..(b₀ n), sublinearCosProd β n t) +
           (∫ t in (b₀ n)..(b₁ n), sublinearCosProd β n t) +
           (∫ t in (b₁ n)..(b₂ n), sublinearCosProd β n t) +
           (∫ t in (b₂ n)..(Real.pi / 2), sublinearCosProd β n t))) := by ring
    _ = 4 * ((n : ℝ) ^ (β + 1 / 2) *
          (∫ t in (0 : ℝ)..(Real.pi / 2), sublinearCosProd β n t)) := by rw [hsum_int]
    _ = (n : ℝ) ^ (β + 1 / 2) *
          (4 * (∫ t in (0 : ℝ)..(Real.pi / 2), sublinearCosProd β n t)) := by ring

end Papers.arxiv_2205_14996
