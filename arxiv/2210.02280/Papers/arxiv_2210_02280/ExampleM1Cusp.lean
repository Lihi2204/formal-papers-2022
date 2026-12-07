module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Papers.arxiv_2210_02280.ExampleM1CuspBase
public import Papers.arxiv_2210_02280.ExampleM1Shifts

import Papers.arxiv_2210_02280.ThetaCuspFourier
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Cusp Asymptotics at $i\infty$ for the Case $m = 1$ (Section 11, Lemmas 11.1(2) and 11.2(2))

This module establishes the sharp leading-term cusp asymptotics as $\mathrm{Im}\,\tau \to +\infty$
used in Lemmas 11.1(2) and 11.2(2) of Minoru Wakimoto, *Mock theta functions and indefinite
modular forms II* (`arXiv:2210.02280v2`):

- **Note 11.1 leading terms**: `cusp_g100`, `cusp_g101`, `cusp_g110`, `cusp_g111`.
- **Indefinite mock-theta quotients**: `cusp_f0_sub_qinv24`, `cusp_f1`, `cusp_f2`, `cusp_f3`.
- **Level-3 theta numerators and quotients**: `cusp_thetaPlus_zero_three`,
  `cusp_thetaPlus_one_three`, `cusp_thetaPlus_two_three`, `cusp_thetaPlus_three_three`,
  `cusp_h1`, `cusp_h2`, `cusp_h3`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v2`), Section 11,
lines 5813--5824, 5864--5875, and 5925--5936.

## Formalization Notes

None.
-/

public section

open Complex Filter
open scoped BigOperators Real Topology UpperHalfPlane

namespace Papers.arxiv_2210_02280

/-! ### Leading cusp asymptotics for $f_0, f_1, f_2, f_3$ -/

private lemma exp_neg_quad_bound_exp_cusp {τ : ℂ} (hτ1 : 1 ≤ τ.im) {E δ B : ℝ}
    (hδ : δ ≤ E) (hB : B ≤ E) :
    Real.exp (-2 * π * τ.im * E) ≤
      Real.exp (-2 * π * δ * (τ.im - 1)) * Real.exp (-2 * π * B) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : 0 ≤ (τ.im - 1) * (E - δ) := mul_nonneg (sub_nonneg.mpr hτ1) (sub_nonneg.mpr hδ)
  have h2 : 0 ≤ E - B := sub_nonneg.mpr hB
  nlinarith [Real.pi_pos, h1, h2]

private lemma thetaMinus_half_three_halves_sub_lead_tendsto :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * ((1 / 12 : ℝ) : ℂ)) *
          (thetaMinus (1 / 2) (3 / 2) (τ : ℂ) 0 -
            cexp (2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ))))
      UpperHalfPlane.atImInfty (nhds 0) := by
  let E : ℤ → ℝ := fun n ↦ 3 / 2 * ((n : ℝ) + 1 / 6) ^ 2
  let F : ℤ → ℂ → ℂ := fun n τ ↦
    if n = 0 then 0 else (-1 : ℂ) ^ n * cexp (2 * π * I * τ * (E n : ℂ))
  let B : ℤ → ℝ := fun n ↦ Real.exp (-2 * π * (n : ℝ) ^ 2)
  have hB_nn : ∀ n, 0 ≤ B n := fun _ ↦ (Real.exp_pos _).le
  have hB_sum : Summable B := by
    simpa [B] using (summable_exp_neg_quad_abs (a := 2 * π) (by positivity) 0)
  have hbound : ∀ (τ : ℍ), 1 ≤ τ.im → ∀ n : ℤ,
      ‖F n (τ : ℂ)‖ ≤ Real.exp (-2 * π * (25 / 24 : ℝ) * (τ.im - 1)) * B n := by
    intro τ hτ1 n
    by_cases hn0 : n = 0
    · simp only [F, hn0, ↓reduceIte, norm_zero]; positivity
    · simp only [F, hn0, ↓reduceIte, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
        norm_cexp_two_pi_I_mul_real_11]
      have hδ : 25 / 24 ≤ E n := by
        dsimp only [E]
        rcases lt_or_gt_of_ne hn0 with hn | hn
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
          nlinarith
        · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          nlinarith
      have hB' : (n : ℝ) ^ 2 ≤ E n := by
        dsimp only [E]
        rcases lt_or_gt_of_ne hn0 with hn | hn
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
          nlinarith
        · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          nlinarith
      exact exp_neg_quad_bound_exp_cusp hτ1 hδ hB'
  have hmain := tendsto_cexp_mul_tsum_of_bound (1 / 12) (25 / 24) (by norm_num) F B
    hB_nn hB_sum hbound
  refine hmain.congr fun τ ↦ ?_
  have hs := summable_thetaMinus_term (1 / 2) (by norm_num : (0 : ℝ) < 3 / 2) τ.im_pos 0
  have h0val : thetaMinusTerm (1 / 2) (3 / 2) (τ : ℂ) 0 0 =
      cexp (2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)) := by
    rw [thetaMinusTerm_def, thetaPlusTerm_def, zpow_zero, one_mul]
    congr 1; push_cast; ring
  have hsplit : thetaMinus (1 / 2) (3 / 2) (τ : ℂ) 0 -
      cexp (2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)) = ∑' n : ℤ, F n (τ : ℂ) := by
    rw [thetaMinus_def, hs.tsum_eq_add_tsum_ite 0, h0val, add_sub_cancel_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [F, E]
    split_ifs with hn0
    · rfl
    · rw [thetaMinusTerm_def, thetaPlusTerm_def]
      congr 2; push_cast; ring
  rw [hsplit]

private lemma cusp_f0_numerator_tendsto :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * ((1 / 12 : ℝ) : ℂ)) *
          (-2 * g_j 1 1 1 (τ : ℂ) - cexp (2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ))))
      UpperHalfPlane.atImInfty (nhds 0) := by
  let E4 : ℤ → ℤ → ℝ := fun j r ↦ 3 / 2 * ((j : ℝ) + 1 / 6) ^ 2 - (r : ℝ) ^ 2
  have hS := tendsto_double_Ico_sub_single (E := E4) (j0 := -1) (c := 1 / 12) (δ := 25 / 24)
    (c0 := 1 / 2) (c1 := 1 / 2) (c2 := 23 / 24) (by norm_num) (by positivity)
    (fun j _ r hr ↦ by
      rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico] at hr
      dsimp only [E4]
      rcases hr with ⟨hr0, hrj⟩ | ⟨hjr, hr0⟩
      · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
        have hr_le : (r : ℝ) ≤ j - 1 := by exact_mod_cast (by omega : r ≤ j - 1)
        have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
        have hsq : (r : ℝ) ^ 2 ≤ ((j : ℝ) - 1) ^ 2 := by nlinarith
        nlinarith
      · have hj2 : (j : ℝ) ≤ -2 := by exact_mod_cast (by omega : j ≤ -2)
        have hsq : (r : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by
          have hr_lo : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hjr
          have hr_hi : (r : ℝ) ≤ -1 := by exact_mod_cast (by omega : r ≤ -1)
          nlinarith
        nlinarith)
    (fun j _ r hr ↦ by
      rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico] at hr
      dsimp only [E4]
      rcases hr with ⟨hr0, hrj⟩ | ⟨hjr, hr0⟩
      · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
        have hr_le : (r : ℝ) ≤ j - 1 := by exact_mod_cast (by omega : r ≤ j - 1)
        have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
        have hsq : (r : ℝ) ^ 2 ≤ ((j : ℝ) - 1) ^ 2 := by nlinarith
        rw [abs_of_nonneg (by linarith)]; nlinarith
      · have hj2 : (j : ℝ) ≤ -2 := by exact_mod_cast (by omega : j ≤ -2)
        have hsq : (r : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by
          have hr_lo : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hjr
          have hr_hi : (r : ℝ) ≤ -1 := by exact_mod_cast (by omega : r ≤ -1)
          nlinarith
        rw [abs_of_neg (by linarith)]; nlinarith)
  have hcomb := (hS.const_mul 2).sub thetaMinus_half_three_halves_sub_lead_tendsto
  simp only [mul_zero, sub_zero] at hcomb
  refine hcomb.congr fun τ ↦ ?_
  rw [note_11_1_part4_p1 τ.im_pos]
  have hm1val :
      (∑ r ∈ Finset.Ico (0 : ℤ) (-1 : ℤ), (-1 : ℂ) ^ (-1 : ℤ) *
          cexp (2 * π * I * (τ : ℂ) * (E4 (-1) r : ℂ))) -
        ∑ r ∈ Finset.Ico (-1 : ℤ) (0 : ℤ), (-1 : ℂ) ^ (-1 : ℤ) *
          cexp (2 * π * I * (τ : ℂ) * (E4 (-1) r : ℂ)) =
        cexp (2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)) := by
    have he : Finset.Ico (0 : ℤ) (-1 : ℤ) = ∅ := Finset.Ico_eq_empty (by omega)
    have hs : Finset.Ico (-1 : ℤ) (0 : ℤ) = {-1} := by decide
    rw [he, hs, Finset.sum_empty, Finset.sum_singleton, zero_sub,
      show (-1 : ℂ) ^ (-1 : ℤ) = -1 by norm_num, neg_one_mul, neg_neg]
    congr 1; dsimp only [E4]; push_cast; ring
  have hteq :
      (∑' j : ℤ, ((∑ r ∈ Finset.Ico (0 : ℤ) j, (-1 : ℂ) ^ j *
          cexp (2 * π * I * (τ : ℂ) * ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - (r : ℂ) ^ 2))) -
        ∑ r ∈ Finset.Ico j (0 : ℤ), (-1 : ℂ) ^ j *
          cexp (2 * π * I * (τ : ℂ) * ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 - (r : ℂ) ^ 2)))) =
        ∑' j : ℤ, ((∑ r ∈ Finset.Ico (0 : ℤ) j, (-1 : ℂ) ^ j *
            cexp (2 * π * I * (τ : ℂ) * (E4 j r : ℂ))) -
          ∑ r ∈ Finset.Ico j (0 : ℤ), (-1 : ℂ) ^ j *
            cexp (2 * π * I * (τ : ℂ) * (E4 j r : ℂ))) := by
    refine tsum_congr fun j ↦ ?_
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_ <;>
      · dsimp only [E4]; push_cast; rfl
  rw [hteq, hm1val]
  ring

private lemma tendsto_cexp_two_pi_I_pos_cusp {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun τ : ℍ ↦ cexp (2 * π * I * (τ : ℂ) * (c : ℂ)))
      UpperHalfPlane.atImInfty (nhds 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, norm_cexp_two_pi_I_mul_real_11, UpperHalfPlane.coe_im]
  have him : Filter.Tendsto (fun τ : ℍ ↦ τ.im) UpperHalfPlane.atImInfty Filter.atTop :=
    Filter.tendsto_comap
  have harg : Filter.Tendsto (fun τ : ℍ ↦ -2 * π * c * τ.im)
      UpperHalfPlane.atImInfty Filter.atBot :=
    him.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])
  refine (Real.tendsto_exp_atBot.comp harg).congr fun τ ↦ ?_
  dsimp only [Function.comp_def]
  congr 1; ring

/-- **Note 11.1(4) leading term**: $q^{-1/24} g_1^{[1,1]\,\ast}(\tau) \to -\frac12$ as
$\mathrm{Im}\,\tau \to +\infty$. -/
theorem cusp_g111 :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)) * g_j 1 1 1 (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds (-1 / 2)) := by
  have hq := tendsto_cexp_two_pi_I_pos_cusp (c := 1 / 24) (by norm_num)
  have hmul : Filter.Tendsto (fun τ : ℍ ↦
      cexp (2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)) *
        (cexp (-2 * π * I * (τ : ℂ) * ((1 / 12 : ℝ) : ℂ)) *
          (-2 * g_j 1 1 1 (τ : ℂ) - cexp (2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)))))
      UpperHalfPlane.atImInfty (nhds 0) := by
    simpa only [mul_zero] using hq.mul cusp_f0_numerator_tendsto
  have hsub : Filter.Tendsto (fun τ : ℍ ↦
      cexp (-2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)) * (-2 * g_j 1 1 1 (τ : ℂ)) - 1)
      UpperHalfPlane.atImInfty (nhds 0) := by
    refine hmul.congr fun τ ↦ ?_
    have h1 : cexp (2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)) *
        cexp (-2 * π * I * (τ : ℂ) * ((1 / 12 : ℝ) : ℂ)) =
        cexp (-2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : cexp (-2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)) *
        cexp (2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    calc
      cexp (2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)) *
          (cexp (-2 * π * I * (τ : ℂ) * ((1 / 12 : ℝ) : ℂ)) *
            (-2 * g_j 1 1 1 (τ : ℂ) - cexp (2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ))))
        = (cexp (2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)) *
            cexp (-2 * π * I * (τ : ℂ) * ((1 / 12 : ℝ) : ℂ))) *
            (-2 * g_j 1 1 1 (τ : ℂ) - cexp (2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ))) := by
            ring
      _ = cexp (-2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)) * (-2 * g_j 1 1 1 (τ : ℂ)) -
            cexp (-2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)) *
              cexp (2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)) := by rw [h1]; ring
      _ = _ := by rw [h2]
  have htwo : Filter.Tendsto (fun τ : ℍ ↦
      cexp (-2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)) * (-2 * g_j 1 1 1 (τ : ℂ)))
      UpperHalfPlane.atImInfty (nhds 1) := by
    simpa using hsub.add (tendsto_const_nhds (x := (1 : ℂ)))
  have hmul2 : Filter.Tendsto (fun τ : ℍ ↦
      (-1 / 2 : ℂ) *
        (cexp (-2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)) * (-2 * g_j 1 1 1 (τ : ℂ))))
      UpperHalfPlane.atImInfty (nhds (-1 / 2)) := by
    simpa only [mul_one] using htwo.const_mul (-1 / 2 : ℂ)
  exact hmul2.congr fun τ ↦ by ring

/-- Leading cusp asymptotic for $f_0$:
$-2 g_1^{[1,1]\,\ast}(\tau) / \eta(\tau)^2 - q^{-1/24} \to 0$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem cusp_f0_sub_qinv24 :
    Filter.Tendsto (fun τ : ℍ ↦
        -2 * g_j 1 1 1 (τ : ℂ) / ModularForm.eta (τ : ℂ) ^ 2 -
          cexp (-2 * π * I * (τ : ℂ) / 24))
      UpperHalfPlane.atImInfty (nhds 0) := by
  have hS_num := cusp_f0_numerator_tendsto
  have hquot1 : Filter.Tendsto (fun τ : ℍ ↦
      -2 * g_j 1 1 1 (τ : ℂ) / ModularForm.eta (τ : ℂ) ^ 2 -
        cexp (2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)) / ModularForm.eta (τ : ℂ) ^ 2)
      UpperHalfPlane.atImInfty (nhds 0) := by
    have hq := tendsto_div_eta_sq_of_numerator
      (A := fun z ↦ -2 * g_j 1 1 1 z - cexp (2 * π * I * z * ((1 / 24 : ℝ) : ℂ)))
      (c := 1 / 12) (L := 0) hS_num
    refine hq.congr fun τ ↦ ?_
    have h0 : ((1 / 12 - 1 / 12 : ℝ) : ℂ) = 0 := by norm_num
    rw [h0, mul_zero, Complex.exp_zero, one_mul, sub_div]
  have hquot2 : Filter.Tendsto (fun τ : ℍ ↦
      cexp (2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)) / ModularForm.eta (τ : ℂ) ^ 2 -
        cexp (-2 * π * I * (τ : ℂ) / 24))
      UpperHalfPlane.atImInfty (nhds 0) := by
    have hP1 := eta_tprod_tendsto_one.add (tendsto_const_nhds (x := (1 : ℂ)))
    have hP2 := eta_tprod_tendsto_one.pow 2
    have hlim : Filter.Tendsto (fun τ : ℍ ↦
        -(cexp (-2 * π * I * (τ : ℂ) / 24) *
            ((∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) - 1)) *
          ((∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) + 1) /
          (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) ^ 2)
        UpperHalfPlane.atImInfty (nhds 0) := by
      simpa only [neg_zero, zero_mul, zero_div] using
        (show Filter.Tendsto (fun τ : ℍ ↦
            -(cexp (-2 * π * I * (τ : ℂ) / 24) *
                ((∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) - 1)) *
              ((∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) + 1) /
              (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) ^ 2)
          UpperHalfPlane.atImInfty (nhds (-(0 : ℂ) * (1 + 1) / 1 ^ 2)) from
          ((tendsto_qinv24_mul_eta_tprod_sub_one_atImInfty.neg.mul hP1).div hP2
            (by norm_num : ((1 : ℂ) ^ 2) ≠ 0)))
    refine hlim.congr fun τ ↦ ?_
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, mul_pow]
    have hP_ne : (∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1))) ≠ 0 :=
      TauCeti.tprod_one_sub_pow_ne_zero (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ)
    have hexp_ne : cexp (2 * π * I * (τ : ℂ) / 24) ≠ 0 := Complex.exp_ne_zero _
    have h1 : cexp (2 * π * I * (τ : ℂ) * ((1 / 24 : ℝ) : ℂ)) =
        cexp (2 * π * I * (τ : ℂ) / 24) := by
      congr 1; push_cast; ring
    have h2 : cexp (-2 * π * I * (τ : ℂ) / 24) = (cexp (2 * π * I * (τ : ℂ) / 24))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [h1, h2]
    field_simp [hP_ne, hexp_ne]
    ring
  simpa only [add_zero, sub_add_sub_cancel] using hquot1.add hquot2

private lemma cusp_f1_numerator_tendsto :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * ((1 / 8 : ℝ) : ℂ)) *
          (-(g_j 1 0 0 (τ : ℂ)) - cexp (2 * π * I * (τ : ℂ) * ((1 / 8 : ℝ) : ℂ))))
      UpperHalfPlane.atImInfty (nhds 0) := by
  let E1 : ℤ → ℤ → ℝ := fun j r ↦ 3 / 2 * ((j : ℝ) + 1 / 2) ^ 2 - ((r : ℝ) + 1 / 2) ^ 2
  have hS := tendsto_double_Icc_Ioo_sub_single (E := E1) (j0 := 0) (c := 1 / 8) (δ := 9 / 8)
    (c0 := 1 / 2) (c1 := 1 / 2) (c2 := 0) (by norm_num) (by positivity)
    (fun j hj r hr ↦ by
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioo] at hr
      dsimp only [E1]
      rcases hr with ⟨hr0, hrj⟩ | ⟨hjr, hr0⟩
      · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
        have hsq : ((r : ℝ) + 1 / 2) ^ 2 ≤ ((j : ℝ) + 1 / 2) ^ 2 := by
          have hle : (r : ℝ) + 1 / 2 ≤ j + 1 / 2 := by
            have : (r : ℝ) ≤ j := by exact_mod_cast hrj
            linarith
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) + 1 / 2 := by
            have : (0 : ℝ) ≤ r := by exact_mod_cast hr0
            linarith
          nlinarith
        nlinarith
      · have hj2 : (j : ℝ) ≤ -2 := by exact_mod_cast (by omega : j ≤ -2)
        have hsq : ((r : ℝ) + 1 / 2) ^ 2 ≤ ((j : ℝ) + 1 / 2) ^ 2 := by
          have hlo : (j : ℝ) + 1 / 2 ≤ r + 1 / 2 := by
            have : (j : ℝ) ≤ r := by exact_mod_cast hjr.le
            linarith
          have hhi : (r : ℝ) + 1 / 2 ≤ -1 / 2 := by
            have : (r : ℝ) ≤ -1 := by exact_mod_cast (by omega : r ≤ -1)
            linarith
          nlinarith
        nlinarith)
    (fun j _ r hr ↦ by
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioo] at hr
      dsimp only [E1]
      rcases hr with ⟨hr0, hrj⟩ | ⟨hjr, hr0⟩
      · have hsq : ((r : ℝ) + 1 / 2) ^ 2 ≤ ((j : ℝ) + 1 / 2) ^ 2 := by
          have hle : (r : ℝ) + 1 / 2 ≤ j + 1 / 2 := by
            have : (r : ℝ) ≤ j := by exact_mod_cast hrj
            linarith
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) + 1 / 2 := by
            have : (0 : ℝ) ≤ r := by exact_mod_cast hr0
            linarith
          nlinarith
        have hja : 0 ≤ |(j : ℝ)| := abs_nonneg _
        have hjnn : 0 ≤ (j : ℝ) := by exact_mod_cast (by omega : 0 ≤ j)
        rw [abs_of_nonneg hjnn]; nlinarith
      · have hsq : ((r : ℝ) + 1 / 2) ^ 2 ≤ ((j : ℝ) + 1 / 2) ^ 2 := by
          have hlo : (j : ℝ) + 1 / 2 ≤ r + 1 / 2 := by
            have : (j : ℝ) ≤ r := by exact_mod_cast hjr.le
            linarith
          have hhi : (r : ℝ) + 1 / 2 ≤ -1 / 2 := by
            have : (r : ℝ) ≤ -1 := by exact_mod_cast (by omega : r ≤ -1)
            linarith
          nlinarith
        rw [abs_of_neg (by exact_mod_cast (by omega : j < 0))]; nlinarith)
  refine hS.congr fun τ ↦ ?_
  rw [note_11_1_part1 (τ : ℂ), neg_neg]
  have h0val :
      (∑ r ∈ Finset.Icc (0 : ℤ) 0, (-1 : ℂ) ^ (0 : ℤ) *
          cexp (2 * π * I * (τ : ℂ) * (E1 0 r : ℂ))) -
        ∑ r ∈ Finset.Ioo (0 : ℤ) 0, (-1 : ℂ) ^ (0 : ℤ) *
          cexp (2 * π * I * (τ : ℂ) * (E1 0 r : ℂ)) =
        cexp (2 * π * I * (τ : ℂ) * ((1 / 8 : ℝ) : ℂ)) := by
    rw [Finset.Icc_self, Finset.Ioo_self, Finset.sum_singleton, Finset.sum_empty, sub_zero,
      zpow_zero, one_mul]
    congr 1; dsimp only [E1]; push_cast; ring
  have hteq :
      (∑' j : ℤ, ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j *
          cexp (2 * π * I * (τ : ℂ) * ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2) ^ 2 -
            ((r : ℂ) + 1 / 2) ^ 2))) -
        ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j *
          cexp (2 * π * I * (τ : ℂ) * ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2) ^ 2 -
            ((r : ℂ) + 1 / 2) ^ 2)))) =
        ∑' j : ℤ, ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j *
            cexp (2 * π * I * (τ : ℂ) * (E1 j r : ℂ))) -
          ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j *
            cexp (2 * π * I * (τ : ℂ) * (E1 j r : ℂ))) := by
    refine tsum_congr fun j ↦ ?_
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_ <;>
      · dsimp only [E1]; push_cast; rfl
  rw [hteq, h0val]

/-- **Note 11.1(1) leading term**: $q^{-1/8} g_0^{[1,0]\,\ast}(\tau) \to -1$ as
$\mathrm{Im}\,\tau \to +\infty$. -/
theorem cusp_g100 :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * ((1 / 8 : ℝ) : ℂ)) * g_j 1 0 0 (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds (-1)) := by
  have h1 : Filter.Tendsto (fun τ : ℍ ↦
      -(cexp (-2 * π * I * (τ : ℂ) * ((1 / 8 : ℝ) : ℂ)) *
          (-(g_j 1 0 0 (τ : ℂ)) - cexp (2 * π * I * (τ : ℂ) * ((1 / 8 : ℝ) : ℂ))) + 1))
      UpperHalfPlane.atImInfty (nhds (-1)) := by
    simpa only [zero_add] using
      (cusp_f1_numerator_tendsto.add (tendsto_const_nhds (x := (1 : ℂ)))).neg
  refine h1.congr fun τ ↦ ?_
  have h0 : cexp (-2 * π * I * (τ : ℂ) * ((1 / 8 : ℝ) : ℂ)) *
      cexp (2 * π * I * (τ : ℂ) * ((1 / 8 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  calc
    -(cexp (-2 * π * I * (τ : ℂ) * ((1 / 8 : ℝ) : ℂ)) *
        (-(g_j 1 0 0 (τ : ℂ)) - cexp (2 * π * I * (τ : ℂ) * ((1 / 8 : ℝ) : ℂ))) + 1)
      = cexp (-2 * π * I * (τ : ℂ) * ((1 / 8 : ℝ) : ℂ)) * g_j 1 0 0 (τ : ℂ) +
          (cexp (-2 * π * I * (τ : ℂ) * ((1 / 8 : ℝ) : ℂ)) *
            cexp (2 * π * I * (τ : ℂ) * ((1 / 8 : ℝ) : ℂ)) - 1) := by ring
    _ = _ := by rw [h0]; ring

/-- Leading cusp asymptotic for $f_1$:
$q^{-1/24} (-g_0^{[1,0]\,\ast}(\tau) / \eta(\tau)^2) \to 1$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem cusp_f1 :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) / 24) * (-(g_j 1 0 0 (τ : ℂ)) / ModularForm.eta (τ : ℂ) ^ 2))
      UpperHalfPlane.atImInfty (nhds 1) := by
  have h1 := tendsto_div_eta_sq_of_numerator
    (A := fun z ↦ -(g_j 1 0 0 z) - cexp (2 * π * I * z * ((1 / 8 : ℝ) : ℂ)))
    (c := 1 / 8) (L := 0) cusp_f1_numerator_tendsto
  have h2 := tendsto_div_eta_sq_of_numerator (A := fun z ↦ cexp (2 * π * I * z * ((1 / 8 : ℝ) : ℂ)))
    (c := 1 / 8) (L := 1) (tendsto_const_nhds.congr fun τ ↦ by
      rw [← Complex.exp_add]; ring_nf; rw [Complex.exp_zero])
  simpa only [zero_add] using (h1.add h2).congr fun τ ↦ by
    have hcon : cexp (-2 * π * I * (τ : ℂ) * ((1 / 8 - 1 / 12 : ℝ) : ℂ)) =
        cexp (-2 * π * I * (τ : ℂ) / 24) := by
      congr 1; push_cast; ring
    rw [hcon]
    ring

private lemma cusp_f2_numerator_tendsto :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * ((3 / 8 : ℝ) : ℂ)) *
          (g_j 1 0 1 (τ : ℂ) - cexp (2 * π * I * (τ : ℂ) * ((3 / 8 : ℝ) : ℂ))))
      UpperHalfPlane.atImInfty (nhds 0) := by
  let E2 : ℤ → ℤ → ℝ := fun j r ↦ 3 / 2 * ((j : ℝ) + 1 / 2) ^ 2 - (r : ℝ) ^ 2
  have hS := tendsto_double_Icc_Ioo_sub_single (E := E2) (j0 := 0) (c := 3 / 8) (δ := 19 / 8)
    (c0 := 1 / 2) (c1 := 1 / 2) (c2 := 5 / 8) (by norm_num) (by positivity)
    (fun j hj r hr ↦ by
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioo] at hr
      dsimp only [E2]
      rcases hr with ⟨hr0, hrj⟩ | ⟨hjr, hr0⟩
      · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
        have hsq : (r : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by
          have hle : (r : ℝ) ≤ j := by exact_mod_cast hrj
          have h0 : (0 : ℝ) ≤ r := by exact_mod_cast hr0
          nlinarith
        nlinarith
      · have hj2 : (j : ℝ) ≤ -2 := by exact_mod_cast (by omega : j ≤ -2)
        have hsq : (r : ℝ) ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := by
          have hlo : (j : ℝ) + 1 ≤ r := by exact_mod_cast (by omega : j + 1 ≤ r)
          have hhi : (r : ℝ) ≤ -1 := by exact_mod_cast (by omega : r ≤ -1)
          nlinarith
        nlinarith)
    (fun j _ r hr ↦ by
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioo] at hr
      dsimp only [E2]
      rcases hr with ⟨hr0, hrj⟩ | ⟨hjr, hr0⟩
      · have hsq : (r : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by
          have hle : (r : ℝ) ≤ j := by exact_mod_cast hrj
          have h0 : (0 : ℝ) ≤ r := by exact_mod_cast hr0
          nlinarith
        have hja : 0 ≤ |(j : ℝ)| := abs_nonneg _
        have hjnn : 0 ≤ (j : ℝ) := by exact_mod_cast (by omega : 0 ≤ j)
        rw [abs_of_nonneg hjnn]; nlinarith
      · have hsq : (r : ℝ) ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := by
          have hlo : (j : ℝ) + 1 ≤ r := by exact_mod_cast (by omega : j + 1 ≤ r)
          have hhi : (r : ℝ) ≤ -1 := by exact_mod_cast (by omega : r ≤ -1)
          nlinarith
        have hj_neg : (j : ℝ) < 0 := by exact_mod_cast (by omega : j < 0)
        rw [abs_of_neg hj_neg]; nlinarith)
  refine hS.congr fun τ ↦ ?_
  rw [note_11_1_part2 (τ : ℂ)]
  have h0val :
      (∑ r ∈ Finset.Icc (0 : ℤ) 0, (-1 : ℂ) ^ (0 : ℤ) *
          cexp (2 * π * I * (τ : ℂ) * (E2 0 r : ℂ))) -
        ∑ r ∈ Finset.Ioo (0 : ℤ) 0, (-1 : ℂ) ^ (0 : ℤ) *
          cexp (2 * π * I * (τ : ℂ) * (E2 0 r : ℂ)) =
        cexp (2 * π * I * (τ : ℂ) * ((3 / 8 : ℝ) : ℂ)) := by
    rw [Finset.Icc_self, Finset.Ioo_self, Finset.sum_singleton, Finset.sum_empty, sub_zero,
      zpow_zero, one_mul]
    congr 1; dsimp only [E2]; push_cast; ring
  have hteq :
      (∑' j : ℤ, ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j *
          cexp (2 * π * I * (τ : ℂ) * ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2) ^ 2 - (r : ℂ) ^ 2))) -
        ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j *
          cexp (2 * π * I * (τ : ℂ) * ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 2) ^ 2 - (r : ℂ) ^ 2)))) =
        ∑' j : ℤ, ((∑ r ∈ Finset.Icc (0 : ℤ) j, (-1 : ℂ) ^ j *
            cexp (2 * π * I * (τ : ℂ) * (E2 j r : ℂ))) -
          ∑ r ∈ Finset.Ioo j (0 : ℤ), (-1 : ℂ) ^ j *
            cexp (2 * π * I * (τ : ℂ) * (E2 j r : ℂ))) := by
    refine tsum_congr fun j ↦ ?_
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_ <;>
      · dsimp only [E2]; push_cast; rfl
  rw [hteq, h0val]

/-- **Note 11.1(2) leading term**: $q^{-3/8} g_1^{[1,0]\,\ast}(\tau) \to 1$ as
$\mathrm{Im}\,\tau \to +\infty$. -/
theorem cusp_g101 :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * ((3 / 8 : ℝ) : ℂ)) * g_j 1 0 1 (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 1) := by
  have h1 : Filter.Tendsto (fun τ : ℍ ↦
      cexp (-2 * π * I * (τ : ℂ) * ((3 / 8 : ℝ) : ℂ)) *
          (g_j 1 0 1 (τ : ℂ) - cexp (2 * π * I * (τ : ℂ) * ((3 / 8 : ℝ) : ℂ))) + 1)
      UpperHalfPlane.atImInfty (nhds 1) := by
    simpa only [zero_add] using cusp_f2_numerator_tendsto.add (tendsto_const_nhds (x := (1 : ℂ)))
  refine h1.congr fun τ ↦ ?_
  have h0 : cexp (-2 * π * I * (τ : ℂ) * ((3 / 8 : ℝ) : ℂ)) *
      cexp (2 * π * I * (τ : ℂ) * ((3 / 8 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  calc
    cexp (-2 * π * I * (τ : ℂ) * ((3 / 8 : ℝ) : ℂ)) *
        (g_j 1 0 1 (τ : ℂ) - cexp (2 * π * I * (τ : ℂ) * ((3 / 8 : ℝ) : ℂ))) + 1
      = cexp (-2 * π * I * (τ : ℂ) * ((3 / 8 : ℝ) : ℂ)) * g_j 1 0 1 (τ : ℂ) -
          cexp (-2 * π * I * (τ : ℂ) * ((3 / 8 : ℝ) : ℂ)) *
            cexp (2 * π * I * (τ : ℂ) * ((3 / 8 : ℝ) : ℂ)) + 1 := by ring
    _ = _ := by rw [h0]; ring

/-- Leading cusp asymptotic for $f_2$:
$q^{-7/24} (g_1^{[1,0]\,\ast}(\tau) / \eta(\tau)^2) \to 1$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem cusp_f2 :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * ((7 / 24 : ℝ) : ℂ)) *
          (g_j 1 0 1 (τ : ℂ) / ModularForm.eta (τ : ℂ) ^ 2))
      UpperHalfPlane.atImInfty (nhds 1) := by
  have h1 := tendsto_div_eta_sq_of_numerator
    (A := fun z ↦ g_j 1 0 1 z - cexp (2 * π * I * z * ((3 / 8 : ℝ) : ℂ)))
    (c := 3 / 8) (L := 0) cusp_f2_numerator_tendsto
  have h2 := tendsto_div_eta_sq_of_numerator (A := fun z ↦ cexp (2 * π * I * z * ((3 / 8 : ℝ) : ℂ)))
    (c := 3 / 8) (L := 1) (tendsto_const_nhds.congr fun τ ↦ by
      rw [← Complex.exp_add]; ring_nf; rw [Complex.exp_zero])
  simpa only [zero_add] using (h1.add h2).congr fun τ ↦ by
    have hcon : cexp (-2 * π * I * (τ : ℂ) * ((3 / 8 - 1 / 12 : ℝ) : ℂ)) =
        cexp (-2 * π * I * (τ : ℂ) * ((7 / 24 : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hcon]
    ring

private lemma cusp_f3_numerator_tendsto :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * ((19 / 24 : ℝ) : ℂ)) *
          (2 * g_j 1 1 0 (τ : ℂ) - 2 * cexp (2 * π * I * (τ : ℂ) * ((19 / 24 : ℝ) : ℂ))))
      UpperHalfPlane.atImInfty (nhds 0) := by
  let E3 : ℤ → ℤ → ℝ := fun j r ↦ 3 / 2 * ((j : ℝ) + 1 / 6) ^ 2 - ((r : ℝ) + 1 / 2) ^ 2
  have hS := tendsto_double_Ico_sub_single (E := E3) (j0 := -1) (c := 19 / 24) (δ := 43 / 24)
    (c0 := 1 / 2) (c1 := 1 / 2) (c2 := 5 / 24) (by norm_num) (by positivity)
    (fun j _ r hr ↦ by
      rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico] at hr
      dsimp only [E3]
      rcases hr with ⟨hr0, hrj⟩ | ⟨hjr, hr0⟩
      · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
        have hsq : ((r : ℝ) + 1 / 2) ^ 2 ≤ ((j : ℝ) - 1 / 2) ^ 2 := by
          have hr_le : (r : ℝ) + 1 / 2 ≤ j - 1 / 2 := by
            have : (r : ℝ) ≤ j - 1 := by exact_mod_cast (by omega : r ≤ j - 1)
            linarith
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) + 1 / 2 := by
            have : (0 : ℝ) ≤ r := by exact_mod_cast hr0
            linarith
          nlinarith
        nlinarith
      · have hj2 : (j : ℝ) ≤ -2 := by exact_mod_cast (by omega : j ≤ -2)
        have hsq : ((r : ℝ) + 1 / 2) ^ 2 ≤ ((j : ℝ) + 1 / 2) ^ 2 := by
          have hr_lo : (j : ℝ) + 1 / 2 ≤ r + 1 / 2 := by
            have : (j : ℝ) ≤ r := by exact_mod_cast hjr
            linarith
          have hr_hi : (r : ℝ) + 1 / 2 ≤ -1 / 2 := by
            have : (r : ℝ) ≤ -1 := by exact_mod_cast (by omega : r ≤ -1)
            linarith
          nlinarith
        nlinarith)
    (fun j _ r hr ↦ by
      rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico] at hr
      dsimp only [E3]
      rcases hr with ⟨hr0, hrj⟩ | ⟨hjr, hr0⟩
      · have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
        have hsq : ((r : ℝ) + 1 / 2) ^ 2 ≤ ((j : ℝ) - 1 / 2) ^ 2 := by
          have hr_le : (r : ℝ) + 1 / 2 ≤ j - 1 / 2 := by
            have : (r : ℝ) ≤ j - 1 := by exact_mod_cast (by omega : r ≤ j - 1)
            linarith
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) + 1 / 2 := by
            have : (0 : ℝ) ≤ r := by exact_mod_cast hr0
            linarith
          nlinarith
        rw [abs_of_nonneg (by linarith)]; nlinarith
      · have hj2 : (j : ℝ) ≤ -2 := by exact_mod_cast (by omega : j ≤ -2)
        have hsq : ((r : ℝ) + 1 / 2) ^ 2 ≤ ((j : ℝ) + 1 / 2) ^ 2 := by
          have hr_lo : (j : ℝ) + 1 / 2 ≤ r + 1 / 2 := by
            have : (j : ℝ) ≤ r := by exact_mod_cast hjr
            linarith
          have hr_hi : (r : ℝ) + 1 / 2 ≤ -1 / 2 := by
            have : (r : ℝ) ≤ -1 := by exact_mod_cast (by omega : r ≤ -1)
            linarith
          nlinarith
        rw [abs_of_neg (by linarith)]; nlinarith)
  have hcomb := hS.const_mul 2
  rw [mul_zero] at hcomb
  refine hcomb.congr fun τ ↦ ?_
  rw [note_11_1_part3_p1 τ.im_pos]
  have hm1val :
      (∑ r ∈ Finset.Ico (0 : ℤ) (-1 : ℤ), (-1 : ℂ) ^ (-1 : ℤ) *
          cexp (2 * π * I * (τ : ℂ) * (E3 (-1) r : ℂ))) -
        ∑ r ∈ Finset.Ico (-1 : ℤ) (0 : ℤ), (-1 : ℂ) ^ (-1 : ℤ) *
          cexp (2 * π * I * (τ : ℂ) * (E3 (-1) r : ℂ)) =
        cexp (2 * π * I * (τ : ℂ) * ((19 / 24 : ℝ) : ℂ)) := by
    have he : Finset.Ico (0 : ℤ) (-1 : ℤ) = ∅ := Finset.Ico_eq_empty (by omega)
    have hs : Finset.Ico (-1 : ℤ) (0 : ℤ) = {-1} := by decide
    rw [he, hs, Finset.sum_empty, Finset.sum_singleton, zero_sub,
      show (-1 : ℂ) ^ (-1 : ℤ) = -1 by norm_num, neg_one_mul, neg_neg]
    congr 1; dsimp only [E3]; push_cast; ring
  have hteq :
      (∑' j : ℤ, ((∑ r ∈ Finset.Ico (0 : ℤ) j, (-1 : ℂ) ^ j *
          cexp (2 * π * I * (τ : ℂ) * ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 -
            ((r : ℂ) + 1 / 2) ^ 2))) -
        ∑ r ∈ Finset.Ico j (0 : ℤ), (-1 : ℂ) ^ j *
          cexp (2 * π * I * (τ : ℂ) * ((3 / 2 : ℂ) * ((j : ℂ) + 1 / 6) ^ 2 -
            ((r : ℂ) + 1 / 2) ^ 2)))) =
        ∑' j : ℤ, ((∑ r ∈ Finset.Ico (0 : ℤ) j, (-1 : ℂ) ^ j *
            cexp (2 * π * I * (τ : ℂ) * (E3 j r : ℂ))) -
          ∑ r ∈ Finset.Ico j (0 : ℤ), (-1 : ℂ) ^ j *
            cexp (2 * π * I * (τ : ℂ) * (E3 j r : ℂ))) := by
    refine tsum_congr fun j ↦ ?_
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_ <;>
      · dsimp only [E3]; push_cast; rfl
  rw [hteq, hm1val]
  ring

/-- **Note 11.1(3) leading term**: $q^{-19/24} g_0^{[1,1]\,\ast}(\tau) \to 1$ as
$\mathrm{Im}\,\tau \to +\infty$. -/
theorem cusp_g110 :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * ((19 / 24 : ℝ) : ℂ)) * g_j 1 1 0 (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 1) := by
  have h1 : Filter.Tendsto (fun τ : ℍ ↦
      (1 / 2 : ℂ) * (cexp (-2 * π * I * (τ : ℂ) * ((19 / 24 : ℝ) : ℂ)) *
          (2 * g_j 1 1 0 (τ : ℂ) - 2 * cexp (2 * π * I * (τ : ℂ) * ((19 / 24 : ℝ) : ℂ))) + 2))
      UpperHalfPlane.atImInfty (nhds 1) := by
    have hadd := (cusp_f3_numerator_tendsto.add (tendsto_const_nhds (x := (2 : ℂ)))).const_mul
      (1 / 2 : ℂ)
    rwa [zero_add, show (1 / 2 : ℂ) * 2 = 1 by norm_num] at hadd
  refine h1.congr fun τ ↦ ?_
  have h0 : cexp (-2 * π * I * (τ : ℂ) * ((19 / 24 : ℝ) : ℂ)) *
      cexp (2 * π * I * (τ : ℂ) * ((19 / 24 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  calc
    (1 / 2 : ℂ) * (cexp (-2 * π * I * (τ : ℂ) * ((19 / 24 : ℝ) : ℂ)) *
        (2 * g_j 1 1 0 (τ : ℂ) - 2 * cexp (2 * π * I * (τ : ℂ) * ((19 / 24 : ℝ) : ℂ))) + 2)
      = cexp (-2 * π * I * (τ : ℂ) * ((19 / 24 : ℝ) : ℂ)) * g_j 1 1 0 (τ : ℂ) -
          cexp (-2 * π * I * (τ : ℂ) * ((19 / 24 : ℝ) : ℂ)) *
            cexp (2 * π * I * (τ : ℂ) * ((19 / 24 : ℝ) : ℂ)) + 1 := by ring
    _ = _ := by rw [h0]; ring

/-- Leading cusp asymptotic for $f_3$:
$q^{-17/24} (2 g_0^{[1,1]\,\ast}(\tau) / \eta(\tau)^2) \to 2$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem cusp_f3 :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * ((17 / 24 : ℝ) : ℂ)) *
          (2 * g_j 1 1 0 (τ : ℂ) / ModularForm.eta (τ : ℂ) ^ 2))
      UpperHalfPlane.atImInfty (nhds 2) := by
  have hS_num := cusp_f3_numerator_tendsto
  have h1 := tendsto_div_eta_sq_of_numerator
    (A := fun z ↦ 2 * g_j 1 1 0 z - 2 * cexp (2 * π * I * z * ((19 / 24 : ℝ) : ℂ)))
    (c := 19 / 24) (L := 0) hS_num
  have h2 := tendsto_div_eta_sq_of_numerator
    (A := fun z ↦ 2 * cexp (2 * π * I * z * ((19 / 24 : ℝ) : ℂ)))
    (c := 19 / 24) (L := 2) (tendsto_const_nhds.congr fun τ ↦ by
      rw [mul_left_comm, ← Complex.exp_add]; ring_nf; rw [Complex.exp_zero, one_mul])
  simpa only [zero_add] using (h1.add h2).congr fun τ ↦ by
    have hcon : cexp (-2 * π * I * (τ : ℂ) * ((19 / 24 - 1 / 12 : ℝ) : ℂ)) =
        cexp (-2 * π * I * (τ : ℂ) * ((17 / 24 : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hcon]
    ring

/-! ### Leading cusp asymptotics for $h_1, h_2, h_3$ and $\theta_{j,3}(\tau, 0)$ -/

private lemma thetaPlus_three_sub_lead_tendsto (j c δ : ℝ) (hc : c < δ) (L : ℂ)
    (F : ℤ → ℂ → ℂ) (B : ℤ → ℝ) (hB_nn : ∀ n, 0 ≤ B n) (hB_sum : Summable B)
    (hbound : ∀ (τ : ℍ), 1 ≤ τ.im → ∀ n : ℤ,
      ‖F n (τ : ℂ)‖ ≤ Real.exp (-2 * π * δ * (τ.im - 1)) * B n)
    (hsplit : ∀ τ : ℍ,
      thetaPlus j 3 (τ : ℂ) 0 - L * cexp (2 * π * I * (τ : ℂ) * (c : ℂ)) = ∑' n : ℤ, F n (τ : ℂ)) :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * (c : ℂ)) * thetaPlus j 3 (τ : ℂ) 0)
      UpperHalfPlane.atImInfty (nhds L) := by
  have hrem : Filter.Tendsto (fun τ : ℍ ↦
      cexp (-2 * π * I * (τ : ℂ) * (c : ℂ)) *
        (thetaPlus j 3 (τ : ℂ) 0 - L * cexp (2 * π * I * (τ : ℂ) * (c : ℂ))))
      UpperHalfPlane.atImInfty (nhds 0) :=
    (tendsto_cexp_mul_tsum_of_bound c δ hc F B hB_nn hB_sum hbound).congr fun τ ↦ by rw [hsplit τ]
  have hadd : Filter.Tendsto (fun τ : ℍ ↦
      cexp (-2 * π * I * (τ : ℂ) * (c : ℂ)) *
        (thetaPlus j 3 (τ : ℂ) 0 - L * cexp (2 * π * I * (τ : ℂ) * (c : ℂ))) + L)
      UpperHalfPlane.atImInfty (nhds L) := by
    simpa only [zero_add] using hrem.add (tendsto_const_nhds (x := L))
  refine hadd.congr fun τ ↦ ?_
  have h0 : cexp (-2 * π * I * (τ : ℂ) * (c : ℂ)) *
      cexp (2 * π * I * (τ : ℂ) * (c : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  calc
    cexp (-2 * π * I * (τ : ℂ) * (c : ℂ)) *
        (thetaPlus j 3 (τ : ℂ) 0 - L * cexp (2 * π * I * (τ : ℂ) * (c : ℂ))) + L
      = cexp (-2 * π * I * (τ : ℂ) * (c : ℂ)) * thetaPlus j 3 (τ : ℂ) 0 -
          L * (cexp (-2 * π * I * (τ : ℂ) * (c : ℂ)) *
            cexp (2 * π * I * (τ : ℂ) * (c : ℂ))) + L := by ring
    _ = _ := by rw [h0]; ring

/-- Leading cusp asymptotic for $\theta_{0,3}(\tau, 0) \to 1$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem cusp_thetaPlus_zero_three :
    Filter.Tendsto (fun τ : ℍ ↦ thetaPlus 0 3 (τ : ℂ) 0)
      UpperHalfPlane.atImInfty (nhds 1) := by
  let E : ℤ → ℝ := fun n ↦ 3 * (n : ℝ) ^ 2
  let F : ℤ → ℂ → ℂ := fun n τ ↦ if n = 0 then 0 else cexp (2 * π * I * τ * (E n : ℂ))
  let B : ℤ → ℝ := fun n ↦ Real.exp (-2 * π * (n : ℝ) ^ 2)
  have hrem := thetaPlus_three_sub_lead_tendsto 0 0 3 (by norm_num) 1 F B
    (fun _ ↦ (Real.exp_pos _).le)
    (by simpa [B] using (summable_exp_neg_quad_abs (a := 2 * π) (by positivity) 0))
    (fun τ hτ1 n ↦ by
      by_cases hn0 : n = 0
      · simp only [F, hn0, ↓reduceIte, norm_zero]; positivity
      · simp only [F, hn0, ↓reduceIte, norm_cexp_two_pi_I_mul_real_11]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
          rcases lt_or_gt_of_ne hn0 with hn | hn
          · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
            nlinarith
          · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            nlinarith
        exact exp_neg_quad_bound_exp_cusp hτ1 (by dsimp [E]; nlinarith) (by dsimp [E]; nlinarith))
    (fun τ ↦ by
      have hs := summable_thetaPlus_term 0 (by norm_num : (0 : ℝ) < 3) τ.im_pos 0
      have h0val : thetaPlusTerm 0 3 (τ : ℂ) 0 0 = 1 := by simp [thetaPlusTerm_def]
      rw [thetaPlus_def, hs.tsum_eq_add_tsum_ite 0, h0val]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, add_sub_cancel_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [F, E]; split_ifs with hn0
      · rfl
      · rw [thetaPlusTerm_def]; congr 1; push_cast; ring)
  simpa using hrem

/-- Leading cusp asymptotic for $\theta_{1,3}$:
$q^{-1/12} \theta_{1,3}(\tau, 0) \to 1$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem cusp_thetaPlus_one_three :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * ((1 / 12 : ℝ) : ℂ)) * thetaPlus 1 3 (τ : ℂ) 0)
      UpperHalfPlane.atImInfty (nhds 1) := by
  let E : ℤ → ℝ := fun n ↦ 3 * ((n : ℝ) + 1 / 6) ^ 2
  let F : ℤ → ℂ → ℂ := fun n τ ↦ if n = 0 then 0 else cexp (2 * π * I * τ * (E n : ℂ))
  let B : ℤ → ℝ := fun n ↦ Real.exp (-2 * π * (n : ℝ) ^ 2)
  exact thetaPlus_three_sub_lead_tendsto 1 (1 / 12) (25 / 24) (by norm_num) 1 F B
    (fun _ ↦ (Real.exp_pos _).le)
    (by simpa [B] using (summable_exp_neg_quad_abs (a := 2 * π) (by positivity) 0))
    (fun τ hτ1 n ↦ by
      by_cases hn0 : n = 0
      · simp only [F, hn0, ↓reduceIte, norm_zero]; positivity
      · simp only [F, hn0, ↓reduceIte, norm_cexp_two_pi_I_mul_real_11]
        refine exp_neg_quad_bound_exp_cusp hτ1 ?_ ?_
        · dsimp only [E]
          rcases lt_or_gt_of_ne hn0 with hn | hn
          · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
            nlinarith
          · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            nlinarith
        · dsimp only [E]
          rcases lt_or_gt_of_ne hn0 with hn | hn
          · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
            nlinarith
          · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            nlinarith)
    (fun τ ↦ by
      have hs := summable_thetaPlus_term 1 (by norm_num : (0 : ℝ) < 3) τ.im_pos 0
      have h0val : thetaPlusTerm 1 3 (τ : ℂ) 0 0 =
          cexp (2 * π * I * (τ : ℂ) * ((1 / 12 : ℝ) : ℂ)) := by
        rw [thetaPlusTerm_def]; congr 1; push_cast; ring
      rw [thetaPlus_def, hs.tsum_eq_add_tsum_ite 0, h0val, one_mul, add_sub_cancel_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [F, E]; split_ifs with hn0
      · rfl
      · rw [thetaPlusTerm_def]; congr 1; push_cast; ring)

/-- Leading cusp asymptotic for $h_1$:
$q^{-1/24} (\theta_{1,3}(\tau, 0) / \eta(\tau)) \to 1$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem cusp_h1 :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) / 24) * (thetaPlus 1 3 (τ : ℂ) 0 / ModularForm.eta (τ : ℂ)))
      UpperHalfPlane.atImInfty (nhds 1) := by
  refine (tendsto_div_eta_of_numerator (A := fun z ↦ thetaPlus 1 3 z 0)
    cusp_thetaPlus_one_three).congr fun τ ↦ ?_
  congr 2; push_cast; ring

/-- Leading cusp asymptotic for $\theta_{2,3}$:
$q^{-1/3} \theta_{2,3}(\tau, 0) \to 1$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem cusp_thetaPlus_two_three :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * ((1 / 3 : ℝ) : ℂ)) * thetaPlus 2 3 (τ : ℂ) 0)
      UpperHalfPlane.atImInfty (nhds 1) := by
  let E : ℤ → ℝ := fun n ↦ 3 * ((n : ℝ) + 1 / 3) ^ 2
  let F : ℤ → ℂ → ℂ := fun n τ ↦ if n = 0 then 0 else cexp (2 * π * I * τ * (E n : ℂ))
  let B : ℤ → ℝ := fun n ↦ Real.exp (-2 * π * (n : ℝ) ^ 2)
  exact thetaPlus_three_sub_lead_tendsto 2 (1 / 3) (4 / 3) (by norm_num) 1 F B
    (fun _ ↦ (Real.exp_pos _).le)
    (by simpa [B] using (summable_exp_neg_quad_abs (a := 2 * π) (by positivity) 0))
    (fun τ hτ1 n ↦ by
      by_cases hn0 : n = 0
      · simp only [F, hn0, ↓reduceIte, norm_zero]; positivity
      · simp only [F, hn0, ↓reduceIte, norm_cexp_two_pi_I_mul_real_11]
        refine exp_neg_quad_bound_exp_cusp hτ1 ?_ ?_
        · dsimp only [E]
          rcases lt_or_gt_of_ne hn0 with hn | hn
          · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
            nlinarith
          · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            nlinarith
        · dsimp only [E]
          rcases lt_or_gt_of_ne hn0 with hn | hn
          · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
            nlinarith
          · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            nlinarith)
    (fun τ ↦ by
      have hs := summable_thetaPlus_term 2 (by norm_num : (0 : ℝ) < 3) τ.im_pos 0
      have h0val : thetaPlusTerm 2 3 (τ : ℂ) 0 0 =
          cexp (2 * π * I * (τ : ℂ) * ((1 / 3 : ℝ) : ℂ)) := by
        rw [thetaPlusTerm_def]; congr 1; push_cast; ring
      rw [thetaPlus_def, hs.tsum_eq_add_tsum_ite 0, h0val, one_mul, add_sub_cancel_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [F, E]; split_ifs with hn0
      · rfl
      · rw [thetaPlusTerm_def]; congr 1; push_cast; ring)

/-- Leading cusp asymptotic for $h_2$:
$q^{-7/24} (\theta_{2,3}(\tau, 0) / \eta(\tau)) \to 1$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem cusp_h2 :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * ((7 / 24 : ℝ) : ℂ)) *
          (thetaPlus 2 3 (τ : ℂ) 0 / ModularForm.eta (τ : ℂ)))
      UpperHalfPlane.atImInfty (nhds 1) := by
  refine (tendsto_div_eta_of_numerator (A := fun z ↦ thetaPlus 2 3 z 0)
    cusp_thetaPlus_two_three).congr fun τ ↦ ?_
  congr 2; push_cast; ring

/-- Leading cusp asymptotic for $\theta_{3,3}$:
$q^{-3/4} \theta_{3,3}(\tau, 0) \to 2$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem cusp_thetaPlus_three_three :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * ((3 / 4 : ℝ) : ℂ)) * thetaPlus 3 3 (τ : ℂ) 0)
      UpperHalfPlane.atImInfty (nhds 2) := by
  let E : ℤ → ℝ := fun n ↦ 3 * ((n : ℝ) + 1 / 2) ^ 2
  let F : ℤ → ℂ → ℂ := fun n τ ↦
    if n = 0 ∨ n = -1 then 0 else cexp (2 * π * I * τ * (E n : ℂ))
  let B : ℤ → ℝ := fun n ↦ Real.exp (-2 * π * (n : ℝ) ^ 2)
  exact thetaPlus_three_sub_lead_tendsto 3 (3 / 4) (27 / 4) (by norm_num) 2 F B
    (fun _ ↦ (Real.exp_pos _).le)
    (by simpa [B] using (summable_exp_neg_quad_abs (a := 2 * π) (by positivity) 0))
    (fun τ hτ1 n ↦ by
      by_cases hn : n = 0 ∨ n = -1
      · simp only [F, hn, ↓reduceIte, norm_zero]; positivity
      · simp only [F, hn, ↓reduceIte, norm_cexp_two_pi_I_mul_real_11]
        have hn_or : n ≤ -2 ∨ 1 ≤ n := by omega
        refine exp_neg_quad_bound_exp_cusp hτ1 ?_ ?_
        · dsimp only [E]
          rcases hn_or with h | h
          · have : (n : ℝ) ≤ -2 := by exact_mod_cast h
            nlinarith
          · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
            nlinarith
        · dsimp only [E]
          rcases hn_or with h | h
          · have : (n : ℝ) ≤ -2 := by exact_mod_cast h
            nlinarith
          · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
            nlinarith)
    (fun τ ↦ by
      have hs := summable_thetaPlus_term 3 (by norm_num : (0 : ℝ) < 3) τ.im_pos 0
      have h0val : thetaPlusTerm 3 3 (τ : ℂ) 0 0 =
          cexp (2 * π * I * (τ : ℂ) * ((3 / 4 : ℝ) : ℂ)) := by
        rw [thetaPlusTerm_def]; congr 1; push_cast; ring
      have hm1val : thetaPlusTerm 3 3 (τ : ℂ) 0 (-1) =
          cexp (2 * π * I * (τ : ℂ) * ((3 / 4 : ℝ) : ℂ)) := by
        rw [thetaPlusTerm_def]; congr 1; push_cast; ring
      have hsF : Summable fun n : ℤ ↦ F n (τ : ℂ) := by
        refine Summable.of_norm_bounded_eventually hs.norm ?_
        exact Filter.Eventually.of_forall fun n ↦ by
          dsimp only [F, E]; split_ifs
          · simp
          · rw [thetaPlusTerm_def]; refine le_of_eq ?_; congr 2; push_cast; ring
      let c3 : ℂ := cexp (2 * π * I * (τ : ℂ) * ((3 / 4 : ℝ) : ℂ))
      let lead : ℤ → ℂ := fun n ↦ if n = 0 ∨ n = -1 then c3 else 0
      have hsL : Summable lead :=
        summable_of_ne_finset_zero (s := ({0, -1} : Finset ℤ)) fun n hn ↦ by
          simp [lead, show ¬(n = 0 ∨ n = -1) by simpa using hn]
      have hsumL : ∑' n : ℤ, lead n = 2 * c3 := by
        rw [tsum_eq_sum (s := ({0, -1} : Finset ℤ)) fun n hn ↦ by
            simp [lead, show ¬(n = 0 ∨ n = -1) by simpa using hn],
          Finset.sum_pair (by decide : (0 : ℤ) ≠ -1)]
        simp [lead]; ring
      have hsplit_eq : (fun n : ℤ ↦ thetaPlusTerm 3 3 (τ : ℂ) 0 n) =
          fun n ↦ F n (τ : ℂ) + lead n := by
        ext n; dsimp only [F, E, lead, c3]
        by_cases h0 : n = 0
        · subst h0; simp [h0val]
        · by_cases h1 : n = -1
          · subst h1; simp [hm1val]
          · simp [h0, h1, thetaPlusTerm_def]; congr 1; ring
      rw [thetaPlus_def, hsplit_eq, hsF.tsum_add hsL, hsumL]
      dsimp only [c3]; ring)

/-- Leading cusp asymptotic for $h_3$:
$q^{-17/24} (\theta_{3,3}(\tau, 0) / \eta(\tau)) \to 2$ as $\mathrm{Im}\,\tau \to +\infty$. -/
theorem cusp_h3 :
    Filter.Tendsto (fun τ : ℍ ↦
        cexp (-2 * π * I * (τ : ℂ) * ((17 / 24 : ℝ) : ℂ)) *
          (thetaPlus 3 3 (τ : ℂ) 0 / ModularForm.eta (τ : ℂ)))
      UpperHalfPlane.atImInfty (nhds 2) := by
  refine (tendsto_div_eta_of_numerator (A := fun z ↦ thetaPlus 3 3 z 0)
    cusp_thetaPlus_three_three).congr fun τ ↦ ?_
  congr 2; push_cast; ring

end Papers.arxiv_2210_02280
