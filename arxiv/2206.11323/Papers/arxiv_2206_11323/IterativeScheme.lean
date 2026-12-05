module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Anh Khoa, Nguyen Dat Thuc, Ajith
   Gunaratne, "Analysis and simulation of a variational stabilization for the Helmholtz equation
   with noisy Cauchy data", arXiv:2206.11323 (v2), https://arxiv.org/abs/2206.11323, DOI:
   https://doi.org/10.1007/s10543-023-00978-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11323.IterativeDuhamel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2206_11323.CauchyProblem
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Iterative Linearization Scheme Convergence (`arXiv:2206.11323v2`, Section 4)

This module proves **Theorem 7 (Convergence of linearization)** of Section 4
(`elsarticle-template.tex:L808--881`) of `arXiv:2206.11323v2` together with a single-mode disproof
showing that `(x̄, η)` in Theorem 7 cannot both be chosen independently of `σ ≥ 1`.

## Main results

* `convergence_of_linearization`, `convergence_of_linearization_eps`: **Theorem 7** (strong
  convergence and geometric error rates in `UpsilonSpace xbar` for `u`, `u_y`, `u_x`, and `P u`).
* `not_theorem_7_uniform_in_sigma`: concrete single-mode counterexample showing that the
  contraction interval `x̄` and factor `η` in Theorem 7 cannot both be chosen independently of
  `σ ≥ 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11323

open MeasureTheory Set Filter TopologicalSpace
open scoped RealInnerProductSpace Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma proj01_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : proj01 x = ⟨x, hx⟩ :=
  Set.projIcc_of_mem zero_le_one hx

private lemma proj01_val_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : (proj01 x).1 = x :=
  congrArg Subtype.val (proj01_of_mem hx)

/-! ### Theorem 7: Convergence of Linearization -/

/-- **Theorem 7 (Convergence of linearization)** (`elsarticle-template.tex:L808--814`):
For `k > 0`, `γ > 1`, `k ≤ log γ`, `σ ≥ 1`, and any tolerance `δ > 0`, there exist `x̄ ∈ (0, 1]`
and `η ∈ (0, min 1 δ)` (independent of `u₀^ε`) such that for every `u₀^ε ∈ H¹₀(0, 1)`, weak
solution `(u^ε, u^ε_x, u^ε_{xx})`, and iterative sequence `(seqU, seqUx, seqUxx)`:
(a) `seqU q`, `seqU_y q`, `seqU_x q`, and `P_ε(seqU q)` converge strongly in `UpsilonSpace x̄` to
    `u^ε`, `u^ε_y`, `u^ε_x`, and `P_ε u^ε`;
(b) for every `q ≥ 1`, the geometric `η^q / (1 - η)` error bounds of Theorem 7 hold. -/
theorem convergence_of_linearization {k γ σ δ : ℝ}
    (hk : 0 < k) (hγ : 1 < γ) (hkγ : k ≤ Real.log γ) (hσ : 1 ≤ σ) (hδ : 0 < δ) :
    ∃ (xbar : ℝ) (hxbar : xbar ∈ Set.Ioc (0 : ℝ) 1) (η : ℝ),
      η ∈ Set.Ioo (0 : ℝ) (min 1 δ) ∧
      ∀ (u0ε : H01Unit)
        (uε : C(Set.Icc (0 : ℝ) 1, H01Unit))
        (uεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2))
        (uεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
        (seqU : ℕ → C(Set.Icc (0 : ℝ) 1, H01Unit))
        (seqUx : ℕ → C(Set.Icc (0 : ℝ) 1, UnitIntervalL2))
        (seqUxx : ℕ → Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))),
        IsWeakSolution k γ (h01InclL u0ε) uε uεx uεxx →
        IsIterativeSequence k γ u0ε seqU seqUx seqUxx →
        (Tendsto (fun q ↦ restrictUpsilon hxbar.2 (h01ValCont (seqU q))) atTop
            (𝓝 (restrictUpsilon hxbar.2 (h01ValCont uε))) ∧
          Tendsto (fun q ↦ restrictUpsilon hxbar.2 (h01GradCont (seqU q))) atTop
            (𝓝 (restrictUpsilon hxbar.2 (h01GradCont uε))) ∧
          Tendsto (fun q ↦ restrictUpsilon hxbar.2 (seqUx q)) atTop
            (𝓝 (restrictUpsilon hxbar.2 uεx)) ∧
          Tendsto (fun q ↦ restrictUpsilon hxbar.2 (operatorPCont k γ (seqU q))) atTop
            (𝓝 (restrictUpsilon hxbar.2 (operatorPCont k γ uε)))) ∧
        ∀ q : ℕ, 1 ≤ q →
          ‖restrictUpsilon hxbar.2 (h01GradCont (seqU q)) -
              restrictUpsilon hxbar.2 (h01GradCont uε)‖ +
            σ * Real.log γ *
              ‖restrictUpsilon hxbar.2 (h01ValCont (seqU q)) -
                restrictUpsilon hxbar.2 (h01ValCont uε)‖ ≤
            (η ^ q / (1 - η)) *
              (‖restrictUpsilon hxbar.2 (h01GradCont (seqU 1)) -
                  restrictUpsilon hxbar.2 (h01GradCont (seqU 0))‖ +
                k * ‖restrictUpsilon hxbar.2 (h01ValCont (seqU 1)) -
                  restrictUpsilon hxbar.2 (h01ValCont (seqU 0))‖) ∧
          ‖restrictUpsilon hxbar.2 (seqUx q) - restrictUpsilon hxbar.2 uεx‖ ≤
            (η ^ q / (1 - η)) *
              (‖restrictUpsilon hxbar.2 (h01GradCont (seqU 1)) -
                  restrictUpsilon hxbar.2 (h01GradCont (seqU 0))‖ +
                k * ‖restrictUpsilon hxbar.2 (h01ValCont (seqU 1)) -
                  restrictUpsilon hxbar.2 (h01ValCont (seqU 0))‖) ∧
          ‖restrictUpsilon hxbar.2 (operatorPCont k γ (seqU q)) -
              restrictUpsilon hxbar.2 (operatorPCont k γ uε)‖ ≤
            (2 * Real.log γ * η ^ q / (1 - η)) *
              (‖restrictUpsilon hxbar.2 (h01GradCont (seqU 1)) -
                  restrictUpsilon hxbar.2 (h01GradCont (seqU 0))‖ +
                k * ‖restrictUpsilon hxbar.2 (h01ValCont (seqU 1)) -
                  restrictUpsilon hxbar.2 (h01ValCont (seqU 0))‖) := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  have hσlog : 0 < σ * Real.log γ := by positivity
  have hk_le_σlog : k ≤ σ * Real.log γ := hkγ.trans (le_mul_of_one_le_left hlog.le hσ)
  set η : ℝ := min 1 δ / 2
  have hη_pos : 0 < η := by positivity
  have hη_lt_min : η < min 1 δ := half_lt_self (lt_min one_pos hδ)
  have hη_lt_one : η < 1 := hη_lt_min.trans_le (min_le_left 1 δ)
  have h1mη : 0 < 1 - η := sub_pos.mpr hη_lt_one
  set B : ℝ := k ^ 2 + 2 * (Real.log γ) ^ 2
  have hB : 0 < B := by positivity
  set M : ℝ := min (k * η) ((k / (σ * Real.log γ)) * η)
  have hM : 0 < M := lt_min (by positivity) (by positivity)
  set xbar : ℝ := min 1 (M / B)
  have hxbar_pos : 0 < xbar := lt_min one_pos (div_pos hM hB)
  have hxbar_le : xbar ≤ 1 := min_le_left 1 (M / B)
  have hxbar_mem : xbar ∈ Set.Ioc (0 : ℝ) 1 := ⟨hxbar_pos, hxbar_le⟩
  have hBxbar_le_M : B * xbar ≤ M := by
    calc
      B * xbar ≤ B * (M / B) := mul_le_mul_of_nonneg_left (min_le_right 1 (M / B)) hB.le
      _ = M := mul_div_cancel₀ M hB.ne'
  have hBxbar_le_kη : B * xbar ≤ k * η := hBxbar_le_M.trans (min_le_left _ _)
  set r : ℝ := B * xbar ^ 2
  have hr_nn : 0 ≤ r := by positivity
  have hr_le_Bxbar : r ≤ B * xbar := by
    have : xbar ^ 2 ≤ xbar := by nlinarith
    exact mul_le_mul_of_nonneg_left this hB.le
  have hσlog_r : σ * Real.log γ * r ≤ k * η := by
    have hr_le : r ≤ (k / (σ * Real.log γ)) * η :=
      hr_le_Bxbar.trans (hBxbar_le_M.trans (min_le_right _ _))
    calc
      σ * Real.log γ * r ≤ σ * Real.log γ * ((k / (σ * Real.log γ)) * η) :=
        mul_le_mul_of_nonneg_left hr_le hσlog.le
      _ = k * η := by field_simp [hσlog.ne']
  have hr_le_η : r ≤ η := by
    have h1 : σ * Real.log γ * r ≤ σ * Real.log γ * η :=
      hσlog_r.trans (mul_le_mul_of_nonneg_right hk_le_σlog hη_pos.le)
    exact le_of_mul_le_mul_left h1 hσlog
  have h1mr : 0 < 1 - r := sub_pos.mpr (hr_le_η.trans_lt hη_lt_one)
  refine ⟨xbar, hxbar_mem, η, ⟨hη_pos, hη_lt_min⟩, ?_⟩
  intro u0ε uε uεx uεxx seqU seqUx seqUxx hsol hseq
  set EV : ℕ → ℝ := fun q ↦
    ‖restrictUpsilon hxbar_le (h01ValCont (seqU q)) - restrictUpsilon hxbar_le (h01ValCont uε)‖
  set EG : ℕ → ℝ := fun q ↦
    ‖restrictUpsilon hxbar_le (h01GradCont (seqU q)) - restrictUpsilon hxbar_le (h01GradCont uε)‖
  set EX : ℕ → ℝ := fun q ↦
    ‖restrictUpsilon hxbar_le (seqUx q) - restrictUpsilon hxbar_le uεx‖
  set V0 : ℝ :=
    ‖restrictUpsilon hxbar_le (h01ValCont (seqU 1)) -
      restrictUpsilon hxbar_le (h01ValCont (seqU 0))‖
  set G0 : ℝ :=
    ‖restrictUpsilon hxbar_le (h01GradCont (seqU 1)) -
      restrictUpsilon hxbar_le (h01GradCont (seqU 0))‖
  have hEV_step : ∀ q : ℕ, EV (q + 1) ≤ r * EV q := fun q ↦ by
    simpa only [EV, restrictUpsilon_sub] using
      norm_restrictUpsilon_h01ValCont_sub_le (hseq.step q) hsol.toIsIterativeStep
        hxbar_pos.le hxbar_le
  have hEG_step : ∀ q : ℕ, EG (q + 1) ≤ r * EG q := fun q ↦ by
    simpa only [EG, restrictUpsilon_sub] using
      norm_restrictUpsilon_h01GradCont_sub_le (hseq.step q) hsol.toIsIterativeStep
        hxbar_pos.le hxbar_le
  have hEX_step : ∀ q : ℕ, EX (q + 1) ≤ B * xbar * EV q := fun q ↦ by
    simpa only [EX, EV, restrictUpsilon_sub] using
      norm_restrictUpsilon_ux_sub_le (hseq.step q) hsol.toIsIterativeStep
        hxbar_pos.le hxbar_le
  have hEV_pow : ∀ q : ℕ, EV q ≤ r ^ q * EV 0 := fun q ↦ by
    induction q with
    | zero => simp
    | succ n ih =>
      calc
        EV (n + 1) ≤ r * EV n := hEV_step n
        _ ≤ r * (r ^ n * EV 0) := mul_le_mul_of_nonneg_left ih hr_nn
        _ = r ^ (n + 1) * EV 0 := by ring
  have hEG_pow : ∀ q : ℕ, EG q ≤ r ^ q * EG 0 := fun q ↦ by
    induction q with
    | zero => simp
    | succ n ih =>
      calc
        EG (n + 1) ≤ r * EG n := hEG_step n
        _ ≤ r * (r ^ n * EG 0) := mul_le_mul_of_nonneg_left ih hr_nn
        _ = r ^ (n + 1) * EG 0 := by ring
  have hEV0 : EV 0 ≤ V0 / (1 - r) := by
    have htri : EV 0 ≤ V0 + EV 1 := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub
        (restrictUpsilon hxbar_le (h01ValCont (seqU 0)))
        (restrictUpsilon hxbar_le (h01ValCont (seqU 1)))
        (restrictUpsilon hxbar_le (h01ValCont uε))
      rw [norm_sub_rev (restrictUpsilon hxbar_le (h01ValCont (seqU 0)))
        (restrictUpsilon hxbar_le (h01ValCont (seqU 1)))] at h1
      exact h1
    have h2 : (1 - r) * EV 0 ≤ V0 := by linarith [hEV_step 0]
    exact (le_div_iff₀ h1mr).mpr (by linarith)
  have hEG0 : EG 0 ≤ G0 / (1 - r) := by
    have htri : EG 0 ≤ G0 + EG 1 := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub
        (restrictUpsilon hxbar_le (h01GradCont (seqU 0)))
        (restrictUpsilon hxbar_le (h01GradCont (seqU 1)))
        (restrictUpsilon hxbar_le (h01GradCont uε))
      rw [norm_sub_rev (restrictUpsilon hxbar_le (h01GradCont (seqU 0)))
        (restrictUpsilon hxbar_le (h01GradCont (seqU 1)))] at h1
      exact h1
    have h2 : (1 - r) * EG 0 ≤ G0 := by linarith [hEG_step 0]
    exact (le_div_iff₀ h1mr).mpr (by linarith)
  have hbounds : ∀ q : ℕ, 1 ≤ q →
      (EG q + σ * Real.log γ * EV q ≤ (η ^ q / (1 - η)) * (G0 + k * V0)) ∧
      (EX q ≤ (η ^ q / (1 - η)) * (G0 + k * V0)) ∧
      (‖restrictUpsilon hxbar_le (operatorPCont k γ (seqU q)) -
          restrictUpsilon hxbar_le (operatorPCont k γ uε)‖ ≤
        (2 * Real.log γ * η ^ q / (1 - η)) * (G0 + k * V0)) := by
    intro q hq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
    have hr_pow : r ^ m ≤ η ^ m := pow_le_pow_left₀ hr_nn hr_le_η m
    have hG_bound : EG (m + 1) ≤ (η ^ (m + 1) / (1 - η)) * G0 := by
      have hrq : r ^ (m + 1) ≤ η ^ (m + 1) := pow_le_pow_left₀ hr_nn hr_le_η (m + 1)
      have hfrac : r ^ (m + 1) / (1 - r) ≤ η ^ (m + 1) / (1 - η) :=
        div_le_div₀ (by positivity) hrq h1mη (by linarith)
      calc
        EG (m + 1) ≤ r ^ (m + 1) * EG 0 := hEG_pow (m + 1)
        _ ≤ r ^ (m + 1) * (G0 / (1 - r)) := mul_le_mul_of_nonneg_left hEG0 (by positivity)
        _ = (r ^ (m + 1) / (1 - r)) * G0 := by ring
        _ ≤ (η ^ (m + 1) / (1 - η)) * G0 := mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)
    have hV_bound : σ * Real.log γ * EV (m + 1) ≤ (η ^ (m + 1) / (1 - η)) * (k * V0) := by
      have hnum : σ * Real.log γ * r ^ (m + 1) ≤ k * η ^ (m + 1) := by
        calc
          σ * Real.log γ * r ^ (m + 1) = (σ * Real.log γ * r) * r ^ m := by ring
          _ ≤ (k * η) * η ^ m :=
            mul_le_mul hσlog_r hr_pow (pow_nonneg hr_nn m) (by positivity)
          _ = k * η ^ (m + 1) := by ring
      have hfrac : σ * Real.log γ * r ^ (m + 1) / (1 - r) ≤ k * η ^ (m + 1) / (1 - η) :=
        div_le_div₀ (by positivity) hnum h1mη (by linarith)
      calc
        σ * Real.log γ * EV (m + 1)
            ≤ σ * Real.log γ * (r ^ (m + 1) * EV 0) :=
              mul_le_mul_of_nonneg_left (hEV_pow (m + 1)) hσlog.le
        _ ≤ σ * Real.log γ * (r ^ (m + 1) * (V0 / (1 - r))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hEV0 (pow_nonneg hr_nn _)) hσlog.le
        _ = (σ * Real.log γ * r ^ (m + 1) / (1 - r)) * V0 := by ring
        _ ≤ (k * η ^ (m + 1) / (1 - η)) * V0 := mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)
        _ = (η ^ (m + 1) / (1 - η)) * (k * V0) := by ring
    have h1 : EG (m + 1) + σ * Real.log γ * EV (m + 1) ≤
        (η ^ (m + 1) / (1 - η)) * (G0 + k * V0) := by
      linarith
    have h2 : EX (m + 1) ≤ (η ^ (m + 1) / (1 - η)) * (G0 + k * V0) := by
      have hnum : B * xbar * r ^ m ≤ k * η ^ (m + 1) := by
        calc
          B * xbar * r ^ m ≤ (k * η) * η ^ m :=
            mul_le_mul hBxbar_le_kη hr_pow (pow_nonneg hr_nn m) (by positivity)
          _ = k * η ^ (m + 1) := by ring
      have hfrac : B * xbar * r ^ m / (1 - r) ≤ k * η ^ (m + 1) / (1 - η) :=
        div_le_div₀ (by positivity) hnum h1mη (by linarith)
      calc
        EX (m + 1) ≤ B * xbar * EV m := hEX_step m
        _ ≤ B * xbar * (r ^ m * EV 0) :=
            mul_le_mul_of_nonneg_left (hEV_pow m) (by positivity)
        _ ≤ B * xbar * (r ^ m * (V0 / (1 - r))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hEV0 (pow_nonneg hr_nn m)) (by positivity)
        _ = (B * xbar * r ^ m / (1 - r)) * V0 := by ring
        _ ≤ (k * η ^ (m + 1) / (1 - η)) * V0 := mul_le_mul_of_nonneg_right hfrac (norm_nonneg _)
        _ = (η ^ (m + 1) / (1 - η)) * (k * V0) := by ring
        _ ≤ (η ^ (m + 1) / (1 - η)) * (G0 + k * V0) := by
            have : 0 ≤ (η ^ (m + 1) / (1 - η)) * G0 :=
              mul_nonneg (by positivity) (norm_nonneg _)
            linarith
    have h3 : ‖restrictUpsilon hxbar_le (operatorPCont k γ (seqU (m + 1))) -
          restrictUpsilon hxbar_le (operatorPCont k γ uε)‖ ≤
        (2 * Real.log γ * η ^ (m + 1) / (1 - η)) * (G0 + k * V0) := by
      have hEG_le : EG (m + 1) ≤ (η ^ (m + 1) / (1 - η)) * (G0 + k * V0) := by
        have : 0 ≤ σ * Real.log γ * EV (m + 1) := mul_nonneg hσlog.le (norm_nonneg _)
        linarith
      calc
        ‖restrictUpsilon hxbar_le (operatorPCont k γ (seqU (m + 1))) -
            restrictUpsilon hxbar_le (operatorPCont k γ uε)‖
            ≤ 2 * Real.log γ * EG (m + 1) :=
              norm_restrictUpsilon_operatorPCont_sub_le hγ.le hxbar_le _ _
        _ ≤ 2 * Real.log γ * ((η ^ (m + 1) / (1 - η)) * (G0 + k * V0)) :=
              mul_le_mul_of_nonneg_left hEG_le (by positivity)
        _ = (2 * Real.log γ * η ^ (m + 1) / (1 - η)) * (G0 + k * V0) := by ring
    exact ⟨h1, h2, h3⟩
  have hη_tendsto : Tendsto (fun q : ℕ ↦ η ^ q) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hη_pos.le hη_lt_one
  have hRHS_tendsto : Tendsto (fun q : ℕ ↦ (η ^ q / (1 - η)) * (G0 + k * V0)) atTop (𝓝 0) := by
    simpa only [zero_div, zero_mul] using (hη_tendsto.div_const (1 - η)).mul_const (G0 + k * V0)
  have hconv_u : Tendsto (fun q ↦ restrictUpsilon hxbar_le (h01ValCont (seqU q))) atTop
      (𝓝 (restrictUpsilon hxbar_le (h01ValCont uε))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [zero_div] using hRHS_tendsto.div_const (σ * Real.log γ))
    filter_upwards [eventually_ge_atTop 1] with q hq
    have h1 := (hbounds q hq).1
    have : 0 ≤ EG q := norm_nonneg _
    exact (le_div_iff₀ hσlog).mpr (by linarith)
  have hconv_uy : Tendsto (fun q ↦ restrictUpsilon hxbar_le (h01GradCont (seqU q))) atTop
      (𝓝 (restrictUpsilon hxbar_le (h01GradCont uε))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hRHS_tendsto
    filter_upwards [eventually_ge_atTop 1] with q hq
    have h1 := (hbounds q hq).1
    have : 0 ≤ σ * Real.log γ * EV q := mul_nonneg hσlog.le (norm_nonneg _)
    linarith
  have hconv_ux : Tendsto (fun q ↦ restrictUpsilon hxbar_le (seqUx q)) atTop
      (𝓝 (restrictUpsilon hxbar_le uεx)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hRHS_tendsto
    filter_upwards [eventually_ge_atTop 1] with q hq
    exact (hbounds q hq).2.1
  have hconv_P : Tendsto (fun q ↦ restrictUpsilon hxbar_le (operatorPCont k γ (seqU q))) atTop
      (𝓝 (restrictUpsilon hxbar_le (operatorPCont k γ uε))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using hRHS_tendsto.const_mul (2 * Real.log γ))
    filter_upwards [eventually_ge_atTop 1] with q hq
    have h3 := (hbounds q hq).2.2
    linarith [show (2 * Real.log γ * η ^ q / (1 - η)) * (G0 + k * V0) =
      2 * Real.log γ * ((η ^ q / (1 - η)) * (G0 + k * V0)) by ring]
  exact ⟨⟨hconv_u, hconv_uy, hconv_ux, hconv_P⟩, hbounds⟩

/-- Specialization of **Theorem 7** (`elsarticle-template.tex:L808--814`) to the choice
`γ = ε^(-α)` with `0 < α` (in particular `α ∈ (0, 1]`), `0 < ε < 1`, and `ε ≤ exp(-k / α)`,
retaining the verbatim factor `σ * Real.log (ε ^ (-α))`. -/
theorem convergence_of_linearization_eps {k α ε σ δ : ℝ}
    (hk : 0 < k) (hα0 : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεk : ε ≤ Real.exp (-k / α)) (hσ : 1 ≤ σ) (hδ : 0 < δ) :
    ∃ (xbar : ℝ) (hxbar : xbar ∈ Set.Ioc (0 : ℝ) 1) (η : ℝ),
      η ∈ Set.Ioo (0 : ℝ) (min 1 δ) ∧
      ∀ (u0ε : H01Unit)
        (uε : C(Set.Icc (0 : ℝ) 1, H01Unit))
        (uεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2))
        (uεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
        (seqU : ℕ → C(Set.Icc (0 : ℝ) 1, H01Unit))
        (seqUx : ℕ → C(Set.Icc (0 : ℝ) 1, UnitIntervalL2))
        (seqUxx : ℕ → Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))),
        IsWeakSolution k (ε ^ (-α)) (h01InclL u0ε) uε uεx uεxx →
        IsIterativeSequence k (ε ^ (-α)) u0ε seqU seqUx seqUxx →
        (Tendsto (fun q ↦ restrictUpsilon hxbar.2 (h01ValCont (seqU q))) atTop
            (𝓝 (restrictUpsilon hxbar.2 (h01ValCont uε))) ∧
          Tendsto (fun q ↦ restrictUpsilon hxbar.2 (h01GradCont (seqU q))) atTop
            (𝓝 (restrictUpsilon hxbar.2 (h01GradCont uε))) ∧
          Tendsto (fun q ↦ restrictUpsilon hxbar.2 (seqUx q)) atTop
            (𝓝 (restrictUpsilon hxbar.2 uεx)) ∧
          Tendsto (fun q ↦ restrictUpsilon hxbar.2 (operatorPCont k (ε ^ (-α)) (seqU q))) atTop
            (𝓝 (restrictUpsilon hxbar.2 (operatorPCont k (ε ^ (-α)) uε)))) ∧
        ∀ q : ℕ, 1 ≤ q →
          ‖restrictUpsilon hxbar.2 (h01GradCont (seqU q)) -
              restrictUpsilon hxbar.2 (h01GradCont uε)‖ +
            σ * Real.log (ε ^ (-α)) *
              ‖restrictUpsilon hxbar.2 (h01ValCont (seqU q)) -
                restrictUpsilon hxbar.2 (h01ValCont uε)‖ ≤
            (η ^ q / (1 - η)) *
              (‖restrictUpsilon hxbar.2 (h01GradCont (seqU 1)) -
                  restrictUpsilon hxbar.2 (h01GradCont (seqU 0))‖ +
                k * ‖restrictUpsilon hxbar.2 (h01ValCont (seqU 1)) -
                  restrictUpsilon hxbar.2 (h01ValCont (seqU 0))‖) ∧
          ‖restrictUpsilon hxbar.2 (seqUx q) - restrictUpsilon hxbar.2 uεx‖ ≤
            (η ^ q / (1 - η)) *
              (‖restrictUpsilon hxbar.2 (h01GradCont (seqU 1)) -
                  restrictUpsilon hxbar.2 (h01GradCont (seqU 0))‖ +
                k * ‖restrictUpsilon hxbar.2 (h01ValCont (seqU 1)) -
                  restrictUpsilon hxbar.2 (h01ValCont (seqU 0))‖) ∧
          ‖restrictUpsilon hxbar.2 (operatorPCont k (ε ^ (-α)) (seqU q)) -
              restrictUpsilon hxbar.2 (operatorPCont k (ε ^ (-α)) uε)‖ ≤
            (2 * Real.log (ε ^ (-α)) * η ^ q / (1 - η)) *
              (‖restrictUpsilon hxbar.2 (h01GradCont (seqU 1)) -
                  restrictUpsilon hxbar.2 (h01GradCont (seqU 0))‖ +
                k * ‖restrictUpsilon hxbar.2 (h01ValCont (seqU 1)) -
                  restrictUpsilon hxbar.2 (h01ValCont (seqU 0))‖) := by
  have hlogε : Real.log ε < 0 := Real.log_neg hε0 hε1
  have hlogγ : Real.log (ε ^ (-α)) = (-α) * Real.log ε := Real.log_rpow hε0 (-α)
  have hγ : 1 < ε ^ (-α) := by
    rw [Real.rpow_def_of_pos hε0]
    exact Real.one_lt_exp_iff.mpr (by nlinarith)
  have hkγ : k ≤ Real.log (ε ^ (-α)) := by
    have hle : Real.log ε ≤ -k / α := by
      have h1 := Real.log_le_log hε0 hεk
      rwa [Real.log_exp] at h1
    rw [hlogγ]
    have hmul : (-α) * (-k / α) ≤ (-α) * Real.log ε :=
      mul_le_mul_of_nonpos_left hle (by linarith)
    have hsimp : (-α) * (-k / α) = k := by field_simp [hα0.ne']
    linarith
  exact convergence_of_linearization hk hγ hkγ hσ hδ

/-! ### Non-Uniformity in `σ` for Theorem 7 -/

private lemma memLp_dual_of_continuous {f : ℝ → H1UnitDual} (hf : Continuous f) :
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hIcc : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    MeasureTheory.MemLp.of_bound
      (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self) C
      (ae_restrict_of_forall_mem measurableSet_Icc hC)
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc]

private lemma mode0_not_in_setB :
    ¬ (0 ≤ eigenFreq 1 0 ∧ eigenFreq 1 0 ≤ (Real.log (Real.exp 1)) ^ 2) := by
  intro h
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hfreq : eigenFreq 1 0 = Real.pi ^ 2 - 1 := by
    rw [eigenFreq_def, dirichletEigenvalue_def]
    norm_num
  rw [hfreq, Real.log_exp] at h
  nlinarith

private lemma singleMode0_isIterativeStep {f g g' g'' : ℝ → ℝ}
    (hf : Continuous f) (hg : ∀ x : ℝ, HasDerivAt g (g' x) x)
    (hg' : ∀ x : ℝ, HasDerivAt g' (g'' x) x) (hg'' : Continuous g'')
    (hode : ∀ x : ℝ, g'' x + dirichletEigenvalue 0 * g x = f x)
    (hg0 : g 0 = 1) (hg'0 : g' 0 = 0) :
    IsIterativeStep 1 (Real.exp 1) (h01InclL (dirichletSineH01 0))
      ⟨fun x ↦ f x.1 • dirichletSineH01 0,
        (hf.comp continuous_subtype_val).smul continuous_const⟩
      ⟨fun x ↦ g x.1 • dirichletSineH01 0,
        ((continuous_iff_continuousAt.mpr fun x ↦ (hg x).continuousAt).comp
          continuous_subtype_val).smul continuous_const⟩
      ⟨fun x ↦ g' x.1 • dirichletSineL2 0,
        ((continuous_iff_continuousAt.mpr fun x ↦ (hg' x).continuousAt).comp
          continuous_subtype_val).smul continuous_const⟩
      ((memLp_dual_of_continuous
        (l2ToH1Dual.continuous.comp (hg''.smul continuous_const))).toLp
        (fun x ↦ l2ToH1Dual (g'' x • dirichletSineL2 0))) := by
  have hcont_xx : Continuous (fun x ↦ l2ToH1Dual (g'' x • dirichletSineL2 0)) :=
    l2ToH1Dual.continuous.comp (hg''.smul continuous_const)
  have hmemLp := memLp_dual_of_continuous hcont_xx
  have hg'_cont : Continuous g' := continuous_iff_continuousAt.mpr fun x ↦ (hg' x).continuousAt
  refine
    { hasDeriv_u := fun x hx ↦ ?_
      hasWeakDeriv_ux := ?_
      weak_eq := fun ψ ↦ ?_
      init_val := by simp [hg0]
      init_deriv := by simp [hg'0] }
  · have hu_eq : (fun t ↦ h01ValL (g (proj01 t).1 • dirichletSineH01 0)) =
        fun t ↦ g (proj01 t).1 • dirichletSineL2 0 :=
      funext fun t ↦ by simp only [map_smul, h01ValL_dirichletSineH01]
    change HasDerivWithinAt (fun t ↦ h01ValL (g (proj01 t).1 • dirichletSineH01 0))
      (g' (proj01 x).1 • dirichletSineL2 0) (Set.Icc 0 1) x
    rw [hu_eq, proj01_val_of_mem hx]
    exact ((hg x).smul_const (dirichletSineL2 0)).hasDerivWithinAt.congr
      (fun _ ht ↦ congrArg (· • dirichletSineL2 0) (congrArg g (proj01_val_of_mem ht)))
      (congrArg (· • dirichletSineL2 0) (congrArg g (proj01_val_of_mem hx)))
  · let F : ℝ → H1UnitDual := fun t ↦ g' t • l2ToH1Dual (dirichletSineL2 0)
    have hF_cont : Continuous F := hg'_cont.smul continuous_const
    have hF_der : ∀ x ∈ (unitIntervalOpen : Set ℝ),
        HasLineDerivAt ℝ F (l2ToH1Dual (g'' x • dirichletSineL2 0)) x 1 :=
      fun x _ ↦ by
        have hder : HasDerivAt F (l2ToH1Dual (g'' x • dirichletSineL2 0)) x := by
          convert (hg' x).smul_const (l2ToH1Dual (dirichletSineL2 0)) using 1
          rw [map_smul]
        simpa using hder.hasFDerivAt.hasLineDerivAt (1 : ℝ)
    have hw := TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((hF_cont.locallyIntegrable (μ := MeasureTheory.volume)).locallyIntegrableOn
        (unitIntervalOpen : Set ℝ))
      ((hcont_xx.locallyIntegrable (μ := MeasureTheory.volume)).locallyIntegrableOn
        (unitIntervalOpen : Set ℝ))
      hF_der
    have hae_u : F =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun t ↦ l2ToH1Dual (g' (proj01 t).1 • dirichletSineL2 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      change g' t • l2ToH1Dual (dirichletSineL2 0) =
        l2ToH1Dual (g' (proj01 t).1 • dirichletSineL2 0)
      rw [map_smul, proj01_val_of_mem (Ioo_subset_Icc_self ht)]
    exact (hw.congr_ae hae_u).congr_ae_deriv hmemLp.coeFn_toLp.symm
  · filter_upwards [hmemLp.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x hx hI
    have hx' : (hmemLp.toLp (fun t ↦ l2ToH1Dual (g'' t • dirichletSineL2 0)) :
        ℝ → H1UnitDual) x = l2ToH1Dual (g'' x • dirichletSineL2 0) := hx
    rw [hx', map_smul, smul_apply, smul_eq_mul, l2ToH1Dual_apply, h1ValL_apply, h01InclL_apply,
      ← h01ValL_apply]
    change g'' x * ⟪dirichletSineL2 0, h01ValL ψ⟫ +
        ⟪h01GradL (g (proj01 x).1 • dirichletSineH01 0), h01GradL ψ⟫ +
        ⟪operatorP 1 (Real.exp 1) (h01ValL (f (proj01 x).1 • dirichletSineH01 0)), h01ValL ψ⟫ =
      1 ^ 2 * ⟪h01ValL (f (proj01 x).1 • dirichletSineH01 0), h01ValL ψ⟫
    simp only [proj01_val_of_mem (Ioo_subset_Icc_self hI), map_smul, h01ValL_dirichletSineH01,
      h01GradL_dirichletSineH01, operatorP_dirichletSineL2, mode0_not_in_setB, ↓reduceIte,
      zero_smul, smul_zero, inner_zero_left, add_zero, inner_smul_left, conj_trivial]
    rw [real_inner_comm (h01GradL ψ) (dirichletCosineL2 0), inner_h01Grad_dirichletCosineL2,
      real_inner_comm (dirichletSineL2 0) (h01ValL ψ)]
    have hsq : Real.sqrt (dirichletEigenvalue 0) * Real.sqrt (dirichletEigenvalue 0) =
        dirichletEigenvalue 0 := Real.mul_self_sqrt (dirichletEigenvalue_pos 0).le
    linear_combination hode x * ⟪dirichletSineL2 0, h01ValL ψ⟫ +
      g x * ⟪dirichletSineL2 0, h01ValL ψ⟫ * hsq

private def mode0IterStep (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.cos (Real.pi * x) +
    (Real.sin (Real.pi * x) / Real.pi) * (∫ s in (0 : ℝ)..x, Real.cos (Real.pi * s) * f s) -
    (Real.cos (Real.pi * x) / Real.pi) * (∫ s in (0 : ℝ)..x, Real.sin (Real.pi * s) * f s)

private def mode0IterStepDeriv (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -Real.pi * Real.sin (Real.pi * x) +
    Real.cos (Real.pi * x) * (∫ s in (0 : ℝ)..x, Real.cos (Real.pi * s) * f s) +
    Real.sin (Real.pi * x) * (∫ s in (0 : ℝ)..x, Real.sin (Real.pi * s) * f s)

private lemma mode0IterStep_derivs {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (mode0IterStep f) (mode0IterStepDeriv f x) x ∧
      HasDerivAt (mode0IterStepDeriv f)
        (f x - dirichletEigenvalue 0 * mode0IterStep f x) x := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have harg : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hcos : HasDerivAt (fun t ↦ Real.cos (Real.pi * t)) (-Real.pi * Real.sin (Real.pi * x)) x :=
    harg.cos.congr_deriv (by ring)
  have hsin : HasDerivAt (fun t ↦ Real.sin (Real.pi * t)) (Real.pi * Real.cos (Real.pi * x)) x :=
    harg.sin.congr_deriv (by ring)
  have hc_cont : Continuous fun s ↦ Real.cos (Real.pi * s) * f s :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hf
  have hs_cont : Continuous fun s ↦ Real.sin (Real.pi * s) * f s :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hf
  have hC : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, Real.cos (Real.pi * s) * f s)
      (Real.cos (Real.pi * x) * f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc_cont.intervalIntegrable 0 x)
      hc_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hc_cont.continuousAt
  have hS : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, Real.sin (Real.pi * s) * f s)
      (Real.sin (Real.pi * x) * f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hs_cont.intervalIntegrable 0 x)
      hs_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hs_cont.continuousAt
  refine ⟨?_, ?_⟩
  · have h1 := (hcos.add ((hsin.div_const Real.pi).mul hC)).sub ((hcos.div_const Real.pi).mul hS)
    exact h1.congr_deriv (by
      dsimp only [mode0IterStepDeriv]
      field_simp [hpi]
      ring)
  · have h2 := ((hsin.const_mul (-Real.pi)).add (hcos.mul hC)).add (hsin.mul hS)
    exact h2.congr_deriv (by
      dsimp only [mode0IterStep]
      have hμ : dirichletEigenvalue 0 = Real.pi ^ 2 := by
        rw [dirichletEigenvalue_def]; norm_num
      rw [hμ]
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * x)
      field_simp [hpi]
      linear_combination f x * hsc)

private def mode0SeqFun : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | q + 1 => mode0IterStep (mode0SeqFun q)

private lemma continuous_mode0SeqFun : ∀ q : ℕ, Continuous (mode0SeqFun q)
  | 0 => continuous_const
  | q + 1 => continuous_iff_continuousAt.mpr fun x ↦
      (mode0IterStep_derivs (continuous_mode0SeqFun q) x).1.continuousAt

/-- Counterexample showing that `(x̄, η)` in Theorem 7 cannot both be chosen independently of
`σ ≥ 1`: fixing `k = 1`, `ρ = 2`, `α = 1`, `ε = exp (-1)`, `γ = ε ^ (-α) = exp 1`, and
`u₀ = u₀^ε = dirichletSineH01 0`, all standing and local hypotheses of Theorems 4, 5, and 7 hold
(including the unique `M`-bounded `C([0, 1]; H²) ∩ C¹([0, 1]; H¹)` Cauchy solution `u`,
`NoiseCondition`, unique weak solution `u^ε`, and unique iterative sequence `seqU`), yet
`seqU 1 ≠ u^ε` on `[0, x̄]` for every `x̄ ∈ (0, 1]`, so the first inequality of Theorem 7 at `q = 1`
fails for sufficiently large `σ`. -/
theorem not_theorem_7_uniform_in_sigma :
    ∃ (k ρ α ε γ M : ℝ) (u0 : H1Unit) (u0ε : H01Unit)
      (u : C(Set.Icc (0 : ℝ) 1, H2Unit)) (ux : C(Set.Icc (0 : ℝ) 1, H1Unit))
      (uε : C(Set.Icc (0 : ℝ) 1, H01Unit)) (uεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2))
      (uεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
      (seqU : ℕ → C(Set.Icc (0 : ℝ) 1, H01Unit))
      (seqUx : ℕ → C(Set.Icc (0 : ℝ) 1, UnitIntervalL2))
      (seqUxx : ℕ → Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))),
      0 < k ∧ 1 < γ ∧ k ≤ Real.log γ ∧ k < ρ ∧ α ∈ Set.Ioc (0 : ℝ) 1 ∧
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧ ε ≤ Real.exp (-k / α) ∧ γ = ε ^ (-α) ∧ 0 < M ∧
      IsHelmholtzCauchySol k u0 0 u ux ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t ↦ h2ToH1L (u (proj01 t))) (ux (proj01 x)) (Set.Icc 0 1) x) ∧
      (∀ u' ux', IsHelmholtzCauchySol k u0 0 u' ux' → u' = u ∧ ux' = ux) ∧
      (∀ x, ‖u x‖ + ‖h2ToH1L (u x)‖ + ‖ux x‖ ≤ M ∧
        Real.sqrt (‖u x‖ ^ 2 + ‖ux x‖ ^ 2) ≤ M) ∧
      NoiseCondition ε u0 (h01InclL u0ε) ∧
      IsWeakSolution k γ (h01InclL u0ε) uε uεx uεxx ∧
      (∀ uε' uεx' uεxx',
        IsWeakSolution k γ (h01InclL u0ε) uε' uεx' uεxx' →
          uε' = uε ∧ uεx' = uεx ∧ uεxx' = uεxx) ∧
      IsIterativeSequence k γ u0ε seqU seqUx seqUxx ∧
      (∀ seqU' seqUx' seqUxx',
        IsIterativeSequence k γ u0ε seqU' seqUx' seqUxx' →
          ∀ q, seqU' q = seqU q ∧ seqUx' q = seqUx q) ∧
      ¬ ∃ (xbar : ℝ) (hxbar : xbar ∈ Set.Ioc (0 : ℝ) 1) (η : ℝ),
        η ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ σ : ℝ, 1 ≤ σ →
          ∀ q : ℕ, 1 ≤ q →
            ‖restrictUpsilon hxbar.2 (h01GradCont (seqU q)) -
                restrictUpsilon hxbar.2 (h01GradCont uε)‖ +
              σ * Real.log γ *
                ‖restrictUpsilon hxbar.2 (h01ValCont (seqU q)) -
                  restrictUpsilon hxbar.2 (h01ValCont uε)‖ ≤
              (η ^ q / (1 - η)) *
                (‖restrictUpsilon hxbar.2 (h01GradCont (seqU 1)) -
                    restrictUpsilon hxbar.2 (h01GradCont (seqU 0))‖ +
                  Real.log γ * ‖restrictUpsilon hxbar.2 (h01ValCont (seqU 1)) -
                    restrictUpsilon hxbar.2 (h01ValCont (seqU 0))‖) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hfreq_pos : 0 < Real.pi ^ 2 - 1 := by nlinarith
  set ν : ℝ := Real.sqrt (Real.pi ^ 2 - 1)
  have hν_pos : 0 < ν := Real.sqrt_pos.mpr hfreq_pos
  have hν2 : ν ^ 2 = Real.pi ^ 2 - 1 := Real.sq_sqrt hfreq_pos.le
  have h0A1 : (0 : ℕ) ∈ setA1 1 := by
    rw [mem_setA1_iff, eigenFreq_def, dirichletEigenvalue_def]; norm_num; linarith
  have hfreq_eq : eigenFreq 1 0 = Real.pi ^ 2 - 1 := by
    rw [eigenFreq_def, dirichletEigenvalue_def]; norm_num
  have hCauchy : IsHelmholtzCauchySol 1 (h01InclL (dirichletSineH01 0)) 0
      (singleModeA1U 1 0 1) (singleModeA1Ux 1 0 1) := by
    simpa only [one_smul] using singleModeA1CauchySol h0A1 1
  have hCauchyH1Deriv' : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ h2ToH1L (singleModeA1U 1 0 1 (proj01 t)))
        (singleModeA1Ux 1 0 1 (proj01 x)) (Set.Icc 0 1) x := by
    intro x hx
    have harg : HasDerivAt (fun t : ℝ ↦ ν * t) ν x := by
      simpa using (hasDerivAt_id x).const_mul ν
    have hd : HasDerivWithinAt
        (fun t : ℝ ↦ Real.cosh (ν * t) • h01InclL (dirichletSineH01 0))
        ((ν * Real.sinh (ν * x)) • h01InclL (dirichletSineH01 0)) (Set.Icc 0 1) x :=
      ((harg.cosh.congr_deriv (by ring)).smul_const
        (h01InclL (dirichletSineH01 0))).hasDerivWithinAt
    have hderiv_eq : (ν * Real.sinh (ν * x)) • h01InclL (dirichletSineH01 0) =
        singleModeA1Ux 1 0 1 (proj01 x) := by
      rw [singleModeA1Ux_apply, one_mul, hfreq_eq, proj01_of_mem hx, h01InclL_apply]
    rw [← hderiv_eq]
    exact hd.congr
      (fun t ht ↦ by
        rw [singleModeA1U_apply, one_mul, hfreq_eq, map_smul, h2ToH1L_dirichletSineH2,
          proj01_of_mem ht])
      (by
        rw [singleModeA1U_apply, one_mul, hfreq_eq, map_smul, h2ToH1L_dirichletSineH2,
          proj01_of_mem hx])
  let M : ℝ := Real.cosh ν * ‖dirichletSineH2 0‖ +
    Real.cosh ν * ‖h01InclL (dirichletSineH01 0)‖ +
    ν * Real.sinh ν * ‖h01InclL (dirichletSineH01 0)‖ + 1
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ Real.cosh ν * ‖dirichletSineH2 0‖ :=
      mul_nonneg (Real.cosh_pos _).le (norm_nonneg _)
    have h2 : 0 ≤ Real.cosh ν * ‖h01InclL (dirichletSineH01 0)‖ :=
      mul_nonneg (Real.cosh_pos _).le (norm_nonneg _)
    have h3 : 0 ≤ ν * Real.sinh ν * ‖h01InclL (dirichletSineH01 0)‖ :=
      mul_nonneg (mul_nonneg hν_pos.le (Real.sinh_nonneg_iff.mpr hν_pos.le)) (norm_nonneg _)
    linarith
  have hM_bound : ∀ x : Set.Icc (0 : ℝ) 1,
      ‖singleModeA1U 1 0 1 x‖ + ‖h2ToH1L (singleModeA1U 1 0 1 x)‖ + ‖singleModeA1Ux 1 0 1 x‖ ≤ M ∧
        Real.sqrt (‖singleModeA1U 1 0 1 x‖ ^ 2 + ‖singleModeA1Ux 1 0 1 x‖ ^ 2) ≤ M := by
    intro x
    have hνx_nn : 0 ≤ ν * x.1 := mul_nonneg hν_pos.le x.2.1
    have hνx_le : ν * x.1 ≤ ν := by nlinarith [x.2.2]
    have hcosh_le : Real.cosh (ν * x.1) ≤ Real.cosh ν := by
      rw [Real.cosh_le_cosh, abs_of_nonneg hνx_nn, abs_of_nonneg hν_pos.le]
      exact hνx_le
    have hsinh_le : Real.sinh (ν * x.1) ≤ Real.sinh ν := Real.sinh_le_sinh.mpr hνx_le
    have h1 : ‖singleModeA1U 1 0 1 x‖ ≤ Real.cosh ν * ‖dirichletSineH2 0‖ := by
      rw [singleModeA1U_apply, one_mul, hfreq_eq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.cosh_pos _)]
      exact mul_le_mul_of_nonneg_right hcosh_le (norm_nonneg _)
    have h2 : ‖h2ToH1L (singleModeA1U 1 0 1 x)‖ ≤
        Real.cosh ν * ‖h01InclL (dirichletSineH01 0)‖ := by
      rw [singleModeA1U_apply, one_mul, hfreq_eq, map_smul, h2ToH1L_dirichletSineH2, norm_smul,
        Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
      exact mul_le_mul_of_nonneg_right hcosh_le (norm_nonneg _)
    have h3 : ‖singleModeA1Ux 1 0 1 x‖ ≤ ν * Real.sinh ν * ‖h01InclL (dirichletSineH01 0)‖ := by
      rw [singleModeA1Ux_apply, one_mul, hfreq_eq, ← h01InclL_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hν_pos.le (Real.sinh_nonneg_iff.mpr hνx_nn))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsinh_le hν_pos.le)
        (norm_nonneg _)
    have hsum : ‖singleModeA1U 1 0 1 x‖ + ‖h2ToH1L (singleModeA1U 1 0 1 x)‖ +
        ‖singleModeA1Ux 1 0 1 x‖ ≤ M := by dsimp only [M]; linarith
    refine ⟨hsum, ?_⟩
    have hsq : ‖singleModeA1U 1 0 1 x‖ ^ 2 + ‖singleModeA1Ux 1 0 1 x‖ ^ 2 ≤ M ^ 2 := by
      have hsub : ‖singleModeA1U 1 0 1 x‖ + ‖singleModeA1Ux 1 0 1 x‖ ≤ M := by
        linarith [norm_nonneg (h2ToH1L (singleModeA1U 1 0 1 x))]
      nlinarith [norm_nonneg (singleModeA1U 1 0 1 x), norm_nonneg (singleModeA1Ux 1 0 1 x)]
    exact Real.sqrt_le_iff.mpr ⟨hM_pos.le, hsq⟩
  let aEps : ℝ → ℝ := fun x ↦ Real.cos (ν * x)
  let aEps' : ℝ → ℝ := fun x ↦ -ν * Real.sin (ν * x)
  let aEps'' : ℝ → ℝ := fun x ↦ -(Real.pi ^ 2 - 1) * Real.cos (ν * x)
  have haEps_cont : Continuous aEps :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have haEps''_cont : Continuous aEps'' :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have haEps_d1 : ∀ x : ℝ, HasDerivAt aEps (aEps' x) x := fun x ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ ν * t) ν x := by
      simpa using (hasDerivAt_id x).const_mul ν
    exact harg.cos.congr_deriv (by dsimp only [aEps']; ring)
  have haEps_d2 : ∀ x : ℝ, HasDerivAt aEps' (aEps'' x) x := fun x ↦ by
    have harg : HasDerivAt (fun t : ℝ ↦ ν * t) ν x := by
      simpa using (hasDerivAt_id x).const_mul ν
    exact (harg.sin.const_mul (-ν)).congr_deriv (by
      dsimp only [aEps'']
      linear_combination -Real.cos (ν * x) * hν2)
  have haEps_ode : ∀ x : ℝ, aEps'' x + dirichletEigenvalue 0 * aEps x = aEps x := fun x ↦ by
    dsimp only [aEps, aEps'']
    rw [dirichletEigenvalue_def]
    norm_num
    ring
  have hstep_eps := singleMode0_isIterativeStep haEps_cont haEps_d1 haEps_d2 haEps''_cont
    haEps_ode (by simp [aEps]) (by simp [aEps'])
  let uε : C(Set.Icc (0 : ℝ) 1, H01Unit) := ⟨fun x ↦ aEps x.1 • dirichletSineH01 0,
    ((continuous_iff_continuousAt.mpr fun x ↦ (haEps_d1 x).continuousAt).comp
      continuous_subtype_val).smul continuous_const⟩
  let uεx : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2) := ⟨fun x ↦ aEps' x.1 • dirichletSineL2 0,
    ((continuous_iff_continuousAt.mpr fun x ↦ (haEps_d2 x).continuousAt).comp
      continuous_subtype_val).smul continuous_const⟩
  let uεxx : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (memLp_dual_of_continuous
      (l2ToH1Dual.continuous.comp (haEps''_cont.smul continuous_const))).toLp
      (fun x ↦ l2ToH1Dual (aEps'' x • dirichletSineL2 0))
  have hsol_eps : IsWeakSolution 1 (Real.exp 1) (h01InclL (dirichletSineH01 0)) uε uεx uεxx :=
    ⟨hstep_eps.hasDeriv_u, hstep_eps.hasWeakDeriv_ux, hstep_eps.weak_eq,
      hstep_eps.init_val, hstep_eps.init_deriv⟩
  let seqU : ℕ → C(Set.Icc (0 : ℝ) 1, H01Unit) := fun q ↦
    ⟨fun x ↦ mode0SeqFun q x.1 • dirichletSineH01 0,
      ((continuous_mode0SeqFun q).comp continuous_subtype_val).smul continuous_const⟩
  let seqUx : ℕ → C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)
    | 0 => ⟨fun _ ↦ 0, continuous_const⟩
    | q + 1 => ⟨fun x ↦ mode0IterStepDeriv (mode0SeqFun q) x.1 • dirichletSineL2 0,
        ((continuous_iff_continuousAt.mpr fun x ↦
          (mode0IterStep_derivs (continuous_mode0SeqFun q) x).2.continuousAt).comp
            continuous_subtype_val).smul continuous_const⟩
  let seqUxx : ℕ → Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))
    | 0 => 0
    | q + 1 => (memLp_dual_of_continuous
        (l2ToH1Dual.continuous.comp
          (((continuous_mode0SeqFun q).sub
            (continuous_const.mul (continuous_mode0SeqFun (q + 1)))).smul
            continuous_const))).toLp
        (fun x ↦ l2ToH1Dual
          ((mode0SeqFun q x - dirichletEigenvalue 0 * mode0SeqFun (q + 1) x) •
            dirichletSineL2 0))
  have hseq : IsIterativeSequence 1 (Real.exp 1) (dirichletSineH01 0) seqU seqUx seqUxx :=
    { init_zero := fun x ↦ by simp [seqU, mode0SeqFun]
      init_zero_x := fun _ ↦ rfl
      step := fun q ↦
        singleMode0_isIterativeStep
          (continuous_mode0SeqFun q)
          (fun x ↦ (mode0IterStep_derivs (continuous_mode0SeqFun q) x).1)
          (fun x ↦ (mode0IterStep_derivs (continuous_mode0SeqFun q) x).2)
          ((continuous_mode0SeqFun q).sub (continuous_const.mul (continuous_mode0SeqFun (q + 1))))
          (fun x ↦ by ring)
          (by simp [mode0IterStep])
          (by simp [mode0IterStepDeriv]) }
  have hγ_eq : Real.exp 1 = (Real.exp (-1)) ^ (-(1 : ℝ)) := by
    rw [← Real.exp_mul]; norm_num
  have hnoise : NoiseCondition (Real.exp (-1)) (h01InclL (dirichletSineH01 0))
      (h01InclL (dirichletSineH01 0)) := by
    rw [noiseCondition_def, sub_self, norm_zero]
    exact (Real.exp_pos _).le
  refine ⟨1, 2, 1, Real.exp (-1), Real.exp 1, M, h01InclL (dirichletSineH01 0),
    dirichletSineH01 0, singleModeA1U 1 0 1, singleModeA1Ux 1 0 1, uε, uεx, uεxx,
    seqU, seqUx, seqUxx,
    by norm_num, Real.one_lt_exp_iff.mpr one_pos, by rw [Real.log_exp], by norm_num,
    ⟨one_pos, le_rfl⟩, ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩,
    by norm_num, hγ_eq, hM_pos, hCauchy, hCauchyH1Deriv',
    fun u' ux' h' ↦ unique_helmholtzCauchySol h' hCauchy,
    hM_bound, hnoise, hsol_eps,
    fun uε' uεx' uεxx' h' ↦ weakSolution_unique h' hsol_eps,
    hseq, fun seqU' seqUx' seqUxx' h' ↦ (iterativeSequence_unique h' hseq).1, ?_⟩
  rintro ⟨xbar, hxbar, η, _hη, hfor⟩
  set D : ℝ :=
    ‖restrictUpsilon hxbar.2 (h01ValCont (seqU 1)) - restrictUpsilon hxbar.2 (h01ValCont uε)‖
  have hD_pos : 0 < D := by
    refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun hD0 ↦ ?_)
    have heq_map : restrictUpsilon hxbar.2 (h01ValCont (seqU 1)) =
        restrictUpsilon hxbar.2 (h01ValCont uε) := sub_eq_zero.mp (norm_eq_zero.mp hD0)
    have ha_eq : ∀ x ∈ Set.Ioo (0 : ℝ) xbar, mode0SeqFun 1 x = aEps x := by
      intro x hx
      have hx' : x ∈ Set.Icc (0 : ℝ) xbar := Ioo_subset_Icc_self hx
      have hpt := congrArg (fun F : UpsilonSpace xbar ↦ ⟪F ⟨x, hx'⟩, dirichletSineL2 0⟫) heq_map
      simp only [restrictUpsilon_apply, h01ValCont_apply, seqU, uε, ContinuousMap.coe_mk,
        map_smul, h01ValL_dirichletSineH01, inner_smul_left, conj_trivial] at hpt
      have hnorm1 : ⟪dirichletSineL2 0, dirichletSineL2 0⟫ = 1 := by
        simpa using inner_dirichletSineL2 0 0
      simpa only [hnorm1, mul_one] using hpt
    set x0 : ℝ := min (xbar / 2) (1 / ν)
    have hx0_pos : 0 < x0 := lt_min (half_pos hxbar.1) (div_pos one_pos hν_pos)
    have hx0_lt : x0 < xbar := (min_le_left _ _).trans_lt (half_lt_self hxbar.1)
    have hx0_mem : x0 ∈ Set.Ioo (0 : ℝ) xbar := ⟨hx0_pos, hx0_lt⟩
    have hd1 : ∀ x ∈ Set.Ioo (0 : ℝ) xbar,
        mode0IterStepDeriv (mode0SeqFun 0) x = aEps' x := fun x hx ↦ by
      have hev : mode0SeqFun 1 =ᶠ[𝓝 x] aEps :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) ha_eq
      exact ((mode0IterStep_derivs (continuous_mode0SeqFun 0) x).1.congr_of_eventuallyEq
        hev.symm).unique (haEps_d1 x)
    have h_ev1 : mode0IterStepDeriv (mode0SeqFun 0) =ᶠ[𝓝 x0] aEps' :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx0_mem) hd1
    have hd2 : mode0SeqFun 0 x0 - dirichletEigenvalue 0 * mode0SeqFun 1 x0 = aEps'' x0 :=
      ((mode0IterStep_derivs (continuous_mode0SeqFun 0) x0).2.congr_of_eventuallyEq
        h_ev1.symm).unique (haEps_d2 x0)
    have haEps_one : aEps x0 = 1 := by
      have h0 : mode0SeqFun 0 x0 = 1 := rfl
      have h1 := haEps_ode x0
      have h2 := ha_eq x0 hx0_mem
      rw [h0, h2] at hd2
      linarith
    have hνx0_pos : 0 < ν * x0 := mul_pos hν_pos hx0_pos
    have hνx0_le : ν * x0 ≤ 1 := by
      calc
        ν * x0 ≤ ν * (1 / ν) := mul_le_mul_of_nonneg_left (min_le_right _ _) hν_pos.le
        _ = 1 := mul_one_div_cancel hν_pos.ne'
    have hcos_lt : Real.cos (ν * x0) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hνx0_pos.le, hνx0_le.trans (by linarith)⟩ hνx0_pos
    rw [Real.cos_zero] at hcos_lt
    exact hcos_lt.ne haEps_one
  set R : ℝ := (η ^ 1 / (1 - η)) *
    (‖restrictUpsilon hxbar.2 (h01GradCont (seqU 1)) -
        restrictUpsilon hxbar.2 (h01GradCont (seqU 0))‖ +
      1 * ‖restrictUpsilon hxbar.2 (h01ValCont (seqU 1)) -
        restrictUpsilon hxbar.2 (h01ValCont (seqU 0))‖)
  set σ : ℝ := max 1 (R / D + 1)
  have hσ1 : 1 ≤ σ := le_max_left 1 _
  have hineq := hfor σ hσ1 1 le_rfl
  rw [Real.log_exp, mul_one] at hineq
  have hσD : R + D ≤ σ * D := by
    have h1 : R / D + 1 ≤ σ := le_max_right 1 _
    have h2 : (R / D + 1) * D ≤ σ * D := mul_le_mul_of_nonneg_right h1 hD_pos.le
    have h3 : (R / D + 1) * D = R + D := by field_simp [hD_pos.ne']
    linarith
  have hG_nn : 0 ≤ ‖restrictUpsilon hxbar.2 (h01GradCont (seqU 1)) -
      restrictUpsilon hxbar.2 (h01GradCont uε)‖ := norm_nonneg _
  linarith

end Papers.arxiv_2206_11323
