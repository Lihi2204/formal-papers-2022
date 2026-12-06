module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lokendra Chouhan, Prabhat Kumar Upadhyay,
   Prabhat Kumar Sharma, Anas M. Salhab, "On Anomalous Diffusion of Devices in Molecular
   Communication Network", arXiv:2203.14808 (v1), https://arxiv.org/abs/2203.14808. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2203_14808.FirstHittingTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Cumulative Hitting Probability and Mass Bounds

Formalizes the cumulative hitting probability $F_h(t) = \int_0^t \overline{f_{T_h}(t_h; k)}\, dt_h$
(Section II of *On Anomalous Diffusion of Devices in Molecular Communication Network*,
`arXiv:2203.14808v1`), its monotonicity on $[0, \infty)$, its exact upper bound
$F_h(t) \le 1 / \alpha$ for all $\alpha > 0$ (yielding $F_h(t) \le 1$ for normal and
super-diffusion $\alpha \ge 1$), and an explicit sub-diffusive witness ($\alpha = 1/2$) where
the unnormalized integral $F_h(16)$ strictly exceeds $1$.

## Main declarations

- `Papers.arxiv_2203_14808.hittingProb`: cumulative hitting probability $F_h(t)$.
- `Papers.arxiv_2203_14808.hittingProb_zero`: $F_h(0) = 0$.
- `Papers.arxiv_2203_14808.hittingProb_nonneg`: non-negativity $0 \le F_h(t)$ for $t \ge 0$.
- `Papers.arxiv_2203_14808.intervalIntegrable_avgFHTDClosedForm`: interval integrability of
  `avgFHTDClosedForm` on $[0, t]$.
- `Papers.arxiv_2203_14808.hittingProb_eq_integral_avgFHTDIntegral`: equality of `hittingProb`
  with the integral of `avgFHTDIntegral` (Eq. (3)).
- `Papers.arxiv_2203_14808.monotoneOn_hittingProb`: monotonicity of $F_h(t)$ on $[0, \infty)$.
- `Papers.arxiv_2203_14808.hittingProb_le_inv_alpha`: total mass bound $F_h(t) \le 1 / \alpha$.
- `Papers.arxiv_2203_14808.hittingProb_le_one_of_one_le`: probability bound $F_h(t) \le 1$ for
  $\alpha \ge 1$.
- `Papers.arxiv_2203_14808.one_lt_hittingProb_subdiffusion_witness`: counterexample witness
  $1 < F_h(16)$ for sub-diffusion ($\alpha = 1/2$).
- `Papers.arxiv_2203_14808.tendsto_hittingProb_atTop`: asymptotic mass
  $\lim_{t \to \infty} F_h(t) = 1 / \alpha$.
- `Papers.arxiv_2203_14808.tendsto_scaledHittingProb_atTop`: normalized asymptotic mass
  $\lim_{t \to \infty} \alpha F_h(t) = 1$.
- `Papers.arxiv_2203_14808.integral_Ioi_avgFHTDClosedForm` and
  `Papers.arxiv_2203_14808.integral_Ioi_tail_avgFHTDClosedForm`: improper integral $1 / \alpha$
  and tail integral $1 / \alpha - F_h(T)$ over $(T, \infty)$.

## Source correspondence

- Section II (`hittingProb`, `hittingProb_zero`, `hittingProb_nonneg`,
  `intervalIntegrable_avgFHTDClosedForm`, `hittingProb_eq_integral_avgFHTDIntegral`,
  `monotoneOn_hittingProb`, `hittingProb_le_inv_alpha`, `hittingProb_le_one_of_one_le`,
  `tendsto_hittingProb_atTop`, `tendsto_scaledHittingProb_atTop`,
  `integral_Ioi_avgFHTDClosedForm`, `integral_Ioi_tail_avgFHTDClosedForm`).
- Section III, Eqs. (5)–(6) (`one_lt_hittingProb_subdiffusion_witness`).

## Formalization notes

- For both sub-diffusion ($0 < \alpha < 1$) and super-diffusion ($\alpha > 1$), the unnormalized
  static FHTD in Eq. (1) integrates to $1 / \alpha \ne 1$ (`integral_Ioi_staticFHTD`), so
  $F_h(t) \to 1 / \alpha$ (`tendsto_hittingProb_atTop`) rather than $1$. For $0 < \alpha < 1$,
  $F_h(t)$ can exceed $1$ (`1 < F_h(16)` at $\alpha = 1/2$,
  `one_lt_hittingProb_subdiffusion_witness`); for $\alpha > 1$, $F_h(\infty) = 1 / \alpha < 1$.
  Normalizing by $\alpha$ gives $\lim_{t \to \infty} \alpha F_h(t) = 1$ for all $\alpha > 0$
  (`tendsto_scaledHittingProb_atTop`).
-/

namespace Papers.arxiv_2203_14808

open MeasureTheory Real Set Filter Topology

public section

/-! ### Cumulative hitting probability $F_h(t)$ and integrability -/

/-- Cumulative hitting probability $F_h(t) = \int_0^t \overline{f_{T_h}(t_h; k)}\, dt_h$ of an
information molecule at the receiver by time $t$ (Section II). -/
@[expose] noncomputable def hittingProb (D_mr D_tr T_s α r₀ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ t_h in (0 : ℝ)..t, avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k

/-- Definitional unfolding of `hittingProb`. -/
lemma hittingProb_def (D_mr D_tr T_s α r₀ : ℝ) (k : ℕ) (t : ℝ) :
    hittingProb D_mr D_tr T_s α r₀ k t =
      ∫ t_h in (0 : ℝ)..t, avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k := rfl

/-- At $t = 0$, the cumulative hitting probability vanishes: $F_h(0) = 0$. -/
@[simp]
theorem hittingProb_zero (D_mr D_tr T_s α r₀ : ℝ) (k : ℕ) :
    hittingProb D_mr D_tr T_s α r₀ k 0 = 0 := by
  rw [hittingProb_def, intervalIntegral.integral_same]

/-- The cumulative hitting probability $F_h(t)$ is non-negative for all $t \ge 0$ when
$D_{m,r} \ge 0$, $D_{t,r} \ge 0$, $T_s \ge 0$, and $r_0 \ge 0$. -/
theorem hittingProb_nonneg {D_mr D_tr T_s α r₀ t : ℝ} {k : ℕ}
    (hDmr : 0 ≤ D_mr) (hDtr : 0 ≤ D_tr) (hTs : 0 ≤ T_s) (hr₀ : 0 ≤ r₀) (ht : 0 ≤ t) :
    0 ≤ hittingProb D_mr D_tr T_s α r₀ k t := by
  rw [hittingProb_def]
  refine intervalIntegral.integral_nonneg ht fun t_h ht_h ↦ ?_
  rcases eq_or_lt_of_le ht_h.1 with rfl | ht_pos
  · simp [avgFHTDClosedForm_def]
  · exact avgFHTDClosedForm_nonneg hDmr hDtr hTs ht_pos hr₀

/-- On any interval $[0, t]$ with $t \ge 0$, the closed-form averaged FHTD is interval-integrable
whenever $D_{m,r} \ge 0$, $D_{t,r} > 0$, $T_s > 0$, $\alpha > 0$, $r_0 \ge 0$, and $k \ge 1$. -/
theorem intervalIntegrable_avgFHTDClosedForm {D_mr D_tr T_s α r₀ t : ℝ} {k : ℕ}
    (hDmr : 0 ≤ D_mr) (hDtr : 0 < D_tr) (hTs : 0 < T_s) (hα : 0 < α)
    (hr₀ : 0 ≤ r₀) (hk : 1 ≤ k) (ht : 0 ≤ t) :
    IntervalIntegrable (fun t_h : ℝ ↦ avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k) volume 0 t := by
  let b : ℝ := scaledDeviceVar D_tr T_s α k
  have hb : 0 < b := scaledDeviceVar_pos hDtr hTs hk
  let C₁ : ℝ := Real.sqrt (D_mr * b) / (Real.pi * b)
  let C₂ : ℝ := r₀ * D_mr * Real.sqrt (1 / (4 * Real.pi * b ^ 3))
  have hdom : IntervalIntegrable
      (fun t_h : ℝ ↦ C₁ * t_h ^ (α / 2 - 1) + C₂ * t_h ^ (α - 1)) volume 0 t :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α / 2 - 1)).const_mul C₁).add
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).const_mul C₂)
  refine hdom.mono_fun' ?_ ?_
  · have hcont : ContinuousOn
        (fun t_h : ℝ ↦ avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k) (Ioi 0) := by
      intro t_h ht_h
      have ht_pos : 0 < t_h := mem_Ioi.mp ht_h
      have ht0 : t_h ≠ 0 := ht_pos.ne'
      have ha_nn : 0 ≤ scaledMolVar D_mr α t_h := scaledMolVar_nonneg hDmr ht_pos.le
      have hab_pos : 0 < scaledMolVar D_mr α t_h + b := add_pos_of_nonneg_of_pos ha_nn hb
      have hden_ne : t_h * Real.pi * (scaledMolVar D_mr α t_h + b) ≠ 0 := by positivity
      have ha_cont : ContinuousAt (fun s : ℝ ↦ scaledMolVar D_mr α s) t_h := by
        dsimp only [scaledMolVar]
        exact continuousAt_const.mul (Real.continuousAt_rpow_const t_h α (Or.inl ht0))
      have h1_cont : ContinuousAt (fun s : ℝ ↦
          Real.sqrt (scaledMolVar D_mr α s * b) * Real.exp (-r₀ ^ 2 / (4 * b)) /
            (s * Real.pi * (scaledMolVar D_mr α s + b))) t_h :=
        (((ha_cont.mul continuousAt_const).sqrt).mul continuousAt_const).div
          ((continuousAt_id.mul continuousAt_const).mul (ha_cont.add continuousAt_const)) hden_ne
      have h2_cont : ContinuousAt (fun s : ℝ ↦
          r₀ * scaledMolVar D_mr α s / s *
            Real.sqrt (1 / (4 * Real.pi * (scaledMolVar D_mr α s + b) ^ 3)) *
            Real.exp (-r₀ ^ 2 / (4 * (scaledMolVar D_mr α s + b))) *
            TauCeti.Real.erf (r₀ / 2 * Real.sqrt (scaledMolVar D_mr α s /
              (b * (scaledMolVar D_mr α s + b))))) t_h := by
        have hpart1 : ContinuousAt (fun s : ℝ ↦ r₀ * scaledMolVar D_mr α s / s) t_h :=
          (continuousAt_const.mul ha_cont).div continuousAt_id ht0
        have hden2 : 4 * Real.pi * (scaledMolVar D_mr α t_h + b) ^ 3 ≠ 0 :=
          (mul_pos (by positivity) (pow_pos hab_pos 3)).ne'
        have hpart2 : ContinuousAt (fun s : ℝ ↦
            Real.sqrt (1 / (4 * Real.pi * (scaledMolVar D_mr α s + b) ^ 3))) t_h :=
          (continuousAt_const.div
            (((ha_cont.add continuousAt_const).pow 3).const_mul (4 * Real.pi))
            hden2).sqrt
        have hden3 : 4 * (scaledMolVar D_mr α t_h + b) ≠ 0 :=
          (mul_pos (by norm_num) hab_pos).ne'
        have hpart3 : ContinuousAt (fun s : ℝ ↦
            Real.exp (-r₀ ^ 2 / (4 * (scaledMolVar D_mr α s + b)))) t_h :=
          (Real.continuous_exp.continuousAt).comp
            (continuousAt_const.div ((ha_cont.add continuousAt_const).const_mul 4) hden3)
        have hden4 : b * (scaledMolVar D_mr α t_h + b) ≠ 0 :=
          (mul_pos hb hab_pos).ne'
        have hpart4 : ContinuousAt (fun s : ℝ ↦
            TauCeti.Real.erf (r₀ / 2 * Real.sqrt (scaledMolVar D_mr α s /
              (b * (scaledMolVar D_mr α s + b))))) t_h :=
          TauCeti.Real.continuous_erf.continuousAt.comp
            (continuousAt_const.mul ((ha_cont.div
              ((ha_cont.add continuousAt_const).const_mul b) hden4).sqrt))
        exact ((hpart1.mul hpart2).mul hpart3).mul hpart4
      exact (h1_cont.add h2_cont).continuousWithinAt
    rw [Set.uIoc_of_le ht]
    exact (hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  · rw [Set.uIoc_of_le ht]
    change ∀ᵐ t_h ∂volume.restrict (Ioc 0 t),
      ‖avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k‖ ≤
        C₁ * t_h ^ (α / 2 - 1) + C₂ * t_h ^ (α - 1)
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun t_h ht_h ↦ ?_
    have ht_pos : 0 < t_h := ht_h.1
    have hnn : 0 ≤ avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k :=
      avgFHTDClosedForm_nonneg hDmr hDtr.le hTs.le ht_pos hr₀
    rw [Real.norm_of_nonneg hnn, avgFHTDClosedForm_def]
    dsimp only
    change Real.sqrt (scaledMolVar D_mr α t_h * b) * Real.exp (-r₀ ^ 2 / (4 * b)) /
        (t_h * Real.pi * (scaledMolVar D_mr α t_h + b)) +
      r₀ * scaledMolVar D_mr α t_h / t_h *
        Real.sqrt (1 / (4 * Real.pi * (scaledMolVar D_mr α t_h + b) ^ 3)) *
        Real.exp (-r₀ ^ 2 / (4 * (scaledMolVar D_mr α t_h + b))) *
        TauCeti.Real.erf (r₀ / 2 * Real.sqrt (scaledMolVar D_mr α t_h /
          (b * (scaledMolVar D_mr α t_h + b)))) ≤
      C₁ * t_h ^ (α / 2 - 1) + C₂ * t_h ^ (α - 1)
    have ha_nn : 0 ≤ scaledMolVar D_mr α t_h := scaledMolVar_nonneg hDmr ht_pos.le
    have hab_ge : b ≤ scaledMolVar D_mr α t_h + b := le_add_of_nonneg_left ha_nn
    have hterm1_le : Real.sqrt (scaledMolVar D_mr α t_h * b) * Real.exp (-r₀ ^ 2 / (4 * b)) /
        (t_h * Real.pi * (scaledMolVar D_mr α t_h + b)) ≤ C₁ * t_h ^ (α / 2 - 1) := by
      have hexp_le : Real.exp (-r₀ ^ 2 / (4 * b)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg r₀)) (by positivity))
      have hsqrt_eq : Real.sqrt (scaledMolVar D_mr α t_h * b) =
          Real.sqrt (D_mr * b) * t_h ^ (α / 2) := by
        have harg : scaledMolVar D_mr α t_h * b = (D_mr * b) * (t_h ^ (α / 2)) ^ 2 := by
          dsimp only [scaledMolVar]
          rw [← Real.rpow_natCast (t_h ^ (α / 2)) 2, ← Real.rpow_mul ht_pos.le,
            show α / 2 * (2 : ℕ) = α by push_cast; ring]
          ring
        rw [harg, Real.sqrt_mul (mul_nonneg hDmr hb.le),
          Real.sqrt_sq (Real.rpow_nonneg ht_pos.le _)]
      have hnum_le : Real.sqrt (scaledMolVar D_mr α t_h * b) * Real.exp (-r₀ ^ 2 / (4 * b)) ≤
          Real.sqrt (D_mr * b) * t_h ^ (α / 2) := by
        rw [hsqrt_eq]
        exact mul_le_of_le_one_right (by positivity) hexp_le
      have hden_ge : t_h * Real.pi * b ≤ t_h * Real.pi * (scaledMolVar D_mr α t_h + b) :=
        mul_le_mul_of_nonneg_left hab_ge (by positivity)
      calc Real.sqrt (scaledMolVar D_mr α t_h * b) * Real.exp (-r₀ ^ 2 / (4 * b)) /
            (t_h * Real.pi * (scaledMolVar D_mr α t_h + b))
          ≤ (Real.sqrt (D_mr * b) * t_h ^ (α / 2)) / (t_h * Real.pi * b) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = C₁ * t_h ^ (α / 2 - 1) := by
            dsimp only [C₁]
            rw [Real.rpow_sub ht_pos, Real.rpow_one]
            ring
    have hterm2_le : r₀ * scaledMolVar D_mr α t_h / t_h *
        Real.sqrt (1 / (4 * Real.pi * (scaledMolVar D_mr α t_h + b) ^ 3)) *
        Real.exp (-r₀ ^ 2 / (4 * (scaledMolVar D_mr α t_h + b))) *
        TauCeti.Real.erf (r₀ / 2 * Real.sqrt (scaledMolVar D_mr α t_h /
          (b * (scaledMolVar D_mr α t_h + b)))) ≤ C₂ * t_h ^ (α - 1) := by
      have hexp_le : Real.exp (-r₀ ^ 2 / (4 * (scaledMolVar D_mr α t_h + b))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg r₀)) (by positivity))
      have herf_le : TauCeti.Real.erf (r₀ / 2 * Real.sqrt (scaledMolVar D_mr α t_h /
          (b * (scaledMolVar D_mr α t_h + b)))) ≤ 1 :=
        TauCeti.Real.erf_le_one _
      have hsqrt_le : Real.sqrt (1 / (4 * Real.pi * (scaledMolVar D_mr α t_h + b) ^ 3)) ≤
          Real.sqrt (1 / (4 * Real.pi * b ^ 3)) := by
        refine Real.sqrt_le_sqrt (one_div_le_one_div_of_le (by positivity) ?_)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hab_ge 3) (by positivity)
      calc r₀ * scaledMolVar D_mr α t_h / t_h *
            Real.sqrt (1 / (4 * Real.pi * (scaledMolVar D_mr α t_h + b) ^ 3)) *
            Real.exp (-r₀ ^ 2 / (4 * (scaledMolVar D_mr α t_h + b))) *
            TauCeti.Real.erf (r₀ / 2 * Real.sqrt (scaledMolVar D_mr α t_h /
              (b * (scaledMolVar D_mr α t_h + b))))
          ≤ r₀ * scaledMolVar D_mr α t_h / t_h *
              Real.sqrt (1 / (4 * Real.pi * (scaledMolVar D_mr α t_h + b) ^ 3)) * 1 * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity))
              herf_le (TauCeti.Real.erf_nonneg (by positivity)) (by positivity)
        _ = r₀ * scaledMolVar D_mr α t_h / t_h *
              Real.sqrt (1 / (4 * Real.pi * (scaledMolVar D_mr α t_h + b) ^ 3)) := by ring
        _ ≤ r₀ * scaledMolVar D_mr α t_h / t_h * Real.sqrt (1 / (4 * Real.pi * b ^ 3)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = C₂ * t_h ^ (α - 1) := by
            dsimp only [C₂, scaledMolVar]
            rw [Real.rpow_sub ht_pos, Real.rpow_one]
            ring
    exact add_le_add hterm1_le hterm2_le

/-- For positive parameters $D_{m,r} > 0$, $D_{t,r} > 0$, $T_s > 0$, $\alpha > 0$, $r_0 \ge 0$,
$k \ge 1$, and $t \ge 0$, `hittingProb` equals the interval integral of the defining integral
`avgFHTDIntegral` (Eq. (3)). -/
theorem hittingProb_eq_integral_avgFHTDIntegral {D_mr D_tr T_s α r₀ t : ℝ} {k : ℕ}
    (hDmr : 0 < D_mr) (hDtr : 0 < D_tr) (hTs : 0 < T_s) (hk : 1 ≤ k) (ht : 0 ≤ t) :
    hittingProb D_mr D_tr T_s α r₀ k t =
      ∫ t_h in (0 : ℝ)..t, avgFHTDIntegral D_mr D_tr T_s α r₀ t_h k := by
  rw [hittingProb_def, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t_h ht_h ↦ ?_
  exact (avgFHTDIntegral_eq_closedForm hDmr hDtr hTs ht_h.1 hk).symm

/-- The cumulative hitting probability $F_h(t)$ is monotonically non-decreasing with time $t \ge 0$
(Section II). -/
theorem monotoneOn_hittingProb {D_mr D_tr T_s α r₀ : ℝ} {k : ℕ}
    (hDmr : 0 ≤ D_mr) (hDtr : 0 < D_tr) (hTs : 0 < T_s) (hα : 0 < α)
    (hr₀ : 0 ≤ r₀) (hk : 1 ≤ k) :
    MonotoneOn (hittingProb D_mr D_tr T_s α r₀ k) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rw [hittingProb_def, hittingProb_def]
  have hint := intervalIntegrable_avgFHTDClosedForm hDmr hDtr hTs hα hr₀ hk (mem_Ici.mp ht₂)
  have ht₁_mem : t₁ ∈ Set.uIcc 0 t₂ := Set.mem_uIcc.mpr (Or.inl ⟨mem_Ici.mp ht₁, hle⟩)
  have hint1 : IntervalIntegrable
      (fun t_h : ℝ ↦ avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k) volume 0 t₁ :=
    hint.mono_set (Set.uIcc_subset_uIcc_left ht₁_mem)
  have hint2 : IntervalIntegrable
      (fun t_h : ℝ ↦ avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k) volume t₁ t₂ :=
    hint.mono_set (Set.uIcc_subset_uIcc_right ht₁_mem)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hnonneg : 0 ≤ ∫ t_h in t₁..t₂, avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k := by
    refine intervalIntegral.integral_nonneg hle fun t_h ht_h ↦ ?_
    rcases eq_or_lt_of_le ((mem_Ici.mp ht₁).trans ht_h.1) with rfl | ht_pos
    · simp [avgFHTDClosedForm_def]
    · exact avgFHTDClosedForm_nonneg hDmr hDtr.le hTs.le ht_pos hr₀
  linarith

private lemma hittingProb_outer_spec {D_mr D_tr T_s α r₀ t : ℝ} {k : ℕ}
    (hDmr : 0 < D_mr) (hDtr : 0 < D_tr) (hTs : 0 < T_s) (hα : 0 < α)
    (hr₀ : 0 ≤ r₀) (hk : 1 ≤ k) (ht : 0 ≤ t) :
    let σ_k : ℝ := Real.sqrt (2 * (k : ℝ) * T_s ^ α * D_tr)
    let F_t : ℝ → ℝ := fun r_k ↦
      (∫ t_h in Ioc (0 : ℝ) t, staticFHTD D_mr α r_k t_h) * distancePDF r₀ σ_k r_k
    hittingProb D_mr D_tr T_s α r₀ k t = ∫ r_k in Ioi (0 : ℝ), F_t r_k ∧
      Integrable F_t (volume.restrict (Ioi 0)) ∧
      (∀ r_k ∈ Ioi (0 : ℝ), 0 ≤ F_t r_k ∧ F_t r_k ≤ (1 / α) * distancePDF r₀ σ_k r_k) := by
  let σ_k : ℝ := Real.sqrt (2 * (k : ℝ) * T_s ^ α * D_tr)
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  have hσ_pos : 0 < σ_k := Real.sqrt_pos.mpr (by positivity)
  let μ₁ : Measure ℝ := volume.restrict (Ioc 0 t)
  let μ₂ : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℝ × ℝ → ℝ := fun p ↦ staticFHTD D_mr α p.2 p.1 * distancePDF r₀ σ_k p.2
  have hK_nn : ∀ p : ℝ × ℝ, 0 < p.2 → 0 ≤ K p := fun p hp2 ↦
    mul_nonneg (staticFHTD_nonneg hp2.le) (distancePDF_nonneg r₀ σ_k p.2)
  have hK_meas : Measurable K := by
    have hrpow1 : Measurable (fun x : ℝ ↦ x ^ (α + 2)) :=
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ (α + 2)).measurable
    have hrpow2 : Measurable (fun x : ℝ ↦ x ^ α) :=
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ α).measurable
    have hs : Measurable (fun p : ℝ × ℝ ↦ staticFHTD D_mr α p.2 p.1) := by
      simp only [staticFHTD_def]
      refine ((measurable_snd.div
        (((measurable_const.mul (hrpow1.comp measurable_fst)).sqrt))).mul
        (((measurable_snd.pow_const 2).neg.div
          (measurable_const.mul (hrpow2.comp measurable_fst))).exp))
    have hd : Measurable (fun p : ℝ × ℝ ↦ distancePDF r₀ σ_k p.2) := by
      simp only [distancePDF_def]
      refine (measurable_const.mul (Finset.measurable_sum _ fun l _ ↦ ?_))
      exact ((((measurable_snd.pow_const 2).neg.div measurable_const).add
        (measurable_const.mul ((measurable_const.mul measurable_snd).div measurable_const))).exp)
    exact hs.mul hd
  have hclosed_eq : ∀ t_h ∈ Ioc (0 : ℝ) t,
      ENNReal.ofReal (avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k) =
        ∫⁻ r_k, ENNReal.ofReal (K (t_h, r_k)) ∂μ₂ := by
    intro t_h ht_h
    have ht_pos : 0 < t_h := ht_h.1
    rw [← avgFHTDIntegral_eq_closedForm hDmr hDtr hTs ht_pos hk, avgFHTDIntegral_def]
    let a : ℝ := scaledMolVar D_mr α t_h
    let b : ℝ := scaledDeviceVar D_tr T_s α k
    have ha : 0 < a := scaledMolVar_pos hDmr ht_pos
    have hb : 0 < b := scaledDeviceVar_pos hDtr hTs hk
    let μ : ℝ := (a + b) / (4 * a * b)
    let v : ℝ := r₀ / (4 * b)
    have hμ : 0 < μ := by dsimp only [μ]; positivity
    let C : ℝ := Real.exp (-r₀ ^ 2 / (4 * b)) / (4 * Real.pi * t_h * Real.sqrt (a * b))
    have hσ_sq : σ_k ^ 2 = 2 * b := by
      dsimp only [σ_k, b, scaledDeviceVar]
      rw [Real.sq_sqrt (by positivity)]
      ring
    have ht_rpow : D_mr * t_h ^ (α + 2) = a * t_h ^ 2 := by
      dsimp only [a, scaledMolVar]
      rw [Real.rpow_add ht_pos, Real.rpow_two]
      ring
    have hsqrt_prod : Real.sqrt (4 * Real.pi * D_mr * t_h ^ (α + 2)) *
        Real.sqrt (2 * Real.pi * σ_k ^ 2) = 4 * Real.pi * t_h * Real.sqrt (a * b) := by
      have h1 : 4 * Real.pi * D_mr * t_h ^ (α + 2) = (2 * t_h * Real.sqrt (Real.pi * a)) ^ 2 := by
        rw [mul_assoc (4 * Real.pi), ht_rpow, mul_pow, mul_pow,
          Real.sq_sqrt (mul_nonneg Real.pi_pos.le ha.le)]
        ring
      have h2 : 2 * Real.pi * σ_k ^ 2 = (2 * Real.sqrt (Real.pi * b)) ^ 2 := by
        rw [hσ_sq, mul_pow, Real.sq_sqrt (mul_nonneg Real.pi_pos.le hb.le)]
        ring
      rw [h1, h2, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity),
        Real.sqrt_mul Real.pi_pos.le a, Real.sqrt_mul Real.pi_pos.le b,
        Real.sqrt_mul ha.le b]
      have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_pos.le
      calc 2 * t_h * (Real.sqrt Real.pi * Real.sqrt a) * (2 * (Real.sqrt Real.pi * Real.sqrt b))
          = 4 * (Real.sqrt Real.pi * Real.sqrt Real.pi) * t_h * (Real.sqrt a * Real.sqrt b) := by
              ring
        _ = 4 * Real.pi * t_h * (Real.sqrt a * Real.sqrt b) := by rw [hpi_sq]
    have hfun : (fun r_k : ℝ ↦ staticFHTD D_mr α r_k t_h * distancePDF r₀ σ_k r_k) =
        (fun r_k : ℝ ↦ C * (r_k * Real.exp (-μ * r_k ^ 2 - 2 * v * r_k) +
          r_k * Real.exp (-μ * r_k ^ 2 - 2 * (-v) * r_k))) := by
      ext r_k
      have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
      have hpref : (r_k / Real.sqrt (4 * Real.pi * D_mr * t_h ^ (α + 2))) *
          (1 / Real.sqrt (2 * Real.pi * σ_k ^ 2) * Real.exp (-r₀ ^ 2 / (2 * σ_k ^ 2))) =
          C * r_k := by
        dsimp only [C]
        have hdiv_r0 : -r₀ ^ 2 / (2 * σ_k ^ 2) = -r₀ ^ 2 / (4 * b) := by
          rw [hσ_sq]; ring
        rw [hdiv_r0, ← hsqrt_prod]
        ring
      have hexp1 : Real.exp (-r_k ^ 2 / (4 * D_mr * t_h ^ α)) *
          Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) + (-1 : ℝ) ^ (1 : ℕ) * (r₀ * r_k / σ_k ^ 2)) =
          Real.exp (-μ * r_k ^ 2 - 2 * v * r_k) := by
        rw [← Real.exp_add]
        congr 1
        have ha_eq : D_mr * t_h ^ α = a := rfl
        rw [mul_assoc 4 D_mr, ha_eq, hσ_sq]
        dsimp only [μ, v]
        field_simp [ha.ne', hb.ne']
        ring
      have hexp2 : Real.exp (-r_k ^ 2 / (4 * D_mr * t_h ^ α)) *
          Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) + (-1 : ℝ) ^ (2 : ℕ) * (r₀ * r_k / σ_k ^ 2)) =
          Real.exp (-μ * r_k ^ 2 - 2 * (-v) * r_k) := by
        rw [← Real.exp_add]
        congr 1
        have ha_eq : D_mr * t_h ^ α = a := rfl
        rw [mul_assoc 4 D_mr, ha_eq, hσ_sq]
        dsimp only [μ, v]
        field_simp [ha.ne', hb.ne']
        ring
      rw [staticFHTD_def, distancePDF_def, hIcc, Finset.sum_pair (by decide)]
      have hfactor :
          r_k / Real.sqrt (4 * Real.pi * D_mr * t_h ^ (α + 2)) *
            Real.exp (-r_k ^ 2 / (4 * D_mr * t_h ^ α)) *
            (1 / Real.sqrt (2 * Real.pi * σ_k ^ 2) * Real.exp (-r₀ ^ 2 / (2 * σ_k ^ 2)) *
              (Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) + (-1 : ℝ) ^ (1 : ℕ) * (r₀ * r_k / σ_k ^ 2)) +
                Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) +
                  (-1 : ℝ) ^ (2 : ℕ) * (r₀ * r_k / σ_k ^ 2)))) =
          (r_k / Real.sqrt (4 * Real.pi * D_mr * t_h ^ (α + 2)) *
              (1 / Real.sqrt (2 * Real.pi * σ_k ^ 2) * Real.exp (-r₀ ^ 2 / (2 * σ_k ^ 2)))) *
            (Real.exp (-r_k ^ 2 / (4 * D_mr * t_h ^ α)) *
                Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) + (-1 : ℝ) ^ (1 : ℕ) * (r₀ * r_k / σ_k ^ 2)) +
              Real.exp (-r_k ^ 2 / (4 * D_mr * t_h ^ α)) *
                Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) +
                  (-1 : ℝ) ^ (2 : ℕ) * (r₀ * r_k / σ_k ^ 2))) := by
        ring
      rw [hfactor, hpref, hexp1, hexp2]
      ring
    have hleft_int : Integrable (fun r_k : ℝ ↦ K (t_h, r_k)) μ₂ := by
      change Integrable (fun r_k : ℝ ↦ staticFHTD D_mr α r_k t_h * distancePDF r₀ σ_k r_k) μ₂
      rw [hfun]
      exact ((integrableOn_Ioi_mul_exp_neg_sq_sub hμ v).add
        (integrableOn_Ioi_mul_exp_neg_sq_sub hμ (-v))).const_mul C
    have hleft_nn : 0 ≤ᵐ[μ₂] fun r_k : ℝ ↦ K (t_h, r_k) := by
      change ∀ᵐ r_k : ℝ ∂volume.restrict (Ioi 0), 0 ≤ K (t_h, r_k)
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Filter.Eventually.of_forall fun r_k hr_k ↦ hK_nn (t_h, r_k) (mem_Ioi.mp hr_k)
    change ENNReal.ofReal (∫ r_k in Ioi (0 : ℝ),
        staticFHTD D_mr α r_k t_h * distancePDF r₀ σ_k r_k) = _
    rw [show (fun r_k : ℝ ↦ staticFHTD D_mr α r_k t_h * distancePDF r₀ σ_k r_k) =
        (fun r_k : ℝ ↦ K (t_h, r_k)) from rfl]
    exact ofReal_integral_eq_lintegral_ofReal hleft_int hleft_nn
  have hitg : Integrable (fun t_h : ℝ ↦ avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k) μ₁ :=
    (intervalIntegrable_avgFHTDClosedForm hDmr.le hDtr hTs hα hr₀ hk ht).1
  have hitg_nn : 0 ≤ᵐ[μ₁] fun t_h : ℝ ↦ avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k := by
    change ∀ᵐ t_h : ℝ ∂volume.restrict (Ioc 0 t),
      0 ≤ avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Filter.Eventually.of_forall fun t_h ht_h ↦
      avgFHTDClosedForm_nonneg hDmr.le hDtr.le hTs.le ht_h.1 hr₀
  let F_t : ℝ → ℝ := fun r_k ↦
    (∫ t_h in Ioc (0 : ℝ) t, staticFHTD D_mr α r_k t_h) * distancePDF r₀ σ_k r_k
  have hinner_eq : ∀ r_k ∈ Ioi (0 : ℝ),
      ∫⁻ t_h, ENNReal.ofReal (K (t_h, r_k)) ∂μ₁ = ENNReal.ofReal (F_t r_k) := by
    intro r_k hr_k
    have hr_pos : 0 < r_k := mem_Ioi.mp hr_k
    have hsub : μ₁ ≤ μ₂ := Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl
    have hK_int1 : Integrable (fun t_h : ℝ ↦ K (t_h, r_k)) μ₁ :=
      ((integrableOn_Ioi_staticFHTD hDmr hα hr_pos).mul_const
        (distancePDF r₀ σ_k r_k)).mono_measure hsub
    have hK_ae1 : 0 ≤ᵐ[μ₁] fun t_h : ℝ ↦ K (t_h, r_k) :=
      Filter.Eventually.of_forall fun t_h ↦ hK_nn (t_h, r_k) hr_pos
    rw [← ofReal_integral_eq_lintegral_ofReal hK_int1 hK_ae1]
    dsimp only [F_t]
    rw [show (fun t_h : ℝ ↦ K (t_h, r_k)) =
        (fun t_h : ℝ ↦ staticFHTD D_mr α r_k t_h * distancePDF r₀ σ_k r_k) from rfl,
      integral_mul_const]
  have hFt_nn : ∀ r_k ∈ Ioi (0 : ℝ), 0 ≤ F_t r_k := by
    intro r_k hr_k
    have hr_pos : 0 < r_k := mem_Ioi.mp hr_k
    refine mul_nonneg (integral_nonneg_of_ae ?_) (distancePDF_nonneg r₀ σ_k r_k)
    exact Filter.Eventually.of_forall fun t_h ↦ staticFHTD_nonneg hr_pos.le
  have hFt_le : ∀ r_k ∈ Ioi (0 : ℝ), F_t r_k ≤ (1 / α) * distancePDF r₀ σ_k r_k := by
    intro r_k hr_k
    have hr_pos : 0 < r_k := mem_Ioi.mp hr_k
    have hstatic_int2 : Integrable (fun t_h : ℝ ↦ staticFHTD D_mr α r_k t_h) μ₂ :=
      integrableOn_Ioi_staticFHTD hDmr hα hr_pos
    have hle : ∫ t_h in Ioc (0 : ℝ) t, staticFHTD D_mr α r_k t_h ≤
        ∫ t_h in Ioi (0 : ℝ), staticFHTD D_mr α r_k t_h :=
      setIntegral_mono_set hstatic_int2
        (Filter.Eventually.of_forall fun t_h ↦ staticFHTD_nonneg hr_pos.le)
        (Filter.Eventually.of_forall fun _ h ↦ h.1)
    rw [integral_Ioi_staticFHTD hDmr hα hr_pos] at hle
    exact mul_le_mul_of_nonneg_right hle (distancePDF_nonneg r₀ σ_k r_k)
  have hFt_meas : AEStronglyMeasurable F_t μ₂ := by
    have hm : Measurable (fun r_k : ℝ ↦ (∫⁻ t_h, ENNReal.ofReal (K (t_h, r_k)) ∂μ₁).toReal) :=
      ((Measurable.ennreal_ofReal hK_meas).lintegral_prod_left).ennreal_toReal
    refine hm.aestronglyMeasurable.congr ?_
    change ∀ᵐ r_k : ℝ ∂volume.restrict (Ioi 0),
      (∫⁻ t_h, ENNReal.ofReal (K (t_h, r_k)) ∂μ₁).toReal = F_t r_k
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun r_k hr_k ↦ by
      rw [hinner_eq r_k hr_k, ENNReal.toReal_ofReal (hFt_nn r_k hr_k)]
  have hFt_int : Integrable F_t μ₂ := by
    have hdom : Integrable (fun r_k : ℝ ↦ (1 / α) * distancePDF r₀ σ_k r_k) μ₂ :=
      (integrableOn_Ioi_distancePDF r₀ hσ_pos).const_mul (1 / α)
    refine hdom.mono' hFt_meas ?_
    change ∀ᵐ r_k : ℝ ∂volume.restrict (Ioi 0), ‖F_t r_k‖ ≤ (1 / α) * distancePDF r₀ σ_k r_k
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun r_k hr_k ↦ by
      rw [Real.norm_of_nonneg (hFt_nn r_k hr_k)]
      exact hFt_le r_k hr_k
  have hFt_ae : 0 ≤ᵐ[μ₂] F_t := by
    change ∀ᵐ r_k : ℝ ∂volume.restrict (Ioi 0), 0 ≤ F_t r_k
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall hFt_nn
  have hlhs : ENNReal.ofReal (hittingProb D_mr D_tr T_s α r₀ k t) =
      ENNReal.ofReal (∫ r_k in Ioi (0 : ℝ), F_t r_k) := by
    rw [hittingProb_def, intervalIntegral.integral_of_le ht]
    change ENNReal.ofReal (∫ t_h, avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k ∂μ₁) = _
    rw [ofReal_integral_eq_lintegral_ofReal hitg hitg_nn]
    have hswap : ∫⁻ t_h, ENNReal.ofReal (avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k) ∂μ₁ =
        ∫⁻ r_k, ∫⁻ t_h, ENNReal.ofReal (K (t_h, r_k)) ∂μ₁ ∂μ₂ := by
      calc ∫⁻ t_h, ENNReal.ofReal (avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k) ∂μ₁
          = ∫⁻ t_h, ∫⁻ r_k, ENNReal.ofReal (K (t_h, r_k)) ∂μ₂ ∂μ₁ := by
              refine lintegral_congr_ae ?_
              change ∀ᵐ t_h : ℝ ∂volume.restrict (Ioc 0 t),
                ENNReal.ofReal (avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k) =
                  ∫⁻ r_k, ENNReal.ofReal (K (t_h, r_k)) ∂μ₂
              rw [ae_restrict_iff' measurableSet_Ioc]
              exact Filter.Eventually.of_forall hclosed_eq
        _ = ∫⁻ r_k, ∫⁻ t_h, ENNReal.ofReal (K (t_h, r_k)) ∂μ₁ ∂μ₂ :=
              lintegral_lintegral_swap (Measurable.ennreal_ofReal hK_meas).aemeasurable
    rw [hswap]
    have hcongr : ∫⁻ r_k, ∫⁻ t_h, ENNReal.ofReal (K (t_h, r_k)) ∂μ₁ ∂μ₂ =
        ∫⁻ r_k, ENNReal.ofReal (F_t r_k) ∂μ₂ := by
      refine lintegral_congr_ae ?_
      change ∀ᵐ r_k : ℝ ∂volume.restrict (Ioi 0),
        ∫⁻ t_h, ENNReal.ofReal (K (t_h, r_k)) ∂μ₁ = ENNReal.ofReal (F_t r_k)
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Filter.Eventually.of_forall hinner_eq
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hFt_int hFt_ae]
  have hrhs_nn : 0 ≤ ∫ r_k in Ioi (0 : ℝ), F_t r_k :=
    integral_nonneg_of_ae hFt_ae
  refine ⟨(ENNReal.ofReal_eq_ofReal_iff
    (hittingProb_nonneg hDmr.le hDtr.le hTs.le hr₀ ht) hrhs_nn).mp hlhs, hFt_int, ?_⟩
  exact fun r_k hr_k ↦ ⟨hFt_nn r_k hr_k, hFt_le r_k hr_k⟩

/-- For any $\alpha > 0$, $D_{m,r} > 0$, $D_{t,r} > 0$, $T_s > 0$, $k \ge 1$, and $r_0 \ge 0$,
the cumulative hitting probability satisfies $F_h(t) \le 1 / \alpha$ for all $t \ge 0$. -/
theorem hittingProb_le_inv_alpha {D_mr D_tr T_s α r₀ t : ℝ} {k : ℕ}
    (hDmr : 0 < D_mr) (hDtr : 0 < D_tr) (hTs : 0 < T_s) (hα : 0 < α)
    (hr₀ : 0 ≤ r₀) (hk : 1 ≤ k) (ht : 0 ≤ t) :
    hittingProb D_mr D_tr T_s α r₀ k t ≤ 1 / α := by
  let σ_k : ℝ := Real.sqrt (2 * (k : ℝ) * T_s ^ α * D_tr)
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  have hσ_pos : 0 < σ_k := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨heq, hFt_int, hFt_bnd⟩ := hittingProb_outer_spec hDmr hDtr hTs hα hr₀ hk ht
  rw [heq]
  have hdom : Integrable (fun r_k : ℝ ↦ (1 / α) * distancePDF r₀ σ_k r_k)
      (volume.restrict (Ioi 0)) :=
    (integrableOn_Ioi_distancePDF r₀ hσ_pos).const_mul (1 / α)
  have hle_ae : ∀ᵐ r_k : ℝ ∂volume.restrict (Ioi 0),
      (∫ t_h in Ioc (0 : ℝ) t, staticFHTD D_mr α r_k t_h) * distancePDF r₀ σ_k r_k ≤
        (1 / α) * distancePDF r₀ σ_k r_k := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun r_k hr_k ↦ (hFt_bnd r_k hr_k).2
  calc ∫ r_k in Ioi (0 : ℝ),
        (∫ t_h in Ioc (0 : ℝ) t, staticFHTD D_mr α r_k t_h) * distancePDF r₀ σ_k r_k
      ≤ ∫ r_k in Ioi (0 : ℝ), (1 / α) * distancePDF r₀ σ_k r_k :=
        integral_mono_ae hFt_int hdom hle_ae
    _ = 1 / α := by
        rw [integral_const_mul, integral_Ioi_distancePDF_eq_one r₀ hσ_pos, mul_one]

/-- For normal and super-diffusive exponents ($\alpha \ge 1$), the cumulative hitting probability
satisfies $F_h(t) \le 1$ for all $t \ge 0$. -/
theorem hittingProb_le_one_of_one_le {D_mr D_tr T_s α r₀ t : ℝ} {k : ℕ}
    (hDmr : 0 < D_mr) (hDtr : 0 < D_tr) (hTs : 0 < T_s) (hα : 1 ≤ α)
    (hr₀ : 0 ≤ r₀) (hk : 1 ≤ k) (ht : 0 ≤ t) :
    hittingProb D_mr D_tr T_s α r₀ k t ≤ 1 := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  exact (hittingProb_le_inv_alpha hDmr hDtr hTs hα_pos hr₀ hk ht).trans
    ((div_le_one hα_pos).mpr hα)

/-- Asymptotic limit of the unnormalized cumulative hitting probability:
$\lim_{t \to \infty} F_h(t) = 1 / \alpha$ for every $\alpha > 0$. -/
theorem tendsto_hittingProb_atTop {D_mr D_tr T_s α r₀ : ℝ} {k : ℕ}
    (hDmr : 0 < D_mr) (hDtr : 0 < D_tr) (hTs : 0 < T_s) (hα : 0 < α)
    (hr₀ : 0 ≤ r₀) (hk : 1 ≤ k) :
    Tendsto (hittingProb D_mr D_tr T_s α r₀ k) atTop (nhds (1 / α)) := by
  let σ_k : ℝ := Real.sqrt (2 * (k : ℝ) * T_s ^ α * D_tr)
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  have hσ_pos : 0 < σ_k := Real.sqrt_pos.mpr (by positivity)
  let F : ℝ → ℝ → ℝ := fun t r_k ↦
    (∫ t_h in Ioc (0 : ℝ) t, staticFHTD D_mr α r_k t_h) * distancePDF r₀ σ_k r_k
  let bound : ℝ → ℝ := fun r_k ↦ (1 / α) * distancePDF r₀ σ_k r_k
  have hbound_int : Integrable bound (volume.restrict (Ioi 0)) :=
    (integrableOn_Ioi_distancePDF r₀ hσ_pos).const_mul (1 / α)
  have hF_meas : ∀ᶠ t in (atTop : Filter ℝ),
      AEStronglyMeasurable (F t) (volume.restrict (Ioi 0)) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      (hittingProb_outer_spec hDmr hDtr hTs hα hr₀ hk ht).2.1.aestronglyMeasurable
  have hF_bound : ∀ᶠ t in (atTop : Filter ℝ), ∀ᵐ r_k ∂(volume.restrict (Ioi 0)),
      ‖F t r_k‖ ≤ bound r_k :=
    (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Filter.Eventually.of_forall fun r_k hr_k ↦ by
        have hspec := (hittingProb_outer_spec hDmr hDtr hTs hα hr₀ hk ht).2.2 r_k hr_k
        rw [Real.norm_of_nonneg hspec.1]
        exact hspec.2
  have hF_lim : ∀ᵐ r_k ∂(volume.restrict (Ioi 0)),
      Tendsto (fun t ↦ F t r_k) atTop (nhds (bound r_k)) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun r_k hr_k ↦ by
      have hr_pos : 0 < r_k := mem_Ioi.mp hr_k
      have hstatic_int : IntegrableOn (fun t_h : ℝ ↦ staticFHTD D_mr α r_k t_h) (Ioi 0) :=
        integrableOn_Ioi_staticFHTD hDmr hα hr_pos
      have hint_tendsto :
          Tendsto (fun t : ℝ ↦ ∫ t_h in (0 : ℝ)..t, staticFHTD D_mr α r_k t_h)
            atTop (nhds (∫ t_h in Ioi (0 : ℝ), staticFHTD D_mr α r_k t_h)) :=
        intervalIntegral_tendsto_integral_Ioi 0 hstatic_int tendsto_id
      have hint_tendsto' :
          Tendsto (fun t : ℝ ↦ ∫ t_h in Ioc (0 : ℝ) t, staticFHTD D_mr α r_k t_h)
            atTop (nhds (1 / α)) := by
        rw [integral_Ioi_staticFHTD hDmr hα hr_pos] at hint_tendsto
        refine hint_tendsto.congr' ?_
        exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
          intervalIntegral.integral_of_le ht
      exact hint_tendsto'.mul_const (distancePDF r₀ σ_k r_k)
  have hInt_tendsto :
      Tendsto (fun t : ℝ ↦ ∫ r_k in Ioi (0 : ℝ), F t r_k)
        atTop (nhds (∫ r_k in Ioi (0 : ℝ), bound r_k)) :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hbound_int hF_lim
  have hbound_val : ∫ r_k in Ioi (0 : ℝ), bound r_k = 1 / α := by
    dsimp only [bound]
    rw [integral_const_mul, integral_Ioi_distancePDF_eq_one r₀ hσ_pos, mul_one]
  rw [hbound_val] at hInt_tendsto
  refine hInt_tendsto.congr' ?_
  exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
    ((hittingProb_outer_spec hDmr hDtr hTs hα hr₀ hk ht).1).symm

/-- For normal diffusion ($\alpha = 1$), the unnormalized cumulative hitting probability converges
to $1$ as $t \to \infty$. -/
theorem tendsto_hittingProb_atTop_normal {D_mr D_tr T_s r₀ : ℝ} {k : ℕ}
    (hDmr : 0 < D_mr) (hDtr : 0 < D_tr) (hTs : 0 < T_s) (hr₀ : 0 ≤ r₀) (hk : 1 ≤ k) :
    Tendsto (hittingProb D_mr D_tr T_s 1 r₀ k) atTop (nhds 1) := by
  simpa using tendsto_hittingProb_atTop hDmr hDtr hTs zero_lt_one hr₀ hk

/-- For every anomalous-diffusion exponent $\alpha > 0$, the $\alpha$-normalized cumulative
hitting probability $t \mapsto \alpha F_h(t)$ converges to $1$ as $t \to \infty$. -/
theorem tendsto_scaledHittingProb_atTop {D_mr D_tr T_s α r₀ : ℝ} {k : ℕ}
    (hDmr : 0 < D_mr) (hDtr : 0 < D_tr) (hTs : 0 < T_s) (hα : 0 < α)
    (hr₀ : 0 ≤ r₀) (hk : 1 ≤ k) :
    Tendsto (fun t : ℝ ↦ α * hittingProb D_mr D_tr T_s α r₀ k t) atTop (nhds 1) := by
  have hlim := (tendsto_hittingProb_atTop hDmr hDtr hTs hα hr₀ hk).const_mul α
  rw [mul_one_div_cancel hα.ne'] at hlim
  exact hlim

/-- The closed-form averaged FHTD `avgFHTDClosedForm` is integrable on $(0, \infty)$ for all
$\alpha > 0$, $D_{m,r} > 0$, $D_{t,r} > 0$, $T_s > 0$, $r_0 \ge 0$, and $k \ge 1$. -/
theorem integrableOn_Ioi_avgFHTDClosedForm {D_mr D_tr T_s α r₀ : ℝ} {k : ℕ}
    (hDmr : 0 < D_mr) (hDtr : 0 < D_tr) (hTs : 0 < T_s) (hα : 0 < α)
    (hr₀ : 0 ≤ r₀) (hk : 1 ≤ k) :
    IntegrableOn (fun t_h : ℝ ↦ avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k) (Ioi 0) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (1 / α) 0
    (b := fun n : ℕ ↦ (n : ℝ))
    (fun n ↦ (intervalIntegrable_avgFHTDClosedForm hDmr.le hDtr hTs hα hr₀ hk
      (Nat.cast_nonneg n)).1)
    tendsto_natCast_atTop_atTop ?_
  refine Filter.Eventually.of_forall fun n : ℕ ↦ ?_
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hcongr : ∫ t_h in (0 : ℝ)..(n : ℝ), ‖avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k‖ =
      hittingProb D_mr D_tr T_s α r₀ k (n : ℝ) := by
    rw [hittingProb_def, intervalIntegral.integral_of_le hn,
      intervalIntegral.integral_of_le hn]
    refine setIntegral_congr_fun measurableSet_Ioc fun t_h ht_h ↦ ?_
    exact Real.norm_of_nonneg (avgFHTDClosedForm_nonneg hDmr.le hDtr.le hTs.le ht_h.1 hr₀)
  rw [hcongr]
  exact hittingProb_le_inv_alpha hDmr hDtr hTs hα hr₀ hk hn

/-- The improper integral of the closed-form averaged FHTD over $(0, \infty)$ equals
$1 / \alpha$. -/
theorem integral_Ioi_avgFHTDClosedForm {D_mr D_tr T_s α r₀ : ℝ} {k : ℕ}
    (hDmr : 0 < D_mr) (hDtr : 0 < D_tr) (hTs : 0 < T_s) (hα : 0 < α)
    (hr₀ : 0 ≤ r₀) (hk : 1 ≤ k) :
    ∫ t_h in Ioi (0 : ℝ), avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k = 1 / α := by
  have hint := integrableOn_Ioi_avgFHTDClosedForm hDmr hDtr hTs hα hr₀ hk
  have hlim1 : Tendsto (hittingProb D_mr D_tr T_s α r₀ k) atTop
      (nhds (∫ t_h in Ioi (0 : ℝ), avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hlim2 := tendsto_hittingProb_atTop hDmr hDtr hTs hα hr₀ hk
  exact tendsto_nhds_unique hlim1 hlim2

/-- For any $T \ge 0$, the tail integral of `avgFHTDClosedForm` over $(T, \infty)$ equals
$1 / \alpha - F_h(T)$. -/
theorem integral_Ioi_tail_avgFHTDClosedForm {D_mr D_tr T_s α r₀ T : ℝ} {k : ℕ}
    (hDmr : 0 < D_mr) (hDtr : 0 < D_tr) (hTs : 0 < T_s) (hα : 0 < α)
    (hr₀ : 0 ≤ r₀) (hk : 1 ≤ k) (hT : 0 ≤ T) :
    ∫ t_h in Ioi T, avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k =
      1 / α - hittingProb D_mr D_tr T_s α r₀ k T := by
  have hint : IntegrableOn (fun t_h : ℝ ↦ avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k) (Ioi 0) :=
    integrableOn_Ioi_avgFHTDClosedForm hDmr hDtr hTs hα hr₀ hk
  have hsplit : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) T) (Ioi T) := Set.Ioc_disjoint_Ioi_same
  have hint1 : IntegrableOn (fun t_h : ℝ ↦ avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k) (Ioc 0 T) :=
    hint.mono_set Ioc_subset_Ioi_self
  have hint2 : IntegrableOn (fun t_h : ℝ ↦ avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k) (Ioi T) :=
    hint.mono_set (Ioi_subset_Ioi hT)
  have hadd : ∫ t_h in Ioi (0 : ℝ), avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k =
      (∫ t_h in Ioc (0 : ℝ) T, avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k) +
        (∫ t_h in Ioi T, avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k) := by
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  rw [integral_Ioi_avgFHTDClosedForm hDmr hDtr hTs hα hr₀ hk,
    ← intervalIntegral.integral_of_le hT, ← hittingProb_def] at hadd
  linarith

/-- Sub-diffusive counterexample witness: for $\alpha = 1 / 2$ and
$(D_{m,r}, D_{t,r}, T_s, r_0, k, t) = (1, 1, 1, 0, 1, 16)$, the unnormalized cumulative hitting
probability evaluates to $(4 / \pi) \arctan 2 > 1$, showing that $F_h(t)$ can exceed $1$ in the
sub-diffusive regime $0 < \alpha < 1$. -/
theorem one_lt_hittingProb_subdiffusion_witness :
    1 < hittingProb 1 1 1 (1 / 2) 0 1 16 := by
  rw [hittingProb_def]
  have heq : EqOn
      (fun t_h : ℝ ↦ avgFHTDClosedForm 1 1 1 (1 / 2) 0 t_h 1)
      (fun t_h : ℝ ↦ (1 / Real.pi) * (t_h ^ (-(3 / 4 : ℝ)) / (t_h ^ (1 / 2 : ℝ) + 1)))
      (Ioc 0 16) := by
    intro t_h ht_h
    dsimp only
    have ht0 : 0 < t_h := ht_h.1
    rw [avgFHTDClosedForm_def]
    dsimp only [scaledMolVar, scaledDeviceVar]
    have h1pow : (1 : ℝ) ^ (1 / 2 : ℝ) = 1 := Real.one_rpow _
    have hcast : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
    rw [h1pow, hcast]
    have hsqrt : Real.sqrt (1 * t_h ^ (1 / 2 : ℝ) * (1 * 1 * 1)) = t_h ^ (1 / 4 : ℝ) := by
      have harg : 1 * t_h ^ (1 / 2 : ℝ) * (1 * 1 * 1) = (t_h ^ (1 / 4 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast (t_h ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul ht0.le]
        norm_num
      rw [harg, Real.sqrt_sq (Real.rpow_nonneg ht0.le _)]
    have hexp : Real.exp (-(0 : ℝ) ^ 2 / (4 * (1 * 1 * 1))) = 1 := by simp
    rw [hsqrt, hexp]
    have hpow_sub : t_h ^ (-(3 / 4 : ℝ)) = t_h ^ (1 / 4 : ℝ) / t_h := by
      rw [show -(3 / 4 : ℝ) = 1 / 4 - 1 by norm_num, Real.rpow_sub ht0, Real.rpow_one]
    rw [hpow_sub]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hden : t_h ^ (1 / 2 : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpi, ht0.ne', hden]
    ring
  rw [intervalIntegral.integral_of_le (by norm_num),
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq,
    MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (by norm_num)]
  have hcont :
      ContinuousOn (fun x : ℝ ↦ x ^ (-(3 / 4 : ℝ)) / (x ^ (1 / 2 : ℝ) + 1)) (Ioc 0 16) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hden : x ^ (1 / 2 : ℝ) + 1 ≠ 0 := by positivity
    exact ((Real.continuousAt_rpow_const x (-(3 / 4)) (Or.inl hx0.ne')).div
      ((Real.continuousAt_rpow_const x (1 / 2) (Or.inl hx0.ne')).add continuousAt_const)
      hden).continuousWithinAt
  have hint_sub : IntervalIntegrable
      (fun x : ℝ ↦ x ^ (-(3 / 4 : ℝ)) / (x ^ (1 / 2 : ℝ) + 1)) volume 0 16 := by
    have hdom : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(3 / 4 : ℝ))) volume 0 16 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine hdom.mono_fun' ?_ ?_
    · rw [Set.uIoc_of_le (by norm_num)]
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    · rw [Set.uIoc_of_le (by norm_num)]
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
      have hx0 : 0 < x := hx.1
      have hden_ge : 1 ≤ x ^ (1 / 2 : ℝ) + 1 := by linarith [Real.rpow_nonneg hx0.le (1 / 2)]
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hx0.le _) (by linarith))]
      exact div_le_self (Real.rpow_nonneg hx0.le _) hden_ge
  let F : ℝ → ℝ := fun x ↦ 4 * Real.arctan (x ^ (1 / 4 : ℝ))
  have hF_cont : ContinuousOn F (Icc 0 16) :=
    (Continuous.continuousOn (by fun_prop : Continuous F))
  have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) 16,
      HasDerivAt F (x ^ (-(3 / 4 : ℝ)) / (x ^ (1 / 2 : ℝ) + 1)) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hr1 : HasDerivAt (fun t : ℝ ↦ t ^ (1 / 4 : ℝ)) ((1 / 4 : ℝ) * x ^ ((1 / 4 : ℝ) - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    have hr2_comp := HasDerivAt.comp x (Real.hasDerivAt_arctan (x ^ (1 / 4 : ℝ))) hr1
    have hr2 : HasDerivAt F
        (4 * ((1 / (1 + (x ^ (1 / 4 : ℝ)) ^ 2)) * ((1 / 4 : ℝ) * x ^ ((1 / 4 : ℝ) - 1)))) x :=
      hr2_comp.const_mul 4
    have hsq : (x ^ (1 / 4 : ℝ)) ^ 2 = x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hx0.le]
      norm_num
    have hexp_eq : (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) := by norm_num
    have hden : x ^ (1 / 2 : ℝ) + 1 ≠ 0 := by positivity
    convert hr2 using 1
    rw [hsq, hexp_eq]
    field_simp [hden]
    ring
  have hint_val : ∫ x in (0 : ℝ)..16, x ^ (-(3 / 4 : ℝ)) / (x ^ (1 / 2 : ℝ) + 1) =
      4 * Real.arctan 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by norm_num) hF_cont hF_deriv hint_sub]
    have hF0 : F 0 = 0 := by norm_num [F]
    have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hF16 : F 16 = 4 * Real.arctan 2 := by
      change 4 * Real.arctan ((16 : ℝ) ^ (1 / 4 : ℝ)) = 4 * Real.arctan 2
      rw [h16]
    rw [hF16, hF0, sub_zero]
  rw [hint_val]
  have harctan_gt : Real.pi / 4 < Real.arctan 2 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono (by norm_num : (1 : ℝ) < 2)
  rw [one_div_mul_eq_div, one_lt_div Real.pi_pos]
  linarith

end

end Papers.arxiv_2203_14808
