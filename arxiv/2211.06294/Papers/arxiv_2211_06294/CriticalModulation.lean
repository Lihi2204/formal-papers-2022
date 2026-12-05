module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Nassar, Andrew N. Norris, Guoliang
   Huang, "Waves over a periodic progressive modulation: A python tutorial", arXiv:2211.06294,
   https://arxiv.org/abs/2211.06294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2211_06294.ModulatedSoundSpeeds

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Critical Modulation Speed, Co-Propagation, and Erratum 4

This module formalizes critical modulation speeds, co-propagation for constant local sound speed,
and Erratum 4 from Section 4.5 (lines 694--702) of Nassar, Norris, and Huang (`arXiv:2211.06294v1`)
under standard Lean axioms:

1. **Exact critical-speed characterizations**:
   `modulatedAcousticMinus_pos_iff` and `modulatedAcousticMinus_eq_zero_iff` characterizing
   `0 < s_-(c)` and `s_-(c) = 0` for `0 ≤ c < min s`.
2. **Constant sound-speed specialization and co-propagation**:
   `modulatedAcousticMinus_eq_zero_iff_const_soundSpeed` (`c_crit = s₀ / √(⟨z⟩ ⟨1 / z⟩)`) and
   `copropagation_const_soundSpeed` (`0 < s_-(c) < s_+(c)` for all `c ∈ (c_crit, s₀)`).
3. **Erratum 4 counterexample (`erratum4_counterexample`)**:
   the `C^∞` `2π`-periodic profile `erratum4Stiff` (`k(x) = 2 + cos x`) and `erratum4Density`
   (`ρ(x) = (2 + cos x)⁻¹`) having `s(x) = 2 + cos x` and unit impedance `z(x) ≡ 1`, showing
   `fictitiousAcousticSpeed → 0` as `c → 1⁻` while `s_-(c) ≤ -1 < 0` on all of `[0, 1)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.06294v1`), Section 4.5
(lines 694--702).

## Formalization Notes

* **Erratum 4 (`main.tex`, lines 694--695)**: `main.tex` asserts unconditionally that as `c`
  approaches `min s`, `s_+` and `s_-` both approach `c`, and `s_-` flips sign before `min s`.
  For the `C^∞` `2π`-periodic medium `s(x) = 2 + cos x`, `z(x) = 1` (`k(x) = 2 + cos x`,
  `ρ(x) = (2 + cos x)⁻¹`), `fictitiousAcousticSpeed` indeed tends to `0` as `c → 1⁻`, yet
  `modulatedAcousticMinus` satisfies `s_-(c) ≤ -1 < 0` for all `c ∈ [0, 1)`, never flipping sign
  and never approaching `c` (`erratum4_counterexample`).
-/

public section

namespace Papers.arxiv_2211_06294

open Filter Topology

noncomputable section

/-! ### Critical Modulation Speed, Co-Propagation, and Erratum 4 -/

section CriticalSpeedAndErratum4

private lemma cellAvg_fictitious_eq_impedance {k ρ : ℝ → ℝ} {L c : ℝ} (hL : 0 < L)
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hc : ∀ x ∈ Set.Icc 0 L, |c| < localSoundSpeed k ρ x) :
    cellAvg L (fictitiousDensity k ρ c) =
      cellAvg L (fun x ↦ localImpedance k ρ x * localSoundSpeed k ρ x /
        (localSoundSpeed k ρ x ^ 2 - c ^ 2)) ∧
    cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹) =
      cellAvg L (fun x ↦ localSoundSpeed k ρ x /
        (localImpedance k ρ x * (localSoundSpeed k ρ x ^ 2 - c ^ 2))) := by
  refine ⟨cellAvg_congr_Icc hL.le (fun x _ ↦ ?_), cellAvg_congr_Icc hL.le (fun x hx ↦ ?_)⟩
  · rw [fictitiousDensity_apply, localImpedance_apply]; ring
  · have hk_p := hk_pos x hx; have hρ_p := hρ_pos x hx
    have hs_p := localSoundSpeed_pos hk_p hρ_p
    have hdiff := sq_sub_sq_pos_of_abs_lt hk_p hρ_p (hc x hx)
    rw [fictitiousStiff_apply, localImpedance_apply]
    have hkrho : k x = ρ x * localSoundSpeed k ρ x ^ 2 := by
      rw [sq_localSoundSpeed hk_p.le hρ_p]; field_simp [hρ_p.ne']
    rw [hkrho]; field_simp [hρ_p.ne', hs_p.ne', hdiff.ne']

/-- Exact sign characterization of `s_-` (`main.tex`, lines 695--698):
for `0 ≤ c < min s`, `0 < s_-(c)` iff
`⟨s^2 / (s^2 - c^2)⟩^2 < c^2 * ⟨z * s / (s^2 - c^2)⟩ * ⟨s / (z * (s^2 - c^2))⟩`. -/
theorem modulatedAcousticMinus_pos_iff {k ρ : ℝ → ℝ} {L c : ℝ} (hL : 0 < L) (hc0 : 0 ≤ c)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hc : ∀ x ∈ Set.Icc 0 L, c < localSoundSpeed k ρ x) :
    0 < modulatedAcousticMinus k ρ L c ↔
      cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 /
          (localSoundSpeed k ρ x ^ 2 - c ^ 2)) ^ 2 <
        c ^ 2 *
          cellAvg L (fun x ↦ localImpedance k ρ x * localSoundSpeed k ρ x /
            (localSoundSpeed k ρ x ^ 2 - c ^ 2)) *
          cellAvg L (fun x ↦ localSoundSpeed k ρ x /
            (localImpedance k ρ x * (localSoundSpeed k ρ x ^ 2 - c ^ 2))) := by
  have hc_abs : ∀ x ∈ Set.Icc 0 L, |c| < localSoundSpeed k ρ x := fun x hx ↦ by
    rw [abs_of_nonneg hc0]; exact hc x hx
  have hdm := modulatedAcousticMinus_denom_pos hL hk_cont hρ_cont hk_pos hρ_pos hc_abs
  have hsHat_pos := fictitiousAcousticSpeed_pos hL hk_cont hρ_cont hk_pos hρ_pos hc_abs
  have hsHat_sq := fictitiousAcousticSpeed_sq hL hk_pos hρ_pos hc_abs
  obtain ⟨hden_ρ, hden_k⟩ := cellAvg_fictitious_eq_impedance hL hk_pos hρ_pos hc_abs
  set A := cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 /
    (localSoundSpeed k ρ x ^ 2 - c ^ 2))
  set P := cellAvg L (fictitiousDensity k ρ c) *
    cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹)
  have hP_pos : 0 < P := by
    have hsqp := sq_pos_of_pos hsHat_pos; rw [hsHat_sq] at hsqp; exact inv_pos.1 hsqp
  have hA_nonneg : 0 ≤ A := cellAvg_nonneg hL.le (fun x hx ↦
    div_nonneg (sq_nonneg _)
      (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc_abs x hx)).le)
  rw [modulatedAcousticMinus_apply]
  have hpos_iff :
      0 < (c - fictitiousAcousticSpeed k ρ L c * A) /
        (1 - fictitiousAcousticSpeed k ρ L c *
          cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2))) ↔
        fictitiousAcousticSpeed k ρ L c * A < c := by
    rw [div_pos_iff]; constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
    · intro hlt; exact Or.inl ⟨sub_pos.2 hlt, hdm⟩
  rw [hpos_iff, ← hden_ρ, ← hden_k]
  have hsq_iff : fictitiousAcousticSpeed k ρ L c * A < c ↔
      (fictitiousAcousticSpeed k ρ L c * A) ^ 2 < c ^ 2 :=
    ⟨fun hlt ↦ sq_lt_sq' (by linarith [mul_nonneg hsHat_pos.le hA_nonneg]) hlt,
     fun hlt ↦ lt_of_abs_lt (abs_lt_of_sq_lt_sq hlt hc0)⟩
  rw [hsq_iff, mul_pow, hsHat_sq]
  simpa only [P, mul_assoc] using
    (inv_mul_lt_iff₀ hP_pos).trans (by constructor <;> intro h <;> linarith)

/-- Exact critical modulation speed equation `s_-(c) = 0` (`main.tex`, lines 697--698). -/
theorem modulatedAcousticMinus_eq_zero_iff {k ρ : ℝ → ℝ} {L c : ℝ} (hL : 0 < L) (hc0 : 0 ≤ c)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hc : ∀ x ∈ Set.Icc 0 L, c < localSoundSpeed k ρ x) :
    modulatedAcousticMinus k ρ L c = 0 ↔
      cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 /
          (localSoundSpeed k ρ x ^ 2 - c ^ 2)) ^ 2 =
        c ^ 2 *
          cellAvg L (fun x ↦ localImpedance k ρ x * localSoundSpeed k ρ x /
            (localSoundSpeed k ρ x ^ 2 - c ^ 2)) *
          cellAvg L (fun x ↦ localSoundSpeed k ρ x /
            (localImpedance k ρ x * (localSoundSpeed k ρ x ^ 2 - c ^ 2))) := by
  have hc_abs : ∀ x ∈ Set.Icc 0 L, |c| < localSoundSpeed k ρ x := fun x hx ↦ by
    rw [abs_of_nonneg hc0]; exact hc x hx
  have hdm := modulatedAcousticMinus_denom_pos hL hk_cont hρ_cont hk_pos hρ_pos hc_abs
  have hsHat_pos := fictitiousAcousticSpeed_pos hL hk_cont hρ_cont hk_pos hρ_pos hc_abs
  have hsHat_sq := fictitiousAcousticSpeed_sq hL hk_pos hρ_pos hc_abs
  obtain ⟨hden_ρ, hden_k⟩ := cellAvg_fictitious_eq_impedance hL hk_pos hρ_pos hc_abs
  set A := cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 /
    (localSoundSpeed k ρ x ^ 2 - c ^ 2))
  set P := cellAvg L (fictitiousDensity k ρ c) *
    cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹)
  have hP_pos : 0 < P := by
    have hsqp := sq_pos_of_pos hsHat_pos; rw [hsHat_sq] at hsqp; exact inv_pos.1 hsqp
  have hA_nonneg : 0 ≤ A := cellAvg_nonneg hL.le (fun x hx ↦
    div_nonneg (sq_nonneg _)
      (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc_abs x hx)).le)
  rw [modulatedAcousticMinus_apply, div_eq_zero_iff, or_iff_left hdm.ne',
    sub_eq_zero.trans eq_comm, ← hden_ρ, ← hden_k]
  have hsq_eq : fictitiousAcousticSpeed k ρ L c * A = c ↔
      (fictitiousAcousticSpeed k ρ L c * A) ^ 2 = c ^ 2 := by
    refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    have h1 := (_root_.sq_eq_sq_iff_abs_eq_abs _ _).1 h
    rwa [abs_of_nonneg (mul_nonneg hsHat_pos.le hA_nonneg), abs_of_nonneg hc0] at h1
  rw [hsq_eq, mul_pow, hsHat_sq]
  simpa only [P, mul_assoc] using
    (inv_mul_eq_iff_eq_mul₀ hP_pos.ne').trans (by constructor <;> intro h <;> linarith)

private lemma const_soundSpeed_impedance_avgs {k ρ : ℝ → ℝ} {L s₀ c : ℝ} (hL : 0 < L)
    (hs_const : ∀ x ∈ Set.Icc 0 L, localSoundSpeed k ρ x = s₀) :
    cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) =
      s₀ ^ 2 / (s₀ ^ 2 - c ^ 2) ∧
    cellAvg L (fun x ↦ localImpedance k ρ x * localSoundSpeed k ρ x /
        (localSoundSpeed k ρ x ^ 2 - c ^ 2)) =
      (s₀ / (s₀ ^ 2 - c ^ 2)) * cellAvg L (localImpedance k ρ) ∧
    cellAvg L (fun x ↦ localSoundSpeed k ρ x /
        (localImpedance k ρ x * (localSoundSpeed k ρ x ^ 2 - c ^ 2))) =
      (s₀ / (s₀ ^ 2 - c ^ 2)) * cellAvg L (fun x ↦ (localImpedance k ρ x)⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (cellAvg_congr_Icc hL.le fun x hx ↦ by rw [hs_const x hx]).trans
      (cellAvg_const hL.ne' _)
  · rw [← cellAvg_const_mul]
    exact cellAvg_congr_Icc hL.le fun x hx ↦ by rw [hs_const x hx]; ring
  · rw [← cellAvg_const_mul]
    refine cellAvg_congr_Icc hL.le fun x hx ↦ ?_
    rw [hs_const x hx]
    rw [div_eq_mul_inv, mul_inv, mul_comm (localImpedance k ρ x)⁻¹, div_eq_mul_inv]
    ring

private lemma continuousOn_localImpedance {k ρ : ℝ → ℝ} {L : ℝ}
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x) :
    ContinuousOn (localImpedance k ρ) (Set.Icc 0 L) := by
  simpa only [localImpedance_def] using
    hρ_cont.fun_mul
      (continuousOn_localSoundSpeed hk_cont hρ_cont (fun x hx ↦ (hρ_pos x hx).ne'))

/-- Constant sound-speed specialization (`main.tex`, line 700): when `s(x) = s₀` on `[0, L]`,
`s_-(c) = 0 ↔ c = s₀ / √(⟨z⟩ ⟨1/z⟩)`. -/
theorem modulatedAcousticMinus_eq_zero_iff_const_soundSpeed {k ρ : ℝ → ℝ} {L s₀ c : ℝ}
    (hL : 0 < L) (hs₀ : 0 < s₀) (hc0 : 0 ≤ c) (hc : c < s₀)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hs_const : ∀ x ∈ Set.Icc 0 L, localSoundSpeed k ρ x = s₀) :
    modulatedAcousticMinus k ρ L c = 0 ↔
      c = s₀ / Real.sqrt (cellAvg L (localImpedance k ρ) *
        cellAvg L (fun x ↦ (localImpedance k ρ x)⁻¹)) := by
  have hc_x : ∀ x ∈ Set.Icc 0 L, c < localSoundSpeed k ρ x := fun x hx ↦ by rwa [hs_const x hx]
  rw [modulatedAcousticMinus_eq_zero_iff hL hc0 hk_cont hρ_cont hk_pos hρ_pos hc_x]
  obtain ⟨hA, hZ1, hZ2⟩ := const_soundSpeed_impedance_avgs (c := c) hL hs_const
  rw [hA, hZ1, hZ2]
  set Z := cellAvg L (localImpedance k ρ) * cellAvg L (fun x ↦ (localImpedance k ρ x)⁻¹)
  have hz_cont := continuousOn_localImpedance hk_cont hρ_cont hρ_pos
  have hz_pos : ∀ x ∈ Set.Icc 0 L, 0 < localImpedance k ρ x := fun x hx ↦
    localImpedance_pos (hk_pos x hx) (hρ_pos x hx)
  have hZ_pos : 0 < Z := mul_pos (cellAvg_pos hL hz_cont hz_pos)
    (cellAvg_pos hL (hz_cont.inv₀ (fun x hx ↦ (hz_pos x hx).ne'))
      (fun x hx ↦ inv_pos.2 (hz_pos x hx)))
  have hfactor : (s₀ ^ 2 / (s₀ ^ 2 - c ^ 2)) ^ 2 =
      c ^ 2 * ((s₀ / (s₀ ^ 2 - c ^ 2)) * cellAvg L (localImpedance k ρ)) *
        ((s₀ / (s₀ ^ 2 - c ^ 2)) * cellAvg L (fun x ↦ (localImpedance k ρ x)⁻¹)) ↔
      s₀ ^ 2 = c ^ 2 * Z := by
    have h1 : c ^ 2 * ((s₀ / (s₀ ^ 2 - c ^ 2)) * cellAvg L (localImpedance k ρ)) *
        ((s₀ / (s₀ ^ 2 - c ^ 2)) * cellAvg L (fun x ↦ (localImpedance k ρ x)⁻¹)) =
        (s₀ / (s₀ ^ 2 - c ^ 2)) ^ 2 * (c ^ 2 * Z) := by dsimp only [Z]; ring
    have hpos : 0 < (s₀ / (s₀ ^ 2 - c ^ 2)) ^ 2 := pow_pos (div_pos hs₀ (by nlinarith)) 2
    rw [h1, show (s₀ ^ 2 / (s₀ ^ 2 - c ^ 2)) ^ 2 = (s₀ / (s₀ ^ 2 - c ^ 2)) ^ 2 * s₀ ^ 2 by ring]
    exact ⟨fun heq ↦ mul_left_cancel₀ hpos.ne' heq, fun heq ↦ by rw [heq]⟩
  rw [hfactor]
  have hsqrt_pos := Real.sqrt_pos.2 hZ_pos
  constructor
  · intro heq
    have hsq : c ^ 2 = (s₀ / Real.sqrt Z) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hZ_pos.le]; field_simp [hZ_pos.ne']; linarith
    have hcs := (_root_.sq_eq_sq_iff_abs_eq_abs _ _).1 hsq
    rwa [abs_of_nonneg hc0, abs_of_pos (div_pos hs₀ hsqrt_pos)] at hcs
  · intro heq
    rw [heq, div_pow, Real.sq_sqrt hZ_pos.le]; field_simp [hZ_pos.ne']

/-- Co-propagation for constant sound speed and nonconstant impedance:
`c_crit = s₀ / √(⟨z⟩ ⟨1/z⟩) ∈ (0, s₀)`, and for all `c ∈ (c_crit, s₀)`, `0 < s_-(c) < s_+(c)`. -/
theorem copropagation_const_soundSpeed {k ρ : ℝ → ℝ} {L s₀ : ℝ} (hL : 0 < L) (hs₀ : 0 < s₀)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hs_const : ∀ x ∈ Set.Icc 0 L, localSoundSpeed k ρ x = s₀)
    (hz_nonconst : ∃ x₁ ∈ Set.Icc 0 L, ∃ x₂ ∈ Set.Icc 0 L,
      localImpedance k ρ x₁ ≠ localImpedance k ρ x₂) :
    let c_crit := s₀ / Real.sqrt (cellAvg L (localImpedance k ρ) *
      cellAvg L (fun x ↦ (localImpedance k ρ x)⁻¹))
    0 < c_crit ∧ c_crit < s₀ ∧
      ∀ c, c_crit < c → c < s₀ →
        0 < modulatedAcousticMinus k ρ L c ∧
        modulatedAcousticMinus k ρ L c < modulatedAcousticPlus k ρ L c := by
  intro c_crit
  have hz_cont := continuousOn_localImpedance hk_cont hρ_cont hρ_pos
  have hz_pos : ∀ x ∈ Set.Icc 0 L, 0 < localImpedance k ρ x := fun x hx ↦
    localImpedance_pos (hk_pos x hx) (hρ_pos x hx)
  set Z := cellAvg L (localImpedance k ρ) * cellAvg L (fun x ↦ (localImpedance k ρ x)⁻¹)
  have hZ_gt_one := one_lt_cellAvg_mul_cellAvg_inv hL hz_cont hz_pos hz_nonconst
  have hsqrt_gt_one : 1 < Real.sqrt Z := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hZ_gt_one
  have hc_pos : 0 < c_crit := div_pos hs₀ (lt_trans zero_lt_one hsqrt_gt_one)
  refine ⟨hc_pos, div_lt_self hs₀ hsqrt_gt_one, fun c hcc hcs ↦ ?_⟩
  have hc0 : 0 ≤ c := (lt_trans hc_pos hcc).le
  have hc_x : ∀ x ∈ Set.Icc 0 L, c < localSoundSpeed k ρ x := fun x hx ↦ by rwa [hs_const x hx]
  refine ⟨?_, modulatedAcousticMinus_lt_modulatedAcousticPlus
    hL hc0 hk_cont hρ_cont hk_pos hρ_pos hc_x⟩
  rw [modulatedAcousticMinus_pos_iff hL hc0 hk_cont hρ_cont hk_pos hρ_pos hc_x]
  obtain ⟨hA, hZ1, hZ2⟩ := const_soundSpeed_impedance_avgs (c := c) hL hs_const
  rw [hA, hZ1, hZ2]
  have hcc_sq : s₀ ^ 2 < c ^ 2 * Z := by
    have h1 : c_crit ^ 2 < c ^ 2 := sq_lt_sq' (by linarith [hc_pos]) hcc
    rw [show c_crit ^ 2 = s₀ ^ 2 / Z by
      dsimp only [c_crit]; rw [div_pow, Real.sq_sqrt (by linarith)]] at h1
    exact (div_lt_iff₀ (by linarith)).1 h1
  have hpos : 0 < (s₀ / (s₀ ^ 2 - c ^ 2)) ^ 2 := pow_pos (div_pos hs₀ (by nlinarith)) 2
  rw [show (s₀ ^ 2 / (s₀ ^ 2 - c ^ 2)) ^ 2 = (s₀ / (s₀ ^ 2 - c ^ 2)) ^ 2 * s₀ ^ 2 by ring,
    show c ^ 2 * ((s₀ / (s₀ ^ 2 - c ^ 2)) * cellAvg L (localImpedance k ρ)) *
      ((s₀ / (s₀ ^ 2 - c ^ 2)) * cellAvg L (fun x ↦ (localImpedance k ρ x)⁻¹)) =
      (s₀ / (s₀ ^ 2 - c ^ 2)) ^ 2 * (c ^ 2 * Z) by dsimp only [Z]; ring]
  exact mul_lt_mul_of_pos_left hcc_sq hpos

/-- `C^∞` `2π`-periodic stiffness profile `k(x) = 2 + cos x` used for both Erratum 4 and
the heterogeneous non-parity witness `k = ρ = 2 + cos x`. -/
def erratum4Stiff (x : ℝ) : ℝ := 2 + Real.cos x

theorem erratum4Stiff_def : erratum4Stiff = fun x ↦ 2 + Real.cos x := by rfl

@[simp, grind =] theorem erratum4Stiff_apply (x : ℝ) :
    erratum4Stiff x = 2 + Real.cos x := by rfl

/-- `C^∞` `2π`-periodic mass density profile `ρ(x) = (2 + cos x)⁻¹` used for Erratum 4
(`s(x) = 2 + cos x`, `z(x) = 1`). -/
def erratum4Density (x : ℝ) : ℝ := (2 + Real.cos x)⁻¹

theorem erratum4Density_def : erratum4Density = fun x ↦ (2 + Real.cos x)⁻¹ := by rfl

@[simp, grind =] theorem erratum4Density_apply (x : ℝ) :
    erratum4Density x = (2 + Real.cos x)⁻¹ := by rfl

theorem erratum4Stiff_ge_one (x : ℝ) : 1 ≤ erratum4Stiff x := by
  rw [erratum4Stiff_apply]; linarith [Real.neg_one_le_cos x]

theorem erratum4Stiff_pos (x : ℝ) : 0 < erratum4Stiff x :=
  lt_of_lt_of_le zero_lt_one (erratum4Stiff_ge_one x)

theorem erratum4Density_pos (x : ℝ) : 0 < erratum4Density x := by
  rw [erratum4Density_apply]; exact inv_pos.2 (erratum4Stiff_pos x)

theorem contDiff_erratum4Stiff : ContDiff ℝ (⊤ : ℕ∞) erratum4Stiff :=
  contDiff_const.add Real.contDiff_cos

theorem contDiff_erratum4Density : ContDiff ℝ (⊤ : ℕ∞) erratum4Density :=
  contDiff_erratum4Stiff.inv (fun x ↦ (erratum4Stiff_pos x).ne')

theorem periodic_erratum4Stiff : Function.Periodic erratum4Stiff (2 * Real.pi) :=
  fun x ↦ by simp [erratum4Stiff_apply, Real.cos_add_two_pi]

theorem periodic_erratum4Density : Function.Periodic erratum4Density (2 * Real.pi) :=
  fun x ↦ by simp [erratum4Density_apply, Real.cos_add_two_pi]

theorem localSoundSpeed_erratum4 (x : ℝ) :
    localSoundSpeed erratum4Stiff erratum4Density x = 2 + Real.cos x := by
  rw [localSoundSpeed_apply, erratum4Stiff_apply, erratum4Density_apply, div_inv_eq_mul, ← sq,
    Real.sqrt_sq (by linarith [Real.neg_one_le_cos x])]

theorem localImpedance_erratum4 (x : ℝ) :
    localImpedance erratum4Stiff erratum4Density x = 1 := by
  rw [localImpedance_apply, erratum4Density_apply, localSoundSpeed_erratum4]
  exact inv_mul_cancel₀ (erratum4Stiff_pos x).ne'

/-- Whenever acoustic impedance is identically `1` on `[0, L]`,
`⟨ρ̄⟩ = ⟨1 / k̄⟩ = ⟨s / (s^2 - c^2)⟩`, so `s_-(c) = -⟨s / (s + c)⟩ / ⟨1 / (s + c)⟩`. -/
theorem modulatedAcousticMinus_of_impedance_one {k ρ : ℝ → ℝ} {L c : ℝ} (hL : 0 < L)
    (hk_cont : ContinuousOn k (Set.Icc 0 L)) (hρ_cont : ContinuousOn ρ (Set.Icc 0 L))
    (hk_pos : ∀ x ∈ Set.Icc 0 L, 0 < k x) (hρ_pos : ∀ x ∈ Set.Icc 0 L, 0 < ρ x)
    (hc : ∀ x ∈ Set.Icc 0 L, |c| < localSoundSpeed k ρ x)
    (hz : ∀ x ∈ Set.Icc 0 L, localImpedance k ρ x = 1) :
    modulatedAcousticMinus k ρ L c =
      -cellAvg L (fun x ↦ localSoundSpeed k ρ x / (localSoundSpeed k ρ x + c)) /
        cellAvg L (fun x ↦ (localSoundSpeed k ρ x + c)⁻¹) := by
  have hden_ρ : cellAvg L (fictitiousDensity k ρ c) =
      cellAvg L (fun x ↦ localSoundSpeed k ρ x / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) :=
    cellAvg_congr_Icc hL.le fun x hx ↦ by
      have hz1 := hz x hx; rw [localImpedance_apply] at hz1
      rw [fictitiousDensity_apply, show ρ x * localSoundSpeed k ρ x ^ 2 =
        (ρ x * localSoundSpeed k ρ x) * localSoundSpeed k ρ x by ring, hz1, one_mul]
  have hden_k : cellAvg L (fun x ↦ (fictitiousStiff k ρ c x)⁻¹) =
      cellAvg L (fun x ↦ localSoundSpeed k ρ x / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) :=
    cellAvg_congr_Icc hL.le fun x hx ↦ by
      have hz1 := hz x hx; rw [localImpedance_apply] at hz1
      have hk_p := hk_pos x hx; have hρ_p := hρ_pos x hx
      have hs_p := localSoundSpeed_pos hk_p hρ_p
      have hdiff := sq_sub_sq_pos_of_abs_lt hk_p hρ_p (hc x hx)
      have hkrho : k x = ρ x * localSoundSpeed k ρ x ^ 2 := by
        rw [sq_localSoundSpeed hk_p.le hρ_p]; field_simp [hρ_p.ne']
      rw [fictitiousStiff_apply, hkrho]
      calc
        (ρ x * localSoundSpeed k ρ x ^ 2 * (localSoundSpeed k ρ x ^ 2 - c ^ 2) /
            localSoundSpeed k ρ x ^ 2)⁻¹
            = localSoundSpeed k ρ x /
                ((ρ x * localSoundSpeed k ρ x) * (localSoundSpeed k ρ x ^ 2 - c ^ 2)) := by
              field_simp [hρ_p.ne', hs_p.ne', hdiff.ne']
        _ = localSoundSpeed k ρ x / (localSoundSpeed k ρ x ^ 2 - c ^ 2) := by rw [hz1, one_mul]
  have hs_cont := continuousOn_localSoundSpeed hk_cont hρ_cont (fun x hx ↦ (hρ_pos x hx).ne')
  have hden_cont := continuousOn_sq_sub_sq c hk_cont hρ_cont (fun x hx ↦ (hρ_pos x hx).ne')
  have hden_ne : ∀ x ∈ Set.Icc 0 L, localSoundSpeed k ρ x ^ 2 - c ^ 2 ≠ 0 := fun x hx ↦
    (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc x hx)).ne'
  have hB_pos :
      0 < cellAvg L (fun x ↦ localSoundSpeed k ρ x / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) :=
    cellAvg_pos hL (hs_cont.div₀ hden_cont hden_ne) fun x hx ↦
      div_pos (localSoundSpeed_pos (hk_pos x hx) (hρ_pos x hx))
        (sq_sub_sq_pos_of_abs_lt (hk_pos x hx) (hρ_pos x hx) (hc x hx))
  have hsHat : fictitiousAcousticSpeed k ρ L c =
      (cellAvg L (fun x ↦ localSoundSpeed k ρ x / (localSoundSpeed k ρ x ^ 2 - c ^ 2)))⁻¹ := by
    rw [fictitiousAcousticSpeed_apply, hden_ρ, hden_k, ← sq, Real.sqrt_sq hB_pos.le, one_div]
  have h1_int :=
    ((hs_cont.fun_pow 2).div₀ hden_cont hden_ne).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) hL.le
  have h2_int :=
    ((continuousOn_const (c := c)).div₀ hden_cont hden_ne).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) hL.le
  have h3_int :=
    (hs_cont.div₀ hden_cont hden_ne).intervalIntegrable_of_Icc
      (μ := MeasureTheory.volume) hL.le
  have hnum_eq :
      cellAvg L (fun x ↦ localSoundSpeed k ρ x / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) * c -
        cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) =
        -cellAvg L (fun x ↦ localSoundSpeed k ρ x / (localSoundSpeed k ρ x + c)) := by
    rw [mul_comm, ← cellAvg_const_mul, ← cellAvg_sub (h3_int.const_mul c) h1_int, ← cellAvg_neg]
    refine cellAvg_congr_Icc hL.le fun x hx ↦ ?_
    have hs_c : localSoundSpeed k ρ x - c ≠ 0 := by linarith [(abs_lt.1 (hc x hx)).2]
    have hs_add : localSoundSpeed k ρ x + c ≠ 0 := by linarith [(abs_lt.1 (hc x hx)).1]
    rw [show localSoundSpeed k ρ x ^ 2 - c ^ 2 =
      (localSoundSpeed k ρ x - c) * (localSoundSpeed k ρ x + c) by ring]
    field_simp [hs_c, hs_add]; ring
  have hden_eq :
      cellAvg L (fun x ↦ localSoundSpeed k ρ x / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) -
        cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2)) =
        cellAvg L (fun x ↦ (localSoundSpeed k ρ x + c)⁻¹) := by
    rw [← cellAvg_sub h3_int h2_int]
    refine cellAvg_congr_Icc hL.le fun x hx ↦ ?_
    have hs_c : localSoundSpeed k ρ x - c ≠ 0 := by linarith [(abs_lt.1 (hc x hx)).2]
    have hs_add : localSoundSpeed k ρ x + c ≠ 0 := by linarith [(abs_lt.1 (hc x hx)).1]
    rw [show localSoundSpeed k ρ x ^ 2 - c ^ 2 =
      (localSoundSpeed k ρ x - c) * (localSoundSpeed k ρ x + c) by ring]
    field_simp [hs_c, hs_add]
  rw [modulatedAcousticMinus_apply, hsHat]
  set B := cellAvg L (fun x ↦ localSoundSpeed k ρ x / (localSoundSpeed k ρ x ^ 2 - c ^ 2))
  have hrat : (c - B⁻¹ * cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 /
        (localSoundSpeed k ρ x ^ 2 - c ^ 2))) /
      (1 - B⁻¹ * cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2))) =
      (B * c - cellAvg L (fun x ↦ localSoundSpeed k ρ x ^ 2 /
        (localSoundSpeed k ρ x ^ 2 - c ^ 2))) /
      (B - cellAvg L (fun x ↦ c / (localSoundSpeed k ρ x ^ 2 - c ^ 2))) := by
    field_simp [hB_pos.ne']
  rw [hrat, hnum_eq, hden_eq]

/-- **Erratum 4 counterexample (`main.tex`, lines 694--695)**:
On the `C^∞` `2π`-periodic medium `s(x) = 2 + cos x`, `z(x) = 1`, `min s = 1`:
1. `fictitiousAcousticSpeed` approaches `0` as `c → 1⁻`,
2. Yet `modulatedAcousticMinus` satisfies `s_-(c) ≤ -1 < 0` for EVERY `c ∈ [0, 1)`, never
   flipping sign and never approaching `c`. -/
theorem erratum4_counterexample :
    (∀ c ∈ Set.Ico (0 : ℝ) 1,
      modulatedAcousticMinus erratum4Stiff erratum4Density (2 * Real.pi) c =
        -cellAvg (2 * Real.pi) (fun x ↦ (2 + Real.cos x) / ((2 + Real.cos x) + c)) /
          cellAvg (2 * Real.pi) (fun x ↦ ((2 + Real.cos x) + c)⁻¹) ∧
      modulatedAcousticMinus erratum4Stiff erratum4Density (2 * Real.pi) c ≤ -1) ∧
    Tendsto (fictitiousAcousticSpeed erratum4Stiff erratum4Density (2 * Real.pi))
      (𝓝[<] 1) (𝓝 0) := by
  have hL : (0 : ℝ) < 2 * Real.pi := by positivity
  have hk_cont : ContinuousOn erratum4Stiff (Set.Icc 0 (2 * Real.pi)) :=
    contDiff_erratum4Stiff.continuous.continuousOn
  have hρ_cont : ContinuousOn erratum4Density (Set.Icc 0 (2 * Real.pi)) :=
    contDiff_erratum4Density.continuous.continuousOn
  have hk_pos : ∀ x ∈ Set.Icc 0 (2 * Real.pi), 0 < erratum4Stiff x :=
    fun x _ ↦ erratum4Stiff_pos x
  have hρ_pos : ∀ x ∈ Set.Icc 0 (2 * Real.pi), 0 < erratum4Density x :=
    fun x _ ↦ erratum4Density_pos x
  constructor
  · intro c hc
    have hc_abs : ∀ x ∈ Set.Icc 0 (2 * Real.pi),
        |c| < localSoundSpeed erratum4Stiff erratum4Density x := fun x _ ↦ by
      rw [abs_of_nonneg hc.1, localSoundSpeed_erratum4]
      linarith [hc.2, Real.neg_one_le_cos x]
    have hformula := modulatedAcousticMinus_of_impedance_one hL hk_cont hρ_cont hk_pos hρ_pos
      hc_abs (fun x _ ↦ localImpedance_erratum4 x)
    have hnum :
        cellAvg (2 * Real.pi)
            (fun x ↦ localSoundSpeed erratum4Stiff erratum4Density x /
              (localSoundSpeed erratum4Stiff erratum4Density x + c)) =
          cellAvg (2 * Real.pi) (fun x ↦ (2 + Real.cos x) / ((2 + Real.cos x) + c)) :=
      cellAvg_congr_Icc hL.le fun x _ ↦ by rw [localSoundSpeed_erratum4]
    have hden :
        cellAvg (2 * Real.pi)
            (fun x ↦ (localSoundSpeed erratum4Stiff erratum4Density x + c)⁻¹) =
          cellAvg (2 * Real.pi) (fun x ↦ ((2 + Real.cos x) + c)⁻¹) :=
      cellAvg_congr_Icc hL.le fun x _ ↦ by rw [localSoundSpeed_erratum4]
    rw [hnum, hden] at hformula
    refine ⟨hformula, ?_⟩
    rw [hformula, neg_div, neg_le_neg_iff]
    have hsum_cont : ContinuousOn (fun x ↦ (2 + Real.cos x) + c) (Set.Icc 0 (2 * Real.pi)) :=
      (continuousOn_const.fun_add Real.continuous_cos.continuousOn).fun_add continuousOn_const
    have hsum_ne : ∀ x ∈ Set.Icc 0 (2 * Real.pi), (2 + Real.cos x) + c ≠ 0 := fun x _ ↦ by
      linarith [hc.1, Real.neg_one_le_cos x]
    have hden_cont : ContinuousOn (fun x ↦ ((2 + Real.cos x) + c)⁻¹)
        (Set.Icc 0 (2 * Real.pi)) := by
      have hc' := hsum_cont.inv₀ hsum_ne
      rwa [Pi.inv_def] at hc'
    have hden_pos : 0 < cellAvg (2 * Real.pi) (fun x ↦ ((2 + Real.cos x) + c)⁻¹) :=
      cellAvg_pos hL hden_cont
        (fun x _ ↦ inv_pos.2 (by linarith [hc.1, Real.neg_one_le_cos x]))
    have hle_num := cellAvg_mono_on hL.le hden_cont
      (((continuousOn_const (c := (2 : ℝ))).fun_add Real.continuous_cos.continuousOn).div₀
        hsum_cont hsum_ne)
      fun x _ ↦ by
        rw [← one_div]
        exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos x])
          (by linarith [hc.1, Real.neg_one_le_cos x])
    exact (one_le_div hden_pos).2 hle_num
  · have hbound : ∀ᶠ c in 𝓝[<] (1 : ℝ),
        0 ≤ fictitiousAcousticSpeed erratum4Stiff erratum4Density (2 * Real.pi) c ∧
        fictitiousAcousticSpeed erratum4Stiff erratum4Density (2 * Real.pi) c ≤
          6 * Real.pi * Real.sqrt (1 - c) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
      have hc_abs : ∀ x ∈ Set.Icc 0 (2 * Real.pi),
          |c| < localSoundSpeed erratum4Stiff erratum4Density x := fun x _ ↦ by
        rw [abs_of_pos hc.1, localSoundSpeed_erratum4]
        linarith [hc.2, Real.neg_one_le_cos x]
      refine ⟨(fictitiousAcousticSpeed_pos hL hk_cont hρ_cont hk_pos hρ_pos hc_abs).le, ?_⟩
      have hden_ρ :
          cellAvg (2 * Real.pi) (fictitiousDensity erratum4Stiff erratum4Density c) =
            cellAvg (2 * Real.pi) (fun x ↦ (2 + Real.cos x) / ((2 + Real.cos x) ^ 2 - c ^ 2)) :=
        cellAvg_congr_Icc hL.le fun x _ ↦ by
          have himp := localImpedance_erratum4 x
          rw [localImpedance_apply, localSoundSpeed_erratum4] at himp
          rw [fictitiousDensity_apply, localSoundSpeed_erratum4,
            show erratum4Density x * (2 + Real.cos x) ^ 2 =
              (erratum4Density x * (2 + Real.cos x)) * (2 + Real.cos x) by ring,
            himp, one_mul]
      have hden_k :
          cellAvg (2 * Real.pi) (fun x ↦ (fictitiousStiff erratum4Stiff erratum4Density c x)⁻¹) =
            cellAvg (2 * Real.pi) (fun x ↦ (2 + Real.cos x) / ((2 + Real.cos x) ^ 2 - c ^ 2)) :=
        cellAvg_congr_Icc hL.le fun x _ ↦ by
          rw [fictitiousStiff_apply, localSoundSpeed_erratum4, erratum4Stiff_apply]
          have hdiff : (2 + Real.cos x) ^ 2 - c ^ 2 ≠ 0 := by
            have hcos : 1 ≤ 2 + Real.cos x := by linarith [Real.neg_one_le_cos x]
            nlinarith [hc.1, hc.2]
          field_simp [(erratum4Stiff_pos x).ne', hdiff]
      have hf_cont :
          ContinuousOn (fun x ↦ (2 + Real.cos x) / ((2 + Real.cos x) ^ 2 - c ^ 2))
            (Set.Icc 0 (2 * Real.pi)) :=
        (continuousOn_const.fun_add Real.continuous_cos.continuousOn).div₀
          (((continuousOn_const.fun_add Real.continuous_cos.continuousOn).fun_pow 2).fun_sub
            continuousOn_const)
          fun x _ ↦ by
            have hcos : 1 ≤ 2 + Real.cos x := by linarith [Real.neg_one_le_cos x]
            nlinarith [hc.1, hc.2]
      set B := cellAvg (2 * Real.pi) (fun x ↦ (2 + Real.cos x) / ((2 + Real.cos x) ^ 2 - c ^ 2))
      have hB_pos : 0 < B := cellAvg_pos hL hf_cont fun x _ ↦ by
        have hcos : 1 ≤ 2 + Real.cos x := by linarith [Real.neg_one_le_cos x]
        exact div_pos (by linarith) (by nlinarith [hc.1, hc.2])
      have hsHat_eq :
          fictitiousAcousticSpeed erratum4Stiff erratum4Density (2 * Real.pi) c = B⁻¹ := by
        rw [fictitiousAcousticSpeed_apply, hden_ρ, hden_k, ← sq, Real.sqrt_sq hB_pos.le, one_div]
      set δ := Real.sqrt (1 - c)
      have hδ_pos : 0 < δ := Real.sqrt_pos.2 (sub_pos.2 hc.2)
      have hδ_lt_one : δ < 1 := by rw [Real.sqrt_lt' one_pos]; linarith [hc.1]
      have hpi_le : Real.pi + δ ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have hf_int := hf_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hL.le
      have hmono_int :
          ∫ x in Real.pi..(Real.pi + δ), (2 + Real.cos x) / ((2 + Real.cos x) ^ 2 - c ^ 2) ≤
          ∫ x in (0 : ℝ)..(2 * Real.pi), (2 + Real.cos x) / ((2 + Real.cos x) ^ 2 - c ^ 2) :=
        intervalIntegral.integral_mono_interval Real.pi_pos.le (le_add_of_nonneg_right hδ_pos.le)
          hpi_le (MeasureTheory.ae_of_all _ fun x ↦ by
            have hcos : 1 ≤ 2 + Real.cos x := by linarith [Real.neg_one_le_cos x]
            exact div_nonneg (by linarith) (by nlinarith [hc.1, hc.2])) hf_int
      have hsub_int :
          δ / (3 * (1 - c)) ≤
          ∫ x in Real.pi..(Real.pi + δ), (2 + Real.cos x) / ((2 + Real.cos x) ^ 2 - c ^ 2) := by
        have hsub_mono := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hδ_pos.le)
          ((continuousOn_const (c := (1 : ℝ) / (3 * (1 - c)))).intervalIntegrable_of_Icc
            (μ := MeasureTheory.volume) (le_add_of_nonneg_right hδ_pos.le))
          ((hf_cont.mono (Set.Icc_subset_Icc Real.pi_pos.le hpi_le)).intervalIntegrable_of_Icc
            (μ := MeasureTheory.volume) (le_add_of_nonneg_right hδ_pos.le))
          fun x hx ↦ show (1 : ℝ) / (3 * (1 - c)) ≤
              (2 + Real.cos x) / ((2 + Real.cos x) ^ 2 - c ^ 2) by
            have h1cos : 1 + Real.cos x ≤ (x - Real.pi) ^ 2 / 2 := by
              have hcs := Real.cos_sub_pi x
              have hhalf : 1 - Real.cos (x - Real.pi) = 2 * Real.sin ((x - Real.pi) / 2) ^ 2 := by
                have h2 := Real.cos_two_mul ((x - Real.pi) / 2)
                have hsq : Real.cos ((x - Real.pi) / 2) ^ 2 =
                    1 - Real.sin ((x - Real.pi) / 2) ^ 2 := by
                  linarith [Real.sin_sq_add_cos_sq ((x - Real.pi) / 2)]
                have h2' : Real.cos (2 * ((x - Real.pi) / 2)) = Real.cos (x - Real.pi) := by
                  ring_nf
                linarith
              have hsin : Real.sin ((x - Real.pi) / 2) ^ 2 ≤ ((x - Real.pi) / 2) ^ 2 := by
                rw [← sq_abs (Real.sin _), ← sq_abs ((x - Real.pi) / 2)]
                exact sq_le_sq' (le_trans (neg_nonpos.2 (abs_nonneg _)) (abs_nonneg _))
                  Real.abs_sin_le_abs
              linarith
            have hdx_sq : (x - Real.pi) ^ 2 ≤ 1 - c := by
              have h3 : (x - Real.pi) ^ 2 ≤ δ ^ 2 :=
                sq_le_sq' (by linarith [sub_nonneg.2 hx.1]) (sub_le_iff_le_add'.2 hx.2)
              rwa [Real.sq_sqrt (sub_pos.2 hc.2).le] at h3
            have hcos : 1 ≤ 2 + Real.cos x := by linarith [Real.neg_one_le_cos x]
            have hprod_le : (2 + Real.cos x) ^ 2 - c ^ 2 ≤
                (2 * (2 + Real.cos x)) * ((3 / 2 : ℝ) * (1 - c)) := by
              rw [show (2 + Real.cos x) ^ 2 - c ^ 2 =
                (2 + Real.cos x + c) * (2 + Real.cos x - c) by ring]
              exact mul_le_mul (by linarith [hc.2]) (by linarith) (by linarith [hc.2])
                (by linarith [hc.1])
            rw [div_le_div_iff₀ (mul_pos three_pos (sub_pos.2 hc.2))
              (by nlinarith [hc.1, hc.2])]
            linarith
        simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hsub_mono
        linarith [show δ / (3 * (1 - c)) = δ * (1 / (3 * (1 - c))) by ring]
      have hB_ge : (6 * Real.pi * δ)⁻¹ ≤ B := by
        have hδ_sq : δ ^ 2 = 1 - c := Real.sq_sqrt (sub_pos.2 hc.2).le
        have h1 : (6 * Real.pi * δ)⁻¹ = (2 * Real.pi)⁻¹ * (δ / (3 * (1 - c))) := by
          rw [← hδ_sq]; field_simp [Real.pi_pos.ne', hδ_pos.ne']; ring
        rw [h1, show B = (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi),
            (2 + Real.cos x) / ((2 + Real.cos x) ^ 2 - c ^ 2) by
          dsimp only [B]; rw [cellAvg_apply]]
        exact mul_le_mul_of_nonneg_left (hsub_int.trans hmono_int) (inv_nonneg.2 hL.le)
      rw [hsHat_eq]
      exact (inv_anti₀ (inv_pos.2 (mul_pos (mul_pos (by norm_num) Real.pi_pos) hδ_pos))
        hB_ge).trans_eq (inv_inv _)
    refine squeeze_zero' (hbound.mono fun _ hc ↦ hc.1) (hbound.mono fun _ hc ↦ hc.2) ?_
    have hcont : Continuous (fun c : ℝ ↦ 6 * Real.pi * Real.sqrt (1 - c)) :=
      continuous_const.fun_mul ((continuous_const.fun_sub continuous_id).sqrt)
    simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds

end CriticalSpeedAndErratum4

end

end Papers.arxiv_2211_06294
