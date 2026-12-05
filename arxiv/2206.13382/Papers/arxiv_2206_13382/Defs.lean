module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Lin, Jinhong Yuan, "Multicarrier
   Modulation on Delay-Doppler Plane: Achieving Orthogonality with Fine Resolutions",
   arXiv:2206.13382 (v1), https://arxiv.org/abs/2206.13382. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

/-!
# Delay-Doppler Grids and Square-Root Nyquist Pulses for ODDM

System parameters, delay-Doppler channel paths, time-frequency (TF) and delay-Doppler (DD) plane
resolution grids, and the time-symmetric real-valued square-root Nyquist pulse specification from
Section II of Hai Lin and Jinhong Yuan, *Multicarrier Modulation on Delay-Doppler Plane: Achieving
Orthogonality with Fine Resolutions* (`arXiv:2206.13382v1`).

## Main definitions

- `DDSystemParams`: positive system dimensions `(M, N, Q)` with `2 * Q < M` and symbol period
  `T > 0`.
- `DDChannelPath`: doubly-selective path `(h_p, l_p, k_p)` with complex gain `h_p`, integer delay
  tap `l_p`, and integer Doppler tap `k_p` (Section II-A, eq. (1)).
- `DDSystemParams.delayRes`, `DDSystemParams.dopplerRes`, `DDSystemParams.bandwidth`: delay
  resolution `T / M`, Doppler resolution `1 / (N * T)`, and signal bandwidth `M / T`.
- `DDSystemParams.tfGrid`, `DDSystemParams.ddGrid`: coarse TF plane grid `Π` and fine DD plane
  grid `Γ` (Section II-A).
- `SqrtNyquistPulse`: real-valued, time-symmetric, compactly supported square-root Nyquist pulse
  `a : ℝ → ℝ` with duration `2 * Q * (T / M)` and energy `1 / N` (Section II-C).
- `SqrtNyquistPulse.rect`: canonical rectangular square-root Nyquist pulse witness.

## Source correspondence

From `icc2022_CR.tex` (`arXiv:2206.13382v1`):
- Section II-A, eq. (1) (`icc2022_CR.tex:470-489`): `DDSystemParams`, `DDChannelPath`,
  `delayRes`, `dopplerRes`, `tfGrid`, `ddGrid`, `tfGrid_cell_area`, `ddGrid_cell_area`.
- Section II-B (`icc2022_CR.tex:490-512`): `ddGrid_cell_area` (`1 / (M * N)`).
- Section II-C (`icc2022_CR.tex:530-532`): `SqrtNyquistPulse`, `SqrtNyquistPulse.rect`.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2206_13382

/-- System parameters for Orthogonal Delay-Doppler Division Multiplexing (ODDM):
`M` delay bins (subsymbols per symbol period `T`), `N` Doppler subcarriers (subframes),
pulse half-support parameter `Q` satisfying `2 * Q < M`, and symbol period `T > 0`. -/
structure DDSystemParams where
  /-- Number of delay bins (staggered symbols per period `T`). -/
  M : ℕ
  /-- Number of Doppler subcarriers (periods of length `T` per frame). -/
  N : ℕ
  /-- Half-duration parameter of the square-root Nyquist pulse in units of `T / M`. -/
  Q : ℕ
  /-- Fundamental OFDM symbol period `T > 0`. -/
  T : ℝ
  /-- Positivity of `M`. -/
  hM : 0 < M
  /-- Positivity of `N`. -/
  hN : 0 < N
  /-- Positivity of `Q`. -/
  hQ : 0 < Q
  /-- Pulse support condition `2 * Q < M` (Section II-C, `Q ≪ M / 2`). -/
  hQM : 2 * Q < M
  /-- Positivity of symbol period `T`. -/
  hT : 0 < T

/-- Single delay-Doppler channel propagation path `(h_p, l_p, k_p)` with complex gain `h_p`,
integer delay tap `l_p ≥ 0` in units of `T / M`, and integer Doppler tap `k_p ∈ ℤ` in units
of `1 / (N * T)` (Section II-A, eq. (1), `icc2022_CR.tex:473-477`). -/
@[ext]
structure DDChannelPath where
  /-- Complex path attenuation gain `h_p`. -/
  h : ℂ
  /-- Normalized integer delay tap `l_p` in units of `T / M`. -/
  l : ℕ
  /-- Normalized integer Doppler tap `k_p` in units of `1 / (N * T)`. -/
  k : ℤ

namespace DDSystemParams

/-- Delay resolution `Δτ = T / M` (Section II-A). -/
def delayRes (P : DDSystemParams) : ℝ :=
  P.T / (P.M : ℝ)

theorem delayRes_def (P : DDSystemParams) : P.delayRes = P.T / (P.M : ℝ) := by
  unfold delayRes; rfl

/-- Doppler resolution `Δν = 1 / (N * T)` (Section II-A). -/
def dopplerRes (P : DDSystemParams) : ℝ :=
  1 / ((P.N : ℝ) * P.T)

theorem dopplerRes_def (P : DDSystemParams) : P.dopplerRes = 1 / ((P.N : ℝ) * P.T) := by
  unfold dopplerRes; rfl

/-- Total signal bandwidth `B₀ = M / T` (Section II-A). -/
def bandwidth (P : DDSystemParams) : ℝ :=
  (P.M : ℝ) / P.T

theorem bandwidth_def (P : DDSystemParams) : P.bandwidth = (P.M : ℝ) / P.T := by
  unfold bandwidth; rfl

/-- Total frame duration `T₀ = N * T` (Section II-A). -/
def frameDuration (P : DDSystemParams) : ℝ :=
  (P.N : ℝ) * P.T

theorem frameDuration_def (P : DDSystemParams) : P.frameDuration = (P.N : ℝ) * P.T := by
  unfold frameDuration; rfl

lemma M_pos_real (P : DDSystemParams) : (0 : ℝ) < P.M :=
  Nat.cast_pos.mpr P.hM

lemma N_pos_real (P : DDSystemParams) : (0 : ℝ) < P.N :=
  Nat.cast_pos.mpr P.hN

lemma Q_pos_real (P : DDSystemParams) : (0 : ℝ) < P.Q :=
  Nat.cast_pos.mpr P.hQ

lemma M_ne_zero (P : DDSystemParams) : (P.M : ℝ) ≠ 0 :=
  P.M_pos_real.ne'

lemma N_ne_zero (P : DDSystemParams) : (P.N : ℝ) ≠ 0 :=
  P.N_pos_real.ne'

lemma T_ne_zero (P : DDSystemParams) : P.T ≠ 0 :=
  P.hT.ne'

lemma delayRes_pos (P : DDSystemParams) : 0 < P.delayRes := by
  rw [delayRes_def]; exact div_pos P.hT P.M_pos_real

lemma dopplerRes_pos (P : DDSystemParams) : 0 < P.dopplerRes := by
  rw [dopplerRes_def]; exact one_div_pos.mpr (mul_pos P.N_pos_real P.hT)

lemma bandwidth_pos (P : DDSystemParams) : 0 < P.bandwidth := by
  rw [bandwidth_def]; exact div_pos P.M_pos_real P.hT

lemma frameDuration_pos (P : DDSystemParams) : 0 < P.frameDuration := by
  rw [frameDuration_def]; exact mul_pos P.N_pos_real P.hT

/-- Degrees of freedom `B₀ * T₀ = M * N` (Section IV). -/
theorem bandwidth_mul_frameDuration (P : DDSystemParams) :
    P.bandwidth * P.frameDuration = (P.M : ℝ) * (P.N : ℝ) := by
  rw [bandwidth_def, frameDuration_def]
  field_simp [P.T_ne_zero]

/-- Time-frequency (TF) plane grid `Π = { (n' * T, m' * (1 / T)) }` (Section II-A). -/
def tfGrid (P : DDSystemParams) : Set (ℝ × ℝ) :=
  {p | ∃ (n' : Fin P.N) (m' : Fin P.M), p = ((n' : ℝ) * P.T, (m' : ℝ) * (1 / P.T))}

theorem tfGrid_def (P : DDSystemParams) :
    P.tfGrid =
      {p | ∃ (n' : Fin P.N) (m' : Fin P.M),
        p = ((n' : ℝ) * P.T, (m' : ℝ) * (1 / P.T))} := by
  unfold tfGrid; rfl

/-- Delay-Doppler (DD) plane grid `Γ = { (m * (T / M), n * (1 / (N * T))) }` (Section II-A). -/
def ddGrid (P : DDSystemParams) : Set (ℝ × ℝ) :=
  {p | ∃ (m : Fin P.M) (n : Fin P.N), p = ((m : ℝ) * P.delayRes, (n : ℝ) * P.dopplerRes)}

theorem ddGrid_def (P : DDSystemParams) :
    P.ddGrid =
      {p | ∃ (m : Fin P.M) (n : Fin P.N), p = ((m : ℝ) * P.delayRes, (n : ℝ) * P.dopplerRes)} := by
  unfold ddGrid; rfl

/-- Each coarse TF grid cell has unit area `T * (1 / T) = 1` (Section II-B). -/
theorem tfGrid_cell_area (P : DDSystemParams) : P.T * (1 / P.T) = 1 :=
  mul_one_div_cancel P.T_ne_zero

/-- Each fine DD grid cell has area `(T / M) * (1 / (N * T)) = 1 / (M * N)` (Section II-B). -/
theorem ddGrid_cell_area (P : DDSystemParams) :
    P.delayRes * P.dopplerRes = 1 / ((P.M : ℝ) * (P.N : ℝ)) := by
  rw [delayRes_def, dopplerRes_def]
  field_simp [P.M_ne_zero, P.N_ne_zero, P.T_ne_zero]

/-- Total area occupied by `M * N` DD grid cells is `(M * N) * (1 / (M * N)) = 1` (Section IV). -/
theorem ddGrid_total_area (P : DDSystemParams) :
    ((P.M : ℝ) * (P.N : ℝ)) * (P.delayRes * P.dopplerRes) = 1 := by
  rw [ddGrid_cell_area]
  field_simp [P.M_ne_zero, P.N_ne_zero]

/-- Relation `(M : ℝ) * delayRes = T`. -/
lemma natCast_M_mul_delayRes (P : DDSystemParams) : (P.M : ℝ) * P.delayRes = P.T := by
  rw [delayRes_def]
  field_simp [P.M_ne_zero]

/-- Relation `(N : ℝ) * T * dopplerRes = 1`. -/
lemma frameDuration_mul_dopplerRes (P : DDSystemParams) :
    (P.N : ℝ) * P.T * P.dopplerRes = 1 := by
  rw [dopplerRes_def]
  field_simp [P.N_ne_zero, P.T_ne_zero]

/-- Relation `delayRes * dopplerRes = 1 / (M * N)` written with `inv`. -/
lemma delayRes_mul_dopplerRes_eq_inv (P : DDSystemParams) :
    P.delayRes * P.dopplerRes = ((P.M : ℝ) * (P.N : ℝ))⁻¹ := by
  rw [ddGrid_cell_area, one_div]

end DDSystemParams

/-- A time-symmetric real-valued square-root Nyquist pulse `a(t)` with half-support `Q * (T / M)`
and total energy `1 / N` (Section II-C, `icc2022_CR.tex:530-532`). -/
structure SqrtNyquistPulse (P : DDSystemParams) where
  /-- Waveform `a : ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- Integrability of `a` with respect to Lebesgue measure. -/
  integrable : Integrable toFun volume
  /-- Square-integrability (`L²`) of `a` with respect to Lebesgue measure. -/
  memLp_two : MemLp toFun 2 volume
  /-- Time symmetry `a(-t) = a(t)`. -/
  even : ∀ t : ℝ, toFun (-t) = toFun t
  /-- Compact support contained in `[-Q * (T / M), Q * (T / M)]`. -/
  support_subset : ∀ t : ℝ, P.Q * P.delayRes < |t| → toFun t = 0
  /-- Energy normalization `∫ |a(t)|² dt = 1 / N`. -/
  energy : ∫ t : ℝ, (toFun t) ^ 2 = 1 / (P.N : ℝ)
  /-- Square-root Nyquist orthogonality at integer multiples of `T / M`. -/
  nyquist_orth : ∀ m : ℤ,
    ∫ t : ℝ, toFun t * toFun (t - (m : ℝ) * P.delayRes) =
      if m = 0 then 1 / (P.N : ℝ) else 0

instance instCoeFunSqrtNyquistPulse (P : DDSystemParams) :
    CoeFun (SqrtNyquistPulse P) (fun _ ↦ ℝ → ℝ) where
  coe := SqrtNyquistPulse.toFun

namespace SqrtNyquistPulse

@[simp]
theorem coe_mk (P : DDSystemParams) (f : ℝ → ℝ) (hint hlp heven hsupp henergy horth) :
    ((⟨f, hint, hlp, heven, hsupp, henergy, horth⟩ : SqrtNyquistPulse P) : ℝ → ℝ) = f := rfl

theorem neg_apply {P : DDSystemParams} (a : SqrtNyquistPulse P) (t : ℝ) : a (-t) = a t :=
  a.even t

theorem eq_zero_of_abs_gt {P : DDSystemParams} (a : SqrtNyquistPulse P) {t : ℝ}
    (ht : P.Q * P.delayRes < |t|) : a t = 0 :=
  a.support_subset t ht

theorem eq_zero_of_lt_neg {P : DDSystemParams} (a : SqrtNyquistPulse P) {t : ℝ}
    (ht : t < -(P.Q * P.delayRes)) : a t = 0 := by
  apply a.eq_zero_of_abs_gt
  rw [abs_of_neg (by linarith [mul_pos P.Q_pos_real P.delayRes_pos])]
  linarith

theorem eq_zero_of_gt {P : DDSystemParams} (a : SqrtNyquistPulse P) {t : ℝ}
    (ht : P.Q * P.delayRes < t) : a t = 0 := by
  apply a.eq_zero_of_abs_gt
  rw [abs_of_pos (by linarith [mul_pos P.Q_pos_real P.delayRes_pos])]
  exact ht

theorem integral_sq_eq {P : DDSystemParams} (a : SqrtNyquistPulse P) :
    ∫ t : ℝ, (a t) ^ 2 = 1 / (P.N : ℝ) :=
  a.energy

theorem integral_mul_shift {P : DDSystemParams} (a : SqrtNyquistPulse P) (m : ℤ) :
    ∫ t : ℝ, a t * a (t - (m : ℝ) * P.delayRes) = if m = 0 then 1 / (P.N : ℝ) else 0 :=
  a.nyquist_orth m

/-- Integrability of the shifted product `t ↦ a(t) * a(t - τ)` for any `τ : ℝ`. -/
lemma integrable_mul_shift {P : DDSystemParams} (a : SqrtNyquistPulse P) (τ : ℝ) :
    Integrable (fun t : ℝ ↦ a t * a (t - τ)) volume := by
  have hshift : MemLp (fun t : ℝ ↦ a (t - τ)) 2 volume :=
    a.memLp_two.comp_measurePreserving (measurePreserving_sub_right volume τ)
  exact a.memLp_two.integrable_mul hshift

/-- Canonical normalized rectangular square-root Nyquist pulse
`a(t) = (1 / √(N * (T / M))) * 1_{[-T/(2M), T/(2M)]}(t)`, showing `SqrtNyquistPulse P` is
nonempty for every `P : DDSystemParams`. -/
def rect (P : DDSystemParams) : SqrtNyquistPulse P where
  toFun := Set.indicator (Set.Icc (-(P.delayRes / 2)) (P.delayRes / 2))
    (fun _ ↦ 1 / Real.sqrt ((P.N : ℝ) * P.delayRes))
  integrable := by
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  memLp_two :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet
      (1 / Real.sqrt ((P.N : ℝ) * P.delayRes)) (Or.inr measure_Icc_lt_top.ne)
  even := by
    intro t
    by_cases ht : t ∈ Set.Icc (-(P.delayRes / 2)) (P.delayRes / 2)
    · have hneg : -t ∈ Set.Icc (-(P.delayRes / 2)) (P.delayRes / 2) := by
        simp only [Set.mem_Icc] at ht ⊢
        constructor <;> linarith
      simp [ht, hneg]
    · have hneg : -t ∉ Set.Icc (-(P.delayRes / 2)) (P.delayRes / 2) := by
        simp only [Set.mem_Icc, not_and_or, not_le] at ht ⊢
        rcases ht with h1 | h2
        · right; linarith
        · left; linarith
      simp [ht, hneg]
  support_subset := by
    intro t ht
    have hQ1 : (1 : ℝ) ≤ P.Q := Nat.one_le_cast.mpr P.hQ
    have hΔ : 0 < P.delayRes := P.delayRes_pos
    have hhalf : P.delayRes / 2 < P.Q * P.delayRes := by nlinarith
    have hnot : t ∉ Set.Icc (-(P.delayRes / 2)) (P.delayRes / 2) := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le]
      rcases lt_abs.mp ht with hpos | hneg
      · right; linarith
      · left; linarith
    simp [hnot]
  energy := by
    have hΔ : 0 < P.delayRes := P.delayRes_pos
    have hN : (0 : ℝ) < P.N := P.N_pos_real
    have hNΔ : 0 < (P.N : ℝ) * P.delayRes := mul_pos hN hΔ
    have hsq : ∀ t : ℝ,
        (Set.indicator (Set.Icc (-(P.delayRes / 2)) (P.delayRes / 2))
          (fun _ ↦ 1 / Real.sqrt ((P.N : ℝ) * P.delayRes)) t) ^ 2 =
        Set.indicator (Set.Icc (-(P.delayRes / 2)) (P.delayRes / 2))
          (fun _ ↦ 1 / ((P.N : ℝ) * P.delayRes)) t := by
      intro t
      by_cases ht : t ∈ Set.Icc (-(P.delayRes / 2)) (P.delayRes / 2)
      · simp only [ht, Set.indicator_of_mem, one_div, inv_pow, Real.sq_sqrt hNΔ.le]
      · simp [ht]
    simp_rw [hsq]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    have hlen : P.delayRes / 2 - -(P.delayRes / 2) = P.delayRes := by ring
    rw [hlen]
    field_simp [hN.ne', hΔ.ne']
  nyquist_orth := by
    intro m
    have hΔ : 0 < P.delayRes := P.delayRes_pos
    have hN : (0 : ℝ) < P.N := P.N_pos_real
    have hNΔ : 0 < (P.N : ℝ) * P.delayRes := mul_pos hN hΔ
    by_cases hm : m = 0
    · subst hm
      simp only [Int.cast_zero, zero_mul, sub_zero, ↓reduceIte]
      have hsq : ∀ t : ℝ,
          Set.indicator (Set.Icc (-(P.delayRes / 2)) (P.delayRes / 2))
            (fun _ ↦ 1 / Real.sqrt ((P.N : ℝ) * P.delayRes)) t *
          Set.indicator (Set.Icc (-(P.delayRes / 2)) (P.delayRes / 2))
            (fun _ ↦ 1 / Real.sqrt ((P.N : ℝ) * P.delayRes)) t =
          Set.indicator (Set.Icc (-(P.delayRes / 2)) (P.delayRes / 2))
            (fun _ ↦ 1 / ((P.N : ℝ) * P.delayRes)) t := by
        intro t
        by_cases ht : t ∈ Set.Icc (-(P.delayRes / 2)) (P.delayRes / 2)
        · simp only [ht, Set.indicator_of_mem, one_div, ← sq, inv_pow, Real.sq_sqrt hNΔ.le]
        · simp [ht]
      simp_rw [hsq]
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      have hlen : P.delayRes / 2 - -(P.delayRes / 2) = P.delayRes := by ring
      rw [hlen]
      field_simp [hN.ne', hΔ.ne']
    · simp only [hm, ↓reduceIte]
      have hae : (fun t : ℝ ↦
          Set.indicator (Set.Icc (-(P.delayRes / 2)) (P.delayRes / 2))
            (fun _ ↦ 1 / Real.sqrt ((P.N : ℝ) * P.delayRes)) t *
          Set.indicator (Set.Icc (-(P.delayRes / 2)) (P.delayRes / 2))
            (fun _ ↦ 1 / Real.sqrt ((P.N : ℝ) * P.delayRes)) (t - (m : ℝ) * P.delayRes)) =ᵐ[volume]
          0 := by
        have hne : ({-(P.delayRes / 2), P.delayRes / 2} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]
          exact (Set.toFinite _).measure_zero volume
        filter_upwards [hne] with t ht
        simp only [Pi.zero_apply, mul_eq_zero]
        by_cases ht1 : t ∈ Set.Icc (-(P.delayRes / 2)) (P.delayRes / 2)
        · right
          have ht_open : -(P.delayRes / 2) < t ∧ t < P.delayRes / 2 := by
            simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
              not_or] at ht
            exact ⟨lt_of_le_of_ne ht1.1 (Ne.symm ht.1), lt_of_le_of_ne ht1.2 ht.2⟩
          have ht2 : t - (m : ℝ) * P.delayRes ∉
              Set.Icc (-(P.delayRes / 2)) (P.delayRes / 2) := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le]
            rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
            · have hm_le : (m : ℝ) ≤ ((-1 : ℤ) : ℝ) :=
                Int.cast_le.mpr (Int.le_sub_one_of_lt hm_neg)
              push_cast at hm_le
              right; nlinarith
            · have hm_ge : ((1 : ℤ) : ℝ) ≤ (m : ℝ) :=
                Int.cast_le.mpr (Int.add_one_le_of_lt hm_pos)
              push_cast at hm_ge
              left; nlinarith
          simp [ht2]
        · left; simp [ht1]
      rw [integral_congr_ae hae]
      exact integral_zero ℝ ℝ

theorem rect_def (P : DDSystemParams) :
    (rect P : ℝ → ℝ) =
      Set.indicator (Set.Icc (-(P.delayRes / 2)) (P.delayRes / 2))
        (fun _ ↦ 1 / Real.sqrt ((P.N : ℝ) * P.delayRes)) := by
  unfold rect; rfl

theorem rect_apply (P : DDSystemParams) (t : ℝ) :
    rect P t =
      Set.indicator (Set.Icc (-(P.delayRes / 2)) (P.delayRes / 2))
        (fun _ ↦ 1 / Real.sqrt ((P.N : ℝ) * P.delayRes)) t := by
  unfold rect; rfl

end SqrtNyquistPulse

end Papers.arxiv_2206_13382
end
end
