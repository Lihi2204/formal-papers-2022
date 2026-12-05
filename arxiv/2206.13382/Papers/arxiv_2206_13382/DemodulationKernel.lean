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

public import Papers.arxiv_2206_13382.Defs
public import Papers.arxiv_2206_13382.PulseOrthogonality
public import Papers.arxiv_2206_13382.ChannelMatrix

/-!
# ODDM Received Signal, Matched Filter, and Path Kernel Integrals

Continuous-time doubly-selective received waveform `y(t)` (eq. (6)), ODDM matched filter
`Y(m, n)` (eq. (7) LHS), Doppler wrap-around factor and its `O(Q / M)` approximation bound,
single-symbol matched-filter kernel integrals, and cross-delay vanishing lemmas from Section III-A
of Hai Lin and Jinhong Yuan, *Multicarrier Modulation on Delay-Doppler Plane: Achieving
Orthogonality with Fine Resolutions* (`arXiv:2206.13382v1`).

## Main definitions

- `ddReceivedSignal`: continuous-time received ODDM waveform `y(t)` (eq. (6)).
- `ddMatchedFilter`: matched-filter demodulator output `Y(m, n)` (eq. (7) LHS).
- `dopplerWrapFactor`: Doppler wrap-around factor `N ∫ a(τ)^2 e^{j 2π r τ / T} dτ` (equal to `1`
  when `r = 0`).
- `ddPathKernelIntegral`: single-symbol matched-filter kernel integral for `(m', n')` at `(m, n)`.

## Main theorems

- `ddMatchedFilter_zero`, `ddMatchedFilter_add`: zero and additivity of the matched filter.
- `dopplerWrapFactor_zero`, `norm_dopplerWrapFactor_sub_one_le`: unit value at `r = 0` and
  quantitative bound `‖dopplerWrapFactor P a r - 1‖ ≤ 2π |r| Q / M`.
- `ddPathKernelIntegral_eq_ambiguity_of_le`, `ddPathKernelIntegral_of_le_eq`,
  `ddPathKernelIntegral_of_lt_eq`: exact interior (`m' = m - l`) and CP wrap-around
  (`m' = m + M - l`) single-symbol matched-filter evaluations.
- `cpPulseTrain_mul_pulseTrain_ae_zero`, `ddPathKernelIntegral_eq_zero_of_separated`,
  `ddPathKernelIntegral_eq_zero_of_doppler_match_ne`,
  `ddPathKernelIntegral_eq_zero_of_not_dvd_of_tail_ge`: cross-delay vanishing lemmas.

## Source correspondence

From `icc2022_CR.tex` (`arXiv:2206.13382v1`):
- Section III-A, eq. (6) (`icc2022_CR.tex:585-589`): `ddReceivedSignal`.
- Section III-A, eq. (7) (`icc2022_CR.tex:592-599`): `ddMatchedFilter`, `dopplerWrapFactor`,
  `ddPathKernelIntegral_of_le_eq`, `ddPathKernelIntegral_of_lt_eq`.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2206_13382

/-! ### 1. Received Signal Model `ddReceivedSignal` (eq. (6)) -/

/-- Received continuous-time ODDM signal `y(t)` after passing through a doubly-selective DD
channel with paths `paths` and additive noise `z(t)` (Section III-A, eq. (6),
`icc2022_CR.tex:585-589`). -/
def ddReceivedSignal (P : DDSystemParams) (ucp : ℝ → ℝ) (X : Fin P.M → Fin P.N → ℂ)
    (paths : List DDChannelPath) (z : ℝ → ℂ) (t : ℝ) : ℂ :=
  (paths.map fun p ↦
    ∑ m' : Fin P.M, ∑ n' : Fin P.N,
      p.h * X m' n' *
        (ucp (t - (((m' : ℤ) + (p.l : ℤ) : ℤ) : ℝ) * P.delayRes) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((n' : ℝ) + (p.k : ℝ)) *
            (t - (((m' : ℤ) + (p.l : ℤ) : ℤ) : ℝ) * P.delayRes)) /
            ((P.N : ℝ) * P.T))) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((p.k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ))))).sum + z t

theorem ddReceivedSignal_def (P : DDSystemParams) (ucp : ℝ → ℝ) (X : Fin P.M → Fin P.N → ℂ)
    (paths : List DDChannelPath) (z : ℝ → ℂ) :
    ddReceivedSignal P ucp X paths z = fun t : ℝ ↦
      (paths.map fun p ↦
        ∑ m' : Fin P.M, ∑ n' : Fin P.N,
          p.h * X m' n' *
            (ucp (t - (((m' : ℤ) + (p.l : ℤ) : ℤ) : ℝ) * P.delayRes) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((((n' : ℝ) + (p.k : ℝ)) *
                (t - (((m' : ℤ) + (p.l : ℤ) : ℤ) : ℝ) * P.delayRes)) /
                ((P.N : ℝ) * P.T))) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((p.k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ))))).sum + z t := by
  unfold ddReceivedSignal; rfl

@[simp]
theorem ddReceivedSignal_apply (P : DDSystemParams) (ucp : ℝ → ℝ) (X : Fin P.M → Fin P.N → ℂ)
    (paths : List DDChannelPath) (z : ℝ → ℂ) (t : ℝ) :
    ddReceivedSignal P ucp X paths z t =
      (paths.map fun p ↦
        ∑ m' : Fin P.M, ∑ n' : Fin P.N,
          p.h * X m' n' *
            (ucp (t - (((m' : ℤ) + (p.l : ℤ) : ℤ) : ℝ) * P.delayRes) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((((n' : ℝ) + (p.k : ℝ)) *
                (t - (((m' : ℤ) + (p.l : ℤ) : ℤ) : ℝ) * P.delayRes)) /
                ((P.N : ℝ) * P.T))) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((p.k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ))))).sum + z t := by
  unfold ddReceivedSignal; rfl

/-! ### 2. Matched Filter `ddMatchedFilter` and Linearity (eq. (7) LHS) -/

/-- Matched filter output `Y(m, n) = ∫ y(t) u(t - m (T / M)) e^{-j 2π n (t - m (T / M)) / (N T)} dt`
at delay bin `m` and Doppler bin `n` (Section III-A, eq. (7), `icc2022_CR.tex:592`). -/
def ddMatchedFilter (P : DDSystemParams) (u : ℝ → ℝ) (y : ℝ → ℂ)
    (m : Fin P.M) (n : Fin P.N) : ℂ :=
  ∫ t : ℝ, y t * (u (t - (m : ℝ) * P.delayRes) : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I *
      (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))

theorem ddMatchedFilter_def (P : DDSystemParams) (u : ℝ → ℝ) (y : ℝ → ℂ)
    (m : Fin P.M) (n : Fin P.N) :
    ddMatchedFilter P u y m n =
      ∫ t : ℝ, y t * (u (t - (m : ℝ) * P.delayRes) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) := by
  unfold ddMatchedFilter; rfl

@[simp]
theorem ddMatchedFilter_apply (P : DDSystemParams) (u : ℝ → ℝ) (y : ℝ → ℂ)
    (m : Fin P.M) (n : Fin P.N) :
    ddMatchedFilter P u y m n =
      ∫ t : ℝ, y t * (u (t - (m : ℝ) * P.delayRes) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) := by
  unfold ddMatchedFilter; rfl

theorem ddMatchedFilter_zero (P : DDSystemParams) (u : ℝ → ℝ) (m : Fin P.M) (n : Fin P.N) :
    ddMatchedFilter P u 0 m n = 0 := by
  simp

/-- Additivity of the matched filter `ddMatchedFilter` on integrable signal components. -/
theorem ddMatchedFilter_add (P : DDSystemParams) (u : ℝ → ℝ) (y₁ y₂ : ℝ → ℂ)
    (m : Fin P.M) (n : Fin P.N)
    (hy₁ : Integrable (fun t : ℝ ↦ y₁ t * (u (t - (m : ℝ) * P.delayRes) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I *
        (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))) volume)
    (hy₂ : Integrable (fun t : ℝ ↦ y₂ t * (u (t - (m : ℝ) * P.delayRes) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I *
        (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))) volume) :
    ddMatchedFilter P u (fun t ↦ y₁ t + y₂ t) m n =
      ddMatchedFilter P u y₁ m n + ddMatchedFilter P u y₂ m n := by
  rw [ddMatchedFilter_def, ddMatchedFilter_def, ddMatchedFilter_def, ← integral_add hy₁ hy₂]
  exact integral_congr_ae (.of_forall fun _ ↦ by ring)

private lemma norm_exp_imag_eq_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

private lemma norm_exp_two_pi_I_mul_real (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  have ha : 2 * Real.pi * Complex.I * (x : ℂ) = (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [ha, norm_exp_imag_eq_one]

private lemma norm_exp_neg_two_pi_I_mul_real (x : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  have ha : -2 * Real.pi * Complex.I * (x : ℂ) = (((-2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [ha, norm_exp_imag_eq_one]

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 =
      (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h
      have hcs := Real.cos_sq_add_sin_sq (θ / 2)
      linarith
    have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h := Real.sin_two_mul (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rwa [h2] at h
    have hcs := Real.cos_sq_add_sin_sq (θ / 2)
    have habs2 : |Real.sin (θ / 2)| ^ 2 = (Real.sin (θ / 2)) ^ 2 := sq_abs _
    rw [hcos, hsin2]
    linear_combination 4 * (Real.sin (θ / 2)) ^ 2 * hcs - 4 * habs2
  have hnonneg1 : 0 ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ := norm_nonneg _
  have hnonneg2 : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
  have heq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
    nlinarith
  rw [heq]
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_two] at hsin
  linarith

lemma integrable_memLp_two_mul_pulseTrain_exp {P : DDSystemParams}
    (a : SqrtNyquistPulse P) {z : ℝ → ℂ} (hz : MemLp z 2 volume)
    (m : Fin P.M) (n : Fin P.N) :
    Integrable (fun t : ℝ ↦ z t * (pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I *
        (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))) volume := by
  have hu : MemLp (fun t : ℝ ↦ pulseTrain P a (t - (m : ℝ) * P.delayRes)) 2 volume :=
    (pulseTrain_memLp_two a).comp_measurePreserving
      (measurePreserving_sub_right volume ((m : ℝ) * P.delayRes))
  have huc : MemLp (fun t : ℝ ↦ (pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℂ)) 2 volume :=
    hu.ofReal
  have hexp_meas : AEStronglyMeasurable (fun t : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I *
        (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))) volume :=
    (by continuity : Continuous _).aestronglyMeasurable
  refine ((hz.integrable_mul huc).bdd_mul (c := (1 : ℝ)) hexp_meas (.of_forall fun t ↦ ?_)).congr
    (.of_forall fun t ↦ by dsimp only [Pi.mul_apply]; ring)
  simpa [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub] using
    (norm_exp_neg_two_pi_I_mul_real (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))).le

/-! ### 3. Doppler Wrap-Around Factor and Single-Symbol Matched-Filter Kernel -/

/-- Doppler wrap-around factor `N ∫ a(τ)^2 e^{j 2π r τ / T} dτ` arising when the shifted
Doppler index `n - k` wraps modulo `N` by `r` multiples of `N` (equal to `1` when `r = 0`). -/
def dopplerWrapFactor (P : DDSystemParams) (a : ℝ → ℝ) (r : ℤ) : ℂ :=
  (P.N : ℂ) * ∫ τ : ℝ, ((a τ : ℂ) ^ 2) *
    Complex.exp (2 * Real.pi * Complex.I * (((r : ℝ) * τ) / P.T))

theorem dopplerWrapFactor_def (P : DDSystemParams) (a : ℝ → ℝ) (r : ℤ) :
    dopplerWrapFactor P a r =
      (P.N : ℂ) * ∫ τ : ℝ, ((a τ : ℂ) ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * (((r : ℝ) * τ) / P.T)) := by
  unfold dopplerWrapFactor; rfl

@[simp]
theorem dopplerWrapFactor_apply (P : DDSystemParams) (a : ℝ → ℝ) (r : ℤ) :
    dopplerWrapFactor P a r =
      (P.N : ℂ) * ∫ τ : ℝ, ((a τ : ℂ) ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * (((r : ℝ) * τ) / P.T)) := by
  unfold dopplerWrapFactor; rfl

theorem dopplerWrapFactor_zero (P : DDSystemParams) (a : SqrtNyquistPulse P) :
    dopplerWrapFactor P a 0 = 1 := by
  rw [dopplerWrapFactor_def]
  push_cast
  simp only [zero_mul, zero_div, mul_zero, Complex.exp_zero, mul_one]
  have h1 : ∀ τ : ℝ, ((a τ : ℂ) ^ 2) = (((a τ) ^ 2 : ℝ) : ℂ) := fun τ ↦ by push_cast; rfl
  simp_rw [h1]
  have hreal : (∫ τ : ℝ, (((a τ) ^ 2 : ℝ) : ℂ)) = ((∫ τ : ℝ, (a τ) ^ 2 : ℝ) : ℂ) :=
    integral_ofReal
  rw [hreal, a.energy]
  have hN : (P.N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.hN.ne'
  push_cast; field_simp [hN]

/-- Quantitative `O(Q / M)` bound on `dopplerWrapFactor P a r - 1`, explaining why the
wrap-around factor is close to `1` in the `Q ≪ M / 2` regime (`icc2022_CR.tex:593`). -/
theorem norm_dopplerWrapFactor_sub_one_le {P : DDSystemParams} (a : SqrtNyquistPulse P)
    (r : ℤ) :
    ‖dopplerWrapFactor P a r - 1‖ ≤
      2 * Real.pi * (|r| : ℝ) * (P.Q : ℝ) / (P.M : ℝ) := by
  have hsq_int : Integrable (fun τ : ℝ ↦ (a τ) ^ 2) volume := by
    simpa [sq] using a.integrable_mul_shift 0
  have hsq_c : Integrable (fun τ : ℝ ↦ ((a τ : ℂ) ^ 2)) volume := by
    simpa [Complex.ofReal_pow] using hsq_int.ofReal (𝕜 := ℂ)
  have hexp_int : Integrable (fun τ : ℝ ↦ ((a τ : ℂ) ^ 2) *
      Complex.exp (2 * Real.pi * Complex.I * (((r : ℝ) * τ) / P.T))) volume := by
    refine (hsq_c.bdd_mul (c := (1 : ℝ))
      (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
      (.of_forall fun τ ↦ ?_)).congr (.of_forall fun τ ↦ mul_comm _ _)
    simpa [Complex.ofReal_div, Complex.ofReal_mul] using
      (norm_exp_two_pi_I_mul_real (((r : ℝ) * τ) / P.T)).le
  have hN1 : (P.N : ℂ) * ∫ τ : ℝ, ((a τ : ℂ) ^ 2) = 1 := by
    have h1 : ∀ τ : ℝ, ((a τ : ℂ) ^ 2) = (((a τ) ^ 2 : ℝ) : ℂ) := fun τ ↦ by push_cast; rfl
    simp_rw [h1]
    have hreal : (∫ τ : ℝ, (((a τ) ^ 2 : ℝ) : ℂ)) = ((∫ τ : ℝ, (a τ) ^ 2 : ℝ) : ℂ) :=
      integral_ofReal
    rw [hreal, a.energy]
    have hN : (P.N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.hN.ne'
    push_cast; field_simp [hN]
  have hdiff : dopplerWrapFactor P a r - 1 =
      (P.N : ℂ) * ∫ τ : ℝ, ((a τ : ℂ) ^ 2) *
        (Complex.exp (2 * Real.pi * Complex.I * (((r : ℝ) * τ) / P.T)) - 1) := by
    rw [dopplerWrapFactor_apply]
    conv_lhs => rhs; rw [← hN1]
    rw [← mul_sub, ← integral_sub hexp_int hsq_c]
    congr 1
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    ring
  rw [hdiff, norm_mul, Complex.norm_natCast]
  let C : ℝ := 2 * Real.pi * (|r| : ℝ) * (P.Q : ℝ) / (P.M : ℝ)
  have hint_bnd : Integrable (fun τ : ℝ ↦ C * (a τ) ^ 2) volume := hsq_int.const_mul C
  calc (P.N : ℝ) * ‖∫ τ : ℝ, ((a τ : ℂ) ^ 2) *
          (Complex.exp (2 * Real.pi * Complex.I * (((r : ℝ) * τ) / P.T)) - 1)‖
      ≤ (P.N : ℝ) * ∫ τ : ℝ, ‖((a τ : ℂ) ^ 2) *
          (Complex.exp (2 * Real.pi * Complex.I * (((r : ℝ) * τ) / P.T)) - 1)‖ := by
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Nat.cast_nonneg _)
    _ ≤ (P.N : ℝ) * ∫ τ : ℝ, C * (a τ) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint_bnd
          (.of_forall fun τ ↦ ?_)
        dsimp only
        by_cases hsupp : P.Q * P.delayRes < |τ|
        · simp [a.eq_zero_of_abs_gt hsupp]
        · push Not at hsupp
          have hnorm_sq : ‖((a τ : ℂ) ^ 2)‖ = (a τ) ^ 2 := by
            rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          have harg : 2 * Real.pi * Complex.I * (((r : ℝ) * τ) / P.T) =
              (((2 * Real.pi * (((r : ℝ) * τ) / P.T)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          have hexp_bnd :
              ‖Complex.exp (2 * Real.pi * Complex.I * (((r : ℝ) * τ) / P.T)) - 1‖ ≤ C := by
            rw [harg]
            refine (norm_exp_ofReal_mul_I_sub_one_le _).trans ?_
            have habs : |2 * Real.pi * (((r : ℝ) * τ) / P.T)| =
                (2 * Real.pi * (|r| : ℝ) * |τ|) / P.T := by
              rw [abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos, abs_div, abs_mul,
                abs_of_pos P.hT]
              ring
            rw [habs]
            dsimp only [C]
            rw [DDSystemParams.delayRes_def] at hsupp
            have h1 : 2 * Real.pi * (|r| : ℝ) * |τ| ≤
                2 * Real.pi * (|r| : ℝ) * ((P.Q : ℝ) * (P.T / (P.M : ℝ))) :=
              mul_le_mul_of_nonneg_left hsupp (by positivity)
            have h2 : (2 * Real.pi * (|r| : ℝ) * |τ|) / P.T ≤
                (2 * Real.pi * (|r| : ℝ) * ((P.Q : ℝ) * (P.T / (P.M : ℝ)))) / P.T :=
              div_le_div_of_nonneg_right h1 P.hT.le
            refine h2.trans_eq ?_
            field_simp [P.M_ne_zero, P.T_ne_zero]
          rw [norm_mul, hnorm_sq, mul_comm]
          exact mul_le_mul_of_nonneg_right hexp_bnd (sq_nonneg _)
    _ = (P.N : ℝ) * (C * ∫ τ : ℝ, (a τ) ^ 2) := by rw [integral_const_mul]
    _ = C := by
        rw [a.energy]
        field_simp [P.N_ne_zero]

/-- Single-symbol matched-filter kernel integral for transmit symbol `(m', n')` propagating along
a delay-Doppler path with delay tap `l` and Doppler tap `k`, demodulated at `(m, n)`. -/
def ddPathKernelIntegral (P : DDSystemParams) (a : SqrtNyquistPulse P)
    (m m' : Fin P.M) (n n' : Fin P.N) (l : ℕ) (k : ℤ) : ℂ :=
  ∫ t : ℝ,
    (cpPulseTrain P a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I *
        ((((n' : ℝ) + (k : ℝ)) *
          (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes)) /
          ((P.N : ℝ) * P.T))) *
      Complex.exp (2 * Real.pi * Complex.I *
        (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
      (pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I *
        (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))

theorem ddPathKernelIntegral_def (P : DDSystemParams) (a : SqrtNyquistPulse P)
    (m m' : Fin P.M) (n n' : Fin P.N) (l : ℕ) (k : ℤ) :
    ddPathKernelIntegral P a m m' n n' l k =
      ∫ t : ℝ,
        (cpPulseTrain P a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((((n' : ℝ) + (k : ℝ)) *
              (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes)) /
              ((P.N : ℝ) * P.T))) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
          (pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) := by
  unfold ddPathKernelIntegral; rfl

private lemma geometric_exp_sum_N_of_dvd (P : DDSystemParams) {s : ℤ} (hdvd : (P.N : ℤ) ∣ s) :
    (∑ nDot ∈ Finset.range P.N,
      Complex.exp (-2 * Real.pi * Complex.I * (((s : ℝ) * (nDot : ℝ)) / (P.N : ℝ)))) =
      (P.N : ℂ) := by
  rcases hdvd with ⟨q, rfl⟩
  have hterm : ∀ nDot : ℕ,
      Complex.exp (-2 * Real.pi * Complex.I *
        (((((P.N : ℤ) * q : ℤ) : ℝ) * (nDot : ℝ)) / (P.N : ℝ))) = 1 := by
    intro nDot
    have hN : (P.N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.hN.ne'
    have harg : -2 * Real.pi * Complex.I *
        (((((P.N : ℤ) * q : ℤ) : ℝ) * (nDot : ℝ)) / (P.N : ℝ)) =
        ((-(q * (nDot : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hN]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  simp_rw [hterm]
  simp

private lemma geometric_exp_sum_N_of_not_dvd (P : DDSystemParams) {s : ℤ}
    (hndvd : ¬ (P.N : ℤ) ∣ s) :
    (∑ nDot ∈ Finset.range P.N,
      Complex.exp (-2 * Real.pi * Complex.I * (((s : ℝ) * (nDot : ℝ)) / (P.N : ℝ)))) = 0 := by
  let w : ℂ := Complex.exp (-2 * Real.pi * Complex.I * ((s : ℝ) / (P.N : ℝ)))
  have hpow : ∀ nDot : ℕ,
      Complex.exp (-2 * Real.pi * Complex.I * (((s : ℝ) * (nDot : ℝ)) / (P.N : ℝ))) =
        w ^ nDot := by
    intro nDot; dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hpow]
  have hw_ne : w ≠ 1 := by
    intro hw1; rw [Complex.exp_eq_one_iff] at hw1; rcases hw1 with ⟨k, hk⟩
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h1 : (2 * Real.pi * Complex.I : ℂ) * (-((s : ℝ) / (P.N : ℝ)) : ℂ) =
        (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by
      calc (2 * Real.pi * Complex.I : ℂ) * (-((s : ℝ) / (P.N : ℝ)) : ℂ)
          = -2 * Real.pi * Complex.I * ((s : ℝ) / (P.N : ℝ)) := by push_cast; ring
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by ring
    have hdiv : -((s : ℝ) / (P.N : ℝ)) = (k : ℝ) := by exact_mod_cast mul_left_cancel₀ h2pi h1
    have hsk : (s : ℝ) = ((P.N : ℤ) * (-k) : ℤ) := by
      push_cast; field_simp [P.N_ne_zero] at hdiv ⊢; linarith
    exact hndvd ⟨-k, by exact_mod_cast hsk⟩
  have hwN : w ^ P.N = 1 := by
    dsimp only [w]; rw [← Complex.exp_nat_mul]
    have hN : (P.N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.hN.ne'
    have harg : (P.N : ℂ) * (-2 * Real.pi * Complex.I * ((s : ℝ) / (P.N : ℝ))) =
        ((-s : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hN]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have htelescope : (w - 1) * (∑ i ∈ Finset.range P.N, w ^ i) = w ^ P.N - 1 := by
    have h1 : w * (∑ i ∈ Finset.range P.N, w ^ i) = ∑ i ∈ Finset.range P.N, w ^ (i + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_succ']
    have h2 := Finset.sum_range_succ (fun i ↦ w ^ i) P.N
    have h3 : ∑ i ∈ Finset.range (P.N + 1), w ^ i = 1 + ∑ i ∈ Finset.range P.N, w ^ (i + 1) := by
      rw [Finset.sum_range_succ', pow_zero, add_comm]
    linear_combination h1 + h2 - h3
  rw [hwN, sub_self] at htelescope
  exact (mul_eq_zero.mp htelescope).resolve_left (sub_ne_zero.mpr hw_ne)

private def ddPathPhase (P : DDSystemParams) (m m' : Fin P.M) (n n' : Fin P.N)
    (l : ℕ) (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((((n' : ℝ) + (k : ℝ)) *
      (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes)) /
      ((P.N : ℝ) * P.T))) *
  Complex.exp (2 * Real.pi * Complex.I *
    (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
  Complex.exp (-2 * Real.pi * Complex.I *
    (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))

private lemma integrable_ddPathKernel_term {P : DDSystemParams} (a : SqrtNyquistPulse P)
    (m m' : Fin P.M) (n n' : Fin P.N) (l : ℕ) (k : ℤ) (j nDot : ℕ) :
    Integrable (fun t : ℝ ↦
      (a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes -
          (((j : ℤ) - 1 : ℤ) : ℝ) * P.T) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((n' : ℝ) + (k : ℝ)) *
            (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes)) /
            ((P.N : ℝ) * P.T))) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
        (a (t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))) volume := by
  let s₀ : ℝ := (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes + (((j : ℤ) - 1 : ℤ) : ℝ) * P.T
  let s₁ : ℝ := (m : ℝ) * P.delayRes + (nDot : ℝ) * P.T
  have h0 : Integrable (fun t : ℝ ↦ ((a (t - s₀) * a (t - s₁) : ℝ) : ℂ)) volume := by
    simpa [sub_sub] using
      Integrable.ofReal (𝕜 := ℂ) ((a.integrable_mul_shift (s₁ - s₀)).comp_sub_right s₀)
  have hexp_meas : AEStronglyMeasurable (ddPathPhase P m m' n n' l k) volume :=
    (by unfold ddPathPhase; continuity : Continuous _).aestronglyMeasurable
  refine (h0.bdd_mul (c := (1 : ℝ)) hexp_meas (.of_forall fun t ↦ ?_)).congr
    (.of_forall fun t ↦ ?_)
  · dsimp only [ddPathPhase]
    rw [norm_mul, norm_mul]
    have h1 := norm_exp_two_pi_I_mul_real
      ((((n' : ℝ) + (k : ℝ)) * (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes)) /
        ((P.N : ℝ) * P.T))
    have h2 := norm_exp_two_pi_I_mul_real
      (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))
    have h3 := norm_exp_neg_two_pi_I_mul_real
      (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_sub] at h1 h2 h3
    rw [h1, h2, h3]; norm_num
  · dsimp only [ddPathPhase, s₀, s₁]; simp only [← sub_sub]; push_cast; ring

/-- Integrand of `ddPathKernelIntegral P a m m' n n' l k`. -/
def ddPathKernelIntegrand (P : DDSystemParams) (a : ℝ → ℝ)
    (m m' : Fin P.M) (n n' : Fin P.N) (l : ℕ) (k : ℤ) (t : ℝ) : ℂ :=
  (cpPulseTrain P a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I *
      ((((n' : ℝ) + (k : ℝ)) *
        (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes)) /
        ((P.N : ℝ) * P.T))) *
    Complex.exp (2 * Real.pi * Complex.I *
      (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
    (pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I *
      (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))

lemma ddPathKernelIntegrand_apply (P : DDSystemParams) (a : ℝ → ℝ)
    (m m' : Fin P.M) (n n' : Fin P.N) (l : ℕ) (k : ℤ) (t : ℝ) :
    ddPathKernelIntegrand P a m m' n n' l k t =
      (cpPulseTrain P a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((n' : ℝ) + (k : ℝ)) *
            (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes)) /
            ((P.N : ℝ) * P.T))) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
        (pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) := by
  unfold ddPathKernelIntegrand; rfl

lemma integrable_ddPathKernel {P : DDSystemParams} (a : SqrtNyquistPulse P)
    (m m' : Fin P.M) (n n' : Fin P.N) (l : ℕ) (k : ℤ) :
    Integrable (ddPathKernelIntegrand P a m m' n n' l k) volume := by
  have hexp :
      ddPathKernelIntegrand P a m m' n n' l k =
      fun t : ℝ ↦ ∑ j ∈ Finset.range (P.N + 1), ∑ nDot ∈ Finset.range P.N,
        (a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes -
            (((j : ℤ) - 1 : ℤ) : ℝ) * P.T) : ℂ) *
          (a (t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T) : ℂ) *
          ddPathPhase P m m' n n' l k t := by
    ext t
    simp only [ddPathKernelIntegrand, cpPulseTrain_apply, pulseTrain_apply, ddPathPhase,
      Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun nDot _ ↦ ?_
    ring
  rw [hexp]
  refine integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun nDot _ ↦ ?_
  refine (integrable_ddPathKernel_term a m m' n n' l k j nDot).congr (.of_forall fun t ↦ ?_)
  dsimp only [ddPathPhase]; ring

/-! ### 4. Single-Symbol Matched-Filter Evaluation and Cross-Delay Vanishing -/

private lemma two_mul_halfSupport_lt_T' (P : DDSystemParams) :
    2 * (P.Q * P.delayRes) < P.T := by
  have hQM : 2 * (P.Q : ℝ) < (P.M : ℝ) := by exact_mod_cast P.hQM
  have h1 : 2 * (P.Q * P.delayRes) < (P.M : ℝ) * P.delayRes := by
    have : 2 * (P.Q * P.delayRes) = (2 * (P.Q : ℝ)) * P.delayRes := by ring
    rw [this]
    exact mul_lt_mul_of_pos_right hQM P.delayRes_pos
  linarith [P.natCast_M_mul_delayRes]

/-- Interior single-symbol matched-filter kernel integral (`m' + l = m`) expressed via the
asymmetric ambiguity function `ddAmbiguityReal` at zero delay offset. -/
theorem ddPathKernelIntegral_eq_ambiguity_of_le (P : DDSystemParams) (a : SqrtNyquistPulse P)
    {m m' : Fin P.M} (n n' : Fin P.N) {l : ℕ} (k : ℤ)
    (hml : (m' : ℤ) + (l : ℤ) = (m : ℤ)) :
    ddPathKernelIntegral P a m m' n n' l k =
      Complex.exp (2 * Real.pi * Complex.I *
          (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
        ddAmbiguityReal P (pulseTrain P a) (pulseTrain P a) 0 ((n : ℤ) - ((n' : ℤ) + k)) := by
  rw [ddPathKernelIntegral_def, ddAmbiguityReal_def, ddAmbiguity_apply]
  have hshift :
      (∫ t : ℝ, ((pulseTrain P a t : ℝ) : ℂ) *
        star ((pulseTrain P a (t - ((0 : ℤ) : ℝ) * P.delayRes) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((t - ((0 : ℤ) : ℝ) * P.delayRes) *
            ((((n : ℤ) - ((n' : ℤ) + k) : ℤ) : ℝ) * P.dopplerRes) : ℝ) : ℂ))) =
      ∫ t : ℝ, ((pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℝ) : ℂ) *
        star ((pulseTrain P a (t - (m : ℝ) * P.delayRes - ((0 : ℤ) : ℝ) * P.delayRes) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((t - (m : ℝ) * P.delayRes - ((0 : ℤ) : ℝ) * P.delayRes) *
            ((((n : ℤ) - ((n' : ℤ) + k) : ℤ) : ℝ) * P.dopplerRes) : ℝ) : ℂ)) := by
    rw [← integral_sub_right_eq_self
      (fun t : ℝ ↦ ((pulseTrain P a t : ℝ) : ℂ) *
        star ((pulseTrain P a (t - ((0 : ℤ) : ℝ) * P.delayRes) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((t - ((0 : ℤ) : ℝ) * P.delayRes) *
            ((((n : ℤ) - ((n' : ℤ) + k) : ℤ) : ℝ) * P.dopplerRes) : ℝ) : ℂ)))
      ((m : ℝ) * P.delayRes)]
  rw [hshift, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have hm_eq : (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes = (m : ℝ) * P.delayRes := by
    have h1 : (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) = (m : ℝ) := by exact_mod_cast hml
    rw [h1]
  have hm_eq' : ((((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) : ℂ) = ((m : ℝ) : ℂ) := by exact_mod_cast hml
  simp only [hm_eq, hm_eq', Int.cast_zero, zero_mul, sub_zero, Complex.star_def,
    Complex.conj_ofReal]
  by_cases hlt : t - (m : ℝ) * P.delayRes < -(P.Q * P.delayRes)
  · rw [pulseTrain_eq_zero_of_lt a hlt]; simp
  · push Not at hlt
    have hgt : -P.T + P.Q * P.delayRes < t - (m : ℝ) * P.delayRes := by
      linarith [two_mul_halfSupport_lt_T' P]
    rw [cpPulseTrain_eq_pulseTrain_of_gt a hgt]
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I *
            ((((n' : ℝ) + (k : ℝ)) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) =
        Complex.exp (2 * Real.pi * Complex.I *
            (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((t - (m : ℝ) * P.delayRes) *
              ((((n : ℤ) - ((n' : ℤ) + k) : ℤ) : ℝ) * P.dopplerRes) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [DDSystemParams.dopplerRes_def]
      push_cast
      field_simp [P.M_ne_zero, P.N_ne_zero, P.T_ne_zero]
      ring
    calc (pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((((n' : ℝ) + (k : ℝ)) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
            (pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I *
              (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))
        = (pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℂ) *
            (pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I *
              ((((n' : ℝ) + (k : ℝ)) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
            Complex.exp (-2 * Real.pi * Complex.I *
              (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))) := by ring
      _ = _ := by rw [hexp]; ring

/-- Exact evaluation of `ddPathKernelIntegral` in the interior delay regime `l ≤ m`
(`m' = m - l`) when `(n : ℤ) - k = (n' : ℤ) - r * P.N`. -/
theorem ddPathKernelIntegral_of_le_eq (P : DDSystemParams) (a : SqrtNyquistPulse P)
    {m m' : Fin P.M} (n n' : Fin P.N) {l : ℕ} {k r : ℤ}
    (hml : (m' : ℤ) + (l : ℤ) = (m : ℤ))
    (hnk : (n : ℤ) - k = (n' : ℤ) - r * (P.N : ℤ)) :
    ddPathKernelIntegral P a m m' n n' l k =
      dopplerWrapFactor P a r *
        Complex.exp (2 * Real.pi * Complex.I *
          (((k : ℝ) * ((m : ℝ) - (l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ)))) := by
  rw [ddPathKernelIntegral_eq_ambiguity_of_le P a n n' k hml]
  have hdiff : (n : ℤ) - ((n' : ℤ) + k) = -r * (P.N : ℤ) := by linarith
  have hm0 : |(0 : ℤ)| ≤ (P.M : ℤ) - 2 * (P.Q : ℤ) := by
    have := P.hQM; simp; omega
  rw [hdiff, ambiguity_u_interior_formula a hm0 (-r * (P.N : ℤ)),
    geometric_exp_sum_N_of_dvd P ⟨-r, by ring⟩, dopplerWrapFactor_def]
  simp only [Int.cast_zero, Complex.ofReal_zero, zero_mul, sub_zero, zero_div, mul_zero,
    Complex.exp_zero, one_mul]
  have hm'_eq : (m' : ℝ) = (m : ℝ) - (l : ℝ) := by
    have h1 : (m' : ℝ) + (l : ℝ) = (m : ℝ) := by exact_mod_cast hml
    linarith
  have hint_eq :
      (∫ τ : ℝ, (a τ : ℂ) * (a τ : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          ((((-r * (P.N : ℤ) : ℤ) : ℝ) * τ) / ((P.N : ℝ) * P.T)))) =
      ∫ τ : ℝ, ((a τ : ℂ) ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * (((r : ℝ) * τ) / P.T)) := by
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    have harg : -2 * Real.pi * Complex.I *
        ((((-r * (P.N : ℤ) : ℤ) : ℝ) * τ) / ((P.N : ℝ) * P.T)) =
        2 * Real.pi * Complex.I * (((r : ℝ) * τ) / P.T) := by
      push_cast
      field_simp [Nat.cast_ne_zero.mpr P.hN.ne', Complex.ofReal_ne_zero.mpr P.T_ne_zero]
    dsimp only; rw [harg, sq]
  rw [hint_eq, hm'_eq]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr P.hM.ne', Nat.cast_ne_zero.mpr P.hN.ne']

/-- Exact evaluation of `ddPathKernelIntegral` in the CP wrap-around delay regime `m < l`
(`m' = m + M - l`, so `m' + l = m + M`) when `(n : ℤ) - k = (n' : ℤ) - r * P.N`. -/
theorem ddPathKernelIntegral_of_lt_eq (P : DDSystemParams) (a : SqrtNyquistPulse P)
    {m m' : Fin P.M} (n n' : Fin P.N) {l : ℕ} {k r : ℤ}
    (hml : (m' : ℤ) + (l : ℤ) = (m : ℤ) + (P.M : ℤ))
    (hnk : (n : ℤ) - k = (n' : ℤ) - r * (P.N : ℤ)) :
    ddPathKernelIntegral P a m m' n n' l k =
      Complex.exp (-2 * Real.pi * Complex.I * ((n' : ℝ) / (P.N : ℝ))) *
        dopplerWrapFactor P a r *
        Complex.exp (2 * Real.pi * Complex.I *
          (((k : ℝ) * ((m : ℝ) - (l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ)))) := by
  rw [ddPathKernelIntegral_def]
  have hm_shift : (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes = (m : ℝ) * P.delayRes + P.T := by
    have h1 : (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) = (m : ℝ) + (P.M : ℝ) := by exact_mod_cast hml
    rw [h1, add_mul, P.natCast_M_mul_delayRes]
  have hm_shift' :
      ((((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) : ℂ) * (P.delayRes : ℂ) =
        ((m : ℝ) : ℂ) * (P.delayRes : ℂ) + (P.T : ℂ) := by
    exact_mod_cast hm_shift
  rw [hm_shift, hm_shift']
  have hexp_sum :
      (fun t : ℝ ↦
        (cpPulseTrain P a (t - ((m : ℝ) * P.delayRes + P.T)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((((n' : ℝ) + (k : ℝ)) * (t - ((m : ℝ) * P.delayRes + P.T))) / ((P.N : ℝ) * P.T))) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
          (pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))) =
      fun t : ℝ ↦ ∑ nDot ∈ Finset.range P.N,
        (a (t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((((n' : ℝ) + (k : ℝ)) * (t - ((m : ℝ) * P.delayRes + P.T))) / ((P.N : ℝ) * P.T))) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
          (a (t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) := by
    ext t
    simp only [cpPulseTrain_apply, pulseTrain_apply, Complex.ofReal_sum,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun nDot hnDot ↦ ?_
    have hnDot_lt : nDot < P.N := Finset.mem_range.mp hnDot
    rw [Finset.sum_eq_single nDot]
    · have hsub : t - ((m : ℝ) * P.delayRes + P.T) - (((nDot : ℤ) - 1 : ℤ) : ℝ) * P.T =
          t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T := by push_cast; ring
      rw [hsub]
    · intro j _ hne
      have hsub : t - ((m : ℝ) * P.delayRes + P.T) - (((j : ℤ) - 1 : ℤ) : ℝ) * P.T =
          t - (m : ℝ) * P.delayRes - (j : ℝ) * P.T := by push_cast; ring
      rw [hsub]
      have h0 : a (t - (m : ℝ) * P.delayRes - (j : ℝ) * P.T) *
          a (t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T) = 0 :=
        shifted_pulse_mul_eq_zero_of_ne a (Nat.cast_injective.ne hne)
          (t - (m : ℝ) * P.delayRes)
      have hmul0 : (a (t - (m : ℝ) * P.delayRes - (j : ℝ) * P.T) : ℂ) *
          (a (t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T) : ℂ) = 0 := by
        rw [← Complex.ofReal_mul, h0, Complex.ofReal_zero]
      linear_combination
        (Complex.exp (2 * Real.pi * Complex.I *
            ((((n' : ℝ) + (k : ℝ)) * (t - ((m : ℝ) * P.delayRes + P.T))) / ((P.N : ℝ) * P.T))) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))) * hmul0
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  let f (nDot : ℕ) (t : ℝ) : ℂ :=
    (a (t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I *
        ((((n' : ℝ) + (k : ℝ)) * (t - ((m : ℝ) * P.delayRes + P.T))) / ((P.N : ℝ) * P.T))) *
      Complex.exp (2 * Real.pi * Complex.I *
        (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
      (a (t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I *
        (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))
  rw [hexp_sum]
  have hint : ∀ nDot ∈ Finset.range P.N, Integrable (f nDot) volume := by
    intro nDot _
    refine (integrable_ddPathKernel_term a m m' n n' l k nDot nDot).congr (.of_forall fun t ↦ ?_)
    dsimp only [f]
    rw [hm_shift, hm_shift']
    have hsub : t - ((m : ℝ) * P.delayRes + P.T) - (((nDot : ℤ) - 1 : ℤ) : ℝ) * P.T =
        t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T := by push_cast; ring
    rw [hsub]
  rw [integral_finsetSum _ hint]
  let c : ℂ := Complex.exp (-2 * Real.pi * Complex.I * ((n' : ℝ) / (P.N : ℝ))) *
    Complex.exp (2 * Real.pi * Complex.I *
      (((k : ℝ) * ((m : ℝ) - (l : ℝ))) / ((P.M : ℝ) * (P.N : ℝ))))
  have hterm : ∀ nDot ∈ Finset.range P.N,
      (∫ t : ℝ, f nDot t) =
      c * ∫ τ : ℝ, ((a τ : ℂ) ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * (((r : ℝ) * τ) / P.T)) := by
    intro nDot _
    let g (τ : ℝ) : ℂ :=
      (a τ : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((n' : ℝ) + (k : ℝ)) * (τ + (nDot : ℝ) * P.T - P.T)) / ((P.N : ℝ) * P.T))) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
        (a τ : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((n : ℝ) * (τ + (nDot : ℝ) * P.T)) / ((P.N : ℝ) * P.T)))
    have hshift : (∫ t : ℝ, f nDot t) = ∫ τ : ℝ, g τ := by
      have hs := integral_sub_right_eq_self (μ := volume) g
        ((m : ℝ) * P.delayRes + (nDot : ℝ) * P.T)
      refine Eq.trans ?_ hs
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [f, g]
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
      ring_nf
    rw [hshift, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    dsimp only [g]
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I *
            ((((n' : ℝ) + (k : ℝ)) * (τ + (nDot : ℝ) * P.T - P.T)) / ((P.N : ℝ) * P.T))) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((n : ℝ) * (τ + (nDot : ℝ) * P.T)) / ((P.N : ℝ) * P.T))) =
        c * Complex.exp (2 * Real.pi * Complex.I * (((r : ℝ) * τ) / P.T)) := by
      have h1 : Complex.exp (((r * (nDot : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
        Complex.exp_int_mul_two_pi_mul_I (r * (nDot : ℤ))
      rw [← mul_one (c * Complex.exp _), ← h1]
      dsimp only [c]
      simp only [← Complex.exp_add]
      congr 1
      have hm'_r : (m' : ℝ) = (m : ℝ) + (P.M : ℝ) - (l : ℝ) := by
        have h' : (m' : ℝ) + (l : ℝ) = (m : ℝ) + (P.M : ℝ) := by exact_mod_cast hml
        linarith
      have hn_r : (n : ℝ) = (n' : ℝ) + (k : ℝ) - (r : ℝ) * (P.N : ℝ) := by
        have h' : (n : ℝ) - (k : ℝ) = (n' : ℝ) - (r : ℝ) * (P.N : ℝ) := by exact_mod_cast hnk
        linarith
      rw [hm'_r, hn_r]
      push_cast
      field_simp [Nat.cast_ne_zero.mpr P.hM.ne',
        Nat.cast_ne_zero.mpr P.hN.ne', Complex.ofReal_ne_zero.mpr P.T_ne_zero]
      ring
    linear_combination ((a τ : ℂ) ^ 2) * hexp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    dopplerWrapFactor_def]
  dsimp only [c]
  ring

/-- Almost-everywhere vanishing of the cross-delay pulse product
`cpPulseTrain P a (t - (m' + l) Δτ) * pulseTrain P a (t - m Δτ)` whenever `m' + l` is separated
by at least `2Q` delay bins from `m` modulo `M`. -/
theorem cpPulseTrain_mul_pulseTrain_ae_zero (P : DDSystemParams) (a : SqrtNyquistPulse P)
    {m m' : Fin P.M} {l L : ℕ}
    (hL : L + 2 * P.Q ≤ P.M + 1) (hl : l < L)
    (hsep0 : 2 * (P.Q : ℤ) ≤ |((m' : ℤ) + (l : ℤ)) - (m : ℤ)|)
    (hsepM : 2 * (P.Q : ℤ) ≤ |((m' : ℤ) + (l : ℤ)) - (m : ℤ) - (P.M : ℤ)|)
    (hsepP : 2 * (P.Q : ℤ) ≤ |((m' : ℤ) + (l : ℤ)) - (m : ℤ) + (P.M : ℤ)|) :
    (fun t : ℝ ↦
      cpPulseTrain P a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes) *
        pulseTrain P a (t - (m : ℝ) * P.delayRes)) =ᵐ[volume] 0 := by
  let bad : Set ℝ :=
    ⋃ n₂ ∈ Finset.range P.N,
      {((m : ℝ) * P.delayRes + (n₂ : ℝ) * P.T - P.Q * P.delayRes),
       ((m : ℝ) * P.delayRes + (n₂ : ℝ) * P.T + P.Q * P.delayRes)}
  have hbad_null : volume bad = 0 :=
    ((Finset.finite_toSet (Finset.range P.N)).biUnion fun _ _ ↦
      Set.toFinite _).measure_zero volume
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
  refine measure_mono_null (fun t ht ↦ ?_) hbad_null
  by_contra ht_not_bad
  apply ht
  simp only [bad, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, not_exists,
    not_or] at ht_not_bad
  simp only [Pi.zero_apply, cpPulseTrain_apply, pulseTrain_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun n₂ hn₂ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_contra hmul_ne
  have h1 : |t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes -
      (((j : ℤ) - 1 : ℤ) : ℝ) * P.T| ≤ P.Q * P.delayRes := by
    by_contra hgt; push Not at hgt
    rw [a.eq_zero_of_abs_gt hgt, zero_mul] at hmul_ne
    exact hmul_ne rfl
  have h2le : |t - (m : ℝ) * P.delayRes - (n₂ : ℝ) * P.T| ≤ P.Q * P.delayRes := by
    by_contra hgt; push Not at hgt
    rw [a.eq_zero_of_abs_gt hgt, mul_zero] at hmul_ne
    exact hmul_ne rfl
  have h2 : |t - (m : ℝ) * P.delayRes - (n₂ : ℝ) * P.T| < P.Q * P.delayRes := by
    refine lt_of_le_of_ne h2le fun heq ↦ ?_
    rcases abs_eq (mul_nonneg (Nat.cast_nonneg _) P.delayRes_pos.le) |>.mp heq with hpos | hneg
    · exact (ht_not_bad n₂ hn₂).2 (by linarith)
    · exact (ht_not_bad n₂ hn₂).1 (by linarith)
  let d : ℤ := ((m' : ℤ) + (l : ℤ) - (m : ℤ)) + (((j : ℤ) - 1) - (n₂ : ℤ)) * (P.M : ℤ)
  have hreal : |(d : ℝ)| * P.delayRes < (2 * (P.Q : ℝ)) * P.delayRes := by
    have heq : (d : ℝ) * P.delayRes =
        (t - (m : ℝ) * P.delayRes - (n₂ : ℝ) * P.T) -
          (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes - (((j : ℤ) - 1 : ℤ) : ℝ) * P.T) := by
      dsimp only [d]; push_cast
      rw [add_mul, mul_assoc, P.natCast_M_mul_delayRes]
      ring
    conv_lhs => rw [← abs_of_pos P.delayRes_pos, ← abs_mul, heq]
    calc |(t - (m : ℝ) * P.delayRes - (n₂ : ℝ) * P.T) -
            (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes - (((j : ℤ) - 1 : ℤ) : ℝ) * P.T)|
        ≤ |t - (m : ℝ) * P.delayRes - (n₂ : ℝ) * P.T| +
            |t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes - (((j : ℤ) - 1 : ℤ) : ℝ) * P.T| :=
          abs_sub _ _
      _ < (2 * (P.Q : ℝ)) * P.delayRes := by linarith
  have hd_lt : |d| < 2 * (P.Q : ℤ) := by
    have h' : |(d : ℝ)| < (2 * (P.Q : ℝ)) := lt_of_mul_lt_mul_right hreal P.delayRes_pos.le
    exact_mod_cast h'
  have hm'M : (m' : ℤ) < (P.M : ℤ) := Int.ofNat_lt.mpr m'.isLt
  have hmM : (m : ℤ) < (P.M : ℤ) := Int.ofNat_lt.mpr m.isLt
  have hl_hi : (l : ℤ) ≤ (P.M : ℤ) - 2 * (P.Q : ℤ) := by omega
  have hM : (0 : ℤ) < (P.M : ℤ) := Int.ofNat_lt.mpr P.hM
  have hQM : 2 * (P.Q : ℤ) < (P.M : ℤ) := Int.ofNat_lt.mpr P.hQM
  let q : ℤ := ((j : ℤ) - 1) - (n₂ : ℤ)
  have hd_eq : d = ((m' : ℤ) + (l : ℤ) - (m : ℤ)) + q * (P.M : ℤ) := rfl
  rw [hd_eq, abs_lt] at hd_lt
  have hq_lo : -1 ≤ q := by nlinarith
  have hq_hi : q ≤ 1 := by nlinarith
  have hcases : q = -1 ∨ q = 0 ∨ q = 1 := by omega
  rcases hcases with hq1 | hq0 | hqP
  · rw [hq1] at hd_lt; rw [le_abs] at hsepM; omega
  · rw [hq0] at hd_lt; rw [le_abs] at hsep0; omega
  · rw [hqP] at hd_lt; rw [le_abs] at hsepP; omega

/-- Vanishing of `ddPathKernelIntegral` whenever `m' + l` is separated by at least `2Q` delay
bins from `m` modulo `M`. -/
theorem ddPathKernelIntegral_eq_zero_of_separated (P : DDSystemParams) (a : SqrtNyquistPulse P)
    {m m' : Fin P.M} (n n' : Fin P.N) {l L : ℕ} (k : ℤ)
    (hL : L + 2 * P.Q ≤ P.M + 1) (hl : l < L)
    (hsep0 : 2 * (P.Q : ℤ) ≤ |((m' : ℤ) + (l : ℤ)) - (m : ℤ)|)
    (hsepM : 2 * (P.Q : ℤ) ≤ |((m' : ℤ) + (l : ℤ)) - (m : ℤ) - (P.M : ℤ)|)
    (hsepP : 2 * (P.Q : ℤ) ≤ |((m' : ℤ) + (l : ℤ)) - (m : ℤ) + (P.M : ℤ)|) :
    ddPathKernelIntegral P a m m' n n' l k = 0 := by
  rw [ddPathKernelIntegral_def]
  change ∫ t : ℝ, ddPathKernelIntegrand P a m m' n n' l k t = 0
  have hae := cpPulseTrain_mul_pulseTrain_ae_zero P a hL hl hsep0 hsepM hsepP
  have hae_int : ddPathKernelIntegrand P a m m' n n' l k =ᵐ[volume] 0 := by
    filter_upwards [hae] with t ht
    simp only [ddPathKernelIntegrand, Pi.zero_apply] at ht ⊢
    have hcz : ((cpPulseTrain P a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes) *
        pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℝ) : ℂ) = 0 := by exact_mod_cast ht
    have hmul0 :
        (cpPulseTrain P a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes) : ℂ) *
          (pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℂ) = 0 := by
      rw [← Complex.ofReal_mul, hcz]
    have hmul1 :
        (cpPulseTrain P a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes) : ℂ) *
          (pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℂ) *
          ddPathPhase P m m' n n' l k t = 0 := by
      rw [hmul0, zero_mul]
    dsimp only [ddPathPhase] at hmul1
    linear_combination hmul1
  rw [integral_congr_ae hae_int]; simp

/-- Unconditional cross-delay vanishing when the Doppler indices match (`n' + k = n`) and
`m' + l ∉ {m, m + M}`, via square-root Nyquist orthogonality `a.nyquist_orth`. -/
theorem ddPathKernelIntegral_eq_zero_of_doppler_match_ne (P : DDSystemParams)
    (a : SqrtNyquistPulse P) {m m' : Fin P.M} (n n' : Fin P.N) {l L : ℕ} (k : ℤ)
    (hL : L + 2 * P.Q ≤ P.M + 1) (hl : l < L)
    (hnk : (n' : ℤ) + k = (n : ℤ))
    (hne0 : (m' : ℤ) + (l : ℤ) ≠ (m : ℤ))
    (hneM : (m' : ℤ) + (l : ℤ) ≠ (m : ℤ) + (P.M : ℤ)) :
    ddPathKernelIntegral P a m m' n n' l k = 0 := by
  rw [ddPathKernelIntegral_def]
  change ∫ t : ℝ, ddPathKernelIntegrand P a m m' n n' l k t = 0
  let c : ℂ := Complex.exp (2 * Real.pi * Complex.I *
      (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
    Complex.exp (-2 * Real.pi * Complex.I *
      (((n : ℝ) * ((((m' : ℤ) + (l : ℤ) - (m : ℤ) : ℤ) : ℝ) * P.delayRes)) /
        ((P.N : ℝ) * P.T)))
  have hexp :
      ddPathKernelIntegrand P a m m' n n' l k =
      fun t : ℝ ↦ c * (((cpPulseTrain P a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes) *
        pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℝ) : ℂ)) := by
    ext t
    dsimp only [ddPathKernelIntegrand]
    have hn_c : ((n' : ℝ) : ℂ) + ((k : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by exact_mod_cast hnk
    have h1 :
        Complex.exp (2 * Real.pi * Complex.I *
            ((((n' : ℝ) + (k : ℝ)) *
              (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes)) /
              ((P.N : ℝ) * P.T))) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) = c := by
      dsimp only [c]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hn_c]
      congr 1
      push_cast
      field_simp [P.M_ne_zero, P.N_ne_zero, P.T_ne_zero]
      ring
    have h2 :
        (cpPulseTrain P a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes) : ℂ) *
          (pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℂ) =
        ((cpPulseTrain P a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes) *
          pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℝ) : ℂ) :=
      (Complex.ofReal_mul _ _).symm
    linear_combination
      ((cpPulseTrain P a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes) : ℂ) *
        (pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℂ)) * h1 + c * h2
  rw [hexp, integral_const_mul]
  suffices h0 : (∫ t : ℝ,
      cpPulseTrain P a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes) *
        pulseTrain P a (t - (m : ℝ) * P.delayRes)) = 0 by
    have hreal :
        (∫ t : ℝ, ((cpPulseTrain P a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes) *
          pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℝ) : ℂ)) =
        ((∫ t : ℝ, cpPulseTrain P a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes) *
          pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℝ) : ℂ) := by
      exact_mod_cast integral_ofReal (𝕜 := ℂ) (f := fun t : ℝ ↦
        cpPulseTrain P a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes) *
          pulseTrain P a (t - (m : ℝ) * P.delayRes))
    rw [hreal, h0, Complex.ofReal_zero, mul_zero]
  simp_rw [cpPulseTrain_apply, pulseTrain_apply, Finset.sum_mul, Finset.mul_sum]
  have hint : ∀ j ∈ Finset.range (P.N + 1), ∀ nDot ∈ Finset.range P.N,
      Integrable (fun t : ℝ ↦
        a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes - (((j : ℤ) - 1 : ℤ) : ℝ) * P.T) *
          a (t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T)) volume := by
    intro j _ nDot _
    let s₀ : ℝ := (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes + (((j : ℤ) - 1 : ℤ) : ℝ) * P.T
    let s₁ : ℝ := (m : ℝ) * P.delayRes + (nDot : ℝ) * P.T
    simpa [s₀, s₁, sub_sub] using (a.integrable_mul_shift (s₁ - s₀)).comp_sub_right s₀
  rw [integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ (hint j hj)]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [integral_finsetSum _ (hint j hj)]
  refine Finset.sum_eq_zero fun nDot _ ↦ ?_
  let d : ℤ := ((m' : ℤ) + (l : ℤ) - (m : ℤ)) + (((j : ℤ) - 1) - (nDot : ℤ)) * (P.M : ℤ)
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hm'M : (m' : ℤ) < (P.M : ℤ) := Int.ofNat_lt.mpr m'.isLt
    have hmM : (m : ℤ) < (P.M : ℤ) := Int.ofNat_lt.mpr m.isLt
    have hl_hi : (l : ℤ) ≤ (P.M : ℤ) - 2 * (P.Q : ℤ) := by omega
    have hM : (0 : ℤ) < (P.M : ℤ) := Int.ofNat_lt.mpr P.hM
    have hQ : (0 : ℤ) < (P.Q : ℤ) := Int.ofNat_lt.mpr P.hQ
    let q : ℤ := ((j : ℤ) - 1) - (nDot : ℤ)
    have hd_q : ((m' : ℤ) + (l : ℤ) - (m : ℤ)) + q * (P.M : ℤ) = 0 := hd0
    have hq_lo : -1 ≤ q := by nlinarith
    have hq_hi : q ≤ 0 := by nlinarith
    have hcases : q = -1 ∨ q = 0 := by omega
    rcases hcases with hq1 | hq0
    · apply hneM; rw [hq1] at hd_q; omega
    · apply hne0; rw [hq0] at hd_q; omega
  have hshift_eq :
      (fun t : ℝ ↦
        a (t - ((m : ℝ) * P.delayRes + (nDot : ℝ) * P.T) - (d : ℝ) * P.delayRes) *
          a (t - ((m : ℝ) * P.delayRes + (nDot : ℝ) * P.T))) =
      fun t : ℝ ↦
        a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes - (((j : ℤ) - 1 : ℤ) : ℝ) * P.T) *
          a (t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T) := by
    ext t
    refine congrArg₂ (· * ·) (congrArg a ?_) (congrArg a ?_)
    · dsimp only [d]; push_cast
      rw [add_mul, mul_assoc, P.natCast_M_mul_delayRes]
      ring
    · ring
  rw [← hshift_eq, integral_sub_right_eq_self
    (fun τ : ℝ ↦ a (τ - (d : ℝ) * P.delayRes) * a τ)
    ((m : ℝ) * P.delayRes + (nDot : ℝ) * P.T)]
  have hcomm : (∫ τ : ℝ, a (τ - (d : ℝ) * P.delayRes) * a τ) =
      ∫ τ : ℝ, a τ * a (τ - (d : ℝ) * P.delayRes) :=
    integral_congr_ae (.of_forall fun τ ↦ mul_comm _ _)
  rw [hcomm, a.nyquist_orth d, ite_eq_right_iff.mpr (fun h ↦ False.elim (hd_ne h))]

private lemma finset_sum_eq_add_of_two_mem {s : Finset ℕ} {a b : ℕ}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (f : ℕ → ℂ)
    (hzero : ∀ j ∈ s, j ≠ a → j ≠ b → f j = 0) :
    ∑ j ∈ s, f j = f a + f b := by
  rw [← Finset.add_sum_erase s f ha]
  congr 1
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  rw [Finset.sum_eq_single b]
  · intro j hj hjb
    have hj_s : j ∈ s := Finset.mem_of_mem_erase hj
    have hja : j ≠ a := (Finset.mem_erase.mp hj).1
    exact hzero j hj_s hja hjb
  · intro hnot; exact False.elim (hnot hb')

/-- Sharp cross-delay vanishing without any `NoCrossDelayOverlap` restriction: whenever the
Doppler indices are non-congruent modulo `N` (`¬ N ∣ (n - (n' + k))`) and `m' + l - m` avoids the
missing cyclic-suffix tail regime (`-(M - 2Q) ≤ m' + l - m`), `ddPathKernelIntegral = 0`. In
particular, `-(M - 2Q) ≤ m' + l - m` holds automatically for all `m'` and `l` whenever
`m ≤ M - 2Q`. -/
theorem ddPathKernelIntegral_eq_zero_of_not_dvd_of_tail_ge {P : DDSystemParams}
    (a : SqrtNyquistPulse P) (m m' : Fin P.M) (n n' : Fin P.N) {l L : ℕ} (k : ℤ)
    (hL : L + 2 * P.Q ≤ P.M + 1) (hl : l < L)
    (htail : -((P.M : ℤ) - 2 * (P.Q : ℤ)) ≤ (m' : ℤ) + (l : ℤ) - (m : ℤ))
    (hndvd : ¬ (P.N : ℤ) ∣ ((n : ℤ) - ((n' : ℤ) + k))) :
    ddPathKernelIntegral P a m m' n n' l k = 0 := by
  rw [ddPathKernelIntegral_def]
  change ∫ t : ℝ, ddPathKernelIntegrand P a m m' n n' l k t = 0
  let f₀ (nDot : ℕ) (t : ℝ) : ℂ :=
    (a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes - (nDot : ℝ) * P.T) : ℂ) *
      (a (t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T) : ℂ) *
      ddPathPhase P m m' n n' l k t
  let f₁ (nDot : ℕ) (t : ℝ) : ℂ :=
    (a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes - (((nDot : ℤ) - 1 : ℤ) : ℝ) * P.T) :
        ℂ) *
      (a (t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T) : ℂ) *
      ddPathPhase P m m' n n' l k t
  let bad : Set ℝ :=
    ⋃ nDot ∈ Finset.range P.N,
      {((m : ℝ) * P.delayRes + (nDot : ℝ) * P.T - P.Q * P.delayRes),
       ((m : ℝ) * P.delayRes + (nDot : ℝ) * P.T + P.Q * P.delayRes)}
  have hbad_null : volume bad = 0 :=
    ((Finset.finite_toSet (Finset.range P.N)).biUnion fun _ _ ↦
      Set.toFinite _).measure_zero volume
  have hae :
      ddPathKernelIntegrand P a m m' n n' l k =ᵐ[volume]
      fun t : ℝ ↦ ∑ nDot ∈ Finset.range P.N, (f₀ nDot t + f₁ nDot t) := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) hbad_null
    by_contra ht_not_bad
    apply ht
    simp only [bad, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, not_exists,
      not_or] at ht_not_bad
    simp only [ddPathKernelIntegrand, cpPulseTrain_apply, pulseTrain_apply, Complex.ofReal_sum,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun nDot hnDot ↦ ?_
    have hnDot_lt : nDot < P.N := Finset.mem_range.mp hnDot
    have hmem0 : nDot ∈ Finset.range (P.N + 1) := Finset.mem_range.mpr (by omega)
    have hmem1 : nDot + 1 ∈ Finset.range (P.N + 1) := Finset.mem_range.mpr (by omega)
    have hne01 : nDot ≠ nDot + 1 := by omega
    have hinner := finset_sum_eq_add_of_two_mem hmem0 hmem1 hne01
      (fun j ↦ (a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes -
          (((j : ℤ) - 1 : ℤ) : ℝ) * P.T) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((n' : ℝ) + (k : ℝ)) *
            (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes)) /
            ((P.N : ℝ) * P.T))) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
        (a (t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))))
      ?_
    · rw [hinner]
      dsimp only [f₀, f₁, ddPathPhase]
      have hcast1 : ((((nDot + 1 : ℕ) : ℤ) - 1 : ℤ) : ℝ) = (nDot : ℝ) := by push_cast; ring
      rw [hcast1]
      ring
    · intro j _ hj0 hj1
      by_contra hterm_ne
      have hmul_ne : a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes -
            (((j : ℤ) - 1 : ℤ) : ℝ) * P.T) *
          a (t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T) ≠ 0 := by
        intro h0
        apply hterm_ne
        have h0c : (a (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes -
            (((j : ℤ) - 1 : ℤ) : ℝ) * P.T) : ℂ) *
            (a (t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T) : ℂ) = 0 := by
          rw [← Complex.ofReal_mul, h0, Complex.ofReal_zero]
        linear_combination
          (Complex.exp (2 * Real.pi * Complex.I *
              ((((n' : ℝ) + (k : ℝ)) *
                (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes)) /
                ((P.N : ℝ) * P.T))) *
            Complex.exp (2 * Real.pi * Complex.I *
              (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
            Complex.exp (-2 * Real.pi * Complex.I *
              (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T)))) * h0c
      have h1 : |t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes -
          (((j : ℤ) - 1 : ℤ) : ℝ) * P.T| ≤ P.Q * P.delayRes := by
        by_contra hgt; push Not at hgt
        rw [a.eq_zero_of_abs_gt hgt, zero_mul] at hmul_ne
        exact hmul_ne rfl
      have h2le : |t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T| ≤ P.Q * P.delayRes := by
        by_contra hgt; push Not at hgt
        rw [a.eq_zero_of_abs_gt hgt, mul_zero] at hmul_ne
        exact hmul_ne rfl
      have h2 : |t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T| < P.Q * P.delayRes := by
        refine lt_of_le_of_ne h2le fun heq ↦ ?_
        rcases abs_eq (mul_nonneg (Nat.cast_nonneg _) P.delayRes_pos.le) |>.mp heq with
          hpos | hneg
        · exact (ht_not_bad nDot hnDot).2 (by linarith)
        · exact (ht_not_bad nDot hnDot).1 (by linarith)
      let d : ℤ := ((m' : ℤ) + (l : ℤ) - (m : ℤ)) + (((j : ℤ) - 1) - (nDot : ℤ)) * (P.M : ℤ)
      have hreal : |(d : ℝ)| * P.delayRes < (2 * (P.Q : ℝ)) * P.delayRes := by
        have heq : (d : ℝ) * P.delayRes =
            (t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T) -
              (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes -
                (((j : ℤ) - 1 : ℤ) : ℝ) * P.T) := by
          dsimp only [d]; push_cast
          rw [add_mul, mul_assoc, P.natCast_M_mul_delayRes]
          ring
        conv_lhs => rw [← abs_of_pos P.delayRes_pos, ← abs_mul, heq]
        calc |(t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T) -
                (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes -
                  (((j : ℤ) - 1 : ℤ) : ℝ) * P.T)|
            ≤ |t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T| +
                |t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes -
                  (((j : ℤ) - 1 : ℤ) : ℝ) * P.T| := abs_sub _ _
          _ < (2 * (P.Q : ℝ)) * P.delayRes := by linarith
      have hd_lt : |d| < 2 * (P.Q : ℤ) := by
        have h' : |(d : ℝ)| < (2 * (P.Q : ℝ)) := lt_of_mul_lt_mul_right hreal P.delayRes_pos.le
        exact_mod_cast h'
      have hm'M : (m' : ℤ) < (P.M : ℤ) := Int.ofNat_lt.mpr m'.isLt
      have hmM : (m : ℤ) < (P.M : ℤ) := Int.ofNat_lt.mpr m.isLt
      have hl_hi : (l : ℤ) ≤ (P.M : ℤ) - 2 * (P.Q : ℤ) := by omega
      have hM : (0 : ℤ) < (P.M : ℤ) := Int.ofNat_lt.mpr P.hM
      have hQM : 2 * (P.Q : ℤ) < (P.M : ℤ) := Int.ofNat_lt.mpr P.hQM
      let q : ℤ := ((j : ℤ) - 1) - (nDot : ℤ)
      have hd_eq : d = ((m' : ℤ) + (l : ℤ) - (m : ℤ)) + q * (P.M : ℤ) := rfl
      rw [hd_eq, abs_lt] at hd_lt
      have hq_lo : -1 ≤ q := by nlinarith
      have hq_hi : q ≤ 0 := by nlinarith
      omega
  have hint0 : ∀ nDot ∈ Finset.range P.N, Integrable (f₀ nDot) volume := by
    intro nDot _
    refine (integrable_ddPathKernel_term a m m' n n' l k (nDot + 1) nDot).congr
      (.of_forall fun t ↦ ?_)
    dsimp only [f₀, ddPathPhase]
    have hcast1 : ((((nDot + 1 : ℕ) : ℤ) - 1 : ℤ) : ℝ) = (nDot : ℝ) := by push_cast; ring
    rw [hcast1]; ring
  have hint1 : ∀ nDot ∈ Finset.range P.N, Integrable (f₁ nDot) volume := by
    intro nDot _
    refine (integrable_ddPathKernel_term a m m' n n' l k nDot nDot).congr
      (.of_forall fun t ↦ ?_)
    dsimp only [f₁, ddPathPhase]; ring
  have hint_sum : ∀ nDot ∈ Finset.range P.N,
      Integrable (fun t : ℝ ↦ f₀ nDot t + f₁ nDot t) volume :=
    fun nDot hn ↦ (hint0 nDot hn).add (hint1 nDot hn)
  rw [integral_congr_ae hae, integral_finsetSum _ hint_sum]
  let c₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I *
      (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
    Complex.exp (2 * Real.pi * Complex.I *
      ((((n' : ℝ) + (k : ℝ)) *
        ((m : ℝ) * P.delayRes - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes)) /
        ((P.N : ℝ) * P.T)))
  let base : ℂ := c₀ * ∫ τ : ℝ,
    ((a (τ - ((((m' : ℤ) + (l : ℤ) - (m : ℤ) : ℤ) : ℝ) * P.delayRes)) : ℂ) +
      (a (τ - ((((m' : ℤ) + (l : ℤ) - (m : ℤ) : ℤ) : ℝ) * P.delayRes) + P.T) : ℂ)) *
    (a τ : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I *
      (((((n : ℤ) - ((n' : ℤ) + k) : ℤ) : ℝ) * τ) / ((P.N : ℝ) * P.T)))
  have hsum_nDot :
      (∑ nDot ∈ Finset.range P.N, ∫ t : ℝ, (f₀ nDot t + f₁ nDot t)) =
      (∑ nDot ∈ Finset.range P.N,
        Complex.exp (-2 * Real.pi * Complex.I *
          (((((n : ℤ) - ((n' : ℤ) + k) : ℤ) : ℝ) * (nDot : ℝ)) / (P.N : ℝ)))) * base := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun nDot _ ↦ ?_
    dsimp only [base]
    let g (τ : ℝ) : ℂ :=
      ((a (τ - ((((m' : ℤ) + (l : ℤ) - (m : ℤ) : ℤ) : ℝ) * P.delayRes)) : ℂ) +
        (a (τ - ((((m' : ℤ) + (l : ℤ) - (m : ℤ) : ℤ) : ℝ) * P.delayRes) + P.T) : ℂ)) *
      (a τ : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I *
          ((((n' : ℝ) + (k : ℝ)) *
            (τ + (nDot : ℝ) * P.T + ((m : ℝ) * P.delayRes -
              (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes))) /
            ((P.N : ℝ) * P.T))) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((n : ℝ) * (τ + (nDot : ℝ) * P.T)) / ((P.N : ℝ) * P.T))))
    have hshift : (∫ t : ℝ, (f₀ nDot t + f₁ nDot t)) = ∫ τ : ℝ, g τ := by
      have hs := integral_sub_right_eq_self (μ := volume) g
        ((m : ℝ) * P.delayRes + (nDot : ℝ) * P.T)
      refine Eq.trans ?_ hs
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [f₀, f₁, ddPathPhase, g]
      have ha1 : t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes - (nDot : ℝ) * P.T =
          t - ((m : ℝ) * P.delayRes + (nDot : ℝ) * P.T) -
            ((((m' : ℤ) + (l : ℤ) - (m : ℤ) : ℤ) : ℝ) * P.delayRes) := by
        push_cast; ring
      have ha2 : t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes -
            (((nDot : ℤ) - 1 : ℤ) : ℝ) * P.T =
          t - ((m : ℝ) * P.delayRes + (nDot : ℝ) * P.T) -
            ((((m' : ℤ) + (l : ℤ) - (m : ℤ) : ℤ) : ℝ) * P.delayRes) + P.T := by
        push_cast; ring
      have ha3 : t - (m : ℝ) * P.delayRes - (nDot : ℝ) * P.T =
          t - ((m : ℝ) * P.delayRes + (nDot : ℝ) * P.T) := by ring
      have he1 :
          Complex.exp (2 * Real.pi * Complex.I *
            ((((n' : ℝ) + (k : ℝ)) *
              (t - (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes)) /
              ((P.N : ℝ) * P.T))) =
          Complex.exp (2 * Real.pi * Complex.I *
            ((((n' : ℝ) + (k : ℝ)) *
              (((t - ((m : ℝ) * P.delayRes + (nDot : ℝ) * P.T) : ℝ) : ℂ) +
                (nDot : ℝ) * P.T + ((m : ℝ) * P.delayRes -
                  (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes))) /
              ((P.N : ℝ) * P.T))) := by
        congr 1; simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]; push_cast
        ring
      have he2 :
          Complex.exp (-2 * Real.pi * Complex.I *
            (((n : ℝ) * (t - (m : ℝ) * P.delayRes)) / ((P.N : ℝ) * P.T))) =
          Complex.exp (-2 * Real.pi * Complex.I *
            (((n : ℝ) *
              (((t - ((m : ℝ) * P.delayRes + (nDot : ℝ) * P.T) : ℝ) : ℂ) +
                (nDot : ℝ) * P.T)) /
              ((P.N : ℝ) * P.T))) := by
        congr 1; simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]; push_cast
        ring
      rw [ha1, ha2, ha3, he1, he2]
      ring
    rw [hshift, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    dsimp only [g]
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I *
            ((((n' : ℝ) + (k : ℝ)) *
              (τ + (nDot : ℝ) * P.T + ((m : ℝ) * P.delayRes -
                (((m' : ℤ) + (l : ℤ) : ℤ) : ℝ) * P.delayRes))) /
              ((P.N : ℝ) * P.T))) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((k : ℝ) * (m' : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((n : ℝ) * (τ + (nDot : ℝ) * P.T)) / ((P.N : ℝ) * P.T))) =
        Complex.exp (-2 * Real.pi * Complex.I *
            (((((n : ℤ) - ((n' : ℤ) + k) : ℤ) : ℝ) * (nDot : ℝ)) / (P.N : ℝ))) *
          (c₀ * Complex.exp (-2 * Real.pi * Complex.I *
            (((((n : ℤ) - ((n' : ℤ) + k) : ℤ) : ℝ) * τ) / ((P.N : ℝ) * P.T)))) := by
      dsimp only [c₀]
      simp only [← Complex.exp_add]
      congr 1; push_cast
      field_simp [Nat.cast_ne_zero.mpr P.hM.ne',
        Nat.cast_ne_zero.mpr P.hN.ne', Complex.ofReal_ne_zero.mpr P.T_ne_zero]
      ring
    linear_combination
      ((a (τ - ((((m' : ℤ) + (l : ℤ) - (m : ℤ) : ℤ) : ℝ) * P.delayRes)) : ℂ) +
        (a (τ - ((((m' : ℤ) + (l : ℤ) - (m : ℤ) : ℤ) : ℝ) * P.delayRes) + P.T) : ℂ)) *
      (a τ : ℂ) * hexp
  rw [hsum_nDot, geometric_exp_sum_N_of_not_dvd P hndvd, zero_mul]

end Papers.arxiv_2206_13382
end
end
