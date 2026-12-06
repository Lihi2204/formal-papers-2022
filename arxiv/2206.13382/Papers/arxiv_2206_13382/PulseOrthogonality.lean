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
public import PaperLib.Analysis.Gabor.Ambiguity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

/-!
# ODDM Transmit Pulse Train and Delay-Doppler Grid Orthogonality

Transmit pulse train `u(t)` (eq. (2)), cyclic-prefix pulse train `u_{cp}(t)`, asymmetric ambiguity
function `A_{g,f}(τ, ν)` (eq. (10)) bridged to `Gabor.Euclidean.stftFun` and
`Gabor.Euclidean.ambiguityFun`, unit energy normalization, and Appendix A / Lemma 1
delay-Doppler grid orthogonality from Hai Lin and Jinhong Yuan, *Multicarrier Modulation on
Delay-Doppler Plane: Achieving Orthogonality with Fine Resolutions* (`arXiv:2206.13382v1`).

## Main definitions

- `pulseTrain`: ODDM transmit pulse train `u(t) = ∑_{ṅ = 0}^{N - 1} a(t - ṅ T)` (eq. (2)).
- `cpPulseTrain`: cyclic-prefix pulse train `u_{cp}(t) = ∑_{ṅ = -1}^{N - 1} a(t - ṅ T)`
  (Section II-C).
- `ddAmbiguity`, `ddAmbiguityReal`: asymmetric ambiguity function
  `A_{g,f}(τ, ν) = ∫ f(t) star(g(t - τ)) e^{-j 2π ν (t - τ)} dt` (eq. (10)).

## Main theorems

- `ddAmbiguity_eq_exp_mul_stftFun`, `ddAmbiguity_eq_exp_mul_ambiguityFun`: exact phase-factor
  bridges to `Gabor.Euclidean.stftFun` and `Gabor.Euclidean.ambiguityFun`.
- `cpPulseTrain_eq_pulseTrain_of_gt`, `cpPulseTrain_eq_zero_of_mem_Ioo`: piecewise agreement and
  guard-interval vanishing of `u_{cp}(t)` (Section II-C).
- `pulseTrain_energy`: unit energy `∫ |u(t)|^2 dt = 1` (Section II-C).
- `ambiguity_u_interior_formula`, `ambiguity_u_interior_eq`: Appendix A eqs. (10)–(11) proving
  exact DD grid orthogonality `A_{u,u}(m T / M, n / (N T)) = δ(m) δ(n)` for `|m| ≤ M - 2Q` and
  `|n| ≤ N - 1`.
- `ambiguity_u_zero_doppler`: exact zero-Doppler orthogonality `A_{u,u}(m T / M, 0) = δ(m)` for
  all `|m| ≤ M - 1`.
- `ambiguity_u_boundary_pos_formula`, `ambiguity_u_boundary_neg_formula`,
  `norm_ambiguity_u_boundary_le`: exact boundary formulas (repairing the spurious `+T` / `ṁ`
  phase factor in eq. (12), `icc2022_CR.tex:724-726, 739`, to the true `m` prefactor) and
  sharp quantitative bound `‖A_{u,u}(m T / M, n / (N T))‖ ≤ 2π |n| Q / (M N^2)` for
  `M - 2Q < |m| ≤ M - 1` and `0 < |n| ≤ N - 1`.

## Source correspondence

From `icc2022_CR.tex` (`arXiv:2206.13382v1`):
- Section II-C, eq. (2) (`icc2022_CR.tex:534-537`): `pulseTrain`, `pulseTrain_energy`.
- Section II-C (`icc2022_CR.tex:555-561`): `cpPulseTrain`, `cpPulseTrain_eq_pulseTrain_of_gt`,
  `cpPulseTrain_eq_zero_of_mem_Ioo`.
- Section II-C, Lemma 1 (eq. (5), `icc2022_CR.tex:563-570`) and Appendix A,
  eqs. (10)–(12) (`icc2022_CR.tex:705-741`): `ddAmbiguity`, `ambiguity_u_interior_formula`,
  `ambiguity_u_interior_eq`, `ambiguity_u_zero_doppler`, `ambiguity_u_boundary_pos_formula`,
  `ambiguity_u_boundary_neg_formula`, `norm_ambiguity_u_boundary_le` (see `README.md`,
  `Formalization Notes`, for boundary orthogonality and the eq. (12) phase prefactor note).
-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2206_13382

/-! ### 1. Transmit Pulse Train `u(t)` and CP Pulse Train `u_{cp}(t)` -/

/-- ODDM transmit pulse train `u(t) = ∑_{ṅ = 0}^{N - 1} a(t - ṅ T)` (eq. (2),
`icc2022_CR.tex:535`). -/
def pulseTrain (P : DDSystemParams) (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ nDot ∈ Finset.range P.N, a (t - (nDot : ℝ) * P.T)

theorem pulseTrain_def (P : DDSystemParams) (a : ℝ → ℝ) :
    pulseTrain P a = fun t : ℝ ↦ ∑ nDot ∈ Finset.range P.N, a (t - (nDot : ℝ) * P.T) := by
  unfold pulseTrain; rfl

@[simp]
theorem pulseTrain_apply (P : DDSystemParams) (a : ℝ → ℝ) (t : ℝ) :
    pulseTrain P a t = ∑ nDot ∈ Finset.range P.N, a (t - (nDot : ℝ) * P.T) := by
  unfold pulseTrain; rfl

/-- Cyclic-prefix extended pulse train `u_{cp}(t) = ∑_{ṅ = -1}^{N - 1} a(t - ṅ T)`
(Section II-C, `icc2022_CR.tex:556`), indexed by `k ∈ {0, ..., N}` via `ṅ = k - 1`. -/
def cpPulseTrain (P : DDSystemParams) (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (P.N + 1), a (t - (((k : ℤ) - 1 : ℤ) : ℝ) * P.T)

theorem cpPulseTrain_def (P : DDSystemParams) (a : ℝ → ℝ) :
    cpPulseTrain P a =
      fun t : ℝ ↦ ∑ k ∈ Finset.range (P.N + 1), a (t - (((k : ℤ) - 1 : ℤ) : ℝ) * P.T) := by
  unfold cpPulseTrain; rfl

@[simp]
theorem cpPulseTrain_apply (P : DDSystemParams) (a : ℝ → ℝ) (t : ℝ) :
    cpPulseTrain P a t =
      ∑ k ∈ Finset.range (P.N + 1), a (t - (((k : ℤ) - 1 : ℤ) : ℝ) * P.T) := by
  unfold cpPulseTrain; rfl

/-- Decomposition `u_{cp}(t) = a(t + T) + u(t)` separating the CP pulse from `u(t)`. -/
theorem cpPulseTrain_eq_add_pulseTrain (P : DDSystemParams) (a : ℝ → ℝ) (t : ℝ) :
    cpPulseTrain P a t = a (t + P.T) + pulseTrain P a t := by
  rw [cpPulseTrain_apply, Finset.sum_range_succ', pulseTrain_apply, add_comm]
  congr 1
  · simp only [Nat.cast_zero, zero_sub, Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Int.cast_natCast]

/-! ### 2. Asymmetric Ambiguity Function and Bridge to `Gabor.Euclidean` -/

/-- Asymmetric ambiguity function `A_{g,f}(τ, ν) = ∫ f(t) star(g(t - τ)) e^{-j 2π ν (t - τ)} dt`
used in eq. (10) (`icc2022_CR.tex:709`). -/
def ddAmbiguity (g f : ℝ → ℂ) (τ ν : ℝ) : ℂ :=
  ∫ t : ℝ, f t * star (g (t - τ)) *
    Complex.exp (-2 * Real.pi * Complex.I * (((t - τ) * ν : ℝ) : ℂ))

theorem ddAmbiguity_def (g f : ℝ → ℂ) (τ ν : ℝ) :
    ddAmbiguity g f τ ν =
      ∫ t : ℝ, f t * star (g (t - τ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (((t - τ) * ν : ℝ) : ℂ)) := by
  unfold ddAmbiguity; rfl

@[simp]
theorem ddAmbiguity_apply (g f : ℝ → ℂ) (τ ν : ℝ) :
    ddAmbiguity g f τ ν =
      ∫ t : ℝ, f t * star (g (t - τ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (((t - τ) * ν : ℝ) : ℂ)) := by
  unfold ddAmbiguity; rfl

/-- Exact bridge between `ddAmbiguity` and `Gabor.Euclidean.stftFun`:
`A_{g,f}(τ, ν) = e^{j 2π τ ν} V_g f(τ, ν)`. -/
theorem ddAmbiguity_eq_exp_mul_stftFun (g f : ℝ → ℂ) (τ ν : ℝ) :
    ddAmbiguity g f τ ν =
      Complex.exp (2 * Real.pi * Complex.I * ((τ * ν : ℝ) : ℂ)) *
        Gabor.Euclidean.stftFun g f τ ν := by
  rw [ddAmbiguity_apply, Gabor.Euclidean.stftFun_apply, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  have hexp : Complex.exp (-2 * Real.pi * Complex.I * (((t - τ) * ν : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((τ * ν : ℝ) : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((t * ν : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring_nf

/-- Exact bridge between `ddAmbiguity` and `Gabor.Euclidean.ambiguityFun`:
`A_{g,f}(τ, ν) = e^{j π τ ν} A^{sym}_{g,f}(τ, ν)`. -/
theorem ddAmbiguity_eq_exp_mul_ambiguityFun (g f : ℝ → ℂ) (τ ν : ℝ) :
    ddAmbiguity g f τ ν =
      Complex.exp (Real.pi * Complex.I * ((τ * ν : ℝ) : ℂ)) *
        Gabor.Euclidean.ambiguityFun g f τ ν := by
  rw [ddAmbiguity_eq_exp_mul_stftFun, Gabor.Euclidean.ambiguityFun_eq_exp_mul_stftFun]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Evaluation of `ddAmbiguity` for real-valued pulses `g, f : ℝ → ℝ` at DD grid offset
`(m * (T / M), n * (1 / (N * T)))`. -/
def ddAmbiguityReal (P : DDSystemParams) (g f : ℝ → ℝ) (m n : ℤ) : ℂ :=
  ddAmbiguity (fun t ↦ (g t : ℂ)) (fun t ↦ (f t : ℂ))
    ((m : ℝ) * P.delayRes) ((n : ℝ) * P.dopplerRes)

theorem ddAmbiguityReal_def (P : DDSystemParams) (g f : ℝ → ℝ) (m n : ℤ) :
    ddAmbiguityReal P g f m n =
      ddAmbiguity (fun t ↦ (g t : ℂ)) (fun t ↦ (f t : ℂ))
        ((m : ℝ) * P.delayRes) ((n : ℝ) * P.dopplerRes) :=
  by rfl

/-! ### 3. Support, Guard Interval, Disjointness, and Energy of `u(t)` and `u_{cp}(t)` -/

private lemma halfSupport_lt_half_T (P : DDSystemParams) :
    P.Q * P.delayRes < P.T / 2 := by
  have hQM : (2 * (P.Q : ℝ)) < (P.M : ℝ) := by exact_mod_cast P.hQM
  have hM : (0 : ℝ) < P.M := P.M_pos_real
  have hT : 0 < P.T := P.hT
  rw [DDSystemParams.delayRes_def]
  rw [show P.Q * (P.T / P.M) = (P.Q * P.T) / P.M by ring, div_lt_div_iff₀ hM (by norm_num)]
  nlinarith

private lemma two_mul_halfSupport_lt_T (P : DDSystemParams) :
    2 * (P.Q * P.delayRes) < P.T := by
  linarith [halfSupport_lt_half_T P]

/-- `u(t) = 0` for `t < -Q * (T / M)`. -/
theorem pulseTrain_eq_zero_of_lt {P : DDSystemParams} (a : SqrtNyquistPulse P) {t : ℝ}
    (ht : t < -(P.Q * P.delayRes)) : pulseTrain P a t = 0 := by
  rw [pulseTrain_apply]
  refine Finset.sum_eq_zero fun nDot _ ↦ a.eq_zero_of_lt_neg ?_
  have hn : (0 : ℝ) ≤ (nDot : ℝ) * P.T := mul_nonneg (Nat.cast_nonneg _) P.hT.le
  linarith

/-- `u(t) = 0` for `t > (N - 1) * T + Q * (T / M)`. -/
theorem pulseTrain_eq_zero_of_gt {P : DDSystemParams} (a : SqrtNyquistPulse P) {t : ℝ}
    (ht : ((P.N : ℝ) - 1) * P.T + P.Q * P.delayRes < t) : pulseTrain P a t = 0 := by
  rw [pulseTrain_apply]
  refine Finset.sum_eq_zero fun nDot hnDot ↦ a.eq_zero_of_gt ?_
  have hn1 : (nDot : ℝ) ≤ (P.N : ℝ) - 1 := by
    have hlt : nDot < P.N := Finset.mem_range.mp hnDot
    have hcast : ((nDot + 1 : ℕ) : ℝ) ≤ (P.N : ℝ) := Nat.cast_le.mpr hlt
    push_cast at hcast
    linarith
  have hmul : (nDot : ℝ) * P.T ≤ ((P.N : ℝ) - 1) * P.T :=
    mul_le_mul_of_nonneg_right hn1 P.hT.le
  linarith

/-- `u_{cp}(t) = u(t)` whenever `t > -T + Q * (T / M)` (and in particular on
`(-Q * (T / M), (N - 1) * T + Q * (T / M))`, `icc2022_CR.tex:561`). -/
theorem cpPulseTrain_eq_pulseTrain_of_gt {P : DDSystemParams} (a : SqrtNyquistPulse P) {t : ℝ}
    (ht : -P.T + P.Q * P.delayRes < t) : cpPulseTrain P a t = pulseTrain P a t := by
  rw [cpPulseTrain_eq_add_pulseTrain, a.eq_zero_of_gt (by linarith), zero_add]

/-- `u_{cp}(t) = 0` in the guard interval `(-T + Q * (T / M), -Q * (T / M))`
(`icc2022_CR.tex:561`). -/
theorem cpPulseTrain_eq_zero_of_mem_Ioo {P : DDSystemParams} (a : SqrtNyquistPulse P) {t : ℝ}
    (ht : t ∈ Set.Ioo (-P.T + P.Q * P.delayRes) (-(P.Q * P.delayRes))) :
    cpPulseTrain P a t = 0 := by
  rw [cpPulseTrain_eq_pulseTrain_of_gt a ht.1, pulseTrain_eq_zero_of_lt a ht.2]

/-- `u_{cp}(t) = 0` for `t < -T - Q * (T / M)`. -/
theorem cpPulseTrain_eq_zero_of_lt {P : DDSystemParams} (a : SqrtNyquistPulse P) {t : ℝ}
    (ht : t < -P.T - P.Q * P.delayRes) : cpPulseTrain P a t = 0 := by
  rw [cpPulseTrain_eq_add_pulseTrain, a.eq_zero_of_lt_neg (by linarith),
    pulseTrain_eq_zero_of_lt a (by linarith [P.hT]), add_zero]

/-- `u_{cp}(t) = 0` for `t > (N - 1) * T + Q * (T / M)`. -/
theorem cpPulseTrain_eq_zero_of_gt {P : DDSystemParams} (a : SqrtNyquistPulse P) {t : ℝ}
    (ht : ((P.N : ℝ) - 1) * P.T + P.Q * P.delayRes < t) : cpPulseTrain P a t = 0 := by
  have hgt : -P.T + P.Q * P.delayRes < t := by
    have hN1 : (0 : ℝ) ≤ ((P.N : ℝ) - 1) * P.T := by
      have : (1 : ℝ) ≤ (P.N : ℝ) := Nat.one_le_cast.mpr P.hN
      nlinarith [P.hT]
    linarith [P.hT]
  rw [cpPulseTrain_eq_pulseTrain_of_gt a hgt, pulseTrain_eq_zero_of_gt a ht]

/-- Distinct integer translates `a(t - n₁ T)` and `a(t - n₂ T)` have disjoint supports. -/
theorem shifted_pulse_mul_eq_zero_of_ne {P : DDSystemParams} (a : SqrtNyquistPulse P)
    {n₁ n₂ : ℤ} (hne : n₁ ≠ n₂) (t : ℝ) :
    a (t - (n₁ : ℝ) * P.T) * a (t - (n₂ : ℝ) * P.T) = 0 := by
  by_cases h1 : P.Q * P.delayRes < |t - (n₁ : ℝ) * P.T|
  · simp [a.eq_zero_of_abs_gt h1]
  · by_cases h2 : P.Q * P.delayRes < |t - (n₂ : ℝ) * P.T|
    · simp [a.eq_zero_of_abs_gt h2]
    · exfalso
      push Not at h1 h2
      have hdiff : |((n₂ : ℝ) - (n₁ : ℝ)) * P.T| ≤ 2 * (P.Q * P.delayRes) := by
        have heq : ((n₂ : ℝ) - (n₁ : ℝ)) * P.T =
            (t - (n₁ : ℝ) * P.T) - (t - (n₂ : ℝ) * P.T) := by ring
        rw [heq]
        calc |(t - (n₁ : ℝ) * P.T) - (t - (n₂ : ℝ) * P.T)|
            ≤ |t - (n₁ : ℝ) * P.T| + |t - (n₂ : ℝ) * P.T| := abs_sub _ _
          _ ≤ 2 * (P.Q * P.delayRes) := by linarith
      have habs_ge : (1 : ℝ) ≤ |(n₂ : ℝ) - (n₁ : ℝ)| := by
        have hsub : n₂ - n₁ ≠ 0 := sub_ne_zero.mpr hne.symm
        have h1z : (1 : ℤ) ≤ |n₂ - n₁| := Int.one_le_abs hsub
        have h1r : ((1 : ℤ) : ℝ) ≤ ((|n₂ - n₁| : ℤ) : ℝ) := Int.cast_le.mpr h1z
        simpa [Int.cast_abs] using h1r
      rw [abs_mul, abs_of_pos P.hT] at hdiff
      have hT_le : P.T ≤ |(n₂ : ℝ) - (n₁ : ℝ)| * P.T := by nlinarith [P.hT]
      linarith [two_mul_halfSupport_lt_T P]

/-- Pointwise square of `u(t)` decomposes into the sum of squares of its pulses. -/
theorem pulseTrain_sq {P : DDSystemParams} (a : SqrtNyquistPulse P) (t : ℝ) :
    (pulseTrain P a t) ^ 2 = ∑ nDot ∈ Finset.range P.N, (a (t - (nDot : ℝ) * P.T)) ^ 2 := by
  rw [pulseTrain_apply, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single n₁]
  · rw [sq]
  · intro n₂ _ hne
    exact shifted_pulse_mul_eq_zero_of_ne a (Nat.cast_injective.ne hne.symm) t
  · intro hn₁'
    exact False.elim (hn₁' hn₁)

private lemma integrable_finset_sum' {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) =
        (fun t : ℝ ↦ f a t + ∑ i ∈ s, f i t) := by
      ext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_finset_sum' {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, MemLp (f i) 2 volume) :
    MemLp (fun t : ℝ ↦ ∑ i ∈ s, f i t) 2 volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) =
        (fun t : ℝ ↦ f a t + ∑ i ∈ s, f i t) := by
      ext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Integrability of `u(t)`. -/
lemma pulseTrain_integrable {P : DDSystemParams} (a : SqrtNyquistPulse P) :
    Integrable (pulseTrain P a) volume := by
  rw [pulseTrain_def]
  exact integrable_finset_sum' _ _ fun nDot _ ↦
    a.integrable.comp_sub_right ((nDot : ℝ) * P.T)

/-- Square-integrability (`L²`) of `u(t)`. -/
lemma pulseTrain_memLp_two {P : DDSystemParams} (a : SqrtNyquistPulse P) :
    MemLp (pulseTrain P a) 2 volume := by
  rw [pulseTrain_def]
  exact memLp_finset_sum' _ _ fun nDot _ ↦
    a.memLp_two.comp_measurePreserving (measurePreserving_sub_right volume ((nDot : ℝ) * P.T))

/-- Integrability of `u_{cp}(t)`. -/
lemma cpPulseTrain_integrable {P : DDSystemParams} (a : SqrtNyquistPulse P) :
    Integrable (cpPulseTrain P a) volume := by
  rw [cpPulseTrain_def]
  exact integrable_finset_sum' _ _ fun k _ ↦
    a.integrable.comp_sub_right ((((k : ℤ) - 1 : ℤ) : ℝ) * P.T)

/-- Square-integrability (`L²`) of `u_{cp}(t)`. -/
lemma cpPulseTrain_memLp_two {P : DDSystemParams} (a : SqrtNyquistPulse P) :
    MemLp (cpPulseTrain P a) 2 volume := by
  rw [cpPulseTrain_def]
  exact memLp_finset_sum' _ _ fun k _ ↦
    a.memLp_two.comp_measurePreserving
      (measurePreserving_sub_right volume ((((k : ℤ) - 1 : ℤ) : ℝ) * P.T))

private lemma integral_finset_sum_of_integrable {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ t : ℝ, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have ha_int : Integrable (f a) volume := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) volume :=
      integrable_finset_sum' s _ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add ha_int hs_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Unit energy normalization `∫ |u(t)|^2 dt = 1` of the ODDM transmit pulse train
(`icc2022_CR.tex:537`). -/
theorem pulseTrain_energy {P : DDSystemParams} (a : SqrtNyquistPulse P) :
    ∫ t : ℝ, (pulseTrain P a t) ^ 2 = 1 := by
  simp_rw [pulseTrain_sq]
  have hint : ∀ nDot ∈ Finset.range P.N,
      Integrable (fun t : ℝ ↦ (a (t - (nDot : ℝ) * P.T)) ^ 2) volume := by
    intro nDot _
    have h1 : Integrable (fun t : ℝ ↦ (a t) ^ 2) volume := by
      simpa [sq] using a.integrable_mul_shift 0
    exact h1.comp_sub_right ((nDot : ℝ) * P.T)
  rw [integral_finset_sum_of_integrable _ _ hint]
  have hterm : ∀ nDot : ℕ, ∫ t : ℝ, (a (t - (nDot : ℝ) * P.T)) ^ 2 = 1 / (P.N : ℝ) := by
    intro nDot
    rw [integral_sub_right_eq_self (fun t : ℝ ↦ (a t) ^ 2) ((nDot : ℝ) * P.T), a.energy]
  simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [P.N_ne_zero]

/-! ### 4. Appendix A & Lemma 1: DD Grid Orthogonality of `u(t)` -/

private lemma geometric_exp_sum_N (P : DDSystemParams) (n : ℤ) :
    (∑ nDot ∈ Finset.range P.N,
      Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ)))) =
      if (P.N : ℤ) ∣ n then (P.N : ℂ) else 0 := by
  let w : ℂ := Complex.exp (-2 * Real.pi * Complex.I * ((n : ℝ) / (P.N : ℝ)))
  have hpow : ∀ nDot : ℕ,
      Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ))) =
        w ^ nDot := by
    intro nDot
    dsimp only [w]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hpow]
  by_cases hdvd : (P.N : ℤ) ∣ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hdvd))]
    rcases hdvd with ⟨k, rfl⟩
    have hw1 : w = 1 := by
      dsimp only [w]
      have hN : (P.N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.hN.ne'
      have harg : -2 * Real.pi * Complex.I * ((((P.N : ℤ) * k : ℤ) : ℝ) / (P.N : ℝ)) =
          ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hN]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hw1]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hdvd h))]
    have hw_ne : w ≠ 1 := by
      intro hw1
      rw [Complex.exp_eq_one_iff] at hw1
      rcases hw1 with ⟨k, hk⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : -((n : ℝ) / (P.N : ℝ)) = (k : ℝ) := by
        have h1 : (2 * Real.pi * Complex.I : ℂ) * (-((n : ℝ) / (P.N : ℝ)) : ℂ) =
            (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by
          calc (2 * Real.pi * Complex.I : ℂ) * (-((n : ℝ) / (P.N : ℝ)) : ℂ)
              = -2 * Real.pi * Complex.I * ((n : ℝ) / (P.N : ℝ)) := by push_cast; ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
            _ = (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by ring
        have h2 := mul_left_cancel₀ h2pi h1
        exact_mod_cast h2
      have hnk : n = (P.N : ℤ) * (-k) := by
        have h3 : (n : ℝ) = ((P.N : ℤ) * (-k) : ℤ) := by
          push_cast
          field_simp [P.N_ne_zero] at hdiv ⊢
          linarith
        exact_mod_cast h3
      exact hdvd ⟨-k, hnk⟩
    have hwN : w ^ P.N = 1 := by
      dsimp only [w]
      rw [← Complex.exp_nat_mul]
      have hN : (P.N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.hN.ne'
      have harg : (P.N : ℂ) * (-2 * Real.pi * Complex.I * ((n : ℝ) / (P.N : ℝ))) =
          ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hN]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have htelescope : (w - 1) * (∑ i ∈ Finset.range P.N, w ^ i) = w ^ P.N - 1 := by
      have h1 : w * (∑ i ∈ Finset.range P.N, w ^ i) = ∑ i ∈ Finset.range P.N, w ^ (i + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_succ']
      have h2 : ∑ i ∈ Finset.range (P.N + 1), w ^ i = (∑ i ∈ Finset.range P.N, w ^ i) + w ^ P.N :=
        Finset.sum_range_succ _ P.N
      have h3 : ∑ i ∈ Finset.range (P.N + 1), w ^ i = 1 + ∑ i ∈ Finset.range P.N, w ^ (i + 1) := by
        rw [Finset.sum_range_succ', pow_zero, add_comm]
      linear_combination h1 + h2 - h3
    rw [hwN, sub_self] at htelescope
    exact (mul_eq_zero.mp htelescope).resolve_left (sub_ne_zero.mpr hw_ne)

private lemma geometric_exp_sum_Ico_one_N (P : DDSystemParams) (n : ℤ)
    (hndvd : ¬ (P.N : ℤ) ∣ n) :
    (∑ nDot ∈ Finset.Ico 1 P.N,
      Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ)))) = -1 := by
  have hsum := geometric_exp_sum_N P n
  have hN : 0 < P.N := P.hN
  have hsplit : Finset.range P.N = insert 0 (Finset.Ico 1 P.N) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hndvd h)), hsplit,
    Finset.sum_insert (by simp)] at hsum
  push_cast at hsum
  simp only [mul_zero, zero_div, Complex.exp_zero] at hsum
  linear_combination hsum

private lemma geometric_exp_sum_range_sub_one (P : DDSystemParams) (n : ℤ)
    (hndvd : ¬ (P.N : ℤ) ∣ n) :
    (∑ nDot ∈ Finset.range (P.N - 1),
      Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ)))) =
      -Complex.exp (-2 * Real.pi * Complex.I *
        (((n : ℝ) * ((P.N - 1 : ℕ) : ℝ)) / (P.N : ℝ))) := by
  have hsum := geometric_exp_sum_N P n
  have hN1 : P.N - 1 + 1 = P.N := Nat.sub_add_cancel P.hN
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hndvd h)), ← hN1, Finset.sum_range_succ,
    hN1] at hsum
  linear_combination hsum

private lemma dvd_iff_eq_zero_of_abs_lt {N : ℕ} (hN : 0 < N) {n : ℤ} (hn : |n| ≤ (N : ℤ) - 1) :
    (N : ℤ) ∣ n ↔ n = 0 := by
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : k = 0
    · simp [hk]
    · exfalso
      have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      have hN1 : (1 : ℤ) ≤ (N : ℤ) := by omega
      have habs : |(N : ℤ) * k| = (N : ℤ) * |k| := by
        rw [abs_mul, abs_of_nonneg (by omega)]
      nlinarith
  · rintro rfl
    exact dvd_zero _

private lemma integrable_shifted_pulse_product_exp {P : DDSystemParams} (a : SqrtNyquistPulse P)
    (s₁ s₂ c ν : ℝ) :
    Integrable (fun t : ℝ ↦
      ((a (t - s₁) : ℂ) * (a (t - s₂) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((t - c) * ν : ℝ) : ℂ)))) volume := by
  have hint0 : Integrable (fun t : ℝ ↦ a t * a (t - (s₂ - s₁))) volume :=
    a.integrable_mul_shift (s₂ - s₁)
  have hint1 : Integrable (fun t : ℝ ↦ a (t - s₁) * a (t - s₂)) volume := by
    simpa [sub_sub] using hint0.comp_sub_right s₁
  have hintc : Integrable (fun t : ℝ ↦ ((a (t - s₁) * a (t - s₂) : ℝ) : ℂ)) volume :=
    hint1.ofReal
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (((t - c) * ν : ℝ) : ℂ))) volume := by
    fun_prop
  have hnorm : ∀ t : ℝ,
      ‖Complex.exp (-2 * Real.pi * Complex.I * (((t - c) * ν : ℝ) : ℂ))‖ ≤ 1 := by
    intro t
    have harg : -2 * Real.pi * Complex.I * (((t - c) * ν : ℝ) : ℂ) =
        (((-2 * Real.pi * ((t - c) * ν)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hbdd := hintc.bdd_mul hmeas (.of_forall hnorm)
  refine hbdd.congr (.of_forall fun t ↦ ?_)
  dsimp only
  push_cast
  ring

private lemma single_pulse_shifted_integral {P : DDSystemParams} (a : SqrtNyquistPulse P)
    (nDot : ℕ) (mDot n : ℤ) :
    (∫ t : ℝ,
      ((a (t - (nDot : ℝ) * P.T) : ℂ) *
        (a (t - (nDot : ℝ) * P.T - (mDot : ℝ) * P.delayRes) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((t - (mDot : ℝ) * P.delayRes) *
            ((n : ℝ) * P.dopplerRes) : ℝ) : ℂ)))) =
      Complex.exp (2 * Real.pi * Complex.I *
          (((mDot : ℝ) * (n : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
        Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ))) *
        ∫ τ : ℝ, ((a τ : ℂ) * (a (τ - (mDot : ℝ) * P.delayRes) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * τ) / ((P.N : ℝ) * P.T)))) := by
  let c : ℂ := Complex.exp (2 * Real.pi * Complex.I *
      (((mDot : ℝ) * (n : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
    Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ)))
  have hshift :
      (∫ t : ℝ,
        ((a (t - (nDot : ℝ) * P.T) : ℂ) *
          (a (t - (nDot : ℝ) * P.T - (mDot : ℝ) * P.delayRes) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((t - (mDot : ℝ) * P.delayRes) *
              ((n : ℝ) * P.dopplerRes) : ℝ) : ℂ)))) =
      ∫ τ : ℝ,
        ((a τ : ℂ) * (a (τ - (mDot : ℝ) * P.delayRes) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((τ + (nDot : ℝ) * P.T - (mDot : ℝ) * P.delayRes) *
              ((n : ℝ) * P.dopplerRes) : ℝ) : ℂ))) := by
    rw [← integral_sub_right_eq_self
      (fun τ : ℝ ↦ ((a τ : ℂ) * (a (τ - (mDot : ℝ) * P.delayRes) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((τ + (nDot : ℝ) * P.T - (mDot : ℝ) * P.delayRes) *
            ((n : ℝ) * P.dopplerRes) : ℝ) : ℂ))))
      ((nDot : ℝ) * P.T)]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    push_cast
    ring_nf
  rw [hshift, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  have hexp :
      Complex.exp (-2 * Real.pi * Complex.I *
        (((τ + (nDot : ℝ) * P.T - (mDot : ℝ) * P.delayRes) *
          ((n : ℝ) * P.dopplerRes) : ℝ) : ℂ)) =
      c * Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * τ) / ((P.N : ℝ) * P.T))) := by
    dsimp only [c]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [DDSystemParams.delayRes_def, DDSystemParams.dopplerRes_def]
    push_cast
    field_simp [P.M_ne_zero, P.N_ne_zero, P.T_ne_zero]
    ring
  dsimp only
  rw [hexp]
  ring

private lemma int_gap_bound_of_pulse_mul_ne_zero {P : DDSystemParams} (a : SqrtNyquistPulse P)
    {n₁ n₂ : ℕ} {m : ℤ} {t : ℝ}
    (hne : a (t - (n₁ : ℝ) * P.T) * a (t - (m : ℝ) * P.delayRes - (n₂ : ℝ) * P.T) ≠ 0) :
    |(((n₁ : ℤ) - (n₂ : ℤ)) * (P.M : ℤ) - m : ℤ)| ≤ 2 * (P.Q : ℤ) := by
  have h1 : |t - (n₁ : ℝ) * P.T| ≤ P.Q * P.delayRes := by
    by_contra hgt
    push Not at hgt
    simp [a.eq_zero_of_abs_gt hgt] at hne
  have h2 : |t - (m : ℝ) * P.delayRes - (n₂ : ℝ) * P.T| ≤ P.Q * P.delayRes := by
    by_contra hgt
    push Not at hgt
    simp [a.eq_zero_of_abs_gt hgt] at hne
  have hreal : |((((n₁ : ℤ) - (n₂ : ℤ)) * (P.M : ℤ) - m : ℤ) : ℝ)| * P.delayRes ≤
      (2 * (P.Q : ℝ)) * P.delayRes := by
    have heq : ((((n₁ : ℤ) - (n₂ : ℤ)) * (P.M : ℤ) - m : ℤ) : ℝ) * P.delayRes =
        (t - (m : ℝ) * P.delayRes - (n₂ : ℝ) * P.T) - (t - (n₁ : ℝ) * P.T) := by
      push_cast
      rw [sub_mul, mul_assoc, P.natCast_M_mul_delayRes]
      ring
    conv_lhs => rw [← abs_of_pos P.delayRes_pos, ← abs_mul, heq]
    calc |(t - (m : ℝ) * P.delayRes - (n₂ : ℝ) * P.T) - (t - (n₁ : ℝ) * P.T)|
        ≤ |t - (m : ℝ) * P.delayRes - (n₂ : ℝ) * P.T| + |t - (n₁ : ℝ) * P.T| := abs_sub _ _
      _ ≤ (2 * (P.Q : ℝ)) * P.delayRes := by linarith
  have hreal' : |((((n₁ : ℤ) - (n₂ : ℤ)) * (P.M : ℤ) - m : ℤ) : ℝ)| ≤ (2 * (P.Q : ℝ)) :=
    le_of_mul_le_mul_right hreal P.delayRes_pos
  exact_mod_cast hreal'

private lemma int_gap_lt_of_pulse_mul_ne_zero_of_not_boundary {P : DDSystemParams}
    (a : SqrtNyquistPulse P) {n₁ n₂ : ℕ} {m : ℤ} {t : ℝ}
    (ht_lo : t ≠ (n₁ : ℝ) * P.T - P.Q * P.delayRes)
    (ht_hi : t ≠ (n₁ : ℝ) * P.T + P.Q * P.delayRes)
    (hne : a (t - (n₁ : ℝ) * P.T) * a (t - (m : ℝ) * P.delayRes - (n₂ : ℝ) * P.T) ≠ 0) :
    |(((n₁ : ℤ) - (n₂ : ℤ)) * (P.M : ℤ) - m : ℤ)| < 2 * (P.Q : ℤ) := by
  have h1le : |t - (n₁ : ℝ) * P.T| ≤ P.Q * P.delayRes := by
    by_contra hgt
    push Not at hgt
    simp [a.eq_zero_of_abs_gt hgt] at hne
  have h1 : |t - (n₁ : ℝ) * P.T| < P.Q * P.delayRes := by
    refine lt_of_le_of_ne h1le ?_
    intro heq
    rcases abs_eq (mul_nonneg (Nat.cast_nonneg _) P.delayRes_pos.le) |>.mp heq with hpos | hneg
    · exact ht_hi (by linarith)
    · exact ht_lo (by linarith)
  have h2 : |t - (m : ℝ) * P.delayRes - (n₂ : ℝ) * P.T| ≤ P.Q * P.delayRes := by
    by_contra hgt
    push Not at hgt
    simp [a.eq_zero_of_abs_gt hgt] at hne
  have hreal : |((((n₁ : ℤ) - (n₂ : ℤ)) * (P.M : ℤ) - m : ℤ) : ℝ)| * P.delayRes <
      (2 * (P.Q : ℝ)) * P.delayRes := by
    have heq : ((((n₁ : ℤ) - (n₂ : ℤ)) * (P.M : ℤ) - m : ℤ) : ℝ) * P.delayRes =
        (t - (m : ℝ) * P.delayRes - (n₂ : ℝ) * P.T) - (t - (n₁ : ℝ) * P.T) := by
      push_cast
      rw [sub_mul, mul_assoc, P.natCast_M_mul_delayRes]
      ring
    conv_lhs => rw [← abs_of_pos P.delayRes_pos, ← abs_mul, heq]
    calc |(t - (m : ℝ) * P.delayRes - (n₂ : ℝ) * P.T) - (t - (n₁ : ℝ) * P.T)|
        ≤ |t - (m : ℝ) * P.delayRes - (n₂ : ℝ) * P.T| + |t - (n₁ : ℝ) * P.T| := abs_sub _ _
      _ < (2 * (P.Q : ℝ)) * P.delayRes := by linarith
  have hreal' : |((((n₁ : ℤ) - (n₂ : ℤ)) * (P.M : ℤ) - m : ℤ) : ℝ)| < (2 * (P.Q : ℝ)) :=
    lt_of_mul_lt_mul_right hreal P.delayRes_pos.le
  exact_mod_cast hreal'

private lemma complex_pulse_term_eq_zero_of_mul_eq_zero {x y : ℝ} (z : ℂ) (h : x * y = 0) :
    (x : ℂ) * (y : ℂ) * z = 0 := by
  have hcz : ((x * y : ℝ) : ℂ) = 0 := by exact_mod_cast h
  calc (x : ℂ) * (y : ℂ) * z = ((x * y : ℝ) : ℂ) * z := by push_cast; ring
    _ = 0 := by rw [hcz, zero_mul]

/-- Appendix A, eq. (10) (`icc2022_CR.tex:709-712`): exact interior ambiguity decomposition for
`|m| ≤ M - 2Q` and arbitrary `n : ℤ`. -/
theorem ambiguity_u_interior_formula {P : DDSystemParams} (a : SqrtNyquistPulse P)
    {m : ℤ} (hm : |m| ≤ (P.M : ℤ) - 2 * (P.Q : ℤ)) (n : ℤ) :
    ddAmbiguityReal P (pulseTrain P a) (pulseTrain P a) m n =
      Complex.exp (2 * Real.pi * Complex.I *
          (((m : ℝ) * (n : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
        (∑ nDot ∈ Finset.range P.N,
          Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ)))) *
        ∫ τ : ℝ, ((a τ : ℂ) * (a (τ - (m : ℝ) * P.delayRes) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * τ) / ((P.N : ℝ) * P.T)))) := by
  rw [ddAmbiguityReal_def, ddAmbiguity_apply]
  let bad : Set ℝ :=
    ⋃ n₁ ∈ Finset.range P.N,
      {((n₁ : ℝ) * P.T - P.Q * P.delayRes), ((n₁ : ℝ) * P.T + P.Q * P.delayRes)}
  have hbad_null : volume bad = 0 :=
    ((Finset.finite_toSet (Finset.range P.N)).biUnion fun n₁ _ ↦
      Set.toFinite _).measure_zero volume
  have hae_integrand :
      (fun t : ℝ ↦ ((pulseTrain P a t : ℝ) : ℂ) *
        star ((pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((t - (m : ℝ) * P.delayRes) * ((n : ℝ) * P.dopplerRes) : ℝ) : ℂ))) =ᵐ[volume]
      (fun t : ℝ ↦ ∑ nDot ∈ Finset.range P.N,
        ((a (t - (nDot : ℝ) * P.T) : ℂ) *
          (a (t - (nDot : ℝ) * P.T - (m : ℝ) * P.delayRes) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((t - (m : ℝ) * P.delayRes) * ((n : ℝ) * P.dopplerRes) : ℝ) : ℂ)))) := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) hbad_null
    by_contra ht_not_bad
    apply ht
    simp only [bad, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, not_exists,
      not_or] at ht_not_bad
    simp only [star_sum, Complex.star_def, Complex.conj_ofReal, pulseTrain_apply,
      Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
    rw [Finset.sum_eq_single n₁]
    · congr 2
      congr 1
      ring_nf
    · intro n₂ _ hne
      refine complex_pulse_term_eq_zero_of_mul_eq_zero _ ?_
      by_contra hmul_ne
      have hlt := int_gap_lt_of_pulse_mul_ne_zero_of_not_boundary a
        (ht_not_bad n₁ hn₁).1 (ht_not_bad n₁ hn₁).2 hmul_ne
      rw [abs_lt] at hlt
      rw [abs_le] at hm
      have hM : (0 : ℤ) < (P.M : ℤ) := by exact_mod_cast P.hM
      have hQ : (0 : ℤ) < (P.Q : ℤ) := by exact_mod_cast P.hQ
      have hneZ : (n₁ : ℤ) ≠ (n₂ : ℤ) := Nat.cast_injective.ne hne.symm
      rcases lt_or_gt_of_ne hneZ with hltZ | hgtZ <;> nlinarith
    · intro hn₁'
      exact False.elim (hn₁' hn₁)
  rw [integral_congr_ae hae_integrand]
  have hint : ∀ nDot ∈ Finset.range P.N,
      Integrable (fun t : ℝ ↦
        ((a (t - (nDot : ℝ) * P.T) : ℂ) *
          (a (t - (nDot : ℝ) * P.T - (m : ℝ) * P.delayRes) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((t - (m : ℝ) * P.delayRes) * ((n : ℝ) * P.dopplerRes) : ℝ) : ℂ)))) volume := by
    intro nDot _
    simpa [sub_sub] using integrable_shifted_pulse_product_exp a
      ((nDot : ℝ) * P.T) ((nDot : ℝ) * P.T + (m : ℝ) * P.delayRes)
      ((m : ℝ) * P.delayRes) ((n : ℝ) * P.dopplerRes)
  rw [integral_finset_sum_of_integrable _ _ hint]
  simp_rw [single_pulse_shifted_integral a _ m n, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Lemma 1, interior region (`|m| ≤ M - 2Q`, `|n| ≤ N - 1`, eq. (11),
`icc2022_CR.tex:566, 716-717`): exact DD grid orthogonality
`A_{u,u}(m T / M, n / (N T)) = δ(m) δ(n)`. -/
theorem ambiguity_u_interior_eq {P : DDSystemParams} (a : SqrtNyquistPulse P)
    {m n : ℤ} (hm : |m| ≤ (P.M : ℤ) - 2 * (P.Q : ℤ)) (hn : |n| ≤ (P.N : ℤ) - 1) :
    ddAmbiguityReal P (pulseTrain P a) (pulseTrain P a) m n =
      if m = 0 ∧ n = 0 then 1 else 0 := by
  have hdvd : (P.N : ℤ) ∣ n ↔ n = 0 := dvd_iff_eq_zero_of_abs_lt P.hN hn
  rw [ambiguity_u_interior_formula a hm n, geometric_exp_sum_N P n]
  by_cases hn0 : n = 0
  · subst hn0
    push_cast
    simp only [dvd_zero, ↓reduceIte, zero_mul, zero_div, mul_zero, Complex.exp_zero, mul_one]
    have h1 : ∀ τ : ℝ, ((a τ : ℂ) * (a (τ - (m : ℝ) * P.delayRes) : ℂ)) =
        ((a τ * a (τ - (m : ℝ) * P.delayRes) : ℝ) : ℂ) := by
      intro τ; push_cast; rfl
    simp_rw [h1]
    have hint_eq : (∫ τ : ℝ, ((a τ * a (τ - (m : ℝ) * P.delayRes) : ℝ) : ℂ)) =
        ((∫ τ : ℝ, a τ * a (τ - (m : ℝ) * P.delayRes) : ℝ) : ℂ) := by
      exact_mod_cast integral_ofReal (𝕜 := ℂ) (f := fun τ : ℝ ↦ a τ * a (τ - (m : ℝ) * P.delayRes))
    rw [hint_eq, a.nyquist_orth m]
    by_cases hm0 : m = 0
    · subst hm0
      have hN : (P.N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.hN.ne'
      simp [hN]
    · simp [hm0]
  · have hndvd : ¬ (P.N : ℤ) ∣ n := mt hdvd.mp hn0
    simp [hn0, hndvd]

/-- Exact positive boundary ambiguity formula (`M - 2Q < m ≤ M - 1` under `4Q ≤ M`, with
`ṁ = m - M`), repairing the spurious `+T` / `ṁ` leading phase factor in Appendix A eq. (12)
(`icc2022_CR.tex:724-726, 739`) to the true `m` prefactor `e^{j 2π m n / (M N)}`. -/
theorem ambiguity_u_boundary_pos_formula {P : DDSystemParams} (a : SqrtNyquistPulse P)
    (h4QM : 4 * P.Q ≤ P.M) {m : ℤ} (hm_lo : (P.M : ℤ) - 2 * (P.Q : ℤ) < m)
    (hm_hi : m ≤ (P.M : ℤ) - 1) (n : ℤ) :
    let mDot : ℤ := m - (P.M : ℤ)
    ddAmbiguityReal P (pulseTrain P a) (pulseTrain P a) m n =
      Complex.exp (2 * Real.pi * Complex.I *
          (((m : ℝ) * (n : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
        (∑ nDot ∈ Finset.Ico 1 P.N,
          Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ)))) *
        ∫ τ : ℝ, ((a τ : ℂ) * (a (τ - (mDot : ℝ) * P.delayRes) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * τ) / ((P.N : ℝ) * P.T)))) := by
  intro mDot
  rw [ddAmbiguityReal_def, ddAmbiguity_apply]
  have hpointwise :
      (fun t : ℝ ↦ ((pulseTrain P a t : ℝ) : ℂ) *
        star ((pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((t - (m : ℝ) * P.delayRes) * ((n : ℝ) * P.dopplerRes) : ℝ) : ℂ))) =
      (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) / (P.N : ℝ))) *
        ∑ nDot ∈ Finset.Ico 1 P.N,
          ((a (t - (nDot : ℝ) * P.T) : ℂ) *
            (a (t - (nDot : ℝ) * P.T - (mDot : ℝ) * P.delayRes) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I *
              (((t - (mDot : ℝ) * P.delayRes) * ((n : ℝ) * P.dopplerRes) : ℝ) : ℂ)))) := by
    ext t
    simp only [star_sum, Complex.star_def, Complex.conj_ofReal, pulseTrain_apply,
      Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hN : 0 < P.N := P.hN
    have hsplit : Finset.range P.N = insert 0 (Finset.Ico 1 P.N) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0 : ∑ n₂ ∈ insert 0 (Finset.Ico 1 P.N),
        (a (t - ((0 : ℕ) : ℝ) * P.T) : ℂ) *
          (a (t - (m : ℝ) * P.delayRes - (n₂ : ℝ) * P.T) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((t - (m : ℝ) * P.delayRes) * ((n : ℝ) * P.dopplerRes) : ℝ) : ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun n₂ _ ↦ complex_pulse_term_eq_zero_of_mul_eq_zero _ ?_
      by_contra hmul_ne
      have hgap := int_gap_bound_of_pulse_mul_ne_zero a hmul_ne
      rw [abs_le] at hgap
      ring_nf at hgap
      have hM : (0 : ℤ) < (P.M : ℤ) := by exact_mod_cast P.hM
      have h4QM' : 4 * (P.Q : ℤ) ≤ (P.M : ℤ) := by exact_mod_cast h4QM
      rcases Nat.eq_zero_or_pos n₂ with rfl | hn₂
      · simp at hgap; omega
      · have hn₂' : (1 : ℤ) ≤ (n₂ : ℤ) := by exact_mod_cast hn₂
        have hprod : (P.M : ℤ) ≤ (n₂ : ℤ) * (P.M : ℤ) := by nlinarith
        linarith [hgap.1]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
    have hn₁_ge : 1 ≤ n₁ := (Finset.mem_Ico.mp hn₁).1
    have hn₁_lt : n₁ < P.N := (Finset.mem_Ico.mp hn₁).2
    rw [Finset.sum_eq_single (n₁ - 1)]
    · have hshift_eq : t - (m : ℝ) * P.delayRes - ((n₁ - 1 : ℕ) : ℝ) * P.T =
          t - (n₁ : ℝ) * P.T - (mDot : ℝ) * P.delayRes := by
        have hsub1 : ((n₁ - 1 : ℕ) : ℝ) = (n₁ : ℝ) - 1 := by simp [Nat.cast_sub hn₁_ge]
        dsimp only [mDot]
        rw [hsub1]
        push_cast
        have hMmul : ((P.M : ℝ)) * P.delayRes = P.T := P.natCast_M_mul_delayRes
        linear_combination -hMmul
      have hphase_eq :
          Complex.exp (-2 * Real.pi * Complex.I *
            (((t - (m : ℝ) * P.delayRes) * ((n : ℝ) * P.dopplerRes) : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) / (P.N : ℝ))) *
            Complex.exp (-2 * Real.pi * Complex.I *
              (((t - (mDot : ℝ) * P.delayRes) * ((n : ℝ) * P.dopplerRes) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        dsimp only [mDot]
        rw [DDSystemParams.dopplerRes_def]
        push_cast
        have hMmul : ((P.M : ℂ)) * (P.delayRes : ℂ) = (P.T : ℂ) := by
          exact_mod_cast P.natCast_M_mul_delayRes
        field_simp [P.N_ne_zero, P.T_ne_zero]
        rw [← hMmul]
        ring
      rw [hshift_eq, hphase_eq]
      ring
    · intro n₂ _ hne
      refine complex_pulse_term_eq_zero_of_mul_eq_zero _ ?_
      by_contra hmul_ne
      have hgap := int_gap_bound_of_pulse_mul_ne_zero a hmul_ne
      rw [abs_le] at hgap
      have hM : (0 : ℤ) < (P.M : ℤ) := by exact_mod_cast P.hM
      have h4QM' : 4 * (P.Q : ℤ) ≤ (P.M : ℤ) := by exact_mod_cast h4QM
      have hneZ : (n₂ : ℤ) ≠ (n₁ : ℤ) - 1 := by omega
      rcases lt_or_gt_of_ne hneZ with hltZ | hgtZ <;> nlinarith
    · intro hnotmem
      exact False.elim (hnotmem (Finset.mem_insert.mpr (by simp only [Finset.mem_Ico]; omega)))
  rw [hpointwise]
  have hint : ∀ nDot ∈ Finset.Ico 1 P.N,
      Integrable (fun t : ℝ ↦
        ((a (t - (nDot : ℝ) * P.T) : ℂ) *
          (a (t - (nDot : ℝ) * P.T - (mDot : ℝ) * P.delayRes) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((t - (mDot : ℝ) * P.delayRes) * ((n : ℝ) * P.dopplerRes) : ℝ) : ℂ)))) volume := by
    intro nDot _
    simpa [sub_sub] using integrable_shifted_pulse_product_exp a
      ((nDot : ℝ) * P.T) ((nDot : ℝ) * P.T + (mDot : ℝ) * P.delayRes)
      ((mDot : ℝ) * P.delayRes) ((n : ℝ) * P.dopplerRes)
  rw [integral_const_mul, integral_finset_sum_of_integrable _ _ hint]
  simp_rw [single_pulse_shifted_integral a _ mDot n, ← Finset.sum_mul, ← Finset.mul_sum]
  have hlead :
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) / (P.N : ℝ))) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((mDot : ℝ) * (n : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) =
      Complex.exp (2 * Real.pi * Complex.I *
        (((m : ℝ) * (n : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp only [mDot]
    have hM : (P.M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.hM.ne'
    have hN : (P.N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.hN.ne'
    push_cast
    field_simp [hM, hN]
    ring
  rw [← mul_assoc, ← mul_assoc, hlead]

/-- Appendix A (`icc2022_CR.tex:741`), negative boundary `-(M - 1) ≤ m < -(M - 2Q)` under `4Q ≤ M`:
exact boundary ambiguity formula with `ṁ = m + M`. -/
theorem ambiguity_u_boundary_neg_formula {P : DDSystemParams} (a : SqrtNyquistPulse P)
    (h4QM : 4 * P.Q ≤ P.M) {m : ℤ} (hm_lo : -((P.M : ℤ) - 1) ≤ m)
    (hm_hi : m < -((P.M : ℤ) - 2 * (P.Q : ℤ))) (n : ℤ) :
    let mDot : ℤ := m + (P.M : ℤ)
    ddAmbiguityReal P (pulseTrain P a) (pulseTrain P a) m n =
      Complex.exp (2 * Real.pi * Complex.I *
          (((m : ℝ) * (n : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) *
        (∑ nDot ∈ Finset.range (P.N - 1),
          Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * (nDot : ℝ)) / (P.N : ℝ)))) *
        ∫ τ : ℝ, ((a τ : ℂ) * (a (τ - (mDot : ℝ) * P.delayRes) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * τ) / ((P.N : ℝ) * P.T)))) := by
  intro mDot
  rw [ddAmbiguityReal_def, ddAmbiguity_apply]
  have hpointwise :
      (fun t : ℝ ↦ ((pulseTrain P a t : ℝ) : ℂ) *
        star ((pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((t - (m : ℝ) * P.delayRes) * ((n : ℝ) * P.dopplerRes) : ℝ) : ℂ))) =
      (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ((n : ℝ) / (P.N : ℝ))) *
        ∑ nDot ∈ Finset.range (P.N - 1),
          ((a (t - (nDot : ℝ) * P.T) : ℂ) *
            (a (t - (nDot : ℝ) * P.T - (mDot : ℝ) * P.delayRes) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I *
              (((t - (mDot : ℝ) * P.delayRes) * ((n : ℝ) * P.dopplerRes) : ℝ) : ℂ)))) := by
    ext t
    simp only [star_sum, Complex.star_def, Complex.conj_ofReal, pulseTrain_apply,
      Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hN1 : P.N - 1 + 1 = P.N := Nat.sub_add_cancel P.hN
    conv_lhs => rw [← hN1]
    rw [Finset.sum_range_succ]
    have hlast : ∑ n₂ ∈ Finset.range (P.N - 1 + 1),
        (a (t - ((P.N - 1 : ℕ) : ℝ) * P.T) : ℂ) *
          (a (t - (m : ℝ) * P.delayRes - (n₂ : ℝ) * P.T) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((t - (m : ℝ) * P.delayRes) * ((n : ℝ) * P.dopplerRes) : ℝ) : ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun n₂ _ ↦ complex_pulse_term_eq_zero_of_mul_eq_zero _ ?_
      by_contra hmul_ne
      have hgap := int_gap_bound_of_pulse_mul_ne_zero a hmul_ne
      rw [abs_le] at hgap
      have hM : (0 : ℤ) < (P.M : ℤ) := by exact_mod_cast P.hM
      have h4QM' : 4 * (P.Q : ℤ) ≤ (P.M : ℤ) := by exact_mod_cast h4QM
      have hn₂_le : n₂ ≤ P.N - 1 := by
        have := Finset.mem_range.mp ‹n₂ ∈ Finset.range (P.N - 1 + 1)›
        omega
      rcases eq_or_lt_of_le hn₂_le with rfl | hn₂_lt
      · simp at hgap; omega
      · have hdiff : (1 : ℤ) ≤ ((P.N - 1 : ℕ) : ℤ) - (n₂ : ℤ) := by omega
        nlinarith
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun n₁ hn₁ ↦ ?_
    have hn₁_lt : n₁ < P.N - 1 := Finset.mem_range.mp hn₁
    rw [Finset.sum_eq_single (n₁ + 1)]
    · have hshift_eq : t - (m : ℝ) * P.delayRes - ((n₁ + 1 : ℕ) : ℝ) * P.T =
          t - (n₁ : ℝ) * P.T - (mDot : ℝ) * P.delayRes := by
        dsimp only [mDot]
        push_cast
        have hMmul : ((P.M : ℝ)) * P.delayRes = P.T := P.natCast_M_mul_delayRes
        linear_combination hMmul
      have hphase_eq :
          Complex.exp (-2 * Real.pi * Complex.I *
            (((t - (m : ℝ) * P.delayRes) * ((n : ℝ) * P.dopplerRes) : ℝ) : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * ((n : ℝ) / (P.N : ℝ))) *
            Complex.exp (-2 * Real.pi * Complex.I *
              (((t - (mDot : ℝ) * P.delayRes) * ((n : ℝ) * P.dopplerRes) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        dsimp only [mDot]
        rw [DDSystemParams.dopplerRes_def]
        push_cast
        have hMmul : ((P.M : ℂ)) * (P.delayRes : ℂ) = (P.T : ℂ) := by
          exact_mod_cast P.natCast_M_mul_delayRes
        field_simp [P.N_ne_zero, P.T_ne_zero]
        rw [← hMmul]
        ring
      rw [hshift_eq, hphase_eq]
      ring
    · intro n₂ _ hne
      refine complex_pulse_term_eq_zero_of_mul_eq_zero _ ?_
      by_contra hmul_ne
      have hgap := int_gap_bound_of_pulse_mul_ne_zero a hmul_ne
      rw [abs_le] at hgap
      have hM : (0 : ℤ) < (P.M : ℤ) := by exact_mod_cast P.hM
      have h4QM' : 4 * (P.Q : ℤ) ≤ (P.M : ℤ) := by exact_mod_cast h4QM
      have hneZ : (n₂ : ℤ) ≠ (n₁ : ℤ) + 1 := by omega
      rcases lt_or_gt_of_ne hneZ with hltZ | hgtZ <;> nlinarith
    · intro hnotmem
      exact False.elim (hnotmem (Finset.mem_range.mpr (by omega)))
  rw [hpointwise]
  have hint : ∀ nDot ∈ Finset.range (P.N - 1),
      Integrable (fun t : ℝ ↦
        ((a (t - (nDot : ℝ) * P.T) : ℂ) *
          (a (t - (nDot : ℝ) * P.T - (mDot : ℝ) * P.delayRes) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I *
            (((t - (mDot : ℝ) * P.delayRes) * ((n : ℝ) * P.dopplerRes) : ℝ) : ℂ)))) volume := by
    intro nDot _
    simpa [sub_sub] using integrable_shifted_pulse_product_exp a
      ((nDot : ℝ) * P.T) ((nDot : ℝ) * P.T + (mDot : ℝ) * P.delayRes)
      ((mDot : ℝ) * P.delayRes) ((n : ℝ) * P.dopplerRes)
  rw [integral_const_mul, integral_finset_sum_of_integrable _ _ hint]
  simp_rw [single_pulse_shifted_integral a _ mDot n, ← Finset.sum_mul, ← Finset.mul_sum]
  have hlead :
      Complex.exp (-2 * Real.pi * Complex.I * ((n : ℝ) / (P.N : ℝ))) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((mDot : ℝ) * (n : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) =
      Complex.exp (2 * Real.pi * Complex.I *
        (((m : ℝ) * (n : ℝ)) / ((P.M : ℝ) * (P.N : ℝ)))) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp only [mDot]
    have hM : (P.M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.hM.ne'
    have hN : (P.N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.hN.ne'
    push_cast
    field_simp [hM, hN]
    ring
  rw [← mul_assoc, ← mul_assoc, hlead]

/-- Lemma 1 at zero Doppler (`n = 0`, `icc2022_CR.tex:728-733`): exact
orthogonality `A_{u,u}(m T / M, 0) = δ(m)` across the entire delay range `|m| ≤ M - 1`. -/
theorem ambiguity_u_zero_doppler {P : DDSystemParams} (a : SqrtNyquistPulse P)
    {m : ℤ} (hm : |m| ≤ (P.M : ℤ) - 1) :
    ddAmbiguityReal P (pulseTrain P a) (pulseTrain P a) m 0 =
      if m = 0 then 1 else 0 := by
  rw [ddAmbiguityReal_def, ddAmbiguity_apply]
  have hintegrand :
      (fun t : ℝ ↦ ((pulseTrain P a t : ℝ) : ℂ) *
        star ((pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((t - (m : ℝ) * P.delayRes) * ((0 : ℤ) * P.dopplerRes) : ℝ) : ℂ))) =
      fun t : ℝ ↦ ((pulseTrain P a t * pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℝ) : ℂ) := by
    ext t
    simp
  rw [hintegrand]
  have hint_real :
      (∫ t : ℝ, ((pulseTrain P a t * pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℝ) : ℂ)) =
        ((∫ t : ℝ, pulseTrain P a t * pulseTrain P a (t - (m : ℝ) * P.delayRes) : ℝ) : ℂ) := by
    exact_mod_cast integral_ofReal (𝕜 := ℂ)
      (f := fun t : ℝ ↦ pulseTrain P a t * pulseTrain P a (t - (m : ℝ) * P.delayRes))
  rw [hint_real]
  let k : ℕ → ℕ → ℤ := fun n₁ n₂ ↦ ((n₂ : ℤ) - (n₁ : ℤ)) * (P.M : ℤ) + m
  have hshift_arg : ∀ (n₁ n₂ : ℕ) (t : ℝ),
      t - (n₂ : ℝ) * P.T - (m : ℝ) * P.delayRes =
        (t - (n₁ : ℝ) * P.T) - (k n₁ n₂ : ℝ) * P.delayRes := by
    intro n₁ n₂ t
    dsimp only [k]
    push_cast
    linear_combination ((n₂ : ℝ) - (n₁ : ℝ)) * P.natCast_M_mul_delayRes
  have hprod :
      (fun t : ℝ ↦ pulseTrain P a t * pulseTrain P a (t - (m : ℝ) * P.delayRes)) =
      fun t : ℝ ↦ ∑ n₁ ∈ Finset.range P.N, ∑ n₂ ∈ Finset.range P.N,
        a (t - (n₁ : ℝ) * P.T) * a (t - (n₁ : ℝ) * P.T - (k n₁ n₂ : ℝ) * P.delayRes) := by
    ext t
    simp only [pulseTrain_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
    rw [sub_right_comm, hshift_arg n₁ n₂ t]
  have hint₂ : ∀ n₁ ∈ Finset.range P.N, ∀ n₂ ∈ Finset.range P.N,
      Integrable (fun t : ℝ ↦
        a (t - (n₁ : ℝ) * P.T) * a (t - (n₁ : ℝ) * P.T - (k n₁ n₂ : ℝ) * P.delayRes)) volume := by
    intro n₁ _ n₂ _
    simpa [sub_sub] using (a.integrable_mul_shift ((k n₁ n₂ : ℝ) * P.delayRes)).comp_sub_right
      ((n₁ : ℝ) * P.T)
  have hint₁ : ∀ n₁ ∈ Finset.range P.N,
      Integrable (fun t : ℝ ↦ ∑ n₂ ∈ Finset.range P.N,
        a (t - (n₁ : ℝ) * P.T) * a (t - (n₁ : ℝ) * P.T - (k n₁ n₂ : ℝ) * P.delayRes)) volume := by
    intro n₁ hn₁
    exact integrable_finset_sum' _ _ (hint₂ n₁ hn₁)
  have hk_zero : ∀ n₁ n₂ : ℕ, k n₁ n₂ = 0 ↔ n₁ = n₂ ∧ m = 0 := by
    intro n₁ n₂
    constructor
    · intro hk0
      dsimp only [k] at hk0
      have hM : (0 : ℤ) < (P.M : ℤ) := by exact_mod_cast P.hM
      rw [abs_le] at hm
      have heq : n₁ = n₂ := by
        by_contra hne
        have hneZ : (n₂ : ℤ) ≠ (n₁ : ℤ) := Nat.cast_injective.ne (Ne.symm hne)
        rcases lt_or_gt_of_ne hneZ with hlt | hgt <;> nlinarith
      subst heq
      simp only [sub_self, zero_mul, zero_add] at hk0
      exact ⟨rfl, hk0⟩
    · rintro ⟨rfl, rfl⟩
      simp [k]
  have hreal_int :
      (∫ t : ℝ, pulseTrain P a t * pulseTrain P a (t - (m : ℝ) * P.delayRes)) =
        if m = 0 then 1 else 0 := by
    rw [hprod, integral_finset_sum_of_integrable _ _ hint₁]
    have hterm : ∀ n₁ ∈ Finset.range P.N,
        (∫ t : ℝ, ∑ n₂ ∈ Finset.range P.N,
          a (t - (n₁ : ℝ) * P.T) * a (t - (n₁ : ℝ) * P.T - (k n₁ n₂ : ℝ) * P.delayRes)) =
          if m = 0 then 1 / (P.N : ℝ) else 0 := by
      intro n₁ hn₁
      rw [integral_finset_sum_of_integrable _ _ (hint₂ n₁ hn₁)]
      have hsub : ∀ n₂ : ℕ,
          (∫ t : ℝ,
            a (t - (n₁ : ℝ) * P.T) * a (t - (n₁ : ℝ) * P.T - (k n₁ n₂ : ℝ) * P.delayRes)) =
            if k n₁ n₂ = 0 then 1 / (P.N : ℝ) else 0 := by
        intro n₂
        rw [integral_sub_right_eq_self
          (fun τ : ℝ ↦ a τ * a (τ - (k n₁ n₂ : ℝ) * P.delayRes)) ((n₁ : ℝ) * P.T)]
        exact a.nyquist_orth (k n₁ n₂)
      simp_rw [hsub]
      by_cases hm0 : m = 0
      · simp only [hm0, ↓reduceIte]
        rw [Finset.sum_eq_single n₁]
        · simp [hk_zero n₁ n₁, hm0]
        · intro n₂ _ hne
          simp [hk_zero n₁ n₂, hne.symm]
        · intro hnot
          exact False.elim (hnot hn₁)
      · simp only [hm0, ↓reduceIte]
        refine Finset.sum_eq_zero fun n₂ _ ↦ ?_
        simp [hk_zero n₁ n₂, hm0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]
    by_cases hm0 : m = 0
    · simp [hm0, nsmul_eq_mul, P.N_ne_zero]
    · simp [hm0]
  rw [hreal_int]
  split_ifs <;> simp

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

private lemma integral_abs_pulse_mul_shift_le {P : DDSystemParams} (a : SqrtNyquistPulse P)
    (τ₀ : ℝ) :
    ∫ τ : ℝ, |a τ * a (τ - τ₀)| ≤ 1 / (P.N : ℝ) := by
  have hint_abs : Integrable (fun τ : ℝ ↦ |a τ * a (τ - τ₀)|) volume :=
    (a.integrable_mul_shift τ₀).norm
  have hint_sq0 : Integrable (fun τ : ℝ ↦ (a τ) ^ 2) volume := by
    simpa [sq] using a.integrable_mul_shift 0
  have hint_sq1 : Integrable (fun τ : ℝ ↦ (a (τ - τ₀)) ^ 2) volume :=
    hint_sq0.comp_sub_right τ₀
  have hint_rhs : Integrable (fun τ : ℝ ↦ ((a τ) ^ 2 + (a (τ - τ₀)) ^ 2) / 2) volume :=
    (hint_sq0.add hint_sq1).div_const 2
  calc ∫ τ : ℝ, |a τ * a (τ - τ₀)|
      ≤ ∫ τ : ℝ, ((a τ) ^ 2 + (a (τ - τ₀)) ^ 2) / 2 := by
        refine integral_mono hint_abs hint_rhs fun τ ↦ ?_
        rw [abs_mul]
        have h := two_mul_le_add_sq |a τ| |a (τ - τ₀)|
        rw [sq_abs, sq_abs] at h
        linarith
    _ = ((∫ τ : ℝ, (a τ) ^ 2) + ∫ τ : ℝ, (a (τ - τ₀)) ^ 2) / 2 := by
        rw [integral_div, integral_add hint_sq0 hint_sq1]
    _ = 1 / (P.N : ℝ) := by
        rw [integral_sub_right_eq_self (fun τ : ℝ ↦ (a τ) ^ 2) τ₀, a.energy]
        ring

private lemma norm_pulse_doppler_integral_le {P : DDSystemParams} (a : SqrtNyquistPulse P)
    {mDot : ℤ} (hmDot : mDot ≠ 0) (n : ℤ) :
    ‖∫ τ : ℝ, ((a τ : ℂ) * (a (τ - (mDot : ℝ) * P.delayRes) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * τ) / ((P.N : ℝ) * P.T))))‖ ≤
      (2 * Real.pi * (|n| : ℝ) * (P.Q : ℝ)) / ((P.M : ℝ) * ((P.N : ℝ) ^ 2)) := by
  let τ₀ : ℝ := (mDot : ℝ) * P.delayRes
  have hsub_one :
      (∫ τ : ℝ, ((a τ : ℂ) * (a (τ - τ₀) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * τ) / ((P.N : ℝ) * P.T))))) =
      ∫ τ : ℝ, ((a τ : ℂ) * (a (τ - τ₀) : ℂ) *
        (Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * τ) / ((P.N : ℝ) * P.T))) - 1)) := by
    have hint1 : Integrable (fun τ : ℝ ↦ ((a τ : ℂ) * (a (τ - τ₀) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * τ) / ((P.N : ℝ) * P.T))))) volume := by
      refine (integrable_shifted_pulse_product_exp a 0 τ₀ 0
        ((n : ℝ) / ((P.N : ℝ) * P.T))).congr (.of_forall fun τ ↦ ?_)
      dsimp only
      congr 2
      · simp
      · congr 1; push_cast; ring
    have hint0 : Integrable (fun τ : ℝ ↦ ((a τ : ℂ) * (a (τ - τ₀) : ℂ))) volume := by
      have h := (a.integrable_mul_shift τ₀).ofReal (𝕜 := ℂ)
      refine h.congr (.of_forall fun τ ↦ ?_)
      dsimp only; push_cast; rfl
    have hnyq : (∫ τ : ℝ, ((a τ : ℂ) * (a (τ - τ₀) : ℂ))) = 0 := by
      have hreal : (∫ τ : ℝ, ((a τ : ℂ) * (a (τ - τ₀) : ℂ))) =
          ((∫ τ : ℝ, a τ * a (τ - τ₀) : ℝ) : ℂ) := by
        exact_mod_cast integral_ofReal (𝕜 := ℂ) (f := fun τ : ℝ ↦ a τ * a (τ - τ₀))
      rw [hreal]
      dsimp only [τ₀]
      rw [a.nyquist_orth mDot, ite_eq_right_iff.mpr (fun h ↦ False.elim (hmDot h)),
        Complex.ofReal_zero]
    rw [← sub_zero (∫ τ : ℝ, _), ← hnyq, ← integral_sub hint1 hint0]
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    ring
  rw [hsub_one]
  let C : ℝ := (2 * Real.pi * (|n| : ℝ) * (P.Q : ℝ)) / ((P.M : ℝ) * (P.N : ℝ))
  have hint_bound : Integrable (fun τ : ℝ ↦ C * |a τ * a (τ - τ₀)|) volume :=
    (a.integrable_mul_shift τ₀).norm.const_mul C
  calc ‖∫ τ : ℝ, ((a τ : ℂ) * (a (τ - τ₀) : ℂ) *
        (Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) * τ) / ((P.N : ℝ) * P.T))) - 1))‖
      ≤ ∫ τ : ℝ, ‖((a τ : ℂ) * (a (τ - τ₀) : ℂ) *
          (Complex.exp (-2 * Real.pi * Complex.I *
            (((n : ℝ) * τ) / ((P.N : ℝ) * P.T))) - 1))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ τ : ℝ, C * |a τ * a (τ - τ₀)| := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint_bound
          (.of_forall fun τ ↦ ?_)
        dsimp only
        by_cases hsupp : P.Q * P.delayRes < |τ|
        · simp [a.eq_zero_of_abs_gt hsupp]
        · push Not at hsupp
          have hnorm_prod : ‖(a τ : ℂ) * (a (τ - τ₀) : ℂ)‖ = |a τ * a (τ - τ₀)| := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_mul]
          have harg : -2 * Real.pi * Complex.I * (((n : ℝ) * τ) / ((P.N : ℝ) * P.T)) =
              (((-2 * Real.pi * ((n : ℝ) * τ) / ((P.N : ℝ) * P.T)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          have hexp_bound :
              ‖Complex.exp (-2 * Real.pi * Complex.I *
                (((n : ℝ) * τ) / ((P.N : ℝ) * P.T))) - 1‖ ≤ C := by
            rw [harg]
            refine (norm_exp_ofReal_mul_I_sub_one_le _).trans ?_
            have habs_theta : |-2 * Real.pi * ((n : ℝ) * τ) / ((P.N : ℝ) * P.T)| =
                (2 * Real.pi * (|n| : ℝ) * |τ|) / ((P.N : ℝ) * P.T) := by
              rw [abs_div, abs_mul, abs_mul, abs_neg, abs_mul, abs_two,
                abs_of_pos Real.pi_pos, abs_of_pos (mul_pos P.N_pos_real P.hT)]
              ring
            rw [habs_theta]
            dsimp only [C]
            rw [DDSystemParams.delayRes_def] at hsupp
            have h1 : 2 * Real.pi * (|n| : ℝ) * |τ| ≤
                2 * Real.pi * (|n| : ℝ) * ((P.Q : ℝ) * (P.T / (P.M : ℝ))) := by
              have hnonneg : 0 ≤ 2 * Real.pi * (|n| : ℝ) := by positivity
              exact mul_le_mul_of_nonneg_left hsupp hnonneg
            have h2 : (2 * Real.pi * (|n| : ℝ) * |τ|) / ((P.N : ℝ) * P.T) ≤
                (2 * Real.pi * (|n| : ℝ) * ((P.Q : ℝ) * (P.T / (P.M : ℝ)))) /
                  ((P.N : ℝ) * P.T) :=
              div_le_div_of_nonneg_right h1 (mul_pos P.N_pos_real P.hT).le
            refine h2.trans_eq ?_
            field_simp [P.M_ne_zero, P.N_ne_zero, P.T_ne_zero]
          rw [norm_mul, hnorm_prod, mul_comm]
          exact mul_le_mul_of_nonneg_right hexp_bound (abs_nonneg _)
    _ = C * ∫ τ : ℝ, |a τ * a (τ - τ₀)| := integral_const_mul C _
    _ ≤ C * (1 / (P.N : ℝ)) :=
        mul_le_mul_of_nonneg_left (integral_abs_pulse_mul_shift_le a τ₀) (by positivity)
    _ = (2 * Real.pi * (|n| : ℝ) * (P.Q : ℝ)) / ((P.M : ℝ) * ((P.N : ℝ) ^ 2)) := by
        dsimp only [C]
        field_simp [P.M_ne_zero, P.N_ne_zero]

/-- Sharp quantitative bound for Lemma 1 in the boundary regime
`M - 2Q < |m| ≤ M - 1` and `0 < |n| ≤ N - 1` (`icc2022_CR.tex:734-741`):
`‖A_{u,u}(m T / M, n / (N T))‖ ≤ 2π |n| Q / (M N^2)` (under `4Q ≤ M`). -/
theorem norm_ambiguity_u_boundary_le {P : DDSystemParams} (a : SqrtNyquistPulse P)
    (h4QM : 4 * P.Q ≤ P.M) {m n : ℤ}
    (hm_lo : (P.M : ℤ) - 2 * (P.Q : ℤ) < |m|) (hm_hi : |m| ≤ (P.M : ℤ) - 1)
    (hn_lo : 0 < |n|) (hn_hi : |n| ≤ (P.N : ℤ) - 1) :
    ‖ddAmbiguityReal P (pulseTrain P a) (pulseTrain P a) m n‖ ≤
      (2 * Real.pi * (|n| : ℝ) * (P.Q : ℝ)) / ((P.M : ℝ) * ((P.N : ℝ) ^ 2)) := by
  have hn_ne : n ≠ 0 := abs_pos.mp hn_lo
  have hndvd : ¬ (P.N : ℤ) ∣ n := by
    rwa [dvd_iff_eq_zero_of_abs_lt P.hN hn_hi]
  have hphase : ‖Complex.exp (2 * Real.pi * Complex.I *
      (((m : ℝ) * (n : ℝ)) / ((P.M : ℝ) * (P.N : ℝ))))‖ = 1 := by
    have harg : 2 * Real.pi * Complex.I *
        (((m : ℝ) * (n : ℝ)) / ((P.M : ℝ) * (P.N : ℝ))) =
        (((2 * Real.pi * (((m : ℝ) * (n : ℝ)) /
          ((P.M : ℝ) * (P.N : ℝ)))) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rcases le_or_gt 0 m with hm_nonneg | hm_neg
  · have hm_lo' : (P.M : ℤ) - 2 * (P.Q : ℤ) < m := by rwa [abs_of_nonneg hm_nonneg] at hm_lo
    have hm_hi' : m ≤ (P.M : ℤ) - 1 := by rwa [abs_of_nonneg hm_nonneg] at hm_hi
    rw [ambiguity_u_boundary_pos_formula a h4QM hm_lo' hm_hi' n]
    rw [geometric_exp_sum_Ico_one_N P n hndvd, norm_mul, norm_mul, hphase,
      norm_neg, norm_one, one_mul, one_mul]
    exact norm_pulse_doppler_integral_le a (by omega) n
  · have hm_lo' : -((P.M : ℤ) - 1) ≤ m := by
      have := abs_of_neg hm_neg ▸ hm_hi; omega
    have hm_hi' : m < -((P.M : ℤ) - 2 * (P.Q : ℤ)) := by
      have := abs_of_neg hm_neg ▸ hm_lo; omega
    rw [ambiguity_u_boundary_neg_formula a h4QM hm_lo' hm_hi' n]
    rw [geometric_exp_sum_range_sub_one P n hndvd, norm_mul, norm_mul]
    have hphase2 : ‖-Complex.exp (-2 * Real.pi * Complex.I *
        (((n : ℝ) * ((P.N - 1 : ℕ) : ℝ)) / (P.N : ℝ)))‖ = 1 := by
      rw [norm_neg]
      have harg : -2 * Real.pi * Complex.I *
          (((n : ℝ) * ((P.N - 1 : ℕ) : ℝ)) / (P.N : ℝ)) =
          (((-2 * Real.pi * (((n : ℝ) * ((P.N - 1 : ℕ) : ℝ)) / (P.N : ℝ))) : ℝ) : ℂ) *
            Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hphase, hphase2, one_mul, one_mul]
    exact norm_pulse_doppler_integral_le a (by omega) n

end Papers.arxiv_2206_13382
end
end
