module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahmoud H. A. Saleh, Tarek M.
   Abed-Elhameed, "A new fractional model in Caputo sense for studying the dynamics of COVID-19
   spread in France", arXiv:2208.07717 (v1), https://arxiv.org/abs/2208.07717. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07717.Model

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Positivity and Total-Population Dynamics of the SIHUR Model

Formalizes the total-population differential equation and compartment-by-compartment nonnegativity
results from Section 3 (`\label{sec101}`–`\label{sec102}`, Lemma `\label{lem100}` Part 1,
Equations `\eqref{Epostive101}`, `\eqref{E106}`, `\eqref{E107}`) of Saleh and Abed-Elhameed,
*A new fractional model in Caputo sense for studying the dynamics of COVID-19 spread in France*
(`arXiv:2208.07717v1`).

## Main declarations

- `Papers.«arxiv-2208.07717».totalPop_sihurField`,
  `Papers.«arxiv-2208.07717».hasDerivAt_totalPop`,
  `Papers.«arxiv-2208.07717».deriv_totalPop_le`: total population dynamics and upper differential
  inequality $\frac{dN}{dt} \le \Lambda - \mu N$.
- `Papers.«arxiv-2208.07717».susceptible_nonneg_on_Icc`,
  `Papers.«arxiv-2208.07717».infected_hospitalized_icu_nonneg_on_Icc`,
  `Papers.«arxiv-2208.07717».recovered_nonneg_on_Icc`,
  `Papers.«arxiv-2208.07717».totalPop_pos_and_mem_nonnegOrthant_of_pos`,
  `Papers.«arxiv-2208.07717».totalPop_pos_and_mem_nonnegOrthant`: compartment-by-compartment
  positivity and global orthant invariance.

## Source correspondence

- `SIURDmodel.tex` (`arXiv:2208.07717v1`),
  Subsection `\label{sec102}`, Lemma `\label{lem100}`, Equations `\label{Epostive101}`,
  `\label{E106}`, `\label{E107}`.
-/

@[expose] public section

namespace Papers.arxiv_2208_07717

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Linear Integrating-Factor Comparison Helpers -/

section IntegratingFactor

/-- Homogeneous linear differential inequality lower bound via integrating factor: if
`0 ≤ y'(t) + a(t) y(t)` on `(0, T)`, then `y(0) exp(-∫_0^t a(s) ds) ≤ y(t)` on `[0, T]`. -/
lemma linear_deriv_ge_zero_bound {y a : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hy_cont : ContinuousOn y (Icc 0 T)) (ha_cont : ContinuousOn a (Icc 0 T))
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (deriv y t) t)
    (hineq : ∀ t ∈ Ioo 0 T, 0 ≤ deriv y t + a t * y t) :
    ∀ t ∈ Icc 0 T, y 0 * Real.exp (-∫ s in (0 : ℝ)..t, a s) ≤ y t := by
  let A : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, a s
  have ha_int : IntegrableOn a (uIcc 0 T) volume := by
    rw [uIcc_of_le hT]
    exact ha_cont.integrableOn_Icc
  have hA_cont : ContinuousOn A (Icc 0 T) := by
    have hp := intervalIntegral.continuousOn_primitive_interval ha_int
    rw [uIcc_of_le hT] at hp
    exact hp
  have hA_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt A (a t) t := fun t ht ↦ by
    have hint : IntervalIntegrable a volume 0 T := ha_cont.intervalIntegrable_of_Icc hT
    have hcontAt : ContinuousAt a t := ha_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1.le, uIcc_of_le hT]
      exact Icc_subset_Icc_right ht.2.le
    have ha_aes : AEStronglyMeasurable a (volume.restrict (Icc 0 T)) :=
      ha_cont.aestronglyMeasurable measurableSet_Icc
    have hmeas : StronglyMeasurableAtFilter a (𝓝 t) volume :=
      AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem ha_aes (Icc_mem_nhds ht.1 ht.2)
    exact intervalIntegral.integral_hasDerivAt_right (hint.mono_set hsub) hmeas hcontAt
  let z : ℝ → ℝ := fun t ↦ y t * Real.exp (A t)
  have hz_cont : ContinuousOn z (Icc 0 T) :=
    hy_cont.mul (Real.continuous_exp.comp_continuousOn hA_cont)
  have hz_deriv : ∀ t ∈ interior (Icc 0 T),
      HasDerivWithinAt z ((deriv y t + a t * y t) * Real.exp (A t))
        (interior (Icc 0 T)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hd : HasDerivAt z (deriv y t * Real.exp (A t) + y t * (Real.exp (A t) * a t)) t :=
      (hy_deriv t ht).mul ((Real.hasDerivAt_exp (A t)).comp t (hA_deriv t ht))
    have heq : deriv y t * Real.exp (A t) + y t * (Real.exp (A t) * a t) =
        (deriv y t + a t * y t) * Real.exp (A t) := by ring
    exact (heq ▸ hd).hasDerivWithinAt
  have hmono : MonotoneOn z (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hz_cont hz_deriv fun t ht ↦ by
      rw [interior_Icc] at ht
      exact mul_nonneg (hineq t ht) (Real.exp_pos _).le
  intro t ht
  have hz0 : z 0 = y 0 := by simp [z, A]
  have hle : y 0 ≤ y t * Real.exp (A t) := hz0 ▸ hmono ⟨le_rfl, hT⟩ ht ht.1
  calc y 0 * Real.exp (-A t) ≤ (y t * Real.exp (A t)) * Real.exp (-A t) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = y t * (Real.exp (A t) * Real.exp (-A t)) := by ring
    _ = y t := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Inhomogeneous constant-coefficient linear differential inequality lower bound: if
`b ≤ y'(t) + c y(t)` on `(0, T)`, then
`y(0) exp(-c t) + b ∫_0^t exp(-c (t - s)) ds ≤ y(t)` on `[0, T]`. -/
lemma const_linear_deriv_ge_bound {y : ℝ → ℝ} {c b T : ℝ} (hT : 0 ≤ T)
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (deriv y t) t)
    (hineq : ∀ t ∈ Ioo 0 T, b ≤ deriv y t + c * y t) :
    ∀ t ∈ Icc 0 T,
      y 0 * Real.exp (-c * t) + b * ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s)) ≤ y t := by
  let z : ℝ → ℝ := fun t ↦ y t * Real.exp (c * t) - b * ∫ s in (0 : ℝ)..t, Real.exp (c * s)
  have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (c * s)) := by fun_prop
  have hF_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (c * s)) (Icc 0 T) := by
    have hp := intervalIntegral.continuousOn_primitive_interval
      (hexp_cont.integrableOn_uIcc (a := 0) (b := T) (μ := volume))
    rw [uIcc_of_le hT] at hp; exact hp
  have hz_cont : ContinuousOn z (Icc 0 T) :=
    (hy_cont.mul (by fun_prop : ContinuousOn (fun t ↦ Real.exp (c * t)) (Icc 0 T))).sub
      (continuousOn_const.mul hF_cont)
  have hz_deriv : ∀ t ∈ interior (Icc 0 T),
      HasDerivWithinAt z ((deriv y t + c * y t - b) * Real.exp (c * t)) (interior (Icc 0 T)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hct : HasDerivAt (fun s ↦ c * s) c t := by simpa using (hasDerivAt_id' t).const_mul c
    have hexp : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t :=
      (Real.hasDerivAt_exp (c * t)).comp t hct
    have hF : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, Real.exp (c * s)) (Real.exp (c * t)) t :=
      intervalIntegral.integral_hasDerivAt_right (hexp_cont.intervalIntegrable 0 t)
        (hexp_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hexp_cont.continuousAt
    have hd : HasDerivAt z
        (deriv y t * Real.exp (c * t) + y t * (Real.exp (c * t) * c) - b * Real.exp (c * t)) t :=
      ((hy_deriv t ht).mul hexp).sub (hF.const_mul b)
    have heq : deriv y t * Real.exp (c * t) + y t * (Real.exp (c * t) * c) - b * Real.exp (c * t) =
        (deriv y t + c * y t - b) * Real.exp (c * t) := by ring
    exact (heq ▸ hd).hasDerivWithinAt
  have hmono : MonotoneOn z (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hz_cont hz_deriv fun t ht ↦ by
      rw [interior_Icc] at ht
      exact mul_nonneg (sub_nonneg.mpr (hineq t ht)) (Real.exp_pos _).le
  intro t ht
  have hz0 : z 0 = y 0 := by simp [z]
  have hle : y 0 ≤ y t * Real.exp (c * t) - b * ∫ s in (0 : ℝ)..t, Real.exp (c * s) :=
    hz0 ▸ hmono ⟨le_rfl, hT⟩ ht ht.1
  have hmul : (y 0 + b * ∫ s in (0 : ℝ)..t, Real.exp (c * s)) * Real.exp (-c * t) ≤
      (y t * Real.exp (c * t)) * Real.exp (-c * t) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hR : (y t * Real.exp (c * t)) * Real.exp (-c * t) = y t := by
    calc (y t * Real.exp (c * t)) * Real.exp (-c * t) =
          y t * Real.exp (c * t + -c * t) := by rw [mul_assoc, ← Real.exp_add]
      _ = y t := by ring_nf; simp
  have hL : (b * ∫ s in (0 : ℝ)..t, Real.exp (c * s)) * Real.exp (-c * t) =
      b * ∫ s in (0 : ℝ)..t, Real.exp (-c * (t - s)) := by
    rw [mul_assoc, mul_comm (∫ s in (0 : ℝ)..t, Real.exp (c * s)) _,
      ← intervalIntegral.integral_const_mul]
    congr 2
    ext s
    rw [← Real.exp_add]
    congr 1; ring
  linarith

/-- Evaluation of the exponential convolution kernel `∫_0^T exp(-c (T - s)) ds` for `c ≠ 0`. -/
lemma integral_exp_neg_mul_sub {c T : ℝ} (hc : c ≠ 0) :
    ∫ s in (0 : ℝ)..T, Real.exp (-c * (T - s)) = (1 - Real.exp (-c * T)) / c := by
  have hprim : ∀ s ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun r ↦ Real.exp (-c * (T - r)) / c) (Real.exp (-c * (T - s))) s := by
    intro s _
    have hd1 : HasDerivAt (fun r ↦ -c * (T - r)) c s := by
      have hsub : HasDerivAt (fun r : ℝ ↦ T - r) (-1 : ℝ) s := by
        simpa using (hasDerivAt_id' s).const_sub T
      simpa using hsub.const_mul (-c)
    have hd2 := ((Real.hasDerivAt_exp (-c * (T - s))).comp s hd1).div_const c
    refine hd2.congr_deriv ?_
    field_simp [hc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    (Continuous.intervalIntegrable (by fun_prop) 0 T)]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
  ring

end IntegratingFactor

/-! ### 2. Total Population Equation and Upper Differential Inequality -/

section TotalPopulation

/-- Sum of the five components of `sihurField p P` equals
`Λ - μ N(P) - δ₁ I(P) - δ₂ H(P) - δ₃ U(P)`. -/
theorem totalPop_sihurField (p : SIHURParams) (P : SIHURState) :
    totalPop (sihurField p P) =
      p.Λ - p.μ * totalPop P - p.δ₁ * infected P - p.δ₂ * hospitalized P - p.δ₃ * icu P := by
  simp only [totalPop_def, sihurField_def, SIHURParams.k₁_def, SIHURParams.k₂_def,
    SIHURParams.k₃_def, susceptible_mkState, infected_mkState, hospitalized_mkState, icu_mkState,
    recovered_mkState]
  ring

/-- Along any integer-order SIHUR trajectory `P`, the total population `N(P(t))` satisfies
`N'(t) = Λ - μ N(P(t)) - δ₁ I(P(t)) - δ₂ H(P(t)) - δ₃ U(P(t))` (`\eqref{E106}`). -/
theorem hasDerivAt_totalPop {p : SIHURParams} {P : ℝ → SIHURState} {t : ℝ}
    (hP : HasDerivAt P (sihurField p (P t)) t) :
    HasDerivAt (fun s ↦ totalPop (P s))
      (p.Λ - p.μ * totalPop (P t) - p.δ₁ * infected (P t) -
        p.δ₂ * hospitalized (P t) - p.δ₃ * icu (P t)) t := by
  have hd : HasDerivAt (fun s ↦ totalPop (P s)) (totalPop (sihurField p (P t))) t := by
    have h0 := (EuclideanSpace.proj (0 : Fin 5)).hasFDerivAt.comp_hasDerivAt t hP
    have h1 := (EuclideanSpace.proj (1 : Fin 5)).hasFDerivAt.comp_hasDerivAt t hP
    have h2 := (EuclideanSpace.proj (2 : Fin 5)).hasFDerivAt.comp_hasDerivAt t hP
    have h3 := (EuclideanSpace.proj (3 : Fin 5)).hasFDerivAt.comp_hasDerivAt t hP
    have h4 := (EuclideanSpace.proj (4 : Fin 5)).hasFDerivAt.comp_hasDerivAt t hP
    exact (((h0.add h1).add h2).add h3).add h4
  rwa [totalPop_sihurField] at hd

/-- Under `p.IsBiological` and nonnegativity `P t ∈ ODE.nonnegOrthant (Fin 5)`, the derivative of
`totalPop (P t)` satisfies `N'(t) ≤ Λ - μ N(P(t))` (`\eqref{E106}`). -/
theorem deriv_totalPop_le {p : SIHURParams} (hp : p.IsBiological) {P : ℝ → SIHURState} {t : ℝ}
    (hP : HasDerivAt P (sihurField p (P t)) t) (hnonneg : P t ∈ ODE.nonnegOrthant (Fin 5)) :
    deriv (fun s ↦ totalPop (P s)) t ≤ p.Λ - p.μ * totalPop (P t) := by
  rw [(hasDerivAt_totalPop hP).deriv]
  have h1 : 0 ≤ p.δ₁ * infected (P t) := mul_nonneg hp.hδ₁ (hnonneg 1)
  have h2 : 0 ≤ p.δ₂ * hospitalized (P t) := mul_nonneg hp.hδ₂ (hnonneg 2)
  have h3 : 0 ≤ p.δ₃ * icu (P t) := mul_nonneg hp.hδ₃ (hnonneg 3)
  linarith

end TotalPopulation

/-! ### 3. Compartment Non-Negativity and Global Orthant Invariance -/

section Positivity

/-- Coordinate projection of `HasDerivAt` for curves in `SIHURState`. -/
lemma hasDerivAt_coord {P : ℝ → SIHURState} {v : SIHURState} {t : ℝ}
    (hP : HasDerivAt P v t) (i : Fin 5) :
    HasDerivAt (fun s ↦ P s i) (v i) t := by
  change HasDerivAt (EuclideanSpace.proj i ∘ P) (EuclideanSpace.proj i v) t
  exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hP

/-- Coordinate projection of `ContinuousOn` for curves in `SIHURState`. -/
lemma continuousOn_coord {P : ℝ → SIHURState} {s : Set ℝ}
    (hP : ContinuousOn P s) (i : Fin 5) :
    ContinuousOn (fun t ↦ P t i) s :=
  (EuclideanSpace.proj i).continuous.comp_continuousOn hP

private lemma norm_euclid3_le_of_coord_le {x : EuclideanSpace ℝ (Fin 3)} {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ i : Fin 3, |x i| ≤ C) : ‖x‖ ≤ 2 * C := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  have hs (i : Fin 3) : x i ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs]
    have hxi := hx i
    exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg hC])
  have h0 := hs 0; have h1 := hs 1; have h2 := hs 2
  nlinarith

/-- Integrating-factor nonnegativity for `S(t)` (`\eqref{Epostive101}`, `\eqref{E107}`): if `P` is a
continuous SIHUR solution on `[0, T]` with `S(0) ≥ 0`, `Λ ≥ 0`, and `N(P(t)) > 0` on `[0, T]`, then
`S(t) ≥ 0` for all `t ∈ [0, T]`. -/
theorem susceptible_nonneg_on_Icc {p : SIHURParams} (hΛ : 0 ≤ p.Λ) {P : ℝ → SIHURState} {T : ℝ}
    (hT : 0 ≤ T) (hcont : ContinuousOn P (Icc 0 T))
    (hsol : ∀ t ∈ Ioo 0 T, HasDerivAt P (sihurField p (P t)) t)
    (hS0 : 0 ≤ susceptible (P 0)) (hNpos : ∀ t ∈ Icc 0 T, 0 < totalPop (P t)) :
    ∀ t ∈ Icc 0 T, 0 ≤ susceptible (P t) := by
  have htot_cont : ContinuousOn (fun t ↦ totalPop (P t)) (Icc 0 T) := by
    simp only [totalPop_def, susceptible_def, infected_def, hospitalized_def, icu_def,
      recovered_def]
    exact (((continuousOn_coord hcont 0).add (continuousOn_coord hcont 1)).add
      (continuousOn_coord hcont 2)).add (continuousOn_coord hcont 3) |>.add
      (continuousOn_coord hcont 4)
  have hφ_cont : ContinuousOn (fun t ↦ forceOfInfection p (P t) + p.μ) (Icc 0 T) := by
    have hnum : ContinuousOn (fun t ↦ p.β * (infected (P t) + p.q * hospitalized (P t) +
        p.m * icu (P t))) (Icc 0 T) :=
      continuousOn_const.mul (((continuousOn_coord hcont 1).add
        (continuousOn_const.mul (continuousOn_coord hcont 2))).add
        (continuousOn_const.mul (continuousOn_coord hcont 3)))
    exact (hnum.div htot_cont fun t ht ↦ (hNpos t ht).ne').add continuousOn_const
  have hS_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ susceptible (P s)) (deriv (fun s ↦ susceptible (P s)) t) t := fun t ht ↦
    (hasDerivAt_coord (hsol t ht) 0).deriv ▸ hasDerivAt_coord (hsol t ht) 0
  have hineq : ∀ t ∈ Ioo 0 T, 0 ≤ deriv (fun s ↦ susceptible (P s)) t +
      (forceOfInfection p (P t) + p.μ) * susceptible (P t) := fun t ht ↦ by
    have hd : HasDerivAt (fun s ↦ susceptible (P s)) (susceptible (sihurField p (P t))) t :=
      hasDerivAt_coord (hsol t ht) 0
    rw [hd.deriv, susceptible_sihurField]
    linarith
  intro t ht
  have hlb := linear_deriv_ge_zero_bound hT (continuousOn_coord hcont 0) hφ_cont hS_deriv hineq t ht
  exact (mul_nonneg hS0 (Real.exp_pos _).le).trans hlb

/-- Cooperative Metzler nonnegativity for `(I(t), H(t), U(t))`: when `S(t) ≥ 0` and `N(P(t)) > 0`
on `[0, T]` and `I(0), H(0), U(0) ≥ 0`, the infected compartments remain nonnegative on `[0, T]`. -/
theorem infected_hospitalized_icu_nonneg_on_Icc {p : SIHURParams} (hp : p.IsBiological)
    {P : ℝ → SIHURState} {T : ℝ} (hT : 0 ≤ T) (hcont : ContinuousOn P (Icc 0 T))
    (hsol : ∀ t ∈ Ioo 0 T, HasDerivAt P (sihurField p (P t)) t)
    (hI0 : 0 ≤ infected (P 0)) (hH0 : 0 ≤ hospitalized (P 0)) (hU0 : 0 ≤ icu (P 0))
    (hSnn : ∀ t ∈ Icc 0 T, 0 ≤ susceptible (P t))
    (hNpos : ∀ t ∈ Icc 0 T, 0 < totalPop (P t)) :
    ∀ t ∈ Icc 0 T, 0 ≤ infected (P t) ∧ 0 ≤ hospitalized (P t) ∧ 0 ≤ icu (P t) := by
  let Y : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    WithLp.toLp 2 ![infected (P t), hospitalized (P t), icu (P t)]
  let αf : ℝ → ℝ := fun t ↦ p.β * susceptible (P t) / totalPop (P t)
  let v : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun t y ↦
    WithLp.toLp 2
      ![αf t * (y 0 + p.q * y 1 + p.m * y 2) - p.k₁ * y 0,
        p.γ₁ * y 0 - p.k₂ * y 1,
        p.γ₂ * y 0 + p.τ * y 1 - p.k₃ * y 2]
  have htot_cont : ContinuousOn (fun t ↦ totalPop (P t)) (Icc 0 T) := by
    simp only [totalPop_def, susceptible_def, infected_def, hospitalized_def, icu_def,
      recovered_def]
    exact (((continuousOn_coord hcont 0).add (continuousOn_coord hcont 1)).add
      (continuousOn_coord hcont 2)).add (continuousOn_coord hcont 3) |>.add
      (continuousOn_coord hcont 4)
  have hα_cont : ContinuousOn αf (Icc 0 T) :=
    (continuousOn_const.mul (continuousOn_coord hcont 0)).div htot_cont
      fun t ht ↦ (hNpos t ht).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hα_cont
  have hM_nn : 0 ≤ M := (norm_nonneg (αf 0)).trans (hM 0 ⟨le_rfl, hT⟩)
  let L : ℝ := 3 * (M * (1 + p.q + p.m) + p.k₁ + p.k₂ + p.k₃ + p.γ₁ + p.γ₂ + p.τ)
  have hY_cont : ContinuousOn Y (Icc 0 T) := by
    refine ContinuousOn.comp
      ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous).continuousOn
      ?_ (mapsTo_univ _ _)
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · exact continuousOn_coord hcont 1
    · exact continuousOn_coord hcont 2
    · exact continuousOn_coord hcont 3
  have hY_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt Y (v t (Y t)) t := fun t ht ↦ by
    have hd1 := hasDerivAt_coord (hsol t ht) 1
    have hd2 := hasDerivAt_coord (hsol t ht) 2
    have hd3 := hasDerivAt_coord (hsol t ht) 3
    let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let e1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    have hY_eq : Y = fun s ↦ infected (P s) • e0 + hospitalized (P s) • e1 + icu (P s) • e2 := by
      funext s; ext i; fin_cases i <;> simp [Y, e0, e1, e2]
    have hcomb := ((hd1.smul_const e0).add (hd2.smul_const e1)).add (hd3.smul_const e2)
    rw [hY_eq]
    refine hcomb.congr_deriv ?_
    ext i
    fin_cases i
    · simp [e0, e1, e2, v, sihurField_def, mkState_apply, infected_def, hospitalized_def, icu_def,
        forceOfInfection_def]
      dsimp only [αf]; ring
    · simp [e0, e1, e2, v, sihurField_def, mkState_apply, infected_def, hospitalized_def]
    · simp [e0, e1, e2, v, sihurField_def, mkState_apply, infected_def, hospitalized_def, icu_def]
  have hY0 : Y 0 ∈ ODE.nonnegOrthant (Fin 3) := fun i ↦ by
    fin_cases i <;> assumption
  have hv_lip : ∀ t ∈ Ioo 0 T, ∀ y z, ‖v t y - v t z‖ ≤ L * ‖y - z‖ := fun t ht y z ↦ by
    have hαt : |αf t| ≤ M := by simpa [Real.norm_eq_abs] using hM t (Ioo_subset_Icc_self ht)
    have hc (i : Fin 3) : |y i - z i| ≤ ‖y - z‖ := by
      simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - z) i
    have h0 : |(v t y - v t z) 0| ≤
        (M * (1 + p.q + p.m) + p.k₁ + p.k₂ + p.k₃ + p.γ₁ + p.γ₂ + p.τ) * ‖y - z‖ := by
      have heq : (v t y - v t z) 0 = αf t * ((y 0 - z 0) + p.q * (y 1 - z 1) + p.m * (y 2 - z 2)) -
          p.k₁ * (y 0 - z 0) := by
        change (αf t * (y 0 + p.q * y 1 + p.m * y 2) - p.k₁ * y 0) -
          (αf t * (z 0 + p.q * z 1 + p.m * z 2) - p.k₁ * z 0) = _
        ring
      rw [heq]
      have hq := hp.hq; have hm := hp.hm; have hk₁ := hp.k₁_pos.le
      calc |αf t * ((y 0 - z 0) + p.q * (y 1 - z 1) + p.m * (y 2 - z 2)) - p.k₁ * (y 0 - z 0)|
        _ ≤ |αf t| * (|y 0 - z 0| + p.q * |y 1 - z 1| + p.m * |y 2 - z 2|) +
              p.k₁ * |y 0 - z 0| := by
            calc _ ≤ |αf t * ((y 0 - z 0) + p.q * (y 1 - z 1) + p.m * (y 2 - z 2))| +
                  |p.k₁ * (y 0 - z 0)| := abs_sub _ _
              _ = |αf t| * |(y 0 - z 0) + p.q * (y 1 - z 1) + p.m * (y 2 - z 2)| +
                  p.k₁ * |y 0 - z 0| := by rw [abs_mul, abs_mul, abs_of_nonneg hk₁]
              _ ≤ |αf t| * (|y 0 - z 0| + p.q * |y 1 - z 1| + p.m * |y 2 - z 2|) +
                  p.k₁ * |y 0 - z 0| := by
                  gcongr
                  calc |(y 0 - z 0) + p.q * (y 1 - z 1) + p.m * (y 2 - z 2)|
                    _ ≤ |(y 0 - z 0) + p.q * (y 1 - z 1)| + |p.m * (y 2 - z 2)| := abs_add_le _ _
                    _ ≤ |y 0 - z 0| + |p.q * (y 1 - z 1)| + |p.m * (y 2 - z 2)| := by
                        gcongr; exact abs_add_le _ _
                    _ = |y 0 - z 0| + p.q * |y 1 - z 1| + p.m * |y 2 - z 2| := by
                        rw [abs_mul, abs_of_nonneg hq, abs_mul, abs_of_nonneg hm]
        _ ≤ M * (‖y - z‖ + p.q * ‖y - z‖ + p.m * ‖y - z‖) + p.k₁ * ‖y - z‖ := by
            have := hc 0; have := hc 1; have := hc 2; gcongr
        _ ≤ (M * (1 + p.q + p.m) + p.k₁ + p.k₂ + p.k₃ + p.γ₁ + p.γ₂ + p.τ) * ‖y - z‖ := by
            have := hp.k₂_pos.le; have := hp.k₃_pos.le
            have := hp.hγ₁; have := hp.hγ₂; have := hp.hτ
            have := norm_nonneg (y - z); nlinarith
    have h1 : |(v t y - v t z) 1| ≤
        (M * (1 + p.q + p.m) + p.k₁ + p.k₂ + p.k₃ + p.γ₁ + p.γ₂ + p.τ) * ‖y - z‖ := by
      have heq : (v t y - v t z) 1 = p.γ₁ * (y 0 - z 0) - p.k₂ * (y 1 - z 1) := by
        change (p.γ₁ * y 0 - p.k₂ * y 1) - (p.γ₁ * z 0 - p.k₂ * z 1) = _; ring
      rw [heq]
      have hγ₁ := hp.hγ₁; have hk₂ := hp.k₂_pos.le
      calc |p.γ₁ * (y 0 - z 0) - p.k₂ * (y 1 - z 1)|
        _ ≤ p.γ₁ * |y 0 - z 0| + p.k₂ * |y 1 - z 1| := by
            calc _ ≤ |p.γ₁ * (y 0 - z 0)| + |p.k₂ * (y 1 - z 1)| := abs_sub _ _
              _ = p.γ₁ * |y 0 - z 0| + p.k₂ * |y 1 - z 1| := by
                  rw [abs_mul, abs_of_nonneg hγ₁, abs_mul, abs_of_nonneg hk₂]
        _ ≤ p.γ₁ * ‖y - z‖ + p.k₂ * ‖y - z‖ := by have := hc 0; have := hc 1; gcongr
        _ ≤ (M * (1 + p.q + p.m) + p.k₁ + p.k₂ + p.k₃ + p.γ₁ + p.γ₂ + p.τ) * ‖y - z‖ := by
            have hcub : 0 ≤ M * (1 + p.q + p.m) * ‖y - z‖ := by
              have := hp.hq; have := hp.hm; positivity
            have := hp.k₁_pos.le; have := hp.k₃_pos.le
            have := hp.hγ₂; have := hp.hτ; have := norm_nonneg (y - z); nlinarith
    have h2 : |(v t y - v t z) 2| ≤
        (M * (1 + p.q + p.m) + p.k₁ + p.k₂ + p.k₃ + p.γ₁ + p.γ₂ + p.τ) * ‖y - z‖ := by
      have heq : (v t y - v t z) 2 =
          p.γ₂ * (y 0 - z 0) + p.τ * (y 1 - z 1) - p.k₃ * (y 2 - z 2) := by
        change (p.γ₂ * y 0 + p.τ * y 1 - p.k₃ * y 2) -
          (p.γ₂ * z 0 + p.τ * z 1 - p.k₃ * z 2) = _; ring
      rw [heq]
      have hγ₂ := hp.hγ₂; have hτ := hp.hτ; have hk₃ := hp.k₃_pos.le
      calc |p.γ₂ * (y 0 - z 0) + p.τ * (y 1 - z 1) - p.k₃ * (y 2 - z 2)|
        _ ≤ p.γ₂ * |y 0 - z 0| + p.τ * |y 1 - z 1| + p.k₃ * |y 2 - z 2| := by
            calc _ ≤ |p.γ₂ * (y 0 - z 0) + p.τ * (y 1 - z 1)| + |p.k₃ * (y 2 - z 2)| := abs_sub _ _
              _ ≤ |p.γ₂ * (y 0 - z 0)| + |p.τ * (y 1 - z 1)| + |p.k₃ * (y 2 - z 2)| := by
                  gcongr; exact abs_add_le _ _
              _ = p.γ₂ * |y 0 - z 0| + p.τ * |y 1 - z 1| + p.k₃ * |y 2 - z 2| := by
                  rw [abs_mul, abs_of_nonneg hγ₂, abs_mul, abs_of_nonneg hτ,
                    abs_mul, abs_of_nonneg hk₃]
        _ ≤ p.γ₂ * ‖y - z‖ + p.τ * ‖y - z‖ + p.k₃ * ‖y - z‖ := by
            have := hc 0; have := hc 1; have := hc 2; gcongr
        _ ≤ (M * (1 + p.q + p.m) + p.k₁ + p.k₂ + p.k₃ + p.γ₁ + p.γ₂ + p.τ) * ‖y - z‖ := by
            have hcub : 0 ≤ M * (1 + p.q + p.m) * ‖y - z‖ := by
              have := hp.hq; have := hp.hm; positivity
            have := hp.k₁_pos.le; have := hp.k₂_pos.le
            have := hp.hγ₁; have := norm_nonneg (y - z); nlinarith
    let B : ℝ := M * (1 + p.q + p.m) + p.k₁ + p.k₂ + p.k₃ + p.γ₁ + p.γ₂ + p.τ
    have hB : 0 ≤ B := by
      have := hp.hq; have := hp.hm; have := hp.k₁_pos.le; have := hp.k₂_pos.le
      have := hp.k₃_pos.le; have := hp.hγ₁; have := hp.hγ₂; have := hp.hτ; positivity
    have hL : 0 ≤ L := by dsimp only [L]; positivity
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _)), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    have hs0 : (v t y - v t z) 0 ^ 2 ≤ (B * ‖y - z‖) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg (mul_nonneg hB (norm_nonneg _))])
    have hs1 : (v t y - v t z) 1 ^ 2 ≤ (B * ‖y - z‖) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg (mul_nonneg hB (norm_nonneg _))])
    have hs2 : (v t y - v t z) 2 ^ 2 ≤ (B * ‖y - z‖) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg (mul_nonneg hB (norm_nonneg _))])
    dsimp only [L]
    nlinarith
  have hv_inward : ∀ t ∈ Ioo 0 T, ∀ y ∈ ODE.nonnegOrthant (Fin 3), ∀ i, y i = 0 → 0 ≤ v t y i := by
    intro t ht y hy i hyi
    have ht_cc := Ioo_subset_Icc_self ht
    have hα_nn : 0 ≤ αf t :=
      div_nonneg (mul_nonneg hp.hβ.le (hSnn t ht_cc)) (hNpos t ht_cc).le
    fin_cases i
    · change y 0 = 0 at hyi
      change 0 ≤ αf t * (y 0 + p.q * y 1 + p.m * y 2) - p.k₁ * y 0
      rw [hyi, zero_add, mul_zero, sub_zero]
      exact mul_nonneg hα_nn (add_nonneg (mul_nonneg hp.hq (hy 1)) (mul_nonneg hp.hm (hy 2)))
    · change y 1 = 0 at hyi
      change 0 ≤ p.γ₁ * y 0 - p.k₂ * y 1
      rw [hyi, mul_zero, sub_zero]
      exact mul_nonneg hp.hγ₁ (hy 0)
    · change y 2 = 0 at hyi
      change 0 ≤ p.γ₂ * y 0 + p.τ * y 1 - p.k₃ * y 2
      rw [hyi, mul_zero, sub_zero]
      exact add_nonneg (mul_nonneg hp.hγ₂ (hy 0)) (mul_nonneg hp.hτ (hy 1))
  have hinv := ODE.mem_nonnegOrthant_of_inward hY_cont hY_deriv hY0 hv_lip hv_inward
  intro t ht
  exact ⟨hinv t ht 0, hinv t ht 1, hinv t ht 2⟩

/-- Integrating-factor nonnegativity for `R(t)`: when `I, H, U ≥ 0` on `[0, T]` and `R(0) ≥ 0`,
`R(t) ≥ 0` for all `t ∈ [0, T]`. -/
theorem recovered_nonneg_on_Icc {p : SIHURParams} (hp : p.IsBiological)
    {P : ℝ → SIHURState} {T : ℝ} (hT : 0 ≤ T) (hcont : ContinuousOn P (Icc 0 T))
    (hsol : ∀ t ∈ Ioo 0 T, HasDerivAt P (sihurField p (P t)) t)
    (hR0 : 0 ≤ recovered (P 0))
    (hIHU : ∀ t ∈ Icc 0 T, 0 ≤ infected (P t) ∧ 0 ≤ hospitalized (P t) ∧ 0 ≤ icu (P t)) :
    ∀ t ∈ Icc 0 T, 0 ≤ recovered (P t) := by
  have hR_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ recovered (P s)) (deriv (fun s ↦ recovered (P s)) t) t := fun t ht ↦
    (hasDerivAt_coord (hsol t ht) 4).deriv ▸ hasDerivAt_coord (hsol t ht) 4
  have hineq : ∀ t ∈ Ioo 0 T,
      0 ≤ deriv (fun s ↦ recovered (P s)) t + p.μ * recovered (P t) := fun t ht ↦ by
    obtain ⟨hI, hH, hU⟩ := hIHU t (Ioo_subset_Icc_self ht)
    have hd : HasDerivAt (fun s ↦ recovered (P s)) (recovered (sihurField p (P t))) t :=
      hasDerivAt_coord (hsol t ht) 4
    rw [hd.deriv, recovered_sihurField]
    have := mul_nonneg hp.hθ₁ hI; have := mul_nonneg hp.hθ₂ hH; have := mul_nonneg hp.hθ₃ hU
    linarith
  intro t ht
  have hlb := linear_deriv_ge_zero_bound hT (continuousOn_coord hcont 4) continuousOn_const
    hR_deriv hineq t ht
  exact (mul_nonneg hR0 (Real.exp_pos _).le).trans hlb

/-- **Global non-negativity and strict total-population positivity from positive initial data**
(Lemma `\label{lem100}`, Part 1): under `p.IsBiological`, every integer-order SIHUR solution `P`
starting in `ODE.nonnegOrthant (Fin 5)` with `totalPop (P 0) > 0` satisfies
`totalPop (P t) > 0` and `P t ∈ ODE.nonnegOrthant (Fin 5)` for all `t ≥ 0`. -/
theorem totalPop_pos_and_mem_nonnegOrthant_of_pos {p : SIHURParams} (hp : p.IsBiological)
    {P : ℝ → SIHURState} (hsol : IsSIHURSolution p P)
    (hP0 : P 0 ∈ ODE.nonnegOrthant (Fin 5)) (hN0 : 0 < totalPop (P 0)) :
    ∀ t ≥ (0 : ℝ), 0 < totalPop (P t) ∧ P t ∈ ODE.nonnegOrthant (Fin 5) := by
  have hP_cont : ContinuousOn P (Ici 0) := fun t ht ↦
    (hsol t ht).continuousAt.continuousWithinAt
  have htot_cont : ContinuousOn (fun t ↦ totalPop (P t)) (Ici 0) := by
    simp only [totalPop_def, susceptible_def, infected_def, hospitalized_def, icu_def,
      recovered_def]
    exact (((continuousOn_coord hP_cont 0).add (continuousOn_coord hP_cont 1)).add
      (continuousOn_coord hP_cont 2)).add (continuousOn_coord hP_cont 3) |>.add
      (continuousOn_coord hP_cont 4)
  have horth_of_pos : ∀ {T : ℝ}, 0 ≤ T → (∀ t ∈ Icc 0 T, 0 < totalPop (P t)) →
      ∀ t ∈ Icc 0 T, P t ∈ ODE.nonnegOrthant (Fin 5) := by
    intro T hT hpos
    have hcontT : ContinuousOn P (Icc 0 T) := hP_cont.mono Icc_subset_Ici_self
    have hsolT : ∀ t ∈ Ioo 0 T, HasDerivAt P (sihurField p (P t)) t :=
      fun t ht ↦ hsol t ht.1.le
    have hS := susceptible_nonneg_on_Icc hp.hΛ.le hT hcontT hsolT (hP0 0) hpos
    have hIHU := infected_hospitalized_icu_nonneg_on_Icc hp hT hcontT hsolT
      (hP0 1) (hP0 2) (hP0 3) hS hpos
    have hR := recovered_nonneg_on_Icc hp hT hcontT hsolT (hP0 4) hIHU
    intro t ht i
    fin_cases i
    · exact hS t ht
    · exact (hIHU t ht).1
    · exact (hIHU t ht).2.1
    · exact (hIHU t ht).2.2
    · exact hR t ht
  have hall_pos : ∀ t ≥ (0 : ℝ), 0 < totalPop (P t) := by
    intro T hT
    by_contra hnot
    push Not at hnot
    have hcl : IsClosed {t ∈ Ici (0 : ℝ) | totalPop (P t) ≤ 0} :=
      htot_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic
    let S₀ : Set ℝ := Icc 0 T ∩ {t ∈ Ici (0 : ℝ) | totalPop (P t) ≤ 0}
    have hS₀_comp : IsCompact S₀ := isCompact_Icc.inter_right hcl
    have hS₀_ne : S₀.Nonempty := ⟨T, ⟨hT, le_rfl⟩, ⟨hT, hnot⟩⟩
    obtain ⟨tstar, htstar_mem, htstar_min⟩ := hS₀_comp.exists_isMinOn hS₀_ne continuousOn_id
    have htstar_pos : 0 < tstar := by
      rcases eq_or_lt_of_le htstar_mem.1.1 with h0 | hpos
      · have hle0 : totalPop (P tstar) ≤ 0 := htstar_mem.2.2
        rw [← h0] at hle0
        linarith
      · exact hpos
    have hlt_pos : ∀ s ∈ Ico 0 tstar, 0 < totalPop (P s) := by
      intro s hs
      by_contra hs_le
      push Not at hs_le
      have hmin := htstar_min ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, ⟨hs.1, hs_le⟩⟩
      exact not_lt_of_ge hmin hs.2
    have horth_lt : ∀ s ∈ Ico 0 tstar, P s ∈ ODE.nonnegOrthant (Fin 5) := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1
      exact horth_of_pos hs0 (fun r hr ↦ hlt_pos r ⟨hr.1, hr.2.trans_lt hs.2⟩) s ⟨hs0, le_rfl⟩
    let δmax : ℝ := max p.δ₁ (max p.δ₂ p.δ₃)
    have hδmax : 0 ≤ δmax := le_max_of_le_left hp.hδ₁
    let c : ℝ := p.μ + δmax
    have hN_deriv : ∀ t ∈ Ioo 0 tstar,
        HasDerivAt (fun s ↦ totalPop (P s)) (deriv (fun s ↦ totalPop (P s)) t) t := fun t ht ↦
      (hasDerivAt_totalPop (hsol t ht.1.le)).deriv ▸ hasDerivAt_totalPop (hsol t ht.1.le)
    have hineq : ∀ t ∈ Ioo 0 tstar,
        0 ≤ deriv (fun s ↦ totalPop (P s)) t + c * totalPop (P t) := fun t ht ↦ by
      rw [(hasDerivAt_totalPop (hsol t ht.1.le)).deriv]
      have hnn := horth_lt t ⟨ht.1.le, ht.2⟩
      have hI := hnn 1; have hH := hnn 2; have hU := hnn 3
      have htot_ge : infected (P t) + hospitalized (P t) + icu (P t) ≤ totalPop (P t) := by
        rw [totalPop_def, susceptible_def, infected_def, hospitalized_def, icu_def, recovered_def]
        have := hnn 0; have := hnn 4
        change (P t).ofLp 1 + (P t).ofLp 2 + (P t).ofLp 3 ≤
          (P t).ofLp 0 + (P t).ofLp 1 + (P t).ofLp 2 + (P t).ofLp 3 + (P t).ofLp 4
        linarith
      have h1 : p.δ₁ * infected (P t) ≤ δmax * infected (P t) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hI
      have h2 : p.δ₂ * hospitalized (P t) ≤ δmax * hospitalized (P t) :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hH
      have h3 : p.δ₃ * icu (P t) ≤ δmax * icu (P t) :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hU
      have hΛ := hp.hΛ.le
      dsimp only [c]; nlinarith
    have hlb := linear_deriv_ge_zero_bound htstar_pos.le
      (htot_cont.mono (Icc_subset_Ici_self)) continuousOn_const hN_deriv hineq
      tstar ⟨htstar_pos.le, le_rfl⟩
    have hpos_tstar : 0 < totalPop (P tstar) :=
      (mul_pos hN0 (Real.exp_pos _)).trans_le hlb
    have hle_tstar : totalPop (P tstar) ≤ 0 := htstar_mem.2.2
    linarith
  intro t ht
  exact ⟨hall_pos t ht, horth_of_pos ht (fun s hs ↦ hall_pos s hs.1) t ⟨ht, le_rfl⟩⟩

/-- Short-time boundary behavior from `P(0) = 0`: on a small interval `[0, δ]`, `N(P(t)) > 0` for
`t ∈ (0, δ]`, `P(t)` stays in the nonnegative orthant, and `I(t) = H(t) = U(t) = R(t) = 0`. -/
lemma vanishing_infected_on_Icc_of_zero {p : SIHURParams} (hp : p.IsBiological)
    {P : ℝ → SIHURState} (hsol : IsSIHURSolution p P)
    (hP0 : P 0 ∈ ODE.nonnegOrthant (Fin 5)) (hN0 : totalPop (P 0) = 0) :
    ∃ δ > (0 : ℝ),
      (∀ t ∈ Ioc 0 δ, 0 < totalPop (P t)) ∧
      (∀ t ∈ Icc 0 δ, P t ∈ ODE.nonnegOrthant (Fin 5)) ∧
      (∀ t ∈ Icc 0 δ,
        infected (P t) = 0 ∧ hospitalized (P t) = 0 ∧ icu (P t) = 0 ∧ recovered (P t) = 0) := by
  have hP0_zero : P 0 = 0 := by
    have h0 := hP0 0; have h1 := hP0 1; have h2 := hP0 2; have h3 := hP0 3; have h4 := hP0 4
    rw [totalPop_def, susceptible_def, infected_def, hospitalized_def, icu_def,
      recovered_def] at hN0
    ext i
    fin_cases i <;> simp <;> linarith
  have hdP0 : HasDerivAt P (sihurField p (P 0)) 0 := hsol 0 le_rfl
  have hdS : HasDerivAt (fun t ↦ susceptible (P t)) p.Λ 0 := by
    have h := hasDerivAt_coord hdP0 0
    have hval : sihurField p (P 0) 0 = p.Λ := by
      change susceptible (sihurField p (P 0)) = p.Λ
      simp [hP0_zero, forceOfInfection_def]
    exact hval ▸ h
  have hd_coord (i : Fin 5) (hi : sihurField p (P 0) i = 0) :
      HasDerivAt (fun t ↦ P t i) 0 0 := (hasDerivAt_coord hdP0 i).congr_deriv hi
  have hd1 : HasDerivAt (fun t ↦ P t 1) 0 0 := hd_coord 1 (by
    change infected (sihurField p (P 0)) = 0
    simp [hP0_zero, forceOfInfection_def])
  have hd2 : HasDerivAt (fun t ↦ P t 2) 0 0 := hd_coord 2 (by
    change hospitalized (sihurField p (P 0)) = 0
    simp [hP0_zero])
  have hd3 : HasDerivAt (fun t ↦ P t 3) 0 0 := hd_coord 3 (by
    change icu (sihurField p (P 0)) = 0
    simp [hP0_zero])
  have hd4 : HasDerivAt (fun t ↦ P t 4) 0 0 := hd_coord 4 (by
    change recovered (sihurField p (P 0)) = 0
    simp [hP0_zero])
  have hΛ := hp.hΛ
  have hε : 0 < p.Λ / 16 := by positivity
  have hlimS := (hasDerivAt_iff_tendsto_slope.mp hdS).eventually (Ioi_mem_nhds (half_lt_self hΛ))
  have hlim_zero {f : ℝ → ℝ} (hf : HasDerivAt f 0 0) :
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), slope f 0 t ∈ Ioo (-(p.Λ / 16)) (p.Λ / 16) :=
    (hasDerivAt_iff_tendsto_slope.mp hf).eventually (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)
  have hall := hlimS.and
    ((hlim_zero hd1).and ((hlim_zero hd2).and ((hlim_zero hd3).and (hlim_zero hd4))))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall
  obtain ⟨r, hr_pos, hr⟩ := hall
  refine ⟨r / 2, half_pos hr_pos, ?_⟩
  set δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hloc : ∀ t ∈ Ioc 0 δ,
      (p.Λ / 2) * t ≤ susceptible (P t) ∧
      (p.Λ / 4) * t ≤ totalPop (P t) ∧
      |susceptible (P t) / totalPop (P t)| ≤ 2 := by
    intro t ht
    have ht_dist : dist t 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      have ht_le : t ≤ r / 2 := ht.2
      linarith
    obtain ⟨hS_sl, h1_sl, h2_sl, h3_sl, h4_sl⟩ := hr ht_dist ht.1.ne'
    rw [slope_def_field, sub_zero] at hS_sl h1_sl h2_sl h3_sl h4_sl
    have hS0_eq : susceptible (P 0) = 0 := by simp [hP0_zero]
    rw [hS0_eq, sub_zero] at hS_sl
    have hS_lb : (p.Λ / 2) * t ≤ susceptible (P t) := ((lt_div_iff₀ ht.1).mp hS_sl).le
    have habs_k {i : Fin 5}
        (hsl : P t i / t ∈ Ioo (-(p.Λ / 16)) (p.Λ / 16)) : |P t i| ≤ (p.Λ / 16) * t := by
      have habs : |P t i / t| < p.Λ / 16 := abs_lt.mpr hsl
      rw [abs_div, abs_of_pos ht.1] at habs
      exact ((div_lt_iff₀ ht.1).mp habs).le
    have h01 : P 0 1 = 0 := by simp [hP0_zero]
    have h02 : P 0 2 = 0 := by simp [hP0_zero]
    have h03 : P 0 3 = 0 := by simp [hP0_zero]
    have h04 : P 0 4 = 0 := by simp [hP0_zero]
    rw [h01, sub_zero] at h1_sl; rw [h02, sub_zero] at h2_sl
    rw [h03, sub_zero] at h3_sl; rw [h04, sub_zero] at h4_sl
    have ha1 := habs_k h1_sl
    have ha2 := habs_k h2_sl
    have ha3 := habs_k h3_sl
    have ha4 := habs_k h4_sl
    have hN_lb : (p.Λ / 4) * t ≤ totalPop (P t) := by
      rw [totalPop_def, susceptible_def, infected_def, hospitalized_def, icu_def,
        recovered_def] at *
      have hring : (p.Λ / 4) * t = (p.Λ / 2) * t - 4 * ((p.Λ / 16) * t) := by ring
      linarith [neg_abs_le (P t 1), neg_abs_le (P t 2), neg_abs_le (P t 3), neg_abs_le (P t 4)]
    have hN_pos : 0 < totalPop (P t) := (mul_pos (by positivity) ht.1).trans_le hN_lb
    have hS_pos : 0 < susceptible (P t) := (mul_pos (by positivity) ht.1).trans_le hS_lb
    have hS_ub : susceptible (P t) ≤ 2 * totalPop (P t) := by
      rw [totalPop_def, susceptible_def, infected_def, hospitalized_def, icu_def,
        recovered_def] at *
      have hring : (p.Λ / 2) * t = 8 * ((p.Λ / 16) * t) := by ring
      linarith [neg_abs_le (P t 1), neg_abs_le (P t 2), neg_abs_le (P t 3), neg_abs_le (P t 4)]
    have hdiv_le : |susceptible (P t) / totalPop (P t)| ≤ 2 := by
      rw [abs_of_nonneg (div_nonneg hS_pos.le hN_pos.le)]
      exact (div_le_iff₀ hN_pos).mpr hS_ub
    exact ⟨hS_lb, hN_lb, hdiv_le⟩
  have hP_cont : ContinuousOn P (Icc 0 δ) := fun t ht ↦
    (hsol t ht.1).continuousAt.continuousWithinAt
  let Y : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    WithLp.toLp 2 ![infected (P t), hospitalized (P t), icu (P t)]
  have hY_cont : ContinuousOn Y (Icc 0 δ) := by
    refine ContinuousOn.comp
      ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous).continuousOn
      ?_ (mapsTo_univ _ _)
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · exact continuousOn_coord hP_cont 1
    · exact continuousOn_coord hP_cont 2
    · exact continuousOn_coord hP_cont 3
  let Y' : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    WithLp.toLp 2
      ![infected (sihurField p (P t)), hospitalized (sihurField p (P t)), icu (sihurField p (P t))]
  have hY_deriv : ∀ t ∈ Ioo 0 δ, HasDerivAt Y (Y' t) t := fun t ht ↦ by
    have hd1 := hasDerivAt_coord (hsol t ht.1.le) 1
    have hd2 := hasDerivAt_coord (hsol t ht.1.le) 2
    have hd3 := hasDerivAt_coord (hsol t ht.1.le) 3
    let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let e1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    have hY_eq : Y = fun s ↦ infected (P s) • e0 + hospitalized (P s) • e1 + icu (P s) • e2 := by
      funext s; ext i; fin_cases i <;> simp [Y, e0, e1, e2]
    have hcomb := ((hd1.smul_const e0).add (hd2.smul_const e1)).add (hd3.smul_const e2)
    rw [hY_eq]
    refine hcomb.congr_deriv ?_
    ext i
    fin_cases i <;> simp [e0, e1, e2, Y', infected_def, hospitalized_def, icu_def]
  have hY0 : ‖Y 0‖ ≤ 0 := by
    have hYz : Y 0 = 0 := by ext i; fin_cases i <;> simp [Y, hP0_zero]
    simp [hYz]
  let B : ℝ := 2 * p.β * (1 + p.q + p.m) + p.k₁ + p.γ₁ + p.k₂ + p.γ₂ + p.τ + p.k₃
  have hB : 0 ≤ B := by
    have := hp.hβ; have := hp.hq; have := hp.hm; have := hp.k₁_pos.le
    have := hp.k₂_pos.le; have := hp.k₃_pos.le; have := hp.hγ₁; have := hp.hγ₂; have := hp.hτ
    positivity
  have hY_bound : ∀ t ∈ Ioo 0 δ, ‖Y' t‖ ≤ (2 * B) * ‖Y t‖ + 0 := fun t ht ↦ by
    rw [add_zero]
    have hratio := (hloc t (Ioo_subset_Ioc_self ht)).2.2
    have hc (i : Fin 3) : |Y t i| ≤ ‖Y t‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Y t) i
    rw [mul_assoc]
    refine norm_euclid3_le_of_coord_le (mul_nonneg hB (norm_nonneg _)) fun i ↦ ?_
    fin_cases i
    · have heq : (Y' t) 0 = p.β * (susceptible (P t) / totalPop (P t)) *
          (Y t 0 + p.q * Y t 1 + p.m * Y t 2) - p.k₁ * Y t 0 := by
        change infected (sihurField p (P t)) = _
        rw [infected_sihurField, forceOfInfection_def]
        have h0 : Y t 0 = infected (P t) := rfl
        have h1 : Y t 1 = hospitalized (P t) := rfl
        have h2 : Y t 2 = icu (P t) := rfl
        rw [h0, h1, h2]; ring
      change |(Y' t) 0| ≤ B * ‖Y t‖
      rw [heq]
      have hβ := hp.hβ.le; have hq := hp.hq; have hm := hp.hm; have hk₁ := hp.k₁_pos.le
      calc |p.β * (susceptible (P t) / totalPop (P t)) *
              (Y t 0 + p.q * Y t 1 + p.m * Y t 2) - p.k₁ * Y t 0|
        _ ≤ |p.β * (susceptible (P t) / totalPop (P t))| *
              (|Y t 0| + p.q * |Y t 1| + p.m * |Y t 2|) + p.k₁ * |Y t 0| := by
            calc _ ≤ |p.β * (susceptible (P t) / totalPop (P t)) *
                    (Y t 0 + p.q * Y t 1 + p.m * Y t 2)| + |p.k₁ * Y t 0| := abs_sub _ _
              _ = |p.β * (susceptible (P t) / totalPop (P t))| *
                    |(Y t 0 + p.q * Y t 1) + p.m * Y t 2| + p.k₁ * |Y t 0| := by
                  rw [abs_mul _ (Y t 0 + p.q * Y t 1 + p.m * Y t 2),
                    abs_mul p.k₁ (Y t 0), abs_of_nonneg hk₁, add_assoc]
              _ ≤ |p.β * (susceptible (P t) / totalPop (P t))| *
                    (|Y t 0| + p.q * |Y t 1| + p.m * |Y t 2|) + p.k₁ * |Y t 0| := by
                  gcongr
                  calc |(Y t 0 + p.q * Y t 1) + p.m * Y t 2|
                    _ ≤ |Y t 0 + p.q * Y t 1| + |p.m * Y t 2| := abs_add_le _ _
                    _ ≤ |Y t 0| + |p.q * Y t 1| + |p.m * Y t 2| := by
                        gcongr; exact abs_add_le _ _
                    _ = |Y t 0| + p.q * |Y t 1| + p.m * |Y t 2| := by
                        rw [abs_mul, abs_of_nonneg hq, abs_mul, abs_of_nonneg hm]
        _ ≤ (2 * p.β) * (‖Y t‖ + p.q * ‖Y t‖ + p.m * ‖Y t‖) + p.k₁ * ‖Y t‖ := by
            have hbp : |p.β * (susceptible (P t) / totalPop (P t))| ≤ 2 * p.β := by
              rw [abs_mul, abs_of_nonneg hβ]
              nlinarith
            have := hc 0; have := hc 1; have := hc 2
            gcongr
        _ ≤ B * ‖Y t‖ := by
            have := hp.hγ₁; have := hp.hγ₂; have := hp.hτ
            have := hp.k₂_pos.le; have := hp.k₃_pos.le; have := norm_nonneg (Y t)
            dsimp only [B]; nlinarith
    · have heq : (Y' t) 1 = p.γ₁ * Y t 0 - p.k₂ * Y t 1 := by
        change hospitalized (sihurField p (P t)) = _
        rw [hospitalized_sihurField]; rfl
      change |(Y' t) 1| ≤ B * ‖Y t‖
      rw [heq]
      have hγ₁ := hp.hγ₁; have hk₂ := hp.k₂_pos.le
      calc |p.γ₁ * Y t 0 - p.k₂ * Y t 1|
        _ ≤ |p.γ₁ * Y t 0| + |p.k₂ * Y t 1| := abs_sub _ _
        _ = p.γ₁ * |Y t 0| + p.k₂ * |Y t 1| := by
            rw [abs_mul, abs_of_nonneg hγ₁, abs_mul, abs_of_nonneg hk₂]
        _ ≤ p.γ₁ * ‖Y t‖ + p.k₂ * ‖Y t‖ := by have := hc 0; have := hc 1; gcongr
        _ ≤ B * ‖Y t‖ := by
            have h0 : 0 ≤ (2 * p.β * (1 + p.q + p.m) + p.k₁ + p.k₃ + p.γ₂ + p.τ) * ‖Y t‖ := by
              have := hp.hβ; have := hp.hq; have := hp.hm; have := hp.k₁_pos.le
              have := hp.k₃_pos.le; have := hp.hγ₂; have := hp.hτ; positivity
            dsimp only [B]; linarith
    · have heq : (Y' t) 2 = p.γ₂ * Y t 0 + p.τ * Y t 1 - p.k₃ * Y t 2 := by
        change icu (sihurField p (P t)) = _
        rw [icu_sihurField]; rfl
      change |(Y' t) 2| ≤ B * ‖Y t‖
      rw [heq]
      have hγ₂ := hp.hγ₂; have hτ := hp.hτ; have hk₃ := hp.k₃_pos.le
      calc |p.γ₂ * Y t 0 + p.τ * Y t 1 - p.k₃ * Y t 2|
        _ ≤ |p.γ₂ * Y t 0 + p.τ * Y t 1| + |p.k₃ * Y t 2| := abs_sub _ _
        _ ≤ |p.γ₂ * Y t 0| + |p.τ * Y t 1| + |p.k₃ * Y t 2| := by gcongr; exact abs_add_le _ _
        _ = p.γ₂ * |Y t 0| + p.τ * |Y t 1| + p.k₃ * |Y t 2| := by
            rw [abs_mul, abs_of_nonneg hγ₂, abs_mul, abs_of_nonneg hτ, abs_mul, abs_of_nonneg hk₃]
        _ ≤ p.γ₂ * ‖Y t‖ + p.τ * ‖Y t‖ + p.k₃ * ‖Y t‖ := by
            have := hc 0; have := hc 1; have := hc 2; gcongr
        _ ≤ B * ‖Y t‖ := by
            have h0 : 0 ≤ (2 * p.β * (1 + p.q + p.m) + p.k₁ + p.γ₁ + p.k₂) * ‖Y t‖ := by
              have := hp.hβ; have := hp.hq; have := hp.hm; have := hp.k₁_pos.le
              have := hp.hγ₁; have := hp.k₂_pos.le; positivity
            dsimp only [B]; linarith
  have hY_zero : ∀ t ∈ Icc 0 δ, Y t = 0 := fun t ht ↦ by
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (t₀ := 0) ⟨le_rfl, hδ_pos.le⟩
      hY_cont hY_deriv hY0 hY_bound t ht
    rw [gronwallBound_ε0_δ0] at hgr
    exact norm_le_zero_iff.mp hgr
  have hIHU_zero : ∀ t ∈ Icc 0 δ,
      infected (P t) = 0 ∧ hospitalized (P t) = 0 ∧ icu (P t) = 0 := fun t ht ↦ by
    have ht0 := hY_zero t ht
    refine ⟨?_, ?_, ?_⟩
    · change Y t 0 = 0; rw [ht0]; rfl
    · change Y t 1 = 0; rw [ht0]; rfl
    · change Y t 2 = 0; rw [ht0]; rfl
  have hR_zero : ∀ t ∈ Icc 0 δ, recovered (P t) = 0 := by
    have hR0 : ‖recovered (P 0)‖ ≤ 0 := by simp [hP0_zero]
    have hR_deriv : ∀ t ∈ Ioo 0 δ,
      HasDerivAt (fun s ↦ recovered (P s)) (-p.μ * recovered (P t)) t :=
      fun t ht ↦ by
        obtain ⟨hI, hH, hU⟩ := hIHU_zero t (Ioo_subset_Icc_self ht)
        have hd := hasDerivAt_coord (hsol t ht.1.le) 4
        refine hd.congr_deriv ?_
        change recovered (sihurField p (P t)) = -p.μ * recovered (P t)
        rw [recovered_sihurField, hI, hH, hU]
        ring
    have hR_bound : ∀ t ∈ Ioo 0 δ, ‖-p.μ * recovered (P t)‖ ≤ p.μ * ‖recovered (P t)‖ + 0 :=
      fun t _ ↦ by
        rw [add_zero, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp.hμ, Real.norm_eq_abs]
    intro t ht
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (t₀ := 0) ⟨le_rfl, hδ_pos.le⟩
      (continuousOn_coord hP_cont 4) hR_deriv hR0 hR_bound t ht
    rw [gronwallBound_ε0_δ0] at hgr
    exact norm_le_zero_iff.mp hgr
  refine ⟨fun t ht ↦ (mul_pos (by positivity) ht.1).trans_le (hloc t ht).2.1, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩
  · obtain ⟨hI, hH, hU⟩ := hIHU_zero t ht
    have hR := hR_zero t ht
    have hS : 0 ≤ susceptible (P t) := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp [hP0_zero]
      · exact (mul_nonneg (by positivity) ht_pos.le).trans (hloc t ⟨ht_pos, ht.2⟩).1
    intro i
    fin_cases i
    · exact hS
    · exact hI.ge
    · exact hH.ge
    · exact hU.ge
    · exact hR.ge
  · obtain ⟨hI, hH, hU⟩ := hIHU_zero t ht
    exact ⟨hI, hH, hU, hR_zero t ht⟩

/-- **Global non-negativity and strict total-population positivity**
(Lemma `\label{lem100}`, Part 1): under `p.IsBiological`, every integer-order SIHUR solution `P`
starting in `ODE.nonnegOrthant (Fin 5)` satisfies `totalPop (P t) > 0` for all `t > 0` and
`P t ∈ ODE.nonnegOrthant (Fin 5)` for all `t ≥ 0`. -/
theorem totalPop_pos_and_mem_nonnegOrthant {p : SIHURParams} (hp : p.IsBiological)
    {P : ℝ → SIHURState} (hsol : IsSIHURSolution p P)
    (hP0 : P 0 ∈ ODE.nonnegOrthant (Fin 5)) :
    (∀ t > (0 : ℝ), 0 < totalPop (P t)) ∧ ∀ t ≥ (0 : ℝ), P t ∈ ODE.nonnegOrthant (Fin 5) := by
  by_cases hN0 : 0 < totalPop (P 0)
  · have hpos := totalPop_pos_and_mem_nonnegOrthant_of_pos hp hsol hP0 hN0
    exact ⟨fun t ht ↦ (hpos t ht.le).1, fun t ht ↦ (hpos t ht).2⟩
  · have hN0_eq : totalPop (P 0) = 0 := le_antisymm (not_lt.mp hN0) (totalPop_nonneg hP0)
    obtain ⟨δ, hδ_pos, hloc_pos, hloc_orth, _⟩ :=
      vanishing_infected_on_Icc_of_zero hp hsol hP0 hN0_eq
    let t₀ : ℝ := δ / 2
    have ht₀_pos : 0 < t₀ := half_pos hδ_pos
    have ht₀_le : t₀ ≤ δ := half_le_self hδ_pos.le
    have ht₀_Npos : 0 < totalPop (P t₀) := hloc_pos t₀ ⟨ht₀_pos, ht₀_le⟩
    have ht₀_orth : P t₀ ∈ ODE.nonnegOrthant (Fin 5) := hloc_orth t₀ ⟨ht₀_pos.le, ht₀_le⟩
    let Q : ℝ → SIHURState := fun s ↦ P (t₀ + s)
    have hQ_sol : IsSIHURSolution p Q := fun s hs ↦ by
      have hds : HasDerivAt (fun r : ℝ ↦ t₀ + r) 1 s := by
        simpa using (hasDerivAt_id s).const_add t₀
      have hc := (hsol (t₀ + s) (by linarith)).scomp s hds
      rw [one_smul] at hc
      exact hc
    have hQ0_orth : Q 0 ∈ ODE.nonnegOrthant (Fin 5) := by simpa [Q] using ht₀_orth
    have hQ0_Npos : 0 < totalPop (Q 0) := by simpa [Q] using ht₀_Npos
    have hQ_pos := totalPop_pos_and_mem_nonnegOrthant_of_pos hp hQ_sol hQ0_orth hQ0_Npos
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rcases le_or_gt t δ with htδ | htδ
      · exact hloc_pos t ⟨ht, htδ⟩
      · have hs : 0 ≤ t - t₀ := by linarith
        simpa [Q, add_sub_cancel] using (hQ_pos (t - t₀) hs).1
    · rcases le_or_gt t δ with htδ | htδ
      · exact hloc_orth t ⟨ht, htδ⟩
      · have hs : 0 ≤ t - t₀ := by linarith
        simpa [Q, add_sub_cancel] using (hQ_pos (t - t₀) hs).2

end Positivity

end Papers.arxiv_2208_07717
