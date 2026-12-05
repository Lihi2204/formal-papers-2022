module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott W McCue, Bronwyn H Bradshaw-Hajek,
   Matthew J Simpson, "Exact time-dependent solutions of a Fisher-KPP-like equation obtained
   with nonclassical symmetry analysis", arXiv:2202.08915 (v1),
   https://arxiv.org/abs/2202.08915. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
public import PaperLib.Analysis.SpecialFunctions.ModifiedStruve
public import Papers.arxiv_2202_08915.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.IntermediateValue

/-!
# Initial Mass Matching and Bessel–Struve Algebraic Equation (`arxiv-2202.08915`)

Exact evaluation of the initial spatial mass `∫₀^L u(x, 0) dx` of `exactSolution` on
`[0, exactDomainLength β]`, equivalence with the Bessel–Struve matching condition
`1 / β + 1 = I₀(ln((β + u₀) / β)) + L₀(ln((β + u₀) / β))`, global existence and uniqueness of a
positive mass-matching peak height `u₀ > 0` for every `β > 0` (together with `u₀ > 1`), and
disproof of the published typo in `\eqref{eq:initialmasssolution}` containing `J₀` instead
of `I₀`.

## Main declarations

* `Papers.arxiv_2202_08915.besselI_zero_eq_intervalIntegral_cosh`,
  `Papers.arxiv_2202_08915.besselI_zero_add_modStruveL_zero_eq_intervalIntegral`: half-period
  cosine-hyperbolic and cosine-exponential integral representations of `I₀(a)` and
  `I₀(a) + L₀(a)`.
* `Papers.arxiv_2202_08915.integral_exactSolution_zero`,
  `Papers.arxiv_2202_08915.initialMass_eq_length_iff`: exact formula for
  `∫ x in 0..(exactDomainLength β), exactSolution β u₀ x 0` and equivalence of matching the
  constant-one initial mass `L(β)` with `1 / β + 1 = I₀(ln((β + u₀)/β)) + L₀(ln((β + u₀)/β))`.
* `Papers.arxiv_2202_08915.existsUnique_initialPeak_mass_eq`,
  `Papers.arxiv_2202_08915.one_lt_of_initialMass_eq_length`: existence and uniqueness of the
  positive peak height `u₀ > 0` for every `β > 0`, and lower bound `1 < u₀`.
* `Papers.arxiv_2202_08915.one_lt_besselI_zero_of_pos`,
  `Papers.arxiv_2202_08915.besselJ_zero_add_modStruveL_zero_lt_of_mass_eq`,
  `Papers.arxiv_2202_08915.besselJ_zero_add_modStruveL_zero_ne_of_mass_eq`,
  `Papers.arxiv_2202_08915.counterexample_eq_initialmasssolution_beta_one`: proof that every
  mass-matching `(β, u₀)` with `β > 0`, `u₀ > 0` violates the printed `J₀` equation
  `\eqref{eq:initialmasssolution}`, with explicit witness at `β = 1`.

## Source correspondence

* `McCue__arXiv2020.tex` (`arXiv:2202.08915v1`, Section 2.4
  , lines 173–181, `\eqref{eq:initialmasssolution}`, and Figure 1(d)–(f)).

## Formalization Notes

Equation `\eqref{eq:initialmasssolution}` prints `J_0` (Bessel function of the first kind) instead
of `I_0` (modified Bessel function of the first kind). Since `J_0(a) ≤ 1 < I_0(a)` for every
`a > 0`, `J_0(a) + L_0(a) < 1 / β + 1` holds for every mass-matching `u₀ > 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_08915

open Filter MeasureTheory Set
open scoped Topology

/-! ### Half-period cosine-exponential integral bridge -/

/-- Half-period cosine-hyperbolic integral representation of `Real.besselI 0`:
`I₀(a) = (2 / π) * ∫ θ in 0..(π / 2), cosh(a * cos θ)`. -/
theorem besselI_zero_eq_intervalIntegral_cosh (a : ℝ) :
    Real.besselI 0 a =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cosh (a * Real.cos θ) := by
  rw [Real.besselI_zero_eq_integral_cosh]
  have hcont : Continuous fun θ : ℝ ↦ Real.cosh (a * Real.cos θ) :=
    Real.continuous_cosh.comp (continuous_const.mul Real.continuous_cos)
  have hsplit :
      (∫ θ in (0 : ℝ)..Real.pi, Real.cosh (a * Real.cos θ)) =
        (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cosh (a * Real.cos θ)) +
          ∫ θ in (Real.pi / 2)..Real.pi, Real.cosh (a * Real.cos θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (Real.pi / 2))
      (hcont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
  have hswap :
      (∫ θ in (Real.pi / 2)..Real.pi, Real.cosh (a * Real.cos θ)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cosh (a * Real.cos θ) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ Real.cosh (a * Real.cos θ)) Real.pi (a := (0 : ℝ)) (b := Real.pi / 2)
    have hpi1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    have hpi2 : Real.pi - 0 = Real.pi := sub_zero Real.pi
    rw [hpi1, hpi2] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp [Real.cos_pi_sub, Real.cosh_neg]
  rw [hsplit, hswap]
  ring

/-- Half-period cosine-exponential integral representation of `I₀(a) + L₀(a)`:
`I₀(a) + L₀(a) = (2 / π) * ∫ θ in 0..(π / 2), exp(a * cos θ)`. -/
theorem besselI_zero_add_modStruveL_zero_eq_intervalIntegral (a : ℝ) :
    Real.besselI 0 a + Real.modStruveL 0 a =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (a * Real.cos θ) := by
  rw [besselI_zero_eq_intervalIntegral_cosh, Real.modStruveL_zero_eq_intervalIntegral]
  have h1 : IntervalIntegrable (fun θ : ℝ ↦ Real.cosh (a * Real.cos θ))
      volume 0 (Real.pi / 2) :=
    (Real.continuous_cosh.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ : ℝ ↦ Real.sinh (a * Real.cos θ))
      volume 0 (Real.pi / 2) :=
    (Real.continuous_sinh.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
  rw [← mul_add, ← intervalIntegral.integral_add h1 h2]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ Real.cosh_add_sinh (a * Real.cos θ)

/-! ### Exact initial mass and algebraic matching condition -/

/-- The constant-one initial condition `u ≡ 1` on `[0, L(β)]` has total mass `L(β)`. -/
theorem integral_const_one_eq_exactDomainLength (β : ℝ) :
    ∫ _ in (0 : ℝ)..(exactDomainLength β), (1 : ℝ) = exactDomainLength β := by
  simp

/-- Exact initial mass of `exactSolution β u₀ · 0` on `[0, exactDomainLength β]` for `β > -1`:
`∫₀^{L(β)} u(x, 0) dx = L(β) * β * (I₀(ln(1 + u₀ / β)) + L₀(ln(1 + u₀ / β)) - 1)`. -/
theorem integral_exactSolution_zero {β : ℝ} (hβ : -1 < β) (u₀ : ℝ) :
    ∫ x in (0 : ℝ)..(exactDomainLength β), exactSolution β u₀ x 0 =
      exactDomainLength β * β *
        (Real.besselI 0 (Real.log (1 + u₀ / β)) +
          Real.modStruveL 0 (Real.log (1 + u₀ / β)) - 1) := by
  simp_rw [exactSolution_apply, mul_zero, Real.exp_zero, mul_one]
  rw [intervalIntegral.integral_const_mul]
  set a : ℝ := Real.log (1 + u₀ / β)
  set c : ℝ := Real.sqrt (1 + β)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hcont : Continuous fun x : ℝ ↦ Real.exp (a * Real.cos (c * x)) :=
    Real.continuous_exp.comp
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hsub :
      (∫ x in (0 : ℝ)..(exactDomainLength β), Real.exp (a * Real.cos (c * x))) =
        exactDomainLength β * (Real.besselI 0 a + Real.modStruveL 0 a) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ Real.exp (a * Real.cos θ)) hc_ne (a := (0 : ℝ)) (b := exactDomainLength β)
    have hsq_ne : Real.sqrt (1 + β) ≠ 0 := hc_pos.ne'
    have hbound : c * exactDomainLength β = Real.pi / 2 := by
      rw [exactDomainLength_apply]
      dsimp only [c]
      field_simp [hsq_ne]
    have hc_inv : c⁻¹ = exactDomainLength β * (2 / Real.pi) := by
      rw [exactDomainLength_apply]
      dsimp only [c]
      field_simp [hsq_ne]
    rw [hcomp, mul_zero, hbound, smul_eq_mul, hc_inv, mul_assoc,
      ← besselI_zero_add_modStruveL_zero_eq_intervalIntegral]
  rw [hsub]
  ring

/-- For `β > 0` and `u₀ > -β`, matching the initial mass of `exactSolution β u₀ · 0` to
`exactDomainLength β` is equivalent to
`1 / β + 1 = I₀(ln((β + u₀) / β)) + L₀(ln((β + u₀) / β))`. -/
theorem initialMass_eq_length_iff {β u₀ : ℝ} (hβ : 0 < β) (_hu₀ : -β < u₀) :
    ∫ x in (0 : ℝ)..(exactDomainLength β), exactSolution β u₀ x 0 = exactDomainLength β ↔
      1 / β + 1 =
        Real.besselI 0 (Real.log ((β + u₀) / β)) +
          Real.modStruveL 0 (Real.log ((β + u₀) / β)) := by
  rw [integral_exactSolution_zero (by linarith : -1 < β)]
  have hL : 0 < exactDomainLength β := exactDomainLength_pos (by linarith)
  have harg : 1 + u₀ / β = (β + u₀) / β := by
    field_simp [hβ.ne']
  rw [harg]
  set S : ℝ :=
    Real.besselI 0 (Real.log ((β + u₀) / β)) + Real.modStruveL 0 (Real.log ((β + u₀) / β))
  constructor
  · intro h
    have h1 : β * (S - 1) = 1 := mul_left_cancel₀ hL.ne' (by
      calc exactDomainLength β * (β * (S - 1)) = exactDomainLength β * β * (S - 1) := by ring
        _ = exactDomainLength β := h
        _ = exactDomainLength β * 1 := (mul_one _).symm)
    calc 1 / β + 1 = (β * (S - 1)) / β + 1 := by rw [h1]
      _ = S := by field_simp [hβ.ne']; ring
  · intro h
    have h1 : β * (S - 1) = 1 := by
      rw [← h]
      field_simp [hβ.ne']
      ring
    calc exactDomainLength β * β * (S - 1) = exactDomainLength β * (β * (S - 1)) := by ring
      _ = exactDomainLength β * 1 := by rw [h1]
      _ = exactDomainLength β := mul_one _

/-! ### Analytic properties of `I₀ + L₀` and unique mass-matching `u₀` -/

/-- Value at zero: `I₀(0) + L₀(0) = 1`. -/
theorem besselI_zero_add_modStruveL_zero_at_zero :
    Real.besselI 0 0 + Real.modStruveL 0 0 = 1 := by
  simp [Real.besselI_zero, Real.modStruveL_zero_zero]

/-- Continuity of `a ↦ I₀(a) + L₀(a)` on `ℝ`. -/
theorem continuous_besselI_zero_add_modStruveL_zero :
    Continuous fun a : ℝ ↦ Real.besselI 0 a + Real.modStruveL 0 a := by
  have hI : Continuous fun a : ℝ ↦ Real.besselI 0 a := by
    simpa using Real.continuous_besselI_natCast 0
  exact hI.add Real.contDiff_modStruveL_zero.continuous

/-- Strict monotonicity of `a ↦ I₀(a) + L₀(a)` on `ℝ` (and hence on `[0, ∞)`). -/
theorem strictMono_besselI_zero_add_modStruveL_zero :
    StrictMono fun a : ℝ ↦ Real.besselI 0 a + Real.modStruveL 0 a := by
  intro a₁ a₂ hlt
  simp only [besselI_zero_add_modStruveL_zero_eq_intervalIntegral]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hcont :
      ∀ a : ℝ, ContinuousOn (fun θ : ℝ ↦ Real.exp (a * Real.cos θ)) (Icc 0 (Real.pi / 2)) :=
    fun a ↦ (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).continuousOn
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.pi_div_two_pos (hcont a₁) (hcont a₂) ?_ ?_
  · intro θ hθ
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlt.le hcos)
  · refine ⟨0, left_mem_Icc.mpr Real.pi_div_two_pos.le, ?_⟩
    simpa using Real.exp_lt_exp.mpr hlt

/-- Quantitative exponential lower bound `(2 / 3) * exp(a / 2) ≤ I₀(a) + L₀(a)` for `a ≥ 0`. -/
theorem two_thirds_exp_half_le_besselI_zero_add_modStruveL_zero {a : ℝ} (ha : 0 ≤ a) :
    (2 / 3 : ℝ) * Real.exp (a / 2) ≤ Real.besselI 0 a + Real.modStruveL 0 a := by
  rw [besselI_zero_add_modStruveL_zero_eq_intervalIntegral]
  have hcont : Continuous fun θ : ℝ ↦ Real.exp (a * Real.cos θ) :=
    Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)
  have hsplit :
      (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (a * Real.cos θ)) =
        (∫ θ in (0 : ℝ)..(Real.pi / 3), Real.exp (a * Real.cos θ)) +
          ∫ θ in (Real.pi / 3)..(Real.pi / 2), Real.exp (a * Real.cos θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (Real.pi / 3))
      (hcont.intervalIntegrable (Real.pi / 3) (Real.pi / 2))).symm
  have htail : 0 ≤ ∫ θ in (Real.pi / 3)..(Real.pi / 2), Real.exp (a * Real.cos θ) :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦ (Real.exp_pos _).le
  have hmain :
      (Real.pi / 3) * Real.exp (a / 2) ≤
        ∫ θ in (0 : ℝ)..(Real.pi / 3), Real.exp (a * Real.cos θ) := by
    have hconst : (Real.pi / 3) * Real.exp (a / 2) =
        ∫ _ in (0 : ℝ)..(Real.pi / 3), Real.exp (a / 2) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by positivity)
      intervalIntegrable_const (hcont.intervalIntegrable _ _) fun θ hθ ↦ ?_
    have hcos : (1 / 2 : ℝ) ≤ Real.cos θ := by
      have hanti := Real.strictAntiOn_cos.antitoneOn
        ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ.2
      simpa [Real.cos_pi_div_three] using hanti
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hcomb : (Real.pi / 3) * Real.exp (a / 2) ≤
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (a * Real.cos θ) := by
    linarith
  calc (2 / 3 : ℝ) * Real.exp (a / 2)
      = (2 / Real.pi) * ((Real.pi / 3) * Real.exp (a / 2)) := by
          field_simp [Real.pi_ne_zero]
    _ ≤ (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (a * Real.cos θ) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)

/-- `I₀(a) + L₀(a) → ∞` as `a → ∞`. -/
theorem tendsto_besselI_zero_add_modStruveL_zero_atTop :
    Tendsto (fun a : ℝ ↦ Real.besselI 0 a + Real.modStruveL 0 a) atTop atTop := by
  have hdiv : Tendsto (fun a : ℝ ↦ a / 2) atTop atTop :=
    Filter.Tendsto.atTop_div_const two_pos tendsto_id
  have hexp : Tendsto (fun a : ℝ ↦ (2 / 3 : ℝ) * Real.exp (a / 2)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (Real.tendsto_exp_atTop.comp hdiv)
  refine tendsto_atTop_mono' atTop ?_ hexp
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
  exact two_thirds_exp_half_le_besselI_zero_add_modStruveL_zero ha

/-- For every `β > 0`, there exists a unique initial peak height `u₀ > 0` such that the exact
solution `exactSolution β u₀ · 0` has initial mass equal to `exactDomainLength β`. -/
theorem existsUnique_initialPeak_mass_eq {β : ℝ} (hβ : 0 < β) :
    ∃! u₀ : ℝ, 0 < u₀ ∧
      ∫ x in (0 : ℝ)..(exactDomainLength β), exactSolution β u₀ x 0 = exactDomainLength β := by
  let Φ : ℝ → ℝ := fun a ↦ Real.besselI 0 a + Real.modStruveL 0 a
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((tendsto_atTop.mp tendsto_besselI_zero_add_modStruveL_zero_atTop) (1 / β + 1))
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hΦ0 : Φ 0 ≤ 1 / β + 1 := by
    simp only [Φ, besselI_zero_add_modStruveL_zero_at_zero]
    have : 0 < 1 / β := one_div_pos.mpr hβ
    linarith
  have hΦM : 1 / β + 1 ≤ Φ M := hM₀ M (le_max_left M₀ 0)
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc hM_nonneg
    continuous_besselI_zero_add_modStruveL_zero.continuousOn ⟨hΦ0, hΦM⟩
  have ha_pos : 0 < a := by
    rcases eq_or_lt_of_le ha_mem.1 with h0 | hlt
    · exfalso
      have h1 : Real.besselI 0 0 + Real.modStruveL 0 0 = 1 / β + 1 := by
        simpa [Φ, h0] using ha_eq
      rw [besselI_zero_add_modStruveL_zero_at_zero] at h1
      have : 0 < 1 / β := one_div_pos.mpr hβ
      linarith
    · exact hlt
  let u₀ : ℝ := β * (Real.exp a - 1)
  have hu₀_pos : 0 < u₀ := mul_pos hβ (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha_pos))
  have hu₀_log : Real.log ((β + u₀) / β) = a := by
    have hdiv : (β + u₀) / β = Real.exp a := by
      dsimp [u₀]
      field_simp [hβ.ne']
      ring
    rw [hdiv, Real.log_exp]
  have hu₀_mass :
      ∫ x in (0 : ℝ)..(exactDomainLength β), exactSolution β u₀ x 0 = exactDomainLength β := by
    rw [initialMass_eq_length_iff hβ (by linarith), hu₀_log]
    exact ha_eq.symm
  refine ⟨u₀, ⟨hu₀_pos, hu₀_mass⟩, ?_⟩
  rintro v ⟨hv_pos, hv_mass⟩
  have hv_eq : Φ (Real.log ((β + v) / β)) = 1 / β + 1 :=
    ((initialMass_eq_length_iff hβ (by linarith)).mp hv_mass).symm
  have hlog_eq : Real.log ((β + v) / β) = a :=
    strictMono_besselI_zero_add_modStruveL_zero.injective (hv_eq.trans ha_eq.symm)
  have hdiv_v : (β + v) / β = Real.exp a := by
    have hv_div_pos : 0 < (β + v) / β := div_pos (by linarith) hβ
    rw [← hlog_eq, Real.exp_log hv_div_pos]
  have hdiv_u₀ : (β + u₀) / β = Real.exp a := by
    rw [← hu₀_log, Real.exp_log (div_pos (by linarith) hβ)]
  have hfrac : (β + v) / β = (β + u₀) / β := hdiv_v.trans hdiv_u₀.symm
  have hmul : β + v = β + u₀ := by
    calc β + v = ((β + v) / β) * β := by field_simp [hβ.ne']
      _ = ((β + u₀) / β) * β := by rw [hfrac]
      _ = β + u₀ := by field_simp [hβ.ne']
  linarith

/-- Every positive mass-matching peak height `u₀ > 0` satisfies `1 < u₀`, because
`x ↦ exactSolution β u₀ x 0` is `< u₀` on `(0, L(β)]` and equals `0 < 1` at `x = L(β)`. -/
theorem one_lt_of_initialMass_eq_length {β u₀ : ℝ} (hβ : 0 < β) (hu₀ : 0 < u₀)
    (hmass : ∫ x in (0 : ℝ)..(exactDomainLength β), exactSolution β u₀ x 0 =
      exactDomainLength β) :
    1 < u₀ := by
  by_contra hle
  push Not at hle
  have hL : 0 < exactDomainLength β := exactDomainLength_pos (by linarith)
  have ha : 0 < Real.log (1 + u₀ / β) := Real.log_pos (by linarith [div_pos hu₀ hβ])
  have hcont : Continuous fun x : ℝ ↦ exactSolution β u₀ x 0 := by
    simp_rw [exactSolution_def]
    fun_prop
  have hle_on : ∀ x ∈ Ioc 0 (exactDomainLength β), exactSolution β u₀ x 0 ≤ 1 := by
    intro x hx
    rw [exactSolution_apply, mul_zero, Real.exp_zero, mul_one]
    have hcos_le : Real.cos (Real.sqrt (1 + β) * x) ≤ 1 := Real.cos_le_one _
    have hexp_le :
        Real.exp (Real.log (1 + u₀ / β) * Real.cos (Real.sqrt (1 + β) * x)) ≤
          1 + u₀ / β := by
      calc Real.exp (Real.log (1 + u₀ / β) * Real.cos (Real.sqrt (1 + β) * x))
          ≤ Real.exp (Real.log (1 + u₀ / β) * 1) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcos_le ha.le)
        _ = 1 + u₀ / β := by
            rw [mul_one, Real.exp_log (by linarith [div_pos hu₀ hβ])]
    have hu_le :
        β * (Real.exp (Real.log (1 + u₀ / β) * Real.cos (Real.sqrt (1 + β) * x)) - 1) ≤
          u₀ := by
      calc β * (Real.exp (Real.log (1 + u₀ / β) * Real.cos (Real.sqrt (1 + β) * x)) - 1)
          ≤ β * (1 + u₀ / β - 1) := mul_le_mul_of_nonneg_left (sub_le_sub_right hexp_le 1) hβ.le
        _ = u₀ := by field_simp [hβ.ne']; ring
    linarith
  have hlt_end : exactSolution β u₀ (exactDomainLength β) 0 < 1 := by
    rw [exactSolution_apply, exactDomainLength_apply, mul_zero, Real.exp_zero, mul_one]
    have hc_ne : Real.sqrt (1 + β) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have harg : Real.sqrt (1 + β) * (Real.pi / (2 * Real.sqrt (1 + β))) = Real.pi / 2 := by
      field_simp [hc_ne]
    rw [harg, Real.cos_pi_div_two, mul_zero, Real.exp_zero, sub_self, mul_zero]
    exact zero_lt_one
  have hint_lt :
      (∫ x in (0 : ℝ)..(exactDomainLength β), exactSolution β u₀ x 0) <
        ∫ _ in (0 : ℝ)..(exactDomainLength β), (1 : ℝ) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
      hcont.continuousOn continuousOn_const hle_on
      ⟨exactDomainLength β, right_mem_Icc.mpr hL.le, hlt_end⟩
  rw [hmass, integral_const_one_eq_exactDomainLength] at hint_lt
  exact lt_irrefl _ hint_lt

/-! ### Disproof of `\eqref{eq:initialmasssolution}` (printed `J₀` typo) -/

/-- Strict lower bound `1 < I₀(a)` for every `a > 0`. -/
theorem one_lt_besselI_zero_of_pos {a : ℝ} (ha : 0 < a) : 1 < Real.besselI 0 a := by
  have hsum := Real.hasSum_besselI_natCast 0 a
  simp only [Nat.cast_zero, add_zero] at hsum
  have hnonneg :
      ∀ j : ℕ, 0 ≤ (a / 2) ^ (2 * j) / ((j.factorial : ℝ) * (j.factorial : ℝ)) :=
    fun j ↦ by positivity
  have hle := hsum.summable.sum_le_tsum (Finset.range 2) (fun j _ ↦ hnonneg j)
  rw [hsum.tsum_eq] at hle
  have hsum2 :
      (∑ j ∈ Finset.range 2,
          (a / 2) ^ (2 * j) / ((j.factorial : ℝ) * (j.factorial : ℝ))) =
        1 + (a / 2) ^ 2 := by
    norm_num [Finset.sum_range_succ]
  have hsq : 0 < (a / 2) ^ 2 := sq_pos_of_pos (half_pos ha)
  linarith

/-- For every `β > 0` and `u₀ > 0` with initial mass equal to `exactDomainLength β`, the printed
left/right-hand side of `\eqref{eq:initialmasssolution}` with `J₀` is strictly less than
`1 / β + 1`. -/
theorem besselJ_zero_add_modStruveL_zero_lt_of_mass_eq {β u₀ : ℝ} (hβ : 0 < β) (hu₀ : 0 < u₀)
    (hmass : ∫ x in (0 : ℝ)..(exactDomainLength β), exactSolution β u₀ x 0 =
      exactDomainLength β) :
    Real.besselJ 0 (Real.log ((β + u₀) / β)) +
        Real.modStruveL 0 (Real.log ((β + u₀) / β)) <
      1 / β + 1 := by
  have heq := (initialMass_eq_length_iff hβ (by linarith)).mp hmass
  have harg : 1 < (β + u₀) / β := by
    rw [one_lt_div hβ]
    linarith
  have ha : 0 < Real.log ((β + u₀) / β) := Real.log_pos harg
  have hJ : Real.besselJ 0 (Real.log ((β + u₀) / β)) ≤ 1 := by
    have h0 := Real.abs_besselJ_int_le_one 0 (Real.log ((β + u₀) / β))
    simp only [Int.cast_zero] at h0
    exact (le_abs_self _).trans h0
  have hI : 1 < Real.besselI 0 (Real.log ((β + u₀) / β)) := one_lt_besselI_zero_of_pos ha
  linarith

/-- For every `β > 0` and `u₀ > 0` matching the initial mass `exactDomainLength β`, the printed
`J₀` equation `\eqref{eq:initialmasssolution}` fails. -/
theorem besselJ_zero_add_modStruveL_zero_ne_of_mass_eq {β u₀ : ℝ} (hβ : 0 < β) (hu₀ : 0 < u₀)
    (hmass : ∫ x in (0 : ℝ)..(exactDomainLength β), exactSolution β u₀ x 0 =
      exactDomainLength β) :
    Real.besselJ 0 (Real.log ((β + u₀) / β)) +
        Real.modStruveL 0 (Real.log ((β + u₀) / β)) ≠
      1 / β + 1 :=
  (besselJ_zero_add_modStruveL_zero_lt_of_mass_eq hβ hu₀ hmass).ne

/-- Explicit counterexample at `β = 1` witnessing the failure of the printed `J₀` form of
`\eqref{eq:initialmasssolution}`. -/
theorem counterexample_eq_initialmasssolution_beta_one :
    ∃ u₀ > (0 : ℝ),
      ∫ x in (0 : ℝ)..(exactDomainLength 1), exactSolution 1 u₀ x 0 = exactDomainLength 1 ∧
        Real.besselJ 0 (Real.log ((1 + u₀) / 1)) +
            Real.modStruveL 0 (Real.log ((1 + u₀) / 1)) ≠
          1 / (1 : ℝ) + 1 := by
  obtain ⟨u₀, ⟨hu₀_pos, hmass⟩, _⟩ := existsUnique_initialPeak_mass_eq (β := 1) zero_lt_one
  exact ⟨u₀, hu₀_pos, hmass,
    besselJ_zero_add_modStruveL_zero_ne_of_mass_eq zero_lt_one hu₀_pos hmass⟩

end Papers.arxiv_2202_08915

end
