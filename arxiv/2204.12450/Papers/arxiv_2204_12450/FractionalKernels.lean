module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leila Gholizadeh Zivlaei and Angelo B.
   Mingarelli, "On the basic theory of some generalized and fractional derivatives",
   arXiv:2204.12450, https://arxiv.org/abs/2204.12450. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2204_12450.Basic

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Equivalence with Ordinary Derivatives and Classical Fractional Kernels

Transformation of `p`-derivatives to ordinary derivatives under Hypothesis `(H)` with
nonvanishing `p_h(t, 0)` (Proposition `\ref{th2.5}`), together with the six fractional and
generalized derivative kernels of Sections 1–4 of Zivlaei and Mingarelli,
*On the basic theory of some generalized and fractional derivatives* (`arXiv:2204.12450`).

## Main declarations

- **Transformation theorem (`\ref{th2.5}`, `\eqref{eq6x}`, `\eqref{eq5x}`)**:
  `HasHypHAt.hasDerivAt_of_hasPDerivAt`, `HasHypHAt.hasPDerivAt_iff_hasDerivAt`,
  `HasHypHAt.pDifferentiableAt_iff_differentiableAt`, `HasHypHAt.pDeriv_eq_mul_deriv`,
  `HasHypHAt.tendsto_inv_slope`, `HasHypHAt.deriv_ne_zero_of_tendsto_inv_slope`,
  `HasHypHAt.pDifferentiableAt_iff_of_tendsto_inv_slope`, and
  `HasHypHAt.pDeriv_eq_of_tendsto_inv_slope`.
- **Six fractional / generalized kernels**:
  `Papers.«arxiv-2204.12450».khalilKernel` (`\eqref{eq001}`),
  `Papers.«arxiv-2204.12450».katugampolaKernel` (`\eqref{eq002}`),
  `Papers.«arxiv-2204.12450».abuShadyKaabarKernel` (`\eqref{eq003}`),
  `Papers.«arxiv-2204.12450».guzmanKernel` (`\eqref{eq002x}`),
  `Papers.«arxiv-2204.12450».vivasCortezKernel` (`\eqref{eq002y}`), and
  `Papers.«arxiv-2204.12450».trigKernel` (`\eqref{eq009}`), with `@[simp]` `_apply` and `deriv`
  APIs.
- **Bridges to `PaperLib` fractional calculus & `α = 1` reductions**:
  `hasPDerivAt_khalilKernel_iff_hasConformableDerivAt`, `pDeriv_khalilKernel_eq_conformableDeriv`,
  `hasPDerivAt_katugampolaKernel_iff_hasKatugampolaDerivAt`,
  `pDeriv_katugampolaKernel_eq_katugampolaDeriv`,
  `hasPDerivAt_guzmanKernel_iff_hasNonConformableDerivAt`,
  `pDeriv_guzmanKernel_eq_nonConformableDeriv`,
  `hasPDerivAt_vivasCortezKernel_iff_hasKernelLocalDerivAt`,
  `pDeriv_vivasCortezKernel_eq_kernelLocalDeriv`, and `hasPDerivAt_*_one_iff`.
- **Instantiated theory (`\ref{th2}`, `\ref{th1}`, `\ref{cor01}`, `\ref{th2.6}`, `\ref{th2.7}`,
  `\ref{th3}`, Chain Rule)**: `hasHypHAt_*`, `pDifferentiableAt_*_iff_differentiableAt`,
  `pDifferentiableAt_khalilKernel_iff_katugampolaKernel`, `continuousAt_of_pDifferentiableAt_*`,
  `pDeriv_*_eq`, `pDeriv_khalilKernel_eq_katugampolaKernel`, `hasPDerivAt_*_{mul,div,comp}`, and
  `pDeriv_*_{add,mul,div,comp}` for all six kernels.

## Source correspondence

* `main.tex`: Sections 1–4 (`\eqref{eq001}`, `\eqref{eq002}`,
  `\eqref{eq003}`, `\eqref{eq002x}`, `\eqref{eq002y}`, `\eqref{eq009}`, `\ref{th1}`, `\ref{th2}`,
  `\ref{cor01}`, `\ref{th3}`, Chain Rule on line 280, `\ref{th2.5}`, `\eqref{eq6x}`,
  `\eqref{eq5x}`, `\ref{th2.6}`, `\ref{th2.7}`).
-/

@[expose] public section

namespace Papers.arxiv_2204_12450

open Filter Set
open scoped Topology

/-! ### 1. Transformation to Ordinary Derivatives -/

/-- Under Hypothesis `(H)` at `t` with `deriv (p t) 0 ≠ 0`, any `p`-derivative `L` of `f` at `t`
induces the ordinary derivative `L / deriv (p t) 0` of `f` at `t`. -/
theorem HasHypHAt.hasDerivAt_of_hasPDerivAt {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L t : ℝ}
    (hp : HasHypHAt p t) (hderiv : deriv (p t) 0 ≠ 0) (hf : HasPDerivAt p f L t) :
    HasDerivAt f (L / deriv (p t) 0) t := by
  obtain ⟨⟨δ, hδ, hdiff, hcont⟩, -⟩ := (hasHypHAt_iff p t).mp hp
  have hp_der : ∀ᶠ y in 𝓝 (0 : ℝ), HasDerivAt (p t) (deriv (p t) y) y :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun y hy ↦ (hdiff y hy).hasDerivAt
  have hp_cont : ContinuousAt (deriv (p t)) 0 := hcont.continuousAt (Metric.ball_mem_nhds 0 hδ)
  have hp_strict : HasStrictDerivAt (p t) (deriv (p t) 0) 0 :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt hp_der hp_cont
  let q : ℝ → ℝ := hp_strict.localInverse (p t) (deriv (p t) 0) 0 hderiv
  have hqt : q t = 0 := by
    have hq0 : q (p t 0) = 0 := (hp_strict.eventually_left_inverse hderiv).self_of_nhds
    rwa [hp.eq_self] at hq0
  have hq_deriv : HasDerivAt q (deriv (p t) 0)⁻¹ t := by
    have hinv := (hp_strict.to_localInverse hderiv).hasDerivAt
    rwa [hp.eq_self] at hinv
  have hq_tend_ne : Tendsto q (𝓝[≠] t) (𝓝[≠] (0 : ℝ)) := by
    simpa [hqt] using hq_deriv.tendsto_nhdsNE (inv_ne_zero hderiv)
  have hq_slope : Tendsto (fun s : ℝ ↦ (q s - q t) / (s - t)) (𝓝[≠] t)
      (𝓝 (deriv (p t) 0)⁻¹) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hq_deriv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _; simp [slope_def_field]
  have hcomp : Tendsto (fun s : ℝ ↦ ((f (p t (q s)) - f t) / q s) * ((q s - q t) / (s - t)))
      (𝓝[≠] t) (𝓝 (L * (deriv (p t) 0)⁻¹)) :=
    ((hasPDerivAt_iff p f L t).mp hf |>.comp hq_tend_ne).mul hq_slope
  have hpq : ∀ᶠ s in 𝓝[≠] t, p t (q s) = s := by
    have hright : ∀ᶠ s in 𝓝 t, p t (q s) = s := by
      simpa [hp.eq_self] using hp_strict.eventually_right_inverse hderiv
    exact hright.filter_mono nhdsWithin_le_nhds
  have hq_ne : ∀ᶠ s in 𝓝[≠] t, q s ≠ 0 := hq_tend_ne.eventually self_mem_nhdsWithin
  refine hasDerivAt_iff_tendsto_slope.mpr ?_
  rw [div_eq_mul_inv]
  refine hcomp.congr' ?_
  filter_upwards [hpq, hq_ne] with s hps hqs
  rw [slope_def_field, hps, hqt, sub_zero, div_mul_div_comm, mul_comm (f s - f t) (q s),
    mul_div_mul_left _ _ hqs]

/-- Under Hypothesis `(H)` at `t` with `deriv (p t) 0 ≠ 0`, `f` has `p`-derivative
`deriv (p t) 0 * f'` at `t` if and only if `f` has ordinary derivative `f'` at `t`. -/
theorem HasHypHAt.hasPDerivAt_iff_hasDerivAt {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {f' t : ℝ}
    (hp : HasHypHAt p t) (hderiv : deriv (p t) 0 ≠ 0) :
    HasPDerivAt p f (deriv (p t) 0 * f') t ↔ HasDerivAt f f' t := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hasPDerivAt_comp_hasDerivAt hp.eq_self hp.hasDerivAt hf⟩
  have hd := hp.hasDerivAt_of_hasPDerivAt hderiv hf
  rwa [mul_div_cancel_left₀ _ hderiv] at hd

/-- Under Hypothesis `(H)` at `t` with `deriv (p t) 0 ≠ 0`, `f` is `p`-differentiable at `t` if
and only if `f` is differentiable in the ordinary sense at `t`. -/
theorem HasHypHAt.pDifferentiableAt_iff_differentiableAt {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hp : HasHypHAt p t) (hderiv : deriv (p t) 0 ≠ 0) :
    PDifferentiableAt p f t ↔ DifferentiableAt ℝ f t := by
  rw [pDifferentiableAt_def]
  refine ⟨fun ⟨L, hL⟩ ↦ (hp.hasDerivAt_of_hasPDerivAt hderiv hL).differentiableAt, fun hf ↦ ?_⟩
  exact ⟨deriv (p t) 0 * deriv f t,
    (hp.hasPDerivAt_iff_hasDerivAt hderiv).mpr hf.hasDerivAt⟩

/-- Under Hypothesis `(H)` at `t` with `deriv (p t) 0 ≠ 0`, if `f` is `p`-differentiable at `t`,
then `pDeriv p f t = deriv (p t) 0 * deriv f t`. -/
theorem HasHypHAt.pDeriv_eq_mul_deriv {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hp : HasHypHAt p t) (hderiv : deriv (p t) 0 ≠ 0) (hf : PDifferentiableAt p f t) :
    pDeriv p f t = deriv (p t) 0 * deriv f t := by
  have hf_diff : DifferentiableAt ℝ f t :=
    (hp.pDifferentiableAt_iff_differentiableAt hderiv).mp hf
  exact hasPDerivAt_pDeriv_eq ((hp.hasPDerivAt_iff_hasDerivAt hderiv).mpr hf_diff.hasDerivAt)

/-- Under Hypothesis `(H)` at `t`, any solution branch `hSol` tending to `0` along `𝓝[>] 0` with
`p t (hSol ε) = t + ε` satisfies `ε / hSol ε → deriv (p t) 0` along `𝓝[>] 0`. -/
theorem HasHypHAt.tendsto_inv_slope {p : ℝ → ℝ → ℝ} {hSol : ℝ → ℝ} {t : ℝ}
    (hp : HasHypHAt p t) (hh_tend : Tendsto hSol (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hh_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p t (hSol ε) = t + ε) :
    Tendsto (fun ε : ℝ ↦ ε / hSol ε) (𝓝[>] (0 : ℝ)) (𝓝 (deriv (p t) 0)) := by
  have hh_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), hSol ε ≠ 0 := by
    filter_upwards [hh_eq, self_mem_nhdsWithin] with ε hε hpos hzero
    rw [hzero, hp.eq_self] at hε
    linarith [show (0 : ℝ) < ε from hpos]
  have hslope : Tendsto (fun h : ℝ ↦ (p t h - t) / h) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (p t) 0)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hp.hasDerivAt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _; simp [slope_def_field, hp.eq_self]
  have hcomp := hslope.comp (tendsto_nhdsWithin_iff.mpr ⟨hh_tend, hh_ne⟩)
  refine hcomp.congr' ?_
  filter_upwards [hh_eq] with ε hε
  dsimp only [Function.comp_apply]
  rw [hε, add_sub_cancel_left]

/-- Under Hypothesis `(H)` at `t`, if `hSol ε → 0` along `𝓝[>] 0` with `p t (hSol ε) = t + ε` and
`ε / hSol ε → L ≠ 0`, then `L = deriv (p t) 0` and `deriv (p t) 0 ≠ 0`. -/
theorem HasHypHAt.deriv_ne_zero_of_tendsto_inv_slope {p : ℝ → ℝ → ℝ} {hSol : ℝ → ℝ} {L t : ℝ}
    (hp : HasHypHAt p t) (hh_tend : Tendsto hSol (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hh_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p t (hSol ε) = t + ε) (hL : L ≠ 0)
    (hinv : Tendsto (fun ε : ℝ ↦ ε / hSol ε) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    L = deriv (p t) 0 ∧ deriv (p t) 0 ≠ 0 := by
  have hEq : L = deriv (p t) 0 :=
    tendsto_nhds_unique hinv (hp.tendsto_inv_slope hh_tend hh_eq)
  exact ⟨hEq, hEq ▸ hL⟩

/-- Inverse-slope form of the equivalence between `p`-differentiability and ordinary
differentiability under Hypothesis `(H)` at `t`. -/
theorem HasHypHAt.pDifferentiableAt_iff_of_tendsto_inv_slope {p : ℝ → ℝ → ℝ} {f hSol : ℝ → ℝ}
    {t : ℝ} (hp : HasHypHAt p t) (hh_tend : Tendsto hSol (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hh_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p t (hSol ε) = t + ε)
    (hinv : ∃ L ≠ 0, Tendsto (fun ε : ℝ ↦ ε / hSol ε) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    PDifferentiableAt p f t ↔ DifferentiableAt ℝ f t := by
  obtain ⟨L, hL, hLim⟩ := hinv
  exact hp.pDifferentiableAt_iff_differentiableAt
    (hp.deriv_ne_zero_of_tendsto_inv_slope hh_tend hh_eq hL hLim).2

/-- Inverse-slope form of the product formula `pDeriv p f t = deriv (p t) 0 * deriv f t` under
Hypothesis `(H)` at `t`. -/
theorem HasHypHAt.pDeriv_eq_of_tendsto_inv_slope {p : ℝ → ℝ → ℝ} {f hSol : ℝ → ℝ} {t : ℝ}
    (hp : HasHypHAt p t) (hh_tend : Tendsto hSol (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hh_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p t (hSol ε) = t + ε)
    (hinv : ∃ L ≠ 0, Tendsto (fun ε : ℝ ↦ ε / hSol ε) (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hf : PDifferentiableAt p f t) :
    pDeriv p f t = deriv (p t) 0 * deriv f t := by
  obtain ⟨L, hL, hLim⟩ := hinv
  exact hp.pDeriv_eq_mul_deriv
    (hp.deriv_ne_zero_of_tendsto_inv_slope hh_tend hh_eq hL hLim).2 hf

/-! ### 2. The Six Fractional and Generalized Kernels -/

private lemma hasDerivAt_of_add_mul {p : ℝ → ℝ → ℝ} {t c h : ℝ}
    (hp : ∀ h' : ℝ, p t h' = t + h' * c) : HasDerivAt (p t) c h := by
  rw [show p t = fun h' ↦ t + h' * c from funext hp]
  simpa using ((hasDerivAt_id h).mul_const c).const_add t

private lemma hasHypHAt_of_add_mul {p : ℝ → ℝ → ℝ} {t c : ℝ}
    (hp : ∀ h : ℝ, p t h = t + h * c) (hc : c ≠ 0) : HasHypHAt p t := by
  have hderiv : ∀ h : ℝ, HasDerivAt (p t) c h := fun _ ↦ hasDerivAt_of_add_mul hp
  refine hasHypHAt_of_c1_deriv_ne_zero (zero_lt_one' ℝ) (by simp [hp 0])
    (fun h _ ↦ (hderiv h).differentiableAt) ?_ (by simpa [(hderiv 0).deriv] using hc)
  have hd : deriv (p t) = fun _ ↦ c := funext fun h ↦ (hderiv h).deriv
  rw [hd]; exact continuousOn_const

private lemma ne_neg_natCast_of_pos {x : ℝ} (hx : 0 < x) : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m ↦
  ne_of_gt (lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg m)) hx)

private lemma cos_pos_of_mem_Icc_half_pi {b t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) b)
    (hb : b < Real.pi / 2) : 0 < Real.cos t :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], lt_of_le_of_lt ht.2 hb⟩

/-- Khalil conformable fractional kernel `p(t, h) = t + h * t ^ (1 - α)`. -/
noncomputable def khalilKernel (α t h : ℝ) : ℝ := t + h * t ^ (1 - α)

/-- Evaluation formula for `khalilKernel`. -/
@[simp]
theorem khalilKernel_apply (α t h : ℝ) : khalilKernel α t h = t + h * t ^ (1 - α) := rfl

/-- At every `h : ℝ`, `khalilKernel α t` has ordinary derivative `t ^ (1 - α)`. -/
theorem hasDerivAt_khalilKernel (α t h : ℝ) :
    HasDerivAt (khalilKernel α t) (t ^ (1 - α)) h :=
  hasDerivAt_of_add_mul (khalilKernel_apply α t)

/-- Partial derivative `p_h(t, 0)` of `khalilKernel α` equals `t ^ (1 - α)`. -/
theorem deriv_khalilKernel_zero (α t : ℝ) :
    deriv (khalilKernel α t) 0 = t ^ (1 - α) :=
  (hasDerivAt_khalilKernel α t 0).deriv

/-- For `0 < t`, `deriv (khalilKernel α t) 0 ≠ 0`. -/
theorem deriv_khalilKernel_zero_ne_zero (α : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (khalilKernel α t) 0 ≠ 0 := by
  rw [deriv_khalilKernel_zero]; exact (Real.rpow_pos_of_pos ht (1 - α)).ne'

/-- Katugampola fractional kernel `p(t, h) = t * exp (h * t ^ (-α))`. -/
noncomputable def katugampolaKernel (α t h : ℝ) : ℝ := t * Real.exp (h * t ^ (-α))

/-- Evaluation formula for `katugampolaKernel`. -/
@[simp]
theorem katugampolaKernel_apply (α t h : ℝ) :
    katugampolaKernel α t h = t * Real.exp (h * t ^ (-α)) := rfl

/-- At every `h : ℝ`, `katugampolaKernel α t` has ordinary derivative
`t * Real.exp (h * t ^ (-α)) * t ^ (-α)`. -/
theorem hasDerivAt_katugampolaKernel (α t h : ℝ) :
    HasDerivAt (katugampolaKernel α t) (t * Real.exp (h * t ^ (-α)) * t ^ (-α)) h := by
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (x * t ^ (-α)))
      (Real.exp (h * t ^ (-α)) * t ^ (-α)) h := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (h * t ^ (-α))).comp h
      ((hasDerivAt_id h).mul_const (t ^ (-α)))
  rw [show katugampolaKernel α t = fun x ↦ t * Real.exp (x * t ^ (-α)) from rfl]
  simpa [mul_assoc] using hexp.const_mul t

/-- For `0 < t`, partial derivative `p_h(t, 0)` of `katugampolaKernel α` equals `t ^ (1 - α)`. -/
theorem deriv_katugampolaKernel_zero (α : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (katugampolaKernel α t) 0 = t ^ (1 - α) := by
  rw [(hasDerivAt_katugampolaKernel α t 0).deriv]
  simp only [zero_mul, Real.exp_zero, mul_one]
  rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_one]

/-- For `0 < t`, `deriv (katugampolaKernel α t) 0 ≠ 0`. -/
theorem deriv_katugampolaKernel_zero_ne_zero (α : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (katugampolaKernel α t) 0 ≠ 0 := by
  rw [deriv_katugampolaKernel_zero α ht]; exact (Real.rpow_pos_of_pos ht (1 - α)).ne'

/-- Abu-Shady–Kaabar generalized fractional kernel
`p(t, h) = t + (Γ(β) / Γ(β - α + 1)) * h * t ^ (1 - α)`. -/
noncomputable def abuShadyKaabarKernel (α β t h : ℝ) : ℝ :=
  t + (Real.Gamma β / Real.Gamma (β - α + 1)) * h * t ^ (1 - α)

/-- Evaluation formula for `abuShadyKaabarKernel`. -/
@[simp]
theorem abuShadyKaabarKernel_apply (α β t h : ℝ) :
    abuShadyKaabarKernel α β t h =
      t + (Real.Gamma β / Real.Gamma (β - α + 1)) * h * t ^ (1 - α) := rfl

/-- At every `h : ℝ`, `abuShadyKaabarKernel α β t` has ordinary derivative
`(Real.Gamma β / Real.Gamma (β - α + 1)) * t ^ (1 - α)`. -/
theorem hasDerivAt_abuShadyKaabarKernel (α β t h : ℝ) :
    HasDerivAt (abuShadyKaabarKernel α β t)
      ((Real.Gamma β / Real.Gamma (β - α + 1)) * t ^ (1 - α)) h :=
  hasDerivAt_of_add_mul fun h' ↦ by simp [abuShadyKaabarKernel]; ring

/-- Partial derivative `p_h(t, 0)` of `abuShadyKaabarKernel α β` equals
`(Real.Gamma β / Real.Gamma (β - α + 1)) * t ^ (1 - α)`. -/
theorem deriv_abuShadyKaabarKernel_zero (α β t : ℝ) :
    deriv (abuShadyKaabarKernel α β t) 0 =
      (Real.Gamma β / Real.Gamma (β - α + 1)) * t ^ (1 - α) :=
  (hasDerivAt_abuShadyKaabarKernel α β t 0).deriv

/-- For `0 < t` and non-pole Gamma parameters `β, β - α + 1 ∉ -ℕ`,
`deriv (abuShadyKaabarKernel α β t) 0 ≠ 0`. -/
theorem deriv_abuShadyKaabarKernel_zero_ne_zero {α β t : ℝ} (ht : 0 < t)
    (hβ : ∀ m : ℕ, β ≠ -(m : ℝ)) (hβα : ∀ m : ℕ, β - α + 1 ≠ -(m : ℝ)) :
    deriv (abuShadyKaabarKernel α β t) 0 ≠ 0 := by
  rw [deriv_abuShadyKaabarKernel_zero]
  exact mul_ne_zero (div_ne_zero (Real.Gamma_ne_zero hβ) (Real.Gamma_ne_zero hβα))
    (Real.rpow_pos_of_pos ht (1 - α)).ne'

/-- Specialization of `deriv_abuShadyKaabarKernel_zero_ne_zero` to `0 < t`, `α ≤ 1`, and
`0 < β` (in particular `0 < α < 1` and `0 < β`). -/
theorem deriv_abuShadyKaabarKernel_zero_ne_zero_of_pos {α β t : ℝ} (ht : 0 < t)
    (hα : α ≤ 1) (hβ : 0 < β) :
    deriv (abuShadyKaabarKernel α β t) 0 ≠ 0 :=
  deriv_abuShadyKaabarKernel_zero_ne_zero ht (ne_neg_natCast_of_pos hβ)
    (ne_neg_natCast_of_pos (by linarith))

/-- Guzmán N-derivative kernel `p(t, h) = t + h * exp (t ^ (-α))`. -/
noncomputable def guzmanKernel (α t h : ℝ) : ℝ := t + h * Real.exp (t ^ (-α))

/-- Evaluation formula for `guzmanKernel`. -/
@[simp]
theorem guzmanKernel_apply (α t h : ℝ) :
    guzmanKernel α t h = t + h * Real.exp (t ^ (-α)) := rfl

/-- At every `h : ℝ`, `guzmanKernel α t` has ordinary derivative `Real.exp (t ^ (-α))`. -/
theorem hasDerivAt_guzmanKernel (α t h : ℝ) :
    HasDerivAt (guzmanKernel α t) (Real.exp (t ^ (-α))) h :=
  hasDerivAt_of_add_mul (guzmanKernel_apply α t)

/-- Partial derivative `p_h(t, 0)` of `guzmanKernel α` equals `Real.exp (t ^ (-α))`. -/
theorem deriv_guzmanKernel_zero (α t : ℝ) :
    deriv (guzmanKernel α t) 0 = Real.exp (t ^ (-α)) :=
  (hasDerivAt_guzmanKernel α t 0).deriv

/-- For every `α, t : ℝ` (in particular `0 < t`), `deriv (guzmanKernel α t) 0 ≠ 0`. -/
theorem deriv_guzmanKernel_zero_ne_zero (α t : ℝ) :
    deriv (guzmanKernel α t) 0 ≠ 0 := by
  rw [deriv_guzmanKernel_zero]; exact (Real.exp_pos _).ne'

/-- Vivas-Cortez generalized N-derivative kernel `p(t, h) = t + h * F t α`. -/
def vivasCortezKernel (F : ℝ → ℝ → ℝ) (α t h : ℝ) : ℝ := t + h * F t α

/-- Evaluation formula for `vivasCortezKernel`. -/
@[simp]
theorem vivasCortezKernel_apply (F : ℝ → ℝ → ℝ) (α t h : ℝ) :
    vivasCortezKernel F α t h = t + h * F t α := rfl

/-- At every `h : ℝ`, `vivasCortezKernel F α t` has ordinary derivative `F t α`. -/
theorem hasDerivAt_vivasCortezKernel (F : ℝ → ℝ → ℝ) (α t h : ℝ) :
    HasDerivAt (vivasCortezKernel F α t) (F t α) h :=
  hasDerivAt_of_add_mul (vivasCortezKernel_apply F α t)

/-- Partial derivative `p_h(t, 0)` of `vivasCortezKernel F α` equals `F t α`. -/
theorem deriv_vivasCortezKernel_zero (F : ℝ → ℝ → ℝ) (α t : ℝ) :
    deriv (vivasCortezKernel F α t) 0 = F t α :=
  (hasDerivAt_vivasCortezKernel F α t 0).deriv

/-- Assuming `F t α ≠ 0`, `deriv (vivasCortezKernel F α t) 0 ≠ 0`. -/
theorem deriv_vivasCortezKernel_zero_ne_zero {F : ℝ → ℝ → ℝ} {α t : ℝ} (hF : F t α ≠ 0) :
    deriv (vivasCortezKernel F α t) 0 ≠ 0 := by
  rwa [deriv_vivasCortezKernel_zero]

/-- Trigonometric generalized kernel `p(t, h) = t + sin h * (cos t) ^ (1 - α)`. -/
noncomputable def trigKernel (α t h : ℝ) : ℝ := t + Real.sin h * (Real.cos t) ^ (1 - α)

/-- Evaluation formula for `trigKernel`. -/
@[simp]
theorem trigKernel_apply (α t h : ℝ) :
    trigKernel α t h = t + Real.sin h * (Real.cos t) ^ (1 - α) := rfl

/-- At every `h : ℝ`, `trigKernel α t` has ordinary derivative `cos h * (cos t) ^ (1 - α)`. -/
theorem hasDerivAt_trigKernel (α t h : ℝ) :
    HasDerivAt (trigKernel α t) (Real.cos h * (Real.cos t) ^ (1 - α)) h := by
  rw [show trigKernel α t = fun x ↦ t + Real.sin x * (Real.cos t) ^ (1 - α) from rfl]
  exact ((Real.hasDerivAt_sin h).mul_const ((Real.cos t) ^ (1 - α))).const_add t

/-- Partial derivative `p_h(t, 0)` of `trigKernel α` equals `(Real.cos t) ^ (1 - α)`. -/
theorem deriv_trigKernel_zero (α t : ℝ) :
    deriv (trigKernel α t) 0 = (Real.cos t) ^ (1 - α) := by
  simpa using (hasDerivAt_trigKernel α t 0).deriv

/-- For `0 < Real.cos t`, `deriv (trigKernel α t) 0 ≠ 0`. -/
theorem deriv_trigKernel_zero_ne_zero (α : ℝ) {t : ℝ} (hcos : 0 < Real.cos t) :
    deriv (trigKernel α t) 0 ≠ 0 := by
  rw [deriv_trigKernel_zero]; exact (Real.rpow_pos_of_pos hcos (1 - α)).ne'

/-- Specialization of `deriv_trigKernel_zero_ne_zero` to `t ∈ Set.Icc 0 b` with
`b < Real.pi / 2`. -/
theorem deriv_trigKernel_zero_ne_zero_of_mem_Icc (α : ℝ) {b t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) b) (hb : b < Real.pi / 2) :
    deriv (trigKernel α t) 0 ≠ 0 :=
  deriv_trigKernel_zero_ne_zero α (cos_pos_of_mem_Icc_half_pi ht hb)

/-! ### 3. Hypothesis `(H)` for All Six Kernels -/

/-- `khalilKernel α` satisfies Hypothesis `(H)` at every `t > 0`. -/
theorem hasHypHAt_khalilKernel (α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasHypHAt (khalilKernel α) t :=
  hasHypHAt_of_add_mul (khalilKernel_apply α t) (Real.rpow_pos_of_pos ht (1 - α)).ne'

/-- `katugampolaKernel α` satisfies Hypothesis `(H)` at every `t > 0`. -/
theorem hasHypHAt_katugampolaKernel (α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasHypHAt (katugampolaKernel α) t := by
  refine hasHypHAt_of_c1_deriv_ne_zero (zero_lt_one' ℝ) (by simp [katugampolaKernel])
    (fun h _ ↦ (hasDerivAt_katugampolaKernel α t h).differentiableAt) ?_
    (deriv_katugampolaKernel_zero_ne_zero α ht)
  have hd : deriv (katugampolaKernel α t) =
      fun h ↦ t * Real.exp (h * t ^ (-α)) * t ^ (-α) :=
    funext fun h ↦ (hasDerivAt_katugampolaKernel α t h).deriv
  rw [hd]
  exact Continuous.continuousOn (by fun_prop)

/-- `abuShadyKaabarKernel α β` satisfies Hypothesis `(H)` at `t > 0` for non-pole Gamma parameters
`β, β - α + 1 ∉ -ℕ`. -/
theorem hasHypHAt_abuShadyKaabarKernel (α β : ℝ) {t : ℝ} (ht : 0 < t)
    (hβ : ∀ m : ℕ, β ≠ -(m : ℝ)) (hβα : ∀ m : ℕ, β - α + 1 ≠ -(m : ℝ)) :
    HasHypHAt (abuShadyKaabarKernel α β) t :=
  hasHypHAt_of_add_mul (fun h ↦ by simp [abuShadyKaabarKernel]; ring)
    (mul_ne_zero (div_ne_zero (Real.Gamma_ne_zero hβ) (Real.Gamma_ne_zero hβα))
      (Real.rpow_pos_of_pos ht (1 - α)).ne')

/-- Specialization of `hasHypHAt_abuShadyKaabarKernel` to `0 < t`, `α ≤ 1`, and `0 < β`
(in particular `0 < α < 1` and `0 < β`). -/
theorem hasHypHAt_abuShadyKaabarKernel_of_pos {α β t : ℝ} (ht : 0 < t)
    (hα : α ≤ 1) (hβ : 0 < β) :
    HasHypHAt (abuShadyKaabarKernel α β) t :=
  hasHypHAt_abuShadyKaabarKernel α β ht (ne_neg_natCast_of_pos hβ)
    (ne_neg_natCast_of_pos (by linarith))

/-- `guzmanKernel α` satisfies Hypothesis `(H)` at every `t : ℝ` (in particular `0 < t`). -/
theorem hasHypHAt_guzmanKernel (α t : ℝ) :
    HasHypHAt (guzmanKernel α) t :=
  hasHypHAt_of_add_mul (guzmanKernel_apply α t) (Real.exp_pos _).ne'

/-- `vivasCortezKernel F α` satisfies Hypothesis `(H)` at `t` whenever `F t α ≠ 0`. -/
theorem hasHypHAt_vivasCortezKernel (F : ℝ → ℝ → ℝ) (α t : ℝ) (hF : F t α ≠ 0) :
    HasHypHAt (vivasCortezKernel F α) t :=
  hasHypHAt_of_add_mul (vivasCortezKernel_apply F α t) hF

/-- `trigKernel α` satisfies Hypothesis `(H)` at `t` whenever `0 < Real.cos t`. -/
theorem hasHypHAt_trigKernel (α : ℝ) {t : ℝ} (hcos : 0 < Real.cos t) :
    HasHypHAt (trigKernel α) t := by
  refine hasHypHAt_of_c1_deriv_ne_zero (zero_lt_one' ℝ) (by simp [trigKernel])
    (fun h _ ↦ (hasDerivAt_trigKernel α t h).differentiableAt) ?_
    (deriv_trigKernel_zero_ne_zero α hcos)
  have hd : deriv (trigKernel α t) = fun h ↦ Real.cos h * (Real.cos t) ^ (1 - α) :=
    funext fun h ↦ (hasDerivAt_trigKernel α t h).deriv
  rw [hd]
  exact Continuous.continuousOn (by fun_prop)

/-- Specialization of `hasHypHAt_trigKernel` to `t ∈ Set.Icc 0 b` with `b < Real.pi / 2`. -/
theorem hasHypHAt_trigKernel_of_mem_Icc (α : ℝ) {b t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) b)
    (hb : b < Real.pi / 2) : HasHypHAt (trigKernel α) t :=
  hasHypHAt_trigKernel α (cos_pos_of_mem_Icc_half_pi ht hb)

/-! ### 4. Equivalence with Ordinary Differentiability and Continuity -/

/-- For `0 < t`, `khalilKernel α`-differentiability at `t` is equivalent to ordinary
differentiability at `t`. -/
theorem pDifferentiableAt_khalilKernel_iff_differentiableAt (α : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) : PDifferentiableAt (khalilKernel α) f t ↔ DifferentiableAt ℝ f t :=
  (hasHypHAt_khalilKernel α ht).pDifferentiableAt_iff_differentiableAt
    (deriv_khalilKernel_zero_ne_zero α ht)

/-- For `0 < t`, `katugampolaKernel α`-differentiability at `t` is equivalent to ordinary
differentiability at `t`. -/
theorem pDifferentiableAt_katugampolaKernel_iff_differentiableAt (α : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) : PDifferentiableAt (katugampolaKernel α) f t ↔ DifferentiableAt ℝ f t :=
  (hasHypHAt_katugampolaKernel α ht).pDifferentiableAt_iff_differentiableAt
    (deriv_katugampolaKernel_zero_ne_zero α ht)

/-- For `0 < t`, `khalilKernel α`-differentiability at `t` is equivalent to
`katugampolaKernel α`-differentiability at `t`. -/
theorem pDifferentiableAt_khalilKernel_iff_katugampolaKernel (α : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) :
    PDifferentiableAt (khalilKernel α) f t ↔ PDifferentiableAt (katugampolaKernel α) f t :=
  (pDifferentiableAt_khalilKernel_iff_differentiableAt α ht).trans
    (pDifferentiableAt_katugampolaKernel_iff_differentiableAt α ht).symm

/-- For `0 < t` and `β, β - α + 1 ∉ -ℕ`, `abuShadyKaabarKernel α β`-differentiability at `t` is
equivalent to ordinary differentiability at `t`. -/
theorem pDifferentiableAt_abuShadyKaabarKernel_iff_differentiableAt (α β : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hβ : ∀ m : ℕ, β ≠ -(m : ℝ)) (hβα : ∀ m : ℕ, β - α + 1 ≠ -(m : ℝ)) :
    PDifferentiableAt (abuShadyKaabarKernel α β) f t ↔ DifferentiableAt ℝ f t :=
  (hasHypHAt_abuShadyKaabarKernel α β ht hβ hβα).pDifferentiableAt_iff_differentiableAt
    (deriv_abuShadyKaabarKernel_zero_ne_zero ht hβ hβα)

/-- Specialization of `pDifferentiableAt_abuShadyKaabarKernel_iff_differentiableAt` to `0 < t`,
`α ≤ 1`, and `0 < β` (in particular `0 < α < 1` and `0 < β`). -/
theorem pDifferentiableAt_abuShadyKaabarKernel_iff_differentiableAt_of_pos {α β : ℝ}
    {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (hα : α ≤ 1) (hβ : 0 < β) :
    PDifferentiableAt (abuShadyKaabarKernel α β) f t ↔ DifferentiableAt ℝ f t :=
  (hasHypHAt_abuShadyKaabarKernel_of_pos ht hα hβ).pDifferentiableAt_iff_differentiableAt
    (deriv_abuShadyKaabarKernel_zero_ne_zero_of_pos ht hα hβ)

/-- For every `t : ℝ` (in particular `0 < t`), `guzmanKernel α`-differentiability at `t` is
equivalent to ordinary differentiability at `t`. -/
theorem pDifferentiableAt_guzmanKernel_iff_differentiableAt (α : ℝ) {f : ℝ → ℝ} {t : ℝ} :
    PDifferentiableAt (guzmanKernel α) f t ↔ DifferentiableAt ℝ f t :=
  (hasHypHAt_guzmanKernel α t).pDifferentiableAt_iff_differentiableAt
    (deriv_guzmanKernel_zero_ne_zero α t)

/-- Assuming `F t α ≠ 0`, `vivasCortezKernel F α`-differentiability at `t` is equivalent to
ordinary differentiability at `t`. -/
theorem pDifferentiableAt_vivasCortezKernel_iff_differentiableAt (F : ℝ → ℝ → ℝ) (α : ℝ)
    {f : ℝ → ℝ} {t : ℝ} (hF : F t α ≠ 0) :
    PDifferentiableAt (vivasCortezKernel F α) f t ↔ DifferentiableAt ℝ f t :=
  (hasHypHAt_vivasCortezKernel F α t hF).pDifferentiableAt_iff_differentiableAt
    (deriv_vivasCortezKernel_zero_ne_zero hF)

/-- Assuming `0 < Real.cos t`, `trigKernel α`-differentiability at `t` is equivalent to ordinary
differentiability at `t`. -/
theorem pDifferentiableAt_trigKernel_iff_differentiableAt (α : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (hcos : 0 < Real.cos t) : PDifferentiableAt (trigKernel α) f t ↔ DifferentiableAt ℝ f t :=
  (hasHypHAt_trigKernel α hcos).pDifferentiableAt_iff_differentiableAt
    (deriv_trigKernel_zero_ne_zero α hcos)

/-- Specialization of `pDifferentiableAt_trigKernel_iff_differentiableAt` to `t ∈ Set.Icc 0 b`
with `b < Real.pi / 2`. -/
theorem pDifferentiableAt_trigKernel_iff_differentiableAt_of_mem_Icc (α : ℝ) {f : ℝ → ℝ}
    {b t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) b) (hb : b < Real.pi / 2) :
    PDifferentiableAt (trigKernel α) f t ↔ DifferentiableAt ℝ f t :=
  pDifferentiableAt_trigKernel_iff_differentiableAt α (cos_pos_of_mem_Icc_half_pi ht hb)

/-- For `0 < t`, if `f` is `khalilKernel α`-differentiable at `t`, then `f` is continuous at
`t`. -/
theorem continuousAt_of_pDifferentiableAt_khalilKernel (α : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hf : PDifferentiableAt (khalilKernel α) f t) : ContinuousAt f t :=
  (hasHypHAt_khalilKernel α ht).continuousAt_of_pDifferentiableAt hf

/-- For `0 < t`, if `f` is `katugampolaKernel α`-differentiable at `t`, then `f` is continuous at
`t`. -/
theorem continuousAt_of_pDifferentiableAt_katugampolaKernel (α : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hf : PDifferentiableAt (katugampolaKernel α) f t) : ContinuousAt f t :=
  (hasHypHAt_katugampolaKernel α ht).continuousAt_of_pDifferentiableAt hf

/-- For `0 < t` and non-pole Gamma parameters `β, β - α + 1 ∉ -ℕ`, if `f` is
`abuShadyKaabarKernel α β`-differentiable at `t`, then `f` is continuous at `t`. -/
theorem continuousAt_of_pDifferentiableAt_abuShadyKaabarKernel (α β : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hβ : ∀ m : ℕ, β ≠ -(m : ℝ)) (hβα : ∀ m : ℕ, β - α + 1 ≠ -(m : ℝ))
    (hf : PDifferentiableAt (abuShadyKaabarKernel α β) f t) : ContinuousAt f t :=
  (hasHypHAt_abuShadyKaabarKernel α β ht hβ hβα).continuousAt_of_pDifferentiableAt hf

/-- Specialization of `continuousAt_of_pDifferentiableAt_abuShadyKaabarKernel` to `0 < t`,
`α ≤ 1`, and `0 < β` (in particular `0 < α < 1` and `0 < β`). -/
theorem continuousAt_of_pDifferentiableAt_abuShadyKaabarKernel_of_pos {α β : ℝ} {f : ℝ → ℝ}
    {t : ℝ} (ht : 0 < t) (hα : α ≤ 1) (hβ : 0 < β)
    (hf : PDifferentiableAt (abuShadyKaabarKernel α β) f t) : ContinuousAt f t :=
  (hasHypHAt_abuShadyKaabarKernel_of_pos ht hα hβ).continuousAt_of_pDifferentiableAt hf

/-- For every `t : ℝ` (in particular `0 < t`), if `f` is `guzmanKernel α`-differentiable at `t`,
then `f` is continuous at `t`. -/
theorem continuousAt_of_pDifferentiableAt_guzmanKernel (α : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (hf : PDifferentiableAt (guzmanKernel α) f t) : ContinuousAt f t :=
  (hasHypHAt_guzmanKernel α t).continuousAt_of_pDifferentiableAt hf

/-- Assuming `F t α ≠ 0`, if `f` is `vivasCortezKernel F α`-differentiable at `t`, then `f` is
continuous at `t`. -/
theorem continuousAt_of_pDifferentiableAt_vivasCortezKernel (F : ℝ → ℝ → ℝ) (α : ℝ) {f : ℝ → ℝ}
    {t : ℝ} (hF : F t α ≠ 0) (hf : PDifferentiableAt (vivasCortezKernel F α) f t) :
    ContinuousAt f t :=
  (hasHypHAt_vivasCortezKernel F α t hF).continuousAt_of_pDifferentiableAt hf

/-- Assuming `0 < Real.cos t`, if `f` is `trigKernel α`-differentiable at `t`, then `f` is
continuous at `t`. -/
theorem continuousAt_of_pDifferentiableAt_trigKernel (α : ℝ) {f : ℝ → ℝ} {t : ℝ}
    (hcos : 0 < Real.cos t) (hf : PDifferentiableAt (trigKernel α) f t) : ContinuousAt f t :=
  (hasHypHAt_trigKernel α hcos).continuousAt_of_pDifferentiableAt hf

/-- Specialization of `continuousAt_of_pDifferentiableAt_trigKernel` to `t ∈ Set.Icc 0 b` with
`b < Real.pi / 2`. -/
theorem continuousAt_of_pDifferentiableAt_trigKernel_of_mem_Icc (α : ℝ) {f : ℝ → ℝ} {b t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) b) (hb : b < Real.pi / 2)
    (hf : PDifferentiableAt (trigKernel α) f t) : ContinuousAt f t :=
  continuousAt_of_pDifferentiableAt_trigKernel α (cos_pos_of_mem_Icc_half_pi ht hb) hf

/-! ### 5. Explicit `pDeriv` Formulas -/

/-- For `0 < t`, if `f` is `khalilKernel α`-differentiable at `t`, then
`pDeriv (khalilKernel α) f t = t ^ (1 - α) * deriv f t`. -/
theorem pDeriv_khalilKernel_eq {α t : ℝ} {f : ℝ → ℝ} (ht : 0 < t)
    (hf : PDifferentiableAt (khalilKernel α) f t) :
    pDeriv (khalilKernel α) f t = t ^ (1 - α) * deriv f t := by
  rw [(hasHypHAt_khalilKernel α ht).pDeriv_eq_mul_deriv
    (deriv_khalilKernel_zero_ne_zero α ht) hf, deriv_khalilKernel_zero]

/-- For `0 < t`, if `f` is `katugampolaKernel α`-differentiable at `t`, then
`pDeriv (katugampolaKernel α) f t = t ^ (1 - α) * deriv f t`. -/
theorem pDeriv_katugampolaKernel_eq {α t : ℝ} {f : ℝ → ℝ} (ht : 0 < t)
    (hf : PDifferentiableAt (katugampolaKernel α) f t) :
    pDeriv (katugampolaKernel α) f t = t ^ (1 - α) * deriv f t := by
  rw [(hasHypHAt_katugampolaKernel α ht).pDeriv_eq_mul_deriv
    (deriv_katugampolaKernel_zero_ne_zero α ht) hf, deriv_katugampolaKernel_zero α ht]

/-- For `0 < t`, if `f` is `khalilKernel α`-differentiable at `t`, then its Khalil and
Katugampola `p`-derivatives at `t` coincide. -/
theorem pDeriv_khalilKernel_eq_katugampolaKernel {α t : ℝ} {f : ℝ → ℝ} (ht : 0 < t)
    (hf : PDifferentiableAt (khalilKernel α) f t) :
    pDeriv (khalilKernel α) f t = pDeriv (katugampolaKernel α) f t := by
  have hkat : PDifferentiableAt (katugampolaKernel α) f t :=
    (pDifferentiableAt_khalilKernel_iff_katugampolaKernel α ht).mp hf
  rw [pDeriv_khalilKernel_eq ht hf, pDeriv_katugampolaKernel_eq ht hkat]

/-- For `0 < t` and non-pole Gamma parameters `β, β - α + 1 ∉ -ℕ`, if `f` is
`abuShadyKaabarKernel α β`-differentiable at `t`, then `pDeriv (abuShadyKaabarKernel α β) f t`
equals `(Real.Gamma β / Real.Gamma (β - α + 1)) * t ^ (1 - α) * deriv f t`. -/
theorem pDeriv_abuShadyKaabarKernel_eq {α β t : ℝ} {f : ℝ → ℝ} (ht : 0 < t)
    (hβ : ∀ m : ℕ, β ≠ -(m : ℝ)) (hβα : ∀ m : ℕ, β - α + 1 ≠ -(m : ℝ))
    (hf : PDifferentiableAt (abuShadyKaabarKernel α β) f t) :
    pDeriv (abuShadyKaabarKernel α β) f t =
      (Real.Gamma β / Real.Gamma (β - α + 1)) * t ^ (1 - α) * deriv f t := by
  rw [(hasHypHAt_abuShadyKaabarKernel α β ht hβ hβα).pDeriv_eq_mul_deriv
    (deriv_abuShadyKaabarKernel_zero_ne_zero ht hβ hβα) hf,
    deriv_abuShadyKaabarKernel_zero]

/-- Specialization of `pDeriv_abuShadyKaabarKernel_eq` to `0 < t`, `α ≤ 1`, and `0 < β`
(in particular `0 < α < 1` and `0 < β`). -/
theorem pDeriv_abuShadyKaabarKernel_eq_of_pos {α β t : ℝ} {f : ℝ → ℝ} (ht : 0 < t)
    (hα : α ≤ 1) (hβ : 0 < β)
    (hf : PDifferentiableAt (abuShadyKaabarKernel α β) f t) :
    pDeriv (abuShadyKaabarKernel α β) f t =
      (Real.Gamma β / Real.Gamma (β - α + 1)) * t ^ (1 - α) * deriv f t :=
  pDeriv_abuShadyKaabarKernel_eq ht (ne_neg_natCast_of_pos hβ)
    (ne_neg_natCast_of_pos (by linarith)) hf

/-- For every `t : ℝ` (in particular `0 < t`), if `f` is `guzmanKernel α`-differentiable at `t`,
then `pDeriv (guzmanKernel α) f t = Real.exp (t ^ (-α)) * deriv f t`. -/
theorem pDeriv_guzmanKernel_eq {α t : ℝ} {f : ℝ → ℝ}
    (hf : PDifferentiableAt (guzmanKernel α) f t) :
    pDeriv (guzmanKernel α) f t = Real.exp (t ^ (-α)) * deriv f t := by
  rw [(hasHypHAt_guzmanKernel α t).pDeriv_eq_mul_deriv
    (deriv_guzmanKernel_zero_ne_zero α t) hf, deriv_guzmanKernel_zero]

/-- Assuming `F t α ≠ 0`, if `f` is `vivasCortezKernel F α`-differentiable at `t`, then
`pDeriv (vivasCortezKernel F α) f t = F t α * deriv f t`. -/
theorem pDeriv_vivasCortezKernel_eq {F : ℝ → ℝ → ℝ} {α t : ℝ} {f : ℝ → ℝ}
    (hF : F t α ≠ 0) (hf : PDifferentiableAt (vivasCortezKernel F α) f t) :
    pDeriv (vivasCortezKernel F α) f t = F t α * deriv f t := by
  rw [(hasHypHAt_vivasCortezKernel F α t hF).pDeriv_eq_mul_deriv
    (deriv_vivasCortezKernel_zero_ne_zero hF) hf, deriv_vivasCortezKernel_zero]

/-- Assuming `0 < Real.cos t`, if `f` is `trigKernel α`-differentiable at `t`, then
`pDeriv (trigKernel α) f t = (Real.cos t) ^ (1 - α) * deriv f t`. -/
theorem pDeriv_trigKernel_eq {α t : ℝ} {f : ℝ → ℝ} (hcos : 0 < Real.cos t)
    (hf : PDifferentiableAt (trigKernel α) f t) :
    pDeriv (trigKernel α) f t = (Real.cos t) ^ (1 - α) * deriv f t := by
  rw [(hasHypHAt_trigKernel α hcos).pDeriv_eq_mul_deriv
    (deriv_trigKernel_zero_ne_zero α hcos) hf, deriv_trigKernel_zero]

/-- Specialization of `pDeriv_trigKernel_eq` to `t ∈ Set.Icc 0 b` with `b < Real.pi / 2`. -/
theorem pDeriv_trigKernel_eq_of_mem_Icc {α b t : ℝ} {f : ℝ → ℝ} (ht : t ∈ Set.Icc (0 : ℝ) b)
    (hb : b < Real.pi / 2) (hf : PDifferentiableAt (trigKernel α) f t) :
    pDeriv (trigKernel α) f t = (Real.cos t) ^ (1 - α) * deriv f t :=
  pDeriv_trigKernel_eq (cos_pos_of_mem_Icc_half_pi ht hb) hf

/-! ### 6. Sum, Product, Quotient, and Chain Rules for the Six Kernels -/

/-- Sum rule for `khalilKernel α` at `t`. -/
theorem pDeriv_khalilKernel_add {α t : ℝ} {f g : ℝ → ℝ}
    (hf : PDifferentiableAt (khalilKernel α) f t)
    (hg : PDifferentiableAt (khalilKernel α) g t) :
    pDeriv (khalilKernel α) (fun x ↦ f x + g x) t =
      pDeriv (khalilKernel α) f t + pDeriv (khalilKernel α) g t :=
  pDeriv_add hf hg

/-- Product rule (`HasPDerivAt`) for `khalilKernel α` at `t > 0`. -/
theorem hasPDerivAt_khalilKernel_mul {α t : ℝ} {f g : ℝ → ℝ} {Lf Lg : ℝ} (ht : 0 < t)
    (hf : HasPDerivAt (khalilKernel α) f Lf t) (hg : HasPDerivAt (khalilKernel α) g Lg t) :
    HasPDerivAt (khalilKernel α) (fun x ↦ f x * g x) (f t * Lg + g t * Lf) t :=
  hasPDerivAt_mul hf hg (hasHypHAt_khalilKernel α ht)

/-- Product rule (`pDeriv`) for `khalilKernel α` at `t > 0`. -/
theorem pDeriv_khalilKernel_mul {α t : ℝ} {f g : ℝ → ℝ} (ht : 0 < t)
    (hf : PDifferentiableAt (khalilKernel α) f t)
    (hg : PDifferentiableAt (khalilKernel α) g t) :
    pDeriv (khalilKernel α) (fun x ↦ f x * g x) t =
      f t * pDeriv (khalilKernel α) g t + g t * pDeriv (khalilKernel α) f t :=
  pDeriv_mul hf hg (hasHypHAt_khalilKernel α ht)

/-- Quotient rule (`HasPDerivAt`) for `khalilKernel α` at `t > 0`. -/
theorem hasPDerivAt_khalilKernel_div {α t : ℝ} {f g : ℝ → ℝ} {Lf Lg : ℝ} (ht : 0 < t)
    (hf : HasPDerivAt (khalilKernel α) f Lf t) (hg : HasPDerivAt (khalilKernel α) g Lg t)
    (hg0 : g t ≠ 0) :
    HasPDerivAt (khalilKernel α) (fun x ↦ f x / g x) ((g t * Lf - f t * Lg) / g t ^ 2) t :=
  hasPDerivAt_div hf hg (hasHypHAt_khalilKernel α ht) hg0

/-- Quotient rule (`pDeriv`) for `khalilKernel α` at `t > 0`. -/
theorem pDeriv_khalilKernel_div {α t : ℝ} {f g : ℝ → ℝ} (ht : 0 < t)
    (hf : PDifferentiableAt (khalilKernel α) f t)
    (hg : PDifferentiableAt (khalilKernel α) g t) (hg0 : g t ≠ 0) :
    pDeriv (khalilKernel α) (fun x ↦ f x / g x) t =
      (g t * pDeriv (khalilKernel α) f t - f t * pDeriv (khalilKernel α) g t) / g t ^ 2 :=
  pDeriv_div hf hg (hasHypHAt_khalilKernel α ht) hg0

/-- Chain rule (`HasPDerivAt`) for `khalilKernel α` at `t > 0`. -/
theorem hasPDerivAt_khalilKernel_comp {α t : ℝ} {f g : ℝ → ℝ} {L g' : ℝ} (ht : 0 < t)
    (hf : HasPDerivAt (khalilKernel α) f L t) (hg : HasDerivAt g g' (f t)) :
    HasPDerivAt (khalilKernel α) (fun x ↦ g (f x)) (g' * L) t :=
  hasPDerivAt_comp hf hg (hasHypHAt_khalilKernel α ht)

/-- Chain rule (`pDeriv`) for `khalilKernel α` at `t > 0`. -/
theorem pDeriv_khalilKernel_comp {α t : ℝ} {f g : ℝ → ℝ} (ht : 0 < t)
    (hf : PDifferentiableAt (khalilKernel α) f t) (hg : DifferentiableAt ℝ g (f t)) :
    pDeriv (khalilKernel α) (fun x ↦ g (f x)) t = deriv g (f t) * pDeriv (khalilKernel α) f t :=
  pDeriv_comp hf hg (hasHypHAt_khalilKernel α ht)

/-- Sum rule for `katugampolaKernel α` at `t`. -/
theorem pDeriv_katugampolaKernel_add {α t : ℝ} {f g : ℝ → ℝ}
    (hf : PDifferentiableAt (katugampolaKernel α) f t)
    (hg : PDifferentiableAt (katugampolaKernel α) g t) :
    pDeriv (katugampolaKernel α) (fun x ↦ f x + g x) t =
      pDeriv (katugampolaKernel α) f t + pDeriv (katugampolaKernel α) g t :=
  pDeriv_add hf hg

/-- Product rule (`HasPDerivAt`) for `katugampolaKernel α` at `t > 0`. -/
theorem hasPDerivAt_katugampolaKernel_mul {α t : ℝ} {f g : ℝ → ℝ} {Lf Lg : ℝ} (ht : 0 < t)
    (hf : HasPDerivAt (katugampolaKernel α) f Lf t)
    (hg : HasPDerivAt (katugampolaKernel α) g Lg t) :
    HasPDerivAt (katugampolaKernel α) (fun x ↦ f x * g x) (f t * Lg + g t * Lf) t :=
  hasPDerivAt_mul hf hg (hasHypHAt_katugampolaKernel α ht)

/-- Product rule (`pDeriv`) for `katugampolaKernel α` at `t > 0`. -/
theorem pDeriv_katugampolaKernel_mul {α t : ℝ} {f g : ℝ → ℝ} (ht : 0 < t)
    (hf : PDifferentiableAt (katugampolaKernel α) f t)
    (hg : PDifferentiableAt (katugampolaKernel α) g t) :
    pDeriv (katugampolaKernel α) (fun x ↦ f x * g x) t =
      f t * pDeriv (katugampolaKernel α) g t + g t * pDeriv (katugampolaKernel α) f t :=
  pDeriv_mul hf hg (hasHypHAt_katugampolaKernel α ht)

/-- Quotient rule (`HasPDerivAt`) for `katugampolaKernel α` at `t > 0`. -/
theorem hasPDerivAt_katugampolaKernel_div {α t : ℝ} {f g : ℝ → ℝ} {Lf Lg : ℝ} (ht : 0 < t)
    (hf : HasPDerivAt (katugampolaKernel α) f Lf t)
    (hg : HasPDerivAt (katugampolaKernel α) g Lg t) (hg0 : g t ≠ 0) :
    HasPDerivAt (katugampolaKernel α) (fun x ↦ f x / g x) ((g t * Lf - f t * Lg) / g t ^ 2) t :=
  hasPDerivAt_div hf hg (hasHypHAt_katugampolaKernel α ht) hg0

/-- Quotient rule (`pDeriv`) for `katugampolaKernel α` at `t > 0`. -/
theorem pDeriv_katugampolaKernel_div {α t : ℝ} {f g : ℝ → ℝ} (ht : 0 < t)
    (hf : PDifferentiableAt (katugampolaKernel α) f t)
    (hg : PDifferentiableAt (katugampolaKernel α) g t) (hg0 : g t ≠ 0) :
    pDeriv (katugampolaKernel α) (fun x ↦ f x / g x) t =
      (g t * pDeriv (katugampolaKernel α) f t - f t * pDeriv (katugampolaKernel α) g t) / g t ^ 2 :=
  pDeriv_div hf hg (hasHypHAt_katugampolaKernel α ht) hg0

/-- Chain rule (`HasPDerivAt`) for `katugampolaKernel α` at `t > 0`. -/
theorem hasPDerivAt_katugampolaKernel_comp {α t : ℝ} {f g : ℝ → ℝ} {L g' : ℝ} (ht : 0 < t)
    (hf : HasPDerivAt (katugampolaKernel α) f L t) (hg : HasDerivAt g g' (f t)) :
    HasPDerivAt (katugampolaKernel α) (fun x ↦ g (f x)) (g' * L) t :=
  hasPDerivAt_comp hf hg (hasHypHAt_katugampolaKernel α ht)

/-- Chain rule (`pDeriv`) for `katugampolaKernel α` at `t > 0`. -/
theorem pDeriv_katugampolaKernel_comp {α t : ℝ} {f g : ℝ → ℝ} (ht : 0 < t)
    (hf : PDifferentiableAt (katugampolaKernel α) f t) (hg : DifferentiableAt ℝ g (f t)) :
    pDeriv (katugampolaKernel α) (fun x ↦ g (f x)) t =
      deriv g (f t) * pDeriv (katugampolaKernel α) f t :=
  pDeriv_comp hf hg (hasHypHAt_katugampolaKernel α ht)

/-- Sum rule for `abuShadyKaabarKernel α β` at `t`. -/
theorem pDeriv_abuShadyKaabarKernel_add {α β t : ℝ} {f g : ℝ → ℝ}
    (hf : PDifferentiableAt (abuShadyKaabarKernel α β) f t)
    (hg : PDifferentiableAt (abuShadyKaabarKernel α β) g t) :
    pDeriv (abuShadyKaabarKernel α β) (fun x ↦ f x + g x) t =
      pDeriv (abuShadyKaabarKernel α β) f t + pDeriv (abuShadyKaabarKernel α β) g t :=
  pDeriv_add hf hg

/-- Product rule (`HasPDerivAt`) for `abuShadyKaabarKernel α β` at `t > 0`. -/
theorem hasPDerivAt_abuShadyKaabarKernel_mul {α β t : ℝ} {f g : ℝ → ℝ} {Lf Lg : ℝ}
    (ht : 0 < t) (hβ : ∀ m : ℕ, β ≠ -(m : ℝ)) (hβα : ∀ m : ℕ, β - α + 1 ≠ -(m : ℝ))
    (hf : HasPDerivAt (abuShadyKaabarKernel α β) f Lf t)
    (hg : HasPDerivAt (abuShadyKaabarKernel α β) g Lg t) :
    HasPDerivAt (abuShadyKaabarKernel α β) (fun x ↦ f x * g x) (f t * Lg + g t * Lf) t :=
  hasPDerivAt_mul hf hg (hasHypHAt_abuShadyKaabarKernel α β ht hβ hβα)

/-- Product rule (`pDeriv`) for `abuShadyKaabarKernel α β` at `t > 0`. -/
theorem pDeriv_abuShadyKaabarKernel_mul {α β t : ℝ} {f g : ℝ → ℝ} (ht : 0 < t)
    (hβ : ∀ m : ℕ, β ≠ -(m : ℝ)) (hβα : ∀ m : ℕ, β - α + 1 ≠ -(m : ℝ))
    (hf : PDifferentiableAt (abuShadyKaabarKernel α β) f t)
    (hg : PDifferentiableAt (abuShadyKaabarKernel α β) g t) :
    pDeriv (abuShadyKaabarKernel α β) (fun x ↦ f x * g x) t =
      f t * pDeriv (abuShadyKaabarKernel α β) g t +
        g t * pDeriv (abuShadyKaabarKernel α β) f t :=
  pDeriv_mul hf hg (hasHypHAt_abuShadyKaabarKernel α β ht hβ hβα)

/-- Quotient rule (`HasPDerivAt`) for `abuShadyKaabarKernel α β` at `t > 0`. -/
theorem hasPDerivAt_abuShadyKaabarKernel_div {α β t : ℝ} {f g : ℝ → ℝ} {Lf Lg : ℝ}
    (ht : 0 < t) (hβ : ∀ m : ℕ, β ≠ -(m : ℝ)) (hβα : ∀ m : ℕ, β - α + 1 ≠ -(m : ℝ))
    (hf : HasPDerivAt (abuShadyKaabarKernel α β) f Lf t)
    (hg : HasPDerivAt (abuShadyKaabarKernel α β) g Lg t) (hg0 : g t ≠ 0) :
    HasPDerivAt (abuShadyKaabarKernel α β) (fun x ↦ f x / g x)
      ((g t * Lf - f t * Lg) / g t ^ 2) t :=
  hasPDerivAt_div hf hg (hasHypHAt_abuShadyKaabarKernel α β ht hβ hβα) hg0

/-- Quotient rule (`pDeriv`) for `abuShadyKaabarKernel α β` at `t > 0`. -/
theorem pDeriv_abuShadyKaabarKernel_div {α β t : ℝ} {f g : ℝ → ℝ} (ht : 0 < t)
    (hβ : ∀ m : ℕ, β ≠ -(m : ℝ)) (hβα : ∀ m : ℕ, β - α + 1 ≠ -(m : ℝ))
    (hf : PDifferentiableAt (abuShadyKaabarKernel α β) f t)
    (hg : PDifferentiableAt (abuShadyKaabarKernel α β) g t) (hg0 : g t ≠ 0) :
    pDeriv (abuShadyKaabarKernel α β) (fun x ↦ f x / g x) t =
      (g t * pDeriv (abuShadyKaabarKernel α β) f t -
        f t * pDeriv (abuShadyKaabarKernel α β) g t) / g t ^ 2 :=
  pDeriv_div hf hg (hasHypHAt_abuShadyKaabarKernel α β ht hβ hβα) hg0

/-- Chain rule (`HasPDerivAt`) for `abuShadyKaabarKernel α β` at `t > 0`. -/
theorem hasPDerivAt_abuShadyKaabarKernel_comp {α β t : ℝ} {f g : ℝ → ℝ} {L g' : ℝ}
    (ht : 0 < t) (hβ : ∀ m : ℕ, β ≠ -(m : ℝ)) (hβα : ∀ m : ℕ, β - α + 1 ≠ -(m : ℝ))
    (hf : HasPDerivAt (abuShadyKaabarKernel α β) f L t) (hg : HasDerivAt g g' (f t)) :
    HasPDerivAt (abuShadyKaabarKernel α β) (fun x ↦ g (f x)) (g' * L) t :=
  hasPDerivAt_comp hf hg (hasHypHAt_abuShadyKaabarKernel α β ht hβ hβα)

/-- Chain rule (`pDeriv`) for `abuShadyKaabarKernel α β` at `t > 0`. -/
theorem pDeriv_abuShadyKaabarKernel_comp {α β t : ℝ} {f g : ℝ → ℝ} (ht : 0 < t)
    (hβ : ∀ m : ℕ, β ≠ -(m : ℝ)) (hβα : ∀ m : ℕ, β - α + 1 ≠ -(m : ℝ))
    (hf : PDifferentiableAt (abuShadyKaabarKernel α β) f t) (hg : DifferentiableAt ℝ g (f t)) :
    pDeriv (abuShadyKaabarKernel α β) (fun x ↦ g (f x)) t =
      deriv g (f t) * pDeriv (abuShadyKaabarKernel α β) f t :=
  pDeriv_comp hf hg (hasHypHAt_abuShadyKaabarKernel α β ht hβ hβα)

/-- Sum rule for `guzmanKernel α` at `t`. -/
theorem pDeriv_guzmanKernel_add {α t : ℝ} {f g : ℝ → ℝ}
    (hf : PDifferentiableAt (guzmanKernel α) f t)
    (hg : PDifferentiableAt (guzmanKernel α) g t) :
    pDeriv (guzmanKernel α) (fun x ↦ f x + g x) t =
      pDeriv (guzmanKernel α) f t + pDeriv (guzmanKernel α) g t :=
  pDeriv_add hf hg

/-- Product rule (`HasPDerivAt`) for `guzmanKernel α` at `t`. -/
theorem hasPDerivAt_guzmanKernel_mul {α t : ℝ} {f g : ℝ → ℝ} {Lf Lg : ℝ}
    (hf : HasPDerivAt (guzmanKernel α) f Lf t) (hg : HasPDerivAt (guzmanKernel α) g Lg t) :
    HasPDerivAt (guzmanKernel α) (fun x ↦ f x * g x) (f t * Lg + g t * Lf) t :=
  hasPDerivAt_mul hf hg (hasHypHAt_guzmanKernel α t)

/-- Product rule (`pDeriv`) for `guzmanKernel α` at `t`. -/
theorem pDeriv_guzmanKernel_mul {α t : ℝ} {f g : ℝ → ℝ}
    (hf : PDifferentiableAt (guzmanKernel α) f t)
    (hg : PDifferentiableAt (guzmanKernel α) g t) :
    pDeriv (guzmanKernel α) (fun x ↦ f x * g x) t =
      f t * pDeriv (guzmanKernel α) g t + g t * pDeriv (guzmanKernel α) f t :=
  pDeriv_mul hf hg (hasHypHAt_guzmanKernel α t)

/-- Quotient rule (`HasPDerivAt`) for `guzmanKernel α` at `t`. -/
theorem hasPDerivAt_guzmanKernel_div {α t : ℝ} {f g : ℝ → ℝ} {Lf Lg : ℝ}
    (hf : HasPDerivAt (guzmanKernel α) f Lf t) (hg : HasPDerivAt (guzmanKernel α) g Lg t)
    (hg0 : g t ≠ 0) :
    HasPDerivAt (guzmanKernel α) (fun x ↦ f x / g x) ((g t * Lf - f t * Lg) / g t ^ 2) t :=
  hasPDerivAt_div hf hg (hasHypHAt_guzmanKernel α t) hg0

/-- Quotient rule (`pDeriv`) for `guzmanKernel α` at `t`. -/
theorem pDeriv_guzmanKernel_div {α t : ℝ} {f g : ℝ → ℝ}
    (hf : PDifferentiableAt (guzmanKernel α) f t)
    (hg : PDifferentiableAt (guzmanKernel α) g t) (hg0 : g t ≠ 0) :
    pDeriv (guzmanKernel α) (fun x ↦ f x / g x) t =
      (g t * pDeriv (guzmanKernel α) f t - f t * pDeriv (guzmanKernel α) g t) / g t ^ 2 :=
  pDeriv_div hf hg (hasHypHAt_guzmanKernel α t) hg0

/-- Chain rule (`HasPDerivAt`) for `guzmanKernel α` at `t`. -/
theorem hasPDerivAt_guzmanKernel_comp {α t : ℝ} {f g : ℝ → ℝ} {L g' : ℝ}
    (hf : HasPDerivAt (guzmanKernel α) f L t) (hg : HasDerivAt g g' (f t)) :
    HasPDerivAt (guzmanKernel α) (fun x ↦ g (f x)) (g' * L) t :=
  hasPDerivAt_comp hf hg (hasHypHAt_guzmanKernel α t)

/-- Chain rule (`pDeriv`) for `guzmanKernel α` at `t`. -/
theorem pDeriv_guzmanKernel_comp {α t : ℝ} {f g : ℝ → ℝ}
    (hf : PDifferentiableAt (guzmanKernel α) f t) (hg : DifferentiableAt ℝ g (f t)) :
    pDeriv (guzmanKernel α) (fun x ↦ g (f x)) t = deriv g (f t) * pDeriv (guzmanKernel α) f t :=
  pDeriv_comp hf hg (hasHypHAt_guzmanKernel α t)

/-- Sum rule for `vivasCortezKernel F α` at `t`. -/
theorem pDeriv_vivasCortezKernel_add {F : ℝ → ℝ → ℝ} {α t : ℝ} {f g : ℝ → ℝ}
    (hf : PDifferentiableAt (vivasCortezKernel F α) f t)
    (hg : PDifferentiableAt (vivasCortezKernel F α) g t) :
    pDeriv (vivasCortezKernel F α) (fun x ↦ f x + g x) t =
      pDeriv (vivasCortezKernel F α) f t + pDeriv (vivasCortezKernel F α) g t :=
  pDeriv_add hf hg

/-- Product rule (`HasPDerivAt`) for `vivasCortezKernel F α` at `t` when `F t α ≠ 0`. -/
theorem hasPDerivAt_vivasCortezKernel_mul {F : ℝ → ℝ → ℝ} {α t : ℝ} {f g : ℝ → ℝ} {Lf Lg : ℝ}
    (hF : F t α ≠ 0) (hf : HasPDerivAt (vivasCortezKernel F α) f Lf t)
    (hg : HasPDerivAt (vivasCortezKernel F α) g Lg t) :
    HasPDerivAt (vivasCortezKernel F α) (fun x ↦ f x * g x) (f t * Lg + g t * Lf) t :=
  hasPDerivAt_mul hf hg (hasHypHAt_vivasCortezKernel F α t hF)

/-- Product rule (`pDeriv`) for `vivasCortezKernel F α` at `t` when `F t α ≠ 0`. -/
theorem pDeriv_vivasCortezKernel_mul {F : ℝ → ℝ → ℝ} {α t : ℝ} {f g : ℝ → ℝ} (hF : F t α ≠ 0)
    (hf : PDifferentiableAt (vivasCortezKernel F α) f t)
    (hg : PDifferentiableAt (vivasCortezKernel F α) g t) :
    pDeriv (vivasCortezKernel F α) (fun x ↦ f x * g x) t =
      f t * pDeriv (vivasCortezKernel F α) g t + g t * pDeriv (vivasCortezKernel F α) f t :=
  pDeriv_mul hf hg (hasHypHAt_vivasCortezKernel F α t hF)

/-- Quotient rule (`HasPDerivAt`) for `vivasCortezKernel F α` at `t` when `F t α ≠ 0`. -/
theorem hasPDerivAt_vivasCortezKernel_div {F : ℝ → ℝ → ℝ} {α t : ℝ} {f g : ℝ → ℝ} {Lf Lg : ℝ}
    (hF : F t α ≠ 0) (hf : HasPDerivAt (vivasCortezKernel F α) f Lf t)
    (hg : HasPDerivAt (vivasCortezKernel F α) g Lg t) (hg0 : g t ≠ 0) :
    HasPDerivAt (vivasCortezKernel F α) (fun x ↦ f x / g x)
      ((g t * Lf - f t * Lg) / g t ^ 2) t :=
  hasPDerivAt_div hf hg (hasHypHAt_vivasCortezKernel F α t hF) hg0

/-- Quotient rule (`pDeriv`) for `vivasCortezKernel F α` at `t` when `F t α ≠ 0`. -/
theorem pDeriv_vivasCortezKernel_div {F : ℝ → ℝ → ℝ} {α t : ℝ} {f g : ℝ → ℝ} (hF : F t α ≠ 0)
    (hf : PDifferentiableAt (vivasCortezKernel F α) f t)
    (hg : PDifferentiableAt (vivasCortezKernel F α) g t) (hg0 : g t ≠ 0) :
    pDeriv (vivasCortezKernel F α) (fun x ↦ f x / g x) t =
      (g t * pDeriv (vivasCortezKernel F α) f t -
        f t * pDeriv (vivasCortezKernel F α) g t) / g t ^ 2 :=
  pDeriv_div hf hg (hasHypHAt_vivasCortezKernel F α t hF) hg0

/-- Chain rule (`HasPDerivAt`) for `vivasCortezKernel F α` at `t` when `F t α ≠ 0`. -/
theorem hasPDerivAt_vivasCortezKernel_comp {F : ℝ → ℝ → ℝ} {α t : ℝ} {f g : ℝ → ℝ} {L g' : ℝ}
    (hF : F t α ≠ 0) (hf : HasPDerivAt (vivasCortezKernel F α) f L t)
    (hg : HasDerivAt g g' (f t)) :
    HasPDerivAt (vivasCortezKernel F α) (fun x ↦ g (f x)) (g' * L) t :=
  hasPDerivAt_comp hf hg (hasHypHAt_vivasCortezKernel F α t hF)

/-- Chain rule (`pDeriv`) for `vivasCortezKernel F α` at `t` when `F t α ≠ 0`. -/
theorem pDeriv_vivasCortezKernel_comp {F : ℝ → ℝ → ℝ} {α t : ℝ} {f g : ℝ → ℝ} (hF : F t α ≠ 0)
    (hf : PDifferentiableAt (vivasCortezKernel F α) f t) (hg : DifferentiableAt ℝ g (f t)) :
    pDeriv (vivasCortezKernel F α) (fun x ↦ g (f x)) t =
      deriv g (f t) * pDeriv (vivasCortezKernel F α) f t :=
  pDeriv_comp hf hg (hasHypHAt_vivasCortezKernel F α t hF)

/-- Sum rule for `trigKernel α` at `t`. -/
theorem pDeriv_trigKernel_add {α t : ℝ} {f g : ℝ → ℝ}
    (hf : PDifferentiableAt (trigKernel α) f t)
    (hg : PDifferentiableAt (trigKernel α) g t) :
    pDeriv (trigKernel α) (fun x ↦ f x + g x) t =
      pDeriv (trigKernel α) f t + pDeriv (trigKernel α) g t :=
  pDeriv_add hf hg

/-- Product rule (`HasPDerivAt`) for `trigKernel α` at `t` when `0 < Real.cos t`. -/
theorem hasPDerivAt_trigKernel_mul {α t : ℝ} {f g : ℝ → ℝ} {Lf Lg : ℝ} (hcos : 0 < Real.cos t)
    (hf : HasPDerivAt (trigKernel α) f Lf t) (hg : HasPDerivAt (trigKernel α) g Lg t) :
    HasPDerivAt (trigKernel α) (fun x ↦ f x * g x) (f t * Lg + g t * Lf) t :=
  hasPDerivAt_mul hf hg (hasHypHAt_trigKernel α hcos)

/-- Product rule (`pDeriv`) for `trigKernel α` at `t` when `0 < Real.cos t`. -/
theorem pDeriv_trigKernel_mul {α t : ℝ} {f g : ℝ → ℝ} (hcos : 0 < Real.cos t)
    (hf : PDifferentiableAt (trigKernel α) f t)
    (hg : PDifferentiableAt (trigKernel α) g t) :
    pDeriv (trigKernel α) (fun x ↦ f x * g x) t =
      f t * pDeriv (trigKernel α) g t + g t * pDeriv (trigKernel α) f t :=
  pDeriv_mul hf hg (hasHypHAt_trigKernel α hcos)

/-- Quotient rule (`HasPDerivAt`) for `trigKernel α` at `t` when `0 < Real.cos t`. -/
theorem hasPDerivAt_trigKernel_div {α t : ℝ} {f g : ℝ → ℝ} {Lf Lg : ℝ} (hcos : 0 < Real.cos t)
    (hf : HasPDerivAt (trigKernel α) f Lf t) (hg : HasPDerivAt (trigKernel α) g Lg t)
    (hg0 : g t ≠ 0) :
    HasPDerivAt (trigKernel α) (fun x ↦ f x / g x) ((g t * Lf - f t * Lg) / g t ^ 2) t :=
  hasPDerivAt_div hf hg (hasHypHAt_trigKernel α hcos) hg0

/-- Quotient rule (`pDeriv`) for `trigKernel α` at `t` when `0 < Real.cos t`. -/
theorem pDeriv_trigKernel_div {α t : ℝ} {f g : ℝ → ℝ} (hcos : 0 < Real.cos t)
    (hf : PDifferentiableAt (trigKernel α) f t)
    (hg : PDifferentiableAt (trigKernel α) g t) (hg0 : g t ≠ 0) :
    pDeriv (trigKernel α) (fun x ↦ f x / g x) t =
      (g t * pDeriv (trigKernel α) f t - f t * pDeriv (trigKernel α) g t) / g t ^ 2 :=
  pDeriv_div hf hg (hasHypHAt_trigKernel α hcos) hg0

/-- Chain rule (`HasPDerivAt`) for `trigKernel α` at `t` when `0 < Real.cos t`. -/
theorem hasPDerivAt_trigKernel_comp {α t : ℝ} {f g : ℝ → ℝ} {L g' : ℝ} (hcos : 0 < Real.cos t)
    (hf : HasPDerivAt (trigKernel α) f L t) (hg : HasDerivAt g g' (f t)) :
    HasPDerivAt (trigKernel α) (fun x ↦ g (f x)) (g' * L) t :=
  hasPDerivAt_comp hf hg (hasHypHAt_trigKernel α hcos)

/-- Chain rule (`pDeriv`) for `trigKernel α` at `t` when `0 < Real.cos t`. -/
theorem pDeriv_trigKernel_comp {α t : ℝ} {f g : ℝ → ℝ} (hcos : 0 < Real.cos t)
    (hf : PDifferentiableAt (trigKernel α) f t) (hg : DifferentiableAt ℝ g (f t)) :
    pDeriv (trigKernel α) (fun x ↦ g (f x)) t = deriv g (f t) * pDeriv (trigKernel α) f t :=
  pDeriv_comp hf hg (hasHypHAt_trigKernel α hcos)

/-! ### 7. Bridges to `PaperLib.Analysis.FractionalCalculus` -/

/-- `khalilKernel α`-differentiability with derivative `L` coincides with
`HasConformableDerivAt α f L t`. -/
theorem hasPDerivAt_khalilKernel_iff_hasConformableDerivAt (α : ℝ) (f : ℝ → ℝ) (L t : ℝ) :
    HasPDerivAt (khalilKernel α) f L t ↔ HasConformableDerivAt α f L t := by
  rw [hasPDerivAt_iff, hasConformableDerivAt_real_iff]
  rfl

/-- The `khalilKernel α` `p`-derivative coincides with `conformableDeriv α f t`. -/
theorem pDeriv_khalilKernel_eq_conformableDeriv (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    pDeriv (khalilKernel α) f t = conformableDeriv α f t := by
  classical
  by_cases h : PDifferentiableAt (khalilKernel α) f t
  · have hc : HasConformableDerivAt α f (pDeriv (khalilKernel α) f t) t :=
      (hasPDerivAt_khalilKernel_iff_hasConformableDerivAt α f _ t).mp
        (pDifferentiableAt_hasPDerivAt h)
    exact hc.conformableDeriv.symm
  · have hnc : ¬ ConformableDifferentiableAt α f t := fun ⟨L, hL⟩ ↦
      h ⟨L, (hasPDerivAt_khalilKernel_iff_hasConformableDerivAt α f L t).mpr hL⟩
    rw [pDeriv_def, dite_eq_right h, conformableDeriv_zero_of_not_conformableDifferentiableAt hnc]

/-- `katugampolaKernel α`-differentiability with derivative `L` coincides with
`FractionalCalculus.HasKatugampolaDerivAt α f L t`. -/
theorem hasPDerivAt_katugampolaKernel_iff_hasKatugampolaDerivAt (α : ℝ) (f : ℝ → ℝ) (L t : ℝ) :
    HasPDerivAt (katugampolaKernel α) f L t ↔
      FractionalCalculus.HasKatugampolaDerivAt α f L t := by
  rw [hasPDerivAt_iff, FractionalCalculus.hasKatugampolaDerivAt_iff]
  refine tendsto_congr fun h ↦ ?_
  simp only [katugampolaKernel_apply, FractionalCalculus.katugampolaDiffQuot_apply,
    smul_eq_mul, div_eq_inv_mul]

/-- The `katugampolaKernel α` `p`-derivative coincides with
`FractionalCalculus.katugampolaDeriv α f t`. -/
theorem pDeriv_katugampolaKernel_eq_katugampolaDeriv (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    pDeriv (katugampolaKernel α) f t = FractionalCalculus.katugampolaDeriv α f t := by
  classical
  by_cases h : PDifferentiableAt (katugampolaKernel α) f t
  · have hc : FractionalCalculus.HasKatugampolaDerivAt α f
        (pDeriv (katugampolaKernel α) f t) t :=
      (hasPDerivAt_katugampolaKernel_iff_hasKatugampolaDerivAt α f _ t).mp
        (pDifferentiableAt_hasPDerivAt h)
    exact hc.katugampolaDeriv.symm
  · have hnc : ¬ FractionalCalculus.KatugampolaDifferentiableAt α f t := fun ⟨L, hL⟩ ↦
      h ⟨L, (hasPDerivAt_katugampolaKernel_iff_hasKatugampolaDerivAt α f L t).mpr hL⟩
    rw [pDeriv_def, dite_eq_right h,
      FractionalCalculus.katugampolaDeriv_zero_of_not_katugampolaDifferentiableAt hnc]

/-- `guzmanKernel α`-differentiability with derivative `L` coincides with
`FractionalCalculus.HasNonConformableDerivAt α f L t`. -/
theorem hasPDerivAt_guzmanKernel_iff_hasNonConformableDerivAt (α : ℝ) (f : ℝ → ℝ) (L t : ℝ) :
    HasPDerivAt (guzmanKernel α) f L t ↔
      FractionalCalculus.HasNonConformableDerivAt α f L t := by
  rw [hasPDerivAt_iff, FractionalCalculus.hasNonConformableDerivAt_real_iff]
  rfl

/-- The `guzmanKernel α` `p`-derivative coincides with
`FractionalCalculus.nonConformableDeriv α f t`. -/
theorem pDeriv_guzmanKernel_eq_nonConformableDeriv (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    pDeriv (guzmanKernel α) f t = FractionalCalculus.nonConformableDeriv α f t := by
  classical
  by_cases h : PDifferentiableAt (guzmanKernel α) f t
  · have hc : FractionalCalculus.HasNonConformableDerivAt α f
        (pDeriv (guzmanKernel α) f t) t :=
      (hasPDerivAt_guzmanKernel_iff_hasNonConformableDerivAt α f _ t).mp
        (pDifferentiableAt_hasPDerivAt h)
    exact hc.nonConformableDeriv.symm
  · have hnc : ¬ FractionalCalculus.NonConformableDifferentiableAt α f t := fun ⟨L, hL⟩ ↦
      h ⟨L, (hasPDerivAt_guzmanKernel_iff_hasNonConformableDerivAt α f L t).mpr hL⟩
    rw [pDeriv_def, dite_eq_right h,
      FractionalCalculus.nonConformableDeriv_zero_of_not_nonConformableDifferentiableAt hnc]

/-- `vivasCortezKernel F α`-differentiability with derivative `L` coincides with
`FractionalCalculus.HasKernelLocalDerivAt F α f L t`. -/
theorem hasPDerivAt_vivasCortezKernel_iff_hasKernelLocalDerivAt
    (F : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (L t : ℝ) :
    HasPDerivAt (vivasCortezKernel F α) f L t ↔
      FractionalCalculus.HasKernelLocalDerivAt F α f L t := by
  rw [hasPDerivAt_iff, FractionalCalculus.hasKernelLocalDerivAt_real_iff]
  rfl

/-- The `vivasCortezKernel F α` `p`-derivative coincides with
`FractionalCalculus.kernelLocalDeriv F α f t`. -/
theorem pDeriv_vivasCortezKernel_eq_kernelLocalDeriv
    (F : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    pDeriv (vivasCortezKernel F α) f t = FractionalCalculus.kernelLocalDeriv F α f t := by
  classical
  by_cases h : PDifferentiableAt (vivasCortezKernel F α) f t
  · have hc : FractionalCalculus.HasKernelLocalDerivAt F α f
        (pDeriv (vivasCortezKernel F α) f t) t :=
      (hasPDerivAt_vivasCortezKernel_iff_hasKernelLocalDerivAt F α f _ t).mp
        (pDifferentiableAt_hasPDerivAt h)
    exact hc.kernelLocalDeriv.symm
  · have hnc : ¬ FractionalCalculus.KernelLocalDifferentiableAt F α f t := fun ⟨L, hL⟩ ↦
      h ⟨L, (hasPDerivAt_vivasCortezKernel_iff_hasKernelLocalDerivAt F α f L t).mpr hL⟩
    rw [pDeriv_def, dite_eq_right h,
      FractionalCalculus.kernelLocalDeriv_zero_of_not_kernelLocalDifferentiableAt hnc]

/-! ### 8. Order-1 Reduction to Ordinary Derivatives -/

/-- At order `α = 1` and `0 < t`, `khalilKernel 1`-differentiability coincides with ordinary
differentiability (`\eqref{eq001}`). -/
theorem hasPDerivAt_khalilKernel_one_iff {f : ℝ → ℝ} {L t : ℝ} (ht : 0 < t) :
    HasPDerivAt (khalilKernel 1) f L t ↔ HasDerivAt f L t := by
  have h := (hasHypHAt_khalilKernel 1 ht).hasPDerivAt_iff_hasDerivAt
    (deriv_khalilKernel_zero_ne_zero 1 ht) (f := f) (f' := L)
  simpa [deriv_khalilKernel_zero] using h

/-- At order `α = 1` and `0 < t`, `katugampolaKernel 1`-differentiability coincides with ordinary
differentiability (`\eqref{eq002}`). -/
theorem hasPDerivAt_katugampolaKernel_one_iff {f : ℝ → ℝ} {L t : ℝ} (ht : 0 < t) :
    HasPDerivAt (katugampolaKernel 1) f L t ↔ HasDerivAt f L t := by
  have h := (hasHypHAt_katugampolaKernel 1 ht).hasPDerivAt_iff_hasDerivAt
    (deriv_katugampolaKernel_zero_ne_zero 1 ht) (f := f) (f' := L)
  simpa [deriv_katugampolaKernel_zero 1 ht] using h

/-- At parameters `α = 1, β = 1` and `0 < t`, `abuShadyKaabarKernel 1 1`-differentiability
coincides with ordinary differentiability (`\eqref{eq003}`). -/
theorem hasPDerivAt_abuShadyKaabarKernel_one_iff {f : ℝ → ℝ} {L t : ℝ} (ht : 0 < t) :
    HasPDerivAt (abuShadyKaabarKernel 1 1) f L t ↔ HasDerivAt f L t := by
  have h := (hasHypHAt_abuShadyKaabarKernel_of_pos ht le_rfl zero_lt_one).hasPDerivAt_iff_hasDerivAt
    (deriv_abuShadyKaabarKernel_zero_ne_zero_of_pos ht le_rfl zero_lt_one) (f := f) (f' := L)
  simpa [deriv_abuShadyKaabarKernel_zero] using h

/-- At order `α = 1` and `0 < Real.cos t`, `trigKernel 1`-differentiability coincides with ordinary
differentiability (`\eqref{eq009}`). -/
theorem hasPDerivAt_trigKernel_one_iff {f : ℝ → ℝ} {L t : ℝ} (hcos : 0 < Real.cos t) :
    HasPDerivAt (trigKernel 1) f L t ↔ HasDerivAt f L t := by
  have h := (hasHypHAt_trigKernel 1 hcos).hasPDerivAt_iff_hasDerivAt
    (deriv_trigKernel_zero_ne_zero 1 hcos) (f := f) (f' := L)
  simpa [deriv_trigKernel_zero] using h

end Papers.arxiv_2204_12450
