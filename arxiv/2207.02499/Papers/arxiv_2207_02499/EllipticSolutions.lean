module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Caso-Huerta, Antonio Degasperis,
   Priscila Leal da Silva, Sara Lombardo, Matteo Sommacal, "Periodic and solitary wave solutions
   of the long wave-short wave Yajima-Oikawa-Newell model", arXiv:2207.02499 (v1),
   https://arxiv.org/abs/2207.02499v1, DOI: https://doi.org/10.3390/fluids7070227. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.Reciprocal
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2207_02499.Defs
public import Papers.arxiv_2207_02499.TravellingWaveODE
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jacobi Elliptic `cn` and Repaired `dn` Solutions of the YON Model

Sections 2.2 (`cn`) and 2.3 (repaired `dn`) of `arXiv:2207.02499v1` for the YON system: PDE
validity, phase FTC differentiability, envelopes, amplitudes, periods, `m = 0` plane-wave
reduction, and Figures 1-2 witnesses.

## Source correspondence (`YON_fluids_arXiv.tex`, `arXiv:2207.02499v1`)
- Section 2.2 (`:507-591`): `\eqref{eq:Jec}`, `\eqref{omegacn}`, `\eqref{eq:Jecsol}`,
  `\eqref{eq:Jecphi}`, `\eqref{constraints_CN}`, amplitudes, periods, `m = 0` reduction, Fig. 1.
- Section 2.3 (`:593-684`): repaired `\eqref{eq:Jed}` (`(a/m)(z - z₀)`), `\eqref{eq:Jedsol}`,
  `\eqref{eq:Jedphi}`, constraints `(646)-(648)`, repaired amplitudes/periods, Fig. 2.
- Errata: `:533` missing `)` in `e^{i(\phi(z)-\omega t)}`; `:602,627-628,635-638` missing `/m`
  in `dn`; `:651,657,661,666,668` missing `m` and `(1-m)^{1/2}` for `(1-m²)^{1/2}`.
-/

public section

namespace Papers.arxiv_2207_02499

open Filter Topology TauCeti.Real

private lemma per_aff {γ : Type*} {f : ℝ → ℝ} (g : ℝ → γ) {p k d : ℝ}
    (hf : Function.Periodic f p) (hk : k ≠ 0) :
    Function.Periodic (fun y ↦ g (f (k * y + d))) |p / k| := fun y ↦ by
  have h1 : Function.Periodic (fun y ↦ f (k * y + d)) (p / k) := fun u ↦ by
    dsimp only; rw [mul_add, mul_div_cancel₀ _ hk, add_right_comm]; exact hf _
  rcases le_or_gt 0 (p / k) with h | h <;> [rw [abs_of_nonneg h]; rw [abs_of_neg h]]
  exacts [congrArg g (h1 y), congrArg g (h1.neg y)]
private lemma per_x {γ : Type*} {f : ℝ → ℝ} (g : ℝ → γ) {p c V t z₀ : ℝ}
    (hf : Function.Periodic f p) (hc : c ≠ 0) :
    Function.Periodic (fun x ↦ g (f (c * (x - V * t - z₀)))) |p / c| := by
  simpa only [show ∀ x, c * (x - V * t - z₀) = c * x + (-c * (V * t + z₀)) by intro; ring]
    using per_aff g hf hc
private lemma per_t {γ : Type*} {f : ℝ → ℝ} (g : ℝ → γ) {p c V x z₀ : ℝ}
    (hf : Function.Periodic f p) (hc : c ≠ 0) (hV : V ≠ 0) :
    Function.Periodic (fun t ↦ g (f (c * (x - V * t - z₀)))) |p / (c * V)| := by
  simpa only [div_neg, abs_neg, show ∀ t, c * (x - V * t - z₀) = -(c * V) * t + c * (x - z₀) by
    intro; ring] using per_aff g hf (neg_ne_zero.mpr (mul_ne_zero hc hV))
private lemma per_trav_t (f : ℝ → ℝ) {p d V x : ℝ} (hf : Function.Periodic f |p / d|)
    (hV : V ≠ 0) : Function.Periodic (fun t ↦ f (x - V * t)) |p / (d * V)| := by
  rw [show |p / (d * V)| = |(|p / d|) / (-V)| by simp [abs_div, div_div]]
  simpa only [show ∀ t, x - V * t = -V * t + x by intro; ring] using
    per_aff (fun y ↦ y) hf (neg_ne_zero.mpr hV)
private lemma max_sub_min_eq_abs (x y : ℝ) : max x y - min x y = |x - y| := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
private lemma linear_mem_Icc_min_max {A B lo hi t : ℝ} (ht : lo ≤ t ∧ t ≤ hi) :
    A + B * t ∈ Set.Icc (min (A + B * lo) (A + B * hi)) (max (A + B * lo) (A + B * hi)) := by
  rcases le_total 0 B with hB | hB <;> [rw [min_eq_left (by nlinarith), max_eq_right
    (by nlinarith)]; rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)]] <;>
  exact ⟨by nlinarith, by nlinarith⟩
private lemma half_sqrt_mem_Icc_of_sq {a b s : ℝ} (hs : 0 ≤ s)
    (hmem : s ^ 2 ∈ Set.Icc (min (a / 4) (b / 4)) (max (a / 4) (b / 4))) :
    s ∈ Set.Icc (min ((1 / 2) * √a) ((1 / 2) * √b)) (max ((1 / 2) * √a) ((1 / 2) * √b)) := by
  wlog h : a ≤ b generalizing a b
  · rw [min_comm (a / 4), max_comm (a / 4)] at hmem
    rw [min_comm ((1 / 2) * √a), max_comm ((1 / 2) * √a)]; exact this hmem (le_of_not_ge h)
  have hs2 : √((2 * s) ^ 2) = 2 * s := Real.sqrt_sq (by linarith)
  rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hmem
  rw [min_eq_left (by gcongr), max_eq_right (by gcongr)]
  refine ⟨by linarith [hs2, Real.sqrt_le_sqrt (by nlinarith [hmem.1] : a ≤ (2 * s) ^ 2)], ?_⟩
  linarith [hs2, Real.sqrt_le_sqrt (by nlinarith [hmem.2] : (2 * s) ^ 2 ≤ b)]
private lemma jacobiDnExt_bounds {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m ≤ 1) (u : ℝ) :
    √(1 - m ^ 2) ≤ jacobiDnExt m u ∧ jacobiDnExt m u ≤ 1 := by
  have hm2 : m ^ 2 ≤ 1 := by nlinarith
  refine ⟨?_, (abs_le.mp (abs_jacobiDnExt_le_one m u)).2⟩
  rcases hm2.lt_or_eq with hm2_lt | hm2_eq
  · rw [jacobiDnExt_of_sq_lt_one hm2_lt, jacobiDn_def]
    exact Real.sqrt_le_sqrt
      (by nlinarith [jacobiSn_sq_add_jacobiCn_sq m u, sq_nonneg (m * jacobiCn m u)])
  · rw [hm2_eq, sub_self, Real.sqrt_zero]; exact (jacobiDnExt_pos_of_sq_le_one hm2 u).le
private lemma hasDerivAt_aff (s z₀ z : ℝ) : HasDerivAt (fun ζ ↦ s * (ζ - z₀)) s z := by
  simpa using ((hasDerivAt_id z).sub_const z₀).const_mul s
private lemma ftc_const_add {f : ℝ → ℝ} (hc : Continuous f) (φ₀ z : ℝ) :
    HasDerivAt (fun w ↦ φ₀ + ∫ ζ in (0 : ℝ)..w, f ζ) (f z) z :=
  (hc.integral_hasStrictDerivAt 0 z).hasDerivAt.const_add φ₀
private lemma sqrt_div_sq {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) : √(x / m ^ 2) = √x / m := by
  rw [Real.sqrt_div hx, Real.sqrt_sq hm]
private lemma nz3 {α V a : ℝ} (h : 0 < α * V * a) : α ≠ 0 ∧ V ≠ 0 ∧ a ≠ 0 :=
  ⟨by rintro rfl; simp at h, by rintro rfl; simp at h, by rintro rfl; simp at h⟩
private lemma cosh_radicand_pos {α V a z₀ : ℝ} (hVa : 0 < α * V * a) (u : ℝ) :
    0 < V * (2 * α * a * (Real.cosh (a * (u - z₀)))⁻¹) :=
  (mul_pos (mul_pos two_pos hVa) (inv_pos.mpr (Real.cosh_pos _))).trans_eq (by ring)
private lemma norm_travellingS_nonneg {s φ : ℝ → ℝ} {ω V x t : ℝ} (hs : 0 ≤ s (x - V * t)) :
    ‖travellingS s φ ω V x t‖ = s (x - V * t) := by
  rw [travellingS_apply, norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
private lemma cont_aff_comp {f : ℝ → ℝ} (hf : Continuous f) (s z₀ : ℝ) :
    Continuous (fun z ↦ f (s * (z - z₀))) :=
  hf.comp (continuous_const.mul (continuous_id.sub continuous_const))
private lemma continuous_phi_deriv {f base : ℝ → ℝ} (hf : Continuous f) (hbase : Continuous base)
    (K s z₀ disc C D : ℝ) (h : disc = 0 ∨ ∀ z : ℝ, C * f (s * (z - z₀)) + D ≠ 0) :
    Continuous (fun z ↦ K * (base z + disc / (C * f (s * (z - z₀)) + D))) := by
  rcases h with rfl | hne
  · simp_rw [zero_div, add_zero]; exact continuous_const.mul hbase
  · exact continuous_const.mul (hbase.add (continuous_const.div
      ((continuous_const.mul (cont_aff_comp hf s z₀)).add continuous_const) hne))
private lemma isYONSolveAt_elliptic_of_u {α β V : ℝ} (ω b μ₂ : ℝ) {x t : ℝ} {u u' φ s ℓ : ℝ → ℝ}
    (hα : α ≠ 0) (hV : V ≠ 0) (hu : ∀ z, HasDerivAt u (u' z) z)
    (hu' : HasDerivAt u' (-2 * u (x - V * t) ^ 3 + μ₂ * u (x - V * t)) (x - V * t))
    (hpos : 0 < V * (b + 2 * α * u (x - V * t))) (hu_ode1 : deriv u (x - V * t) ^ 2 =
      -u (x - V * t) ^ 4 + μ₂ * u (x - V * t) ^ 2 + yonMu0 α β V ω (b - α * V) 0 μ₂)
    (hcont : Continuous u) (hφ : ∀ ζ, b + 2 * α * u ζ ≠ 0 →
      HasDerivAt φ (yonPhaseU α β V ω (b - α * V) μ₂ (u ζ)) ζ)
    (hs : ∀ ζ, s ζ = (1 / 2) * √(V * (b + 2 * α * u ζ) / α ^ 2))
    (hℓ : ∀ ζ, ℓ ζ = (β - α * V - 2 * α * u ζ) / (2 * α ^ 2)) :
    IsYONSolveAt α β (travellingS s φ ω V) (travellingL ℓ V) x t := by
  have hrad : ∀ᶠ ζ in 𝓝 (x - V * t), 0 < V * (b + 2 * α * u ζ) :=
    (continuous_const.mul (continuous_const.add
      (continuous_const.mul hcont))).continuousAt.eventually (lt_mem_nhds hpos)
  refine isYONSolveAt_travelling_of_u_ode hα hV (Eventually.of_forall hu) hu'
    (by convert hpos using 2; ring) (by rw [← (hu _).deriv]; exact hu_ode1) rfl
    (hrad.mono fun ζ hζ ↦ hφ ζ fun h0 ↦ by rw [h0, mul_zero] at hζ; exact lt_irrefl 0 hζ)
    (Eventually.of_forall fun ζ ↦ by
      rw [hs ζ, show V * (b - α * V + α * V + 2 * α * u ζ) / (4 * α ^ 2) =
        (1 / 2) ^ 2 * (V * (b + 2 * α * u ζ) / α ^ 2) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)])
    (hrad.mono fun ζ hζ ↦ by
      rw [hℓ ζ, hs ζ, mul_pow, Real.sq_sqrt (div_nonneg hζ.le (sq_nonneg α)), yonC1_apply]
      field_simp [hα, hV]; ring)

/-! ### Jacobi elliptic cosine (`cn`) solution -/

/-- Discriminant under the radical in the Jacobi `cn` frequency and phase derivative. -/
def ellipticCnDisc (α b a m : ℝ) : ℝ :=
  (b - 2 * a * m * α) * (b + 2 * a * m * α) * (b ^ 2 + 4 * a ^ 2 * (1 - m ^ 2) * α ^ 2)
/-- Pointwise evaluation of `ellipticCnDisc`. -/
@[simp, grind =] theorem ellipticCnDisc_apply (α b a m : ℝ) : ellipticCnDisc α b a m =
    (b - 2 * a * m * α) * (b + 2 * a * m * α) * (b ^ 2 + 4 * a ^ 2 * (1 - m ^ 2) * α ^ 2) := by
  rfl
/-- Expanded polynomial form of `ellipticCnDisc`. -/
theorem ellipticCnDisc_eq (α b a m : ℝ) : ellipticCnDisc α b a m =
    16 * m ^ 2 * (m ^ 2 - 1) * α ^ 4 * a ^ 4 + 4 * (1 - 2 * m ^ 2) * α ^ 2 * a ^ 2 * b ^ 2 +
      b ^ 4 := by rw [ellipticCnDisc_apply]; ring
/-- Nonnegativity of `ellipticCnDisc` under the `cn` discriminant constraint. -/
theorem ellipticCnDisc_nonneg_of_constraints {α b a m : ℝ} (hα : α ≠ 0) (ha : a ≠ 0)
    (hm₀ : 0 ≤ m) (hm₁ : m ≤ 1) (hcon : 2 * m ≤ |b / (α * a)|) : 0 ≤ ellipticCnDisc α b a m := by
  have hsq := mul_self_le_mul_self (by positivity) hcon
  simp_rw [← sq, sq_abs, div_pow, le_div_iff₀ (by positivity : 0 < (α * a) ^ 2)] at hsq
  have hm2 : 0 ≤ 1 - m ^ 2 := by nlinarith
  rw [ellipticCnDisc_apply]; exact mul_nonneg (by nlinarith) (by positivity)
/-- Frequency parameter `ω` for the Jacobi `cn` solution with sign `σ ^ 2 = 1`. -/
noncomputable def ellipticCnOmega (σ α β V a b m : ℝ) : ℝ :=
  (2 * β ^ 2 + 2 * α ^ 2 * (a ^ 2 * (1 - 2 * m ^ 2) - 2 * V ^ 2) + 4 * α * V * b + b ^ 2 +
    σ * √(ellipticCnDisc α b a m)) / (8 * α ^ 2)
/-- Pointwise evaluation of `ellipticCnOmega`. -/
@[simp, grind =] theorem ellipticCnOmega_apply (σ α β V a b m : ℝ) :
    ellipticCnOmega σ α β V a b m = (2 * β ^ 2 + 2 * α ^ 2 * (a ^ 2 * (1 - 2 * m ^ 2) -
      2 * V ^ 2) + 4 * α * V * b + b ^ 2 + σ * √(ellipticCnDisc α b a m)) / (8 * α ^ 2) := by rfl
/-- Quartic-ODE profile `u(z) = m a cn(a (z - z₀), m)`. -/
noncomputable def ellipticCnU (a z₀ m z : ℝ) : ℝ := m * a * jacobiCnExt m (a * (z - z₀))
/-- Pointwise evaluation of `ellipticCnU`. -/
@[simp, grind =] theorem ellipticCnU_apply (a z₀ m z : ℝ) :
    ellipticCnU a z₀ m z = m * a * jacobiCnExt m (a * (z - z₀)) := by rfl
/-- Short-wave amplitude profile `s(z)` for the Jacobi `cn` solution. -/
noncomputable def ellipticCnS (α V a b z₀ m z : ℝ) : ℝ :=
  (1 / 2) * √(V * (b + 2 * m * α * a * jacobiCnExt m (a * (z - z₀))) / α ^ 2)
/-- Pointwise evaluation of `ellipticCnS`. -/
@[simp, grind =] theorem ellipticCnS_apply (α V a b z₀ m z : ℝ) : ellipticCnS α V a b z₀ m z =
    (1 / 2) * √(V * (b + 2 * m * α * a * jacobiCnExt m (a * (z - z₀))) / α ^ 2) := by rfl
/-- Long-wave travelling profile `ℓ(z)` for the Jacobi `cn` solution. -/
noncomputable def ellipticCnLProfile (α β V a z₀ m z : ℝ) : ℝ :=
  (β - α * V - 2 * m * α * a * jacobiCnExt m (a * (z - z₀))) / (2 * α ^ 2)
/-- Pointwise evaluation of `ellipticCnLProfile`. -/
@[simp, grind =] theorem ellipticCnLProfile_apply (α β V a z₀ m z : ℝ) :
    ellipticCnLProfile α β V a z₀ m z =
      (β - α * V - 2 * m * α * a * jacobiCnExt m (a * (z - z₀))) / (2 * α ^ 2) := by rfl
/-- Long-wave field `L(x, t)` for the Jacobi `cn` solution. -/
noncomputable def ellipticCnL (α β V a z₀ m x t : ℝ) : ℝ :=
  travellingL (ellipticCnLProfile α β V a z₀ m) V x t
/-- Travelling-wave form of `ellipticCnL`. -/
theorem ellipticCnL_def (α β V a z₀ m : ℝ) :
    ellipticCnL α β V a z₀ m = travellingL (ellipticCnLProfile α β V a z₀ m) V := by rfl
/-- Pointwise evaluation of `ellipticCnL`. -/
@[simp, grind =] theorem ellipticCnL_apply (α β V a z₀ m x t : ℝ) : ellipticCnL α β V a z₀ m x t =
    (β - α * V - 2 * m * α * a * jacobiCnExt m (a * (x - V * t - z₀))) / (2 * α ^ 2) := by
  rw [ellipticCnL_def, travellingL_apply, ellipticCnLProfile_apply]
/-- Phase derivative `φ'(z)` for the Jacobi `cn` solution. -/
noncomputable def ellipticCnPhiDeriv (σ α V a b z₀ m z : ℝ) : ℝ :=
  1 / (4 * α) * (b + 2 * α * (V + m * a * jacobiCnExt m (a * (z - z₀))) +
    σ * √(ellipticCnDisc α b a m) / (2 * m * α * a * jacobiCnExt m (a * (z - z₀)) + b))
/-- Unfolding identity for `ellipticCnPhiDeriv`. -/
theorem ellipticCnPhiDeriv_def (σ α V a b z₀ m : ℝ) : ellipticCnPhiDeriv σ α V a b z₀ m = fun z ↦
    1 / (4 * α) * (b + 2 * α * (V + m * a * jacobiCnExt m (a * (z - z₀))) +
      σ * √(ellipticCnDisc α b a m) / (2 * m * α * a * jacobiCnExt m (a * (z - z₀)) + b)) := by
  rfl
/-- Pointwise evaluation of `ellipticCnPhiDeriv`. -/
@[simp, grind =] theorem ellipticCnPhiDeriv_apply (σ α V a b z₀ m z : ℝ) :
    ellipticCnPhiDeriv σ α V a b z₀ m z = 1 / (4 * α) * (b + 2 * α * (V + m * a *
      jacobiCnExt m (a * (z - z₀))) + σ * √(ellipticCnDisc α b a m) /
        (2 * m * α * a * jacobiCnExt m (a * (z - z₀)) + b)) := by rfl
/-- Integrated phase `φ(z) = φ₀ + ∫₀ᶻ φ'(ζ) dζ` for the Jacobi `cn` solution. -/
noncomputable def ellipticCnPhi (σ α V a b z₀ m φ₀ z : ℝ) : ℝ :=
  φ₀ + ∫ ζ in (0 : ℝ)..z, ellipticCnPhiDeriv σ α V a b z₀ m ζ
/-- Pointwise evaluation of `ellipticCnPhi`. -/
@[simp, grind =] theorem ellipticCnPhi_apply (σ α V a b z₀ m φ₀ z : ℝ) :
    ellipticCnPhi σ α V a b z₀ m φ₀ z =
      φ₀ + ∫ ζ in (0 : ℝ)..z, ellipticCnPhiDeriv σ α V a b z₀ m ζ := by rfl
/-- Complex short-wave field `S(x, t)` for the Jacobi `cn` solution. -/
noncomputable def ellipticCnSField (σ α β V a b z₀ m φ₀ x t : ℝ) : ℂ :=
  travellingS (ellipticCnS α V a b z₀ m) (ellipticCnPhi σ α V a b z₀ m φ₀)
    (ellipticCnOmega σ α β V a b m) V x t
/-- Travelling-wave form of `ellipticCnSField`. -/
theorem ellipticCnSField_def (σ α β V a b z₀ m φ₀ : ℝ) :
    ellipticCnSField σ α β V a b z₀ m φ₀ = travellingS (ellipticCnS α V a b z₀ m)
      (ellipticCnPhi σ α V a b z₀ m φ₀) (ellipticCnOmega σ α β V a b m) V := by rfl
/-- Pointwise evaluation of `ellipticCnSField`. -/
@[simp, grind =] theorem ellipticCnSField_apply (σ α β V a b z₀ m φ₀ x t : ℝ) :
    ellipticCnSField σ α β V a b z₀ m φ₀ x t = ((ellipticCnS α V a b z₀ m (x - V * t) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((ellipticCnPhi σ α V a b z₀ m φ₀ (x - V * t) -
        ellipticCnOmega σ α β V a b m * t : ℝ) : ℂ))) := by
  rw [ellipticCnSField_def, travellingS_apply]

/-- Evaluation of `yonMu0` at the Jacobi `cn` parameters. -/
theorem yonMu0_ellipticCnOmega {σ α β V a b m : ℝ} (hσ : σ ^ 2 = 1) (hα : α ≠ 0)
    (hdisc : 0 ≤ ellipticCnDisc α b a m) : yonMu0 α β V (ellipticCnOmega σ α β V a b m)
      (b - α * V) 0 ((2 * m ^ 2 - 1) * a ^ 2) = m ^ 2 * (1 - m ^ 2) * a ^ 4 := by
  have hsub : yonMu0 α β V (ellipticCnOmega σ α β V a b m) (b - α * V) 0
      ((2 * m ^ 2 - 1) * a ^ 2) - m ^ 2 * (1 - m ^ 2) * a ^ 4 =
      (ellipticCnDisc α b a m - σ ^ 2 * √(ellipticCnDisc α b a m) ^ 2) / (16 * α ^ 4) := by
    rw [yonMu0_apply, ellipticCnOmega_apply, ellipticCnDisc_eq]; field_simp [hα]; ring
  rw [Real.sq_sqrt hdisc, hσ, one_mul, sub_self, zero_div] at hsub; linarith
/-- Identification of `yonPhaseU` at `u = ellipticCnU` with `ellipticCnPhiDeriv`. -/
theorem yonPhaseU_ellipticCn {σ α β V a b z₀ m z : ℝ} (hα : α ≠ 0)
    (hden : b + 2 * m * α * a * jacobiCnExt m (a * (z - z₀)) ≠ 0) :
    yonPhaseU α β V (ellipticCnOmega σ α β V a b m) (b - α * V) ((2 * m ^ 2 - 1) * a ^ 2)
      (ellipticCnU a z₀ m z) = ellipticCnPhiDeriv σ α V a b z₀ m z := by
  rw [yonPhaseU_apply, ellipticCnOmega_apply, ellipticCnU_apply, ellipticCnPhiDeriv_apply]
  set j := jacobiCnExt m (a * (z - z₀)); set D := b + 2 * m * α * a * j
  rw [show b - α * V + α * V + 2 * α * (m * a * j) = D by simp only [D]; ring,
    show 2 * m * α * a * j + b = D by simp only [D]; ring]; field_simp [hα, hden]; ring
/-- First derivative of `ellipticCnU`. -/
theorem hasDerivAt_ellipticCnU (a z₀ m z : ℝ) : HasDerivAt (ellipticCnU a z₀ m)
    (-m * a ^ 2 * jacobiSnExt m (a * (z - z₀)) * jacobiDnExt m (a * (z - z₀))) z :=
  (((hasDerivAt_jacobiCnExt m (a * (z - z₀))).comp z (hasDerivAt_aff a z₀ z)).const_mul (m * a)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ by
      simp only [ellipticCnU_apply, Function.comp_apply])).congr_deriv (by ring)
private noncomputable def ellipticCnUDeriv (a z₀ m z : ℝ) : ℝ :=
  -m * a ^ 2 * jacobiSnExt m (a * (z - z₀)) * jacobiDnExt m (a * (z - z₀))
private lemma hasDerivAt_ellipticCnUDeriv (a z₀ m z : ℝ) : HasDerivAt (ellipticCnUDeriv a z₀ m)
    (-2 * ellipticCnU a z₀ m z ^ 3 + (2 * m ^ 2 - 1) * a ^ 2 * ellipticCnU a z₀ m z) z := by
  have hlin := hasDerivAt_aff a z₀ z
  refine ((((hasDerivAt_jacobiSnExt m _).comp z hlin).mul ((hasDerivAt_jacobiDnExt m _).comp
    z hlin)).const_mul (-m * a ^ 2) |>.congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ by
      simp only [ellipticCnUDeriv, Pi.mul_apply, Function.comp_apply]; ring)).congr_deriv ?_
  dsimp only [Function.comp_apply]; rw [ellipticCnU_apply]; set w := a * (z - z₀)
  linear_combination (-m * a ^ 3 * jacobiCnExt m w) *
    jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq m w +
    (2 * m ^ 3 * a ^ 3 * jacobiCnExt m w) * jacobiSnExt_sq_add_jacobiCnExt_sq m w
/-- First-order quartic ODE satisfied globally by `ellipticCnU`. -/
theorem ellipticCnU_ode1 (a z₀ m z : ℝ) : deriv (ellipticCnU a z₀ m) z ^ 2 =
    -ellipticCnU a z₀ m z ^ 4 + (2 * m ^ 2 - 1) * a ^ 2 * ellipticCnU a z₀ m z ^ 2 +
      m ^ 2 * (1 - m ^ 2) * a ^ 4 := by
  rw [(hasDerivAt_ellipticCnU a z₀ m z).deriv, ellipticCnU_apply]; set w := a * (z - z₀)
  rw [mul_pow, mul_pow, mul_pow, eq_sub_of_add_eq (jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq m w),
    eq_sub_of_add_eq (jacobiSnExt_sq_add_jacobiCnExt_sq m w)]; ring
/-- Second-order ODE satisfied globally by `ellipticCnU`. -/
theorem ellipticCnU_ode2 (a z₀ m z : ℝ) : deriv (deriv (ellipticCnU a z₀ m)) z =
    -2 * ellipticCnU a z₀ m z ^ 3 + (2 * m ^ 2 - 1) * a ^ 2 * ellipticCnU a z₀ m z := by
  rw [show deriv (ellipticCnU a z₀ m) = ellipticCnUDeriv a z₀ m from funext fun ζ ↦
    (hasDerivAt_ellipticCnU a z₀ m ζ).deriv, (hasDerivAt_ellipticCnUDeriv a z₀ m z).deriv]

private lemma cn_term_abs_le {α a m : ℝ} (hm₀ : 0 ≤ m) (w : ℝ) :
    |2 * m * α * a * jacobiCnExt m w| ≤ 2 * m * |α * a| := by
  rw [show 2 * m * α * a * jacobiCnExt m w = (2 * m) * (α * a) * jacobiCnExt m w by ring,
    abs_mul, abs_mul, abs_of_nonneg (by linarith)]
  exact mul_le_of_le_one_right (by positivity) (abs_jacobiCnExt_le_one m w)
private lemma cn_denom_ne_zero_of_lt {α b a m z₀ : ℝ} (hα : α ≠ 0) (ha : a ≠ 0) (hm₀ : 0 ≤ m)
    (hcon : 2 * m < |b / (α * a)|) (z : ℝ) :
    2 * m * α * a * jacobiCnExt m (a * (z - z₀)) + b ≠ 0 := by
  rw [abs_div, lt_div_iff₀ (abs_pos.mpr (mul_ne_zero hα ha))] at hcon
  have hbd := (cn_term_abs_le (α := α) (a := a) hm₀ (a * (z - z₀))).trans_lt hcon
  intro h0; rw [show 2 * m * α * a * jacobiCnExt m (a * (z - z₀)) = -b by linarith,
    abs_neg] at hbd; exact lt_irrefl _ hbd
private lemma continuous_ellipticCnPhiDeriv_aux {σ α V a b z₀ m : ℝ}
    (h : ellipticCnDisc α b a m = 0 ∨
      ∀ z : ℝ, 2 * m * α * a * jacobiCnExt m (a * (z - z₀)) + b ≠ 0) :
    Continuous (ellipticCnPhiDeriv σ α V a b z₀ m) :=
  continuous_phi_deriv (continuous_jacobiCnExt m) (continuous_const.add
    (continuous_const.mul (continuous_const.add (continuous_const.mul
      (cont_aff_comp (continuous_jacobiCnExt m) a z₀)))))
    (1 / (4 * α)) a z₀ (σ * √(ellipticCnDisc α b a m)) (2 * m * α * a) b
    (h.imp (fun h0 ↦ by rw [h0, Real.sqrt_zero, mul_zero]) id)

/-- Global continuity of `ellipticCnPhiDeriv` on `ℝ` under `2 m ≤ |b / (α a)|`. -/
theorem continuous_ellipticCnPhiDeriv {σ α V a b z₀ m : ℝ} (hα : α ≠ 0) (ha : a ≠ 0)
    (hm₀ : 0 ≤ m) (hcon : 2 * m ≤ |b / (α * a)|) :
    Continuous (ellipticCnPhiDeriv σ α V a b z₀ m) := by
  refine continuous_ellipticCnPhiDeriv_aux (hcon.eq_or_lt.imp (fun heq ↦ ?_)
    (cn_denom_ne_zero_of_lt hα ha hm₀))
  have hsq := congrArg (· ^ 2) heq; simp_rw [sq_abs, div_pow, mul_pow (2 : ℝ)] at hsq
  rw [eq_div_iff (by positivity : (α * a) ^ 2 ≠ 0)] at hsq; rw [ellipticCnDisc_apply]; nlinarith
/-- Global differentiability of `ellipticCnPhi` on `ℝ` via the Fundamental Theorem of Calculus. -/
theorem hasDerivAt_ellipticCnPhi {σ α V a b z₀ m φ₀ : ℝ} (hα : α ≠ 0) (ha : a ≠ 0)
    (hm₀ : 0 ≤ m) (hcon : 2 * m ≤ |b / (α * a)|) (z : ℝ) :
    HasDerivAt (ellipticCnPhi σ α V a b z₀ m φ₀) (ellipticCnPhiDeriv σ α V a b z₀ m z) z :=
  ftc_const_add (continuous_ellipticCnPhiDeriv hα ha hm₀ hcon) φ₀ z

private lemma cn_radicand_nonneg {α b a m V z₀ : ℝ} (hα : α ≠ 0) (ha : a ≠ 0) (hm₀ : 0 ≤ m)
    (hcon : 2 * m ≤ |b / (α * a)|) (hVb : 0 ≤ V * b) (z : ℝ) :
    0 ≤ V * (b + 2 * m * α * a * jacobiCnExt m (a * (z - z₀))) := by
  rw [abs_div, le_div_iff₀ (abs_pos.mpr (mul_ne_zero hα ha))] at hcon
  have hVbd : |V * (2 * m * α * a * jacobiCnExt m (a * (z - z₀)))| ≤ V * b := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left ((cn_term_abs_le hm₀ _).trans hcon)
      (abs_nonneg V)).trans_eq (by rw [← abs_mul, abs_of_nonneg hVb])
  linarith [(abs_le.mp hVbd).1]
private lemma isYONSolveAt_ellipticCn_of_pos {σ α β V a b z₀ m φ₀ x t : ℝ}
    (hσ : σ ^ 2 = 1) (hα : α ≠ 0) (hV : V ≠ 0) (hdisc : 0 ≤ ellipticCnDisc α b a m)
    (hphi : ∀ z : ℝ,
      HasDerivAt (ellipticCnPhi σ α V a b z₀ m φ₀) (ellipticCnPhiDeriv σ α V a b z₀ m z) z)
    (hpos : 0 < V * (b + 2 * m * α * a * jacobiCnExt m (a * (x - V * t - z₀)))) :
    IsYONSolveAt α β (ellipticCnSField σ α β V a b z₀ m φ₀) (ellipticCnL α β V a z₀ m) x t := by
  rw [ellipticCnSField_def, ellipticCnL_def]
  exact isYONSolveAt_elliptic_of_u (ellipticCnOmega σ α β V a b m) b ((2 * m ^ 2 - 1) * a ^ 2)
    hα hV (hasDerivAt_ellipticCnU a z₀ m) (hasDerivAt_ellipticCnUDeriv a z₀ m _)
    (by convert hpos using 2; rw [ellipticCnU_apply]; ring)
    (by rw [ellipticCnU_ode1, yonMu0_ellipticCnOmega hσ hα hdisc])
    (continuous_const.mul (cont_aff_comp (continuous_jacobiCnExt m) a z₀))
    (fun ζ hζ ↦ by rw [yonPhaseU_ellipticCn hα fun h0 ↦
      hζ (by rw [ellipticCnU_apply]; linarith)]; exact hphi ζ)
    (fun ζ ↦ by simp only [ellipticCnS_apply, ellipticCnU_apply]; congr 2; ring)
    (fun ζ ↦ by simp only [ellipticCnLProfile_apply, ellipticCnU_apply]; ring)
/-- Local classical YON solution theorem for the Jacobi `cn` family on the positivity locus. -/
theorem isYONSolveOn_ellipticCn {σ α β V a b z₀ m φ₀ : ℝ} (hσ : σ ^ 2 = 1) (hα : α ≠ 0)
    (hV : V ≠ 0) (ha : a ≠ 0) (hm₀ : 0 ≤ m) (hm₁ : m ≤ 1) (hcon : 2 * m ≤ |b / (α * a)|) :
    IsYONSolveOn α β (ellipticCnSField σ α β V a b z₀ m φ₀) (ellipticCnL α β V a z₀ m)
      {p : ℝ × ℝ | 0 < V * (b + 2 * m * α * a * jacobiCnExt m (a * (p.1 - V * p.2 - z₀)))} :=
  isYONSolveOn_iff.mpr fun _ hp ↦ isYONSolveAt_ellipticCn_of_pos hσ hα hV
    (ellipticCnDisc_nonneg_of_constraints hα ha hm₀ hm₁ hcon)
    (hasDerivAt_ellipticCnPhi hα ha hm₀ hcon) hp
/-- Global classical YON solution theorem for the Jacobi `cn` family on all of `ℝ × ℝ`. -/
theorem isYONSolve_ellipticCn {σ α β V a b z₀ m φ₀ : ℝ} (hσ : σ ^ 2 = 1) (hα : α ≠ 0)
    (ha : a ≠ 0) (hm₀ : 0 ≤ m) (hm₁ : m ≤ 1) (hcon : 2 * m < |b / (α * a)|) (hVb : 0 < V * b) :
    IsYONSolve α β (ellipticCnSField σ α β V a b z₀ m φ₀) (ellipticCnL α β V a z₀ m) := by
  have hV : V ≠ 0 := by rintro rfl; simp at hVb
  refine isYONSolve_iff.mpr fun x t ↦ isYONSolveAt_ellipticCn_of_pos hσ hα hV
    (ellipticCnDisc_nonneg_of_constraints hα ha hm₀ hm₁ hcon.le)
    (hasDerivAt_ellipticCnPhi hα ha hm₀ hcon.le) (lt_of_le_of_ne
      (cn_radicand_nonneg hα ha hm₀ hcon.le hVb.le _) (mul_ne_zero hV (by
        rw [add_comm]; exact cn_denom_ne_zero_of_lt hα ha hm₀ hcon _)).symm)
/-- Global bright-soliton YON solution for `m = 1`, `b = 0`, and `α V a > 0`. -/
theorem isYONSolve_ellipticCn_one_zero {σ α β V a z₀ φ₀ : ℝ} (hσ : σ ^ 2 = 1)
    (hVa : 0 < α * V * a) :
    IsYONSolve α β (ellipticCnSField σ α β V a 0 z₀ 1 φ₀) (ellipticCnL α β V a z₀ 1) := by
  obtain ⟨hα, hV, _⟩ := nz3 hVa
  have hdisc : ellipticCnDisc α 0 a 1 = 0 := by rw [ellipticCnDisc_apply]; ring
  refine isYONSolve_iff.mpr fun x t ↦ isYONSolveAt_ellipticCn_of_pos hσ hα hV hdisc.ge
    (ftc_const_add (continuous_ellipticCnPhiDeriv_aux (Or.inl hdisc)) φ₀) ?_
  rw [zero_add, mul_one, jacobiCnExt_one_modulus]; exact cosh_radicand_pos hVa _

/-- Exact modulus of `ellipticCnSField`. -/
theorem norm_ellipticCnSField_eq (σ α β V a b z₀ m φ₀ x t : ℝ) :
    ‖ellipticCnSField σ α β V a b z₀ m φ₀ x t‖ = ellipticCnS α V a b z₀ m (x - V * t) := by
  rw [ellipticCnSField_def]; exact norm_travellingS_nonneg (by rw [ellipticCnS_apply]; positivity)
/-- Squared modulus of `ellipticCnSField` when the radicand is nonnegative. -/
theorem norm_ellipticCnSField_sq_eq {σ α β V a b z₀ m φ₀ x t : ℝ}
    (hnn : 0 ≤ V * (b + 2 * m * α * a * jacobiCnExt m (a * (x - V * t - z₀)))) :
    ‖ellipticCnSField σ α β V a b z₀ m φ₀ x t‖ ^ 2 =
      V * (b + 2 * m * α * a * jacobiCnExt m (a * (x - V * t - z₀))) / (4 * α ^ 2) := by
  rw [norm_ellipticCnSField_eq, ellipticCnS_apply, mul_pow,
    Real.sq_sqrt (div_nonneg hnn (sq_nonneg α))]; ring
/-- Envelope bounds on `‖ellipticCnSField‖ ^ 2` under `2 m ≤ |b / (α a)|` and `0 ≤ V b`. -/
theorem norm_ellipticCnSField_sq_mem_Icc {σ α β V a b z₀ m φ₀ x t : ℝ} (hα : α ≠ 0) (ha : a ≠ 0)
    (hm₀ : 0 ≤ m) (hcon : 2 * m ≤ |b / (α * a)|) (hVb : 0 ≤ V * b) :
    ‖ellipticCnSField σ α β V a b z₀ m φ₀ x t‖ ^ 2 ∈ Set.Icc
      (min (V * (b - 2 * m * α * a) / (4 * α ^ 2)) (V * (b + 2 * m * α * a) / (4 * α ^ 2)))
      (max (V * (b - 2 * m * α * a) / (4 * α ^ 2)) (V * (b + 2 * m * α * a) / (4 * α ^ 2))) := by
  rw [norm_ellipticCnSField_sq_eq (cn_radicand_nonneg hα ha hm₀ hcon hVb _)]
  convert linear_mem_Icc_min_max (A := V * b / (4 * α ^ 2)) (B := 2 * m * V * α * a / (4 * α ^ 2))
    (abs_le.mp (abs_jacobiCnExt_le_one m (a * (x - V * t - z₀)))) using 3 <;> ring
/-- Envelope bounds on `‖ellipticCnSField‖` under `2 m ≤ |b / (α a)|` and `0 ≤ V b`. -/
theorem norm_ellipticCnSField_mem_Icc {σ α β V a b z₀ m φ₀ x t : ℝ} (hα : α ≠ 0) (ha : a ≠ 0)
    (hm₀ : 0 ≤ m) (hcon : 2 * m ≤ |b / (α * a)|) (hVb : 0 ≤ V * b) :
    ‖ellipticCnSField σ α β V a b z₀ m φ₀ x t‖ ∈ Set.Icc
      (min ((1 / 2) * √(V * (b - 2 * m * α * a) / α ^ 2))
        ((1 / 2) * √(V * (b + 2 * m * α * a) / α ^ 2)))
      (max ((1 / 2) * √(V * (b - 2 * m * α * a) / α ^ 2))
        ((1 / 2) * √(V * (b + 2 * m * α * a) / α ^ 2))) :=
  half_sqrt_mem_Icc_of_sq (norm_nonneg _)
    (by convert norm_ellipticCnSField_sq_mem_Icc hα ha hm₀ hcon hVb using 3 <;> ring)
/-- Envelope bounds on `ellipticCnL`. -/
theorem ellipticCnL_mem_Icc {α β V a z₀ m : ℝ} (x t : ℝ) : ellipticCnL α β V a z₀ m x t ∈
    Set.Icc (min ((β - α * V - 2 * m * α * a) / (2 * α ^ 2))
        ((β - α * V + 2 * m * α * a) / (2 * α ^ 2)))
      (max ((β - α * V - 2 * m * α * a) / (2 * α ^ 2))
        ((β - α * V + 2 * m * α * a) / (2 * α ^ 2))) := by
  rw [ellipticCnL_apply]
  have h := linear_mem_Icc_min_max (A := (β - α * V) / (2 * α ^ 2))
    (B := -(2 * m * α * a) / (2 * α ^ 2))
    (abs_le.mp (abs_jacobiCnExt_le_one m (a * (x - V * t - z₀))))
  rw [min_comm, max_comm] at h; convert h using 3 <;> ring
/-- Attainment of the `cn = 1` and `cn = -1` extrema for `0 ≤ m < 1` and `a ≠ 0`. -/
theorem ellipticCn_extrema {σ α β V a b z₀ m φ₀ t : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) (ha : a ≠ 0) :
    let x₁ := z₀ + V * t; let x₂ := z₀ + 2 * legendreK m / a + V * t
    ‖ellipticCnSField σ α β V a b z₀ m φ₀ x₁ t‖ = (1 / 2) * √(V * (b + 2 * m * α * a) / α ^ 2) ∧
      ‖ellipticCnSField σ α β V a b z₀ m φ₀ x₂ t‖ =
        (1 / 2) * √(V * (b - 2 * m * α * a) / α ^ 2) ∧
      ellipticCnL α β V a z₀ m x₁ t = (β - α * V - 2 * m * α * a) / (2 * α ^ 2) ∧
      ellipticCnL α β V a z₀ m x₂ t = (β - α * V + 2 * m * α * a) / (2 * α ^ 2) := by
  have hm2 : m ^ 2 < 1 := by nlinarith
  have h1 : jacobiCnExt m (a * (z₀ + V * t - V * t - z₀)) = 1 := by simp [jacobiCnExt_zero]
  have h2 : jacobiCnExt m (a * (z₀ + 2 * legendreK m / a + V * t - V * t - z₀)) = -1 := by
    rw [show a * (z₀ + 2 * legendreK m / a + V * t - V * t - z₀) = 0 + 2 * legendreK m by
        field_simp [ha]; ring,
      jacobiCnExt_of_sq_lt_one hm2, jacobiCn_antiperiodic hm2, jacobiCn_zero]
  exact ⟨by rw [norm_ellipticCnSField_eq, ellipticCnS_apply, h1, mul_one],
    by rw [norm_ellipticCnSField_eq, ellipticCnS_apply, h2]; ring_nf,
    by rw [ellipticCnL_apply, h1, mul_one], by rw [ellipticCnL_apply, h2]; ring_nf⟩
/-- Peak-to-peak swing amplitude `|V m a / α|` of `‖ellipticCnSField‖ ^ 2`. -/
theorem ellipticCnSField_norm_sq_amplitude {α V a b m : ℝ} (hα : α ≠ 0) :
    max (V * (b - 2 * m * α * a) / (4 * α ^ 2)) (V * (b + 2 * m * α * a) / (4 * α ^ 2)) -
      min (V * (b - 2 * m * α * a) / (4 * α ^ 2)) (V * (b + 2 * m * α * a) / (4 * α ^ 2)) =
      |V * m * a / α| := by
  rw [max_sub_min_eq_abs, show V * (b - 2 * m * α * a) / (4 * α ^ 2) -
    V * (b + 2 * m * α * a) / (4 * α ^ 2) = -(V * m * a / α) by field_simp [hα]; ring, abs_neg]
/-- Peak-to-peak swing amplitude `2 |m a / α|` of `ellipticCnL`. -/
theorem ellipticCnL_amplitude {α β V a m : ℝ} (hα : α ≠ 0) :
    max ((β - α * V - 2 * m * α * a) / (2 * α ^ 2)) ((β - α * V + 2 * m * α * a) / (2 * α ^ 2)) -
      min ((β - α * V - 2 * m * α * a) / (2 * α ^ 2))
        ((β - α * V + 2 * m * α * a) / (2 * α ^ 2)) = 2 * |m * a / α| := by
  rw [max_sub_min_eq_abs, show (β - α * V - 2 * m * α * a) / (2 * α ^ 2) -
      (β - α * V + 2 * m * α * a) / (2 * α ^ 2) = -(2 * (m * a / α)) by field_simp [hα]; ring,
    abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma cn_per {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    Function.Periodic (jacobiCnExt m) (4 * legendreK m) := fun u ↦ by
  have h : m ^ 2 < 1 := by nlinarith
  simp only [jacobiCnExt_of_sq_lt_one h]; exact jacobiCn_periodic h u
/-- Spatial period `|4 K(m) / a|` of `‖ellipticCnSField‖`. -/
theorem periodic_norm_ellipticCnSField_x {σ α β V a b z₀ m φ₀ t : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1)
    (ha : a ≠ 0) : Function.Periodic (fun x ↦ ‖ellipticCnSField σ α β V a b z₀ m φ₀ x t‖)
      |4 * legendreK m / a| := by
  simp_rw [norm_ellipticCnSField_eq, ellipticCnS_apply]
  exact per_x (fun u ↦ (1 / 2) * √(V * (b + 2 * m * α * a * u) / α ^ 2)) (cn_per hm₀ hm₁) ha
/-- Temporal period `|4 K(m) / (a V)|` of `‖ellipticCnSField‖`. -/
theorem periodic_norm_ellipticCnSField_t {σ α β V a b z₀ m φ₀ x : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1)
    (ha : a ≠ 0) (hV : V ≠ 0) : Function.Periodic
      (fun t ↦ ‖ellipticCnSField σ α β V a b z₀ m φ₀ x t‖) |4 * legendreK m / (a * V)| := by
  simp_rw [norm_ellipticCnSField_eq, ellipticCnS_apply]
  exact per_t (fun u ↦ (1 / 2) * √(V * (b + 2 * m * α * a * u) / α ^ 2)) (cn_per hm₀ hm₁) ha hV
/-- Spatial period `|4 K(m) / a|` of `ellipticCnL`. -/
theorem periodic_ellipticCnL_x {α β V a z₀ m t : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) (ha : a ≠ 0) :
    Function.Periodic (fun x ↦ ellipticCnL α β V a z₀ m x t) |4 * legendreK m / a| := by
  simp_rw [ellipticCnL_apply]
  exact per_x (fun u ↦ (β - α * V - 2 * m * α * a * u) / (2 * α ^ 2)) (cn_per hm₀ hm₁) ha
/-- Temporal period `|4 K(m) / (a V)|` of `ellipticCnL`. -/
theorem periodic_ellipticCnL_t {α β V a z₀ m x : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) (ha : a ≠ 0)
    (hV : V ≠ 0) :
    Function.Periodic (fun t ↦ ellipticCnL α β V a z₀ m x t) |4 * legendreK m / (a * V)| := by
  simp_rw [ellipticCnL_apply]
  exact per_t (fun u ↦ (β - α * V - 2 * m * α * a * u) / (2 * α ^ 2)) (cn_per hm₀ hm₁) ha hV
/-- Travelling-variable period `|4 K(m) / a|` of `ellipticCnPhiDeriv`. -/
theorem periodic_ellipticCnPhiDeriv {σ α V a b z₀ m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1)
    (ha : a ≠ 0) :
    Function.Periodic (ellipticCnPhiDeriv σ α V a b z₀ m) |4 * legendreK m / a| := by
  simpa only [ellipticCnPhiDeriv_def, zero_mul, sub_zero] using per_x (V := 0) (t := 0) (z₀ := z₀)
    (fun u ↦ 1 / (4 * α) * (b + 2 * α * (V + m * a * u) +
      σ * √(ellipticCnDisc α b a m) / (2 * m * α * a * u + b))) (cn_per hm₀ hm₁) ha
/-- Spatial period `|4 K(m) / a|` of `(x, t) ↦ ellipticCnPhiDeriv ... (x - V t)`. -/
theorem periodic_ellipticCnPhiDeriv_x {σ α V a b z₀ m t : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1)
    (ha : a ≠ 0) : Function.Periodic (fun x ↦ ellipticCnPhiDeriv σ α V a b z₀ m (x - V * t))
      |4 * legendreK m / a| := (periodic_ellipticCnPhiDeriv hm₀ hm₁ ha).sub_const (V * t)
/-- Temporal period `|4 K(m) / (a V)|` of `(x, t) ↦ ellipticCnPhiDeriv ... (x - V t)`. -/
theorem periodic_ellipticCnPhiDeriv_t {σ α V a b z₀ m x : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1)
    (ha : a ≠ 0) (hV : V ≠ 0) : Function.Periodic
      (fun t ↦ ellipticCnPhiDeriv σ α V a b z₀ m (x - V * t)) |4 * legendreK m / (a * V)| :=
  per_trav_t _ (periodic_ellipticCnPhiDeriv hm₀ hm₁ ha) hV
/-- Degenerate modulus `m = 0` plane-wave reduction for the Jacobi `cn` family. -/
theorem ellipticCn_zero_modulus_eq (σ α β V a b z₀ φ₀ x t z : ℝ) :
    ellipticCnU a z₀ 0 z = 0 ∧ ellipticCnS α V a b z₀ 0 z = (1 / 2) * √(V * b / α ^ 2) ∧
      ellipticCnL α β V a z₀ 0 x t = (β - α * V) / (2 * α ^ 2) ∧
      ellipticCnPhi σ α V a b z₀ 0 φ₀ z = φ₀ + z * ellipticCnPhiDeriv σ α V a b z₀ 0 0 ∧
      ellipticCnSField σ α β V a b z₀ 0 φ₀ x t =
        (((1 / 2 : ℝ) * √(V * b / α ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I *
          ((((φ₀ + (x - V * t) * ellipticCnPhiDeriv σ α V a b z₀ 0 0 -
            ellipticCnOmega σ α β V a b 0 * t : ℝ) : ℂ)))) := by
  have hp : ∀ w : ℝ, ellipticCnPhi σ α V a b z₀ 0 φ₀ w =
      φ₀ + w * ellipticCnPhiDeriv σ α V a b z₀ 0 0 := fun w ↦ by
    simp [ellipticCnPhi_apply, ellipticCnPhiDeriv_apply, intervalIntegral.integral_const]; ring
  refine ⟨by simp, by simp, by simp, hp z, ?_⟩; rw [ellipticCnSField_apply, hp (x - V * t)]; simp
/-- Concrete witness (`α = 1, β = 2, V = 6/5, a = 13/10, b = 5, z₀ = 0, m = 1/2`) for `cn` YON. -/
theorem fig1_ellipticCn_isYONSolve {σ φ₀ : ℝ} (hσ : σ ^ 2 = 1) :
    IsYONSolve 1 2 (ellipticCnSField σ 1 2 (6 / 5) (13 / 10) 5 0 (1 / 2) φ₀)
      (ellipticCnL 1 2 (6 / 5) (13 / 10) 0 (1 / 2)) :=
  isYONSolve_ellipticCn (α := 1) (β := 2) (V := 6 / 5) (a := 13 / 10) (b := 5) (z₀ := 0)
    (m := 1 / 2) hσ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-! ### Repaired Jacobi delta amplitude (`dn`) solution -/

/-- Discriminant under the radical in the repaired Jacobi `dn` frequency and phase derivative. -/
def ellipticDnDisc (α b a m : ℝ) : ℝ :=
  (m * b - 2 * a * α) * (m * b + 2 * a * α) * (m ^ 2 * b ^ 2 - 4 * a ^ 2 * (1 - m ^ 2) * α ^ 2)
/-- Pointwise evaluation of `ellipticDnDisc`. -/
@[simp, grind =] theorem ellipticDnDisc_apply (α b a m : ℝ) : ellipticDnDisc α b a m =
    (m * b - 2 * a * α) * (m * b + 2 * a * α) *
      (m ^ 2 * b ^ 2 - 4 * a ^ 2 * (1 - m ^ 2) * α ^ 2) := by rfl
/-- Expanded polynomial form of `ellipticDnDisc`. -/
theorem ellipticDnDisc_eq (α b a m : ℝ) : ellipticDnDisc α b a m =
    16 * (1 - m ^ 2) * α ^ 4 * a ^ 4 + 4 * m ^ 2 * (m ^ 2 - 2) * α ^ 2 * a ^ 2 * b ^ 2 +
      m ^ 4 * b ^ 4 := by rw [ellipticDnDisc_apply]; ring
/-- Nonnegativity of `ellipticDnDisc` on the repaired `dn` discriminant domain (`0 < m ≤ 1`). -/
theorem ellipticDnDisc_nonneg_of_domain {α b a m : ℝ} (hα : α ≠ 0) (ha : a ≠ 0) (hm₀ : 0 < m)
    (hm₁ : m ≤ 1) (hdom : |b / (α * a)| ≤ 2 * √(1 - m ^ 2) / m ∨ 2 / m ≤ |b / (α * a)|) :
    0 ≤ ellipticDnDisc α b a m := by
  have hm2 : 0 ≤ 1 - m ^ 2 := by nlinarith
  have hαa : 0 < (α * a) ^ 2 := by positivity
  rw [ellipticDnDisc_apply]; rcases hdom with hle | hge
  · have hsq := mul_self_le_mul_self (abs_nonneg _) hle
    simp_rw [← sq, sq_abs, div_pow, mul_pow (2 : ℝ), Real.sq_sqrt hm2] at hsq
    rw [div_le_div_iff₀ hαa (sq_pos_of_pos hm₀)] at hsq
    exact mul_nonneg_of_nonpos_of_nonpos
      (by nlinarith [sq_nonneg a, sq_nonneg α, sq_nonneg m]) (by nlinarith)
  · have hsq := mul_self_le_mul_self (by positivity) hge
    simp_rw [← sq, sq_abs, div_pow] at hsq; rw [div_le_div_iff₀ (sq_pos_of_pos hm₀) hαa] at hsq
    exact mul_nonneg (by nlinarith) (by nlinarith [sq_nonneg a, sq_nonneg α, sq_nonneg m])
/-- The sufficient parameter condition implies the repaired `dn` discriminant domain. -/
theorem ellipticDn_paper_cond_imp_domain {α b a m : ℝ} (hm₀ : 0 < m) (hm₁ : m ≤ 1)
    (hpaper : (2 * √((1 - m) / m ^ 2) ≤ b / (α * a) ∧ b / (α * a) ≤ 2 * √((1 - m ^ 2) / m ^ 2)) ∨
      b / (α * a) = -2 * √((1 - m) / m ^ 2) ∨ b / (α * a) = 2 / m) :
    |b / (α * a)| ≤ 2 * √(1 - m ^ 2) / m ∨ 2 / m ≤ |b / (α * a)| := by
  have hle : √(1 - m) ≤ √(1 - m ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  rw [sqrt_div_sq (by linarith) hm₀.le, sqrt_div_sq (by nlinarith) hm₀.le] at hpaper
  simp only [← mul_div_assoc] at hpaper; rcases hpaper with ⟨hlo, hhi⟩ | h1 | h2
  · exact Or.inl ((abs_of_nonneg (hlo.trans' (by positivity))).symm ▸ hhi)
  · left; rw [h1, show -2 * √(1 - m) / m = -(2 * √(1 - m) / m) by ring, abs_neg,
      abs_of_nonneg (by positivity)]; exact div_le_div_of_nonneg_right (by linarith) hm₀.le
  · right; rw [h2, abs_of_pos (div_pos (by norm_num) hm₀)]
/-- For `0 < m < 1`, the sufficient condition strictly implies the global `dn` solution domain. -/
theorem ellipticDn_paper_cond_imp_strict_domain {α b a m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (hpaper : (2 * √((1 - m) / m ^ 2) ≤ b / (α * a) ∧ b / (α * a) ≤ 2 * √((1 - m ^ 2) / m ^ 2)) ∨
      b / (α * a) = -2 * √((1 - m) / m ^ 2) ∨ b / (α * a) = 2 / m) :
    (-2 * √(1 - m ^ 2) / m < b / (α * a) ∧ b / (α * a) ≤ 2 * √(1 - m ^ 2) / m) ∨
      2 / m ≤ b / (α * a) := by
  have hlt : √(1 - m) < √(1 - m ^ 2) := Real.sqrt_lt_sqrt (by linarith) (by nlinarith)
  have hp : 0 < √(1 - m ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  rw [sqrt_div_sq (by linarith) hm₀.le, sqrt_div_sq (by nlinarith) hm₀.le] at hpaper
  simp only [← mul_div_assoc] at hpaper; rcases hpaper with ⟨hlo, hhi⟩ | h1 | h2
  · have hneg : -2 * √(1 - m ^ 2) / m < 0 := div_neg_of_neg_of_pos (by linarith) hm₀
    exact Or.inl ⟨by linarith [show (0 : ℝ) ≤ 2 * √(1 - m) / m by positivity], hhi⟩
  · exact Or.inl ⟨h1 ▸ div_lt_div_of_pos_right (by linarith) hm₀, h1 ▸
      (div_nonpos_of_nonpos_of_nonneg (by linarith [Real.sqrt_nonneg (1 - m)]) hm₀.le).trans
        (by positivity)⟩
  · exact Or.inr h2.ge

/-- Frequency parameter `ω` for the Jacobi `dn` solution with sign `σ ^ 2 = 1`. -/
noncomputable def ellipticDnOmega (σ α β V a b m : ℝ) : ℝ :=
  (2 * α ^ 2 * (-2 * V ^ 2 * m ^ 2 + (m ^ 2 - 2) * a ^ 2) + 4 * V * m ^ 2 * α * b +
    m ^ 2 * (2 * β ^ 2 + b ^ 2) + σ * √(ellipticDnDisc α b a m)) / (8 * m ^ 2 * α ^ 2)
/-- Pointwise evaluation of `ellipticDnOmega`. -/
@[simp, grind =] theorem ellipticDnOmega_apply (σ α β V a b m : ℝ) :
    ellipticDnOmega σ α β V a b m = (2 * α ^ 2 * (-2 * V ^ 2 * m ^ 2 + (m ^ 2 - 2) * a ^ 2) +
      4 * V * m ^ 2 * α * b + m ^ 2 * (2 * β ^ 2 + b ^ 2) + σ * √(ellipticDnDisc α b a m)) /
      (8 * m ^ 2 * α ^ 2) := by rfl
/-- Repaired quartic-ODE profile `u(z) = (a / m) dn((a / m)(z - z₀), m)`. -/
noncomputable def ellipticDnU (a z₀ m z : ℝ) : ℝ := a / m * jacobiDnExt m (a / m * (z - z₀))
/-- Pointwise evaluation of `ellipticDnU`. -/
@[simp, grind =] theorem ellipticDnU_apply (a z₀ m z : ℝ) :
    ellipticDnU a z₀ m z = a / m * jacobiDnExt m (a / m * (z - z₀)) := by rfl
/-- Short-wave amplitude profile `s(z)` for the repaired Jacobi `dn` solution. -/
noncomputable def ellipticDnS (α V a b z₀ m z : ℝ) : ℝ :=
  (1 / 2) * √(V * (m * b + 2 * α * a * jacobiDnExt m (a / m * (z - z₀))) / (m * α ^ 2))
/-- Pointwise evaluation of `ellipticDnS`. -/
@[simp, grind =] theorem ellipticDnS_apply (α V a b z₀ m z : ℝ) : ellipticDnS α V a b z₀ m z =
    (1 / 2) * √(V * (m * b + 2 * α * a * jacobiDnExt m (a / m * (z - z₀))) / (m * α ^ 2)) := by
  rfl
/-- Long-wave travelling profile `ℓ(z)` for the repaired Jacobi `dn` solution. -/
noncomputable def ellipticDnLProfile (α β V a z₀ m z : ℝ) : ℝ :=
  (m * (β - α * V) - 2 * α * a * jacobiDnExt m (a / m * (z - z₀))) / (2 * m * α ^ 2)
/-- Pointwise evaluation of `ellipticDnLProfile`. -/
@[simp, grind =] theorem ellipticDnLProfile_apply (α β V a z₀ m z : ℝ) :
    ellipticDnLProfile α β V a z₀ m z = (m * (β - α * V) -
      2 * α * a * jacobiDnExt m (a / m * (z - z₀))) / (2 * m * α ^ 2) := by rfl
/-- Long-wave field `L(x, t)` for the repaired Jacobi `dn` solution. -/
noncomputable def ellipticDnL (α β V a z₀ m x t : ℝ) : ℝ :=
  travellingL (ellipticDnLProfile α β V a z₀ m) V x t
/-- Travelling-wave form of `ellipticDnL`. -/
theorem ellipticDnL_def (α β V a z₀ m : ℝ) :
    ellipticDnL α β V a z₀ m = travellingL (ellipticDnLProfile α β V a z₀ m) V := by rfl
/-- Pointwise evaluation of `ellipticDnL`. -/
@[simp, grind =] theorem ellipticDnL_apply (α β V a z₀ m x t : ℝ) : ellipticDnL α β V a z₀ m x t =
    (m * (β - α * V) - 2 * α * a * jacobiDnExt m (a / m * (x - V * t - z₀))) /
      (2 * m * α ^ 2) := by rw [ellipticDnL_def, travellingL_apply, ellipticDnLProfile_apply]
/-- Phase derivative `φ'(z)` for the repaired Jacobi `dn` solution. -/
noncomputable def ellipticDnPhiDeriv (σ α V a b z₀ m z : ℝ) : ℝ := 1 / (4 * m * α) *
  (2 * V * m * α + m * b + 2 * α * a * jacobiDnExt m (a / m * (z - z₀)) +
    σ * √(ellipticDnDisc α b a m) / (2 * α * a * jacobiDnExt m (a / m * (z - z₀)) + m * b))
/-- Unfolding identity for `ellipticDnPhiDeriv`. -/
theorem ellipticDnPhiDeriv_def (σ α V a b z₀ m : ℝ) : ellipticDnPhiDeriv σ α V a b z₀ m = fun z ↦
    1 / (4 * m * α) * (2 * V * m * α + m * b + 2 * α * a * jacobiDnExt m (a / m * (z - z₀)) +
      σ * √(ellipticDnDisc α b a m) /
        (2 * α * a * jacobiDnExt m (a / m * (z - z₀)) + m * b)) := by rfl
/-- Pointwise evaluation of `ellipticDnPhiDeriv`. -/
@[simp, grind =] theorem ellipticDnPhiDeriv_apply (σ α V a b z₀ m z : ℝ) :
    ellipticDnPhiDeriv σ α V a b z₀ m z = 1 / (4 * m * α) * (2 * V * m * α + m * b +
      2 * α * a * jacobiDnExt m (a / m * (z - z₀)) + σ * √(ellipticDnDisc α b a m) /
        (2 * α * a * jacobiDnExt m (a / m * (z - z₀)) + m * b)) := by rfl
/-- Integrated phase `φ(z) = φ₀ + ∫₀ᶻ φ'(ζ) dζ` for the repaired Jacobi `dn` solution. -/
noncomputable def ellipticDnPhi (σ α V a b z₀ m φ₀ z : ℝ) : ℝ :=
  φ₀ + ∫ ζ in (0 : ℝ)..z, ellipticDnPhiDeriv σ α V a b z₀ m ζ
/-- Pointwise evaluation of `ellipticDnPhi`. -/
@[simp, grind =] theorem ellipticDnPhi_apply (σ α V a b z₀ m φ₀ z : ℝ) :
    ellipticDnPhi σ α V a b z₀ m φ₀ z =
      φ₀ + ∫ ζ in (0 : ℝ)..z, ellipticDnPhiDeriv σ α V a b z₀ m ζ := by rfl
/-- Complex short-wave field `S(x, t)` for the repaired Jacobi `dn` solution. -/
noncomputable def ellipticDnSField (σ α β V a b z₀ m φ₀ x t : ℝ) : ℂ :=
  travellingS (ellipticDnS α V a b z₀ m) (ellipticDnPhi σ α V a b z₀ m φ₀)
    (ellipticDnOmega σ α β V a b m) V x t
/-- Travelling-wave form of `ellipticDnSField`. -/
theorem ellipticDnSField_def (σ α β V a b z₀ m φ₀ : ℝ) :
    ellipticDnSField σ α β V a b z₀ m φ₀ = travellingS (ellipticDnS α V a b z₀ m)
      (ellipticDnPhi σ α V a b z₀ m φ₀) (ellipticDnOmega σ α β V a b m) V := by rfl
/-- Pointwise evaluation of `ellipticDnSField`. -/
@[simp, grind =] theorem ellipticDnSField_apply (σ α β V a b z₀ m φ₀ x t : ℝ) :
    ellipticDnSField σ α β V a b z₀ m φ₀ x t = ((ellipticDnS α V a b z₀ m (x - V * t) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((ellipticDnPhi σ α V a b z₀ m φ₀ (x - V * t) -
        ellipticDnOmega σ α β V a b m * t : ℝ) : ℂ))) := by
  rw [ellipticDnSField_def, travellingS_apply]

/-- Evaluation of `yonMu0` at the repaired Jacobi `dn` parameters. -/
theorem yonMu0_ellipticDnOmega {σ α β V a b m : ℝ} (hσ : σ ^ 2 = 1) (hα : α ≠ 0)
    (hm : m ≠ 0) (hdisc : 0 ≤ ellipticDnDisc α b a m) : yonMu0 α β V
      (ellipticDnOmega σ α β V a b m) (b - α * V) 0 ((2 / m ^ 2 - 1) * a ^ 2) =
      (m ^ 2 - 1) / m ^ 4 * a ^ 4 := by
  have hsub : yonMu0 α β V (ellipticDnOmega σ α β V a b m) (b - α * V) 0
      ((2 / m ^ 2 - 1) * a ^ 2) - (m ^ 2 - 1) / m ^ 4 * a ^ 4 =
      (ellipticDnDisc α b a m - σ ^ 2 * √(ellipticDnDisc α b a m) ^ 2) /
        (16 * m ^ 4 * α ^ 4) := by
    rw [yonMu0_apply, ellipticDnOmega_apply, ellipticDnDisc_eq]; field_simp [hα, hm]; ring
  rw [Real.sq_sqrt hdisc, hσ, one_mul, sub_self, zero_div] at hsub; linarith
/-- Identification of `yonPhaseU` at `u = ellipticDnU` with `ellipticDnPhiDeriv`. -/
theorem yonPhaseU_ellipticDn {σ α β V a b z₀ m z : ℝ} (hα : α ≠ 0) (hm : m ≠ 0)
    (hden : 2 * α * a * jacobiDnExt m (a / m * (z - z₀)) + m * b ≠ 0) :
    yonPhaseU α β V (ellipticDnOmega σ α β V a b m) (b - α * V) ((2 / m ^ 2 - 1) * a ^ 2)
      (ellipticDnU a z₀ m z) = ellipticDnPhiDeriv σ α V a b z₀ m z := by
  rw [yonPhaseU_apply, ellipticDnOmega_apply, ellipticDnU_apply, ellipticDnPhiDeriv_apply]
  set j := jacobiDnExt m (a / m * (z - z₀)); set D := 2 * α * a * j + m * b
  rw [show b - α * V + α * V + 2 * α * (a / m * j) = D / m by
    simp only [D]; field_simp [hm]; ring]; field_simp [hα, hm, hden]; ring
/-- First derivative of `ellipticDnU`. -/
theorem hasDerivAt_ellipticDnU {a z₀ m : ℝ} (hm : m ≠ 0) (z : ℝ) :
    HasDerivAt (ellipticDnU a z₀ m)
      (-a ^ 2 * jacobiSnExt m (a / m * (z - z₀)) * jacobiCnExt m (a / m * (z - z₀))) z :=
  (((hasDerivAt_jacobiDnExt m _).comp z (hasDerivAt_aff (a / m) z₀ z)).const_mul (a / m)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp only [ellipticDnU_apply, Function.comp_apply])).congr_deriv (by field_simp [hm])
private noncomputable def ellipticDnUDeriv (a z₀ m z : ℝ) : ℝ :=
  -a ^ 2 * jacobiSnExt m (a / m * (z - z₀)) * jacobiCnExt m (a / m * (z - z₀))
private lemma hasDerivAt_ellipticDnUDeriv {a z₀ m : ℝ} (hm : m ≠ 0) (z : ℝ) :
    HasDerivAt (ellipticDnUDeriv a z₀ m)
      (-2 * ellipticDnU a z₀ m z ^ 3 + (2 / m ^ 2 - 1) * a ^ 2 * ellipticDnU a z₀ m z) z := by
  have hlin := hasDerivAt_aff (a / m) z₀ z
  refine ((((hasDerivAt_jacobiSnExt m _).comp z hlin).mul ((hasDerivAt_jacobiCnExt m _).comp z
    hlin)).const_mul (-a ^ 2) |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp only [ellipticDnUDeriv, Pi.mul_apply, Function.comp_apply]; ring)).congr_deriv ?_
  dsimp only [Function.comp_apply]; rw [ellipticDnU_apply]; set w := a / m * (z - z₀)
  set dn := jacobiDnExt m w; field_simp [hm]
  linear_combination (-a ^ 3 * m ^ 2 * dn) * jacobiSnExt_sq_add_jacobiCnExt_sq m w +
    (2 * a ^ 3 * dn) * jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq m w
/-- First-order quartic ODE satisfied globally by the repaired `ellipticDnU`. -/
theorem ellipticDnU_ode1 {a z₀ m : ℝ} (hm : m ≠ 0) (z : ℝ) :
    deriv (ellipticDnU a z₀ m) z ^ 2 = -ellipticDnU a z₀ m z ^ 4 +
      (2 / m ^ 2 - 1) * a ^ 2 * ellipticDnU a z₀ m z ^ 2 + (m ^ 2 - 1) / m ^ 4 * a ^ 4 := by
  rw [(hasDerivAt_ellipticDnU hm z).deriv, ellipticDnU_apply]; set w := a / m * (z - z₀)
  have h1 := eq_sub_of_add_eq' (jacobiSnExt_sq_add_jacobiCnExt_sq m w)
  have hsn : jacobiSnExt m w ^ 2 = (1 - jacobiDnExt m w ^ 2) / m ^ 2 := by
    field_simp [hm]; linarith [jacobiDnExt_sq_add_sq_mul_jacobiSnExt_sq m w]
  rw [mul_pow, mul_pow, h1, hsn]; field_simp [hm]; ring
/-- Second-order ODE satisfied globally by the repaired `ellipticDnU`. -/
theorem ellipticDnU_ode2 {a z₀ m : ℝ} (hm : m ≠ 0) (z : ℝ) :
    deriv (deriv (ellipticDnU a z₀ m)) z =
      -2 * ellipticDnU a z₀ m z ^ 3 + (2 / m ^ 2 - 1) * a ^ 2 * ellipticDnU a z₀ m z := by
  rw [show deriv (ellipticDnU a z₀ m) = ellipticDnUDeriv a z₀ m from funext fun ζ ↦
    (hasDerivAt_ellipticDnU hm ζ).deriv, (hasDerivAt_ellipticDnUDeriv hm z).deriv]

private lemma dn_denom_ne_zero_of_lt {α b a m z₀ : ℝ} (hα : α ≠ 0) (ha : a ≠ 0) (hm₀ : 0 < m)
    (hm₁ : m ≤ 1) (hstrict : |b / (α * a)| < 2 * √(1 - m ^ 2) / m ∨ 2 / m < |b / (α * a)|)
    (z : ℝ) : 2 * α * a * jacobiDnExt m (a / m * (z - z₀)) + m * b ≠ 0 := by
  have hαa : 0 < |α * a| := abs_pos.mpr (mul_ne_zero hα ha)
  have hdn := jacobiDnExt_bounds hm₀.le hm₁ (a / m * (z - z₀))
  set d := jacobiDnExt m (a / m * (z - z₀))
  intro h0; have heq : 2 * d * |α * a| = m * |b| := by
    have := congrArg abs (show 2 * α * a * d = -(m * b) by linarith)
    rwa [show 2 * α * a * d = 2 * d * (α * a) by ring, abs_mul (2 * d), abs_of_nonneg
      (mul_nonneg zero_le_two (hdn.1.trans' (Real.sqrt_nonneg _))), abs_neg, abs_mul m,
      abs_of_pos hm₀] at this
  rcases hstrict with hlt | hgt
  · rw [abs_div, div_lt_iff₀ hαa] at hlt
    have hm_lt : m * |b| < 2 * √(1 - m ^ 2) * |α * a| :=
      (mul_lt_mul_of_pos_left hlt hm₀).trans_eq (by field_simp [hm₀.ne'])
    nlinarith [hdn.1, hαa]
  · rw [abs_div, lt_div_iff₀ hαa] at hgt
    have hm_gt : 2 * |α * a| < m * |b| :=
      (mul_lt_mul_of_pos_left hgt hm₀).trans_eq' (by field_simp [hm₀.ne'])
    nlinarith [hdn.2, hαa]
/-- Global continuity of `ellipticDnPhiDeriv` on `ℝ` on the discriminant domain. -/
theorem continuous_ellipticDnPhiDeriv {σ α V a b z₀ m : ℝ} (hα : α ≠ 0) (ha : a ≠ 0)
    (hm₀ : 0 < m) (hm₁ : m ≤ 1)
    (hdom : |b / (α * a)| ≤ 2 * √(1 - m ^ 2) / m ∨ 2 / m ≤ |b / (α * a)|) :
    Continuous (ellipticDnPhiDeriv σ α V a b z₀ m) := by
  refine continuous_phi_deriv (continuous_jacobiDnExt m) (continuous_const.add
    (continuous_const.mul (cont_aff_comp (continuous_jacobiDnExt m) (a / m) z₀)))
    (1 / (4 * m * α)) (a / m) z₀ (σ * √(ellipticDnDisc α b a m)) (2 * α * a) (m * b) ?_
  have hαa2 : (α * a) ^ 2 ≠ 0 := by positivity
  rcases hdom with hle | hge
  · rcases hle.eq_or_lt with heq | hlt
    · left; have hsq := congrArg (· ^ 2) heq; simp_rw [sq_abs, div_pow, mul_pow (2 : ℝ),
        Real.sq_sqrt (by nlinarith : 0 ≤ 1 - m ^ 2)] at hsq
      rw [div_eq_div_iff hαa2 (sq_pos_of_pos hm₀).ne'] at hsq
      rw [ellipticDnDisc_apply, show m ^ 2 * b ^ 2 - 4 * a ^ 2 * (1 - m ^ 2) * α ^ 2 = 0 by
        nlinarith, mul_zero, Real.sqrt_zero, mul_zero]
    · right; exact dn_denom_ne_zero_of_lt hα ha hm₀ hm₁ (Or.inl hlt)
  · rcases hge.eq_or_lt with heq | hgt
    · left; have hsq := congrArg (· ^ 2) heq; simp_rw [sq_abs, div_pow] at hsq
      rw [div_eq_div_iff (sq_pos_of_pos hm₀).ne' hαa2] at hsq
      rw [ellipticDnDisc_apply, show (m * b - 2 * a * α) * (m * b + 2 * a * α) = 0 by nlinarith,
        zero_mul, Real.sqrt_zero, mul_zero]
    · right; exact dn_denom_ne_zero_of_lt hα ha hm₀ hm₁ (Or.inr hgt)
/-- Global differentiability of `ellipticDnPhi` on `ℝ` via the Fundamental Theorem of Calculus. -/
theorem hasDerivAt_ellipticDnPhi {σ α V a b z₀ m φ₀ : ℝ} (hα : α ≠ 0) (ha : a ≠ 0)
    (hm₀ : 0 < m) (hm₁ : m ≤ 1)
    (hdom : |b / (α * a)| ≤ 2 * √(1 - m ^ 2) / m ∨ 2 / m ≤ |b / (α * a)|) (z : ℝ) :
    HasDerivAt (ellipticDnPhi σ α V a b z₀ m φ₀) (ellipticDnPhiDeriv σ α V a b z₀ m z) z :=
  ftc_const_add (continuous_ellipticDnPhiDeriv hα ha hm₀ hm₁ hdom) φ₀ z

private lemma isYONSolveAt_ellipticDn_of_pos {σ α β V a b z₀ m φ₀ x t : ℝ}
    (hσ : σ ^ 2 = 1) (hα : α ≠ 0) (hV : V ≠ 0) (hm₀ : 0 < m)
    (hdisc : 0 ≤ ellipticDnDisc α b a m) (hphi : ∀ z : ℝ,
      HasDerivAt (ellipticDnPhi σ α V a b z₀ m φ₀) (ellipticDnPhiDeriv σ α V a b z₀ m z) z)
    (hpos : 0 < V * (m * b + 2 * α * a * jacobiDnExt m (a / m * (x - V * t - z₀)))) :
    IsYONSolveAt α β (ellipticDnSField σ α β V a b z₀ m φ₀) (ellipticDnL α β V a z₀ m) x t := by
  rw [ellipticDnSField_def, ellipticDnL_def]
  exact isYONSolveAt_elliptic_of_u (ellipticDnOmega σ α β V a b m) b ((2 / m ^ 2 - 1) * a ^ 2)
    hα hV (hasDerivAt_ellipticDnU hm₀.ne') (hasDerivAt_ellipticDnUDeriv hm₀.ne' _)
    (by have h : V * (b + 2 * α * ellipticDnU a z₀ m (x - V * t)) =
          V * (m * b + 2 * α * a * jacobiDnExt m (a / m * (x - V * t - z₀))) / m := by
          rw [ellipticDnU_apply]; field_simp [hm₀.ne']
        rw [h]; exact div_pos hpos hm₀)
    (by rw [ellipticDnU_ode1 hm₀.ne', yonMu0_ellipticDnOmega hσ hα hm₀.ne' hdisc])
    (continuous_const.mul (cont_aff_comp (continuous_jacobiDnExt m) (a / m) z₀))
    (fun ζ hζ ↦ by rw [yonPhaseU_ellipticDn hα hm₀.ne' fun h0 ↦ hζ (by
      rw [ellipticDnU_apply]; set d := jacobiDnExt m (a / m * (ζ - z₀))
      field_simp [hm₀.ne']; linarith)]; exact hphi ζ)
    (fun ζ ↦ by rw [ellipticDnS_apply, ellipticDnU_apply]; congr 2; field_simp [hm₀.ne'])
    (fun ζ ↦ by rw [ellipticDnLProfile_apply, ellipticDnU_apply]; field_simp [hm₀.ne'])
/-- Local classical YON solution theorem for repaired Jacobi `dn` on the positivity locus. -/
theorem isYONSolveOn_ellipticDn {σ α β V a b z₀ m φ₀ : ℝ} (hσ : σ ^ 2 = 1) (hα : α ≠ 0)
    (hV : V ≠ 0) (ha : a ≠ 0) (hm₀ : 0 < m) (hm₁ : m ≤ 1)
    (hdom : |b / (α * a)| ≤ 2 * √(1 - m ^ 2) / m ∨ 2 / m ≤ |b / (α * a)|) :
    IsYONSolveOn α β (ellipticDnSField σ α β V a b z₀ m φ₀) (ellipticDnL α β V a z₀ m)
      {p : ℝ × ℝ | 0 < V * (m * b + 2 * α * a * jacobiDnExt m (a / m * (p.1 - V * p.2 - z₀)))} :=
  isYONSolveOn_iff.mpr fun _ hp ↦ isYONSolveAt_ellipticDn_of_pos hσ hα hV hm₀
    (ellipticDnDisc_nonneg_of_domain hα ha hm₀ hm₁ hdom)
    (hasDerivAt_ellipticDnPhi hα ha hm₀ hm₁ hdom) hp
private lemma dn_radicand_pos {α V a b m z₀ : ℝ} (hVa : 0 < α * V * a) (hm₀ : 0 < m)
    (hm₁ : m ≤ 1) (hdom : (-2 * √(1 - m ^ 2) / m < b / (α * a) ∧
      b / (α * a) ≤ 2 * √(1 - m ^ 2) / m) ∨ 2 / m ≤ b / (α * a)) (z : ℝ) :
    0 < V * (m * b + 2 * α * a * jacobiDnExt m (a / m * (z - z₀))) := by
  obtain ⟨hα, _, ha⟩ := nz3 hVa
  have hdn := jacobiDnExt_bounds hm₀.le hm₁ (a / m * (z - z₀))
  rw [show V * (m * b + 2 * α * a * jacobiDnExt m (a / m * (z - z₀))) =
    (α * V * a) * (m * (b / (α * a)) + 2 * jacobiDnExt m (a / m * (z - z₀))) by
    field_simp [hα, ha]]; refine mul_pos hVa ?_
  rcases hdom with ⟨hlo, _⟩ | hge
  · have hm_lt : -2 * √(1 - m ^ 2) < m * (b / (α * a)) :=
      (mul_lt_mul_of_pos_left hlo hm₀).trans_eq' (by field_simp [hm₀.ne'])
    linarith [hdn.1]
  · have hm_le : 2 ≤ m * (b / (α * a)) :=
      (mul_le_mul_of_nonneg_left hge hm₀.le).trans_eq' (by field_simp [hm₀.ne'])
    linarith [hdn.1, Real.sqrt_nonneg (1 - m ^ 2)]
/-- Global classical YON solution theorem for the repaired Jacobi `dn` family on `ℝ × ℝ`. -/
theorem isYONSolve_ellipticDn {σ α β V a b z₀ m φ₀ : ℝ} (hσ : σ ^ 2 = 1) (hα : α ≠ 0)
    (hVa : 0 < α * V * a) (hm₀ : 0 < m) (hm₁ : m ≤ 1)
    (hdom : (-2 * √(1 - m ^ 2) / m < b / (α * a) ∧ b / (α * a) ≤ 2 * √(1 - m ^ 2) / m) ∨
      2 / m ≤ b / (α * a)) :
    IsYONSolve α β (ellipticDnSField σ α β V a b z₀ m φ₀) (ellipticDnL α β V a z₀ m) := by
  obtain ⟨_, hV, ha⟩ := nz3 hVa
  have hdom_abs : |b / (α * a)| ≤ 2 * √(1 - m ^ 2) / m ∨ 2 / m ≤ |b / (α * a)| :=
    hdom.imp (fun ⟨_, hhi⟩ ↦ abs_le.mpr
      ⟨by linarith [show -2 * √(1 - m ^ 2) / m = -(2 * √(1 - m ^ 2) / m) by ring], hhi⟩)
      fun hge ↦ hge.trans (le_abs_self _)
  exact isYONSolve_iff.mpr fun x t ↦ isYONSolveAt_ellipticDn_of_pos hσ hα hV hm₀
    (ellipticDnDisc_nonneg_of_domain hα ha hm₀ hm₁ hdom_abs)
    (hasDerivAt_ellipticDnPhi hα ha hm₀ hm₁ hdom_abs) (dn_radicand_pos hVa hm₀ hm₁ hdom _)
/-- Global classical YON solution theorem under the sufficient `dn` parameter condition. -/
theorem isYONSolve_ellipticDn_of_paper_cond {σ α β V a b z₀ m φ₀ : ℝ} (hσ : σ ^ 2 = 1)
    (hα : α ≠ 0) (hVa : 0 < α * V * a) (hm₀ : 0 < m) (hm₁ : m ≤ 1)
    (hpaper : (2 * √((1 - m) / m ^ 2) ≤ b / (α * a) ∧ b / (α * a) ≤ 2 * √((1 - m ^ 2) / m ^ 2)) ∨
      b / (α * a) = -2 * √((1 - m) / m ^ 2) ∨ b / (α * a) = 2 / m) :
    IsYONSolve α β (ellipticDnSField σ α β V a b z₀ m φ₀) (ellipticDnL α β V a z₀ m) := by
  rcases hm₁.lt_or_eq with hm_lt | rfl
  · exact isYONSolve_ellipticDn hσ hα hVa hm₀ hm₁
      (ellipticDn_paper_cond_imp_strict_domain hm₀ hm_lt hpaper)
  · obtain ⟨_, hV, ha⟩ := nz3 hVa
    have hdom := ellipticDn_paper_cond_imp_domain one_pos le_rfl hpaper; norm_num at hpaper
    have h02 : b = 0 ∨ b / (α * a) = 2 := hpaper.elim
      (fun h ↦ Or.inl ((div_eq_zero_iff.mp (by linarith)).resolve_right (mul_ne_zero hα ha)))
      fun h ↦ h.imp (fun h0 ↦ by simp only [hα, ha, or_false] at h0; exact h0) id
    rcases h02 with rfl | h2
    · refine isYONSolve_iff.mpr fun x t ↦ isYONSolveAt_ellipticDn_of_pos hσ hα hV one_pos
        (ellipticDnDisc_nonneg_of_domain hα ha one_pos le_rfl hdom)
        (hasDerivAt_ellipticDnPhi hα ha one_pos le_rfl hdom) ?_
      rw [mul_zero, zero_add, div_one, jacobiDnExt_one_modulus]; exact cosh_radicand_pos hVa _
    · exact isYONSolve_ellipticDn hσ hα hVa one_pos le_rfl (Or.inr (by linarith))

/-- Exact modulus of `ellipticDnSField`. -/
theorem norm_ellipticDnSField_eq (σ α β V a b z₀ m φ₀ x t : ℝ) :
    ‖ellipticDnSField σ α β V a b z₀ m φ₀ x t‖ = ellipticDnS α V a b z₀ m (x - V * t) := by
  rw [ellipticDnSField_def]; exact norm_travellingS_nonneg (by rw [ellipticDnS_apply]; positivity)
/-- Squared modulus of `ellipticDnSField` when the radicand is nonnegative. -/
theorem norm_ellipticDnSField_sq_eq {σ α β V a b z₀ m φ₀ x t : ℝ} (hm : 0 ≤ m)
    (hnn : 0 ≤ V * (m * b + 2 * α * a * jacobiDnExt m (a / m * (x - V * t - z₀)))) :
    ‖ellipticDnSField σ α β V a b z₀ m φ₀ x t‖ ^ 2 =
      V * (m * b + 2 * α * a * jacobiDnExt m (a / m * (x - V * t - z₀))) / (4 * m * α ^ 2) := by
  rw [norm_ellipticDnSField_eq, ellipticDnS_apply, mul_pow,
    Real.sq_sqrt (div_nonneg hnn (mul_nonneg hm (sq_nonneg α)))]; ring
/-- Repaired envelope bounds on `‖ellipticDnSField‖ ^ 2` for `0 < m ≤ 1`. -/
theorem norm_ellipticDnSField_sq_mem_Icc {σ α β V a b z₀ m φ₀ x t : ℝ} (hm₀ : 0 < m)
    (hm₁ : m ≤ 1)
    (hnn : 0 ≤ V * (m * b + 2 * α * a * jacobiDnExt m (a / m * (x - V * t - z₀)))) :
    ‖ellipticDnSField σ α β V a b z₀ m φ₀ x t‖ ^ 2 ∈ Set.Icc
      (min (V * (m * b + 2 * α * a * √(1 - m ^ 2)) / (4 * m * α ^ 2))
        (V * (m * b + 2 * α * a) / (4 * m * α ^ 2)))
      (max (V * (m * b + 2 * α * a * √(1 - m ^ 2)) / (4 * m * α ^ 2))
        (V * (m * b + 2 * α * a) / (4 * m * α ^ 2))) := by
  rw [norm_ellipticDnSField_sq_eq hm₀.le hnn]
  convert linear_mem_Icc_min_max (A := V * (m * b) / (4 * m * α ^ 2))
    (B := 2 * V * α * a / (4 * m * α ^ 2))
    (jacobiDnExt_bounds hm₀.le hm₁ (a / m * (x - V * t - z₀))) using 3 <;> ring
/-- Repaired envelope bounds on `‖ellipticDnSField‖` for `0 < m ≤ 1`. -/
theorem norm_ellipticDnSField_mem_Icc {σ α β V a b z₀ m φ₀ x t : ℝ} (hm₀ : 0 < m) (hm₁ : m ≤ 1)
    (hnn : 0 ≤ V * (m * b + 2 * α * a * jacobiDnExt m (a / m * (x - V * t - z₀)))) :
    ‖ellipticDnSField σ α β V a b z₀ m φ₀ x t‖ ∈ Set.Icc
      (min ((1 / 2) * √(V * (m * b + 2 * α * a * √(1 - m ^ 2)) / (m * α ^ 2)))
        ((1 / 2) * √(V * (m * b + 2 * α * a) / (m * α ^ 2))))
      (max ((1 / 2) * √(V * (m * b + 2 * α * a * √(1 - m ^ 2)) / (m * α ^ 2)))
        ((1 / 2) * √(V * (m * b + 2 * α * a) / (m * α ^ 2)))) :=
  half_sqrt_mem_Icc_of_sq (norm_nonneg _)
    (by convert norm_ellipticDnSField_sq_mem_Icc hm₀ hm₁ hnn using 3 <;> ring)
/-- Repaired envelope bounds on `ellipticDnL` for `0 < m ≤ 1`. -/
theorem ellipticDnL_mem_Icc {α β V a z₀ m : ℝ} (hm₀ : 0 < m) (hm₁ : m ≤ 1) (x t : ℝ) :
    ellipticDnL α β V a z₀ m x t ∈
      Set.Icc (min ((m * (β - α * V) - 2 * α * a) / (2 * m * α ^ 2))
          ((m * (β - α * V) - 2 * α * a * √(1 - m ^ 2)) / (2 * m * α ^ 2)))
        (max ((m * (β - α * V) - 2 * α * a) / (2 * m * α ^ 2))
          ((m * (β - α * V) - 2 * α * a * √(1 - m ^ 2)) / (2 * m * α ^ 2))) := by
  rw [ellipticDnL_apply]
  have h := linear_mem_Icc_min_max (A := m * (β - α * V) / (2 * m * α ^ 2))
    (B := -(2 * α * a) / (2 * m * α ^ 2))
    (jacobiDnExt_bounds hm₀.le hm₁ (a / m * (x - V * t - z₀)))
  rw [min_comm, max_comm] at h; convert h using 3 <;> ring
/-- Attainment of `dn = 1` and `dn = √(1 - m²)` extrema (`0 < m < 1`, `a ≠ 0`). -/
theorem ellipticDn_extrema {σ α β V a b z₀ m φ₀ t : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (ha : a ≠ 0) :
    let x₁ := z₀ + V * t; let x₂ := z₀ + m * legendreK m / a + V * t
    ‖ellipticDnSField σ α β V a b z₀ m φ₀ x₁ t‖ =
        (1 / 2) * √(V * (m * b + 2 * α * a) / (m * α ^ 2)) ∧
      ‖ellipticDnSField σ α β V a b z₀ m φ₀ x₂ t‖ =
        (1 / 2) * √(V * (m * b + 2 * α * a * √(1 - m ^ 2)) / (m * α ^ 2)) ∧
      ellipticDnL α β V a z₀ m x₁ t = (m * (β - α * V) - 2 * α * a) / (2 * m * α ^ 2) ∧
      ellipticDnL α β V a z₀ m x₂ t =
        (m * (β - α * V) - 2 * α * a * √(1 - m ^ 2)) / (2 * m * α ^ 2) := by
  have hm2 : m ^ 2 < 1 := by nlinarith
  have h1 : jacobiDnExt m (a / m * (z₀ + V * t - V * t - z₀)) = 1 := by simp [jacobiDnExt_zero]
  have h2 : jacobiDnExt m (a / m * (z₀ + m * legendreK m / a + V * t - V * t - z₀)) =
      √(1 - m ^ 2) := by
    rw [show a / m * (z₀ + m * legendreK m / a + V * t - V * t - z₀) = legendreK m by
      field_simp [ha, hm₀.ne']; ring, jacobiDnExt_of_sq_lt_one hm2, jacobiDn_legendreK hm2]
  exact ⟨by rw [norm_ellipticDnSField_eq, ellipticDnS_apply, h1, mul_one],
    by rw [norm_ellipticDnSField_eq, ellipticDnS_apply, h2],
    by rw [ellipticDnL_apply, h1, mul_one], by rw [ellipticDnL_apply, h2]⟩
/-- Repaired peak-to-peak swing amplitude of `‖ellipticDnSField‖ ^ 2`. -/
theorem ellipticDnSField_norm_sq_amplitude {α V a b m : ℝ} (hα : α ≠ 0) (hm : m ≠ 0) :
    max (V * (m * b + 2 * α * a * √(1 - m ^ 2)) / (4 * m * α ^ 2))
        (V * (m * b + 2 * α * a) / (4 * m * α ^ 2)) -
      min (V * (m * b + 2 * α * a * √(1 - m ^ 2)) / (4 * m * α ^ 2))
        (V * (m * b + 2 * α * a) / (4 * m * α ^ 2)) =
      |V * a * (1 - √(1 - m ^ 2)) / (2 * m * α)| := by
  rw [max_sub_min_eq_abs, show V * (m * b + 2 * α * a * √(1 - m ^ 2)) / (4 * m * α ^ 2) -
    V * (m * b + 2 * α * a) / (4 * m * α ^ 2) = -(V * a * (1 - √(1 - m ^ 2)) / (2 * m * α)) by
    field_simp [hα, hm]; ring, abs_neg]
/-- Repaired peak-to-peak swing amplitude of `ellipticDnL`. -/
theorem ellipticDnL_amplitude {α β V a m : ℝ} (hα : α ≠ 0) (hm : m ≠ 0) :
    max ((m * (β - α * V) - 2 * α * a) / (2 * m * α ^ 2))
        ((m * (β - α * V) - 2 * α * a * √(1 - m ^ 2)) / (2 * m * α ^ 2)) -
      min ((m * (β - α * V) - 2 * α * a) / (2 * m * α ^ 2))
        ((m * (β - α * V) - 2 * α * a * √(1 - m ^ 2)) / (2 * m * α ^ 2)) =
      |a * (1 - √(1 - m ^ 2)) / (m * α)| := by
  rw [max_sub_min_eq_abs, show (m * (β - α * V) - 2 * α * a) / (2 * m * α ^ 2) -
    (m * (β - α * V) - 2 * α * a * √(1 - m ^ 2)) / (2 * m * α ^ 2) =
    -(a * (1 - √(1 - m ^ 2)) / (m * α)) by field_simp [hα, hm]; ring, abs_neg]

private lemma jacobiDnExt_periodic_of_sq_lt_one {m : ℝ} (hm₀ : 0 ≤ m) (hm₁ : m < 1) :
    Function.Periodic (jacobiDnExt m) (2 * legendreK m) := fun u ↦ by
  have h : m ^ 2 < 1 := by nlinarith
  simp only [jacobiDnExt_of_sq_lt_one h]; exact jacobiDn_periodic h u
private lemma per_dn_x {γ : Type*} (g : ℝ → γ) {V t z₀ m a : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (ha : a ≠ 0) : Function.Periodic (fun x ↦ g (jacobiDnExt m (a / m * (x - V * t - z₀))))
      |2 * m * legendreK m / a| := by
  rw [show 2 * m * legendreK m / a = 2 * legendreK m / (a / m) by field_simp [ha, hm₀.ne']]
  exact per_x g (jacobiDnExt_periodic_of_sq_lt_one hm₀.le hm₁) (div_ne_zero ha hm₀.ne')
private lemma per_dn_t {γ : Type*} (g : ℝ → γ) {V x z₀ m a : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (ha : a ≠ 0) (hV : V ≠ 0) : Function.Periodic (fun t ↦ g (jacobiDnExt m
      (a / m * (x - V * t - z₀)))) |2 * m * legendreK m / (a * V)| := by
  rw [show 2 * m * legendreK m / (a * V) = 2 * legendreK m / (a / m * V) by
    field_simp [ha, hV, hm₀.ne']]
  exact per_t g (jacobiDnExt_periodic_of_sq_lt_one hm₀.le hm₁) (div_ne_zero ha hm₀.ne') hV
/-- Repaired spatial period `|2 m K(m) / a|` of `‖ellipticDnSField‖`. -/
theorem periodic_norm_ellipticDnSField_x {σ α β V a b z₀ m φ₀ t : ℝ} (hm₀ : 0 < m)
    (hm₁ : m < 1) (ha : a ≠ 0) : Function.Periodic
      (fun x ↦ ‖ellipticDnSField σ α β V a b z₀ m φ₀ x t‖) |2 * m * legendreK m / a| := by
  simp_rw [norm_ellipticDnSField_eq, ellipticDnS_apply]
  exact per_dn_x (fun u ↦ (1 / 2) * √(V * (m * b + 2 * α * a * u) / (m * α ^ 2))) hm₀ hm₁ ha
/-- Repaired temporal period `|2 m K(m) / (a V)|` of `‖ellipticDnSField‖`. -/
theorem periodic_norm_ellipticDnSField_t {σ α β V a b z₀ m φ₀ x : ℝ} (hm₀ : 0 < m)
    (hm₁ : m < 1) (ha : a ≠ 0) (hV : V ≠ 0) : Function.Periodic
      (fun t ↦ ‖ellipticDnSField σ α β V a b z₀ m φ₀ x t‖) |2 * m * legendreK m / (a * V)| := by
  simp_rw [norm_ellipticDnSField_eq, ellipticDnS_apply]
  exact per_dn_t (fun u ↦ (1 / 2) * √(V * (m * b + 2 * α * a * u) / (m * α ^ 2))) hm₀ hm₁ ha hV
/-- Repaired spatial period `|2 m K(m) / a|` of `ellipticDnL`. -/
theorem periodic_ellipticDnL_x {α β V a z₀ m t : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (ha : a ≠ 0) :
    Function.Periodic (fun x ↦ ellipticDnL α β V a z₀ m x t) |2 * m * legendreK m / a| := by
  simp_rw [ellipticDnL_apply]
  exact per_dn_x (fun u ↦ (m * (β - α * V) - 2 * α * a * u) / (2 * m * α ^ 2)) hm₀ hm₁ ha
/-- Repaired temporal period `|2 m K(m) / (a V)|` of `ellipticDnL`. -/
theorem periodic_ellipticDnL_t {α β V a z₀ m x : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (ha : a ≠ 0)
    (hV : V ≠ 0) :
    Function.Periodic (fun t ↦ ellipticDnL α β V a z₀ m x t) |2 * m * legendreK m / (a * V)| := by
  simp_rw [ellipticDnL_apply]
  exact per_dn_t (fun u ↦ (m * (β - α * V) - 2 * α * a * u) / (2 * m * α ^ 2)) hm₀ hm₁ ha hV
/-- Repaired travelling-variable period `|2 m K(m) / a|` of `ellipticDnPhiDeriv`. -/
theorem periodic_ellipticDnPhiDeriv {σ α V a b z₀ m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (ha : a ≠ 0) :
    Function.Periodic (ellipticDnPhiDeriv σ α V a b z₀ m) |2 * m * legendreK m / a| := by
  simpa only [ellipticDnPhiDeriv_def, zero_mul, sub_zero] using per_dn_x (V := 0) (t := 0)
    (z₀ := z₀) (fun u ↦ 1 / (4 * m * α) * (2 * V * m * α + m * b + 2 * α * a * u +
      σ * √(ellipticDnDisc α b a m) / (2 * α * a * u + m * b))) hm₀ hm₁ ha
/-- Repaired spatial period `|2 m K(m) / a|` of `(x, t) ↦ ellipticDnPhiDeriv ... (x - V t)`. -/
theorem periodic_ellipticDnPhiDeriv_x {σ α V a b z₀ m t : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (ha : a ≠ 0) : Function.Periodic (fun x ↦ ellipticDnPhiDeriv σ α V a b z₀ m (x - V * t))
      |2 * m * legendreK m / a| := (periodic_ellipticDnPhiDeriv hm₀ hm₁ ha).sub_const (V * t)
/-- Repaired temporal period `|2 m K(m) / (a V)|` of `ellipticDnPhiDeriv ... (x - V t)`. -/
theorem periodic_ellipticDnPhiDeriv_t {σ α V a b z₀ m x : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (ha : a ≠ 0) (hV : V ≠ 0) : Function.Periodic
      (fun t ↦ ellipticDnPhiDeriv σ α V a b z₀ m (x - V * t)) |2 * m * legendreK m / (a * V)| :=
  per_trav_t _ (periodic_ellipticDnPhiDeriv hm₀ hm₁ ha) hV
/-- Concrete witness (`α = 1, β = 1, V = 2, a = 3, b = 9, z₀ = -2, m = 1/2`) for `dn` YON. -/
theorem fig2_ellipticDn_isYONSolve {σ φ₀ : ℝ} (hσ : σ ^ 2 = 1) :
    IsYONSolve 1 1 (ellipticDnSField σ 1 1 2 3 9 (-2) (1 / 2) φ₀)
      (ellipticDnL 1 1 2 3 (-2) (1 / 2)) := by
  refine isYONSolve_ellipticDn (α := 1) (β := 1) (V := 2) (a := 3) (b := 9) (z₀ := -2)
    (m := 1 / 2) hσ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl ?_)
  have hsq : √(1 - (1 / 2 : ℝ) ^ 2) ^ 2 = 3 / 4 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hnn := Real.sqrt_nonneg (1 - (1 / 2 : ℝ) ^ 2); exact ⟨by nlinarith, by nlinarith⟩

end Papers.arxiv_2207_02499
