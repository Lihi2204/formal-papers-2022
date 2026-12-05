module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammed Olawale Fatoyinbo, David J. W.
   Simpson, "A synopsis of the non-invertible, two-dimensional, border-collision normal form
   with applications to power converters", arXiv:2210.14445 (v1),
   https://arxiv.org/abs/2210.14445, DOI: https://doi.org/10.1142/S0218127423300197. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14445.BoostConverter

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Deane's Boost Converter Parameters, Grazing Cycle, and Interval Taylor Certificates

This module builds the Section 5 (`\ref{sec:powerConverters}`) parameter family and certified
rational interval arithmetic infrastructure for Deane's boost converter circuit
(`\eqref{eq:powerConverterParameters}`):

1. **Parameter family & grazing `RR`-cycle**: `deaneBoostParamsWithR`, `deaneParamsAt`, exact
   linear system `grazingSystemDet`, `grazingIref`, `grazingV0`, `grazing_cycle_iff`,
   `grazing_cycle_isPeriodicPt_iff`, and `grazing_cycle_isPeriodicPt`.
2. **Certified rational Taylor enclosures**: alternating Taylor bounds `exp_neg_taylor_bounds`
   and `trig_boostFreq_bounds`, interval propagation `deane_interval_enclosure_cycle` and
   `deane_interval_enclosure_traces`, and single-point / interval-box verification lemmas
   `deane_point_certified` and `deane_interval_box_certified`.

## Source correspondence

- `NoninvertibleBCNF1.tex`: Section 5, `\eqref{eq:powerConverterParameters}` and lines 932–980.
-/

noncomputable section

public section

namespace Papers.arxiv_2210_14445

open Matrix Real

/-! ### Deane's Boost Converter Parameters & Grazing Cycle
(`\eqref{eq:powerConverterParameters}`) -/

/-- Deane's boost converter parameters (`\eqref{eq:powerConverterParameters}`) as a function of
load resistance `R` (`L = 0.001`, `C = 0.000012`, `T = 0.0001`, `V_I = 10`). -/
def deaneBoostParamsWithR (R : ℝ) (hR : 0 < R)
    (hUnder : 0 < 1 / ((1 / 1000 : ℝ) * (3 / 250000)) - (1 / (2 * R * (3 / 250000))) ^ 2) :
    BoostConverter where
  R := R
  L := 1 / 1000
  C := 3 / 250000
  T := 1 / 10000
  VI := 10
  hR := hR
  hL := by norm_num
  hC := by norm_num
  hT := by norm_num
  hVI := by norm_num
  hUnder := hUnder

/-- Underdamped oscillatory condition `1 / (L C) > (1 / (2 R C))^2` holds for all `R ≥ 15`. -/
theorem deaneUnderdamped_of_ge_fifteen {R : ℝ} (hR : 15 ≤ R) :
    0 < 1 / ((1 / 1000 : ℝ) * (3 / 250000)) - (1 / (2 * R * (3 / 250000))) ^ 2 := by
  have h1 : 1 / (2 * R * (3 / 250000)) ≤ 1 / (2 * 15 * (3 / 250000)) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h0 : 0 ≤ 1 / (2 * R * (3 / 250000)) := by positivity
  nlinarith

/-- Deane's boost converter parameters specialized to any load resistance `R ≥ 15`. -/
def deaneParamsAt (R : ℝ) (hR : 15 ≤ R) : BoostConverter :=
  deaneBoostParamsWithR R (by linarith) (deaneUnderdamped_of_ge_fifteen hR)

@[simp]
lemma deaneParamsAt_R (R : ℝ) (hR : 15 ≤ R) : (deaneParamsAt R hR).R = R := by
  delta deaneParamsAt deaneBoostParamsWithR; rfl

@[simp]
lemma deaneParamsAt_L (R : ℝ) (hR : 15 ≤ R) : (deaneParamsAt R hR).L = 1 / 1000 := by
  delta deaneParamsAt deaneBoostParamsWithR; rfl

@[simp]
lemma deaneParamsAt_C (R : ℝ) (hR : 15 ≤ R) : (deaneParamsAt R hR).C = 3 / 250000 := by
  delta deaneParamsAt deaneBoostParamsWithR; rfl

@[simp]
lemma deaneParamsAt_T (R : ℝ) (hR : 15 ≤ R) : (deaneParamsAt R hR).T = 1 / 10000 := by
  delta deaneParamsAt deaneBoostParamsWithR; rfl

@[simp]
lemma deaneParamsAt_VI (R : ℝ) (hR : 15 ≤ R) : (deaneParamsAt R hR).VI = 10 := by
  delta deaneParamsAt deaneBoostParamsWithR; rfl

/-- Determinant `Δ` of the `2 × 2` linear system determining the grazing `RR`-cycle. -/
def grazingSystemDet (P : BoostConverter) : ℝ :=
  let k := boostDamping P; let ω := boostFreq P
  let e1 := Real.exp (-k * P.T); let e2 := Real.exp (-P.T / (P.R * P.C))
  let cw := Real.cos (ω * P.T); let sw := Real.sin (ω * P.T) / ω
  let c1 := e1 * (cw + k * sw); let c2 := e1 * (1 / P.L) * sw
  let d1 := e1 * (1 / P.C) * sw; let d2 := e1 * (k * sw - cw)
  (1 - c1) * (d2 * e2 + 1) + c2 * d1 * e2

lemma grazingSystemDet_def (P : BoostConverter) :
    grazingSystemDet P =
      let k := boostDamping P; let ω := boostFreq P
      let e1 := Real.exp (-k * P.T); let e2 := Real.exp (-P.T / (P.R * P.C))
      let cw := Real.cos (ω * P.T); let sw := Real.sin (ω * P.T) / ω
      let c1 := e1 * (cw + k * sw); let c2 := e1 * (1 / P.L) * sw
      let d1 := e1 * (1 / P.C) * sw; let d2 := e1 * (k * sw - cw)
      (1 - c1) * (d2 * e2 + 1) + c2 * d1 * e2 := by
  delta grazingSystemDet; rfl

/-- Unique grazing threshold current `I_ref^*` at which `g_R(I_ref^*, v_1) = (u_th, v_0)`. -/
def grazingIref (P : BoostConverter) : ℝ :=
  let k := boostDamping P; let ω := boostFreq P
  let e1 := Real.exp (-k * P.T); let e2 := Real.exp (-P.T / (P.R * P.C))
  let cw := Real.cos (ω * P.T); let sw := Real.sin (ω * P.T) / ω
  let c1 := e1 * (cw + k * sw); let c2 := e1 * (1 / P.L) * sw
  let d1 := e1 * (1 / P.C) * sw; let d2 := e1 * (k * sw - cw)
  let B1 := (c1 - 1) * (P.VI / P.R) - c2 * P.VI - P.VI * P.T / P.L
  let B2 := d1 * (P.VI / P.R) - d2 * P.VI - P.VI
  (-B1 * (d2 * e2 + 1) + c2 * e2 * B2) / grazingSystemDet P

lemma grazingIref_def (P : BoostConverter) :
    grazingIref P =
      let k := boostDamping P; let ω := boostFreq P
      let e1 := Real.exp (-k * P.T); let e2 := Real.exp (-P.T / (P.R * P.C))
      let cw := Real.cos (ω * P.T); let sw := Real.sin (ω * P.T) / ω
      let c1 := e1 * (cw + k * sw); let c2 := e1 * (1 / P.L) * sw
      let d1 := e1 * (1 / P.C) * sw; let d2 := e1 * (k * sw - cw)
      let B1 := (c1 - 1) * (P.VI / P.R) - c2 * P.VI - P.VI * P.T / P.L
      let B2 := d1 * (P.VI / P.R) - d2 * P.VI - P.VI
      (-B1 * (d2 * e2 + 1) + c2 * e2 * B2) / grazingSystemDet P := by
  delta grazingIref; rfl

/-- Unique grazing boundary voltage `v_0^*` at which `g_R(I_ref^*, v_1) = (u_th, v_0)`. -/
def grazingV0 (P : BoostConverter) : ℝ :=
  let k := boostDamping P; let ω := boostFreq P
  let e1 := Real.exp (-k * P.T)
  let cw := Real.cos (ω * P.T); let sw := Real.sin (ω * P.T) / ω
  let c1 := e1 * (cw + k * sw); let c2 := e1 * (1 / P.L) * sw
  let d1 := e1 * (1 / P.C) * sw; let d2 := e1 * (k * sw - cw)
  let B1 := (c1 - 1) * (P.VI / P.R) - c2 * P.VI - P.VI * P.T / P.L
  let B2 := d1 * (P.VI / P.R) - d2 * P.VI - P.VI
  ((c1 - 1) * B2 - B1 * d1) / grazingSystemDet P

lemma grazingV0_def (P : BoostConverter) :
    grazingV0 P =
      let k := boostDamping P; let ω := boostFreq P
      let e1 := Real.exp (-k * P.T)
      let cw := Real.cos (ω * P.T); let sw := Real.sin (ω * P.T) / ω
      let c1 := e1 * (cw + k * sw); let c2 := e1 * (1 / P.L) * sw
      let d1 := e1 * (1 / P.C) * sw; let d2 := e1 * (k * sw - cw)
      let B1 := (c1 - 1) * (P.VI / P.R) - c2 * P.VI - P.VI * P.T / P.L
      let B2 := d1 * (P.VI / P.R) - d2 * P.VI - P.VI
      ((c1 - 1) * B2 - B1 * d1) / grazingSystemDet P := by
  delta grazingV0; rfl

/-- Existence and uniqueness of the grazing `RR`-cycle (`g_R(I_ref, v_1) = (u_th, v_0)` and
`g_R(u_th, v_0) = (I_ref, v_1)`) whenever `grazingSystemDet P ≠ 0`. -/
theorem grazing_cycle_iff (P : BoostConverter) (hΔ : grazingSystemDet P ≠ 0)
    (Iref v0 : ℝ) :
    boostMapRight P Iref Iref (Real.exp (-P.T / (P.R * P.C)) * v0) =
      (boostThreshold P Iref, v0) ↔
    Iref = grazingIref P ∧ v0 = grazingV0 P := by
  have htsw0 : boostSwitchTime P Iref Iref = 0 := by rw [boostSwitchTime_def]; ring
  rw [boostMapRight_def, boostThreshold_def]
  dsimp only
  rw [htsw0, sub_zero, mul_zero, Real.exp_zero, one_mul, Prod.mk.injEq]
  set e1 := Real.exp (-boostDamping P * P.T)
  set e2 := Real.exp (-P.T / (P.R * P.C))
  set cw := Real.cos (boostFreq P * P.T)
  set sw := Real.sin (boostFreq P * P.T) / boostFreq P
  set c1 := e1 * (cw + boostDamping P * sw)
  set c2 := e1 * (1 / P.L) * sw
  set d1 := e1 * (1 / P.C) * sw
  set d2 := e1 * (boostDamping P * sw - cw)
  set B1 := (c1 - 1) * (P.VI / P.R) - c2 * P.VI - P.VI * P.T / P.L
  set B2 := d1 * (P.VI / P.R) - d2 * P.VI - P.VI
  set Δ := (1 - c1) * (d2 * e2 + 1) + c2 * d1 * e2
  have hΔ_eq : grazingSystemDet P = Δ := by rw [grazingSystemDet_def]
  have hΔ' : Δ ≠ 0 := hΔ_eq ▸ hΔ
  have hI_eq : grazingIref P = (-B1 * (d2 * e2 + 1) + c2 * e2 * B2) / Δ := by
    rw [grazingIref_def, hΔ_eq]
  have hv_eq : grazingV0 P = ((c1 - 1) * B2 - B1 * d1) / Δ := by
    rw [grazingV0_def, hΔ_eq]
  rw [hI_eq, hv_eq]
  have heq1 : e1 * ((Iref - P.VI / P.R) * cw +
      1 / (boostFreq P * P.L) * (P.VI - e2 * v0 + boostDamping P * P.L * (Iref - P.VI / P.R)) *
        Real.sin (boostFreq P * P.T)) + P.VI / P.R = Iref - P.VI * P.T / P.L ↔
      (c1 - 1) * Iref - c2 * e2 * v0 = B1 := by
    have hL : P.L ≠ 0 := P.hL.ne'
    have hω : boostFreq P ≠ 0 := (boostFreq_pos P).ne'
    have hlhs : e1 * ((Iref - P.VI / P.R) * cw +
        1 / (boostFreq P * P.L) * (P.VI - e2 * v0 + boostDamping P * P.L * (Iref - P.VI / P.R)) *
          Real.sin (boostFreq P * P.T)) + P.VI / P.R =
        c1 * (Iref - P.VI / P.R) + c2 * (P.VI - e2 * v0) + P.VI / P.R := by
      dsimp only [c1, c2, sw]; field_simp; ring
    rw [hlhs]
    dsimp only [B1]
    constructor <;> intro h <;> linarith
  have heq2 : e1 * (1 / (boostFreq P * P.C) * (Iref - P.VI / P.R) * Real.sin (boostFreq P * P.T) +
      (P.VI - e2 * v0) * (boostDamping P / boostFreq P * Real.sin (boostFreq P * P.T) - cw)) +
      P.VI = v0 ↔
      d1 * Iref - (d2 * e2 + 1) * v0 = B2 := by
    have hC : P.C ≠ 0 := P.hC.ne'
    have hω : boostFreq P ≠ 0 := (boostFreq_pos P).ne'
    have hlhs : e1 * (1 / (boostFreq P * P.C) * (Iref - P.VI / P.R) * Real.sin (boostFreq P * P.T) +
        (P.VI - e2 * v0) * (boostDamping P / boostFreq P * Real.sin (boostFreq P * P.T) - cw)) +
        P.VI =
        d1 * (Iref - P.VI / P.R) + d2 * (P.VI - e2 * v0) + P.VI := by
      dsimp only [d1, d2, sw]; field_simp
    rw [hlhs]
    dsimp only [B2]
    constructor <;> intro h <;> linarith
  rw [heq1, heq2]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff hΔ']
      calc Iref * Δ = -(d2 * e2 + 1) * ((c1 - 1) * Iref - c2 * e2 * v0) +
            c2 * e2 * (d1 * Iref - (d2 * e2 + 1) * v0) := by dsimp only [Δ]; ring
        _ = -B1 * (d2 * e2 + 1) + c2 * e2 * B2 := by rw [h1, h2]; ring
    · rw [eq_div_iff hΔ']
      calc v0 * Δ = (c1 - 1) * (d1 * Iref - (d2 * e2 + 1) * v0) -
            d1 * ((c1 - 1) * Iref - c2 * e2 * v0) := by dsimp only [Δ]; ring
        _ = (c1 - 1) * B2 - B1 * d1 := by rw [h1, h2]; ring
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · calc (c1 - 1) * ((-B1 * (d2 * e2 + 1) + c2 * e2 * B2) / Δ) -
            c2 * e2 * (((c1 - 1) * B2 - B1 * d1) / Δ)
          = (B1 * Δ) / Δ := by dsimp only [Δ]; ring
        _ = B1 := mul_div_cancel_right₀ B1 hΔ'
    · calc d1 * ((-B1 * (d2 * e2 + 1) + c2 * e2 * B2) / Δ) -
            (d2 * e2 + 1) * (((c1 - 1) * B2 - B1 * d1) / Δ)
          = (B2 * Δ) / Δ := by dsimp only [Δ]; ring
        _ = B2 := mul_div_cancel_right₀ B2 hΔ'

/-- The grazing point `(u_th(I_ref), v_0)` is a genuine period-2 point of the full
stroboscopic map `boostStroboscopicMap P Iref` (with `u_th < I_ref` and not a fixed point)
if and only if `(I_ref, v_0) = (grazingIref P, grazingV0 P)`. -/
theorem grazing_cycle_isPeriodicPt_iff (P : BoostConverter)
    (hΔ : grazingSystemDet P ≠ 0) (Iref v0 : ℝ) :
    (boostThreshold P Iref < Iref ∧
      Function.IsPeriodicPt (boostStroboscopicMap P Iref) 2 (boostThreshold P Iref, v0) ∧
      ¬ Function.IsFixedPt (boostStroboscopicMap P Iref) (boostThreshold P Iref, v0)) ↔
    Iref = grazingIref P ∧ v0 = grazingV0 P := by
  have hlt := boostThreshold_lt_Iref P Iref
  have hper := isPeriodicPt_boostStroboscopicMap_two_threshold_iff P Iref v0
  have hgr := grazing_cycle_iff P hΔ Iref v0
  constructor
  · rintro ⟨_, h2, hnf⟩
    exact hgr.mp (hper.mp ⟨h2, hnf⟩)
  · intro h
    have ⟨h2, hnf⟩ := hper.mpr (hgr.mpr h)
    exact ⟨hlt, h2, hnf⟩

/-- At `(grazingIref P, grazingV0 P)`, the grazing point `(u_th, v_0)` and `(I_ref, v_1)` form a
strictly period-2 `RR`-cycle of `boostStroboscopicMap P (grazingIref P)`. -/
theorem grazing_cycle_isPeriodicPt (P : BoostConverter) (hΔ : grazingSystemDet P ≠ 0) :
    let Iref := grazingIref P
    let v0 := grazingV0 P
    boostThreshold P Iref < Iref ∧
    boostMapRight P Iref Iref (Real.exp (-P.T / (P.R * P.C)) * v0) =
      (boostThreshold P Iref, v0) ∧
    boostStroboscopicMap P Iref (boostThreshold P Iref, v0) =
      (Iref, Real.exp (-P.T / (P.R * P.C)) * v0) ∧
    boostStroboscopicMap P Iref (Iref, Real.exp (-P.T / (P.R * P.C)) * v0) =
      (boostThreshold P Iref, v0) ∧
    Function.IsPeriodicPt (boostStroboscopicMap P Iref) 2 (boostThreshold P Iref, v0) ∧
    ¬ Function.IsFixedPt (boostStroboscopicMap P Iref) (boostThreshold P Iref, v0) := by
  intro Iref v0
  have hper := (grazing_cycle_isPeriodicPt_iff P hΔ Iref v0).mpr ⟨rfl, rfl⟩
  have hgr := (grazing_cycle_iff P hΔ Iref v0).mpr ⟨rfl, rfl⟩
  refine ⟨hper.1, hgr, boostStroboscopicMap_at_threshold P Iref v0, ?_, hper.2.1, hper.2.2⟩
  rw [boostStroboscopicMap_at_Iref, hgr]

/-! ### Certified Rational Taylor Enclosures -/

/-- Helper for alternating Taylor polynomial inequalities on `[0, ∞)`. -/
private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf0 : 0 ≤ f 0)
    (hf : ∀ x ≥ 0, HasDerivAt f (f' x) x) (hf' : ∀ x ≥ 0, 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hcont : ContinuousOn f (Set.Ici 0) := fun y hy ↦ (hf y hy).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont
      (fun y hy ↦ (hf y (le_of_lt (by simpa [interior_Ici] using hy))).hasDerivWithinAt)
      (fun y hy ↦ hf' y (le_of_lt (by simpa [interior_Ici] using hy)))
  exact le_trans hf0 (hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx)

private lemma hasDerivAt_monom : ∀ (n : ℕ) (s : ℝ),
    HasDerivAt (fun x : ℝ ↦ x ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * s ^ n) s
  | 0, s => by simpa using hasDerivAt_id' s
  | n + 1, s => by
    have hd := (hasDerivAt_monom n s).mul (hasDerivAt_id' s)
    convert hd using 1
    · ext x; dsimp only [Pi.mul_apply]; ring
    · push_cast; ring

private lemma hasDerivAt_pow_div (n : ℕ) (c s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ (n + 1) / c) (((n + 1 : ℕ) : ℝ) * s ^ n / c) s :=
  (hasDerivAt_monom n s).div_const c

private lemma hasDerivAt_exp_neg (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
  simpa using ((hasDerivAt_id' s).neg.exp)

private noncomputable def expAltSum : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => expAltSum n x + (-1 : ℝ) ^ n * x ^ n / (Nat.factorial n : ℝ)

private lemma hasDerivAt_expAltSum : ∀ (n : ℕ) (s : ℝ),
    HasDerivAt (expAltSum (n + 1)) (-expAltSum n s) s
  | 0, s => by
    have h : expAltSum 1 = fun _ ↦ 1 := by ext x; simp [expAltSum]
    rw [h]; simpa [expAltSum] using hasDerivAt_const s (1 : ℝ)
  | n + 1, s => by
    have ih := hasDerivAt_expAltSum n s
    have hterm : HasDerivAt
        (fun x : ℝ ↦ (-1 : ℝ) ^ (n + 1) * x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
        (-((-1 : ℝ) ^ n * s ^ n / (Nat.factorial n : ℝ))) s := by
      have hd :=
        (hasDerivAt_pow_div n (Nat.factorial (n + 1) : ℝ) s).const_mul ((-1 : ℝ) ^ (n + 1))
      convert hd using 1
      · ext x; simp [mul_div_assoc]
      · have hfac : (Nat.factorial (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        rw [hfac, pow_succ]; field_simp
    convert ih.add hterm using 1
    · ext x; simp [expAltSum]
    · simp [expAltSum]; ring

private lemma expAltSum_zero : ∀ n : ℕ, expAltSum (n + 1) 0 = 1
  | 0 => by simp [expAltSum]
  | n + 1 => by
    change expAltSum (n + 1) 0 + (-1 : ℝ) ^ (n + 1) * (0 : ℝ) ^ (n + 1) / _ = 1
    rw [expAltSum_zero n, zero_pow (Nat.succ_ne_zero n)]; ring

private lemma exp_neg_alt_bound : ∀ (n : ℕ) {x : ℝ}, 0 ≤ x →
    (0 ≤ (-1 : ℝ) ^ n * (Real.exp (-x) - expAltSum n x))
  | 0, x, _ => by simp [expAltSum, (Real.exp_pos _).le]
  | n + 1, x, hx => by
    have ih : ∀ t ≥ 0, 0 ≤ (-1 : ℝ) ^ n * (Real.exp (-t) - expAltSum n t) :=
      fun t ht ↦ exp_neg_alt_bound n ht
    have h0 : 0 ≤ (-1 : ℝ) ^ (n + 1) * (Real.exp (-0) - expAltSum (n + 1) 0) := by
      rw [neg_zero, Real.exp_zero, expAltSum_zero n]; norm_num
    have hderiv := nonneg_of_deriv_nonneg h0
      (f := fun s ↦ (-1 : ℝ) ^ (n + 1) * (Real.exp (-s) - expAltSum (n + 1) s))
      (f' := fun s ↦ (-1 : ℝ) ^ n * (Real.exp (-s) - expAltSum n s))
      (fun s _ ↦ by
        convert ((hasDerivAt_exp_neg s).sub (hasDerivAt_expAltSum n s)).const_mul
          ((-1 : ℝ) ^ (n + 1)) using 1
        rw [pow_succ]; ring)
      ih hx
    exact hderiv

/-- Eighth-order alternating Taylor bounds for `Real.exp (-x)` on `x ≥ 0`. -/
lemma exp_neg_taylor_bounds {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 - x ^ 7 / 5040 ≤
      Real.exp (-x) ∧
    Real.exp (-x) ≤
      1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 - x ^ 7 / 5040 +
        x ^ 8 / 40320 := by
  have h8 : 0 ≤ Real.exp (-x) - expAltSum 8 x := by
    simpa [show (-1 : ℝ) ^ 8 = 1 by norm_num] using exp_neg_alt_bound 8 hx
  have h9 : 0 ≤ expAltSum 9 x - Real.exp (-x) := by
    have h := exp_neg_alt_bound 9 hx
    rw [show (-1 : ℝ) ^ 9 = -1 by norm_num] at h
    linarith
  have hsum8 : expAltSum 8 x =
      1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 - x ^ 7 / 5040 := by
    dsimp only [expAltSum]; norm_num [Nat.factorial]; ring
  have hsum9 : expAltSum 9 x =
      1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 - x ^ 7 / 5040 +
        x ^ 8 / 40320 := by
    dsimp only [expAltSum]; norm_num [Nat.factorial]; ring
  exact ⟨sub_nonneg.mp (hsum8 ▸ h8), sub_nonneg.mp (hsum9 ▸ h9)⟩

private noncomputable def cosAltSum : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => cosAltSum n x + (-1 : ℝ) ^ n * x ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)

private noncomputable def sinAltSum : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => sinAltSum n x + (-1 : ℝ) ^ n * x ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ)

private lemma hasDerivAt_sinAltSum : ∀ (n : ℕ) (s : ℝ),
    HasDerivAt (sinAltSum n) (cosAltSum n s) s
  | 0, s => by simpa [sinAltSum, cosAltSum] using hasDerivAt_const s (0 : ℝ)
  | n + 1, s => by
    have ih := hasDerivAt_sinAltSum n s
    have hterm : HasDerivAt
        (fun x : ℝ ↦ (-1 : ℝ) ^ n * x ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ))
        ((-1 : ℝ) ^ n * s ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) s := by
      have hd := (hasDerivAt_pow_div (2 * n) (Nat.factorial (2 * n + 1) : ℝ) s).const_mul
        ((-1 : ℝ) ^ n)
      convert hd using 1
      · ext x; simp [mul_div_assoc]
      · have hfac : (Nat.factorial (2 * n + 1) : ℝ) =
            ((2 * n + 1 : ℕ) : ℝ) * (Nat.factorial (2 * n) : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hpos : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (2 * n))
        rw [hfac]; field_simp
    convert ih.add hterm using 1
    · ext x; simp [sinAltSum]
    · simp [cosAltSum]

private lemma hasDerivAt_cosAltSum : ∀ (n : ℕ) (s : ℝ),
    HasDerivAt (cosAltSum (n + 1)) (-sinAltSum n s) s
  | 0, s => by
    have h : cosAltSum 1 = fun _ ↦ 1 := by ext x; simp [cosAltSum]
    rw [h]; simpa [sinAltSum] using hasDerivAt_const s (1 : ℝ)
  | n + 1, s => by
    have ih := hasDerivAt_cosAltSum n s
    have hterm : HasDerivAt
        (fun x : ℝ ↦ (-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1)) /
          (Nat.factorial (2 * (n + 1)) : ℝ))
        (-((-1 : ℝ) ^ n * s ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ))) s := by
      have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      have hd := (hasDerivAt_pow_div (2 * n + 1) (Nat.factorial (2 * (n + 1)) : ℝ) s).const_mul
        ((-1 : ℝ) ^ (n + 1))
      convert hd using 1
      · ext x; rw [h2n]; simp [mul_div_assoc]
      · have hfac : (Nat.factorial (2 * (n + 1)) : ℝ) =
            ((2 * n + 2 : ℕ) : ℝ) * (Nat.factorial (2 * n + 1) : ℝ) := by
          rw [h2n, Nat.factorial_succ]; push_cast; ring
        have hpos : ((2 * n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        rw [hfac, pow_succ]; field_simp; ring
    convert ih.add hterm using 1
    · ext x; simp [cosAltSum]
    · simp [sinAltSum]; ring

private lemma cosAltSum_zero : ∀ n : ℕ, cosAltSum (n + 1) 0 = 1
  | 0 => by simp [cosAltSum]
  | n + 1 => by
    change cosAltSum (n + 1) 0 + (-1 : ℝ) ^ (n + 1) * (0 : ℝ) ^ (2 * (n + 1)) / _ = 1
    rw [cosAltSum_zero n, zero_pow (by omega)]; ring

private lemma sinAltSum_zero : ∀ n : ℕ, sinAltSum n 0 = 0
  | 0 => by simp [sinAltSum]
  | n + 1 => by simp [sinAltSum, sinAltSum_zero n]

private lemma cos_sin_alt_bounds : ∀ (n : ℕ) {x : ℝ}, 0 ≤ x →
    0 ≤ (-1 : ℝ) ^ n * (cosAltSum (n + 1) x - Real.cos x) ∧
    0 ≤ (-1 : ℝ) ^ n * (sinAltSum (n + 1) x - Real.sin x)
  | 0, x, hx => by
    have hc : ∀ t ≥ 0, 0 ≤ cosAltSum 1 t - Real.cos t := fun t _ ↦ by
      have h1 : cosAltSum 1 t = 1 := by simp [cosAltSum]
      rw [h1]; exact sub_nonneg.mpr (Real.cos_le_one t)
    have hs : 0 ≤ sinAltSum 1 x - Real.sin x :=
      nonneg_of_deriv_nonneg (f := fun s ↦ sinAltSum 1 s - Real.sin s)
        (f' := fun s ↦ cosAltSum 1 s - Real.cos s)
        (by simp [sinAltSum]) (fun s _ ↦ (hasDerivAt_sinAltSum 1 s).sub (Real.hasDerivAt_sin s))
        hc hx
    exact ⟨by simpa using hc x hx, by simpa using hs⟩
  | n + 1, x, hx => by
    have ih : ∀ t ≥ 0, 0 ≤ (-1 : ℝ) ^ n * (sinAltSum (n + 1) t - Real.sin t) :=
      fun t ht ↦ (cos_sin_alt_bounds n ht).2
    have hc0 : 0 ≤ (-1 : ℝ) ^ (n + 1) * (cosAltSum (n + 2) 0 - Real.cos 0) := by
      rw [cosAltSum_zero, Real.cos_zero]; norm_num
    have hc : ∀ t ≥ 0, 0 ≤ (-1 : ℝ) ^ (n + 1) * (cosAltSum (n + 2) t - Real.cos t) := fun t ht ↦
      nonneg_of_deriv_nonneg hc0
        (f := fun s ↦ (-1 : ℝ) ^ (n + 1) * (cosAltSum (n + 2) s - Real.cos s))
        (f' := fun s ↦ (-1 : ℝ) ^ n * (sinAltSum (n + 1) s - Real.sin s))
        (fun s _ ↦ by
          convert ((hasDerivAt_cosAltSum (n + 1) s).sub (Real.hasDerivAt_cos s)).const_mul
            ((-1 : ℝ) ^ (n + 1)) using 1
          rw [pow_succ]; ring)
        ih ht
    have hs0 : 0 ≤ (-1 : ℝ) ^ (n + 1) * (sinAltSum (n + 2) 0 - Real.sin 0) := by
      rw [sinAltSum_zero, Real.sin_zero]; norm_num
    have hs : 0 ≤ (-1 : ℝ) ^ (n + 1) * (sinAltSum (n + 2) x - Real.sin x) :=
      nonneg_of_deriv_nonneg hs0
        (f := fun s ↦ (-1 : ℝ) ^ (n + 1) * (sinAltSum (n + 2) s - Real.sin s))
        (f' := fun s ↦ (-1 : ℝ) ^ (n + 1) * (cosAltSum (n + 2) s - Real.cos s))
        (fun s _ ↦ ((hasDerivAt_sinAltSum (n + 2) s).sub (Real.hasDerivAt_sin s)).const_mul
          ((-1 : ℝ) ^ (n + 1)))
        hc hx
    exact ⟨hc x hx, hs⟩

/-- Rational polynomial enclosures for `cos(ω T)` and `sin(ω T) / ω` in terms of
`u = (1 / (L C) - k^2) T^2` (eliminating square roots). -/
lemma trig_boostFreq_bounds (P : BoostConverter) :
    let u := (1 / (P.L * P.C) - boostDamping P ^ 2) * P.T ^ 2
    (1 - u / 2 + u ^ 2 / 24 - u ^ 3 / 720 + u ^ 4 / 40320 - u ^ 5 / 3628800 ≤
        Real.cos (boostFreq P * P.T) ∧
      Real.cos (boostFreq P * P.T) ≤
        1 - u / 2 + u ^ 2 / 24 - u ^ 3 / 720 + u ^ 4 / 40320) ∧
    (P.T * (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040 + u ^ 4 / 362880 - u ^ 5 / 39916800) ≤
        Real.sin (boostFreq P * P.T) / boostFreq P ∧
      Real.sin (boostFreq P * P.T) / boostFreq P ≤
        P.T * (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040 + u ^ 4 / 362880)) := by
  intro u
  have hx : 0 ≤ boostFreq P * P.T := mul_nonneg (le_of_lt (boostFreq_pos P)) (le_of_lt P.hT)
  have h4 := cos_sin_alt_bounds 4 hx
  have h5 := cos_sin_alt_bounds 5 hx
  norm_num at h4 h5
  have hc6 : cosAltSum 6 (boostFreq P * P.T) =
      1 - u / 2 + u ^ 2 / 24 - u ^ 3 / 720 + u ^ 4 / 40320 - u ^ 5 / 3628800 := by
    have hu : (boostFreq P * P.T) ^ 2 = u := by dsimp only [u]; rw [mul_pow, boostFreq_sq P]
    dsimp only [cosAltSum]; norm_num [Nat.factorial]; rw [← hu]; ring
  have hc5 : cosAltSum 5 (boostFreq P * P.T) =
      1 - u / 2 + u ^ 2 / 24 - u ^ 3 / 720 + u ^ 4 / 40320 := by
    have hu : (boostFreq P * P.T) ^ 2 = u := by dsimp only [u]; rw [mul_pow, boostFreq_sq P]
    dsimp only [cosAltSum]; norm_num [Nat.factorial]; rw [← hu]; ring
  have hs6 : sinAltSum 6 (boostFreq P * P.T) =
      P.T * (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040 + u ^ 4 / 362880 - u ^ 5 / 39916800) *
        boostFreq P := by
    have hu : (boostFreq P * P.T) ^ 2 = u := by dsimp only [u]; rw [mul_pow, boostFreq_sq P]
    dsimp only [sinAltSum]; norm_num [Nat.factorial]; rw [← hu]; ring
  have hs5 : sinAltSum 5 (boostFreq P * P.T) =
      P.T * (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040 + u ^ 4 / 362880) * boostFreq P := by
    have hu : (boostFreq P * P.T) ^ 2 = u := by dsimp only [u]; rw [mul_pow, boostFreq_sq P]
    dsimp only [sinAltSum]; norm_num [Nat.factorial]; rw [← hu]; ring
  have hω : 0 < boostFreq P := boostFreq_pos P
  refine ⟨⟨hc6 ▸ h5.1, hc5 ▸ h4.1⟩,
    ⟨(le_div_iff₀ hω).mpr (hs6 ▸ h5.2), (div_le_iff₀ hω).mpr (hs5 ▸ h4.2)⟩⟩

lemma mul_bounds_nonneg {a0 a a1 b0 b b1 : ℝ}
    (ha0 : 0 ≤ a0) (ha : a0 ≤ a ∧ a ≤ a1) (hb0 : 0 ≤ b0) (hb : b0 ≤ b ∧ b ≤ b1) :
    a0 * b0 ≤ a * b ∧ a * b ≤ a1 * b1 :=
  ⟨mul_le_mul ha.1 hb.1 hb0 (le_trans ha0 ha.1),
   mul_le_mul ha.2 hb.2 (le_trans hb0 hb.1) (le_trans ha0 (le_trans ha.1 ha.2))⟩

lemma mul_bounds_nonpos_left {a0 a a1 b0 b b1 : ℝ}
    (ha1 : a1 ≤ 0) (ha : a0 ≤ a ∧ a ≤ a1) (hb0 : 0 ≤ b0) (hb : b0 ≤ b ∧ b ≤ b1) :
    a0 * b1 ≤ a * b ∧ a * b ≤ a1 * b0 := by
  have h := mul_bounds_nonneg (neg_nonneg.mpr ha1) ⟨neg_le_neg ha.2, neg_le_neg ha.1⟩ hb0 hb
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Certified interval enclosure for `c1, c2, d1, d2, Δ, I_ref^*, v_0^*` on `[r0, r1] ⊆ [15, ∞)`. -/
lemma deane_interval_enclosure_cycle {P : BoostConverter} {r0 r1 : ℝ}
    (hPR : r0 ≤ P.R ∧ P.R ≤ r1) (hr0 : 15 ≤ r0)
    (hPL : P.L = 1 / 1000) (hPC : P.C = 3 / 250000) (hPT : P.T = 1 / 10000) (hPVI : P.VI = 10)
    {e1_lo e1_hi e2_lo e2_hi cw_lo cw_hi sw_lo sw_hi : ℝ}
    (he1_nn : 0 ≤ e1_lo)
    (he1 : e1_lo ≤ Real.exp (-boostDamping P * P.T) ∧ Real.exp (-boostDamping P * P.T) ≤ e1_hi)
    (he2_nn : 0 ≤ e2_lo)
    (he2 : e2_lo ≤ Real.exp (-P.T / (P.R * P.C)) ∧ Real.exp (-P.T / (P.R * P.C)) ≤ e2_hi)
    (hcw_nn : 0 ≤ cw_lo)
    (hcw : cw_lo ≤ Real.cos (boostFreq P * P.T) ∧ Real.cos (boostFreq P * P.T) ≤ cw_hi)
    (hsw_nn : 0 ≤ sw_lo)
    (hsw : sw_lo ≤ Real.sin (boostFreq P * P.T) / boostFreq P ∧
      Real.sin (boostFreq P * P.T) / boostFreq P ≤ sw_hi) :
    let k_lo := 1 / (2 * r1 * (3 / 250000))
    let k_hi := 1 / (2 * r0 * (3 / 250000))
    let c1_lo := e1_lo * (cw_lo + k_lo * sw_lo)
    let c1_hi := e1_hi * (cw_hi + k_hi * sw_hi)
    let c2_lo := e1_lo * 1000 * sw_lo
    let c2_hi := e1_hi * 1000 * sw_hi
    let d1_lo := e1_lo * (250000 / 3) * sw_lo
    let d1_hi := e1_hi * (250000 / 3) * sw_hi
    let d2_lo := e1_hi * (k_lo * sw_lo - cw_hi)
    let d2_hi := e1_lo * (k_hi * sw_hi - cw_lo)
    let Δ_lo := (1 - c1_hi) * (d2_lo * e2_hi + 1) + c2_lo * d1_lo * e2_lo
    let Δ_hi := (1 - c1_lo) * (d2_hi * e2_lo + 1) + c2_hi * d1_hi * e2_hi
    let mB1_lo := (1 - c1_hi) * (10 / r1) + c2_lo * 10 + 1
    let mB1_hi := (1 - c1_lo) * (10 / r0) + c2_hi * 10 + 1
    let mB2_lo := -d1_hi * (10 / r0) + d2_lo * 10 + 10
    let mB2_hi := -d1_lo * (10 / r1) + d2_hi * 10 + 10
    let numI_lo := mB1_lo * (d2_lo * e2_hi + 1) - c2_hi * e2_hi * mB2_hi
    let numI_hi := mB1_hi * (d2_hi * e2_lo + 1) - c2_lo * e2_lo * mB2_lo
    let numV_lo := (1 - c1_hi) * mB2_lo + mB1_lo * d1_lo
    let numV_hi := (1 - c1_lo) * mB2_hi + mB1_hi * d1_hi
    c1_hi ≤ 1 → k_hi * sw_hi ≤ cw_lo → -1 ≤ d2_lo * e2_hi → 0 < Δ_lo → 0 ≤ mB2_lo → 0 ≤ numI_lo →
    (Δ_lo ≤ grazingSystemDet P ∧ grazingSystemDet P ≤ Δ_hi) ∧
    (numI_lo / Δ_hi ≤ grazingIref P ∧ grazingIref P ≤ numI_hi / Δ_lo) ∧
    (numV_lo / Δ_hi ≤ grazingV0 P ∧ grazingV0 P ≤ numV_hi / Δ_lo) := by
  intro k_lo k_hi c1_lo c1_hi c2_lo c2_hi d1_lo d1_hi d2_lo d2_hi
    Δ_lo Δ_hi mB1_lo mB1_hi mB2_lo mB2_hi numI_lo numI_hi numV_lo numV_hi
    hc1_1 hksw_cw hd2e2 hΔ_pos hmB2_nn hnumI_nn
  have hr1_pos : 0 < r1 := by linarith [hPR.1, hPR.2]
  have hk_nn : 0 ≤ k_lo := by dsimp [k_lo]; positivity
  have hk_b : k_lo ≤ boostDamping P ∧ boostDamping P ≤ k_hi := by
    dsimp only [k_lo, k_hi]; rw [boostDamping_def, hPC]
    exact ⟨one_div_le_one_div_of_le (by linarith) (by linarith [hPR.2]),
      one_div_le_one_div_of_le (by linarith) (by linarith [hPR.1])⟩
  have hR_inv : 10 / r1 ≤ P.VI / P.R ∧ P.VI / P.R ≤ 10 / r0 := by
    rw [hPVI]
    exact ⟨div_le_div_of_nonneg_left (by norm_num) (by linarith) hPR.2,
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hPR.1⟩
  have hR_inv_nn : 0 ≤ 10 / r1 := div_nonneg (by norm_num) (by linarith)
  set e1 := Real.exp (-boostDamping P * P.T)
  set e2 := Real.exp (-P.T / (P.R * P.C))
  set cw := Real.cos (boostFreq P * P.T)
  set sw := Real.sin (boostFreq P * P.T) / boostFreq P
  have hksw := mul_bounds_nonneg hk_nn hk_b hsw_nn hsw
  have hcw_k : 0 ≤ cw_lo + k_lo * sw_lo := by linarith [hcw_nn, mul_nonneg hk_nn hsw_nn]
  have hc1_b : c1_lo ≤ e1 * (cw + boostDamping P * sw) ∧
      e1 * (cw + boostDamping P * sw) ≤ c1_hi :=
    mul_bounds_nonneg he1_nn he1 hcw_k
      ⟨by linarith [hcw.1, hksw.1], by linarith [hcw.2, hksw.2]⟩
  have hc2_b : c2_lo ≤ e1 * (1 / P.L) * sw ∧ e1 * (1 / P.L) * sw ≤ c2_hi := by
    have h := mul_bounds_nonneg he1_nn he1 hsw_nn hsw
    dsimp only [c2_lo, c2_hi]; rw [hPL]; norm_num
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hd1_b : d1_lo ≤ e1 * (1 / P.C) * sw ∧ e1 * (1 / P.C) * sw ≤ d1_hi := by
    have h := mul_bounds_nonneg he1_nn he1 hsw_nn hsw
    dsimp only [d1_lo, d1_hi]; rw [hPC]; norm_num
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hksw_cw_hi : k_hi * sw_hi - cw_lo ≤ 0 := by linarith [hksw_cw]
  have hd2_b : d2_lo ≤ e1 * (boostDamping P * sw - cw) ∧
      e1 * (boostDamping P * sw - cw) ≤ d2_hi := by
    have hkcw_b : k_lo * sw_lo - cw_hi ≤ boostDamping P * sw - cw ∧
        boostDamping P * sw - cw ≤ k_hi * sw_hi - cw_lo :=
      ⟨by linarith [hksw.1, hcw.2], by linarith [hksw.2, hcw.1]⟩
    have h := mul_bounds_nonpos_left hksw_cw_hi hkcw_b he1_nn he1
    dsimp only [d2_lo, d2_hi]
    have hc1 : (k_lo * sw_lo - cw_hi) * e1_hi = e1_hi * (k_lo * sw_lo - cw_hi) := by ring
    have hc2 : (k_hi * sw_hi - cw_lo) * e1_lo = e1_lo * (k_hi * sw_hi - cw_lo) := by ring
    have hc3 : (boostDamping P * sw - cw) * e1 = e1 * (boostDamping P * sw - cw) := by ring
    exact ⟨by linarith [h.1, hc1, hc3], by linarith [h.2, hc2, hc3]⟩
  have hd2_0 : d2_hi ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he1_nn hksw_cw_hi
  have hc1_nn : 0 ≤ c1_lo := mul_nonneg he1_nn hcw_k
  have hc2_nn : 0 ≤ c2_lo := by dsimp [c2_lo]; linarith [mul_nonneg he1_nn hsw_nn]
  have hd1_nn : 0 ≤ d1_lo := by dsimp [d1_lo]; linarith [mul_nonneg he1_nn hsw_nn]
  have hd2e2_b := mul_bounds_nonpos_left hd2_0 hd2_b he2_nn he2
  have h1c_nn : 0 ≤ 1 - c1_hi := sub_nonneg.mpr hc1_1
  have h1c_b : 1 - c1_hi ≤ 1 - e1 * (cw + boostDamping P * sw) ∧
      1 - e1 * (cw + boostDamping P * sw) ≤ 1 - c1_lo :=
    ⟨by linarith [hc1_b.2], by linarith [hc1_b.1]⟩
  have hd2e2_nn : 0 ≤ d2_lo * e2_hi + 1 := by linarith [hd2e2]
  have hd2e2_1 : d2_lo * e2_hi + 1 ≤ e1 * (boostDamping P * sw - cw) * e2 + 1 ∧
      e1 * (boostDamping P * sw - cw) * e2 + 1 ≤ d2_hi * e2_lo + 1 :=
    ⟨by linarith [hd2e2_b.1], by linarith [hd2e2_b.2]⟩
  have hΔ_b : Δ_lo ≤ grazingSystemDet P ∧ grazingSystemDet P ≤ Δ_hi := by
    rw [grazingSystemDet_def]
    dsimp only [Δ_lo, Δ_hi]
    have ha := mul_bounds_nonneg h1c_nn h1c_b hd2e2_nn hd2e2_1
    have hb1 := mul_bounds_nonneg hc2_nn hc2_b hd1_nn hd1_b
    have hb := mul_bounds_nonneg (mul_nonneg hc2_nn hd1_nn) hb1 he2_nn he2
    exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  have hmB1_b : mB1_lo ≤ -((e1 * (cw + boostDamping P * sw) - 1) * (P.VI / P.R) -
      e1 * (1 / P.L) * sw * P.VI - P.VI * P.T / P.L) ∧
      -((e1 * (cw + boostDamping P * sw) - 1) * (P.VI / P.R) -
        e1 * (1 / P.L) * sw * P.VI - P.VI * P.T / P.L) ≤ mB1_hi := by
    have ha := mul_bounds_nonneg h1c_nn h1c_b hR_inv_nn hR_inv
    dsimp only [mB1_lo, mB1_hi]
    have hc2_10 : c2_lo * 10 ≤ e1 * (1 / P.L) * sw * P.VI ∧
        e1 * (1 / P.L) * sw * P.VI ≤ c2_hi * 10 := by
      rw [hPVI]; exact ⟨by linarith [hc2_b.1], by linarith [hc2_b.2]⟩
    have hptl : P.VI * P.T / P.L = 1 := by rw [hPVI, hPT, hPL]; norm_num
    rw [hptl]
    exact ⟨by linarith [ha.1, hc2_10.1], by linarith [ha.2, hc2_10.2]⟩
  have hmB2_b : mB2_lo ≤ -(e1 * (1 / P.C) * sw * (P.VI / P.R) -
      e1 * (boostDamping P * sw - cw) * P.VI - P.VI) ∧
      -(e1 * (1 / P.C) * sw * (P.VI / P.R) -
        e1 * (boostDamping P * sw - cw) * P.VI - P.VI) ≤ mB2_hi := by
    have ha := mul_bounds_nonneg hd1_nn hd1_b hR_inv_nn hR_inv
    dsimp only [mB2_lo, mB2_hi]
    have hd2_10 : d2_lo * 10 ≤ e1 * (boostDamping P * sw - cw) * P.VI ∧
        e1 * (boostDamping P * sw - cw) * P.VI ≤ d2_hi * 10 := by
      rw [hPVI]; exact ⟨by linarith [hd2_b.1], by linarith [hd2_b.2]⟩
    rw [hPVI] at ha hd2_10 ⊢
    exact ⟨by linarith [ha.2, hd2_10.1], by linarith [ha.1, hd2_10.2]⟩
  have hmB1_nn : 0 ≤ mB1_lo := by
    dsimp [mB1_lo]
    have : 0 ≤ (1 - c1_hi) * (10 / r1) := mul_nonneg h1c_nn hR_inv_nn
    linarith
  have hnumV_nn : 0 ≤ numV_lo := by
    dsimp [numV_lo]
    have : 0 ≤ (1 - c1_hi) * mB2_lo := mul_nonneg h1c_nn hmB2_nn
    have : 0 ≤ mB1_lo * d1_lo := mul_nonneg hmB1_nn hd1_nn
    linarith
  have hI_b : numI_lo / Δ_hi ≤ grazingIref P ∧ grazingIref P ≤ numI_hi / Δ_lo := by
    rw [grazingIref_def]
    have ha := mul_bounds_nonneg hmB1_nn hmB1_b hd2e2_nn hd2e2_1
    have hb1 := mul_bounds_nonneg hc2_nn hc2_b he2_nn he2
    have hb := mul_bounds_nonneg (mul_nonneg hc2_nn he2_nn) hb1 hmB2_nn hmB2_b
    set m1 := -((e1 * (cw + boostDamping P * sw) - 1) * (P.VI / P.R) - e1 * (1 / P.L) * sw * P.VI -
      P.VI * P.T / P.L)
    set m2 := -(e1 * (1 / P.C) * sw * (P.VI / P.R) - e1 * (boostDamping P * sw - cw) * P.VI -
      P.VI)
    set t1 := m1 * (e1 * (boostDamping P * sw - cw) * e2 + 1)
    set t2 := e1 * (1 / P.L) * sw * e2 * m2
    have hlo : numI_lo ≤ t1 - t2 := by
      dsimp only [numI_lo]
      have hha : mB1_lo * (d2_lo * e2_hi + 1) ≤ t1 := ha.1
      have hhb : t2 ≤ c2_hi * e2_hi * mB2_hi := hb.2
      linarith
    have hhi : t1 - t2 ≤ numI_hi := by
      dsimp only [numI_hi]
      have hha : t1 ≤ mB1_hi * (d2_hi * e2_lo + 1) := ha.2
      have hhb : c2_lo * e2_lo * mB2_lo ≤ t2 := hb.1
      linarith
    have hnum_eq :
        -((e1 * (cw + boostDamping P * sw) - 1) * (P.VI / P.R) - e1 * (1 / P.L) * sw * P.VI -
            P.VI * P.T / P.L) *
          (e1 * (boostDamping P * sw - cw) * e2 + 1) +
        e1 * (1 / P.L) * sw * e2 *
          (e1 * (1 / P.C) * sw * (P.VI / P.R) - e1 * (boostDamping P * sw - cw) * P.VI -
            P.VI) = t1 - t2 := by
      dsimp only [t1, t2, m1, m2]; ring
    dsimp only
    rw [hnum_eq]
    exact ⟨div_le_div₀ (le_trans hnumI_nn hlo) hlo (lt_of_lt_of_le hΔ_pos hΔ_b.1) hΔ_b.2,
      div_le_div₀ (le_trans hnumI_nn (le_trans hlo hhi)) hhi hΔ_pos hΔ_b.1⟩
  have hv_b : numV_lo / Δ_hi ≤ grazingV0 P ∧ grazingV0 P ≤ numV_hi / Δ_lo := by
    rw [grazingV0_def]
    have ha := mul_bounds_nonneg h1c_nn h1c_b hmB2_nn hmB2_b
    have hb := mul_bounds_nonneg hmB1_nn hmB1_b hd1_nn hd1_b
    set v1 := (1 - e1 * (cw + boostDamping P * sw)) *
      -(e1 * (1 / P.C) * sw * (P.VI / P.R) - e1 * (boostDamping P * sw - cw) * P.VI - P.VI)
    set v2 := -((e1 * (cw + boostDamping P * sw) - 1) * (P.VI / P.R) -
      e1 * (1 / P.L) * sw * P.VI - P.VI * P.T / P.L) * (e1 * (1 / P.C) * sw)
    have hlo : numV_lo ≤ v1 + v2 := by
      dsimp only [numV_lo]
      have hha : (1 - c1_hi) * mB2_lo ≤ v1 := ha.1
      have hhb : mB1_lo * d1_lo ≤ v2 := hb.1
      linarith
    have hhi : v1 + v2 ≤ numV_hi := by
      dsimp only [numV_hi]
      have hha : v1 ≤ (1 - c1_lo) * mB2_hi := ha.2
      have hhb : v2 ≤ mB1_hi * d1_hi := hb.2
      linarith
    have hnum_eq :
        (e1 * (cw + boostDamping P * sw) - 1) *
          (e1 * (1 / P.C) * sw * (P.VI / P.R) - e1 * (boostDamping P * sw - cw) * P.VI - P.VI) -
        ((e1 * (cw + boostDamping P * sw) - 1) * (P.VI / P.R) - e1 * (1 / P.L) * sw * P.VI -
            P.VI * P.T / P.L) *
          (e1 * (1 / P.C) * sw) = v1 + v2 := by
      dsimp only [v1, v2]; ring
    dsimp only
    rw [hnum_eq]
    exact ⟨div_le_div₀ (le_trans hnumV_nn hlo) hlo (lt_of_lt_of_le hΔ_pos hΔ_b.1) hΔ_b.2,
      div_le_div₀ (le_trans hnumV_nn (le_trans hlo hhi)) hhi hΔ_pos hΔ_b.1⟩
  exact ⟨hΔ_b, hI_b, hv_b⟩

/-- Certified interval enclosure for `τ_L, δ_L, τ_R, δ_R` along the grazing `RR`-cycle. -/
lemma deane_interval_enclosure_traces {P : BoostConverter}
    (hPL : P.L = 1 / 1000) (hPC : P.C = 3 / 250000) (hPVI : P.VI = 10)
    {e2_lo e2_hi c1_lo c1_hi c2_lo c2_hi d2_lo d2_hi I_lo I_hi v_lo v_hi : ℝ}
    (he2_nn : 0 ≤ e2_lo)
    (he2 : e2_lo ≤ Real.exp (-P.T / (P.R * P.C)) ∧ Real.exp (-P.T / (P.R * P.C)) ≤ e2_hi)
    (hc1_nn : 0 ≤ c1_lo)
    (hc1 : c1_lo ≤ Real.exp (-boostDamping P * P.T) * (Real.cos (boostFreq P * P.T) +
        boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P)) ∧
      Real.exp (-boostDamping P * P.T) * (Real.cos (boostFreq P * P.T) +
        boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P)) ≤ c1_hi)
    (hc2_nn : 0 ≤ c2_lo)
    (hc2 : c2_lo ≤ Real.exp (-boostDamping P * P.T) * (1 / P.L) *
        (Real.sin (boostFreq P * P.T) / boostFreq P) ∧
      Real.exp (-boostDamping P * P.T) * (1 / P.L) *
        (Real.sin (boostFreq P * P.T) / boostFreq P) ≤ c2_hi)
    (hd2_0 : d2_hi ≤ 0)
    (hd2 : d2_lo ≤ Real.exp (-boostDamping P * P.T) *
        (boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P) -
          Real.cos (boostFreq P * P.T)) ∧
      Real.exp (-boostDamping P * P.T) *
        (boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P) -
          Real.cos (boostFreq P * P.T)) ≤ d2_hi)
    (hI_nn : 0 ≤ I_lo) (hI : I_lo ≤ grazingIref P ∧ grazingIref P ≤ I_hi)
    (hv_nn : 0 ≤ v_lo) (hv : v_lo ≤ grazingV0 P ∧ grazingV0 P ≤ v_hi) :
    let b11_lo := 1 - (e2_hi * v_hi) / 10
    let b11_hi := 1 - (e2_lo * v_lo) / 10
    let b21_lo := (25 / 3) * I_lo
    let b21_hi := (25 / 3) * I_hi
    b11_hi ≤ 0 → 0 ≤ b11_lo + 1 →
    let τL_lo := c1_lo * b11_hi ^ 2 - c2_hi * (b21_hi * (b11_hi + 1)) - d2_hi * e2_lo
    let τL_hi := c1_hi * b11_lo ^ 2 - c2_lo * (b21_lo * (b11_lo + 1)) - d2_lo * e2_hi
    let δL_lo := e2_lo ^ 2 * b11_hi ^ 2
    let δL_hi := e2_hi ^ 2 * b11_lo ^ 2
    let τR_lo := b11_lo * c1_hi - c2_hi * b21_hi - d2_hi * e2_lo
    let τR_hi := b11_hi * c1_lo - c2_lo * b21_lo - d2_lo * e2_hi
    let δR_lo := b11_lo * e2_hi ^ 2
    let δR_hi := b11_hi * e2_lo ^ 2
    (τL_lo ≤ tauLBoost P (grazingIref P) (grazingV0 P) ∧
      tauLBoost P (grazingIref P) (grazingV0 P) ≤ τL_hi) ∧
    (δL_lo ≤ deltaLBoost P (grazingIref P) (grazingV0 P) ∧
      deltaLBoost P (grazingIref P) (grazingV0 P) ≤ δL_hi) ∧
    (τR_lo ≤ tauRBoost P (grazingIref P) (grazingV0 P) ∧
      tauRBoost P (grazingIref P) (grazingV0 P) ≤ τR_hi) ∧
    (δR_lo ≤ deltaRBoost P (grazingIref P) (grazingV0 P) ∧
      deltaRBoost P (grazingIref P) (grazingV0 P) ≤ δR_hi) := by
  intro b11_lo b11_hi b21_lo b21_hi hb11_neg hb11_gt τL_lo τL_hi δL_lo δL_hi τR_lo τR_hi δR_lo δR_hi
  set e2 := Real.exp (-P.T / (P.R * P.C))
  set b11 := 1 - e2 * grazingV0 P / P.VI
  set b21 := (P.L / (P.VI * P.C)) * grazingIref P
  have he2v := mul_bounds_nonneg he2_nn he2 hv_nn hv
  have hb11_b : b11_lo ≤ b11 ∧ b11 ≤ b11_hi := by
    dsimp only [b11_lo, b11_hi, b11]; rw [hPVI]
    exact ⟨by linarith [he2v.2], by linarith [he2v.1]⟩
  have hb21_b : b21_lo ≤ b21 ∧ b21 ≤ b21_hi := by
    dsimp only [b21_lo, b21_hi, b21]; rw [hPL, hPC, hPVI]; norm_num
    exact ⟨by linarith [hI.1], by linarith [hI.2]⟩
  have hb21_nn : 0 ≤ b21_lo := by dsimp [b21_lo]; linarith
  have hb11_sq : b11_hi ^ 2 ≤ b11 ^ 2 ∧ b11 ^ 2 ≤ b11_lo ^ 2 := by
    have h := mul_bounds_nonpos_left hb11_neg hb11_b (neg_nonneg.mpr hb11_neg)
      ⟨neg_le_neg hb11_b.2, neg_le_neg hb11_b.1⟩
    exact ⟨by nlinarith [h.2], by nlinarith [h.1]⟩
  have he2_sq : e2_lo ^ 2 ≤ e2 ^ 2 ∧ e2 ^ 2 ≤ e2_hi ^ 2 := by
    have h := mul_bounds_nonneg he2_nn he2 he2_nn he2
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hτL_eq : tauLBoost P (grazingIref P) (grazingV0 P) =
      (Real.exp (-boostDamping P * P.T) * (Real.cos (boostFreq P * P.T) +
        boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P))) * b11 ^ 2 -
      (Real.exp (-boostDamping P * P.T) * (1 / P.L) *
        (Real.sin (boostFreq P * P.T) / boostFreq P)) * (b21 * (b11 + 1)) -
      (Real.exp (-boostDamping P * P.T) * (boostDamping P *
        (Real.sin (boostFreq P * P.T) / boostFreq P) - Real.cos (boostFreq P * P.T))) * e2 := by
    rw [tauLBoost_eq]
  have hτR_eq : tauRBoost P (grazingIref P) (grazingV0 P) =
      (Real.exp (-boostDamping P * P.T) * (Real.cos (boostFreq P * P.T) +
        boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P))) * b11 -
      (Real.exp (-boostDamping P * P.T) * (1 / P.L) *
        (Real.sin (boostFreq P * P.T) / boostFreq P)) * b21 -
      (Real.exp (-boostDamping P * P.T) * (boostDamping P *
        (Real.sin (boostFreq P * P.T) / boostFreq P) - Real.cos (boostFreq P * P.T))) * e2 := by
    rw [tauRBoost_eq]
  have hd2e2 := mul_bounds_nonpos_left hd2_0 hd2 he2_nn he2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hτL_eq]; dsimp only [τL_lo, τL_hi]
    have ht1 := mul_bounds_nonneg hc1_nn hc1 (sq_nonneg b11_hi) hb11_sq
    have hb11_p1 : b11_lo + 1 ≤ b11 + 1 ∧ b11 + 1 ≤ b11_hi + 1 :=
      ⟨by linarith [hb11_b.1], by linarith [hb11_b.2]⟩
    have ht2a := mul_bounds_nonneg hb21_nn hb21_b hb11_gt hb11_p1
    have ht2 := mul_bounds_nonneg hc2_nn hc2 (mul_nonneg hb21_nn hb11_gt) ht2a
    exact ⟨by linarith [ht1.1, ht2.2, hd2e2.2], by linarith [ht1.2, ht2.1, hd2e2.1]⟩
  · rw [deltaLBoost_eq]; dsimp only [δL_lo, δL_hi]
    change δL_lo ≤ (b11 * e2) ^ 2 ∧ (b11 * e2) ^ 2 ≤ δL_hi
    have hsq : (b11 * e2) ^ 2 = e2 ^ 2 * b11 ^ 2 := by ring
    rw [hsq]
    exact mul_bounds_nonneg (sq_nonneg e2_lo) he2_sq (sq_nonneg b11_hi) hb11_sq
  · rw [hτR_eq]; dsimp only [τR_lo, τR_hi]
    have ht1 := mul_bounds_nonpos_left hb11_neg hb11_b hc1_nn hc1
    have ht2 := mul_bounds_nonneg hc2_nn hc2 hb21_nn hb21_b
    have hc := mul_comm b11
      (Real.exp (-boostDamping P * P.T) * (Real.cos (boostFreq P * P.T) +
        boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P)))
    exact ⟨by linarith [ht1.1, ht2.2, hd2e2.2, hc], by linarith [ht1.2, ht2.1, hd2e2.1, hc]⟩
  · rw [deltaRBoost_eq]; dsimp only [δR_lo, δR_hi]
    change δR_lo ≤ b11 * e2 ^ 2 ∧ b11 * e2 ^ 2 ≤ δR_hi
    exact mul_bounds_nonpos_left hb11_neg hb11_b (sq_nonneg e2_lo) he2_sq

/-- Degree-7 alternating Taylor polynomial for `exp(-x)`. -/
def expTaylor7 (x : ℝ) : ℝ :=
  1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 - x ^ 7 / 5040

lemma expTaylor7_def (x : ℝ) :
    expTaylor7 x =
      1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 - x ^ 7 / 5040 := by
  delta expTaylor7; rfl

/-- Degree-4 polynomial in `u = ω^2 T^2` enclosing `cos(ω T)`. -/
def cosTaylor5 (u : ℝ) : ℝ :=
  1 - u / 2 + u ^ 2 / 24 - u ^ 3 / 720 + u ^ 4 / 40320

lemma cosTaylor5_def (u : ℝ) :
    cosTaylor5 u = 1 - u / 2 + u ^ 2 / 24 - u ^ 3 / 720 + u ^ 4 / 40320 := by
  delta cosTaylor5; rfl

/-- Degree-4 polynomial in `u = ω^2 T^2` enclosing `sin(ω T) / (ω T)`. -/
def sinDivTaylor5 (u : ℝ) : ℝ :=
  1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040 + u ^ 4 / 362880

lemma sinDivTaylor5_def (u : ℝ) :
    sinDivTaylor5 u = 1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040 + u ^ 4 / 362880 := by
  delta sinDivTaylor5; rfl

/-- Single-point rational certificate for `Δ`, `I_ref^*`, `v_0^*`, and `(τ_L, δ_L, τ_R, δ_R)`
at fixed `R ≥ 15`. -/
lemma deane_point_certified (R : ℝ) (hR : 15 ≤ R)
    {e1_lo e1_hi e2_lo e2_hi cw_lo cw_hi sw_lo sw_hi : ℝ}
    (he1_nn : 0 ≤ e1_lo) (he2_nn : 0 ≤ e2_lo)
    (hcw_nn : 0 ≤ cw_lo) (hsw_nn : 0 ≤ sw_lo)
    (he1_l : e1_lo ≤ expTaylor7 (1 / (2 * R * (3 / 250000)) * (1 / 10000)))
    (he1_u : expTaylor7 (1 / (2 * R * (3 / 250000)) * (1 / 10000)) +
      (1 / (2 * R * (3 / 250000)) * (1 / 10000)) ^ 8 / 40320 ≤ e1_hi)
    (he2_l : e2_lo ≤ expTaylor7 ((1 / 10000) / (R * (3 / 250000))))
    (he2_u : expTaylor7 ((1 / 10000) / (R * (3 / 250000))) +
      ((1 / 10000) / (R * (3 / 250000))) ^ 8 / 40320 ≤ e2_hi)
    (hcw_l : cw_lo ≤ cosTaylor5 ((1 / ((1 / 1000 : ℝ) * (3 / 250000)) -
        (1 / (2 * R * (3 / 250000))) ^ 2) * (1 / 10000) ^ 2) -
      ((1 / ((1 / 1000 : ℝ) * (3 / 250000)) -
        (1 / (2 * R * (3 / 250000))) ^ 2) * (1 / 10000) ^ 2) ^ 5 / 3628800)
    (hcw_u : cosTaylor5 ((1 / ((1 / 1000 : ℝ) * (3 / 250000)) -
        (1 / (2 * R * (3 / 250000))) ^ 2) * (1 / 10000) ^ 2) ≤ cw_hi)
    (hsw_l : sw_lo ≤ (1 / 10000) * (sinDivTaylor5 ((1 / ((1 / 1000 : ℝ) * (3 / 250000)) -
        (1 / (2 * R * (3 / 250000))) ^ 2) * (1 / 10000) ^ 2) -
      ((1 / ((1 / 1000 : ℝ) * (3 / 250000)) -
        (1 / (2 * R * (3 / 250000))) ^ 2) * (1 / 10000) ^ 2) ^ 5 / 39916800))
    (hsw_u : (1 / 10000) * sinDivTaylor5 ((1 / ((1 / 1000 : ℝ) * (3 / 250000)) -
        (1 / (2 * R * (3 / 250000))) ^ 2) * (1 / 10000) ^ 2) ≤ sw_hi) :
    let P := deaneParamsAt R hR
    let k := 1 / (2 * R * (3 / 250000))
    let c1_lo := e1_lo * (cw_lo + k * sw_lo)
    let c1_hi := e1_hi * (cw_hi + k * sw_hi)
    let c2_lo := e1_lo * 1000 * sw_lo
    let c2_hi := e1_hi * 1000 * sw_hi
    let d1_lo := e1_lo * (250000 / 3) * sw_lo
    let d1_hi := e1_hi * (250000 / 3) * sw_hi
    let d2_lo := e1_hi * (k * sw_lo - cw_hi)
    let d2_hi := e1_lo * (k * sw_hi - cw_lo)
    let Δ_lo := (1 - c1_hi) * (d2_lo * e2_hi + 1) + c2_lo * d1_lo * e2_lo
    let Δ_hi := (1 - c1_lo) * (d2_hi * e2_lo + 1) + c2_hi * d1_hi * e2_hi
    let mB1_lo := (1 - c1_hi) * (10 / R) + c2_lo * 10 + 1
    let mB1_hi := (1 - c1_lo) * (10 / R) + c2_hi * 10 + 1
    let mB2_lo := -d1_hi * (10 / R) + d2_lo * 10 + 10
    let mB2_hi := -d1_lo * (10 / R) + d2_hi * 10 + 10
    let numI_lo := mB1_lo * (d2_lo * e2_hi + 1) - c2_hi * e2_hi * mB2_hi
    let numI_hi := mB1_hi * (d2_hi * e2_lo + 1) - c2_lo * e2_lo * mB2_lo
    let numV_lo := (1 - c1_hi) * mB2_lo + mB1_lo * d1_lo
    let numV_hi := (1 - c1_lo) * mB2_hi + mB1_hi * d1_hi
    c1_hi ≤ 1 → k * sw_hi ≤ cw_lo → -1 ≤ d2_lo * e2_hi → 0 < Δ_lo → 0 ≤ mB2_lo → 0 ≤ numI_lo →
    let b11_lo := 1 - (e2_hi * (numV_hi / Δ_lo)) / 10
    let b11_hi := 1 - (e2_lo * (numV_lo / Δ_hi)) / 10
    let b21_lo := (25 / 3) * (numI_lo / Δ_hi)
    let b21_hi := (25 / 3) * (numI_hi / Δ_lo)
    b11_hi ≤ 0 → 0 ≤ b11_lo + 1 →
    (Δ_lo ≤ grazingSystemDet P ∧ grazingSystemDet P ≤ Δ_hi) ∧
    (numI_lo / Δ_hi ≤ grazingIref P ∧ grazingIref P ≤ numI_hi / Δ_lo) ∧
    (numV_lo / Δ_hi ≤ grazingV0 P ∧ grazingV0 P ≤ numV_hi / Δ_lo) ∧
    (c1_lo * b11_hi ^ 2 - c2_hi * (b21_hi * (b11_hi + 1)) - d2_hi * e2_lo ≤
        tauLBoost P (grazingIref P) (grazingV0 P) ∧
      tauLBoost P (grazingIref P) (grazingV0 P) ≤
        c1_hi * b11_lo ^ 2 - c2_lo * (b21_lo * (b11_lo + 1)) - d2_lo * e2_hi) ∧
    (e2_lo ^ 2 * b11_hi ^ 2 ≤ deltaLBoost P (grazingIref P) (grazingV0 P) ∧
      deltaLBoost P (grazingIref P) (grazingV0 P) ≤ e2_hi ^ 2 * b11_lo ^ 2) ∧
    (b11_lo * c1_hi - c2_hi * b21_hi - d2_hi * e2_lo ≤
        tauRBoost P (grazingIref P) (grazingV0 P) ∧
      tauRBoost P (grazingIref P) (grazingV0 P) ≤
        b11_hi * c1_lo - c2_lo * b21_lo - d2_lo * e2_hi) ∧
    (b11_lo * e2_hi ^ 2 ≤ deltaRBoost P (grazingIref P) (grazingV0 P) ∧
      deltaRBoost P (grazingIref P) (grazingV0 P) ≤ b11_hi * e2_lo ^ 2) ∧
    (e2_lo ≤ Real.exp (-P.T / (P.R * P.C)) ∧ Real.exp (-P.T / (P.R * P.C)) ≤ e2_hi) ∧
    (sw_lo ≤ Real.sin (boostFreq P * P.T) / boostFreq P ∧
      Real.sin (boostFreq P * P.T) / boostFreq P ≤ sw_hi) := by
  intro P k c1_lo c1_hi c2_lo c2_hi d1_lo d1_hi d2_lo d2_hi Δ_lo Δ_hi mB1_lo mB1_hi
    mB2_lo mB2_hi numI_lo numI_hi numV_lo numV_hi hc1_1 hksw_cw hd2e2 hΔ_pos hmB2_nn hnumI_nn
    b11_lo b11_hi b21_lo b21_hi hb11_neg hb11_p1
  have hPR : P.R = R := deaneParamsAt_R R hR
  have hPL : P.L = 1 / 1000 := deaneParamsAt_L R hR
  have hPC : P.C = 3 / 250000 := deaneParamsAt_C R hR
  have hPT : P.T = 1 / 10000 := deaneParamsAt_T R hR
  have hPVI : P.VI = 10 := deaneParamsAt_VI R hR
  have he1t := exp_neg_taylor_bounds (x := 1 / (2 * R * (3 / 250000)) * (1 / 10000)) (by positivity)
  have he2t := exp_neg_taylor_bounds (x := (1 / 10000) / (R * (3 / 250000))) (by positivity)
  have htr := trig_boostFreq_bounds P
  have hk_eq : boostDamping P = 1 / (2 * R * (3 / 250000)) := by rw [boostDamping_def, hPR, hPC]
  have he1 :
      e1_lo ≤ Real.exp (-boostDamping P * P.T) ∧ Real.exp (-boostDamping P * P.T) ≤ e1_hi := by
    have : -boostDamping P * P.T = -(1 / (2 * R * (3 / 250000)) * (1 / 10000)) := by
      rw [hk_eq, hPT]; ring
    rw [this]; rw [expTaylor7_def] at he1_l he1_u
    exact ⟨le_trans he1_l he1t.1, le_trans he1t.2 he1_u⟩
  have he2 : e2_lo ≤ Real.exp (-P.T / (P.R * P.C)) ∧ Real.exp (-P.T / (P.R * P.C)) ≤ e2_hi := by
    have : -P.T / (P.R * P.C) = -((1 / 10000) / (R * (3 / 250000))) := by
      rw [hPT, hPR, hPC]; ring
    rw [this]; rw [expTaylor7_def] at he2_l he2_u
    exact ⟨le_trans he2_l he2t.1, le_trans he2t.2 he2_u⟩
  have hu_eq : (1 / (P.L * P.C) - boostDamping P ^ 2) * P.T ^ 2 =
      (1 / ((1 / 1000 : ℝ) * (3 / 250000)) -
        (1 / (2 * R * (3 / 250000))) ^ 2) * (1 / 10000) ^ 2 := by
    rw [hk_eq, hPL, hPC, hPT]
  have hcw : cw_lo ≤ Real.cos (boostFreq P * P.T) ∧ Real.cos (boostFreq P * P.T) ≤ cw_hi := by
    have h1 := htr.1; rw [hu_eq] at h1; rw [cosTaylor5_def] at hcw_l hcw_u
    exact ⟨le_trans hcw_l h1.1, le_trans h1.2 hcw_u⟩
  have hsw : sw_lo ≤ Real.sin (boostFreq P * P.T) / boostFreq P ∧
      Real.sin (boostFreq P * P.T) / boostFreq P ≤ sw_hi := by
    have h2 := htr.2; rw [hu_eq, hPT] at h2; rw [hPT]
    rw [sinDivTaylor5_def] at hsw_l hsw_u
    exact ⟨le_trans hsw_l h2.1, le_trans h2.2 hsw_u⟩
  clear he1_l he1_u he2_l he2_u hcw_l hcw_u hsw_l hsw_u he1t he2t htr hu_eq
  have hcyc := deane_interval_enclosure_cycle (r0 := R) (r1 := R) ⟨hPR.symm.le, hPR.le⟩ hR
    hPL hPC hPT hPVI
    he1_nn he1 he2_nn he2 hcw_nn hcw hsw_nn hsw hc1_1 hksw_cw hd2e2 hΔ_pos hmB2_nn hnumI_nn
  have hc1_b : c1_lo ≤ Real.exp (-boostDamping P * P.T) * (Real.cos (boostFreq P * P.T) +
      boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P)) ∧
      Real.exp (-boostDamping P * P.T) * (Real.cos (boostFreq P * P.T) +
        boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P)) ≤ c1_hi := by
    have h1 : k * sw_lo ≤ boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P) ∧
        boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P) ≤ k * sw_hi := by
      dsimp only [k]; rw [hk_eq]
      exact mul_bounds_nonneg (a0 := 1 / (2 * R * (3 / 250000)))
        (by positivity) ⟨le_rfl, le_rfl⟩ hsw_nn hsw
    exact mul_bounds_nonneg he1_nn he1 (by positivity)
      ⟨by linarith [hcw.1, h1.1], by linarith [hcw.2, h1.2]⟩
  have hc2_b : c2_lo ≤ Real.exp (-boostDamping P * P.T) * (1 / P.L) *
      (Real.sin (boostFreq P * P.T) / boostFreq P) ∧
      Real.exp (-boostDamping P * P.T) * (1 / P.L) *
        (Real.sin (boostFreq P * P.T) / boostFreq P) ≤ c2_hi := by
    have h1 := mul_bounds_nonneg he1_nn he1 hsw_nn hsw
    have hPL_inv : (1 / P.L : ℝ) = 1000 := by rw [hPL]; norm_num
    have h1a : 1000 * (e1_lo * sw_lo) ≤
        1000 * (Real.exp (-boostDamping P * P.T) * (Real.sin (boostFreq P * P.T) / boostFreq P)) :=
      mul_le_mul_of_nonneg_left h1.1 (by norm_num)
    have h1b :
        1000 * (Real.exp (-boostDamping P * P.T) * (Real.sin (boostFreq P * P.T) / boostFreq P)) ≤
          1000 * (e1_hi * sw_hi) :=
      mul_le_mul_of_nonneg_left h1.2 (by norm_num)
    dsimp only [c2_lo, c2_hi]; rw [hPL_inv]
    exact ⟨by linarith, by linarith⟩
  have hd2_b : d2_lo ≤ Real.exp (-boostDamping P * P.T) *
      (boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P) -
        Real.cos (boostFreq P * P.T)) ∧
      Real.exp (-boostDamping P * P.T) *
        (boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P) -
          Real.cos (boostFreq P * P.T)) ≤ d2_hi := by
    have h1 : k * sw_lo ≤ boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P) ∧
        boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P) ≤ k * sw_hi := by
      dsimp only [k]; rw [hk_eq]
      exact mul_bounds_nonneg (a0 := 1 / (2 * R * (3 / 250000)))
        (by positivity) ⟨le_rfl, le_rfl⟩ hsw_nn hsw
    have hkcw_d :
        k * sw_lo - cw_hi ≤
          boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P) -
            Real.cos (boostFreq P * P.T) ∧
        boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P) -
            Real.cos (boostFreq P * P.T) ≤
          k * sw_hi - cw_lo :=
      ⟨by linarith [h1.1, hcw.2], by linarith [h1.2, hcw.1]⟩
    have h2 := mul_bounds_nonpos_left (sub_nonpos.mpr hksw_cw) hkcw_d he1_nn he1
    dsimp only [d2_lo, d2_hi]
    have hl1 : e1_hi * (k * sw_lo - cw_hi) = (k * sw_lo - cw_hi) * e1_hi := by ring
    have hl2 : e1_lo * (k * sw_hi - cw_lo) = (k * sw_hi - cw_lo) * e1_lo := by ring
    have hm : Real.exp (-boostDamping P * P.T) * (boostDamping P *
        (Real.sin (boostFreq P * P.T) / boostFreq P) - Real.cos (boostFreq P * P.T)) =
        (boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P) -
          Real.cos (boostFreq P * P.T)) * Real.exp (-boostDamping P * P.T) := by ring
    exact ⟨by linarith [hl1, hm, h2.1], by linarith [hl2, hm, h2.2]⟩
  have hnumV_nn_R : 0 ≤ numV_lo := by
    dsimp only [numV_lo]
    have h1 : 0 ≤ (1 - c1_hi) * mB2_lo := mul_nonneg (sub_nonneg.mpr hc1_1) hmB2_nn
    have hmB1_nn : 0 ≤ mB1_lo := by
      dsimp only [mB1_lo]
      have : 0 ≤ (1 - c1_hi) * (10 / R) := mul_nonneg (sub_nonneg.mpr hc1_1) (by positivity)
      have : 0 ≤ c2_lo * 10 := by dsimp only [c2_lo]; positivity
      linarith
    exact add_nonneg h1 (mul_nonneg hmB1_nn (by positivity))
  have hc1_nn_R : 0 ≤ c1_lo := by
    dsimp only [c1_lo, k]
    exact mul_nonneg he1_nn (add_nonneg hcw_nn (mul_nonneg (by positivity) hsw_nn))
  have hI_nn_R : 0 ≤ numI_lo / Δ_hi :=
    div_nonneg hnumI_nn (le_trans hΔ_pos.le (le_trans hcyc.1.1 hcyc.1.2))
  have hv_nn_R : 0 ≤ numV_lo / Δ_hi :=
    div_nonneg hnumV_nn_R (le_trans hΔ_pos.le (le_trans hcyc.1.1 hcyc.1.2))
  have htrc := deane_interval_enclosure_traces hPL hPC hPVI he2_nn he2 hc1_nn_R hc1_b
    (by dsimp only [c2_lo]; positivity) hc2_b
    (mul_nonpos_of_nonneg_of_nonpos he1_nn (sub_nonpos.mpr hksw_cw)) hd2_b
    hI_nn_R hcyc.2.1 hv_nn_R hcyc.2.2 hb11_neg hb11_p1
  exact ⟨hcyc.1, hcyc.2.1, hcyc.2.2, htrc.1, htrc.2.1, htrc.2.2.1, htrc.2.2.2, he2, hsw⟩

/-- Uniform interval-box rational certificate on `[r0, r1] ⊆ [15, ∞)` certifying enclosures
across the whole resistance range `R ∈ [r0, r1]` for `Δ`, `I_ref^*`, `v_0^*`,
`(τ_L, δ_L, τ_R, δ_R)`, `exp(-T / (R C))`, and `sin(ω T) / ω`. -/
theorem deane_interval_box_certified {r0 r1 R : ℝ} (hr0 : 15 ≤ r0)
    (hR_box : r0 ≤ R ∧ R ≤ r1)
    {e1_lo e1_hi e2_lo e2_hi cw_lo cw_hi sw_lo sw_hi : ℝ}
    (he1_nn : 0 ≤ e1_lo) (he2_nn : 0 ≤ e2_lo)
    (hcw_nn : 0 ≤ cw_lo) (hsw_nn : 0 ≤ sw_lo)
    (he1_l : e1_lo ≤ expTaylor7 (1 / (2 * r0 * (3 / 250000)) * (1 / 10000)))
    (he1_u : expTaylor7 (1 / (2 * r1 * (3 / 250000)) * (1 / 10000)) +
      (1 / (2 * r1 * (3 / 250000)) * (1 / 10000)) ^ 8 / 40320 ≤ e1_hi)
    (he2_l : e2_lo ≤ expTaylor7 ((1 / 10000) / (r0 * (3 / 250000))))
    (he2_u : expTaylor7 ((1 / 10000) / (r1 * (3 / 250000))) +
      ((1 / 10000) / (r1 * (3 / 250000))) ^ 8 / 40320 ≤ e2_hi)
    (hcw_l : let u0 := (1 / ((1 / 1000 : ℝ) * (3 / 250000)) -
        (1 / (2 * r0 * (3 / 250000))) ^ 2) * (1 / 10000) ^ 2
      let u1 := (1 / ((1 / 1000 : ℝ) * (3 / 250000)) -
        (1 / (2 * r1 * (3 / 250000))) ^ 2) * (1 / 10000) ^ 2
      cw_lo ≤ 1 - u1 / 2 + u0 ^ 2 / 24 - u1 ^ 3 / 720 + u0 ^ 4 / 40320 - u1 ^ 5 / 3628800)
    (hcw_u : let u0 := (1 / ((1 / 1000 : ℝ) * (3 / 250000)) -
        (1 / (2 * r0 * (3 / 250000))) ^ 2) * (1 / 10000) ^ 2
      let u1 := (1 / ((1 / 1000 : ℝ) * (3 / 250000)) -
        (1 / (2 * r1 * (3 / 250000))) ^ 2) * (1 / 10000) ^ 2
      1 - u0 / 2 + u1 ^ 2 / 24 - u0 ^ 3 / 720 + u1 ^ 4 / 40320 ≤ cw_hi)
    (hsw_l : let u0 := (1 / ((1 / 1000 : ℝ) * (3 / 250000)) -
        (1 / (2 * r0 * (3 / 250000))) ^ 2) * (1 / 10000) ^ 2
      let u1 := (1 / ((1 / 1000 : ℝ) * (3 / 250000)) -
        (1 / (2 * r1 * (3 / 250000))) ^ 2) * (1 / 10000) ^ 2
      sw_lo ≤ (1 / 10000 : ℝ) * (1 - u1 / 6 + u0 ^ 2 / 120 - u1 ^ 3 / 5040 + u0 ^ 4 / 362880 -
        u1 ^ 5 / 39916800))
    (hsw_u : let u0 := (1 / ((1 / 1000 : ℝ) * (3 / 250000)) -
        (1 / (2 * r0 * (3 / 250000))) ^ 2) * (1 / 10000) ^ 2
      let u1 := (1 / ((1 / 1000 : ℝ) * (3 / 250000)) -
        (1 / (2 * r1 * (3 / 250000))) ^ 2) * (1 / 10000) ^ 2
      (1 / 10000 : ℝ) * (1 - u0 / 6 + u1 ^ 2 / 120 - u0 ^ 3 / 5040 + u1 ^ 4 / 362880) ≤ sw_hi) :
    let P := deaneParamsAt R (by linarith [hr0, hR_box.1])
    let k_lo := 1 / (2 * r1 * (3 / 250000))
    let k_hi := 1 / (2 * r0 * (3 / 250000))
    let c1_lo := e1_lo * (cw_lo + k_lo * sw_lo)
    let c1_hi := e1_hi * (cw_hi + k_hi * sw_hi)
    let c2_lo := e1_lo * 1000 * sw_lo
    let c2_hi := e1_hi * 1000 * sw_hi
    let d1_lo := e1_lo * (250000 / 3) * sw_lo
    let d1_hi := e1_hi * (250000 / 3) * sw_hi
    let d2_lo := e1_hi * (k_lo * sw_lo - cw_hi)
    let d2_hi := e1_lo * (k_hi * sw_hi - cw_lo)
    let Δ_lo := (1 - c1_hi) * (d2_lo * e2_hi + 1) + c2_lo * d1_lo * e2_lo
    let Δ_hi := (1 - c1_lo) * (d2_hi * e2_lo + 1) + c2_hi * d1_hi * e2_hi
    let mB1_lo := (1 - c1_hi) * (10 / r1) + c2_lo * 10 + 1
    let mB1_hi := (1 - c1_lo) * (10 / r0) + c2_hi * 10 + 1
    let mB2_lo := -d1_hi * (10 / r0) + d2_lo * 10 + 10
    let mB2_hi := -d1_lo * (10 / r1) + d2_hi * 10 + 10
    let numI_lo := mB1_lo * (d2_lo * e2_hi + 1) - c2_hi * e2_hi * mB2_hi
    let numI_hi := mB1_hi * (d2_hi * e2_lo + 1) - c2_lo * e2_lo * mB2_lo
    let numV_lo := (1 - c1_hi) * mB2_lo + mB1_lo * d1_lo
    let numV_hi := (1 - c1_lo) * mB2_hi + mB1_hi * d1_hi
    c1_hi ≤ 1 → k_hi * sw_hi ≤ cw_lo → -1 ≤ d2_lo * e2_hi → 0 < Δ_lo → 0 ≤ mB2_lo → 0 ≤ numI_lo →
    let b11_lo := 1 - (e2_hi * (numV_hi / Δ_lo)) / 10
    let b11_hi := 1 - (e2_lo * (numV_lo / Δ_hi)) / 10
    let b21_lo := (25 / 3) * (numI_lo / Δ_hi)
    let b21_hi := (25 / 3) * (numI_hi / Δ_lo)
    b11_hi ≤ 0 → 0 ≤ b11_lo + 1 →
    (Δ_lo ≤ grazingSystemDet P ∧ grazingSystemDet P ≤ Δ_hi) ∧
    (numI_lo / Δ_hi ≤ grazingIref P ∧ grazingIref P ≤ numI_hi / Δ_lo) ∧
    (numV_lo / Δ_hi ≤ grazingV0 P ∧ grazingV0 P ≤ numV_hi / Δ_lo) ∧
    (c1_lo * b11_hi ^ 2 - c2_hi * (b21_hi * (b11_hi + 1)) - d2_hi * e2_lo ≤
        tauLBoost P (grazingIref P) (grazingV0 P) ∧
      tauLBoost P (grazingIref P) (grazingV0 P) ≤
        c1_hi * b11_lo ^ 2 - c2_lo * (b21_lo * (b11_lo + 1)) - d2_lo * e2_hi) ∧
    (e2_lo ^ 2 * b11_hi ^ 2 ≤ deltaLBoost P (grazingIref P) (grazingV0 P) ∧
      deltaLBoost P (grazingIref P) (grazingV0 P) ≤ e2_hi ^ 2 * b11_lo ^ 2) ∧
    (b11_lo * c1_hi - c2_hi * b21_hi - d2_hi * e2_lo ≤
        tauRBoost P (grazingIref P) (grazingV0 P) ∧
      tauRBoost P (grazingIref P) (grazingV0 P) ≤
        b11_hi * c1_lo - c2_lo * b21_lo - d2_lo * e2_hi) ∧
    (b11_lo * e2_hi ^ 2 ≤ deltaRBoost P (grazingIref P) (grazingV0 P) ∧
      deltaRBoost P (grazingIref P) (grazingV0 P) ≤ b11_hi * e2_lo ^ 2) ∧
    (e2_lo ≤ Real.exp (-P.T / (P.R * P.C)) ∧ Real.exp (-P.T / (P.R * P.C)) ≤ e2_hi) ∧
    (sw_lo ≤ Real.sin (boostFreq P * P.T) / boostFreq P ∧
      Real.sin (boostFreq P * P.T) / boostFreq P ≤ sw_hi) := by
  intro P k_lo k_hi c1_lo c1_hi c2_lo c2_hi d1_lo d1_hi d2_lo d2_hi Δ_lo Δ_hi mB1_lo mB1_hi
    mB2_lo mB2_hi numI_lo numI_hi numV_lo numV_hi hc1_1 hksw_cw hd2e2 hΔ_pos hmB2_nn hnumI_nn
    b11_lo b11_hi b21_lo b21_hi hb11_neg hb11_p1
  have hR15 : 15 ≤ R := by linarith only [hr0, hR_box.1]
  have hr0_pos : 0 < r0 := by linarith only [hr0]
  have hR_pos : 0 < R := by linarith only [hR15]
  have hr1_pos : 0 < r1 := by linarith only [hR_pos, hR_box.2]
  have hPR : P.R = R := deaneParamsAt_R R hR15
  have hPL : P.L = 1 / 1000 := deaneParamsAt_L R hR15
  have hPC : P.C = 3 / 250000 := deaneParamsAt_C R hR15
  have hPT : P.T = 1 / 10000 := deaneParamsAt_T R hR15
  have hPVI : P.VI = 10 := deaneParamsAt_VI R hR15
  have hk_b : k_lo ≤ boostDamping P ∧ boostDamping P ≤ k_hi := by
    dsimp only [k_lo, k_hi]; rw [boostDamping_def, hPR, hPC]
    exact ⟨one_div_le_one_div_of_le (by positivity) (by linarith only [hR_box.2]),
      one_div_le_one_div_of_le (by positivity) (by linarith only [hR_box.1])⟩
  have he1t_l := exp_neg_taylor_bounds
    (x := 1 / (2 * r0 * (3 / 250000)) * (1 / 10000)) (by positivity)
  have he1t_u := exp_neg_taylor_bounds
    (x := 1 / (2 * r1 * (3 / 250000)) * (1 / 10000)) (by positivity)
  have he1 :
      e1_lo ≤ Real.exp (-boostDamping P * P.T) ∧ Real.exp (-boostDamping P * P.T) ≤ e1_hi := by
    rw [hPT]; rw [expTaylor7_def] at he1_l he1_u
    have h1 : Real.exp (-(1 / (2 * r0 * (3 / 250000)) * (1 / 10000))) ≤
        Real.exp (-boostDamping P * (1 / 10000)) :=
      Real.exp_le_exp.mpr (by linarith only [hk_b.2])
    have h2 : Real.exp (-boostDamping P * (1 / 10000)) ≤
        Real.exp (-(1 / (2 * r1 * (3 / 250000)) * (1 / 10000))) :=
      Real.exp_le_exp.mpr (by linarith only [hk_b.1])
    exact ⟨le_trans he1_l (le_trans he1t_l.1 h1), le_trans h2 (le_trans he1t_u.2 he1_u)⟩
  have he2t_l := exp_neg_taylor_bounds (x := (1 / 10000) / (r0 * (3 / 250000))) (by positivity)
  have he2t_u := exp_neg_taylor_bounds (x := (1 / 10000) / (r1 * (3 / 250000))) (by positivity)
  have he2 : e2_lo ≤ Real.exp (-P.T / (P.R * P.C)) ∧ Real.exp (-P.T / (P.R * P.C)) ≤ e2_hi := by
    rw [hPT, hPR, hPC, neg_div]; rw [expTaylor7_def] at he2_l he2_u
    have hd1 : (1 / 10000 : ℝ) / (R * (3 / 250000)) ≤ (1 / 10000) / (r0 * (3 / 250000)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hR_box.1])
    have hd2 : (1 / 10000 : ℝ) / (r1 * (3 / 250000)) ≤ (1 / 10000) / (R * (3 / 250000)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hR_box.2])
    exact ⟨le_trans he2_l (le_trans he2t_l.1 (Real.exp_le_exp.mpr (by linarith only [hd1]))),
      le_trans (Real.exp_le_exp.mpr (by linarith only [hd2])) (le_trans he2t_u.2 he2_u)⟩
  set u := (1 / (P.L * P.C) - boostDamping P ^ 2) * P.T ^ 2
  set u0 : ℝ := (1 / ((1 / 1000 : ℝ) * (3 / 250000)) - (1 / (2 * r0 * (3 / 250000))) ^ 2) *
    (1 / 10000) ^ 2
  set u1 : ℝ := (1 / ((1 / 1000 : ℝ) * (3 / 250000)) - (1 / (2 * r1 * (3 / 250000))) ^ 2) *
    (1 / 10000) ^ 2
  have hu_b : u0 ≤ u ∧ u ≤ u1 := by
    dsimp only [u, u0, u1]; rw [hPL, hPC, hPT]
    have hksq : k_lo ^ 2 ≤ boostDamping P ^ 2 ∧ boostDamping P ^ 2 ≤ k_hi ^ 2 :=
      ⟨pow_le_pow_left₀ (by dsimp [k_lo]; positivity) hk_b.1 2,
        pow_le_pow_left₀ (le_trans (by dsimp [k_lo]; positivity) hk_b.1) hk_b.2 2⟩
    dsimp only [k_lo, k_hi] at hksq
    exact ⟨mul_le_mul_of_nonneg_right (by linarith only [hksq.2]) (by norm_num),
      mul_le_mul_of_nonneg_right (by linarith only [hksq.1]) (by norm_num)⟩
  have hu0_nn : 0 ≤ u0 := by
    dsimp only [u0]
    exact mul_nonneg (deaneUnderdamped_of_ge_fifteen hr0).le (by norm_num)
  have hu_nn : 0 ≤ u := le_trans hu0_nn hu_b.1
  have hu2 : u0 ^ 2 ≤ u ^ 2 ∧ u ^ 2 ≤ u1 ^ 2 :=
    ⟨pow_le_pow_left₀ hu0_nn hu_b.1 2, pow_le_pow_left₀ hu_nn hu_b.2 2⟩
  have hu3 : u0 ^ 3 ≤ u ^ 3 ∧ u ^ 3 ≤ u1 ^ 3 :=
    ⟨pow_le_pow_left₀ hu0_nn hu_b.1 3, pow_le_pow_left₀ hu_nn hu_b.2 3⟩
  have hu4 : u0 ^ 4 ≤ u ^ 4 ∧ u ^ 4 ≤ u1 ^ 4 :=
    ⟨pow_le_pow_left₀ hu0_nn hu_b.1 4, pow_le_pow_left₀ hu_nn hu_b.2 4⟩
  have hu5 : u0 ^ 5 ≤ u ^ 5 ∧ u ^ 5 ≤ u1 ^ 5 :=
    ⟨pow_le_pow_left₀ hu0_nn hu_b.1 5, pow_le_pow_left₀ hu_nn hu_b.2 5⟩
  have htr := trig_boostFreq_bounds P
  dsimp only at htr hcw_l hcw_u hsw_l hsw_u
  have hcw : cw_lo ≤ Real.cos (boostFreq P * P.T) ∧ Real.cos (boostFreq P * P.T) ≤ cw_hi :=
    ⟨by linarith only [htr.1.1, hu_b.2, hu2.1, hu3.2, hu4.1, hu5.2, hcw_l],
      by linarith only [htr.1.2, hu_b.1, hu2.2, hu3.1, hu4.2, hcw_u]⟩
  have hsw : sw_lo ≤ Real.sin (boostFreq P * P.T) / boostFreq P ∧
      Real.sin (boostFreq P * P.T) / boostFreq P ≤ sw_hi := by
    have htr2_l : P.T * (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040 + u ^ 4 / 362880 -
        u ^ 5 / 39916800) ≤ Real.sin (boostFreq P * P.T) / boostFreq P := htr.2.1
    have htr2_u : Real.sin (boostFreq P * P.T) / boostFreq P ≤
        P.T * (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040 + u ^ 4 / 362880) := htr.2.2
    have h1 : (1 / 10000 : ℝ) * (1 - u1 / 6 + u0 ^ 2 / 120 - u1 ^ 3 / 5040 +
        u0 ^ 4 / 362880 - u1 ^ 5 / 39916800) ≤
        (1 / 10000 : ℝ) * (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040 +
          u ^ 4 / 362880 - u ^ 5 / 39916800) :=
      mul_le_mul_of_nonneg_left (by linarith only [hu_b.2, hu2.1, hu3.2, hu4.1, hu5.2])
        (by norm_num)
    have h2 : (1 / 10000 : ℝ) * (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040 + u ^ 4 / 362880) ≤
        (1 / 10000 : ℝ) * (1 - u0 / 6 + u1 ^ 2 / 120 - u0 ^ 3 / 5040 + u1 ^ 4 / 362880) :=
      mul_le_mul_of_nonneg_left (by linarith only [hu_b.1, hu2.2, hu3.1, hu4.2]) (by norm_num)
    constructor
    · calc sw_lo
          ≤ (1 / 10000 : ℝ) * (1 - u1 / 6 + u0 ^ 2 / 120 - u1 ^ 3 / 5040 +
              u0 ^ 4 / 362880 - u1 ^ 5 / 39916800) := hsw_l
        _ ≤ (1 / 10000 : ℝ) * (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040 +
              u ^ 4 / 362880 - u ^ 5 / 39916800) := h1
        _ = P.T * (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040 +
              u ^ 4 / 362880 - u ^ 5 / 39916800) := by rw [← hPT]
        _ ≤ Real.sin (boostFreq P * P.T) / boostFreq P := htr2_l
    · calc Real.sin (boostFreq P * P.T) / boostFreq P
          ≤ P.T * (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040 + u ^ 4 / 362880) := htr2_u
        _ = (1 / 10000 : ℝ) * (1 - u / 6 + u ^ 2 / 120 - u ^ 3 / 5040 +
              u ^ 4 / 362880) := by rw [← hPT]
        _ ≤ (1 / 10000 : ℝ) * (1 - u0 / 6 + u1 ^ 2 / 120 - u0 ^ 3 / 5040 +
              u1 ^ 4 / 362880) := h2
        _ ≤ sw_hi := hsw_u
  have hPR_b : r0 ≤ P.R ∧ P.R ≤ r1 := by rwa [hPR]
  have hcyc := deane_interval_enclosure_cycle hPR_b hr0 hPL hPC hPT hPVI
    he1_nn he1 he2_nn he2 hcw_nn hcw hsw_nn hsw hc1_1 hksw_cw hd2e2 hΔ_pos hmB2_nn hnumI_nn
  have hksw := mul_bounds_nonneg (by dsimp [k_lo]; positivity) hk_b hsw_nn hsw
  have hc1_b : c1_lo ≤ Real.exp (-boostDamping P * P.T) * (Real.cos (boostFreq P * P.T) +
      boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P)) ∧
      Real.exp (-boostDamping P * P.T) * (Real.cos (boostFreq P * P.T) +
        boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P)) ≤ c1_hi :=
    mul_bounds_nonneg he1_nn he1 (by dsimp [k_lo]; positivity)
      ⟨by linarith only [hcw.1, hksw.1], by linarith only [hcw.2, hksw.2]⟩
  have hc2_b : c2_lo ≤ Real.exp (-boostDamping P * P.T) * (1 / P.L) *
      (Real.sin (boostFreq P * P.T) / boostFreq P) ∧
      Real.exp (-boostDamping P * P.T) * (1 / P.L) *
        (Real.sin (boostFreq P * P.T) / boostFreq P) ≤ c2_hi := by
    have h1 := mul_bounds_nonneg he1_nn he1 hsw_nn hsw
    have hPL_inv : (1 / P.L : ℝ) = 1000 := by rw [hPL]; norm_num
    have h1a : 1000 * (e1_lo * sw_lo) ≤
        1000 * (Real.exp (-boostDamping P * P.T) * (Real.sin (boostFreq P * P.T) / boostFreq P)) :=
      mul_le_mul_of_nonneg_left h1.1 (by norm_num)
    have h1b :
        1000 * (Real.exp (-boostDamping P * P.T) * (Real.sin (boostFreq P * P.T) / boostFreq P)) ≤
          1000 * (e1_hi * sw_hi) :=
      mul_le_mul_of_nonneg_left h1.2 (by norm_num)
    dsimp only [c2_lo, c2_hi]; rw [hPL_inv]
    exact ⟨by linarith only [h1a], by linarith only [h1b]⟩
  have hd2_b : d2_lo ≤ Real.exp (-boostDamping P * P.T) *
      (boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P) -
        Real.cos (boostFreq P * P.T)) ∧
      Real.exp (-boostDamping P * P.T) *
        (boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P) -
          Real.cos (boostFreq P * P.T)) ≤ d2_hi := by
    have hkcw_d :
        k_lo * sw_lo - cw_hi ≤
          boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P) -
            Real.cos (boostFreq P * P.T) ∧
        boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P) -
            Real.cos (boostFreq P * P.T) ≤
          k_hi * sw_hi - cw_lo :=
      ⟨by linarith only [hksw.1, hcw.2], by linarith only [hksw.2, hcw.1]⟩
    have h2 := mul_bounds_nonpos_left (sub_nonpos.mpr hksw_cw) hkcw_d he1_nn he1
    dsimp only [d2_lo, d2_hi]
    have hl1 : e1_hi * (k_lo * sw_lo - cw_hi) = (k_lo * sw_lo - cw_hi) * e1_hi := by ring
    have hl2 : e1_lo * (k_hi * sw_hi - cw_lo) = (k_hi * sw_hi - cw_lo) * e1_lo := by ring
    have hm : Real.exp (-boostDamping P * P.T) * (boostDamping P *
        (Real.sin (boostFreq P * P.T) / boostFreq P) - Real.cos (boostFreq P * P.T)) =
        (boostDamping P * (Real.sin (boostFreq P * P.T) / boostFreq P) -
          Real.cos (boostFreq P * P.T)) * Real.exp (-boostDamping P * P.T) := by ring
    exact ⟨by linarith only [hl1, hm, h2.1], by linarith only [hl2, hm, h2.2]⟩
  have hnumV_nn_R : 0 ≤ numV_lo := by
    dsimp only [numV_lo]
    have h1 : 0 ≤ (1 - c1_hi) * mB2_lo := mul_nonneg (sub_nonneg.mpr hc1_1) hmB2_nn
    have hmB1_nn : 0 ≤ mB1_lo := by
      dsimp only [mB1_lo]
      have hpos1 : 0 ≤ (1 - c1_hi) * (10 / r1) :=
        mul_nonneg (sub_nonneg.mpr hc1_1) (div_nonneg (by norm_num) hr1_pos.le)
      have hpos2 : 0 ≤ c2_lo * 10 := by dsimp only [c2_lo]; positivity
      linarith only [hpos1, hpos2]
    exact add_nonneg h1 (mul_nonneg hmB1_nn (by dsimp [d1_lo]; positivity))
  have hc1_nn_R : 0 ≤ c1_lo := by
    dsimp only [c1_lo, k_lo]
    exact mul_nonneg he1_nn (add_nonneg hcw_nn (mul_nonneg (by positivity) hsw_nn))
  have hI_nn_R : 0 ≤ numI_lo / Δ_hi :=
    div_nonneg hnumI_nn (le_trans hΔ_pos.le (le_trans hcyc.1.1 hcyc.1.2))
  have hv_nn_R : 0 ≤ numV_lo / Δ_hi :=
    div_nonneg hnumV_nn_R (le_trans hΔ_pos.le (le_trans hcyc.1.1 hcyc.1.2))
  have htrc := deane_interval_enclosure_traces hPL hPC hPVI he2_nn he2 hc1_nn_R hc1_b
    (by dsimp only [c2_lo]; positivity) hc2_b
    (mul_nonpos_of_nonneg_of_nonpos he1_nn (sub_nonpos.mpr hksw_cw)) hd2_b
    hI_nn_R hcyc.2.1 hv_nn_R hcyc.2.2 hb11_neg hb11_p1
  exact ⟨hcyc.1, hcyc.2.1, hcyc.2.2, htrc.1, htrc.2.1, htrc.2.2.1, htrc.2.2.2, he2, hsw⟩

end Papers.arxiv_2210_14445
